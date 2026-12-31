/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full-rank evaluation on infinite coordinate sets

See `GUIDE.md` §10. Each independent family has a nonzero minor. After clearing
denominators, the product of the corresponding determinants is a nonzero polynomial.
-/

@[expose] public section

namespace Percolation

/-- An independent finite family of functions has an invertible evaluation matrix. -/
theorem exists_points_det_ne_zero_of_linearIndependent {X J 𝕜 : Type*} [Field 𝕜]
    [Fintype J] [DecidableEq J]
    {f : J → X → 𝕜} (hli : LinearIndependent 𝕜 f) :
    ∃ pts : J → X, (Matrix.of fun r j => f j (pts r)).det ≠ 0 := by
  classical
  let W : Submodule 𝕜 (J → 𝕜) := Submodule.span 𝕜 (Set.range fun x : X => fun j : J => f j x)
  have hW_top : W = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hne)
    let c : J → 𝕜 := fun j => φ (Pi.single j 1)
    have hc_van : ∑ j : J, c j • f j = 0 := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hxW : (fun j : J => f j x) ∈ W := Submodule.subset_span ⟨x, rfl⟩
      have h0 : φ (fun j : J => f j x) = 0 := hφ_ker hxW
      have hexp : (fun j : J => f j x) = ∑ j : J, f j x • Pi.single j (1 : 𝕜) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc_zero := (Fintype.linearIndependent_iff.1 hli) c hc_van
    apply hφ_ne
    exact LinearMap.ext fun v => by
      have hv : v = ∑ j : J, v j • Pi.single j (1 : 𝕜) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [show φ (Pi.single j 1) = 0 from hc_zero j]
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent 𝕜
    (Set.range fun x : X => fun j : J => f j x)
  have hBspan' : Submodule.span 𝕜 B = ⊤ := by
    rw [hBspan]; exact hW_top
  have : Finite B := hBli.finite
  have : Fintype B := Fintype.ofFinite B
  have hcardB : Fintype.card B = Fintype.card J := by
    have h1 := Module.finrank_eq_card_basis
      (Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype]; exact hBspan'.ge))
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e : J ≃ B := Fintype.equivOfCardEq hcardB.symm
  choose pts hpts using fun j : J => hBsub (e j).property
  refine ⟨pts, ?_⟩
  let M : Matrix J J 𝕜 := Matrix.of fun r j => f j (pts r)
  have hrows : LinearIndependent 𝕜 (fun r : J => M r) := by
    have heq : (fun r : J => M r) = (fun b : B => (b : J → 𝕜)) ∘ e := funext fun r => by
      ext j; exact congrFun (hpts r) j
    rw [heq]
    exact hBli.comp e e.injective
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).2 (by rwa [Matrix.det_transpose])
  have hlin : ∑ r : J, v r • M r = 0 := by
    ext j
    have hj := congrFun hv0 j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hj]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  exact hv_ne (funext ((Fintype.linearIndependent_iff.1 hrows) v hlin))

/-- Choose one sample on a product of infinite sets for finitely many independent families
of rational functions, using only as many points as the largest family requires. -/
theorem exists_simultaneous_fullRank_of_linearIndependent
    {S ι 𝕜 : Type*} [Field 𝕜] [Finite S] [Finite ι] {J : ι → Type*} [∀ α, Fintype (J α)]
    {H : ℕ} (hH : ∀ α, Fintype.card (J α) ≤ H)
    {s : S → Set 𝕜} (hs : ∀ i, (s i).Infinite)
    (P Q : ∀ α, J α → MvPolynomial S 𝕜)
    (hQ : ∀ α j (t : S → 𝕜), (∀ i, t i ∈ s i) →
      MvPolynomial.eval (fun i => t i) (Q α j) ≠ 0)
    (hli : ∀ α, LinearIndependent 𝕜
      (fun (j : J α) (t : {t : S → 𝕜 // ∀ i, t i ∈ s i}) =>
        MvPolynomial.eval (fun i => t.val i) (P α j) /
          MvPolynomial.eval (fun i => t.val i) (Q α j))) :
    ∃ pts : Fin H → S → 𝕜,
      (∀ r i, pts r i ∈ s i) ∧
      ∀ α : ι, Function.Injective (Matrix.mulVec
        (Matrix.of fun (r : Fin H) (j : J α) =>
          MvPolynomial.eval (fun i => pts r i) (P α j) /
            MvPolynomial.eval (fun i => pts r i) (Q α j))) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype ι := Fintype.ofFinite ι
  have hminor : ∀ α : ι, ∃ (rows : J α → Fin H) (F : MvPolynomial (Fin H × S) 𝕜),
      F ≠ 0 ∧ ∀ pts : Fin H → S → 𝕜, (∀ r i, pts r i ∈ s i) →
        MvPolynomial.eval (fun p : Fin H × S => pts p.1 p.2) F =
          (∏ r : J α, ∏ j : J α, MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)) *
          (Matrix.of fun (r j : J α) =>
            MvPolynomial.eval (fun i => pts (rows r) i) (P α j) /
              MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)).det := by
    intro α
    let rows : J α → Fin H := fun r => Fin.castLE (hH α) (Fintype.equivFin (J α) r)
    have hrows_inj : Function.Injective rows :=
      (Fin.castLE_injective (hH α)).comp (Fintype.equivFin (J α)).injective
    let Mpoly : Matrix (J α) (J α) (MvPolynomial (Fin H × S) 𝕜) :=
      Matrix.of fun r j =>
        MvPolynomial.rename (fun i : S => (rows r, i))
          (P α j * ∏ k ∈ Finset.univ.erase j, Q α k)
    let F : MvPolynomial (Fin H × S) 𝕜 := Mpoly.det
    have hFeval : ∀ pts : Fin H → S → 𝕜, (∀ r i, pts r i ∈ s i) →
        MvPolynomial.eval (fun p : Fin H × S => pts p.1 p.2) F =
          (∏ r : J α, ∏ j : J α, MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)) *
          (Matrix.of fun (r j : J α) =>
            MvPolynomial.eval (fun i => pts (rows r) i) (P α j) /
              MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)).det := by
      intro pts hpts
      rw [show F = Mpoly.det from rfl, RingHom.map_det]
      let D : J α → 𝕜 := fun r =>
        ∏ j : J α, MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)
      let Rmat : Matrix (J α) (J α) 𝕜 := Matrix.of fun r j =>
        MvPolynomial.eval (fun i => pts (rows r) i) (P α j) /
          MvPolynomial.eval (fun i => pts (rows r) i) (Q α j)
      have hmat : (MvPolynomial.eval (fun p : Fin H × S => pts p.1 p.2)).mapMatrix Mpoly =
          Matrix.of fun r j => D r * Rmat r j := by
        ext r j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
          MvPolynomial.eval_rename, Function.comp_def, map_mul, map_prod]
        dsimp only [D, Rmat]
        simp only [Matrix.of_apply]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => MvPolynomial.eval (fun i => pts (rows r) i) (Q α k))
          (Finset.mem_univ j)]
        have hqne := hQ α j (pts (rows r)) (hpts (rows r))
        rw [mul_comm (MvPolynomial.eval _ (Q α j)), mul_assoc, mul_div_cancel₀ _ hqne, mul_comm]
      rw [hmat, show (Matrix.of fun r j => D r * Rmat r j) = Matrix.diagonal D * Rmat by
        ext r j; simp [Matrix.diagonal_mul]]
      rw [Matrix.det_mul, Matrix.det_diagonal]
    obtain ⟨wpts, hwdet⟩ := exists_points_det_ne_zero_of_linearIndependent (hli α)
    choose base hbase using fun i => (hs i).nonempty
    let pts0 : Fin H → S → 𝕜 := fun r i =>
      if h : ∃ u : J α, rows u = r then (wpts h.choose).val i else base i
    have hpts0_mem : ∀ r i, pts0 r i ∈ s i := fun r i => by
      dsimp only [pts0]; split_ifs with h
      · exact (wpts h.choose).property i
      · exact hbase i
    have hpts0_rows : ∀ u : J α, pts0 (rows u) = (wpts u).val := fun u => funext fun i => by
      have hex : ∃ v : J α, rows v = rows u := ⟨u, rfl⟩
      simp only [pts0, dite_eq_left hex]
      rw [hrows_inj hex.choose_spec]
    have hF_ne : F ≠ 0 := by
      intro hF0
      have h0 := hFeval pts0 hpts0_mem
      rw [hF0, map_zero] at h0
      simp only [hpts0_rows] at h0
      have hprod_ne : (∏ r : J α, ∏ j : J α,
          MvPolynomial.eval (fun i => (wpts r).val i) (Q α j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun j _ =>
          hQ α j (wpts r).val (wpts r).property
      exact hwdet ((mul_eq_zero.1 h0.symm).resolve_left hprod_ne)
    exact ⟨rows, F, hF_ne, hFeval⟩
  choose rows F hF_ne hF_eval using hminor
  let G : MvPolynomial (Fin H × S) 𝕜 := ∏ α : ι, F α
  have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ => hF_ne α
  have hex : ∃ z ∈ Set.pi Set.univ (fun p : Fin H × S => s p.2), MvPolynomial.eval z G ≠ 0 := by
    by_contra! hall
    exact hG_ne (MvPolynomial.funext_set _ (fun p => hs p.2) fun z hz => by
      rw [map_zero]; exact hall z hz)
  obtain ⟨z, hz, hGz_ne⟩ := hex
  let pts := Function.curry z
  have hpts_mem : ∀ r i, pts r i ∈ s i := fun r i => hz (r, i) (Set.mem_univ _)
  refine ⟨pts, hpts_mem, fun α => ?_⟩
  have hFz_ne : MvPolynomial.eval z (F α) ≠ 0 := fun h0 =>
    hGz_ne (by
      rw [show G = ∏ β : ι, F β from rfl, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ α) h0)
  have hz_fn : z = fun p : Fin H × S => pts p.1 p.2 := rfl
  rw [hz_fn, hF_eval α pts hpts_mem] at hFz_ne
  have hdet_ne : (Matrix.of fun (r j : J α) =>
      MvPolynomial.eval (fun i => pts (rows α r) i) (P α j) /
        MvPolynomial.eval (fun i => pts (rows α r) i) (Q α j)).det ≠ 0 :=
    right_ne_zero_of_mul hFz_ne
  intro v₁ v₂ hv
  have hsub : Matrix.mulVec (Matrix.of fun (r j : J α) =>
      MvPolynomial.eval (fun i => pts (rows α r) i) (P α j) /
        MvPolynomial.eval (fun i => pts (rows α r) i) (Q α j)) v₁ =
      Matrix.mulVec (Matrix.of fun (r j : J α) =>
      MvPolynomial.eval (fun i => pts (rows α r) i) (P α j) /
        MvPolynomial.eval (fun i => pts (rows α r) i) (Q α j)) v₂ := by
    ext r
    exact congrFun hv (rows α r)
  have hunit := isUnit_iff_ne_zero.2 hdet_ne
  have hlinv := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.2 hunit)
  exact hlinv hsub

end Percolation
