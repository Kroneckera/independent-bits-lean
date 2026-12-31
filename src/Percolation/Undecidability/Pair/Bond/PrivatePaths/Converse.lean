/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Components
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Marginals

/-!
# The exact tests on a clean family of paths

Gluing the original network to the path family gives a separator at the two ends of each
path. Positivity of the endpoint residuals makes the three small-side comparisons strict.
The closing bias is computed in the background with the selected path omitted.
See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

section Strict

variable {T : Type*} [Finite T] {μ : Setoid T → ℝ} {x y i z : T}

private theorem half_le_compl_sq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) :
    1 / 2 ≤ 1 - t ^ 2 := by
  have := pow_le_pow_left₀ ht ht' 2
  linarith only [this]

/-- If the endpoint residual is positive, the comparison in the opposite direction is strict. -/
theorem SideBounds.strict (h : SideBounds μ x y i z) (hμ : μ ∈ bondLaws T)
    (hxy : connProb μ x y ≤ 1 / 8) (hxz : connProb μ x z ≤ 1 / 8)
    (hyz : connProb μ y z ≤ 1 / 8) (hp : 0 < twoAnchorY μ x i y) :
    twoAnchorY μ x i z * twoAnchorY μ x y z <
      (1 - connProb μ x z ^ 2) * twoAnchorY μ x i y := by
  have hf := subset_closure (hyperLaws_subset_finiteImageLaws _ (bondLaws_subset_hyperLaws _ hμ))
  have hn (a b) : 0 ≤ connProb μ a b :=
    (connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ) a b).1
  have hsmall : twoAnchorY μ x y z ≤ 1 / 8 :=
    (sub_le_self _ (mul_nonneg (hn y x) (hn z x))).trans hyz
  have hb := h.split
  rw [twoAnchorY_comm μ x z y] at hb
  have hz := twoAnchorY_nonneg hf x i z
  have h₁ := (mul_le_mul_of_nonneg_right (half_le_compl_sq (hn x y) hxy) hz).trans
    (hb.trans (mul_le_mul_of_nonneg_left hsmall hp.le))
  have h₂ := mul_le_mul_of_nonneg_right (half_le_compl_sq (hn x z) hxz) hp.le
  refine (mul_le_mul_of_nonneg_left hsmall hz).trans_lt ?_
  linarith only [h₁, h₂, hp]

private theorem sum_pos_of_residual (hμ : μ ∈ bondLaws T) (hp : 0 < twoAnchorY μ x i y) :
    0 < connProb μ i x + connProb μ i y := by
  have hn (a b) := (connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ) a b).1
  exact add_pos_of_nonneg_of_pos (hn i x) (hp.trans_le (sub_le_self _
    (mul_nonneg (hn i x) (hn y x))))

end Strict

variable {K P : Type*} [Finite K] [DecidableEq K] [Fintype P] [DecidableEq P]
  {endB endW : P → K}
  {r : P → Fin 3 → ℝ} {μ : Setoid K → ℝ}

/-- The residual law is a bond law when the original law and all the path biases are valid. -/
theorem pathRestLaw_mem_bondLaws (endB endW : P → K) (a : P) (hμ : μ ∈ bondLaws K)
    (hr : ∀ a, IsBias (r a)) : pathRestLaw endB endW a r μ ∈ bondLaws K := by
  refine lawJoin_mem_bondLaws hμ (Network.termLaw_mem_bondLaws _
    (Network.isBond_comp (isBond_collapsedPathsNet _ _) _) id ?_)
  intro b
  have h := hr b.val
  exact ⟨mul_nonneg (mul_nonneg (h 0).1 (h 1).1) (h 2).1,
    (mul_le_of_le_one_left (h 2).1 ((mul_le_of_le_one_left (h 1).1 (h 0).2).trans
      (h 1).2)).trans (h 2).2⟩

private theorem path_split_and_weak (hμ : μ ∈ bondLaws K) (hr : ∀ a, IsBias (r a))
    {a : P} {x y i : K} {s : Fin 2}
    (hends : s(x, y) = s(endB a, endW a)) (hxy : x ≠ y) (hix : i ≠ x) (hiy : i ≠ y) :
    let ν := addPrivatePaths endB endW r μ
    let X := (Sum.inl x : K ⊕ (P × Fin 2)); let Y := (Sum.inl y : K ⊕ (P × Fin 2))
    let I := (Sum.inl i : K ⊕ (P × Fin 2)); let Z := (Sum.inr (a, s) : K ⊕ (P × Fin 2))
    (1 - connProb ν X Y ^ 2) * twoAnchorY ν X I Z ≤ twoAnchorY ν X I Y * twoAnchorY ν X Z Y ∧
      (connProb ν X Y ≤ 1 / 8 → connProb ν X Z ≤ 1 / 8 → connProb ν Y Z ≤ 1 / 8 →
        connProb ν I Z ≤ (connProb ν I X + connProb ν I Y) / 6) := by
  classical
  obtain ⟨n, m, G, p, -, hp, rfl⟩ := hμ
  let L := G.map (Sum.map (Sum.inl : K → K ⊕ (P × Fin 2)) id)
  let R := (privatePathsNet endB endW).map (Sum.inl : _ → (K ⊕ (P × Fin 2)) ⊕ Empty)
  let H := L.glue R
  let q := Sum.elim p (Function.uncurry r)
  have hq : IsBias q := hp.sumElim (fun e => hr e.1 e.2)
  have heq : addPrivatePaths endB endW r (G.termLaw Sum.inl p) = H.termLaw Sum.inl q := by
    rw [addPrivatePaths, privatePathsLaw, Network.lawMap_termLaw,
      show H = L.glue R from rfl, Network.termLaw_glue]
    exact congrArg (lawJoin (L.termLaw Sum.inl p))
      ((privatePathsNet endB endW).termLaw_map (g := Sum.inl) Sum.inl_injective id
        (Function.uncurry r)).symm
  dsimp only
  rw [heq]
  let S : Finset (Fin m ⊕ (P × Fin 3)) := univ.filter (Sum.elim (fun _ => True) (fun e => e.1 ≠ a))
  have hrange {e : P × Fin 3} {v} (hv : v ∈ H.members (.inr e)) :
      ∃ z ∈ (privatePathsNet endB endW).members e, Sum.inl z = v := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact ⟨z, hz, rfl⟩
  have hout (j : Fin 2) : ∀ e ∈ S, Sum.inl (Sum.inr (a, j)) ∉ H.members e := by
    rintro (e | e) he hv
    · obtain ⟨w, hw, hw'⟩ := mem_image.mp hv
      obtain ⟨z, -, rfl⟩ := mem_image.mp hw
      cases z <;> cases hw'
    · obtain ⟨z, hz, hz'⟩ := hrange hv
      obtain rfl := Sum.inl.inj hz'
      exact (show e.1 ≠ a by simpa [S] using he) (eq_of_inr_mem_privatePathsNet _ _ hz)
  have hpath {e} (he : e ∉ S) {v} (hv : v ∈ H.members e) :
      v = Sum.inl (.inl x) ∨ v = Sum.inl (.inl y) ∨ ∃ j, v = Sum.inl (.inr (a, j)) := by
    rcases e with e | e
    · simp [S] at he
    have ha : e.1 = a := by simpa [S] using he
    obtain ⟨i | ⟨b, j⟩, hz, rfl⟩ := hrange hv
    · have hi := eq_or_eq_of_inl_mem_privatePathsNet _ _ hz
      rw [ha, ← Sym2.mem_iff, ← hends, Sym2.mem_iff] at hi
      rcases hi with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · have hb := (eq_of_inr_mem_privatePathsNet _ _ hz).symm.trans ha
      subst b; exact .inr (.inr ⟨j, rfl⟩)
  have hsep : ∀ v, v ≠ Sum.inl (.inl x) → v ≠ Sum.inl (.inl y) →
      ∀ e ∈ S, v ∈ H.members e → ∀ f ∉ S, v ∉ H.members f := by
    intro v hx hy e he hv f hf hw
    rcases hpath hf hw with h | h | ⟨j, rfl⟩
    · exact hx h
    · exact hy h
    · exact hout j e he hv
  have hi : ∀ e ∉ S, Sum.inl (.inl i) ∉ H.members e := by
    intro e he hv
    rcases hpath he hv with h | h | ⟨_, h⟩
    · exact hix (Sum.inl.inj (Sum.inl.inj h))
    · exact hiy (Sum.inl.inj (Sum.inl.inj h))
    · cases h
  refine ⟨twoPiece_split_ineq H Sum.inl hq _ _ _ _ ?xy ?xi ?xz ?yi ?yz ?iz S hsep hi (hout s),
    twoPiece_weakSide_bound H Sum.inl hq _ _ _ _ ?xy ?xi ?xz ?yi ?yz ?iz S hsep hi (hout s)⟩
  all_goals simp [hxy, hix.symm, hiy.symm]

/-- The split bound in the orientation of either endpoint of a private path. -/
theorem addPrivatePaths_split_le {b w : P → K} {r : P → Fin 3 → ℝ} {μ : Setoid K → ℝ}
    (hμ : μ ∈ bondLaws K) (hr : ∀ p, IsBias (r p))
    {a : P} {x y i : K} (s : Fin 2) (hxy : x ≠ y) (hix : i ≠ x) (hiy : i ≠ y)
    (he : s(x, y) = s(b a, w a)) :
    let ν := addPrivatePaths b w r μ
    (1 - connProb ν (.inl x) (.inl y) ^ 2) * twoAnchorY ν (.inl x) (.inl i) (.inr (a, s)) ≤
      twoAnchorY ν (.inl x) (.inl i) (.inl y) * twoAnchorY ν (.inl x) (.inl y) (.inr (a, s)) := by
  dsimp only
  rw [twoAnchorY_comm (addPrivatePaths b w r μ) (.inl x) (.inl y) (.inr (a, s))]
  exact (path_split_and_weak hμ hr (s := s) he hxy hix hiy).1

private theorem path_separation (hμ : μ ∈ bondLaws K) (hr : ∀ a, IsBias (r a))
    {a : P} {x y i : K} {s : Fin 2}
    (hends : s(x, y) = s(endB a, endW a)) (hxy : x ≠ y) (hix : i ≠ x) (hiy : i ≠ y)
    (h₁ : connProb (addPrivatePaths endB endW r μ) (.inl x) (.inl y) ≤ 1 / 8)
    (h₂ : connProb (addPrivatePaths endB endW r μ) (.inl x) (.inr (a, s)) ≤ 1 / 8)
    (h₃ : connProb (addPrivatePaths endB endW r μ) (.inl y) (.inr (a, s)) ≤ 1 / 8) :
    SideBounds (addPrivatePaths endB endW r μ) (.inl x) (.inl y) (.inl i) (.inr (a, s)) := by
  obtain ⟨hs, hw⟩ := path_split_and_weak hμ hr (s := s) hends hxy hix hiy
  exact ⟨hs, hw h₁ h₂ h₃⟩

/-- Clean private paths pass the same tests with zero error. The fourth bias comes from the
other paths and the old network. No distinctness of different paths' endpoint pairs is needed. -/
theorem privatePaths_converse (hne : ∀ a, endB a ≠ endW a) (hμ : μ ∈ bondLaws K)
    (hr : ∀ a j, r a j ∈ Set.Ioc (0 : ℝ) (1 / 16))
    (hrest : ∀ a, connProb (pathRestLaw endB endW a r μ) (endB a) (endW a) ≤ 1 / 16)
    (hpos : ∀ a (i : K), i ≠ endB a → i ≠ endW a →
      0 < twoAnchorY (addPrivatePaths endB endW r μ) (.inl (endB a)) (.inl i) (.inl (endW a)) ∧
      0 < twoAnchorY (addPrivatePaths endB endW r μ) (.inl (endW a)) (.inl i) (.inl (endB a))) :
    ∀ a, let ν := addPrivatePaths endB endW r μ
         let t := pathSquareBias endB endW a r μ
         lawComap (quadEmb endB endW a) ν = bondSquareLaw t ∧
           PassesPathTests endB endW ν a t 0 := by
  intro a ν t
  have hb (a) : IsBias (r a) := fun j => ⟨(hr a j).1.le, (hr a j).2.trans (by norm_num)⟩
  have hν := addPrivatePaths_mem_bondLaws endB endW hb hμ
  have ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) (1 / 16) := by
    intro k
    have h₀ (j) : r a j ∈ Set.Icc (0 : ℝ) (1 / 16) := ⟨(hr a j).1.le, (hr a j).2⟩
    fin_cases k
    · exact h₀ 0
    · exact h₀ 1
    · exact h₀ 2
    · exact ⟨(connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _
        (pathRestLaw_mem_bondLaws endB endW a hμ hb)) _ _).1, hrest a⟩
  have heq : lawComap (quadEmb endB endW a) ν = bondSquareLaw t :=
    lawComap_quadEmb_addPrivatePaths (hne a) r
      (sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ))
  refine ⟨heq, ⟨fun i j => by rw [heq, sub_self, abs_zero], ?_, ?_, ?_⟩⟩
  · rw [heq]; exact (bondSquareLaw_twoPiece_eq _).1
  · rw [heq]
    have hd := (bondSquareLaw_twoPiece_eq (fun k => t (k + 1))).1
    rw [← lawComap_add_one_bondSquareLaw, twoAnchorDiagBlock_lawComap_add_one] at hd
    exact hd
  intro i hib hiw
  let q := quadEmb endB endW a
  have hs (x y) (hxy : x ≠ y) : connProb ν (q x) (q y) ≤ 1 / 8 := by
    rw [← connProb_lawComap, heq]
    exact (connProb_bondSquareLaw_le ht hxy).trans (by norm_num)
  have hu := path_separation hμ hb (s := 0) rfl (hne a) hib hiw
    (hs 0 3 (by decide)) (hs 0 1 (by decide)) (hs 3 1 (by decide))
  have hv := path_separation hμ hb (s := 1) Sym2.eq_swap (hne a).symm hiw hib
    (hs 3 0 (by decide)) (hs 3 2 (by decide)) (hs 0 2 (by decide))
  obtain ⟨hp, hp'⟩ := hpos a i hib hiw
  refine ⟨?_, hu.strict hν (hs 0 3 (by decide)) (hs 0 1 (by decide)) (hs 3 1 (by decide)) hp,
    hv.strict hν (hs 3 0 (by decide)) (hs 3 2 (by decide)) (hs 0 2 (by decide)) hp'⟩
  exact (add_le_add hu.weak hv.weak).trans_lt (by linarith only [sum_pos_of_residual hν hp])

end Percolation.BondPair
