/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Bond.ExactFace.Register
public import Percolation.Undecidability.Bond.RationalResiduals
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# The reciprocal criterion on the closed face

See `GUIDE.md` §10. A test pairs a rational reading of the law with an integer polynomial
in the mesh. All targets have the common denominator `240`. The readings are continuous
where defined, so a strict test at a point of the closed face passes at some finite law
on the same face. Letting the tolerance tend to zero identifies the reciprocal mesh.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Percolation.Partitions Topology

namespace Percolation

open BondChain

-- Coefficients in ascending powers of the squared mesh, after multiplication by 240.
private def meshPoly (a b c : ℤ) : PolyList Unit :=
  PolyList.const a ++ ((PolyList.var ()).pow 2).smul b ++ ((PolyList.var ()).pow 4).smul c

private theorem eval_meshPoly (a b c : ℤ) (s : ℝ) :
    (meshPoly a b c).eval (fun _ => s) = (a : ℝ) + b * s ^ 2 + c * s ^ 4 := by
  simp only [meshPoly, PolyList.eval_append, PolyList.eval_const, PolyList.eval_smul,
    PolyList.eval_pow, PolyList.eval_var]

private def momentPoly : ℕ → PolyList Unit
  | 0 => PolyList.const 240
  | 1 => PolyList.const 120
  | 2 => meshPoly 80 (-20) 0
  | 3 => meshPoly 60 (-30) 0
  | _ => meshPoly 48 (-40) 7

private theorem eval_momentPoly (B : Finset (Fin 4)) (s : ℝ) :
    (momentPoly B.card).eval (fun _ => s) / 240 = midpointMoment B.card s := by
  have hcard := (card_le_univ B).trans_eq (Fintype.card_fin 4)
  interval_cases B.card <;> simp [momentPoly, eval_meshPoly] <;> ring

private theorem eval_firstPoly (s : ℝ) :
    (meshPoly 40 (-40) 0).eval (fun _ => s) / 240 = targetD 1 s := by
  rw [eval_meshPoly, targetD]
  push_cast
  ring

private theorem eval_cubicPoly (s : ℝ) :
    (meshPoly 12 (-20) 8).eval (fun _ => s) / 240 = targetD 3 s := by
  rw [eval_meshPoly, targetD]
  push_cast
  ring

/-- Each pair records a rational observable and `240` times its prescribed mesh value. -/
@[no_expose] noncomputable def exactFaceTests : List (RatForm (Setoid (Fin 8)) × PolyList Unit) :=
  (baseResidualRatList.map fun r => (r, PolyList.const 0)) ++
  ((univ.filter Finset.Nonempty).toList.map fun B => (leftRowRat B, momentPoly B.card)) ++
  (((univ.product (univ.product univ) : Finset (Fin 4 × Fin 4 × Fin 4)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).toList.map fun t =>
      (middleRowRat {t.1, t.2.1, t.2.2}, meshPoly 12 (-20) 8)) ++
  (univ.toList.map fun i => (weakLossRat i, meshPoly 40 (-40) 0)) ++
  (univ.toList.map fun i => (screenRowRat i ∅ ∅, meshPoly 40 (-40) 0)) ++
  ((univ.product (univ.product univ) : Finset (Fin 4 × Fin 4 × Fin 4)).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2)).toList.map
    (fun t => (contrastRowRat t.1 t.2.1 t.2.2, PolyList.const 0))

variable {μ : Setoid (Fin 8) → ℝ}

/-- Positive reference masses ensure that every reading is defined and the list evaluates
exactly to the residuals of the integer register. -/
theorem exactFaceTests_spec (hμ : μ ∈ simplex (Setoid (Fin 8)))
    (hA : 0 < massA μ) (hO : 0 < massO μ) (s : ℝ) :
    (∀ p ∈ exactFaceTests, p.1.Defined μ) ∧
    (exactFaceTests.map fun p => p.1.eval μ - p.2.eval (fun _ => s) / 240) =
      exactFaceResiduals μ s := by
  obtain ⟨hd, he⟩ := baseResidualRatList_spec hμ hA hO
  constructor
  · simp only [exactFaceTests, List.forall_mem_append, List.forall_mem_map, and_assoc]
    exact ⟨hd, fun B _ => (leftRowRat_spec hA hO B).1,
      fun t _ => (middleRowRat_spec hA hO _).1, fun i _ => (weakLossRat_spec hμ hA hO i).1,
      fun i _ => (screenRowRat_spec hμ hA hO i ∅ ∅).1,
      fun t _ => (contrastRowRat_spec hμ hA hO t.1 t.2.1 t.2.2).1⟩
  · simp only [exactFaceTests, exactFaceResiduals, midpointResiduals, List.map_append,
      List.map_map, Function.comp_def]
    simp only [PolyList.eval_const, Int.cast_zero, zero_div, sub_zero, he, eval_momentPoly,
      eval_firstPoly, eval_cubicPoly]
    simp only [(leftRowRat_spec hA hO _).2, (middleRowRat_spec hA hO _).2,
      (weakLossRat_spec hμ hA hO _).2, (screenRowRat_spec hμ hA hO _ ∅ ∅).2,
      (contrastRowRat_spec hμ hA hO _ _ _).2]

-- The face condition is closed, not open. Approximate within that face and impose only
-- the strict bounds in a neighbourhood of the limiting law.
private theorem exists_finite_exactFace {s b : ℝ} (hμ : μ ∈ bondClosure (Fin 8))
    (hO : 0 < massO μ) (hA : 0 < massA μ) (hZ : massZ μ = 0)
    (hres : ∀ e ∈ exactFaceResiduals μ s, |e| < b) :
    ∃ ν ∈ bondLaws (Fin 8), 0 < massO ν ∧ 0 < massA ν ∧ massZ ν = 0 ∧
      ∀ e ∈ exactFaceResiduals ν s, |e| < b := by
  have hμS := bondClosure_subset_simplex hμ
  have hface : μ ∈ closure
      (bondLaws (Fin 8) ∩ zeroFace (anchorForbiddenEvent anchorA anchorB)) := by
    rw [← bondClosure_inter_zeroFace]
    exact ⟨hμ, (mem_zeroFace_iff_lawProb_eq_zero hμS.1).mpr hZ⟩
  obtain ⟨hd, he⟩ := exactFaceTests_spec hμS hA hO s
  rw [← he, List.forall_mem_map] at hres
  have htests : ∀ᶠ ν in 𝓝 μ, ∀ p ∈ exactFaceTests,
      |p.1.eval ν - p.2.eval (fun _ => s) / 240| < b := by
    refine (eventually_all_finite exactFaceTests.finite_toSet).mpr fun p hp => ?_
    have hc : ContinuousAt (fun ν => p.1.eval ν) μ :=
      (PolyList.continuous_eval p.1.num).continuousAt.div
        (PolyList.continuous_eval p.1.den).continuousAt (hd p hp)
    exact (hc.sub continuousAt_const).abs.eventually (eventually_lt_nhds (hres p hp))
  have ho : ∀ᶠ ν in 𝓝 μ, 0 < massO ν :=
    (continuous_apply ⊥).continuousAt.eventually (eventually_gt_nhds hO)
  have ha : ∀ᶠ ν in 𝓝 μ, 0 < massA ν :=
    (continuous_apply anchorPairPart).continuousAt.eventually (eventually_gt_nhds hA)
  obtain ⟨ν, ⟨hν, hz⟩, ho', ha', hνtest⟩ :=
    ((mem_closure_iff_frequently.mp hface).and_eventually (ho.and (ha.and htests))).exists
  have hνS := bondClosure_subset_simplex (subset_closure hν)
  refine ⟨ν, hν, ho', ha', (mem_zeroFace_iff_lawProb_eq_zero hνS.1).mp hz, ?_⟩
  rwa [← (exactFaceTests_spec hνS ha' ho' s).2, List.forall_mem_map]

private theorem inv_natCast_of_dist_int {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∃ k : ℤ, |1 / s - (k : ℝ)| ≤ f y) :
    ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  let m := round (1 / s)
  have hm : |1 / s - (m : ℝ)| ≤ 0 := by
    apply ge_of_tendsto hf
    filter_upwards [h] with y hy
    obtain ⟨k, hk⟩ := hy
    exact (round_le _ k).trans hk
  have heq : 1 / s = (m : ℝ) := sub_eq_zero.mp (abs_nonpos_iff.mp hm)
  have hpos : 0 < (m : ℝ) := heq ▸ one_div_pos.mpr hs
  have hm0 : 0 ≤ m := by exact_mod_cast hpos.le
  have hcast : (m.toNat : ℝ) = (m : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  refine ⟨m.toNat, (Nat.cast_pos (α := ℝ)).mp (hcast.symm ▸ hpos), ?_⟩
  rw [hcast, ← heq, one_div, inv_inv]

/-- On any class between finite bond laws and their closure, a mesh in `(0, 1]` passes
the face test at every tolerance exactly when it is a positive integer reciprocal. -/
theorem forall_exists_exactFace_iff {V : Set (Setoid (Fin 8) → ℝ)}
    (h₁ : bondLaws (Fin 8) ⊆ V) (h₂ : V ⊆ bondClosure (Fin 8)) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ y : ℝ, 0 < y → ∃ μ ∈ V, 0 < massO μ ∧ 0 < massA μ ∧ massZ μ = 0 ∧
      ∀ e ∈ exactFaceResiduals μ s, |e| < y ^ 2) ↔
    ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  constructor
  · intro hall
    obtain ⟨y₀, C, hy₀, -, hsound⟩ := exactFace_register_sound
    let f (y : ℝ) := C * (y ^ (1 / 36 : ℝ) * s ^ (-3 : ℤ) + y ^ (1 / 18 : ℝ) * s ^ (-5 : ℤ))
    have hc : Continuous f := continuous_const.mul
      (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 36)).mul continuous_const).add
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).mul continuous_const))
    have hz : f 0 = 0 := by simp [f, Real.zero_rpow]
    have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      simpa only [hz] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply inv_natCast_of_dist_int hs.1 hf
    filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds hy₀).filter_mono
      nhdsWithin_le_nhds] with y hy hy'
    obtain ⟨μ, hμ, hO, hA, hZ, hres⟩ := hall y hy
    obtain ⟨ν, hν, ho, ha, hz, htest⟩ := exists_finite_exactFace (h₂ hμ) hO hA hZ hres
    exact hsound hν ho ha hz hs hy hy'.le fun e he => (htest e he).le
  · rintro ⟨k, hk, rfl⟩ y hy
    obtain ⟨μ, hμ, hO, hA, hZ, -, -, hres⟩ := exactFace_register_witness hk (pow_pos hy 2)
    exact ⟨μ, h₁ hμ, hO, hA, hZ, hres⟩

end Percolation
