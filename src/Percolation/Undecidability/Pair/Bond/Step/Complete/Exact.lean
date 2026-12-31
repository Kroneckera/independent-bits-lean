/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Complete.CleanLaw
public import Percolation.Undecidability.Pair.Bond.Stars.Clean

/-!
# Exact readings of clean stars

The three bonds of a path account for the square readings. Removing a centre or a pair
of centres leaves them isolated, so the clean calibration identity and the paired response
apply to their traces. Inverting the selected minor then gives the actual old marginal.
See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset Matrix
open scoped Percolation.Partitions

namespace Percolation

/-- A law supported on partitions using only the range of `f` is recovered from its trace. -/
theorem lawMap_lawComap_of_support {A B : Type*} [Finite A] [Finite B] (f : A → B)
    {μ : Setoid B → ℝ} (hs : ∀ π, μ π ≠ 0 → π ≤ Setoid.block (Set.range f)) :
    lawMap f (lawComap f μ) = μ := by
  have he (π : Setoid B) (hπ : μ π ≠ 0) : (π.comap f).map f = π := by
    refine le_antisymm (Setoid.gc_map_comap.l_le le_rfl) fun x y h => ?_
    rcases Setoid.block_rel.mp (hs π hπ h) with rfl | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact Setoid.refl' _ _
    · exact Setoid.le_comap_map (r := π.comap f) (f := f) (x := a) (y := b) h
  funext π
  rw [lawMap_eq_pushMass, lawComap_eq_pushMass, pushMass_pushMass, pushMass_eq_sum_ite,
    sum_eq_single_of_mem π (mem_univ _)]
  · by_cases h : μ π = 0
    · simp only [h, ite_self]
    · rw [Function.comp_apply, he _ h, ite_eq_left rfl]
  · intro σ _ hne
    by_cases h : μ σ = 0
    · simp only [h, ite_self]
    · rw [Function.comp_apply, he _ h, ite_eq_right hne]

/-- A property of every image of a nonzero atom holds on the support of the pushforward. -/
theorem pushMass_support_of_forall {A B : Type*} [Fintype A] [DecidableEq B]
    {f : A → B} {μ : A → ℝ} {P : B → Prop} (h : ∀ a, μ a ≠ 0 → P (f a)) :
    ∀ b, pushMass f μ b ≠ 0 → P b := by
  intro b hp
  rw [pushMass_apply] at hp
  obtain ⟨a, ha, hn⟩ := exists_ne_zero_of_sum_ne_zero hp
  exact (mem_filter.mp ha).2 ▸ h a hn

/-- Trace support can be checked before the pushforward. -/
theorem lawComap_support {A B : Type*} [Finite B] {f : A → B} {μ : Setoid B → ℝ}
    {P : Setoid A → Prop} (h : ∀ σ, μ σ ≠ 0 → P (σ.comap f)) :
    ∀ π, lawComap f μ π ≠ 0 → P π := by
  rw [lawComap_eq_pushMass]
  exact pushMass_support_of_forall h

namespace BondPair

/-- The reference square satisfies all five cleared equalities for any closing bias. -/
theorem squareError_bondSquareLaw (r s : ℝ) :
    squareError r (connProb (bondSquareLaw ![r, r, r, s])) = 0 := by
  obtain ⟨h01, h12, h23, h02, h13, h03⟩ := connProb_bondSquareLaw_three_eq r s
  unfold squareError
  dsimp only
  rw [h03, h01, h12, h23, h02, h13]
  ring

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G) {μ : Setoid (Fin G.n) → ℝ}
  (hμ : μ ∈ bondLaws (Fin G.n))

private theorem rate_mem_Ico (w : G.Center) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (i : G.Arm w) : T.rate w τ i ∈ Set.Ico (0 : ℝ) 1 := by
  have hb := T.rate_isBias w hτ
  exact ⟨(hb i).1, (single_le_sum (f := T.rate w τ) (fun j _ => (hb j).1)
    (mem_univ i)).trans_lt ((T.sum_rate_le_quarter w hτ).trans_lt (by norm_num))⟩

include hμ

/-- The path comparison error is identically zero. -/
theorem pathError_cleanLaw (v τ : ℝ) : T.pathError (T.cleanLaw μ v τ) = 0 := by
  rw [pathError, T.tau_cleanLaw hμ]
  refine sum_eq_zero fun a _ => ?_
  have he := lawComap_quadEmb_addPrivatePaths (G.endB_ne_endW a) (T.pathBias τ)
    (sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _
      (lawMap_mem_bondLaws (Sum.inl : Fin G.n → G.KStruct) hμ)))
  have hq : lawComap (G.quad a) (T.cleanLaw μ v τ) =
      bondSquareLaw (pathSquareBias G.endB G.endW a (T.pathBias τ) (lawMap Sum.inl μ)) := by
    rw [StepGeom.quad, lawComap_comp, (T.cleanLaw_traces hμ v τ).1]
    exact he
  simp_rw [← connProb_lawComap (G.quad a), hq]
  exact squareError_bondSquareLaw (T.bias τ a) _

/-- Calibration is exact for both families of centres. -/
theorem calibration_cleanLaw (v : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (w : G.Center) :
    T.calibration (T.cleanLaw μ v τ) w = 0 := by
  let B := lawMap (Sum.inl : Fin G.n → G.KStruct) μ
  let q := T.collapsedBias τ
  let ρ := G.without B q {w}
  let f := G.kStructEmb ∘ G.place w
  have hb := T.collapsedBias_isBias hτ
  have hr : ρ ∈ bondLaws G.KStruct :=
    G.without_mem_bondLaws (lawMap_mem_bondLaws _ hμ) hb _
  obtain ⟨hn, hm⟩ := bondClosure_subset_simplex (bondLaws_subset_bondClosure _ hr)
  have hi : lawProb (lawComap (G.place w) ρ) {π | ∃ i, π none (some i)} = 0 := by
    rw [lawProb_lawComap, lawProb_eq_zero_iff hn]
    rintro π ⟨i, hi⟩
    by_contra hp
    exact Sum.inl_ne_inr (G.without_isolated hμ hb (S := {w}) (w := w) (by simp) hp
      (.inl (G.armEmb w i)) hi)
  have hc := (star_clean_equalities (lawComap_nonneg _ hn) ((sum_lawComap _ _).trans hm) hi
    (T.rate_isBias w hτ) (T.sum_rate_le_quarter w hτ) univ (Classical.arbitrary _)).1
  have he : lawComap f (T.cleanLaw μ v τ) =
      lawJoin (lawComap (G.place w) ρ) (starCenterLaw (T.rate w τ)) := by
    rw [show f = G.kStructEmb ∘ G.place w from rfl, lawComap_comp, T.cleanLaw_kept hμ,
      G.trace_singleton, T.armRate_collapsedBias]
  rw [calibration, T.tau_cleanLaw hμ, sub_eq_zero]
  rw [← he, ← lawComap_comp] at hc
  simp only [connProb_lawComap] at hc
  exact hc

private theorem pair_support (q : G.PPath → ℝ) (hq : IsBias q) (i : Fin G.h) (j : Fin G.l) :
    let ρ := G.without (lawMap Sum.inl μ) q {.inl i, .inr j}
    ∀ π, lawComap (G.pairPlace i j) ρ π ≠ 0 → π ≤ Setoid.block (Set.range Sum.inr) := by
  intro ρ
  apply lawComap_support
  intro σ hσ
  have hi (s : Fin 2) (y) (h : σ (G.pairPlace i j (.inl s)) (G.pairPlace i j y)) :
      y = .inl s := by
    apply (G.pairPlace i j).injective
    have hw : ![Sum.inl i, Sum.inr j] s ∈ ({Sum.inl i, Sum.inr j} : Set G.Center) := by
      fin_cases s <;> simp
    exact G.without_isolated hμ hq hw (π := σ) hσ _ h
  rintro (s | x) (t | y) h
  · exact .inl (hi s _ h).symm
  · exact .inl (hi s _ h).symm
  · exact .inl (hi t _ (σ.symm' h))
  · exact .inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

/-- The paired row measures the response on the actual post-attachment marginal. -/
theorem cleanLaw_paired (v : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.h) (j : Fin G.l) :
    G.readings (T.cleanLaw μ v τ) (.inr (i, j)) =
      pairedResponse (extB (T.rate (.inl i) τ)) (extT G.C (T.rate (.inr j) τ))
        (G.marginal (T.cleanLaw μ v τ)) := by
  let f := G.kStructEmb ∘ G.pairPlace i j
  have hb := T.collapsedBias_isBias hτ
  have hm := sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _
    (G.without_mem_bondLaws (lawMap_mem_bondLaws Sum.inl hμ) hb {.inl i, .inr j}))
  let t : Fin G.m → ℝ := T.rate (.inl i) τ
  let s : G.T → ℝ := T.rate (.inr j) τ
  have ht : ∀ x, extB t x ∈ Set.Ico (0 : ℝ) 1 := by
    rintro (_ | x)
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact T.rate_mem_Ico (.inl i) hτ x
  have hs : ∀ x, extT G.C s x ∈ Set.Ico (0 : ℝ) 1 := by
    rintro (_ | x)
    · exact T.rate_mem_Ico (.inr j) hτ (none : G.T)
    · rw [extT_some]
      split_ifs with hx
      · exact T.rate_mem_Ico (.inr j) hτ (some ⟨x, hx⟩ : G.T)
      · exact ⟨le_rfl, zero_lt_one⟩
  change 1 - connProb _ (f (.inl 0)) (f (.inl 1)) =
    pairedResponse _ _ (lawComap (f ∘ Sum.inr) _)
  rw [← connProb_lawComap f, lawComap_comp f, show f = G.kStructEmb ∘ G.pairPlace i j from rfl,
    lawComap_comp, T.cleanLaw_kept hμ, G.trace_pair, T.armRate_collapsedBias,
    T.armRate_collapsedBias]
  rw [← lawMap_lawComap_of_support Sum.inr (pair_support hμ _ hb i j)]
  exact pairedResponse_exact_of_mem_Ico (by rw [sum_lawComap, sum_lawComap, hm]) ht hs

/-- The selected linear system has the actual marginal as a solution. -/
theorem matrix_mulVec_cleanLaw (v : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    T.matrix τ *ᵥ G.marginal (T.cleanLaw μ v τ) = G.readings (T.cleanLaw μ v τ) ∘ T.rowSel := by
  let t : Fin G.h → Fin G.m → ℝ := fun i => T.rate (.inl i) τ
  let s : Fin G.l → G.T → ℝ := fun j => T.rate (.inr j) τ
  have he : rectEvalMap G.C t s (G.marginal (T.cleanLaw μ v τ)) =
      G.readings (T.cleanLaw μ v τ) := by
    funext row
    rcases row with π | ⟨i, j⟩
    · rw [rectEvalMap_inl, StepGeom.marginal, ← lawComap_comp]; rfl
    · rw [rectEvalMap_inr]; exact (T.cleanLaw_paired hμ v hτ i j).symm
  rw [← he, ← rectMatrix_mulVec]
  exact Matrix.submatrix_mulVec_equiv (rectMatrix G.C t s) (G.marginal (T.cleanLaw μ v τ))
    T.rowSel (Equiv.refl _)

/-- At every nonsingular scale the estimated marginal is the true one. -/
theorem estimate_cleanLaw (v : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hd : T.det τ ≠ 0) :
    T.estimate (T.cleanLaw μ v τ) = G.marginal (T.cleanLaw μ v τ) := by
  rw [estimate, T.tau_cleanLaw hμ, ← T.matrix_mulVec_cleanLaw hμ v hτ, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

end StepTemplate

end BondPair

end Percolation
