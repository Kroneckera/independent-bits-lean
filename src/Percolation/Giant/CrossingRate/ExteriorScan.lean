/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ExteriorNetwork

/-!
# Conditioning a Poisson scan on an exposure

Partition configurations by the cluster of a fixed vertex and its incident counts. For a
pair of thinned configurations, expose their sum. The incident counts then have the full
Poisson law, while the two exterior configurations retain their separate intensities.
Testing the first exterior cluster can only reduce the endpoint expectation.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

section

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ## The common partition for one or two count vectors -/

private theorem exposure_label_eq_iff [Fintype V] (G : Network V E) (u : V) (k : E → ℕ)
    (A : Finset V) (κ : incEdges G A → ℕ) :
    (⟨clusterSet G k ⟦u⟧, fun f => k f.val⟩ : Σ B : Finset V, incEdges G B → ℕ) = ⟨A, κ⟩ ↔
      IsExposure G u A κ ∧ (fun f : incEdges G A => k f.val) = κ := by
  have eq (B : Finset V) :
      (⟨B, fun f => k f.val⟩ : Σ B : Finset V, incEdges G B → ℕ) = ⟨A, κ⟩ ↔
        B = A ∧ (fun f : incEdges G A => k f.val) = κ := by
    constructor
    · intro h
      obtain ⟨rfl, he⟩ := Sigma.mk.inj h
      exact ⟨rfl, eq_of_heq he⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [eq, ← isExposure_restrict_iff]
  exact and_congr_left fun h => h ▸ Iff.rfl

open Classical in
/-- Group an absolutely summable family by the exposure of `k i`. The summand can depend
on the cluster, which becomes a fixed set on each fibre. -/
private theorem hasSum_by_exposure [Fintype V] {ι : Type*} (G : Network V E) (u : V)
    (k : ι → E → ℕ) (w : Finset V → ι → ℝ) {m : ℝ}
    (hw : HasSum (fun i => w (clusterSet G (k i) ⟦u⟧) i) m) :
    HasSum (fun p : Σ A : Finset V, incEdges G A → ℕ =>
      if IsExposure G u p.1 p.2 then
        ∑' i, if (fun f : incEdges G p.1 => k i f.val) = p.2 then w p.1 i else 0
      else 0) m := by
  let label (i : ι) : Σ A : Finset V, incEdges G A → ℕ :=
    ⟨clusterSet G (k i) ⟦u⟧, fun f => k i f.val⟩
  refine (hw.tsum_fiberwise label).congr_fun ?_
  rintro ⟨A, κ⟩
  rw [_root_.tsum_subtype (label ⁻¹' {⟨A, κ⟩}) (fun i => w (clusterSet G (k i) ⟦u⟧) i)]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, label,
    exposure_label_eq_iff]
  by_cases hκ : IsExposure G u A κ
  · simp only [hκ, true_and, ↓reduceIte]
    refine tsum_congr fun i => ?_
    split
    · next h =>
        have hc := (isExposure_restrict_iff G u A (k i)).1 (h.symm ▸ hκ)
        rw [hc]
    · rfl
  · simp only [hκ, false_and, ↓reduceIte, tsum_zero]

open Classical in
private theorem poisson_fibre_eq (G : Network V E) (A : Finset V) (κ : incEdges G A → ℕ)
    (r : E → ℝ) (F : (E → ℕ) → ℝ) :
    (∑' k : E → ℕ, if (fun f : incEdges G A => k f.val) = κ then
      poissonWeight 1 r k * F k else 0) =
      exposureWeight G r A κ * poissonExp 1 (fun f : {f // f ∉ incEdges G A} => r f.val)
        (fun ξ => F (glueCounts G A κ ξ)) := by
  have inj : Function.Injective (glueCounts G A κ) := by
    intro ξ η h
    funext f
    simpa only [glueCounts_of_notMem f.property] using congrFun h f.val
  rw [← inj.tsum_eq, poissonExp_def, ← tsum_mul_left]
  · refine tsum_congr fun ξ => ?_
    have hi : (fun f : incEdges G A => glueCounts G A κ ξ f.val) = κ :=
      funext fun f => glueCounts_of_mem f.property
    have ho : (fun f : {f // f ∉ incEdges G A} => glueCounts G A κ ξ f.val) = ξ :=
      funext fun f => glueCounts_of_notMem f.property
    rw [ite_eq_left hi, poissonWeight_split (incEdges G A), hi, ho, mul_assoc, exposureWeight]
  · intro k hk
    rw [Function.mem_support] at hk
    split at hk
    · next h => exact ⟨fun f => k f.val, by rw [← h, glueCounts_restrict G A k]⟩
    · exact (hk rfl).elim

end

open Classical in
/-- The full Poisson expectation disintegrates over exposures of `u₂`. On each valid
exposure the law of the unread counts is the original product law on exterior edges. -/
theorem poissonExp_eq_sum_exposures {V E : Type*} [Finite V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : Network V E} {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (u₂ : V) (F : (E → ℕ) → ℝ) {C : ℝ} (hF : ∀ k, |F k| ≤ C) :
    poissonExp 1 r F =
      ∑' p : (Σ A : Finset V, incEdges G A → ℕ),
        (if IsExposure G u₂ p.1 p.2 then
          exposureWeight G r p.1 p.2 * poissonExp 1 (fun f : {f // f ∉ incEdges G p.1} => r f.val)
            (fun ξ => F (glueCounts G p.1 p.2 ξ)) else 0) := by
  let := Fintype.ofFinite V
  have hs := summable_poissonWeight_mul_of_polyGrowth zero_le_one hr
    (polyGrowth_of_bdd ((abs_nonneg _).trans (hF 0)) hF)
  have hp := hasSum_by_exposure G u₂ id (fun _ k => poissonWeight 1 r k * F k) hs.hasSum
  refine hp.tsum_eq.symm.trans (tsum_congr fun p => ?_)
  split
  · exact poisson_fibre_eq G p.1 p.2 r F
  · rfl

/-! ## Two independent thinned fields -/

section

variable {E : Type*} [Fintype E] {r : E → ℝ} {t : ℝ}

private abbrev CountPair (E : Type*) := (E → ℕ) × (E → ℕ)

private noncomputable def pairWeight (t : ℝ) (r : E → ℝ) (x : CountPair E) : ℝ :=
  poissonWeight (1 - t) r x.1 * poissonWeight t r x.2

private theorem pairWeight_nonneg (ht : t ∈ Set.Icc 0 1) (hr : ∀ e, 0 ≤ r e) (x : CountPair E) :
    0 ≤ pairWeight t r x :=
  mul_nonneg (poissonWeight_nonneg (sub_nonneg.2 ht.2) hr _) (poissonWeight_nonneg ht.1 hr _)

private theorem hasSum_pairWeight_mul (ht : t ∈ Set.Icc 0 1) (hr : ∀ e, 0 ≤ r e)
    (F : CountPair E → ℝ) {C : ℝ} (hF : ∀ x, F x ∈ Set.Icc 0 C) :
    HasSum (fun x => pairWeight t r x * F x)
      (poissonExp (1 - t) r fun a => poissonExp t r fun b => F (a, b)) := by
  have hw : Summable (pairWeight t r) :=
    (hasSum_poissonWeight (1 - t) r).summable.mul_of_nonneg
      (hasSum_poissonWeight t r).summable (poissonWeight_nonneg (sub_nonneg.2 ht.2) hr)
      (poissonWeight_nonneg ht.1 hr)
  have hs : Summable (fun x => pairWeight t r x * F x) :=
    .of_nonneg_of_le (fun x => mul_nonneg (pairWeight_nonneg ht hr x) (hF x).1)
      (fun x => mul_le_mul_of_nonneg_left (hF x).2 (pairWeight_nonneg ht hr x)) (hw.mul_right C)
  suffices (∑' x, pairWeight t r x * F x) =
      poissonExp (1 - t) r (fun a => poissonExp t r fun b => F (a, b)) from this ▸ hs.hasSum
  rw [hs.tsum_prod, poissonExp_def]
  refine tsum_congr fun a => ?_
  rw [poissonExp_def, ← tsum_mul_left]
  exact tsum_congr fun b => mul_assoc _ _ _

open Classical in
private theorem hasSum_pairWeight_add_eq (ht : t ∈ Set.Icc 0 1) (hr : ∀ e, 0 ≤ r e)
    (k : E → ℕ) :
    HasSum (fun x => pairWeight t r x * (if x.1 + x.2 = k then 1 else 0))
      (poissonWeight 1 r k) := by
  let I (a : E → ℕ) : ℝ := if a = k then 1 else 0
  have hI (a) : I a ∈ Set.Icc (0 : ℝ) 1 := by unfold I; split <;> simp
  have h := hasSum_pairWeight_mul ht hr (fun x => I (x.1 + x.2)) fun x => hI _
  have hg : PolyGrowth I := polyGrowth_of_bdd zero_le_one fun a => by
    rw [abs_of_nonneg (hI a).1]
    exact (hI a).2
  rw [poissonExp_thinning (sub_nonneg.2 ht.2) ht.1 hr hg, sub_add_cancel] at h
  have heq : poissonExp 1 r I = poissonWeight 1 r k := by
    simp only [poissonExp_def, I, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  rwa [heq] at h

variable {V : Type*} [DecidableEq V] [DecidableEq E]

open Classical in
/-- Fix the sum on the incident edges. A test observing the full sum and the retained
exterior counts can now be integrated over the two exterior fields alone. -/
private theorem thinned_fibre_eq (ht : t ∈ Set.Icc 0 1) (hr : ∀ e, 0 ≤ r e)
    (G : Network V E) (A : Finset V) (κ : incEdges G A → ℕ)
    (F : (E → ℕ) → ({f // f ∉ incEdges G A} → ℕ) → ℝ) {C : ℝ}
    (hF : ∀ k ξ, F k ξ ∈ Set.Icc 0 C) :
    (∑' x : CountPair E, if (fun f : incEdges G A => (x.1 + x.2) f.val) = κ then
      pairWeight t r x * F (x.1 + x.2) (fun f => x.1 f.val) else 0) =
      exposureWeight G r A κ *
        poissonExp (1 - t) (fun f : {f // f ∉ incEdges G A} => r f.val) (fun a =>
          poissonExp t (fun f : {f // f ∉ incEdges G A} => r f.val) fun b =>
            F (glueCounts G A κ (a + b)) a) := by
  let ri := fun f : incEdges G A => r f.val
  let ro := fun f : {f // f ∉ incEdges G A} => r f.val
  have hi : ∀ f, 0 ≤ ri f := fun _ => hr _
  have ho : ∀ f, 0 ≤ ro f := fun _ => hr _
  have hinner := hasSum_pairWeight_add_eq ht hi κ
  have houter := hasSum_pairWeight_mul ht ho (fun z => F (glueCounts G A κ (z.1 + z.2)) z.1)
    fun _ => hF _ _
  have hprod := hinner.mul houter (hinner.summable.mul_of_nonneg houter.summable
    (fun z => mul_nonneg (pairWeight_nonneg ht hi z) (ite_nonneg zero_le_one le_rfl))
    (fun z => mul_nonneg (pairWeight_nonneg ht ho z) (hF _ _).1))
  -- Split each field, then transpose the two-by-two array to group the incident counts.
  let split := Equiv.piEquivPiSubtypeProd (fun f => f ∈ incEdges G A) (fun _ => ℕ)
  let φ := (split.prodCongr split).trans (Equiv.prodProdProdComm _ _ _ _)
  refine Eq.trans ?_ ((φ.tsum_eq _).trans hprod.tsum_eq)
  refine tsum_congr fun x => ?_
  have hw : pairWeight t r x = pairWeight t ri (φ x).1 * pairWeight t ro (φ x).2 := by
    unfold pairWeight
    rw [poissonWeight_split (incEdges G A) (1 - t) r x.1,
      poissonWeight_split (incEdges G A) t r x.2]
    exact mul_mul_mul_comm _ _ _ _
  rw [hw]
  change _ = (pairWeight t ri (φ x).1 *
    (if (fun f : incEdges G A => (x.1 + x.2) f.val) = κ then 1 else 0)) *
    (pairWeight t ro (φ x).2 * F (glueCounts G A κ (fun f => (x.1 + x.2) f.val))
      (fun f => x.1 f.val))
  split_ifs with h
  · rw [mul_one, mul_assoc, ← h, glueCounts_restrict G A (x.1 + x.2)]
  · rw [mul_zero, zero_mul]

end

/-! ## Comparing the exterior and full tests -/

open Classical in
/-- Summing the exterior test against the exposure law gives a lower bound on the
one-endpoint expectation. The cluster is exposed at full intensity, but the test uses
only the first thinned field. -/
theorem sum_exteriorExp_le {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : Network V E} {r : E → ℝ} (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e) {n h L : ℝ} (hL : 0 ≤ L)
    {e : E} {u₁ u₂ : V} (hm : G.members e = {u₁, u₂}) (hne : u₁ ≠ u₂) :
    ∑' p : (Σ A : Finset V, incEdges G A → ℕ),
        (if IsExposure G u₂ p.1 p.2 then
          exposureWeight G r p.1 p.2 * exteriorExp G r n h L u₁ e p.1 p.2 else 0) ≤
      endpointExp G r n h L u₁ e := by
  -- The comparison itself only needs nonnegative rates, not the bond hypotheses.
  have _ := hG
  have _ := hG2
  have _ := hm
  have _ := hne
  let t := Real.exp (-L)
  let s := h ^ 2 / t ^ 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hL)⟩
  have hr₀ : ∀ f, 0 ≤ r f := fun f => (hr f).le
  let test (k : E → ℕ) (a : ℕ) := if s ≤ (a : ℝ) then desigWeight G r n e k else 0
  have hb (k a) : test k a ∈ Set.Icc 0 (∑ f, r f) := by
    unfold test
    split
    · exact ⟨desigWeight_nonneg .., (desigWeight_le_edgeCrossingRate G hr₀ n e k).trans
        (edgeCrossingRate_le_sum G hr₀ _ e)⟩
    · exact ⟨le_rfl, sum_nonneg fun f _ => hr₀ f⟩
  let total (x : CountPair E) := x.1 + x.2
  let root (x : CountPair E) := clusterSet G (total x) ⟦u₂⟧
  let outside (A : Finset V) (k : E → ℕ) (ξ : {f // f ∉ incEdges G A} → ℕ) :=
    test k (clusterAtoms (exterior G A) ξ ⟦u₁⟧)
  let scan (A : Finset V) (x : CountPair E) := outside A (total x) (fun f => x.1 f.val)
  let full (x : CountPair E) := test (total x) (clusterAtoms G x.1 ⟦u₁⟧)
  have hs := hasSum_pairWeight_mul ht hr₀ (fun x => scan (root x) x) fun _ => hb _ _
  have hf := hasSum_pairWeight_mul ht hr₀ full fun _ => hb _ _
  have hp := hasSum_by_exposure G u₂ total (fun A x => pairWeight t r x * scan A x) hs
  refine le_trans (le_of_eq (HasSum.tsum_eq (hp.congr_fun ?_))) (hasSum_le ?_ hs hf)
  · rintro ⟨A, κ⟩
    dsimp only
    split
    · exact (thinned_fibre_eq ht hr₀ G A κ (outside A) fun _ _ => hb _ _).symm
    · rfl
  · intro x
    refine mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg ht hr₀ x)
    change scan (root x) x ≤ full x
    unfold scan outside full test
    split_ifs with hsmall hlarge
    · exact le_rfl
    · exact (hlarge (hsmall.trans (Nat.cast_le.2
        (clusterAtoms_exterior_le G (root x) x.1 u₁)))).elim
    · exact desigWeight_nonneg ..
    · exact le_rfl

end Percolation.CrossingRate
