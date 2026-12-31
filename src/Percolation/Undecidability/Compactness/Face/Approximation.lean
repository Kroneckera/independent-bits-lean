/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.Semiconvex
public import Percolation.Law.ImageLaws
public import Percolation.Law.Separation
public import Percolation.Law.TwoValues
public import Percolation.Undecidability.Faces
public import Percolation.Undecidability.Compactness.Approximation
public import Percolation.Undecidability.Compactness.Net

/-!
# Semiconvex approximation on coordinate faces

A penalty tending to infinity enforces vanishing mass. One compactness argument
handles both rank-bounded and unrestricted hyperedges.
See `GUIDE.md` §10, approximation of terminal laws.
-/

@[expose] public section

open BernoulliCube Finset Filter PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Topology

namespace Percolation

section Defs

variable {P T : Type*}

/-- The coordinate zero face of vectors vanishing on `E`. -/
def zeroFace (E : Set P) : Set (P → ℝ) :=
  {μ | ∀ π ∈ E, μ π = 0}

/-- Membership in `zeroFace`. -/
@[simp] theorem mem_zeroFace {E : Set P} {μ : P → ℝ} : μ ∈ zeroFace E ↔ ∀ π ∈ E, μ π = 0 :=
  Iff.rfl

/-- For a nonnegative vector on a finite type, membership in `zeroFace E` is equivalent to
`lawProb μ E = 0`. -/
theorem mem_zeroFace_iff_lawProb_eq_zero [Fintype T] {E : Set T} {μ : T → ℝ}
    (hμ : ∀ π, 0 ≤ μ π) : μ ∈ zeroFace E ↔ lawProb μ E = 0 :=
  (lawProb_eq_zero_iff hμ).symm

/-- Every zero face is closed. -/
theorem isClosed_zeroFace (E : Set P) : IsClosed (zeroFace E) := by
  have : zeroFace E = ⋂ π ∈ E, {μ : P → ℝ | μ π = 0} := by
    ext μ; simp [zeroFace]
  rw [this]
  exact isClosed_biInter fun π _ => isClosed_eq (continuous_apply π) continuous_const


/-- An empty list of zero coordinates gives the whole space. -/
@[simp] theorem zeroFace_empty : zeroFace (∅ : Set P) = Set.univ := by
  ext; simp

/-- Requiring both sets of coordinates to vanish amounts to intersecting faces. -/
@[simp] theorem zeroFace_union (E F : Set P) : zeroFace (E ∪ F) = zeroFace E ∩ zeroFace F := by
  ext μ; simp [or_imp, forall_and]

/-- More zero coordinates specify a smaller face. -/
theorem zeroFace_anti : Antitone (zeroFace (P := P)) :=
  fun _ _ h _ hμ π hπ => hμ π (h hπ)

end Defs

/-- The probability simplex is convex. -/
theorem convex_simplex (P : Type*) [Fintype P] : Convex ℝ (simplex P) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
    mul_one]
  exact hab
section Semiconvex

/-- Every law of `randomRankLaws T k m` lies in `simplex (Setoid T)`. -/
theorem randomRankLaws_subset_simplex {T : Type*} [Finite T] (k m : ℕ) :
    randomRankLaws T k m ⊆ simplex (Setoid T) := fun _ ⟨_, _, G, p, _, hp, _, h⟩ =>
  h ▸ ⟨fun π => G.termLaw_nonneg _ hp π, G.sum_termLaw_eq_one _ p⟩

/-- Every law of `closure (rankLaws T k)` lies in `simplex (Setoid T)`. -/
theorem closure_rankLaws_subset_simplex {T : Type*} [Finite T] (k : ℕ) :
    closure (rankLaws T k) ⊆ simplex (Setoid T) :=
  (closure_mono (rankLaws_subset_hyperLaws T k)).trans <|
    (closure_mono (hyperLaws_subset_finiteImageLaws T)).trans closure_finiteImageLaws_subset_simplex

/-- Every law of `closure (hyperLaws T)` lies in `simplex (Setoid T)`. -/
theorem closure_hyperLaws_subset_simplex {T : Type*} [Finite T] :
    closure (hyperLaws T) ⊆ simplex (Setoid T) :=
  (closure_mono (hyperLaws_subset_finiteImageLaws T)).trans closure_finiteImageLaws_subset_simplex

variable {T : Type*} [Fintype T]

omit [Fintype T] in
/-- A continuous function attains its maximum on a nonempty compact set. -/
private theorem exists_isMaxOn_sSup {Q : Set (Setoid T → ℝ)} (hQ : IsCompact Q)
    (hne : Q.Nonempty) {g : (Setoid T → ℝ) → ℝ} (hgc : Continuous g) :
    ∃ ν ∈ Q, g ν = sSup (g '' Q) ∧ ∀ μ ∈ Q, g μ ≤ g ν := by
  obtain ⟨ν, hν, hmax⟩ := hQ.exists_isMaxOn hne hgc.continuousOn
  refine ⟨ν, hν, ?_, fun μ hμ => hmax hμ⟩
  refine le_antisymm (le_csSup (hQ.image hgc).bddAbove ⟨ν, hν, rfl⟩) ?_
  exact csSup_le (hne.image _) fun _ ⟨μ, hμ, h⟩ => h ▸ hmax hμ

/-- The number of ordered pairs of different points is twice the number of unordered pairs. -/
private theorem half_card_offDiag_eq_choose :
    1 / 2 * (#(univ : Finset T).offDiag : ℝ) = (Fintype.card T).choose 2 := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_choose_two, card_univ]
  push_cast
  ring

/-- **Removal of one random hyperedge for a semiconvex function**, hyperedges of at most `k`
members. -/
theorem WeightedInfluenceBound.sSup_randomRankLaws_le_choose {M : ℕ → ℝ}
    (hI : WeightedInfluenceBound T M) {L : ℝ} (hL : 0 ≤ L) {g : (Setoid T → ℝ) → ℝ}
    (hgc : Continuous g) (hg : IsSemiconvexOn L g (simplex (Setoid T))) (k m : ℕ) :
    sSup (g '' randomRankLaws T k (m + 1)) ≤ sSup (g '' randomRankLaws T k m) +
      L * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 := by
  obtain ⟨ν, hν, hνS, hνmax⟩ := exists_isMaxOn_sSup (isCompact_randomRankLaws k (m + 1))
    (randomRankLaws_nonempty T k (m + 1)) hgc
  rw [← hνS]
  obtain ⟨h, r, G, p, hG, hp, hpm, rfl⟩ := hν
  rcases Nat.lt_or_ge #(randomEdges p) (m + 1) with hlt | hge
  · have hmem : G.termLaw Sum.inl p ∈ randomRankLaws T k m :=
      ⟨h, r, G, p, hG, hp, Nat.lt_succ_iff.1 hlt, rfl⟩
    have hle : g (G.termLaw Sum.inl p) ≤ sSup (g '' randomRankLaws T k m) :=
      le_csSup ((isCompact_randomRankLaws k m).image hgc).bddAbove ⟨_, hmem, rfl⟩
    have hnn : 0 ≤ L * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 :=
      mul_nonneg (mul_nonneg hL (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hcard : #(randomEdges p) = m + 1 := le_antisymm hpm hge
  have hs0 (i : Fin r) : 0 ≤ min (p i) (1 - p i) := le_min (hp i).1 (sub_nonneg.2 (hp i).2)
  have hI0 (i : Fin r) (x : T × T) :
      0 ≤ influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i :=
    influence_nonneg hp (G.isUpperSet_setOf_conn _ _).monotone_indicator_one i
  let q (i : Fin r) : ℝ := 1 / 2 * ∑ x ∈ (univ : Finset T).offDiag,
    influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i
  have hq0 (i : Fin r) : 0 ≤ q i :=
    mul_nonneg one_half_pos.le (sum_nonneg fun x _ => hI0 i x)
  have hB : ∑ i ∈ randomEdges p, min (p i) (1 - p i) * q i ≤
      ((Fintype.card T).choose 2 : ℝ) * M (m + 1) := by
    calc ∑ i ∈ randomEdges p, min (p i) (1 - p i) * q i
        ≤ ∑ i, min (p i) (1 - p i) * q i :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hs0 i) (hq0 i)
      _ = 1 / 2 * ∑ x ∈ (univ : Finset T).offDiag, ∑ i, min (p i) (1 - p i) *
            influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i := by
          simp only [q, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
      _ ≤ 1 / 2 * ∑ _x ∈ (univ : Finset T).offDiag, M (m + 1) := by
          gcongr with x _
          exact hcard ▸ hI h r G p hp x.1 x.2
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, half_card_offDiag_eq_choose]
  obtain ⟨i, hi, hiB⟩ := exists_le_of_sum_le (card_pos.1 (by omega : 0 < #(randomEdges p)))
    (f := fun i => min (p i) (1 - p i) * q i)
    (g := fun _ => ((Fintype.card T).choose 2 : ℝ) * M (m + 1) / (m + 1 : ℕ)) (by
      rwa [sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ (by exact_mod_cast m.succ_ne_zero)])
  have haff (τ : ℝ) := G.termLaw_update_eq_add_smul_lawDiff Sum.inl p i τ
  have hx : G.termLaw Sum.inl (Function.update p i 0) + p i • G.lawDiff Sum.inl p i =
      G.termLaw Sum.inl p := by rw [← haff, Function.update_eq_self]
  have hend (t : ℝ) (ht : t = 0 ∨ t = 1) :
      G.termLaw Sum.inl (Function.update p i t) ∈ randomRankLaws T k m :=
    ⟨h, r, G, _, hG, hp.update i (by rcases ht with rfl | rfl <;> simp),
      (card_le_card (randomEdges_update_subset_erase p i ht)).trans
        (by rw [card_erase_of_mem hi]; omega), rfl⟩
  have hmemseg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      G.termLaw Sum.inl (Function.update p i τ) ∈ randomRankLaws T k (m + 1) :=
    ⟨h, r, G, _, hG, hp.update i ⟨hτ.1, hτ.2⟩,
      (card_le_card (randomEdges_update_subset p i τ)).trans (by rwa [insert_eq_of_mem hi]), rfl⟩
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      G.termLaw Sum.inl (Function.update p i 0) + τ • G.lawDiff Sum.inl p i ∈ simplex (Setoid T) :=
    fun τ hτ => by
      rw [← haff τ]
      exact randomRankLaws_subset_simplex k (m + 1) (hmemseg τ hτ)
  have hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      g (G.termLaw Sum.inl (Function.update p i 0) + τ • G.lawDiff Sum.inl p i) ≤
        g (G.termLaw Sum.inl (Function.update p i 0) + p i • G.lawDiff Sum.inl p i) :=
    fun τ hτ => by
      rw [hx, ← haff τ]
      exact hνmax _ (hmemseg τ hτ)
  have hpi : p i ∈ Set.Ioo (0 : ℝ) 1 := (mem_randomEdges_iff_of_isBias hp).1 hi
  have hmaxE := le_max_endpoints_of_isSemiconvexOn hg hpi hseg hmax
  rw [hx] at hmaxE
  have hS0 : g (G.termLaw Sum.inl (Function.update p i 0)) ≤ sSup (g '' randomRankLaws T k m) :=
    le_csSup ((isCompact_randomRankLaws k m).image hgc).bddAbove ⟨_, hend 0 (.inl rfl), rfl⟩
  have h1 : G.termLaw Sum.inl (Function.update p i 1) =
      G.termLaw Sum.inl (Function.update p i 0) + G.lawDiff Sum.inl p i := by
    rw [haff 1, one_smul]
  have hS1 : g (G.termLaw Sum.inl (Function.update p i 0) + G.lawDiff Sum.inl p i) ≤
      sSup (g '' randomRankLaws T k m) := by
    rw [← h1]
    exact le_csSup ((isCompact_randomRankLaws k m).image hgc).bddAbove ⟨_, hend 1 (.inr rfl), rfl⟩
  have hmaxS := max_le hS0 hS1
  have h2 := mul_le_mul_of_nonneg_left (G.sum_sq_lawDiff_le Sum.inl hp i)
    (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg (min (p i) (1 - p i))))
  have hsq : L / 2 * min (p i) (1 - p i) ^ 2 * ∑ a, G.lawDiff Sum.inl p i a ^ 2 ≤
      L * (min (p i) (1 - p i) * q i) ^ 2 := by
    calc L / 2 * min (p i) (1 - p i) ^ 2 * ∑ a, G.lawDiff Sum.inl p i a ^ 2
        ≤ L / 2 * min (p i) (1 - p i) ^ 2 * (2 * q i ^ 2) := h2
      _ = L * (min (p i) (1 - p i) * q i) ^ 2 := by ring
  have hsq2 : (min (p i) (1 - p i) * q i) ^ 2 ≤
      (((Fintype.card T).choose 2 : ℝ) * M (m + 1) / (m + 1 : ℕ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (hs0 i) (hq0 i)) hiB 2
  have hsq3 : L * (min (p i) (1 - p i) * q i) ^ 2 ≤
      L * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 := by
    have e : (((Fintype.card T).choose 2 : ℝ) * M (m + 1) / (m + 1 : ℕ)) ^ 2 =
        ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hsq2 hL
    rw [e] at this
    linarith
  linarith [hmaxE, hmaxS, hsq, hsq3]

omit [Fintype T] in
/-- A point of `closure (rankLaws T k)` is approximated by `randomRankLaws T k M` for arbitrarily
large `M`, so `g z - sSup (g '' randomRankLaws T k M)` takes arbitrarily small values. -/
private theorem exists_sub_sSup_randomRankLaws_lt [Finite T] {k : ℕ} {g : (Setoid T → ℝ) → ℝ}
    (hgc : Continuous g) {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k))
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ M, N ≤ M ∧ g z - sSup (g '' randomRankLaws T k M) < ε := by
  let _ := Fintype.ofFinite T
  obtain ⟨ν, hνg, hν⟩ := mem_closure_iff.1 hz {ν | g z - g ν < ε}
    (isOpen_lt (continuous_const.sub hgc) continuous_const) (by simpa using hε)
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hν
  refine ⟨max N #(randomEdges p), le_max_left _ _, ?_⟩
  have hmem : G.termLaw Sum.inl p ∈ randomRankLaws T k (max N #(randomEdges p)) :=
    ⟨h, m, G, p, hG, hp, le_max_right _ _, rfl⟩
  have hle : g (G.termLaw Sum.inl p) ≤ sSup (g '' randomRankLaws T k (max N #(randomEdges p))) :=
    le_csSup ((isCompact_randomRankLaws k _).image hgc).bddAbove ⟨_, hmem, rfl⟩
  linarith [show g z - g (G.termLaw Sum.inl p) < ε from hνg]

/-- **Power-rate semiconvex approximation** for `rankLaws T k`: if `g` is continuous and
`L`-semiconvex on the simplex (`L ≥ 0`), and `M m = C m ^ γ` (`γ < 1 / 2`) bounds the weighted
influences, then for every `z ∈ closure (rankLaws T k)` and `N ≥ 1`, some
`y ∈ randomRankLaws T k N` satisfies
`g z ≤ g y + L * (|T| choose 2)² * C² * N ^ (2 γ - 1) / (1 - 2 γ)`. -/
theorem WeightedInfluenceBound.exists_mem_randomRankLaws_sub_le_rpow {C γ L : ℝ}
    (hI : WeightedInfluenceBound T fun m => C * (m : ℝ) ^ γ) (hγ : γ < 1 / 2) (hL : 0 ≤ L)
    {g : (Setoid T → ℝ) → ℝ} (hgc : Continuous g) (hg : IsSemiconvexOn L g (simplex (Setoid T)))
    (k : ℕ) {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k)) :
    ∃ y ∈ randomRankLaws T k N, g z ≤ g y +
      L * ((Fintype.card T).choose 2 : ℝ) ^ 2 * C ^ 2 * (N : ℝ) ^ (2 * γ - 1) / (1 - 2 * γ) := by
  obtain ⟨y, hy, hyEq, -⟩ := exists_isMaxOn_sSup (isCompact_randomRankLaws k N)
    (randomRankLaws_nonempty T k N) hgc
  refine ⟨y, hy, ?_⟩
  have hstep : ∀ m : ℕ, (g z - sSup (g '' randomRankLaws T k m)) ≤
      (g z - sSup (g '' randomRankLaws T k (m + 1))) +
        (L * ((Fintype.card T).choose 2 : ℝ) ^ 2 * C ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ (2 * γ - 2) := fun m => by
    have h1 := hI.sSup_randomRankLaws_le_choose hL hgc hg k m
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
    have hpow : (C * ((m + 1 : ℕ) : ℝ) ^ γ / (m + 1 : ℕ)) ^ 2 =
        C ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * γ - 2) := by
      rw [mul_div_assoc, mul_pow, div_pow, ← Real.rpow_mul_natCast hm.le, Real.rpow_sub hm,
        mul_comm 2 γ, Nat.cast_ofNat, Real.rpow_ofNat]
    rw [hpow] at h1
    linarith
  have hbound := le_of_step_of_frequently_lt
    (f := fun m => g z - sSup (g '' randomRankLaws T k m)) hγ (by positivity) hstep
    (fun _ hε M => exists_sub_sSup_randomRankLaws_lt hgc hz hε M) hN
  rw [← hyEq] at hbound
  linarith

/-- The explicit squared Euclidean rate constant for `T` and `N` random hyperedges:
`((3 * 10 ^ 15 / 4) * (|T| choose 2) * N ^ (-10 ^ (-30))) ^ 2`. -/
noncomputable def faceRateSq (T : Type*) [Fintype T] (N : ℕ) : ℝ :=
  (3 * 10 ^ 15 / 4 * (Fintype.card T).choose 2 * (N : ℝ) ^ (-(1 / 10 ^ 30) : ℝ)) ^ 2

/-- `faceRateSq T N` is nonnegative. -/
theorem faceRateSq_nonneg (T : Type*) [Fintype T] (N : ℕ) : 0 ≤ faceRateSq T N :=
  sq_nonneg _

/-- `faceRateSq T N` matches the `C = 3/4, γ = 1/2 - 10^(-30)` power-rate expression for `L = 2`. -/
theorem two_mul_rate_eq_faceRateSq (T : Type*) [Fintype T] {N : ℕ} (hN : 0 < N) :
    2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 2 *
        (N : ℝ) ^ (2 * (1 / 2 - 1 / 10 ^ 30) - 1 : ℝ) /
      (1 - 2 * (1 / 2 - 1 / 10 ^ 30)) = faceRateSq T N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold faceRateSq
  rw [mul_pow, ← Real.rpow_mul_natCast hN'.le,
    show (2 * (1 / 2 - 1 / 10 ^ 30) - 1 : ℝ) = -(1 / 10 ^ 30) * (2 : ℕ) by push_cast; ring]
  ring

/-- **Explicit semiconvex approximation** for `rankLaws T k` with `faceRateSq`. -/
theorem exists_mem_randomRankLaws_semiconvex (T : Type) [Fintype T] {L : ℝ} (hL : 0 ≤ L)
    {g : (Setoid T → ℝ) → ℝ} (hgc : Continuous g) (hg : IsSemiconvexOn L g (simplex (Setoid T)))
    (k : ℕ) {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k)) :
    ∃ y ∈ randomRankLaws T k N, g z ≤ g y + L / 2 * faceRateSq T N := by
  obtain ⟨y, hy, hle⟩ :=
    (weightedInfluenceBound_three_quarters T).exists_mem_randomRankLaws_sub_le_rpow
    (by norm_num) hL hgc hg k hN hz
  refine ⟨y, hy, hle.trans_eq ?_⟩
  have h := two_mul_rate_eq_faceRateSq T hN
  linear_combination (L / 2) * h


/-- The same error applies to all hyperedge sizes since each individual network has finite rank. -/
theorem exists_mem_randomHyperLaws_semiconvex (T : Type) [Fintype T] {L : ℝ} (hL : 0 ≤ L)
    {g : (Setoid T → ℝ) → ℝ} (hgc : Continuous g) (hg : IsSemiconvexOn L g (simplex (Setoid T)))
    {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ} (hz : z ∈ closure (hyperLaws T)) :
    ∃ y ∈ randomHyperLaws T N, g z ≤ g y + L / 2 * faceRateSq T N := by
  obtain ⟨y, hy, -, hmax⟩ := exists_isMaxOn_sSup (isCompact_randomHyperLaws N)
    (randomHyperLaws_nonempty T N) hgc
  refine ⟨y, hy, ?_⟩
  refine closure_minimal (t := {x | g x ≤ g y + L / 2 * faceRateSq T N}) ?_
    (isClosed_le hgc continuous_const) hz
  rintro _ ⟨h, m, G, p, hp, rfl⟩
  let k := Fintype.card (T ⊕ Fin h)
  have hm : G.termLaw Sum.inl p ∈ rankLaws T k :=
    ⟨h, m, G, p, fun _ => Finset.card_le_univ _, hp, rfl⟩
  obtain ⟨x, hx, hle⟩ := exists_mem_randomRankLaws_semiconvex T hL hgc hg k hN (subset_closure hm)
  exact hle.trans (add_le_add_left (hmax x (randomRankLaws_subset_randomHyperLaws T k N hx)) _)

end Semiconvex

/-! ### Zero faces of the closure -/

section Faces

variable (T : Type*) [Finite T]

/-- Compactness step for the zero-face approximations: if a compact set `Q` of laws in the simplex
has, for every `n`, a point `y` with `∑ (y - z)² + (n + 1) lawProb y E ≤ F`, then a limit point of
these points lies in `zeroFace E` at squared distance at most `F` from `z`. -/
private theorem exists_mem_zeroFace_sq_dist_le_of_approx {Q : Set (Setoid T → ℝ)}
    (hQ : IsCompact Q) (hQs : Q ⊆ simplex (Setoid T)) {E : Set (Setoid T)} {z : Setoid T → ℝ}
    {F : ℝ}
    (happrox : ∀ n : ℕ, ∃ y ∈ Q, ∑ π, (y π - z π) ^ 2 + ((n : ℝ) + 1) * lawProb y E ≤ F) :
    ∃ y ∈ Q, y ∈ zeroFace E ∧ ∑ π, (y π - z π) ^ 2 ≤ F := by
  let _ := Fintype.ofFinite T
  choose y hyQ hyF using happrox
  obtain ⟨yl, hyl, φ, hφ, hlim⟩ := hQ.tendsto_subseq hyQ
  have hdist : ∑ π, (yl π - z π) ^ 2 ≤ F := by
    have hc : Continuous fun μ : Setoid T → ℝ => ∑ π, (μ π - z π) ^ 2 := by fun_prop
    refine le_of_tendsto' ((hc.tendsto yl).comp hlim) fun n => ?_
    have h1 := hyF (φ n)
    have h2 : 0 ≤ ((φ n : ℝ) + 1) * lawProb (y (φ n)) E :=
      mul_nonneg (by positivity) (lawProb_nonneg (hQs (hyQ (φ n))).1 E)
    simp only [Function.comp_apply]
    linarith
  have hlaw0 : lawProb yl E = 0 := by
    have hL1 : Tendsto (fun n => lawProb (y (φ n)) E) atTop (𝓝 (lawProb yl E)) :=
      ((continuous_lawProb E).tendsto yl).comp hlim
    have hbound : ∀ n, lawProb (y (φ n)) E ≤ F / ((φ n : ℝ) + 1) := fun n => by
      have h1 := hyF (φ n)
      have h2 : 0 ≤ ∑ π, (y (φ n) π - z π) ^ 2 := Finset.sum_nonneg fun π _ => sq_nonneg _
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hL2 : Tendsto (fun n : ℕ => F / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact le_antisymm (le_of_tendsto_of_tendsto' hL1 hL2 hbound)
      (lawProb_nonneg (hQs hyl).1 E)
  exact ⟨yl, hyl, (mem_zeroFace_iff_lawProb_eq_zero (hQs hyl).1).2 hlaw0, hdist⟩


/-- A uniform semiconvex approximation for a bias-stable class restricts to the zero face. -/
theorem IsBiasStable.exists_mem_zeroFace_sq_dist_le {S Q : Set (Setoid T → ℝ)}
    (hs : IsBiasStable S) (hQ : IsCompact Q) (hsub : Q ⊆ S)
    {z : Setoid T → ℝ} (hz : z ∈ closure S) {E : Set (Setoid T)} (hzE : z ∈ zeroFace E)
    {F : ℝ} (ha : ∀ g : (Setoid T → ℝ) → ℝ, Continuous g →
      IsSemiconvexOn 2 g (simplex (Setoid T)) → ∃ y ∈ Q, g z ≤ g y + F) :
    ∃ y ∈ Q, y ∈ zeroFace E ∧ ∑ π, (y π - z π) ^ 2 ≤ F := by
  have hzl := (mem_zeroFace_iff_lawProb_eq_zero (hs.nonneg_of_mem_closure hz)).1 hzE
  refine exists_mem_zeroFace_sq_dist_le_of_approx T hQ (hsub.trans (hs.subset_hyperLaws.trans
    (subset_closure.trans closure_hyperLaws_subset_simplex))) fun n => ?_
  have hgc : Continuous fun μ : Setoid T → ℝ =>
      -(∑ π, (μ π - z π) ^ 2) - ((n : ℝ) + 1) * lawProb μ E := by
    have hc : Continuous fun μ : Setoid T → ℝ => -(∑ π, (μ π - z π) ^ 2) := by fun_prop
    exact hc.sub (continuous_const.mul (continuous_lawProb E))
  obtain ⟨y, hy, hle⟩ := ha _ hgc
    (isSemiconvexOn_neg_sq_sub_lawProb (convex_simplex (Setoid T)) z ((n : ℝ) + 1) E)
  simp only [hzl, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, neg_zero, mul_zero] at hle
  exact ⟨y, hy, by linarith only [hle]⟩

end Faces

section Uniform

variable (T : Type) [Fintype T]

/-- **Quantitative approximation on a zero face** for `rankLaws T k`: every `z` in
`closure (rankLaws T k) ∩ zeroFace E` has `y ∈ randomRankLaws T k N ∩ zeroFace E` within squared
Euclidean distance `faceRateSq T N`. -/
theorem exists_mem_randomRankLaws_zeroFace_sq_dist_le (k : ℕ) {N : ℕ} (hN : 0 < N)
    (E : Set (Setoid T)) {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k))
    (hzE : z ∈ zeroFace E) :
    ∃ y ∈ randomRankLaws T k N, y ∈ zeroFace E ∧ ∑ π, (y π - z π) ^ 2 ≤ faceRateSq T N := by
  refine IsBiasStable.exists_mem_zeroFace_sq_dist_le T (isBiasStable_rankLaws T k)
    (isCompact_randomRankLaws k N) (randomRankLaws_subset_rankLaws T k N) hz hzE fun g hc hg => ?_
  simpa only [div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
    exists_mem_randomRankLaws_semiconvex T zero_le_two hc hg k hN hz

/-- **Quantitative approximation on a zero face** for `hyperLaws T`. -/
theorem exists_mem_randomHyperLaws_zeroFace_sq_dist_le {N : ℕ} (hN : 0 < N)
    (E : Set (Setoid T)) {z : Setoid T → ℝ} (hz : z ∈ closure (hyperLaws T))
    (hzE : z ∈ zeroFace E) :
    ∃ y ∈ randomHyperLaws T N, y ∈ zeroFace E ∧ ∑ π, (y π - z π) ^ 2 ≤ faceRateSq T N := by
  refine IsBiasStable.exists_mem_zeroFace_sq_dist_le T (isBiasStable_hyperLaws T)
    (isCompact_randomHyperLaws N) (randomHyperLaws_subset_hyperLaws T N) hz hzE fun g hc hg => ?_
  simpa only [div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
    exists_mem_randomHyperLaws_semiconvex T zero_le_two hc hg hN hz

/-- `faceRateSq T N` tends to `0` as `N → ∞`. -/
private theorem tendsto_faceRateSq : Tendsto (faceRateSq T) atTop (𝓝 0) := by
  set c : ℝ := 3 * 10 ^ 15 / 4 * ((Fintype.card T).choose 2 : ℝ)
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(1 / 10 ^ 30) : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 10 ^ 30)).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (c * (N : ℝ) ^ (-(1 / 10 ^ 30) : ℝ)) ^ 2)
      atTop (𝓝 ((c * 0) ^ 2)) :=
    (h1.const_mul c).pow 2
  rw [mul_zero, zero_pow two_ne_zero] at h2
  exact h2


private theorem closure_inter_face {S : Set (Setoid T → ℝ)} (E : Set (Setoid T))
    (ha : ∀ z ∈ closure S, z ∈ zeroFace E → ∀ N : ℕ, 0 < N →
      ∃ y ∈ S, y ∈ zeroFace E ∧ ∑ π, (y π - z π) ^ 2 ≤ faceRateSq T N) :
    closure S ∩ zeroFace E = closure (S ∩ zeroFace E) := by
  refine Set.Subset.antisymm (fun z ⟨hz, hzE⟩ => ?_)
    (closure_minimal (Set.inter_subset_inter_left _ subset_closure)
      (isClosed_closure.inter (isClosed_zeroFace E)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hNlt, hN1⟩ :=
    ((tendsto_faceRateSq T).eventually (gt_mem_nhds (sq_pos_of_pos hε))).and
      (Filter.eventually_ge_atTop 1) |>.exists
  obtain ⟨y, hy, hyE, hdist⟩ := ha z hz hzE N hN1
  refine ⟨y, ⟨hy, hyE⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro π
  rw [Real.dist_eq, abs_sub_comm]
  have hsq : (y π - z π) ^ 2 < ε ^ 2 :=
    (Finset.single_le_sum (fun σ _ => sq_nonneg (y σ - z σ)) (mem_univ π)).trans_lt
      (hdist.trans_lt hNlt)
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])

omit [Fintype T] in
/-- **Zero faces of the closure equal closures of zero faces** for `rankLaws T k`. -/
theorem closure_rankLaws_inter_zeroFace [Finite T] (k : ℕ) (E : Set (Setoid T)) :
    closure (rankLaws T k) ∩ zeroFace E = closure (rankLaws T k ∩ zeroFace E) := by
  let _ := Fintype.ofFinite T
  refine closure_inter_face T E fun z hz hzE N hN => ?_
  obtain ⟨y, hy, h⟩ := exists_mem_randomRankLaws_zeroFace_sq_dist_le T k hN E hz hzE
  exact ⟨y, randomRankLaws_subset_rankLaws T k N hy, h⟩

omit [Fintype T] in
/-- **Zero faces of `bondClosure` equal closures of zero faces of `bondLaws`.** -/
theorem bondClosure_inter_zeroFace [Finite T] (E : Set (Setoid T)) :
    bondClosure T ∩ zeroFace E = closure (bondLaws T ∩ zeroFace E) := by
  simpa [bondClosure, rankLaws_two] using closure_rankLaws_inter_zeroFace T 2 E

omit [Fintype T] in
/-- **Zero faces of `closure (hyperLaws T)` equal closures of zero faces of `hyperLaws T`.** -/
theorem closure_hyperLaws_inter_zeroFace [Finite T] (E : Set (Setoid T)) :
    closure (hyperLaws T) ∩ zeroFace E = closure (hyperLaws T ∩ zeroFace E) := by
  let _ := Fintype.ofFinite T
  refine closure_inter_face T E fun z hz hzE N hN => ?_
  obtain ⟨y, hy, h⟩ := exists_mem_randomHyperLaws_zeroFace_sq_dist_le T hN E hz hzE
  exact ⟨y, randomHyperLaws_subset_hyperLaws T N hy, h⟩

omit [Fintype T] in
/-- **Zero faces of `closure (siteLaws T)` equal closures of zero faces of `siteLaws T`.** -/
theorem closure_siteLaws_inter_zeroFace [Finite T] (E : Set (Setoid T)) :
    closure (siteLaws T) ∩ zeroFace E = closure (siteLaws T ∩ zeroFace E) := by
  rw [siteLaws_eq_hyperLaws]
  exact closure_hyperLaws_inter_zeroFace T E

end Uniform

end Percolation
