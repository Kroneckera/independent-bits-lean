/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ChainLaw
public import PosetLaws.Laws.Association
public import PosetLaws.Laws.BitCount
public import PosetLaws.Laws.Interpolation
public import PosetLaws.Laws.TwoRows
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite

/-!
# One common variable for two chains

Every associated law on a finite poset with two rows is the law of an increasing map of
independent bits, and one bit less than the number of points is enough
(`mem_finiteImageLawsDim_of_hasTwoRows`).

One bit decides the row. For the point in the row we use its quantile function
(`exists_quantileMap`): with nested increasing events `B θ` of probability `θ` in place of the
events `T < θ` of one uniform variable `T`, the point is the largest `c` of the chain with
`B (tail c)`, where `tail c` is the mass of the points above `c`. *The same* events are used for
both rows. Then the point of the upper row lies above the point of the lower row: otherwise an
up-set would have more weight in the lower row than in the upper one, against association
(`IsAssociated.sum_mul_sum_le`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube PosetLaws.Tools

/-- A nonempty chain in a finite poset has a least element. -/
private theorem exists_isLeast_of_isChain {Q : Type*} [Finite Q] [PartialOrder Q] {R : Set Q}
    (hR : IsChain (· ≤ ·) R) (hne : R.Nonempty) : ∃ c, IsLeast R c :=
  ((Set.toFinite R).exists_minimal hne).imp fun _ =>
    (IsChain.directedOn (r := (· ≥ ·)) hR.symm).minimal_iff_isLeast.1

variable {Q : Type*} [Fintype Q] [PartialOrder Q]

/-! ### The quantile map -/

section Quantile

open Classical in
/-- The mass of the points above `c`. -/
noncomputable def tail (μ : Q → ℝ) (c : Q) : ℝ := ∑ q with c ≤ q, μ q

/-- The tail is decreasing. -/
theorem antitone_tail {μ : Q → ℝ} (h0 : ∀ q, 0 ≤ μ q) : Antitone (tail μ) := fun c d hcd => by
  classical
  exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h => hcd.trans h)
    fun q _ _ => h0 q

/-- Two vectors that vanish outside of `R` and have the same tails at the points of `R` are
equal. -/
theorem eq_of_tail_eq {μ ν : Q → ℝ} {R : Set Q} (hμ : ∀ q ∉ R, μ q = 0) (hν : ∀ q ∉ R, ν q = 0)
    (h : ∀ c ∈ R, tail μ c = tail ν c) : μ = ν := by
  classical
  funext c
  induction c using WellFoundedGT.induction with
  | ind c ih =>
    by_cases hc : c ∈ R
    · have hs : (univ.filter fun q => c ≤ q) = insert c (univ.filter fun q => c < q) := by
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_eq_or_lt, eq_comm]
      have := h c hc
      rw [tail, tail, hs, sum_insert (by simp), sum_insert (by simp),
        sum_congr rfl fun q hq => ih q (mem_filter.1 hq).2] at this
      exact add_right_cancel this
    · rw [hμ c hc, hν c hc]

/-- The numbers in `(0, 1)` among the tails at the points of `R`: the cuts of the quantile
function. -/
noncomputable def cuts (R : Set Q) (μ : Q → ℝ) : Finset ℝ := by
  classical
  exact ((univ.filter (· ∈ R)).image (tail μ)).filter fun θ => 0 < θ ∧ θ < 1

/-- There are fewer cuts than points in the chain. -/
theorem card_cuts_lt {R : Set Q} (hR : IsChain (· ≤ ·) R) {μ : Q → ℝ} (hμ : μ ∈ simplex Q)
    (hμR : ∀ q ∉ R, μ q = 0) : #(cuts R μ) < R.ncard := by
  classical
  have hne : R.Nonempty := by
    by_contra! h
    have := hμ.2
    rw [sum_eq_zero fun q _ => hμR q (h ▸ Set.notMem_empty q)] at this
    exact zero_ne_one this
  -- the tail at the least point is `1`
  obtain ⟨c, hc⟩ := exists_isLeast_of_isChain hR hne
  have h1 : tail μ c = 1 := by
    rw [← hμ.2]
    exact sum_subset (subset_univ _) fun q _ hq => hμR q fun h => hq (by simpa using hc.2 h)
  have hcR : c ∈ univ.filter (· ∈ R) := by simpa using hc.1
  have hsub : cuts R μ ⊆ ((univ.filter (· ∈ R)).erase c).image (tail μ) := fun θ hθ => by
    simp only [cuts, mem_filter, mem_image] at hθ
    obtain ⟨⟨q, hq, rfl⟩, -, hlt⟩ := hθ
    exact mem_image_of_mem _ (mem_erase.2 ⟨fun h => hlt.ne (h ▸ h1), mem_filter.2 hq⟩)
  have hcard : R.ncard = #(univ.filter (· ∈ R)) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    simp
  rw [hcard]
  exact ((card_le_card hsub).trans card_image_le).trans_lt (card_erase_lt_of_mem hcR)

variable [DecidableEq Q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The quantile map** of a law `μ` on a chain `R`. Let the increasing events `B θ` grow with
`θ`, let them be empty for `θ ≤ 0` and certain for `θ ≥ 1`, and let `B θ` have probability `θ` at
the cuts of `μ`. Then there is an increasing map `X` of the bits into `R` with the law `μ` such
that `c ≤ X` exactly on the event `B (tail μ c)`, for every point `c` of the chain. -/
theorem exists_quantileMap {R : Set Q} (hR : IsChain (· ≤ ·) R) {μ : Q → ℝ} (hμ : μ ∈ simplex Q)
    (hμR : ∀ q ∉ R, μ q = 0) {p : ι → ℝ} {B : ℝ → Set (ι → Bool)} (hB : Monotone B)
    (hBu : ∀ θ, IsUpperSet (B θ)) (hBp : ∀ θ ∈ cuts R μ, bernProb p (B θ) = θ)
    (hB0 : ∀ θ ≤ 0, B θ = ∅) (hB1 : ∀ θ, 1 ≤ θ → B θ = Set.univ) :
    ∃ X : (ι → Bool) → Q, Monotone X ∧ (∀ x, X x ∈ R) ∧
      (∀ x, ∀ c ∈ R, c ≤ X x ↔ x ∈ B (tail μ c)) ∧ readingLaw p X = μ := by
  classical
  have hex : ∀ x : ι → Bool, ∃ m ∈ R, ∀ c ∈ R, c ≤ m ↔ x ∈ B (tail μ c) := fun x => by
    have hne : {c ∈ R | x ∈ B (tail μ c)}.Nonempty := by
      have hRne : R.Nonempty := by
        by_contra! h
        have := hμ.2
        rw [sum_eq_zero fun q _ => hμR q (h ▸ Set.notMem_empty q)] at this
        exact zero_ne_one this
      obtain ⟨c, hc⟩ := exists_isLeast_of_isChain hR hRne
      refine ⟨c, hc.1, ?_⟩
      have h1 : 1 ≤ tail μ c := by
        rw [← hμ.2]
        exact (sum_subset (subset_univ _) fun q _ hq =>
          hμR q fun h => hq (by simpa using hc.2 h)).ge
      rw [hB1 _ h1]
      trivial
    obtain ⟨m, hm⟩ := (Set.toFinite _).exists_maximal hne
    replace hm := (hR.mono (Set.sep_subset _ _)).directedOn.maximal_iff_isGreatest.1 hm
    exact ⟨m, hm.1.1, fun c hc => ⟨fun h => hB (antitone_tail hμ.1 h) hm.1.2,
      fun h => hm.2 ⟨hc, h⟩⟩⟩
  choose X hXR hX using hex
  refine ⟨X, fun x y hxy => (hX y _ (hXR x)).2 (hBu _ hxy ((hX x _ (hXR x)).1 le_rfl)), hXR, hX,
    eq_of_tail_eq (R := R) (fun q hq => ?_) hμR fun c hc => ?_⟩
  · refine (bernExp_congr p fun x => ite_eq_right fun h : X x = q =>
      hq (h ▸ hXR x)).trans (bernExp_const p 0)
  · have hpre : X ⁻¹' ((univ.filter fun q => c ≤ q : Finset Q) : Set Q) = B (tail μ c) := by
      ext x
      simpa using hX x c hc
    rw [tail, sum_readingLaw_mem, hpre]
    have h0 : 0 ≤ tail μ c := sum_nonneg fun q _ => hμ.1 q
    have h1 : tail μ c ≤ 1 := hμ.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun q _ _ => hμ.1 q
    rcases h0.eq_or_lt with h | h0
    · rw [← h, hB0 0 le_rfl, bernProb_empty]
    rcases h1.eq_or_lt with h | h1
    · rw [h, hB1 1 le_rfl, bernProb_univ]
    · exact hBp _ (mem_filter.2 ⟨mem_image_of_mem _ (by simpa using hc), h0, h1⟩)

/-- A law on a chain `R` in the poset comes from one bit less than the number of points of `R`. -/
theorem mem_finiteImageLawsDim_of_isChain [MeasurableSpace Q] {R : Set Q}
    (hR : IsChain (· ≤ ·) R) {μ : Q → ℝ} (hμ : μ ∈ simplex Q) (hμR : ∀ q ∉ R, μ q = 0) :
    μ ∈ finiteImageLawsDim Q (R.ncard - 1) := by
  obtain ⟨q, B, hq, hB, hBu, hBp, hB0, hB1⟩ :=
    exists_threshold_events (cuts R μ) fun θ hθ => (mem_filter.1 hθ).2
  obtain ⟨X, hXm, -, -, hlaw⟩ := exists_quantileMap hR hμ hμR hB hBu hBp hB0 hB1
  rw [← hlaw]
  refine readingLaw_mem_finiteImageLawsDim hq.isBias hXm ?_
  rw [Fintype.card_fin]
  exact Nat.le_sub_one_of_lt (card_cuts_lt hR hμ hμR)

end Quantile

/-! ### Two rows -/

variable [DecidableEq Q]

/-- Association compares the two parts of a poset that is divided by an up-set `R`: an up-set `W`
has at least as much weight in `R` as in the complement, relative to the masses of the parts. -/
theorem IsAssociated.sum_mul_sum_le {ν : Q → ℝ} (hν : IsAssociated ν) (h1 : ∑ v, ν v = 1)
    {R W : Finset Q} (hR : IsUpperSet (R : Set Q)) (hW : IsUpperSet (W : Set Q)) :
    (∑ v ∈ W \ R, ν v) * ∑ v ∈ R, ν v ≤ (∑ v ∈ W ∩ R, ν v) * ∑ v ∈ Rᶜ, ν v := by
  have h := hν hW hR
  have h2 := sum_inter_add_sum_sdiff W R ν
  have h3 := sum_add_sum_compl R ν
  rw [setCov, ← h2] at h
  rw [h1, ← eq_sub_iff_add_eq'] at h3
  rw [h3]
  linarith

/-- **The common variable.** Every associated law on a finite poset with two rows is the law of an
increasing map of independent bits, one less than the number of points. -/
theorem mem_finiteImageLawsDim_of_hasTwoRows [MeasurableSpace Q] (hQ : HasTwoRows Q) {ν : Q → ℝ}
    (hν : ν ∈ simplex Q) (ha : IsAssociated ν) :
    ν ∈ finiteImageLawsDim Q (Fintype.card Q - 1) := by
  classical
  obtain ⟨R, hRu, hR1, hR0⟩ := hQ
  have hcard : R.ncard + Rᶜ.ncard = Fintype.card Q := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  -- the masses of the rows
  let T : Finset Q := univ.filter (· ∈ R)
  have hT : (T : Set Q) = R := by ext q; simp [T]
  set π := ∑ v ∈ T, ν v with hπ
  have hπc : ∑ v ∈ Tᶜ, ν v = 1 - π := by
    rw [eq_sub_iff_add_eq', hπ, sum_add_sum_compl, hν.2]
  have hπ0 : 0 ≤ π := sum_nonneg fun v _ => hν.1 v
  have hπ1 : 0 ≤ 1 - π := hπc ▸ sum_nonneg fun v _ => hν.1 v
  rcases hπ0.eq_or_lt with h | hπ0
  · -- the law lives on the lower row
    refine finiteImageLawsDim_mono Q (Nat.sub_le_sub_right (by omega) 1)
      (mem_finiteImageLawsDim_of_isChain hR0 hν fun q hq => ?_)
    exact (sum_eq_zero_iff_of_nonneg fun v _ => hν.1 v).1 h.symm q (by simpa [T] using hq)
  rcases hπ1.eq_or_lt with h | hπ1
  · -- the law lives on the upper row
    refine finiteImageLawsDim_mono Q (Nat.sub_le_sub_right (by omega) 1)
      (mem_finiteImageLawsDim_of_isChain hR1 hν fun q hq => ?_)
    exact (sum_eq_zero_iff_of_nonneg fun v _ => hν.1 v).1 (hπc.trans h.symm) q
      (by simpa [T] using hq)
  -- the conditional laws of the two rows
  let μ₁ : Q → ℝ := fun q => if q ∈ R then ν q / π else 0
  let μ₀ : Q → ℝ := fun q => if q ∈ R then 0 else ν q / (1 - π)
  have hs1 : ∀ A : Finset Q, ∑ q ∈ A, μ₁ q = (∑ q ∈ A ∩ T, ν q) / π := fun A => by
    rw [← sum_filter, sum_div]
    exact sum_congr (by ext q; simp [T]) fun _ _ => rfl
  have hs0 : ∀ A : Finset Q, ∑ q ∈ A, μ₀ q = (∑ q ∈ A \ T, ν q) / (1 - π) := fun A => by
    have : ∀ q, μ₀ q = if q ∉ R then ν q / (1 - π) else 0 := fun q => by
      by_cases hq : q ∈ R <;> simp [μ₀, hq]
    simp only [this]
    rw [← sum_filter, sum_div]
    exact sum_congr (by ext q; simp [T]) fun _ _ => rfl
  have hμ₁ : μ₁ ∈ simplex Q := ⟨fun q => by
      dsimp only [μ₁]
      split_ifs
      exacts [div_nonneg (hν.1 q) hπ0.le, le_rfl], by
    rw [hs1, univ_inter, ← hπ, div_self hπ0.ne']⟩
  have hμ₀ : μ₀ ∈ simplex Q := ⟨fun q => by
      dsimp only [μ₀]
      split_ifs
      exacts [le_rfl, div_nonneg (hν.1 q) hπ1.le], by
    rw [hs0, ← compl_eq_univ_sdiff, hπc, div_self hπ1.ne']⟩
  have hμ₁R : ∀ q ∉ R, μ₁ q = 0 := fun q hq => ite_eq_right hq
  have hμ₀R : ∀ q ∉ Rᶜ, μ₀ q = 0 := fun q hq => ite_eq_left (not_not.1 hq)
  have hsplit : ∀ q, (1 - π) * μ₀ q + π * μ₁ q = ν q := fun q => by
    by_cases hq : q ∈ R
    · simp only [μ₀, μ₁, hq, ite_true]
      field_simp
      ring
    · simp only [μ₀, μ₁, hq, ite_false]
      field_simp
      ring
  -- the common nested events, and the two quantile maps
  obtain ⟨q, B, hq, hB, hBu, hBp, hB0, hB1⟩ :=
    exists_threshold_events (cuts R μ₁ ∪ cuts Rᶜ μ₀) fun θ hθ =>
      (mem_union.1 hθ).elim (fun h => (mem_filter.1 h).2) fun h => (mem_filter.1 h).2
  obtain ⟨X₁, hX₁, hX₁R, hX₁B, hlaw₁⟩ := exists_quantileMap hR1 hμ₁ hμ₁R hB hBu
    (fun θ hθ => hBp θ (mem_union_left _ hθ)) hB0 hB1
  obtain ⟨X₀, hX₀, hX₀R, hX₀B, hlaw₀⟩ := exists_quantileMap hR0 hμ₀ hμ₀R hB hBu
    (fun θ hθ => hBp θ (mem_union_right _ hθ)) hB0 hB1
  -- the upper point lies above the lower one
  have hle : ∀ x, X₀ x ≤ X₁ x := fun x => by
    by_contra hx
    let W : Finset Q := univ.filter fun v => ¬v ≤ X₁ x
    have hWu : IsUpperSet (W : Set Q) := fun v w hvw hv => by
      simp only [W, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact fun h => hv (hvw.trans h)
    have h1 : tail μ₀ (X₀ x) ≤ ∑ v ∈ W, μ₀ v :=
      sum_le_sum_of_subset_of_nonneg (fun v hv => by
        simp only [W, mem_filter, mem_univ, true_and] at hv ⊢
        exact fun h => hx (hv.trans h)) fun v _ _ => hμ₀.1 v
    have h2 : ∑ v ∈ W, μ₀ v ≤ ∑ v ∈ W, μ₁ v := by
      have := ha.sum_mul_sum_le hν.2 (R := T) (by rwa [hT]) hWu
      rw [hπc, ← hπ] at this
      rwa [hs0, hs1, div_le_div_iff₀ hπ1 hπ0]
    have hxB := hB (h1.trans h2) ((hX₀B x _ (hX₀R x)).1 le_rfl)
    rcases {v ∈ R | ¬v ≤ X₁ x}.eq_empty_or_nonempty with he | hne
    · have h3 : ∑ v ∈ W, μ₁ v = 0 := sum_eq_zero fun v hv => hμ₁R v fun hvR =>
        (Set.eq_empty_iff_forall_notMem.1 he) v ⟨hvR, (mem_filter.1 hv).2⟩
      rw [h3, hB0 0 le_rfl] at hxB
      exact hxB
    · obtain ⟨c, hc⟩ := exists_isLeast_of_isChain (hR1.mono (Set.sep_subset _ _)) hne
      refine hc.1.2 ((hX₁B x c hc.1.1).2 (hB ?_ hxB))
      have h3 : ∑ v ∈ W with ¬c ≤ v, μ₁ v = 0 := sum_eq_zero fun v hv => hμ₁R v fun hvR => by
        simp only [W, mem_filter, mem_univ, true_and] at hv
        exact hv.2 (hc.2 ⟨hvR, hv.1⟩)
      rw [tail, ← sum_filter_add_sum_filter_not W (c ≤ ·), h3, add_zero]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
        fun v _ _ => hμ₁.1 v
  -- one more bit decides the row
  have hmix : (fun v => (1 - π) * readingLaw q X₀ v + π * readingLaw q X₁ v) = ν := by
    rw [hlaw₀, hlaw₁]
    exact funext hsplit
  rw [← hmix]
  have c1 := card_cuts_lt hR1 hμ₁ hμ₁R
  have c0 := card_cuts_lt hR0 hμ₀ hμ₀R
  have cu := card_union_le (cuts R μ₁) (cuts Rᶜ μ₀)
  exact finiteImageLawsDim_mono Q (by omega)
    (mixture_mem_finiteImageLawsDim hq.isBias hX₀ hX₁ hle ⟨hπ0.le, by linarith⟩
      (Fintype.card_fin _).le)

end PosetLaws.Laws
