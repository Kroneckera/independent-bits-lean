/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Dichotomy
public import PosetLaws.Laws.TwoLevels

/-!
# Three levels of diamonds: two levels at a time are not enough

`threeLaw` is the law on the tower of three diamonds under which the two up-sets above the side
points of each level are independent, with the probabilities `21/25`, `9/25`, `1/25` on the levels
from bottom to top (`setCov_threeLaw`, `sum_sideSet_threeLaw`). It is associated
(`isAssociated_threeLaw`).

* If one level is forgotten, that is, if its diamond is shrunk to one point (`Tower.forget`), then
  the image of `threeLaw` is the law of an increasing map of independent bits
  (`pushMass_forget_threeLaw_mem`).
* `threeLaw` itself is not a limit of such laws (`threeLaw_notMem_closure`). Proof: cut the two
  lower levels and the two upper levels into four pieces. The probabilities of the pieces are
  forced (`eq_of_square`), and two pieces above and two pieces below one event of the middle level
  violate the inequality of the double diamond.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

/-- Forgetting the level `l` of a tower: the diamond of this level is shrunk to one point. -/
def PosetLaws.Tower.forget {k : ℕ} (l : Fin (k + 1)) : Tower (k + 1) → Tower k
  | .node i => .node (l.predAbove i)
  | .side i e => if h : i = l then .node l else
      .side ⟨if (i : ℕ) < l then i else i - 1, by
        have h1 := i.isLt
        have h2 := l.isLt
        have h3 : (i : ℕ) ≠ l := fun h' => h (Fin.ext h')
        split_ifs <;> omega⟩ e

namespace PosetLaws.Laws

open Finset BernoulliCube

/-! ### The law -/

/-- The law `(16; 84, 84; 72; 144, 144; 32; 24, 24; 1) / 625` on the tower of three diamonds, from
bottom to top. -/
noncomputable def threeLaw : Tower 3 → ℝ
  | .node i => ![16, 72, 32, 1] i / 625
  | .side i _ => ![84, 144, 24] i / 625

/-- The probabilities of the events of the three levels. -/
noncomputable def threeRate : Fin 3 → ℝ := ![21 / 25, 9 / 25, 1 / 25]

/-- `threeLaw` is a probability vector. -/
theorem threeLaw_mem_simplex : threeLaw ∈ simplex (Tower 3) := by
  constructor
  · rintro (i | ⟨i, e⟩) <;> fin_cases i <;> norm_num [threeLaw]
  · have h : (univ : Finset (Tower 3)) = {.node 0, .side 0 false, .side 0 true, .node 1,
        .side 1 false, .side 1 true, .node 2, .side 2 false, .side 2 true, .node 3} := by decide
    rw [h]
    simp [threeLaw]
    norm_num

/-- The probabilities of the up-sets above the side points under `threeLaw`. -/
theorem sum_sideSet_threeLaw (i : Fin 3) (e : Bool) :
    ∑ v ∈ sideSet i e, threeLaw v = threeRate i := by
  have h0 : ∀ e, (sideSet 0 e : Finset (Tower 3)) = {.side 0 e, .node 1, .side 1 false,
      .side 1 true, .node 2, .side 2 false, .side 2 true, .node 3} := by decide
  have h1 : ∀ e, (sideSet 1 e : Finset (Tower 3)) = {.side 1 e, .node 2, .side 2 false,
      .side 2 true, .node 3} := by decide
  have h2 : ∀ e, (sideSet 2 e : Finset (Tower 3)) = {.side 2 e, .node 3} := by decide
  fin_cases i
  · simp only [Fin.zero_eta, h0]
    simp [threeLaw, threeRate]
    norm_num
  · simp only [Fin.mk_one, h1]
    simp [threeLaw, threeRate]
    norm_num
  · simp only [Fin.reduceFinMk, h2]
    simp [threeLaw, threeRate]
    norm_num

/-- Under `threeLaw` the two up-sets above the side points of each level are independent. -/
theorem setCov_threeLaw (i : Fin 3) :
    setCov threeLaw (sideSet i false) (sideSet i true) = 0 := by
  have h0 : (sideSet 0 false ∩ sideSet 0 true : Finset (Tower 3)) = {.node 1, .side 1 false,
      .side 1 true, .node 2, .side 2 false, .side 2 true, .node 3} := by decide
  have h1 : (sideSet 1 false ∩ sideSet 1 true : Finset (Tower 3)) = {.node 2, .side 2 false,
      .side 2 true, .node 3} := by decide
  have h2 : (sideSet 2 false ∩ sideSet 2 true : Finset (Tower 3)) = {.node 3} := by decide
  rw [setCov, sum_sideSet_threeLaw, sum_sideSet_threeLaw]
  fin_cases i
  · simp only [Fin.zero_eta, h0]
    simp [threeLaw, threeRate]
    norm_num
  · simp only [Fin.mk_one, h1]
    simp [threeLaw, threeRate]
    norm_num
  · simp only [Fin.reduceFinMk, h2]
    simp [threeLaw, threeRate]
    norm_num

/-- `threeLaw` is associated. -/
theorem isAssociated_threeLaw : IsAssociated threeLaw := by
  rw [isAssociated_iff_of_rank (r := Tower.rank) (fun _ _ => Tower.le_iff) (by decide)
    threeLaw_mem_simplex]
  rintro (i | ⟨i, e⟩) (j | ⟨j, e'⟩) h hne <;> simp only [Tower.rank] at h
  · exact absurd (congrArg Tower.node (Fin.ext (by omega))) hne
  · omega
  · omega
  · obtain rfl : i = j := Fin.ext (by omega)
    have h1 := setCov_threeLaw i
    cases e <;> cases e'
    · exact absurd rfl hne
    · exact h1.ge
    · exact ((setCov_comm _ _ _).trans h1).ge
    · exact absurd rfl hne

/-! ### One level is forgotten -/

/-- The events of the other two levels stay as they are. -/
theorem filter_forget_mem_sideSet : ∀ (l : Fin 3) (j : Fin 2) (e : Bool),
    (univ.filter fun v : Tower 3 => Tower.forget l v ∈ sideSet j e) =
      sideSet (l.succAbove j) e := by
  decide

/-- **If one level is forgotten**, the image of `threeLaw` is the law of an increasing map of
independent bits. -/
theorem pushMass_forget_threeLaw_mem (l : Fin 3) :
    pushMass (Tower.forget l) threeLaw ∈ finiteImageLaws (Tower 2) := by
  have hsum : ∀ j e, ∑ v ∈ sideSet j e, pushMass (Tower.forget l) threeLaw v =
      threeRate (l.succAbove j) := fun j e => by
    rw [sum_mem_pushMass, filter_forget_mem_sideSet, sum_sideSet_threeLaw]
  have hcov : ∀ j, setCov (pushMass (Tower.forget l) threeLaw) (sideSet j false)
      (sideSet j true) = 0 := fun j => by
    rw [setCov_pushMass, filter_forget_mem_sideSet, filter_forget_mem_sideSet, setCov_threeLaw]
  have h : (∃ t : Bool → Bool → ℝ, _) ↔ _ := (tfae_two_independent_pairs
    (pushMass_mem_simplex threeLaw_mem_simplex (Tower.forget l)) (hcov 0) (hcov 1)).out 3 1
  refine h.1 ⟨fun _ _ => ![1 / 5, 1 / 5, 3 / 5] l, fun _ _ => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases l <;> norm_num
  · rw [hsum]
    fin_cases l <;> simp [threeRate, Fin.succAbove] <;> norm_num
  · rw [hsum]
    fin_cases l <;> simp [threeRate, Fin.succAbove] <;> norm_num

/-! ### The law itself -/

/-- If the rows of a square of numbers satisfy `(1 - s)² ≤ (1 - t i 0) (1 - t i 1)` and the
columns `s² ≤ t 0 j * t 1 j`, then all four numbers are equal to `s`. -/
theorem eq_of_square {t : Bool → Bool → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ i j, t i j ∈ Set.Icc (0 : ℝ) 1)
    (hrow : ∀ i, (1 - s) ^ 2 ≤ (1 - t i false) * (1 - t i true))
    (hcol : ∀ j, s ^ 2 ≤ t false j * t true j) (i j : Bool) : t i j = s := by
  -- the arithmetic and the geometric mean
  have amgm : ∀ {x y c : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ c → c ^ 2 ≤ x * y → 2 * c ≤ x + y :=
    fun {x y c} hx hy hc h => by
      refine (abs_le_of_sq_le_sq' ?_ (add_nonneg hx hy)).2
      linarith [sq_nonneg (x - y)]
  have hr := fun i => amgm (sub_nonneg.2 (ht i false).2) (sub_nonneg.2 (ht i true).2)
    (sub_nonneg.2 hs.2) (hrow i)
  have hc := fun j => amgm (ht false j).1 (ht true j).1 hs.1 (hcol j)
  have hsum : t i false + t i true = 2 * s := by
    have h1 := hr false
    have h2 := hr true
    have h3 := hc false
    have h4 := hc true
    cases i <;> linarith
  have hdiff : (t i false - t i true) ^ 2 ≤ 0 := by
    have h1 := hrow i
    have h2 : t i true = 2 * s - t i false := by linarith
    rw [h2] at h1 ⊢
    linarith
  have h0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hdiff (sq_nonneg _))
  cases j <;> linarith

/-- **A second double diamond.** Let `A i`, `B j` be two independent pairs as in the four pieces,
whose probabilities force all four pieces to have the probability `s`. Let `T i` be two independent
up-sets that contain the event `A 0`. Then the pieces between the `B j` and `A 0`, together with the
`T i`, satisfy the inequality of the double diamond:
`μ(neither T 0 nor T 1) ^ (1/4) + (s²) ^ (1/4) ≤ 1`. -/
theorem rpow_add_rpow_le_one_of_square {R : Type*} [Fintype R] [DecidableEq R] [PartialOrder R]
    [MeasurableSpace R] {μ : R → ℝ} (hμ : μ ∈ closure (finiteImageLaws R)) {A B T : Bool → Finset R}
    (hA : ∀ i, IsUpperSet (A i : Set R)) (hB : ∀ j, IsUpperSet (B j : Set R))
    (hT : ∀ i, IsUpperSet (T i : Set R)) (hBA : ∀ i j, ∑ v ∈ B j \ A i, μ v = 0)
    (hAA : setCov μ (A false) (A true) = 0) (hBB : setCov μ (B false) (B true) = 0)
    (hTT : setCov μ (T false) (T true) = 0) (hAT : ∀ i, ∑ v ∈ A false \ T i, μ v = 0) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hAs : ∀ i, (1 - s) ^ 2 ≤ 1 - ∑ v ∈ A i, μ v)
    (hBs : ∀ j, s ^ 2 ≤ ∑ v ∈ B j, μ v) :
    (∑ v ∈ (T false ∪ T true)ᶜ, μ v) ^ (1 / 4 : ℝ) + (s ^ 2) ^ (1 / 4 : ℝ) ≤ 1 := by
  obtain ⟨μ', hμ', hfst, hbet, hrow, hcol⟩ := exists_four_pieces hμ hA hB hBA hAA hBB
  obtain ⟨hr, hc⟩ := piece_probabilities hμ' hfst hbet hrow hcol
  have ht := eq_of_square hs (fun i j => ⟨sum_nonneg_of_mem_closure hμ' (bitSet R (i, j)),
    sum_le_one_of_mem_closure hμ' _⟩) (fun i => (hAs i).trans (hr i)) fun j => (hBs j).trans (hc j)
  have hnn := nonneg_of_mem_closure hμ'
  have key := rpow_add_rpow_le_one_of_independent_pairs hμ' (A := fun i => T i ×ˢ univ)
    (B := fun j => bitSet R (false, j)) (fun i => isUpperSet_product_univ (hT i))
    (fun j => isUpperSet_bitSet _) (fun i j => sum_eq_zero fun r hr => by
      obtain ⟨v, z⟩ := r
      simp only [mem_sdiff, mem_bitSet, mem_product, mem_univ, and_true] at hr
      by_contra h
      -- the point has positive mass under the marginal, too
      have h1 : 0 < μ v := by
        rw [← hfst, pushMass_apply]
        exact sum_pos' (fun r _ => hnn r) ⟨(v, z), by simp, (hnn _).lt_of_ne' h⟩
      have h2 := (sum_eq_zero_iff_of_nonneg fun v _ => nonneg_of_mem_closure hμ v).1 (hAT i) v
        (mem_sdiff.2 ⟨(hbet false j v z h).2 hr.1, hr.2⟩)
      exact h1.ne' h2) ((setCov_product_univ hfst _ _).trans hTT) (hrow false)
  have h1 : ((T false ×ˢ (univ : Finset (Bool × Bool → Bool))) ∪ T true ×ˢ univ)ᶜ =
      (T false ∪ T true)ᶜ ×ˢ univ := by
    ext r
    simp
  rwa [h1, sum_product_univ hfst, sub_eq_zero.1 (hrow false), ht false false, ht false true,
    ← sq] at key

/-- **Three levels**: `threeLaw` is not a limit of laws of increasing maps of independent bits,
although it becomes a law of this kind if any one of its levels is forgotten. -/
theorem threeLaw_notMem_closure : threeLaw ∉ closure (finiteImageLaws (Tower 3)) := by
  intro hν
  have hnest : ∀ {i j : Fin 3}, i < j → ∀ e e', (sideSet j e' : Finset (Tower 3)) ⊆ sideSet i e :=
    fun hij e e' v hv => by
      rw [mem_sideSet] at hv ⊢
      exact (Tower.side_le_side_iff.2 (Or.inl hij)).trans hv
  -- the four pieces between the middle and the lower level
  obtain ⟨μ, hμ, hfst, hbet, hrow, hcol⟩ := exists_four_pieces hν (isUpperSet_sideSet 0)
    (isUpperSet_sideSet 1) (fun i j => by
      rw [sdiff_eq_empty_iff_subset.2 (hnest (by decide) i j), sum_empty])
    (setCov_threeLaw 0) (setCov_threeLaw 1)
  obtain ⟨hr, hc⟩ := piece_probabilities hμ hfst hbet hrow hcol
  simp only [sum_sideSet_threeLaw] at hr hc
  have ht := eq_of_square (s := 3 / 5) (by norm_num)
    (fun i j => ⟨sum_nonneg_of_mem_closure hμ (bitSet _ (i, j)), sum_le_one_of_mem_closure hμ _⟩)
    (fun i => (by norm_num [threeRate] : _ ≤ 1 - threeRate 0).trans (hr i))
    fun j => (by norm_num [threeRate] : _ ≤ threeRate 1).trans (hc j)
  -- two of them lie above the first event of the middle level
  have key := rpow_add_rpow_le_one_of_square hμ (A := fun i => sideSet 1 i ×ˢ univ)
    (B := fun j => sideSet 2 j ×ˢ univ) (T := fun i => bitSet _ (i, false)) (s := 1 / 5)
    (fun i => isUpperSet_product_univ (isUpperSet_sideSet 1 i))
    (fun j => isUpperSet_product_univ (isUpperSet_sideSet 2 j)) (fun i => isUpperSet_bitSet _)
    (fun i j => by
      rw [sdiff_eq_empty_iff_subset.2 (product_subset_product (hnest (by decide) i j) subset_rfl),
        sum_empty])
    ((setCov_product_univ hfst _ _).trans (setCov_threeLaw 1))
    ((setCov_product_univ hfst _ _).trans (setCov_threeLaw 2)) (hcol false)
    (fun i => sum_eq_zero fun r hr => by
      simp only [mem_sdiff, mem_product, mem_univ, and_true, mem_bitSet] at hr
      by_contra h
      exact hr.2 ((hbet i false r.1 r.2 h).1 hr.1)) (by norm_num)
    (fun i => by rw [sum_product_univ hfst, sum_sideSet_threeLaw]; norm_num [threeRate])
    fun j => by rw [sum_product_univ hfst, sum_sideSet_threeLaw]; norm_num [threeRate]
  have h1 : ∑ r ∈ (bitSet (Tower 3) (false, false) ∪ bitSet (Tower 3) (true, false))ᶜ, μ r =
      4 / 25 := by
    have e1 := sum_add_sum_compl (bitSet (Tower 3) (false, false) ∪ bitSet _ (true, false)) μ
    have e2 := sum_union_inter (s₁ := bitSet (Tower 3) (false, false))
      (s₂ := bitSet (Tower 3) (true, false)) (f := μ)
    rw [sub_eq_zero.1 (hcol false), ht false false, ht true false] at e2
    rw [sum_eq_one_of_mem_closure hμ] at e1
    linarith
  have h2 : (1 / 5 : ℝ) ^ 2 = 1 / 25 := by norm_num
  rw [h1, h2] at key
  linarith [one_lt_rpow_add_rpow]

end PosetLaws.Laws
