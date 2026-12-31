/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import PosetLaws.Laws.FourPieces
public import PosetLaws.Laws.TowerBits
public import Mathlib.Tactic.TFAE

/-!
# Two independent pairs on the tower of two diamonds

Let `ν` be a law on the tower of two diamonds such that the two up-sets `A i` above the lower side
points are independent, and so are the two up-sets `B j` above the upper side points.

* `ν` is the law of an increasing map of independent bits if and only if it is a limit of such
  laws, and if and only if there are numbers `t i j ∈ [0, 1]` with
  `1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)` and `ν(B j) ≤ t 0 j * t 1 j`
  (`tfae_two_independent_pairs`). Then eight bits are enough, and four of them, with the
  probabilities `t i j`, lie between the events (`exists_eight_bits`).
* The middle needs room: if `ν` is a limit of laws of increasing maps of independent bits, then
  `2 √(ν(z₀) ν(z₂)) ≤ ν(z₁)` for the bottom `z₀`, the point `z₁` between the diamonds and the top
  `z₂` (`two_mul_sqrt_le_middle`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

/-- A sum over the tower of two diamonds. -/
theorem sum_univ_tower_two {M : Type*} [AddCommMonoid M] (g : Tower 2 → M) :
    ∑ v, g v = g (.node 0) + (g (.side 0 false) + g (.side 0 true)) + g (.node 1) +
      (g (.side 1 false) + g (.side 1 true)) + g (.node 2) := by
  have h : (univ : Finset (Tower 2)) = {.node 0, .side 0 false, .side 0 true, .node 1,
      .side 1 false, .side 1 true, .node 2} := by decide
  rw [h]
  simp [add_assoc]

/-- The intersection of the two up-sets above the lower side points. -/
theorem sideSet_inter_zero : (sideSet 0 false ∩ sideSet 0 true : Finset (Tower 2)) =
    {.node 1, .side 1 false, .side 1 true, .node 2} := by decide

/-- The intersection of the two up-sets above the upper side points. -/
theorem sideSet_inter_one : (sideSet 1 false ∩ sideSet 1 true : Finset (Tower 2)) =
    {.node 2} := by decide

/-- The up-set above a lower side point. -/
theorem sideSet_zero (e : Bool) : (sideSet 0 e : Finset (Tower 2)) =
    {.side 0 e, .node 1, .side 1 false, .side 1 true, .node 2} := by
  revert e
  decide

/-- The up-set above an upper side point. -/
theorem sideSet_one (e : Bool) : (sideSet 1 e : Finset (Tower 2)) = {.side 1 e, .node 2} := by
  revert e
  decide

/-- The masses of a law on the tower of two diamonds with two independent pairs, in terms of
`αᵢ = ν(A i)` and `βⱼ = ν(B j)`. -/
theorem masses_of_independent_pairs {ν : Tower 2 → ℝ} (h1 : ∑ v, ν v = 1)
    (hA : setCov ν (sideSet 0 false) (sideSet 0 true) = 0)
    (hB : setCov ν (sideSet 1 false) (sideSet 1 true) = 0) :
    ν (.node 0) = (1 - ∑ v ∈ sideSet 0 false, ν v) * (1 - ∑ v ∈ sideSet 0 true, ν v) ∧
    ν (.side 0 false) = (∑ v ∈ sideSet 0 false, ν v) * (1 - ∑ v ∈ sideSet 0 true, ν v) ∧
    ν (.side 0 true) = (1 - ∑ v ∈ sideSet 0 false, ν v) * ∑ v ∈ sideSet 0 true, ν v ∧
    ν (.side 1 false) = (∑ v ∈ sideSet 1 false, ν v) * (1 - ∑ v ∈ sideSet 1 true, ν v) ∧
    ν (.side 1 true) = (1 - ∑ v ∈ sideSet 1 false, ν v) * ∑ v ∈ sideSet 1 true, ν v ∧
    ν (.node 2) = (∑ v ∈ sideSet 1 false, ν v) * ∑ v ∈ sideSet 1 true, ν v := by
  rw [sum_univ_tower_two] at h1
  rw [setCov, sideSet_inter_zero, sub_eq_zero] at hA
  rw [setCov, sideSet_inter_one, sub_eq_zero] at hB
  simp only [sideSet_zero, sideSet_one] at hA hB ⊢
  simp [← add_assoc] at hA hB ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A law on the tower of two diamonds with two independent pairs is determined by the
probabilities of the four events. -/
theorem eq_of_independent_pairs {ν μ : Tower 2 → ℝ} (hν1 : ∑ v, ν v = 1) (hμ1 : ∑ v, μ v = 1)
    (hνA : setCov ν (sideSet 0 false) (sideSet 0 true) = 0)
    (hνB : setCov ν (sideSet 1 false) (sideSet 1 true) = 0)
    (hμA : setCov μ (sideSet 0 false) (sideSet 0 true) = 0)
    (hμB : setCov μ (sideSet 1 false) (sideSet 1 true) = 0)
    (h : ∀ i e, ∑ v ∈ sideSet i e, ν v = ∑ v ∈ sideSet i e, μ v) : ν = μ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := masses_of_independent_pairs hν1 hνA hνB
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := masses_of_independent_pairs hμ1 hμA hμB
  rw [← h, ← h] at b1 b2 b3 b4 b5 b6
  rw [sum_univ_tower_two] at hν1 hμ1
  have h7 : ν (.node 1) = μ (.node 1) := by linarith
  funext v
  rcases v with i | ⟨i, e⟩
  · fin_cases i
    exacts [a1.trans b1.symm, h7, a6.trans b6.symm]
  · fin_cases i <;> cases e
    exacts [a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm, a5.trans b5.symm]

/-- The index type of the eight bits: four pieces `(i, j)`, two bits that pay for the lower events
and two bits that pay for the upper events. -/
abbrev EightBits : Type := (Bool × Bool) ⊕ (Bool ⊕ Bool)

/-- **Eight bits.** Let `ν` be a law on the tower of two diamonds with two independent pairs, and
let `t i j ∈ [0, 1]` satisfy `1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)` and `ν(B j) ≤ t 0 j * t 1 j`.
Then `ν` is the law of an increasing map of eight independent bits. Four of them, `Z i j` with
`P(Z i j = 1) = t i j`, lie between the events: if `B j` occurs, then `Z i j = 1`, and if
`Z i j = 1`, then `A i` occurs. -/
theorem exists_eight_bits {ν : Tower 2 → ℝ} (hν : ν ∈ simplex (Tower 2))
    (hA : setCov ν (sideSet 0 false) (sideSet 0 true) = 0)
    (hB : setCov ν (sideSet 1 false) (sideSet 1 true) = 0) {t : Bool → Bool → ℝ}
    (ht : ∀ i j, t i j ∈ Set.Icc (0 : ℝ) 1)
    (hrow : ∀ i, 1 - ∑ v ∈ sideSet 0 i, ν v ≤ (1 - t i false) * (1 - t i true))
    (hcol : ∀ j, ∑ v ∈ sideSet 1 j, ν v ≤ t false j * t true j) :
    ∃ (q : EightBits → ℝ) (f : (EightBits → Bool) → Tower 2), IsBias q ∧
      (∀ i j, q (.inl (i, j)) = t i j) ∧ Monotone f ∧ readingLaw q f = ν ∧
      ∀ x i j, (.side 1 j ≤ f x → x (.inl (i, j)) = true) ∧
        (x (.inl (i, j)) = true → .side 0 i ≤ f x) := by
  classical
  have hmass : ∀ C : Finset (Tower 2), 0 ≤ ∑ v ∈ C, ν v ∧ ∑ v ∈ C, ν v ≤ 1 := fun C =>
    ⟨sum_nonneg fun v _ => hν.1 v,
      hν.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ C) fun v _ _ => hν.1 v⟩
  -- the bits that pay for the differences
  have hdiv : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ a / b ∧ a / b ≤ 1 ∧ b * (a / b) = a :=
    fun {a b} h0 h1 => ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1), by
      rcases eq_or_ne b 0 with rfl | hb
      · rw [zero_mul]; exact le_antisymm h0 h1
      · exact mul_div_cancel₀ _ hb⟩
  have hrow' := fun i => hdiv (sub_nonneg.2 (hmass (sideSet 0 i)).2) (hrow i)
  have hcol' := fun j => hdiv (hmass (sideSet 1 j)).1 (hcol j)
  let q : EightBits → ℝ := Sum.elim (fun z => t z.1 z.2) (Sum.elim
    (fun i => 1 - (1 - ∑ v ∈ sideSet 0 i, ν v) / ((1 - t i false) * (1 - t i true)))
    fun j => (∑ v ∈ sideSet 1 j, ν v) / (t false j * t true j))
  have hq : IsBias q := by
    rintro (⟨i, j⟩ | i | j)
    · exact ht i j
    · exact ⟨sub_nonneg.2 (hrow' i).2.1, sub_le_self _ (hrow' i).1⟩
    · exact ⟨(hcol' j).1, (hcol' j).2.1⟩
  -- the bits of the two kinds of events
  let J : Bool → Finset EightBits := fun i => {.inl (i, false), .inl (i, true), .inr (.inl i)}
  let K : Bool → Finset EightBits := fun j => {.inl (false, j), .inl (true, j), .inr (.inr j)}
  let G : Fin 2 → Bool → Set (EightBits → Bool) := fun l e =>
    if l = 0 then {x | ∀ b ∈ J e, x b = false}ᶜ else {x | ∀ b ∈ K e, x b = true}
  have hG0 : ∀ e, G 0 e = {x | ∀ b ∈ J e, x b = false}ᶜ := fun e => rfl
  have hG1 : ∀ e, G 1 e = {x | ∀ b ∈ K e, x b = true} := fun e => rfl
  have hGu : ∀ l e, IsUpperSet (G l e) := by
    intro l e
    fin_cases l
    · exact fun x y hxy hx hy => hx fun b hb => by
        have := hxy b
        rw [hy b hb] at this
        exact Bool.eq_false_of_le_false this
    · exact fun x y hxy hx b hb => Bool.le_iff_imp.1 (hxy b) (hx b hb)
  have hKJ : ∀ {x : EightBits → Bool} {i j : Bool}, x (.inl (i, j)) = true → x ∈ G 0 i :=
    fun {x i j} hx h => by
      have := h (.inl (i, j)) (by cases j <;> simp [J])
      rw [hx] at this
      exact Bool.noConfusion this
  have hKx : ∀ {x : EightBits → Bool} {i j : Bool}, x ∈ G 1 j → x (.inl (i, j)) = true :=
    fun {x i j} hx => hx _ (by cases i <;> simp [K])
  obtain ⟨f, hf, hfG⟩ := Tower.exists_monotone_side_le_iff hGu fun l m hlm e e' => by
    obtain ⟨rfl, rfl⟩ : l = 0 ∧ m = 1 := by omega
    exact fun x hx => hKJ (hKx (i := e') hx)
  refine ⟨q, f, hq, fun i j => rfl, hf, ?_, fun x i j =>
    ⟨fun h => hKx ((hfG x 1 j).1 h), fun h => (hfG x 0 i).2 (hKJ h)⟩⟩
  -- the law
  have hpre : ∀ l e, f ⁻¹' (sideSet l e : Set (Tower 2)) = G l e := fun l e => by
    ext x
    simp [hfG]
  have hJ : Disjoint (J false) (J true) := by decide
  have hK : Disjoint (K false) (K true) := by decide
  have hP0 : ∀ e, bernProb q {x | ∀ b ∈ J e, x b = false} = 1 - ∑ v ∈ sideSet 0 e, ν v :=
    fun e => by
      rw [bernProb_forall_mem_false, ← (hrow' e).2.2]
      simp [J, q, mul_assoc]
  have hP1 : ∀ e, bernProb q (G 1 e) = ∑ v ∈ sideSet 1 e, ν v := fun e => by
    rw [hG1, bernProb_forall_mem, ← (hcol' e).2.2]
    simp [K, q, mul_assoc]
  refine eq_of_independent_pairs
    (finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hq hf)).2 hν.2 ?_ ?_ hA hB ?_
  · rw [setCov_readingLaw, hpre, hpre, bernCov_indicator_one, hG0, hG0, ← Set.compl_union,
      bernProb_compl, bernProb_compl, bernProb_compl]
    have h1 := bernProb_union_add_inter q {x | ∀ b ∈ J false, x b = false}
      {x | ∀ b ∈ J true, x b = false}
    have h2 : {x : EightBits → Bool | ∀ b ∈ J false, x b = false} ∩
        {x | ∀ b ∈ J true, x b = false} = {x | ∀ b ∈ J false ∪ J true, x b = false} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union, or_imp, forall_and]
    rw [h2, bernProb_forall_mem_false q (J false ∪ J true), prod_union hJ,
      ← bernProb_forall_mem_false, ← bernProb_forall_mem_false] at h1
    linarith
  · rw [setCov_readingLaw, hpre, hpre, bernCov_indicator_one, hG1, hG1]
    have h2 : {x : EightBits → Bool | ∀ b ∈ K false, x b = true} ∩
        {x | ∀ b ∈ K true, x b = true} = {x | ∀ b ∈ K false ∪ K true, x b = true} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union, or_imp, forall_and]
    rw [h2, bernProb_forall_mem q (K false ∪ K true), prod_union hK, ← bernProb_forall_mem,
      ← bernProb_forall_mem, sub_self]
  · intro l e
    rw [sum_readingLaw_mem, hpre]
    fin_cases l
    · change bernProb q (G 0 e) = _
      rw [hG0, bernProb_compl, hP0, sub_sub_cancel]
      rfl
    · exact hP1 e

/-- **Two independent pairs**: for a law on the tower of two diamonds under which the two up-sets
above the side points of each level are independent, the following are equivalent: it is the law
of an increasing map of independent bits; it is a limit of such laws; there are numbers `t i j` in
`[0, 1]` with `1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)` and `ν(B j) ≤ t 0 j * t 1 j`. -/
theorem tfae_two_independent_pairs {ν : Tower 2 → ℝ} (hν : ν ∈ simplex (Tower 2))
    (hA : setCov ν (sideSet 0 false) (sideSet 0 true) = 0)
    (hB : setCov ν (sideSet 1 false) (sideSet 1 true) = 0) : List.TFAE [
      ν ∈ finiteImageLaws (Tower 2),
      ν ∈ closure (finiteImageLaws (Tower 2)),
      ∃ t : Bool → Bool → ℝ, (∀ i j, t i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, 1 - ∑ v ∈ sideSet 0 i, ν v ≤ (1 - t i false) * (1 - t i true)) ∧
        ∀ j, ∑ v ∈ sideSet 1 j, ν v ≤ t false j * t true j] := by
  tfae_have 1 → 2 := fun h => subset_closure h
  tfae_have 2 → 3 := fun h => exists_piece_probabilities h (isUpperSet_sideSet 0)
    (isUpperSet_sideSet 1) (fun i j => by
      rw [sdiff_eq_empty_iff_subset.2 fun v hv => ?_, sum_empty]
      rw [mem_sideSet] at hv ⊢
      exact (Tower.side_le_side_iff.2 (Or.inl Fin.zero_lt_one)).trans hv) hA hB
  tfae_have 3 → 1 := fun ⟨t, ht, hrow, hcol⟩ => by
    obtain ⟨q, f, hq, -, hf, hlaw, -⟩ := exists_eight_bits hν hA hB ht hrow hcol
    exact hlaw ▸ readingLaw_mem_finiteImageLaws hq hf
  tfae_finish

/-- **Room for the middle**: if a limit of laws of increasing maps of independent bits on the tower
of two diamonds makes the two up-sets above the side points of each level independent, then the
point between the diamonds has at least the mass `2 √(ν(z₀) ν(z₂))`, where `z₀` is the bottom and
`z₂` the top. -/
theorem two_mul_sqrt_le_middle {ν : Tower 2 → ℝ} (hν : ν ∈ closure (finiteImageLaws (Tower 2)))
    (hA : setCov ν (sideSet 0 false) (sideSet 0 true) = 0)
    (hB : setCov ν (sideSet 1 false) (sideSet 1 true) = 0) :
    2 * √(ν (.node 0) * ν (.node 2)) ≤ ν (.node 1) := by
  classical
  have hs := closure_finiteImageLaws_subset_simplex hν
  have h : _ ↔ ∃ t : Bool → Bool → ℝ, (∀ i j, t i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 1 - ∑ v ∈ sideSet 0 i, ν v ≤ (1 - t i false) * (1 - t i true)) ∧
      ∀ j, ∑ v ∈ sideSet 1 j, ν v ≤ t false j * t true j :=
    (tfae_two_independent_pairs hs hA hB).out 2 3
  obtain ⟨t, ht, hrow, hcol⟩ := h.1 hν
  obtain ⟨q, f, hq, hqt, hf, hlaw, hbet⟩ := exists_eight_bits hs hA hB ht hrow hcol
  -- the two diagonals of the square of pieces
  let D : Bool → Set (EightBits → Bool) := fun b =>
    {x | (∀ z ∈ ({.inl (false, b), .inl (true, !b)} : Finset EightBits), x z = true) ∧
      ∀ z ∈ ({.inl (false, !b), .inl (true, b)} : Finset EightBits), x z = false}
  have hD : ∀ b, bernProb q (D b) =
      t false b * t true (!b) * ((1 - t false (!b)) * (1 - t true b)) := fun b => by
    rw [bernProb_forall_true_and_forall_false q (by cases b <;> decide)]
    rw [prod_pair (by cases b <;> decide), prod_pair (by cases b <;> decide)]
    simp only [hqt]
  have hdisj : Disjoint (D false) (D true) := Set.disjoint_left.2 fun x h h' => by
    have h1 := h.1 (.inl (false, false)) (by simp)
    have h2 := h'.2 (.inl (false, false)) (by simp)
    rw [h1] at h2
    exact Bool.noConfusion h2
  -- on a diagonal the point lies between the diamonds
  have hsub : D false ∪ D true ⊆ f ⁻¹' (({.node 1} : Finset (Tower 2)) : Set (Tower 2)) := by
    have key : ∀ b, ∀ x ∈ D b, f x = .node 1 := fun b x hx => by
      have hlow : ∀ i, Tower.side 0 i ≤ f x := by
        have h1 := (hbet x false b).2 (hx.1 _ (by simp))
        have h2 := (hbet x true (!b)).2 (hx.1 _ (by simp))
        exact Bool.forall_bool.2 ⟨h1, h2⟩
      have hhigh : ∀ j, ¬Tower.side 1 j ≤ f x := fun j hj => by
        rcases eq_or_ne j b with rfl | hne
        · have h1 := (hbet x true j).1 hj
          rw [hx.2 _ (by simp)] at h1
          exact Bool.noConfusion h1
        · obtain rfl : j = !b := by cases j <;> cases b <;> simp_all
          have h1 := (hbet x false (!b)).1 hj
          rw [hx.2 _ (by simp)] at h1
          exact Bool.noConfusion h1
      have hall : ∀ v : Tower 2, (∀ i, Tower.side 0 i ≤ v) → (∀ j, ¬Tower.side 1 j ≤ v) →
          v = .node 1 := by decide
      exact hall _ hlow hhigh
    rintro x (hx | hx) <;> simpa using key _ x hx
  have h1 : bernProb q (D false) + bernProb q (D true) ≤ ν (.node 1) := by
    rw [← bernProb_union_disjoint q hdisj, ← hlaw]
    refine (bernProb_mono hq hsub).trans_eq ?_
    rw [← sum_readingLaw_mem, sum_singleton]
  obtain ⟨m0, -, -, -, -, m2⟩ := masses_of_independent_pairs hs.2 hA hB
  have hmass := fun C : Finset (Tower 2) => sum_nonneg_of_mem_closure hν C
  have hmass' := fun C : Finset (Tower 2) => sub_nonneg.2 (sum_le_one_of_mem_closure hν C)
  have ht0 := fun i j => (ht i j).1
  have ht1 := fun i j => sub_nonneg.2 (ht i j).2
  -- the arithmetic and the geometric mean
  have h2 : ν (.node 0) * ν (.node 2) ≤ bernProb q (D false) * bernProb q (D true) := by
    rw [m0, m2, hD, hD]
    refine (mul_le_mul (mul_le_mul (hrow false) (hrow true) (hmass' _)
      (mul_nonneg (ht1 _ _) (ht1 _ _))) (mul_le_mul (hcol false) (hcol true) (hmass _)
      (mul_nonneg (ht0 _ _) (ht0 _ _))) (mul_nonneg (hmass _) (hmass _)) (mul_nonneg
      (mul_nonneg (ht1 _ _) (ht1 _ _)) (mul_nonneg (ht1 _ _) (ht1 _ _)))).trans_eq ?_
    simp only [Bool.not_false, Bool.not_true]
    ring
  refine le_trans ?_ h1
  have hD0 := fun b => bernProb_nonneg hq (D b)
  rw [← Real.sqrt_sq (add_nonneg (hD0 false) (hD0 true)), ← Real.sqrt_sq (zero_le_two (α := ℝ)),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (bernProb q (D false) - bernProb q (D true))])

end PosetLaws.Laws
