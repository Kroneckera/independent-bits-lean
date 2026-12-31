/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Defs
import Mathlib.Order.Hom.PowersetCard
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Counting names by their weak order

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The families of names `c : ι → Fin k` that are ordered like a given family `o` with `r` different
values are the compositions of `o` with the order embeddings of these values into `Fin k`; so there
are `k.choose r` of them (`card_filter_order`). For `s = 1 / k` this gives the targets of the tables
of `IsRegisterLaw` as numbers of families of names:

* `card_filter_rankSign` for `pairWeight` and `card_filter_order₃` for `orderWeight₃`;
* `sum_card_doubleReports` for `doubleWeight`. A double report is given by two different names of a
  port, one for each of its two opponents (`not_doubleReport`), and the signs of a double report
  determine the weak order of the four names: six of the ten have three different names, four have
  four, which gives `6 k.choose 3 + 4 k.choose 4`.
-/

@[expose] public section

open PosetLaws.Tools
  (rankSign pairWeight orderWeight₃ doubleReports doubleWeight rankSign_eq_one_iff)
open Finset
open scoped Nat

namespace Percolation

namespace SiteRegister

variable {k : ℕ}

/-! ### Signs of names -/

/-- The sign `<`. -/
theorem rankSign_eq_zero_iff {a b : Fin k} : rankSign a b = 0 ↔ a < b := by
  unfold rankSign
  split_ifs <;> simp_all

/-- The sign `>`. -/
theorem rankSign_eq_two_iff {a b : Fin k} : rankSign a b = 2 ↔ b < a := by
  unfold rankSign
  split_ifs <;> simp_all <;> omega

/-- Two pairs of names have the same sign if they are ordered in the same way. -/
theorem rankSign_eq_rankSign_iff {k' : ℕ} {a b : Fin k} {x y : Fin k'} :
    rankSign a b = rankSign x y ↔ (a < b ↔ x < y) ∧ (b < a ↔ y < x) := by
  rw [← rankSign_eq_zero_iff, ← rankSign_eq_zero_iff, ← rankSign_eq_two_iff, ← rankSign_eq_two_iff]
  generalize rankSign a b = u, rankSign x y = v
  revert u v
  decide

/-! ### Families with a given weak order -/

/-- **Families with a given weak order**: there are `k.choose r` families of `k` names that are
ordered like a family `o` with `r` different values. -/
theorem card_filter_order {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] (o : ι → α)
    {p : (ι → Fin k) → Prop} [DecidablePred p] (h : ∀ c, p c ↔ ∀ i j, c i < c j ↔ o i < o j) :
    #{c | p c} = k.choose #(univ.image o) := by
  -- the rank of `o i` among the values of `o`
  let R := (univ.image o).orderIsoOfFin rfl
  let ρ (i : ι) : Fin #(univ.image o) := R.symm ⟨o i, mem_image_of_mem o (mem_univ i)⟩
  have hρ (i j : ι) : ρ i < ρ j ↔ o i < o j := by simp [ρ]
  have hsurj (a : Fin #(univ.image o)) : ∃ i, ρ i = a := by
    obtain ⟨i, -, hi⟩ := mem_image.1 (R a).property
    exact ⟨i, R.symm_apply_eq.2 (Subtype.ext hi)⟩
  choose σ hσ using hsurj
  -- the families are the compositions of `ρ` with the order embeddings of the ranks
  have key : #{c | p c} = Nat.card (Fin #(univ.image o) ↪o Fin k) := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine (card_bij (fun e _ i => e (ρ i)) (by simp [h, hρ]) (fun e _ e' _ he => ?_)
      fun c hc => ?_).symm
    · ext a
      simpa [hσ] using congrArg Fin.val (congrFun he (σ a))
    · replace hc := (h c).1 (mem_filter.1 hc).2
      refine ⟨.ofStrictMono (fun a => c (σ a)) fun a b hab => ?_, mem_univ _, funext fun i => ?_⟩
      · rwa [hc, ← hρ, hσ, hσ]
      · change c (σ (ρ i)) = c i
        refine le_antisymm (not_lt.1 ?_) (not_lt.1 ?_) <;> simp [hc, ← hρ, hσ]
  rw [key, Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card, Nat.card_fin]

/-- Binomial coefficients as polynomials. -/
private theorem cast_choose_eq_prod (k r : ℕ) :
    (k.choose r : ℝ) = (∏ l ∈ range r, ((k : ℝ) - l)) / r ! := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

/-- The number of families of three names with a given weak order. -/
theorem card_filter_order₃ (hk : 0 < k) (o : Fin 3 → Fin 3) :
    (#{c : Fin 3 → Fin k | ∀ i j, rankSign (c i) (c j) = rankSign (o i) (o j)} : ℝ) =
      k ^ 3 * orderWeight₃ (k : ℝ)⁻¹ o := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hr : #(univ.image o) ≤ 3 := card_image_le
  rw [card_filter_order o fun c => by
    simp only [rankSign_eq_rankSign_iff]
    exact ⟨fun h i j => (h i j).1, fun h i j => ⟨h i j, h j i⟩⟩, cast_choose_eq_prod, orderWeight₃]
  generalize #(univ.image o) = r at hr ⊢
  calc (∏ l ∈ range r, ((k : ℝ) - l)) / r !
      = (∏ l ∈ range r, (k : ℝ) * (1 - l * (k : ℝ)⁻¹)) / r ! := by
        congr 1
        refine prod_congr rfl fun l _ => ?_
        field_simp
    _ = k ^ 3 * ((k : ℝ)⁻¹ ^ (3 - r) * (∏ l ∈ range r, (1 - l * (k : ℝ)⁻¹)) / r !) := by
        rw [prod_mul_distrib, prod_const, card_range, ← Nat.sub_add_cancel hr, pow_add,
          Nat.sub_add_cancel hr, inv_pow]
        field_simp

/-- The number of pairs of names with a given sign. -/
theorem card_filter_rankSign (hk : 0 < k) (a : Fin 3) :
    (#{c : Fin 2 → Fin k | rankSign (c 0) (c 1) = a} : ℝ) = k ^ 2 * pairWeight (k : ℝ)⁻¹ a := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h (o : Fin 2 → Fin 2) (ho : rankSign (o 0) (o 1) = a) :
      #{c : Fin 2 → Fin k | rankSign (c 0) (c 1) = a} = k.choose #(univ.image o) :=
    card_filter_order o fun c => by simp [← ho, rankSign_eq_rankSign_iff, Fin.forall_fin_two]
  fin_cases a
  · rw [h ![0, 1] (by decide), show #(univ.image ![(0 : Fin 2), 1]) = 2 by decide,
      cast_choose_eq_prod]
    simp [pairWeight, prod_range_succ]
    field_simp
  · rw [h ![0, 0] (by decide), show #(univ.image ![(0 : Fin 2), 0]) = 1 by decide,
      Nat.choose_one_right]
    simp [pairWeight]
    field_simp
  · rw [h ![1, 0] (by decide), show #(univ.image ![(1 : Fin 2), 0]) = 2 by decide,
      cast_choose_eq_prod]
    simp [pairWeight, prod_range_succ]
    field_simp

/-! ### Double reports -/

/-- No single name gives a double report. -/
theorem not_doubleReport {q : Fin 3 × Fin 3 × Fin 3} (hq : q ∈ doubleReports) (b b' d : Fin k) :
    ¬(rankSign b b' = q.1 ∧ rankSign d b = q.2.1 ∧ rankSign d b' = q.2.2) := by
  simp only [doubleReports, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rankSign_eq_zero_iff, rankSign_eq_one_iff, rankSign_eq_two_iff] <;> omega

/-- The signs of the double report `q`, for two opponents with the names `c 0`, `c 1`, by the name
`c 2` against the first and the name `c 3` against the second opponent. -/
private abbrev HasReport (q : Fin 3 × Fin 3 × Fin 3) (c : Fin 4 → Fin k) : Prop :=
  rankSign (c 0) (c 1) = q.1 ∧ rankSign (c 2) (c 0) = q.2.1 ∧ rankSign (c 3) (c 1) = q.2.2

/-- The signs of a double report determine the weak order of the four names. -/
private theorem lt_iff_lt_of_hasReport {q : Fin 3 × Fin 3 × Fin 3} (hq : q ∈ doubleReports)
    {k' : ℕ} {c : Fin 4 → Fin k} {o : Fin 4 → Fin k'} (hc : HasReport q c) (ho : HasReport q o)
    (i j : Fin 4) : c i < c j ↔ o i < o j := by
  simp only [doubleReports, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [HasReport, rankSign_eq_zero_iff, rankSign_eq_one_iff,
      rankSign_eq_two_iff] at hc ho <;>
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- The number of the double reports `q` by two names: the two names of the port are ordered by the
opponent for which they give the sign, and the four names have the weak order of any family `o` with
these signs. -/
private theorem card_filter_doubleReport {q : Fin 3 × Fin 3 × Fin 3} (hq : q ∈ doubleReports)
    (o : Fin 4 → Fin 4) (ho : HasReport q o) :
    #{p : (Fin 2 → Fin k) × Finset (Fin k) | #p.2 = 2 ∧ rankSign (p.1 0) (p.1 1) = q.1 ∧
      (∃ d ∈ p.2, rankSign d (p.1 0) = q.2.1) ∧ ∃ d ∈ p.2, rankSign d (p.1 1) = q.2.2} =
    k.choose #(univ.image o) := by
  have hne {b b' d d' : Fin k} (h₀ : rankSign b b' = q.1) (h₁ : rankSign d b = q.2.1)
      (h₂ : rankSign d' b' = q.2.2) : d ≠ d' := by
    rintro rfl
    exact not_doubleReport hq b b' d ⟨h₀, h₁, h₂⟩
  rw [← card_filter_order o (p := HasReport q) fun c => ⟨fun h => lt_iff_lt_of_hasReport hq h ho,
    fun h => by simp only [HasReport, ← ho.1, ← ho.2.1, ← ho.2.2, rankSign_eq_rankSign_iff, h,
      and_self]⟩]
  symm
  refine card_bij (fun c _ => (![c 0, c 1], {c 2, c 3})) (fun c hc => ?_)
    (fun c hc c' hc' e => ?_) ?_
  · obtain ⟨h₀, h₁, h₂⟩ := (mem_filter.1 hc).2
    simpa [card_pair (hne h₀ h₁ h₂), h₀] using ⟨.inl h₁, .inr h₂⟩
  · obtain ⟨h₀, h₁, h₂⟩ := (mem_filter.1 hc).2
    obtain ⟨-, h₁', h₂'⟩ := (mem_filter.1 hc').2
    obtain ⟨e₀, e₁⟩ := Prod.mk.inj e
    have e₂ : c 0 = c' 0 := congrFun e₀ 0
    have e₃ : c 1 = c' 1 := congrFun e₀ 1
    rw [← e₂] at h₁'
    rw [← e₃] at h₂'
    have m₂ : c' 2 ∈ ({c 2, c 3} : Finset (Fin k)) := by simp [e₁]
    have m₃ : c' 3 ∈ ({c 2, c 3} : Finset (Fin k)) := by simp [e₁]
    rw [mem_insert, mem_singleton] at m₂ m₃
    funext i
    fin_cases i
    exacts [e₂, e₃, (m₂.resolve_right (hne h₀ h₁' h₂)).symm,
      (m₃.resolve_left (hne h₀ h₁ h₂').symm).symm]
  · rintro ⟨n, A⟩ hp
    obtain ⟨hA, h₀, ⟨d, hd, h₁⟩, d', hd', h₂⟩ := (mem_filter.1 hp).2
    refine ⟨![n 0, n 1, d, d'], mem_filter.2 ⟨mem_univ _, h₀, h₁, h₂⟩, Prod.ext ?_ ?_⟩
    · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · exact eq_of_subset_of_card_le (insert_subset hd (singleton_subset_iff.2 hd'))
        (hA.trans (card_pair (hne h₀ h₁ h₂)).symm).le

/-- The number of double reports by two names: for two opponents with the names `p.1 0`, `p.1 1`,
and a port with the two names `p.2`, summed over the ten double reports. -/
theorem sum_card_doubleReports (hk : 0 < k) :
    (doubleReports.map fun q => (#{p : (Fin 2 → Fin k) × Finset (Fin k) | #p.2 = 2 ∧
      rankSign (p.1 0) (p.1 1) = q.1 ∧ (∃ d ∈ p.2, rankSign d (p.1 0) = q.2.1) ∧
        ∃ d ∈ p.2, rankSign d (p.1 1) = q.2.2} : ℝ)).sum = k ^ 4 * doubleWeight (k : ℝ)⁻¹ := by
  have h (q) (o : Fin 4 → Fin 4) (r : ℕ)
      (hq : q ∈ doubleReports ∧ HasReport q o ∧ #(univ.image o) = r) :=
    (card_filter_doubleReport (k := k) hq.1 o hq.2.1).trans (congrArg _ hq.2.2)
  simp only [doubleReports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h (0, 0, 1) ![1, 2, 0, 2] 3 (by decide), h (0, 0, 2) ![1, 2, 0, 3] 4 (by decide),
    h (0, 1, 2) ![0, 1, 0, 2] 3 (by decide), h (2, 1, 0) ![2, 1, 2, 0] 3 (by decide),
    h (2, 2, 0) ![2, 1, 3, 0] 4 (by decide), h (2, 2, 1) ![1, 0, 2, 0] 3 (by decide),
    h (1, 0, 2) ![1, 1, 0, 2] 3 (by decide), h (1, 2, 0) ![1, 1, 2, 0] 3 (by decide)]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simp only [cast_choose_eq_prod, prod_range_succ, prod_range_zero, doubleWeight, Nat.factorial]
  push_cast
  field_simp
  ring

/-! ### Conditions on families of names -/

/-- The families of names with all names equal are the constant families. -/
theorem card_filter_forall_eq {m : ℕ} [NeZero m] :
    #{n : Fin m → Fin k | ∀ i j, n i = n j} = k := by
  rw [card_filter_order (fun _ : Fin m => (0 : ℕ)) fun n => ⟨fun h i j => by simp [h i j],
    fun h i j => le_antisymm (by simpa using h j i) (by simpa using h i j)⟩]
  simp [image_const univ_nonempty]

/-- The signs of the single name `x` against `y` are exactly `a`. -/
theorem forall_exists_mem_singleton_iff {x y : Fin k} {a : Fin 3} :
    (∀ b, (∃ d ∈ ({x} : Finset (Fin k)), rankSign d y = b) ↔ b = a) ↔ rankSign x y = a := by
  simp only [mem_singleton, exists_eq_left]
  exact ⟨fun h => (h _).1 rfl, fun h b => h ▸ eq_comm⟩

/-- Three names have the weak order `o` if the signs of the three pairs agree. -/
theorem forall_rankSign_eq_iff {c : Fin 3 → Fin k} {o : Fin 3 → Fin 3} :
    (∀ i j, rankSign (c i) (c j) = rankSign (o i) (o j)) ↔
      rankSign (c 0) (c 1) = rankSign (o 0) (o 1) ∧ rankSign (c 0) (c 2) = rankSign (o 0) (o 2) ∧
        rankSign (c 1) (c 2) = rankSign (o 1) (o 2) := by
  have hsymm {i j : Fin 3} (h : rankSign (c i) (c j) = rankSign (o i) (o j)) :
      rankSign (c j) (c i) = rankSign (o j) (o i) :=
    rankSign_eq_rankSign_iff.2 (rankSign_eq_rankSign_iff.1 h).symm
  refine ⟨fun h => ⟨h 0 1, h 0 2, h 1 2⟩, fun ⟨h₁, h₂, h₃⟩ i j => ?_⟩
  fin_cases i <;> fin_cases j
  exacts [by simp [rankSign], h₁, h₂, hsymm h₁, by simp [rankSign], h₃, hsymm h₂, hsymm h₃,
    by simp [rankSign]]

end SiteRegister

end Percolation
