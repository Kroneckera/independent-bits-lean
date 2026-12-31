/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.FourPieces
public import PosetLaws.Laws.Patterns

/-!
# An associated law on the double diamond that no coins produce

* In a layered poset with at most two points in every layer two up-sets are comparable by
  inclusion, or they are the up-sets above the two points of one layer. So a law is associated if
  and only if the up-sets above the two points of each layer are nonnegatively correlated
  (`isAssociated_iff_of_rank`). This applies to the double diamond and to the towers.
* The law `diamondLaw = (1; 4, 4; 6, 6; 4) / 25` on the double diamond makes the two up-sets of
  each layer independent, so it is associated (`isAssociated_diamondLaw`). Carried into any poset
  along a copy of the double diamond, it is not a limit of laws of increasing maps of independent
  bits (`pushMass_diamondLaw_notMem_closure`), by the inequality of the four pieces.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

/-! ### Layered posets with two points in a layer -/

/-- Let `Q` be a finite layered poset with at most two points in every layer. A law on `Q` is
associated if and only if the up-sets above two different points of one layer are nonnegatively
correlated. -/
theorem isAssociated_iff_of_rank {Q : Type*} [Fintype Q] [DecidableEq Q] [PartialOrder Q]
    [DecidableLE Q] {r : Q → ℕ} (hr : ∀ x y : Q, x ≤ y ↔ x = y ∨ r x < r y)
    (h2 : ∀ x y z : Q, r x = r y → r z = r y → x ≠ y → z = x ∨ z = y) {ν : Q → ℝ}
    (hν : ν ∈ simplex Q) : IsAssociated ν ↔ ∀ x y, r x = r y → x ≠ y →
      0 ≤ setCov ν (univ.filter (x ≤ ·)) (univ.filter (y ≤ ·)) := by
  have hup : ∀ x : Q, IsUpperSet ((univ.filter (x ≤ ·) : Finset Q) : Set Q) := fun x a b hab ha =>
    by simpa using (show x ≤ a by simpa using ha).trans hab
  refine ⟨fun h x y _ _ => h (hup x) (hup y), fun h => ?_⟩
  intro U V hU hV
  by_cases hUV : U ⊆ V
  · exact setCov_nonneg_of_subset hν hUV
  by_cases hVU : V ⊆ U
  · rw [setCov_comm]
    exact setCov_nonneg_of_subset hν hVU
  obtain ⟨x, hxU, hxV⟩ := not_subset.1 hUV
  obtain ⟨y, hyV, hyU⟩ := not_subset.1 hVU
  have hne : x ≠ y := fun h => hxV (h ▸ hyV)
  have hxy : r x = r y := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact hxV (hV ((hr y x).2 (Or.inr h)) hyV)
    · exact hyU (hU ((hr x y).2 (Or.inr h)) hxU)
  -- `U` consists of the points above `x`
  have key : ∀ {U : Finset Q} {x y : Q}, IsUpperSet (U : Set Q) → x ∈ U → y ∉ U → r x = r y →
      x ≠ y → U = univ.filter (x ≤ ·) := fun {U x y} hU hx hy hxy hne => by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hz => ?_, fun hz => hU hz hx⟩
    rcases lt_trichotomy (r z) (r x) with h | h | h
    · exact absurd (hU ((hr z y).2 (Or.inr (h.trans_eq hxy))) hz) hy
    · rcases h2 x y z hxy (h.trans hxy) hne with rfl | rfl
      exacts [le_rfl, absurd hz hy]
    · exact (hr x z).2 (Or.inr h)
  rw [key hU hxU hyU hxy hne, key hV hyV hxV hxy.symm hne.symm]
  exact h x y hxy hne

/-- A law on the double diamond is associated if and only if the up-sets above the two lower
points, and those above the two upper points, are nonnegatively correlated. -/
theorem isAssociated_doubleDiamond_iff {ν : DoubleDiamond → ℝ} (hν : ν ∈ simplex DoubleDiamond) :
    IsAssociated ν ↔
      0 ≤ setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) ∧
      0 ≤ setCov ν (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) := by
  rw [isAssociated_iff_of_rank (r := DoubleDiamond.rank) (fun _ _ => DoubleDiamond.le_iff)
    (by decide) hν]
  refine ⟨fun h => ⟨h _ _ rfl (by decide), h _ _ rfl (by decide)⟩, fun ⟨hl, hu⟩ => ?_⟩
  rintro (_ | i | i | _) (_ | j | j | _) h hne <;> simp only [DoubleDiamond.rank] at h <;>
    try first | omega | exact absurd rfl hne
  · cases i <;> cases j
    exacts [absurd rfl hne, hl, (setCov_comm _ _ _).trans_ge hl, absurd rfl hne]
  · cases i <;> cases j
    exacts [absurd rfl hne, hu, (setCov_comm _ _ _).trans_ge hu, absurd rfl hne]

/-! ### Masses of the up-sets -/

/-- The points above a lower point. -/
theorem filter_lower_le (i : Bool) : (univ.filter (DoubleDiamond.lower i ≤ ·)) =
    {.lower i, .upper false, .upper true, .top} := by
  revert i
  decide

/-- The points above an upper point. -/
theorem filter_upper_le (j : Bool) :
    (univ.filter (DoubleDiamond.upper j ≤ ·)) = {.upper j, .top} := by
  revert j
  decide

/-- The mass of the points above a lower point. -/
theorem sum_lower_le (ν : DoubleDiamond → ℝ) (i : Bool) :
    ∑ v with DoubleDiamond.lower i ≤ v, ν v =
      ν (.lower i) + (ν (.upper false) + ν (.upper true) + ν .top) := by
  rw [filter_lower_le]
  simp [add_assoc]

/-- The mass of the points above an upper point. -/
theorem sum_upper_le (ν : DoubleDiamond → ℝ) (j : Bool) :
    ∑ v with DoubleDiamond.upper j ≤ v, ν v = ν (.upper j) + ν .top := by
  rw [filter_upper_le]
  simp

/-- The covariance of the two up-sets above the lower points. -/
theorem setCov_lower (ν : DoubleDiamond → ℝ) :
    setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) =
      ν (.upper false) + ν (.upper true) + ν .top -
        (ν (.lower false) + (ν (.upper false) + ν (.upper true) + ν .top)) *
          (ν (.lower true) + (ν (.upper false) + ν (.upper true) + ν .top)) := by
  have h : (univ.filter (DoubleDiamond.lower false ≤ ·)) ∩
      (univ.filter (DoubleDiamond.lower true ≤ ·)) = {.upper false, .upper true, .top} := by decide
  rw [setCov, h, sum_lower_le, sum_lower_le]
  simp [add_assoc]

/-- The covariance of the two up-sets above the upper points. -/
theorem setCov_upper (ν : DoubleDiamond → ℝ) :
    setCov ν (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) =
      ν .top - (ν (.upper false) + ν .top) * (ν (.upper true) + ν .top) := by
  have h : (univ.filter (DoubleDiamond.upper false ≤ ·)) ∩
      (univ.filter (DoubleDiamond.upper true ≤ ·)) = {.top} := by decide
  rw [setCov, h, sum_upper_le, sum_upper_le, sum_singleton]

/-! ### The witness -/

/-- The law `(1; 4, 4; 6, 6; 4) / 25` on the double diamond. -/
noncomputable def diamondLaw : DoubleDiamond → ℝ
  | .bot => 1 / 25
  | .lower _ => 4 / 25
  | .upper _ => 6 / 25
  | .top => 4 / 25

/-- `diamondLaw` is a probability vector. -/
theorem diamondLaw_mem_simplex : diamondLaw ∈ simplex DoubleDiamond := by
  refine ⟨fun v => by cases v <;> norm_num [diamondLaw], ?_⟩
  rw [DoubleDiamond.sum_univ]
  norm_num [diamondLaw]

/-- The two up-sets above the lower points are independent under `diamondLaw`. -/
theorem setCov_lower_diamondLaw : setCov diamondLaw
    (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 0 := by
  rw [setCov_lower]
  norm_num [diamondLaw]

/-- The two up-sets above the upper points are independent under `diamondLaw`. -/
theorem setCov_upper_diamondLaw : setCov diamondLaw
    (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) = 0 := by
  rw [setCov_upper]
  norm_num [diamondLaw]

/-- `diamondLaw` is associated. -/
theorem isAssociated_diamondLaw : IsAssociated diamondLaw :=
  (isAssociated_doubleDiamond_iff diamondLaw_mem_simplex).2
    ⟨setCov_lower_diamondLaw.ge, setCov_upper_diamondLaw.ge⟩

/-- `1 < (1/25) ^ (1/4) + (4/25) ^ (1/4)`. -/
theorem one_lt_rpow_add_rpow : (1 : ℝ) < (1 / 25) ^ (1 / 4 : ℝ) + (4 / 25) ^ (1 / 4 : ℝ) := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ^ 4 ≤ b → a ≤ b ^ (1 / 4 : ℝ) := fun {a b} ha hab => by
    have h : a = (a ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
      norm_num
    rw [h]
    exact Real.rpow_le_rpow (pow_nonneg ha 4) hab (by norm_num)
  have h1 := key (a := 2 / 5) (b := 1 / 25) (by norm_num) (by norm_num)
  have h2 := key (a := 31 / 50) (b := 4 / 25) (by norm_num) (by norm_num)
  linarith

/-- **No coins for the double diamond**: along a copy of the double diamond in a finite poset the
associated law `diamondLaw` gives a law that is not a limit of laws of increasing maps of
independent bits. -/
theorem pushMass_diamondLaw_notMem_closure {P : Type*} [Fintype P] [DecidableEq P]
    [PartialOrder P] [MeasurableSpace P] (φ : DoubleDiamond ↪o P) :
    pushMass φ diamondLaw ∉ closure (finiteImageLaws P) := by
  classical
  intro h
  have hup : ∀ x : P, IsUpperSet ((univ.filter (x ≤ ·) : Finset P) : Set P) := fun x a b hab ha =>
    by simpa using (show x ≤ a by simpa using ha).trans hab
  have hpre : ∀ x : DoubleDiamond, (univ.filter fun a => φ a ∈ univ.filter (φ x ≤ ·)) =
      univ.filter (x ≤ ·) := fun x => by
    ext a
    simp
  have hcov : ∀ x y : DoubleDiamond, setCov (pushMass φ diamondLaw) (univ.filter (φ x ≤ ·))
      (univ.filter (φ y ≤ ·)) = setCov diamondLaw (univ.filter (x ≤ ·)) (univ.filter (y ≤ ·)) :=
    fun x y => by rw [setCov_pushMass, hpre, hpre]
  have hle : ∀ i j, φ (.lower i) ≤ φ (.upper j) := fun i j =>
    φ.monotone (DoubleDiamond.le_iff.2 (Or.inr one_lt_two))
  have key := rpow_add_rpow_le_one_of_independent_pairs h
    (A := fun i => univ.filter (φ (.lower i) ≤ ·)) (B := fun j => univ.filter (φ (.upper j) ≤ ·))
    (fun i => hup _) (fun j => hup _) (fun i j => by
      rw [sdiff_eq_empty_iff_subset.2 (monotone_filter_right _ fun a _ ha => (hle i j).trans ha),
        sum_empty])
    ((hcov _ _).trans setCov_lower_diamondLaw) ((hcov _ _).trans setCov_upper_diamondLaw)
  have h1 : ∑ v ∈ ((univ.filter (φ (.lower false) ≤ ·)) ∪ univ.filter (φ (.lower true) ≤ ·))ᶜ,
      pushMass φ diamondLaw v = 1 / 25 := by
    have hset : (univ.filter fun a : DoubleDiamond =>
        ¬(DoubleDiamond.lower false ≤ a ∨ DoubleDiamond.lower true ≤ a)) = {.bot} := by decide
    rw [sum_mem_pushMass]
    simp only [mem_compl, mem_union, mem_filter, mem_univ, true_and, φ.le_iff_le]
    rw [hset, sum_singleton, diamondLaw]
  have h2 : ∑ v ∈ (univ.filter (φ (.upper false) ≤ ·)) ∩ univ.filter (φ (.upper true) ≤ ·),
      pushMass φ diamondLaw v = 4 / 25 := by
    have hset : (univ.filter fun a : DoubleDiamond =>
        DoubleDiamond.upper false ≤ a ∧ DoubleDiamond.upper true ≤ a) = {.top} := by decide
    rw [sum_mem_pushMass]
    simp only [mem_inter, mem_filter, mem_univ, true_and, φ.le_iff_le]
    rw [hset, sum_singleton, diamondLaw]
  rw [h1, h2] at key
  exact one_lt_rpow_add_rpow.not_ge key

end PosetLaws.Laws
