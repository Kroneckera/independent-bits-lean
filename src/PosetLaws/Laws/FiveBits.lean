/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Dichotomy
public import PosetLaws.Laws.OnePair

/-!
# Five bits for the double diamond under the cubic condition

Let `ν` be an associated law on the double diamond with the masses `o` at the bottom and `w` at
the top. Let `x` be the larger mass of a lower point and `y` the larger mass of an upper point.
If `x y ≤ (o + x) (w + y) (x + y)`, then `ν` is the law of an increasing map of five independent
bits (`mem_finiteImageLawsDim_five_of_cubic`). With `cubic_of_independent_pair` this describes the
image laws and their limits completely if one of the two pairs is independent
(`tfae_one_independent_pair`).

If there is equality in the cubic condition, four bits are enough: two of them, `I` and `J`, choose
a column of the table `tableMap`, and a third one, `Z` or `T`, decides between the two points of the
column (`mem_finiteImageLawsDim_of_cubic_eq`). If the inequality is strict, then the poles have too
much mass for such a table. One moves the surplus away and gives it back in the end, with one bit
for each pole (`mixture_pushMass_mem_finiteImageLawsDim_of_le`,
`mixture_pushMass_mem_finiteImageLawsDim_of_ge`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

/-! ### The table -/

/-- The table: the bits `I`, `J` choose a column, and the bit `Z` (in the column `(0, 1)` the bit
`T`) chooses one of its two points. The point `lower i` stands for the heavier lower point, and
`upper j` for the heavier upper point. -/
def tableMap (i j : Bool) (x : Fin 4 → Bool) : DoubleDiamond :=
  match x 0, x 1, x 2, x 3 with
  | false, false, false, _ => .bot
  | false, false, true, _ => .lower !i
  | true, false, false, _ => .lower i
  | true, false, true, _ => .upper j
  | false, true, _, false => .lower !i
  | false, true, _, true => .upper !j
  | true, true, false, _ => .upper !j
  | true, true, true, _ => .top

/-- The table is an increasing map. -/
theorem monotone_tableMap (i j : Bool) : Monotone (tableMap i j) := by
  have h : ∀ (i j : Bool) (x y : Fin 4 → Bool), x ≤ y → tableMap i j x ≤ tableMap i j y := by
    decide
  exact fun x y hxy => h i j x y hxy

/-- The masses of the law of the table. -/
theorem readingLaw_tableMap (p : Fin 4 → ℝ) (i j : Bool) :
    readingLaw p (tableMap i j) .bot = (1 - p 0) * (1 - p 1) * (1 - p 2) ∧
    readingLaw p (tableMap i j) (.lower i) = p 0 * (1 - p 1) * (1 - p 2) ∧
    readingLaw p (tableMap i j) (.lower !i) =
      (1 - p 0) * ((1 - p 1) * p 2 + p 1 * (1 - p 3)) ∧
    readingLaw p (tableMap i j) (.upper j) = p 0 * (1 - p 1) * p 2 ∧
    readingLaw p (tableMap i j) .top = p 0 * p 1 * p 2 := by
  have h0 : ∀ i j, (univ.filter fun x => tableMap i j x = .bot) =
      {![false, false, false, false], ![false, false, false, true]} := by decide
  have h1 : ∀ i j, (univ.filter fun x => tableMap i j x = .lower i) =
      {![true, false, false, false], ![true, false, false, true]} := by decide
  have h2 : ∀ i j, (univ.filter fun x => tableMap i j x = .lower !i) =
      {![false, false, true, false], ![false, false, true, true], ![false, true, false, false],
        ![false, true, true, false]} := by decide
  have h3 : ∀ i j, (univ.filter fun x => tableMap i j x = .upper j) =
      {![true, false, true, false], ![true, false, true, true]} := by decide
  have h4 : ∀ i j, (univ.filter fun x => tableMap i j x = .top) =
      {![true, true, true, false], ![true, true, true, true]} := by decide
  rw [readingLaw_eq_pushMass]
  simp only [pushMass_apply, h0, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_pair (by decide)]
    simp [bernWeight, Fin.prod_univ_four]
    ring
  · rw [sum_pair (by decide)]
    simp [bernWeight, Fin.prod_univ_four]
    ring
  · rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    simp [bernWeight, Fin.prod_univ_four]
    ring
  · rw [sum_pair (by decide)]
    simp [bernWeight, Fin.prod_univ_four]
    ring
  · rw [sum_pair (by decide)]
    simp [bernWeight, Fin.prod_univ_four]
    ring

/-- Two laws on the double diamond agree if they agree at all points except one upper point. -/
theorem doubleDiamond_ext {ν μ : DoubleDiamond → ℝ} (hν : ∑ v, ν v = 1) (hμ : ∑ v, μ v = 1)
    (i j : Bool) (h0 : ν .bot = μ .bot) (h1 : ν (.lower i) = μ (.lower i))
    (h2 : ν (.lower !i) = μ (.lower !i)) (h3 : ν (.upper j) = μ (.upper j))
    (h4 : ν .top = μ .top) : ν = μ := by
  rw [DoubleDiamond.sum_univ] at hν hμ
  have h5 : ν (.upper !j) = μ (.upper !j) := by
    cases i <;> cases j <;> simp only [Bool.not_false, Bool.not_true] at h2 ⊢ <;> linarith
  funext v
  rcases v with _ | l | l | _
  · exact h0
  · rcases eq_or_ne l i with rfl | hl
    · exact h1
    · rwa [show l = !i by cases l <;> cases i <;> simp_all]
  · rcases eq_or_ne l j with rfl | hl
    · exact h3
    · rwa [show l = !j by cases l <;> cases j <;> simp_all]
  · exact h4

/-- **Equality in the cubic condition.** Let `ν` be a law on the double diamond with the masses `o`,
`w` of the poles, `x`, `x'` of the lower points and `y`, `y'` of the upper points, let `o`, `w`,
`x`, `y` be positive, let the two pairs be nonnegatively correlated, and let
`x y = (o + x) (w + y) (x + y)`. Then `ν` is the law of an increasing map of four independent bits.
If the lower pair is independent, three bits are enough. -/
theorem mem_finiteImageLawsDim_of_cubic_eq {ν : DoubleDiamond → ℝ} (hν : ν ∈ simplex DoubleDiamond)
    (i j : Bool) (ho : 0 < ν .bot) (hw : 0 < ν .top) (hx : 0 < ν (.lower i))
    (hy : 0 < ν (.upper j)) (hl : (ν .bot + ν (.lower i)) * (ν .bot + ν (.lower !i)) ≤ ν .bot)
    (hu : (ν .top + ν (.upper j)) * (ν .top + ν (.upper !j)) ≤ ν .top)
    (h : (ν .bot + ν (.lower i)) * (ν .top + ν (.upper j)) * (ν (.lower i) + ν (.upper j)) =
      ν (.lower i) * ν (.upper j)) :
    ν ∈ finiteImageLawsDim DoubleDiamond 4 ∧
      ((ν .bot + ν (.lower i)) * (ν .bot + ν (.lower !i)) = ν .bot →
        ν ∈ finiteImageLawsDim DoubleDiamond 3) := by
  have hnn := hν.1
  have hsum := hν.2
  have hsum' : ν .bot + (ν (.lower i) + ν (.lower !i)) + (ν (.upper j) + ν (.upper !j)) +
      ν .top = 1 := by
    rw [DoubleDiamond.sum_univ] at hsum
    cases i <;> cases j <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  set o := ν .bot
  set w := ν .top
  set x := ν (.lower i)
  set x' := ν (.lower !i)
  set y := ν (.upper j)
  set y' := ν (.upper !j)
  have hx' : 0 ≤ x' := hnn _
  have hy' : 0 ≤ y' := hnn _
  have hox : 0 < o + x := add_pos ho hx
  have hwy : 0 < w + y := add_pos hw hy
  -- the biases of `I`, `J`, `Z`
  set q := x / (o + x) with hq
  set r := y / (w + y) with hr
  set z := (o + x) * (w + y) / x with hz
  have hq1 : (1 - q) * (o + x) = o := by rw [hq]; field_simp; ring
  have hq0 : q * (o + x) = x := div_mul_cancel₀ _ hox.ne'
  have hr1 : (1 - r) * (w + y) = w := by rw [hr]; field_simp; ring
  have hr0 : r * (w + y) = y := div_mul_cancel₀ _ hwy.ne'
  have hz1 : 1 - z = (o + x) * (w + y) / y := by
    rw [hz, eq_div_iff hy.ne', sub_mul, div_mul_eq_mul_div, one_mul, sub_eq_iff_eq_add,
      ← sub_eq_iff_eq_add', eq_div_iff hx.ne']
    linarith
  have hq' : 0 < 1 - q := pos_of_mul_pos_left (hq1.symm ▸ ho) hox.le
  have hr' : 0 < 1 - r := pos_of_mul_pos_left (hr1.symm ▸ hw) hwy.le
  have hqp : 0 < q := div_pos hx hox
  have hrp : 0 < r := div_pos hy hwy
  have hzp : 0 < z := div_pos (mul_pos hox hwy) hx
  have hz' : 0 < 1 - z := hz1 ▸ div_pos (mul_pos hox hwy) hy
  have hrz : r * (1 - z) = o + x := by rw [hz1, hr]; field_simp
  have hqz : q * z = w + y := by rw [hz, hq]; field_simp
  -- the bias of `T`
  have hlow : (1 - q) * (r * z) ≤ x' := by
    have h1 : w + y' ≤ 1 - r := by
      refine le_of_mul_le_mul_right ?_ hwy
      rw [hr1]
      linarith
    have h2 : q * z * r = y := by rw [hqz, mul_comm]; exact hr0
    linarith
  have hupp : x' ≤ (1 - q) * (r * z + (1 - r)) := by
    have h1 : o + x' ≤ 1 - q := by
      refine le_of_mul_le_mul_right ?_ hox
      rw [hq1]
      linarith
    have h2 : (1 - q) * (r * (1 - z)) = o := by rw [hrz]; exact hq1
    linarith
  set τ := 1 - (x' / (1 - q) - r * z) / (1 - r) with hτ
  have hτ1 : (1 - q) * (r * z + (1 - r) * (1 - τ)) = x' := by
    rw [hτ, sub_sub_cancel, mul_div_cancel₀ _ hr'.ne', add_sub_cancel, mul_div_cancel₀ _ hq'.ne']
  have hτb : 0 ≤ τ ∧ τ ≤ 1 := by
    have h1 : 0 ≤ (1 - q) * (1 - r) * (1 - τ) := by linarith
    have h2 : 0 ≤ (1 - q) * (1 - r) * τ := by linarith
    have h3 := mul_pos hq' hr'
    exact ⟨nonneg_of_mul_nonneg_right h2 h3,
      sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 h3)⟩
  let p : Fin 4 → ℝ := ![q, 1 - r, z, τ]
  have hp : IsBias p := by
    intro l
    fin_cases l
    · exact ⟨hqp.le, (sub_nonneg.1 hq'.le : q ≤ 1)⟩
    · exact ⟨hr'.le, by simpa [p] using hrp.le⟩
    · exact ⟨hzp.le, (sub_nonneg.1 hz'.le : z ≤ 1)⟩
    · exact hτb
  obtain ⟨m0, m1, m2, m3, m4⟩ := readingLaw_tableMap p i j
  have p0 : p 0 = q := rfl
  have p1 : p 1 = 1 - r := rfl
  have p2 : p 2 = z := rfl
  have p3 : p 3 = τ := rfl
  rw [p0, p1, p2] at m0 m1 m3 m4
  rw [p0, p1, p2, p3] at m2
  rw [sub_sub_cancel] at m0 m1 m2 m3
  have hlaw : readingLaw p (tableMap i j) = ν := by
    refine doubleDiamond_ext (finiteImageLaws_subset_simplex _
      (readingLaw_mem_finiteImageLaws hp (monotone_tableMap i j))).2 hsum i j ?_ ?_ ?_ ?_ ?_
    · rw [m0, mul_assoc, hrz]; exact hq1
    · rw [m1, mul_assoc, hrz]; exact hq0
    · rw [m2]; exact hτ1
    · rw [m3, mul_right_comm, hqz, mul_comm]; exact hr0
    · rw [m4, mul_right_comm, hqz, mul_comm]; exact hr1
  rw [← hlaw]
  refine ⟨readingLaw_mem_finiteImageLawsDim hp (monotone_tableMap i j) (Fintype.card_fin 4).le,
    fun h3 => ?_⟩
  -- if the lower pair is independent, then `T` is always `0`
  have hτ0 : τ = 0 := by
    have h1 : o + x' = 1 - q := by
      refine mul_right_cancel₀ hox.ne' ?_
      rw [hq1]
      linarith
    have h2 : (1 - q) * (r * (1 - z)) = o := by rw [hrz]; exact hq1
    have h4 : (1 - q) * (1 - r) * τ = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left (mul_pos hq' hr').ne'
  obtain ⟨g, hg, hg'⟩ := exists_monotone_random_bits hp (monotone_tableMap i j)
  rw [← hg']
  refine readingLaw_mem_finiteImageLawsDim (fun l => hp l.1) hg ?_
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun l => 0 < p l ∧ p l < 1) ⊆ univ.erase 3 := fun l hl => by
    refine mem_erase.2 ⟨fun h' => ?_, mem_univ l⟩
    have h1 := (mem_filter.1 hl).2.1
    rw [h', p3, hτ0] at h1
    exact lt_irrefl _ h1
  exact (card_le_card hsub).trans (by decide)

/-! ### Laws that miss a middle point -/

/-- Without one lower point the double diamond has two rows. -/
theorem hasTwoRows_ne_lower (i : Bool) : HasTwoRows {v : DoubleDiamond // v ≠ .lower i} := by
  have h1 : ∀ (i : Bool) (a b : {v : DoubleDiamond // v ≠ .lower i}), a ≤ b →
      (a.1 = .upper true ∨ a.1 = .top) → (b.1 = .upper true ∨ b.1 = .top) := by decide
  have h2 : ∀ (i : Bool) (a b : {v : DoubleDiamond // v ≠ .lower i}),
      (a.1 = .upper true ∨ a.1 = .top) → (b.1 = .upper true ∨ b.1 = .top) → a ≤ b ∨ b ≤ a := by
    decide
  have h3 : ∀ (i : Bool) (a b : {v : DoubleDiamond // v ≠ .lower i}),
      ¬(a.1 = .upper true ∨ a.1 = .top) → ¬(b.1 = .upper true ∨ b.1 = .top) → a ≤ b ∨ b ≤ a := by
    decide
  exact ⟨{v | v.1 = .upper true ∨ v.1 = .top}, fun a b hab ha => h1 i a b hab ha,
    fun a ha b hb _ => h2 i a b ha hb, fun a ha b hb _ => h3 i a b ha hb⟩

/-- Without one upper point the double diamond has two rows. -/
theorem hasTwoRows_ne_upper (j : Bool) : HasTwoRows {v : DoubleDiamond // v ≠ .upper j} := by
  have h1 : ∀ (j : Bool) (a b : {v : DoubleDiamond // v ≠ .upper j}), a ≤ b →
      ¬(a.1 = .bot ∨ a.1 = .lower true) → ¬(b.1 = .bot ∨ b.1 = .lower true) := by decide
  have h2 : ∀ (j : Bool) (a b : {v : DoubleDiamond // v ≠ .upper j}),
      ¬(a.1 = .bot ∨ a.1 = .lower true) → ¬(b.1 = .bot ∨ b.1 = .lower true) → a ≤ b ∨ b ≤ a := by
    decide
  have h3 : ∀ (j : Bool) (a b : {v : DoubleDiamond // v ≠ .upper j}),
      ¬¬(a.1 = .bot ∨ a.1 = .lower true) → ¬¬(b.1 = .bot ∨ b.1 = .lower true) → a ≤ b ∨ b ≤ a := by
    decide
  exact ⟨{v | ¬(v.1 = .bot ∨ v.1 = .lower true)}, fun a b hab ha => h1 j a b hab ha,
    fun a ha b hb _ => h2 j a b ha hb, fun a ha b hb _ => h3 j a b ha hb⟩

/-- An associated law on the double diamond that misses a point of a subset with two rows comes
from four bits. -/
theorem mem_finiteImageLawsDim_four_of_eq_zero {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ simplex DoubleDiamond) (ha : IsAssociated ν) {m : DoubleDiamond} (h0 : ν m = 0)
    (hm : HasTwoRows {v : DoubleDiamond // v ≠ m}) : ν ∈ finiteImageLawsDim DoubleDiamond 4 := by
  classical
  have hmem : ∀ v, v ∈ univ.filter (ν · ≠ 0) → v ≠ m := fun v hv h =>
    (mem_filter.1 hv).2 (h ▸ h0)
  have hrows : HasTwoRows {v // v ∈ univ.filter (ν · ≠ 0)} := hm.of_orderEmbedding
    (OrderEmbedding.ofMapLEIff
      (fun v => (⟨v, hmem v v.2⟩ : {v : DoubleDiamond // v ≠ m})) fun _ _ => Iff.rfl)
  refine finiteImageLawsDim_mono _ ?_ (mem_finiteImageLawsDim_of_hasTwoRows_support hν ha hrows)
  have h1 : (univ.filter (ν · ≠ 0)) ⊆ univ.erase m := fun v hv =>
    mem_erase.2 ⟨hmem v hv, mem_univ v⟩
  have h2 := card_le_card h1
  have h6 : Fintype.card DoubleDiamond = 6 := by decide
  rw [card_erase_of_mem (mem_univ m), card_univ, h6] at h2
  omega

/-! ### Five bits -/

/-- Replace the lower point `i` by the bottom. -/
def lowerToBot (i : Bool) (v : DoubleDiamond) : DoubleDiamond := if v = .lower i then .bot else v

/-- Replace the upper point `j` by the top. -/
def upperToTop (j : Bool) (v : DoubleDiamond) : DoubleDiamond := if v = .upper j then .top else v

/-- The replacement of a lower point by the bottom is increasing and moves no point up. -/
theorem monotone_lowerToBot (i : Bool) :
    Monotone (lowerToBot i) ∧ ∀ v, lowerToBot i v ≤ v := by
  have h1 : ∀ i v w, v ≤ w → lowerToBot i v ≤ lowerToBot i w := by decide
  have h2 : ∀ i v, lowerToBot i v ≤ v := by decide
  exact ⟨fun v w h => h1 i v w h, h2 i⟩

/-- The replacement of an upper point by the top is increasing and moves no point down. -/
theorem monotone_upperToTop (j : Bool) :
    Monotone (upperToTop j) ∧ ∀ v, v ≤ upperToTop j v := by
  have h1 : ∀ j v w, v ≤ w → upperToTop j v ≤ upperToTop j w := by decide
  have h2 : ∀ j v, v ≤ upperToTop j v := by decide
  exact ⟨fun v w h => h1 j v w h, h2 j⟩

/-- The law with the masses `o`, `x`, `x'`, `y`, `y'`, `w` at the bottom, the points `lower i`,
`lower !i`, `upper j`, `upper !j` and the top. -/
def lawWith (i j : Bool) (o x x' y y' w : ℝ) : DoubleDiamond → ℝ
  | .bot => o
  | .lower l => if l = i then x else x'
  | .upper l => if l = j then y else y'
  | .top => w

/-- Every vector on the double diamond is given by its masses. -/
theorem eq_lawWith (ν : DoubleDiamond → ℝ) (i j : Bool) : ν = lawWith i j (ν .bot) (ν (.lower i))
    (ν (.lower !i)) (ν (.upper j)) (ν (.upper !j)) (ν .top) := by
  funext v
  rcases v with _ | l | l | _
  · rfl
  · cases l <;> cases i <;> rfl
  · cases l <;> cases j <;> rfl
  · rfl

/-- The total mass of `lawWith`. -/
theorem sum_lawWith (i j : Bool) (o x x' y y' w : ℝ) :
    ∑ v, lawWith i j o x x' y y' w v = o + (x + x') + (y + y') + w := by
  rw [DoubleDiamond.sum_univ]
  cases i <;> cases j <;> simp [lawWith] <;> ring

/-- `lawWith` is a probability vector if its masses are nonnegative with sum one. -/
theorem lawWith_mem_simplex (i j : Bool) {o x x' y y' w : ℝ} (ho : 0 ≤ o) (hx : 0 ≤ x)
    (hx' : 0 ≤ x') (hy : 0 ≤ y) (hy' : 0 ≤ y') (hw : 0 ≤ w)
    (h : o + (x + x') + (y + y') + w = 1) :
    lawWith i j o x x' y y' w ∈ simplex DoubleDiamond := by
  refine ⟨?_, (sum_lawWith ..).trans h⟩
  rintro (_ | l | l | _) <;> simp only [lawWith] <;> (try split_ifs) <;> assumption

/-- One more bit moves mass from the lower point `!i` to the bottom. -/
theorem lawWith_mem_of_lower {i j : Bool} {o x x' y y' w s : ℝ} {n : ℕ} (hx' : 0 ≤ x')
    (hs : s ≤ o) (hpos : 0 < x' + (o - s))
    (h : lawWith i j s x (x' + (o - s)) y y' w ∈ finiteImageLawsDim DoubleDiamond n) :
    lawWith i j o x x' y y' w ∈ finiteImageLawsDim DoubleDiamond (n + 1) := by
  obtain ⟨hm, hle⟩ := monotone_lowerToBot (!i)
  have key := mixture_pushMass_mem_finiteImageLawsDim_of_le h hm hle (q := x' / (x' + (o - s)))
    ⟨div_nonneg hx' hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hq : x' / (x' + (o - s)) * (x' + (o - s)) = x' := div_mul_cancel₀ _ hpos.ne'
  convert key using 1
  funext v
  -- the push-forward along the replacement
  have hpush : pushMass (lowerToBot !i) (lawWith i j s x (x' + (o - s)) y y' w) =
      lawWith i j (s + (x' + (o - s))) x 0 y y' w := by
    funext v
    rw [pushMass_eq_sum_ite, DoubleDiamond.sum_univ]
    rcases v with _ | l | l | _ <;> cases i <;> cases j <;> (try cases l) <;>
      simp [lawWith, lowerToBot]
  rw [hpush]
  rcases v with _ | l | l | _
  · simp only [lawWith]
    linear_combination hq
  · simp only [lawWith]
    split_ifs
    · ring
    · linear_combination -hq
  · simp only [lawWith]
    ring
  · simp only [lawWith]
    ring

/-- One more bit moves mass from the upper point `!j` to the top. -/
theorem lawWith_mem_of_upper {i j : Bool} {o x x' y y' w t : ℝ} {n : ℕ} (hy' : 0 ≤ y')
    (ht : t ≤ w) (hpos : 0 < y' + (w - t))
    (h : lawWith i j o x x' y (y' + (w - t)) t ∈ finiteImageLawsDim DoubleDiamond n) :
    lawWith i j o x x' y y' w ∈ finiteImageLawsDim DoubleDiamond (n + 1) := by
  obtain ⟨hm, hle⟩ := monotone_upperToTop (!j)
  have key := mixture_pushMass_mem_finiteImageLawsDim_of_ge h hm hle (q := (w - t) / (y' + (w - t)))
    ⟨div_nonneg (sub_nonneg.2 ht) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hq : (w - t) / (y' + (w - t)) * (y' + (w - t)) = w - t := div_mul_cancel₀ _ hpos.ne'
  convert key using 1
  funext v
  have hpush : pushMass (upperToTop !j) (lawWith i j o x x' y (y' + (w - t)) t) =
      lawWith i j o x x' y 0 (t + (y' + (w - t))) := by
    funext v
    rw [pushMass_eq_sum_ite, DoubleDiamond.sum_univ]
    rcases v with _ | l | l | _ <;> cases i <;> cases j <;> (try cases l) <;>
      simp [lawWith, upperToTop, add_comm]
  rw [hpush]
  rcases v with _ | l | l | _
  · simp only [lawWith]
    ring
  · simp only [lawWith]
    ring
  · simp only [lawWith]
    split_ifs
    · ring
    · linear_combination hq
  · simp only [lawWith]
    linear_combination -hq

/-- **Five bits, with labels.** An associated law on the double diamond with positive masses at the
four middle points comes from five bits if `x y ≤ (o + x) (w + y) (x + y)` for the masses `x`, `y`
of one lower and one upper point. -/
theorem mem_finiteImageLawsDim_five_of_pos {i j : Bool} {o x x' y y' w : ℝ} (ho : 0 ≤ o)
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y') (hw : 0 ≤ w)
    (hsum : o + (x + x') + (y + y') + w = 1) (hl : (o + x) * (o + x') ≤ o)
    (hu : (w + y) * (w + y') ≤ w) (h : x * y ≤ (o + x) * (w + y) * (x + y)) :
    lawWith i j o x x' y y' w ∈ finiteImageLawsDim DoubleDiamond 5 := by
  have ho0 : 0 < o := (mul_pos (add_pos_of_nonneg_of_pos ho hx)
    (add_pos_of_nonneg_of_pos ho hx')).trans_le hl
  have hw0 : 0 < w := (mul_pos (add_pos_of_nonneg_of_pos hw hy)
    (add_pos_of_nonneg_of_pos hw hy')).trans_le hu
  have hxy : 0 < x + y := add_pos hx hy
  have hwy : 0 < w + y := add_pos hw0 hy
  -- the equality case for given masses
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → s ≤ o → t ≤ w →
      (s + x) * (s + (x' + (o - s))) ≤ s → (t + y) * (t + (y' + (w - t))) ≤ t →
      (s + x) * (t + y) * (x + y) = x * y →
      lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t ∈ finiteImageLawsDim DoubleDiamond 4 ∧
        ((s + x) * (s + (x' + (o - s))) = s →
          lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t ∈
            finiteImageLawsDim DoubleDiamond 3) := fun {s t} hs ht hso htw h1 h2 h3 => by
    have hs' : lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t ∈ simplex DoubleDiamond :=
      lawWith_mem_simplex i j hs.le hx.le (by linarith) hy.le (by linarith) ht.le (by linarith)
    have e1 : lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t (.lower i) = x := by simp [lawWith]
    have e2 : lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t (.lower !i) = x' + (o - s) := by
      simp [lawWith]
    have e3 : lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t (.upper j) = y := by simp [lawWith]
    have e4 : lawWith i j s x (x' + (o - s)) y (y' + (w - t)) t (.upper !j) = y' + (w - t) := by
      simp [lawWith]
    have := mem_finiteImageLawsDim_of_cubic_eq hs' i j hs ht (by rw [e1]; exact hx)
      (by rw [e3]; exact hy) (by rw [e1, e2]; exact h1) (by rw [e3, e4]; exact h2)
      (by rw [e1, e3]; exact h3)
    rw [e1, e2] at this
    exact this
  -- the smallest mass of the bottom that association allows
  have hc : 0 < 1 - (o + x') := by linarith
  have hd : 0 < w + y' := add_pos hw0 hy'
  set s₀ := x * (o + x') / (1 - (o + x')) with hs₀
  have hs₀c : s₀ * (1 - (o + x')) = x * (o + x') := div_mul_cancel₀ _ hc.ne'
  have hs₀0 : 0 < s₀ := div_pos (mul_pos hx (add_pos ho0 hx')) hc
  have hs₀o : s₀ ≤ o := by
    rw [hs₀, div_le_iff₀ hc]
    linarith
  have hs₀x : (s₀ + x) * (1 - (o + x')) = x := by linarith
  rcases le_or_gt ((s₀ + x) * (w + y) * (x + y)) (x * y) with h1 | h1
  · -- it is enough to lower the mass of the bottom
    set s := x * y / ((w + y) * (x + y)) - x with hs
    have hsx : (s + x) * ((w + y) * (x + y)) = x * y := by
      rw [hs, sub_add_cancel, div_mul_cancel₀ _ (mul_pos hwy hxy).ne']
    have hpos : 0 < (w + y) * (x + y) := mul_pos hwy hxy
    have hs0 : s₀ ≤ s := by
      have : s₀ + x ≤ s + x := le_of_mul_le_mul_right (by linarith) hpos
      linarith
    have hso : s ≤ o := by
      have : s + x ≤ o + x := le_of_mul_le_mul_right (by linarith) hpos
      linarith
    have h2 := (key (hs₀0.trans_le hs0) hw0 hso le_rfl (by
      have := mul_le_mul_of_nonneg_right hs0 hc.le
      linarith) (by linarith) (by linarith)).1
    rw [sub_self, add_zero] at h2
    exact lawWith_mem_of_lower hx'.le hso (by linarith) h2
  · -- lower the mass of the bottom as far as possible, and then the mass of the top
    set t := y * (w + y') / (x + y) with ht
    have ht0 : 0 < t := div_pos (mul_pos hy hd) hxy
    have htx : t * (x + y) = y * (w + y') := div_mul_cancel₀ _ hxy.ne'
    have hty : (t + y) * (x + y) = y * (1 - (o + x')) := by
      have : 1 - (o + x') = w + y' + (x + y) := by linarith
      rw [this]
      linarith
    have heq : (s₀ + x) * (t + y) * (x + y) = x * y := by
      rw [mul_assoc, hty]
      linear_combination y * hs₀x
    have htw : t ≤ w := by
      have h2 : 0 < (s₀ + x) * (x + y) := mul_pos (add_pos hs₀0 hx) hxy
      have : t + y ≤ w + y := le_of_mul_le_mul_right (by linarith) h2
      linarith
    have h2 := (key hs₀0 ht0 hs₀o htw (by linarith) (by
      have h3 : y * (w + y') ≤ t * (1 - (w + y')) := by
        rw [← htx]
        exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
      linarith) heq).2 (by linarith)
    exact lawWith_mem_of_upper hy'.le htw (by linarith)
      (lawWith_mem_of_lower hx'.le hs₀o (by linarith) h2)

/-- **Five bits.** Let `ν` be an associated law on the double diamond with the masses `o` at the
bottom and `w` at the top, and let `x`, `y` be the larger masses of a lower and of an upper point.
If `x y ≤ (o + x) (w + y) (x + y)`, then `ν` is the law of an increasing map of five independent
bits. -/
theorem mem_finiteImageLawsDim_five_of_cubic {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ simplex DoubleDiamond) (ha : IsAssociated ν)
    (h : max (ν (.lower false)) (ν (.lower true)) * max (ν (.upper false)) (ν (.upper true)) ≤
      (ν .bot + max (ν (.lower false)) (ν (.lower true))) *
        (ν .top + max (ν (.upper false)) (ν (.upper true))) *
        (max (ν (.lower false)) (ν (.lower true)) + max (ν (.upper false)) (ν (.upper true)))) :
    ν ∈ finiteImageLawsDim DoubleDiamond 5 := by
  have hnn := hν.1
  -- a middle point without mass
  by_cases h0 : ∃ i, ν (.lower i) = 0
  · obtain ⟨i, hi⟩ := h0
    exact finiteImageLawsDim_mono _ (by norm_num)
      (mem_finiteImageLawsDim_four_of_eq_zero hν ha hi (hasTwoRows_ne_lower i))
  by_cases h1 : ∃ j, ν (.upper j) = 0
  · obtain ⟨j, hj⟩ := h1
    exact finiteImageLawsDim_mono _ (by norm_num)
      (mem_finiteImageLawsDim_four_of_eq_zero hν ha hj (hasTwoRows_ne_upper j))
  push Not at h0 h1
  have hl := fun i => (hnn (.lower i)).lt_of_ne' (h0 i)
  have hu := fun j => (hnn (.upper j)).lt_of_ne' (h1 j)
  obtain ⟨hcl, hcu⟩ := (isAssociated_doubleDiamond_iff hν).1 ha
  rw [setCov_lower] at hcl
  rw [setCov_upper] at hcu
  have hsum := hν.2
  rw [DoubleDiamond.sum_univ] at hsum
  -- the labels of the heavier points
  obtain ⟨i, hi⟩ : ∃ i, max (ν (.lower false)) (ν (.lower true)) = ν (.lower i) :=
    (max_choice (ν (.lower false)) (ν (.lower true))).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨j, hj⟩ : ∃ j, max (ν (.upper false)) (ν (.upper true)) = ν (.upper j) :=
    (max_choice (ν (.upper false)) (ν (.upper true))).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  rw [hi, hj] at h
  have hsl : ν (.lower i) + ν (.lower !i) = ν (.lower false) + ν (.lower true) := by
    cases i <;> simp [add_comm]
  have hsu : ν (.upper j) + ν (.upper !j) = ν (.upper false) + ν (.upper true) := by
    cases j <;> simp [add_comm]
  have hpl : ν (.lower i) * ν (.lower !i) = ν (.lower false) * ν (.lower true) := by
    cases i <;> simp [mul_comm]
  have hpu : ν (.upper j) * ν (.upper !j) = ν (.upper false) * ν (.upper true) := by
    cases j <;> simp [mul_comm]
  rw [eq_lawWith ν i j]
  refine mem_finiteImageLawsDim_five_of_pos (hnn _) (hl _) (hl _) (hu _) (hu _) (hnn _)
    (by linarith) ?_ ?_ h
  · have e : ν (.upper false) + ν (.upper true) + ν .top =
        1 - ν .bot - (ν (.lower false) + ν (.lower true)) := by linarith
    rw [e] at hcl
    linear_combination hcl + ν .bot * hsl + hpl
  · linear_combination hcu + ν .top * hsu + hpu

/-- **One independent pair, the exact answer.** For a law on the double diamond under which the
lower pair or the upper pair is independent the following are equivalent: it is the law of an
increasing map of five independent bits; it is a limit of laws of increasing maps of independent
bits; it is associated and satisfies the cubic condition. -/
theorem tfae_one_independent_pair {ν : DoubleDiamond → ℝ} (hν : ν ∈ simplex DoubleDiamond)
    (hind : setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 0 ∨
      setCov ν (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) = 0) :
    List.TFAE [ν ∈ finiteImageLawsDim DoubleDiamond 5,
      ν ∈ closure (finiteImageLaws DoubleDiamond),
      IsAssociated ν ∧
        max (ν (.lower false)) (ν (.lower true)) * max (ν (.upper false)) (ν (.upper true)) ≤
          (ν .bot + max (ν (.lower false)) (ν (.lower true))) *
            (ν .top + max (ν (.upper false)) (ν (.upper true))) *
            (max (ν (.lower false)) (ν (.lower true)) +
              max (ν (.upper false)) (ν (.upper true)))] := by
  tfae_have 1 → 2 := fun h => subset_closure (finiteImageLawsDim_subset _ h)
  tfae_have 2 → 3 := fun h => ⟨isAssociated_of_mem_closure h, cubic_of_independent_pair h hind⟩
  tfae_have 3 → 1 := fun h => mem_finiteImageLawsDim_five_of_cubic hν h.1 h.2
  tfae_finish

end PosetLaws.Laws
