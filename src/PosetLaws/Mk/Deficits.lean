/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Reading
public import PosetLaws.Mk.Region
public import PosetLaws.Tools.Algebra.Sums
public import PosetLaws.Tools.Probability.IsotonicBounds
public import PosetLaws.Tools.Probability.NearestDecreasing
public import PosetLaws.Tools.Probability.TwoCaps

/-!
# Two nearest functions for one color, and their deficits

Let `F` be an increasing map of independent bits with biases in `(0, 1)` into the star `Mₖ`, with
the law `(o; x₁, …, x_k; w)`. For a color `i` let `upCap p F i` be the nearest increasing and
`downCap p F i` the nearest decreasing function of the indicator of `{F = i}`.

Statements in words:
* `upCap` has the mean `xᵢ`, the values in `[0, o + xᵢ]`, and it vanishes outside `{F = i}` and
  `{F = ⊤}`; `downCap` has the mean `xᵢ`, the values in `[0, w + xᵢ]`, and it vanishes outside
  `{F = ⊥}` and `{F = i}`. Each of them has the same integral of its square over the cube as of
  itself over `{F = i}`.
* The deficits `uᵢ = E[o + xᵢ - upCap; F = i]` and `dᵢ = E[w + xᵢ - downCap; F = i]` are
  nonnegative.
* **One color** (`mul_add_le_upDeficit_add_downDeficit`):
  `(w + xᵢ) uᵢ + (o + xᵢ) dᵢ ≥ xᵢ (H + e₂⁽ⁱ⁾)`, where `e₂⁽ⁱ⁾` is the sum of the products of two
  colors other than `i`.
* **Two colors** (`upDeficit_add_downDeficit_le`): if the colors other than `i ≠ j` are divided
  into two sets `R` and `S`, then `uᵢ + dⱼ ≤ H + e₂(R) + e₂(S)`.

The first bound is Harris' inequality, the second one the contraction property of the nearest
increasing function. The mathematics is in *Monotone Functions of Independent Bits*, the chapter
on five values.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Products of two colors in a set of colors -/

/-- `e₂(R)`: the sum of the products of the masses of two colors in `R`. -/
noncomputable def pairSum (ν : Mk k → ℝ) (R : Finset (Fin k)) : ℝ :=
  ∑ T ∈ R.powersetCard 2, ∏ i ∈ T, ν (.atom i)

/-- `e₂` is the sum over all pairs of colors. -/
theorem pairSum_univ (ν : Mk k → ℝ) : pairSum ν univ = Mk.e 2 ν := rfl

/-- For a set of at most one color there are no products. -/
theorem pairSum_eq_zero (ν : Mk k → ℝ) {R : Finset (Fin k)} (hR : #R ≤ 1) :
    pairSum ν R = 0 := by
  rw [pairSum, powersetCard_eq_empty.2 (by omega), sum_empty]

/-- `e₂` of a disjoint union: products inside the two sets, and across. -/
theorem pairSum_union (ν : Mk k → ℝ) {R S : Finset (Fin k)} (h : Disjoint R S) :
    pairSum ν (R ∪ S) = pairSum ν R + pairSum ν S +
      (∑ i ∈ R, ν (.atom i)) * ∑ i ∈ S, ν (.atom i) := by
  have h0 := sq_sum_eq_add_two_mul_sum_powersetCard (R ∪ S) fun i => ν (.atom i)
  have h1 := sq_sum_eq_add_two_mul_sum_powersetCard R fun i => ν (.atom i)
  have h2 := sq_sum_eq_add_two_mul_sum_powersetCard S fun i => ν (.atom i)
  rw [sum_union h, sum_union h] at h0
  unfold pairSum
  linarith

/-- `e₂` after adding one color. -/
theorem pairSum_insert (ν : Mk k → ℝ) {R : Finset (Fin k)} {i : Fin k} (h : i ∉ R) :
    pairSum ν (insert i R) = pairSum ν R + ν (.atom i) * ∑ j ∈ R, ν (.atom j) := by
  rw [insert_eq, pairSum_union ν (disjoint_singleton_left.2 h), sum_singleton,
    pairSum_eq_zero ν (card_singleton i).le, zero_add]

/-- The product of the two caps: `(o + xᵢ)(w + xᵢ) - xᵢ = H + e₂⁽ⁱ⁾`. -/
theorem caps_mul_sub {ν : Mk k → ℝ} (h1 : ∑ v, ν v = 1) (i : Fin k) :
    (ν .bot + ν (.atom i)) * (ν .top + ν (.atom i)) - ν (.atom i) =
      Mk.H ν + pairSum ν {i}ᶜ := by
  have h2 := pairSum_insert ν (R := {i}ᶜ) (i := i) (by simp)
  have h3 := sum_insert (s := {i}ᶜ) (a := i) (f := fun j => ν (.atom j)) (by simp)
  rw [insert_eq, union_compl] at h2 h3
  rw [sum_univ_mk, h3] at h1
  rw [Mk.H, ← pairSum_univ, h2]
  linear_combination ν (.atom i) * h1

/-! ### The two nearest functions of a color -/

variable {p : ι → ℝ} {F : (ι → Bool) → Mk k}

/-- The indicator of the event that the color is `i`. -/
def colorInd (F : (ι → Bool) → Mk k) (i : Fin k) (x : ι → Bool) : ℝ :=
  if F x = .atom i then 1 else 0

/-- The increasing function nearest to the indicator of color `i`. -/
noncomputable def upCap (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) :
    (ι → Bool) → ℝ :=
  isoProj p (colorInd F i)

/-- The decreasing function nearest to the indicator of color `i`. -/
noncomputable def downCap (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) :
    (ι → Bool) → ℝ :=
  antiProj p (colorInd F i)

/-- The indicator of a condition is at most that of a weaker one. -/
private theorem ite_one_zero_le_ite {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h hP)]
  · rw [ite_eq_right hP]
    split_ifs <;> norm_num

/-- The mean of a function of the value. -/
theorem bernExp_comp_eq (p : ι → ℝ) (F : (ι → Bool) → Mk k) (φ : Mk k → ℝ) :
    bernExp p (fun x => φ (F x)) = readingLaw p F .bot * φ .bot +
      ∑ i, readingLaw p F (.atom i) * φ (.atom i) + readingLaw p F .top * φ .top := by
  rw [← sum_readingLaw_mul, sum_univ_mk]

/-- The mean of the nearest increasing function is the mass of the color. -/
theorem bernExp_upCap (hp : FullSupport p) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (upCap p F i) = readingLaw p F (.atom i) :=
  bernExp_isoProj hp _

/-- The mean of the nearest decreasing function is the mass of the color. -/
theorem bernExp_downCap (hp : FullSupport p) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (downCap p F i) = readingLaw p F (.atom i) :=
  bernExp_antiProj hp _

/-- The error of the nearest increasing function is orthogonal to this function. -/
theorem bernExp_upCap_sq (hp : FullSupport p) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (fun x => upCap p F i x ^ 2) = bernExp p fun x => upCap p F i x * colorInd F i x := by
  have h := bernExp_sub_isoProj_mul_comp hp (colorInd F i) id
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← bernExp_sub, ← h]
  exact bernExp_congr p fun x => by simp only [upCap, id]; ring

/-- The error of the nearest decreasing function is orthogonal to this function. -/
theorem bernExp_downCap_sq (hp : FullSupport p) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (fun x => downCap p F i x ^ 2) =
      bernExp p fun x => downCap p F i x * colorInd F i x := by
  have h := bernExp_sub_isoProj_mul_comp hp (fun x => -colorInd F i x) id
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← bernExp_sub, ← h]
  exact bernExp_congr p fun x => by simp only [downCap, antiProj, id]; ring

/-- The nearest increasing function is nonnegative and at most `o + xᵢ`. -/
theorem upCap_mem_Icc (hp : FullSupport p) (hF : Monotone F) (i : Fin k) (x : ι → Bool) :
    0 ≤ upCap p F i x ∧ upCap p F i x ≤ readingLaw p F .bot + readingLaw p F (.atom i) := by
  refine ⟨le_isoProj_of_le hp (fun x => ?_) x, ?_⟩
  · unfold colorInd; split_ifs <;> norm_num
  -- the indicator lies below the decreasing indicator of `{F = ⊥} ∪ {F = i}`
  have hanti : Antitone fun x => if F x ≤ .atom i then (1 : ℝ) else 0 := fun x y hxy =>
    ite_one_zero_le_ite (hF hxy).trans
  refine (isoProj_le_bernExp_of_antitone hp hanti
    (fun x => ite_one_zero_le_ite fun h => h.le) x).trans_eq ?_
  rw [readingLaw, readingLaw, ← bernExp_add]
  exact bernExp_congr p fun x => by cases F x <;> simp [le_atom_iff]

/-- The nearest decreasing function is nonnegative and at most `w + xᵢ`. -/
theorem downCap_mem_Icc (hp : FullSupport p) (hF : Monotone F) (i : Fin k) (x : ι → Bool) :
    0 ≤ downCap p F i x ∧ downCap p F i x ≤ readingLaw p F .top + readingLaw p F (.atom i) := by
  refine ⟨neg_nonneg.2 (isoProj_le_of_le hp (fun x => ?_) x), ?_⟩
  · unfold colorInd; split_ifs <;> norm_num
  have hanti : Antitone fun x => -(if .atom i ≤ F x then (1 : ℝ) else 0) := fun x y hxy =>
    neg_le_neg (ite_one_zero_le_ite fun h => h.trans (hF hxy))
  have h := bernExp_le_isoProj_of_antitone hp hanti (y := fun x => -colorInd F i x)
    (fun x => neg_le_neg (ite_one_zero_le_ite fun h => h.ge)) x
  rw [bernExp_neg] at h
  refine (neg_le_neg h).trans_eq ?_
  rw [neg_neg, readingLaw, readingLaw, ← bernExp_add]
  exact bernExp_congr p fun x => by cases F x <;> simp [atom_le_iff]

/-- The nearest increasing function lives on its color and on the top. -/
theorem upCap_eq_zero (hp : FullSupport p) (hF : Monotone F) {i : Fin k} {x : ι → Bool}
    (h : ¬ .atom i ≤ F x) : upCap p F i x = 0 := by
  have hmono : Monotone fun x => if .atom i ≤ F x then (1 : ℝ) else 0 := fun x y hxy =>
    ite_one_zero_le_ite fun h => h.trans (hF hxy)
  have := isoProj_mono hp (y := colorInd F i) (y' := fun x => if .atom i ≤ F x then (1 : ℝ) else 0)
    (fun x => ite_one_zero_le_ite fun h => h.ge) x
  rw [isoProj_of_monotone hp hmono] at this
  dsimp only at this
  rw [ite_eq_right h] at this
  exact le_antisymm this (upCap_mem_Icc hp hF i x).1

/-- The nearest decreasing function lives on its color and on the bottom. -/
theorem downCap_eq_zero (hp : FullSupport p) (hF : Monotone F) {i : Fin k} {x : ι → Bool}
    (h : ¬ F x ≤ .atom i) : downCap p F i x = 0 := by
  have hmono : Monotone fun x => -(if F x ≤ .atom i then (1 : ℝ) else 0) := fun x y hxy =>
    neg_le_neg (ite_one_zero_le_ite (hF hxy).trans)
  have := isoProj_mono hp (y := fun x => -(if F x ≤ .atom i then (1 : ℝ) else 0))
    (y' := fun x => -colorInd F i x) (fun x => neg_le_neg (ite_one_zero_le_ite fun h => h.le)) x
  rw [isoProj_of_monotone hp hmono] at this
  dsimp only at this
  rw [ite_eq_right h, neg_zero] at this
  exact le_antisymm (neg_nonpos.2 this) (downCap_mem_Icc hp hF i x).1

/-! ### The deficits -/

/-- The up-deficit of color `i`: `E[o + xᵢ - upCap; F = i]`. -/
noncomputable def upDeficit (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) : ℝ :=
  bernExp p fun x =>
    (readingLaw p F .bot + readingLaw p F (.atom i) - upCap p F i x) * colorInd F i x

/-- The down-deficit of color `i`: `E[w + xᵢ - downCap; F = i]`. -/
noncomputable def downDeficit (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) : ℝ :=
  bernExp p fun x =>
    (readingLaw p F .top + readingLaw p F (.atom i) - downCap p F i x) * colorInd F i x

omit [Fintype ι] [DecidableEq ι] in
/-- A colour indicator is nonnegative. -/
theorem colorInd_nonneg (F : (ι → Bool) → Mk k) (i : Fin k) (x : ι → Bool) :
    0 ≤ colorInd F i x := by
  unfold colorInd; split_ifs <;> norm_num

/-- The gap from the upper cap has nonnegative mean on the colour. -/
theorem upDeficit_nonneg (hp : FullSupport p) (hF : Monotone F) (i : Fin k) :
    0 ≤ upDeficit p F i :=
  bernExp_nonneg hp.isBias fun x =>
    mul_nonneg (sub_nonneg.2 (upCap_mem_Icc hp hF i x).2) (colorInd_nonneg F i x)

/-- The gap from the lower cap has nonnegative mean on the colour. -/
theorem downDeficit_nonneg (hp : FullSupport p) (hF : Monotone F) (i : Fin k) :
    0 ≤ downDeficit p F i :=
  bernExp_nonneg hp.isBias fun x =>
    mul_nonneg (sub_nonneg.2 (downCap_mem_Icc hp hF i x).2) (colorInd_nonneg F i x)

/-- `E[upCap; F = i] = xᵢ (o + xᵢ) - uᵢ`. -/
theorem bernExp_upCap_mul_colorInd (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (fun x => upCap p F i x * colorInd F i x) =
      (readingLaw p F .bot + readingLaw p F (.atom i)) * readingLaw p F (.atom i) -
        upDeficit p F i := by
  rw [upDeficit, eq_sub_iff_add_eq, ← bernExp_add]
  exact (bernExp_congr p fun x => by ring).trans (bernExp_const_mul p _ (colorInd F i))

/-- `E[downCap; F = i] = xᵢ (w + xᵢ) - dᵢ`. -/
theorem bernExp_downCap_mul_colorInd (p : ι → ℝ) (F : (ι → Bool) → Mk k) (i : Fin k) :
    bernExp p (fun x => downCap p F i x * colorInd F i x) =
      (readingLaw p F .top + readingLaw p F (.atom i)) * readingLaw p F (.atom i) -
        downDeficit p F i := by
  rw [downDeficit, eq_sub_iff_add_eq, ← bernExp_add]
  exact (bernExp_congr p fun x => by ring).trans (bernExp_const_mul p _ (colorInd F i))

/-- **One color.** A color cannot have two small deficits:
`(w + xᵢ) uᵢ + (o + xᵢ) dᵢ ≥ xᵢ (H + e₂⁽ⁱ⁾)`, `e₂⁽ⁱ⁾` the sum of the products of two colors other
than `i`. -/
theorem mul_add_le_upDeficit_add_downDeficit (hp : FullSupport p) (hF : Monotone F) (i : Fin k) :
    readingLaw p F (.atom i) *
        (Mk.H (readingLaw p F) + pairSum (readingLaw p F) {i}ᶜ) ≤
      (readingLaw p F .top + readingLaw p F (.atom i)) * upDeficit p F i +
        (readingLaw p F .bot + readingLaw p F (.atom i)) * downDeficit p F i := by
  -- multiply the gaps below the two caps, on the color `i`
  have h1 := two_caps (bernWeight_nonneg hp.isBias) (colorInd_nonneg F i)
    (fun x _ => (upCap_mem_Icc hp hF i x).2) fun x _ => (downCap_mem_Icc hp hF i x).2
  -- the product of the two functions lives on the color
  have h2 : bernExp p (fun x => colorInd F i x * upCap p F i x * downCap p F i x) =
      bernExp p fun x => upCap p F i x * downCap p F i x := bernExp_congr p fun x => by
    by_cases hx : F x = .atom i
    · simp [colorInd, hx]
    · by_cases hx' : .atom i ≤ F x
      · rw [downCap_eq_zero hp hF fun h => hx (le_antisymm h hx'), mul_zero, mul_zero]
      · rw [upCap_eq_zero hp hF hx', mul_zero]
  -- Harris' inequality for an increasing and a decreasing function
  have h3 := bernCov_nonpos hp.isBias (monotone_isoProj hp (colorInd F i))
    (antitone_antiProj hp (colorInd F i))
  change bernExp p (fun x => upCap p F i x * downCap p F i x) -
    bernExp p (upCap p F i) * bernExp p (downCap p F i) ≤ 0 at h3
  rw [bernExp_upCap hp, bernExp_downCap hp] at h3
  have h4 := bernExp_upCap_mul_colorInd p F i
  have h5 := bernExp_downCap_mul_colorInd p F i
  simp only [mul_comm (upCap p F i _) (colorInd F i _),
    mul_comm (downCap p F i _) (colorInd F i _)] at h4 h5
  change _ * bernExp p (fun x => colorInd F i x * upCap p F i x) +
    _ * bernExp p (fun x => colorInd F i x * downCap p F i x) -
      _ * readingLaw p F (.atom i) ≤ bernExp p _ at h1
  rw [h2, h4, h5] at h1
  rw [← caps_mul_sub (sum_readingLaw_eq_one p F) i]
  linarith

/-- **The increasing function nearest to `1_{F = i} - 1_{F = j}`** is the difference of the nearest
increasing function of color `i` and the nearest decreasing function of color `j ≠ i`. -/
theorem isoProj_colorInd_sub (hp : FullSupport p) (hF : Monotone F) {i j : Fin k} (hij : i ≠ j) :
    isoProj p (fun x => colorInd F i x - colorInd F j x) =
      fun x => upCap p F i x - downCap p F j x := by
  refine isoProj_eq_of_variational hp
    (fun x y h => sub_le_sub (monotone_isoProj hp _ h) (antitone_antiProj hp _ h)) ?_
    fun w hw => ?_
  · -- the mixed products vanish at every point, since the two colors are not comparable
    have h1 : ∀ x, colorInd F i x * downCap p F j x = 0 := fun x => by
      by_cases hx : F x = .atom i
      · rw [downCap_eq_zero hp hF (by rw [hx, Mk.atom_le_atom_iff]; exact hij), mul_zero]
      · simp [colorInd, hx]
    have h2 : ∀ x, upCap p F i x * colorInd F j x = 0 := fun x => by
      by_cases hx : F x = .atom j
      · rw [upCap_eq_zero hp hF (by rw [hx, Mk.atom_le_atom_iff]; exact hij), zero_mul]
      · simp [colorInd, hx]
    have h3 : ∀ x, upCap p F i x * downCap p F j x = 0 := fun x => by
      by_cases hx : .atom i ≤ F x
      · rw [downCap_eq_zero hp hF fun h => hij ((Mk.atom_le_atom_iff i j).1 (hx.trans h)),
          mul_zero]
      · rw [upCap_eq_zero hp hF hx, zero_mul]
    calc _ = bernExp p fun x => (upCap p F i x * colorInd F i x - upCap p F i x ^ 2) +
          (downCap p F j x * colorInd F j x - downCap p F j x ^ 2) :=
          bernExp_congr p fun x => by linear_combination -h1 x - h2 x + 2 * h3 x
      _ = 0 := by
          rw [bernExp_add, bernExp_sub, bernExp_sub, bernExp_upCap_sq hp, bernExp_downCap_sq hp,
            sub_self, sub_self, add_zero]
  · have h1 := bernExp_sub_isoProj_mul_le hp (colorInd F i) hw
    have h2 := bernExp_sub_isoProj_mul_le hp (fun x => -colorInd F j x) hw
    refine le_trans (le_of_eq ?_) (add_nonpos h1 h2)
    rw [← bernExp_add]
    exact bernExp_congr p fun x => by simp only [upCap, downCap, antiProj]; ring

/-- **Two colors.** Two colors `i ≠ j` cannot have large deficits of opposite directions: if the
other colors are divided into two sets `R` and `S`, then `uᵢ + dⱼ ≤ H + e₂(R) + e₂(S)`. -/
theorem upDeficit_add_downDeficit_le (hp : FullSupport p) (hF : Monotone F) {i j : Fin k}
    (hij : i ≠ j) {R S : Finset (Fin k)} (hRS : Disjoint R S) (hu : R ∪ S = {i, j}ᶜ) :
    upDeficit p F i + downDeficit p F j ≤
      Mk.H (readingLaw p F) + pairSum (readingLaw p F) R + pairSum (readingLaw p F) S := by
  set ν := readingLaw p F with hν
  have hiR : i ∉ R := fun h => by simpa using hu.le (mem_union_left S h)
  have hjR : j ∉ R := fun h => by simpa using hu.le (mem_union_left S h)
  have hiS : i ∉ S := fun h => by simpa using hu.le (mem_union_right R h)
  have hjS : j ∉ S := fun h => by simpa using hu.le (mem_union_right R h)
  -- the indicators of the up-sets `{i} ∪ R ∪ {⊤}`, `{j} ∪ R ∪ {⊤}` and `{j} ∪ S ∪ {⊤}`
  let I : Finset (Fin k) → (ι → Bool) → ℝ := fun T x =>
    if F x = .top ∨ ∃ a ∈ T, F x = .atom a then 1 else 0
  have hI : ∀ T, Monotone (I T) := fun T x y hxy => ite_one_zero_le_ite <| by
    have := hF hxy
    rintro (h | ⟨a, ha, h⟩)
    · exact .inl ((top_le_iff' _).1 (h ▸ this))
    · rcases (atom_le_iff a _).1 (h ▸ this) with h | h
      exacts [.inr ⟨a, ha, h⟩, .inl h]
  have hEI : ∀ T, bernExp p (I T) = ν .top + ∑ a ∈ T, ν (.atom a) := fun T => by
    refine (bernExp_comp_eq p F fun v => if v = .top ∨ ∃ a ∈ T, v = .atom a then 1 else 0).trans ?_
    simp [hν, add_comm]
  have hfg : ∀ x, I (insert i R) x - I (insert j R) x = colorInd F i x - colorInd F j x :=
    fun x => by
      cases h : F x with
      | bot => simp [I, colorInd, h]
      | top => simp [I, colorInd, h]
      | atom a =>
        by_cases hai : a = i
        · subst hai; simp [I, colorInd, h, hij, hiR]
        · by_cases haj : a = j
          · subst haj; simp [I, colorInd, h, hij.symm, hjR]
          · simp [I, colorInd, h, hai, haj]
  -- contraction
  have key := bernCov_isoProj_sub_le hp (hI (insert i R)) (hI (insert j R)) (hI (insert j S))
  simp only [hfg, isoProj_colorInd_sub hp hF hij, bernCov_sub_left] at key
  -- the masses: `univ` is the union of `{i} ∪ R` and `{j} ∪ S`
  have huniv : insert i R ∪ insert j S = univ := by
    rw [insert_union, union_insert, hu, insert_eq, insert_eq j, ← union_assoc, ← insert_eq,
      union_compl]
  have hdisj : Disjoint (insert i R) (insert j S) := by
    simp [disjoint_insert_left, disjoint_insert_right, hij.symm, hiS, hjR, hRS]
  have h1 : ν .bot + ((ν (.atom i) + ∑ a ∈ R, ν (.atom a)) +
      (ν (.atom j) + ∑ a ∈ S, ν (.atom a))) + ν .top = 1 := by
    rw [← sum_insert (f := fun a => ν (.atom a)) hiR,
      ← sum_insert (f := fun a => ν (.atom a)) hjS, ← sum_union hdisj, huniv, ← sum_univ_mk]
    exact sum_readingLaw_eq_one p F
  have h2 : Mk.e 2 ν = pairSum ν R + ν (.atom i) * ∑ a ∈ R, ν (.atom a) +
      (pairSum ν S + ν (.atom j) * ∑ a ∈ S, ν (.atom a)) +
        (ν (.atom i) + ∑ a ∈ R, ν (.atom a)) * (ν (.atom j) + ∑ a ∈ S, ν (.atom a)) := by
    rw [← pairSum_univ, ← huniv, pairSum_union ν hdisj, pairSum_insert ν hiR,
      pairSum_insert ν hjS, sum_insert hiR, sum_insert hjS]
  -- the three covariances
  have c1 : bernCov p (upCap p F i) (I (insert j S)) =
      upDeficit p F i + ν (.atom i) * ∑ a ∈ R, ν (.atom a) := by
    have h : bernExp p (fun x => upCap p F i x * I (insert j S) x) =
        bernExp p fun x => upCap p F i x - upCap p F i x * colorInd F i x :=
      bernExp_congr p fun x => by
        by_cases hx : .atom i ≤ F x
        · rcases (atom_le_iff i _).1 hx with h | h <;> simp [I, colorInd, h, hij, hiS]
        · rw [upCap_eq_zero hp hF hx, zero_mul, zero_mul, sub_zero]
    rw [bernCov, h, bernExp_sub, bernExp_upCap_mul_colorInd, bernExp_upCap hp, hEI,
      sum_insert hjS]
    linear_combination -ν (.atom i) * h1
  have c2 : bernCov p (downCap p F j) (I (insert j S)) =
      -downDeficit p F j - ν (.atom j) * ∑ a ∈ S, ν (.atom a) := by
    have h : bernExp p (fun x => downCap p F j x * I (insert j S) x) =
        bernExp p fun x => downCap p F j x * colorInd F j x :=
      bernExp_congr p fun x => by
        by_cases hx : F x ≤ .atom j
        · rcases (le_atom_iff _ j).1 hx with h | h <;> simp [I, colorInd, h]
        · rw [downCap_eq_zero hp hF hx, zero_mul, zero_mul]
    rw [bernCov, h, bernExp_downCap_mul_colorInd, bernExp_downCap hp, hEI, sum_insert hjS]
    ring
  have c3 : bernCov p (I (insert i R)) (I (insert j S)) = ν .bot * ν .top -
      (ν (.atom i) + ∑ a ∈ R, ν (.atom a)) * (ν (.atom j) + ∑ a ∈ S, ν (.atom a)) := by
    have h : bernExp p (fun x => I (insert i R) x * I (insert j S) x) = bernExp p (I ∅) :=
      bernExp_congr p fun x => by
        cases h : F x with
        | bot => simp [I, h]
        | top => simp [I, h]
        | atom a =>
          have hd : a ∈ insert i R → a ∉ insert j S := fun ha => disjoint_left.1 hdisj ha
          by_cases ha : a ∈ insert i R
          · have ha' := hd ha
            rw [mem_insert] at ha'
            simp [I, h, ha']
          · rw [mem_insert] at ha
            simp [I, h, ha]
    rw [bernCov, h, hEI, hEI, hEI, sum_insert hiR, sum_insert hjS, sum_empty]
    linear_combination -ν .top * h1
  rw [c1, c2, c3] at key
  rw [Mk.H, h2]
  linarith

/-! ### Three colours -/

/-- On three colours the remaining pair gives the entire cubic after multiplication by the
omitted mass. -/
theorem atom_mul_pairSum_compl_three (ν : Mk 3 → ℝ) (i : Fin 3) :
    ν (.atom i) * pairSum ν {i}ᶜ = e 3 ν := by
  have h2 : ∀ i : Fin 3, (({i}ᶜ : Finset (Fin 3)).powersetCard 2 = {{i}ᶜ}) ∧
      insert i ({i}ᶜ : Finset (Fin 3)) = univ := by decide
  have hu : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by decide
  unfold pairSum e
  rw [(h2 i).1, sum_singleton, hu, sum_singleton, ← (h2 i).2,
    prod_insert (by simp)]

private theorem cross_deficits_three (hp : FullSupport p) {F : (ι → Bool) → Mk 3}
    (hF : Monotone F) {i j : Fin 3} (hij : i ≠ j) :
    upDeficit p F i + downDeficit p F j ≤ H (readingLaw p F) := by
  have hc : ∀ i j : Fin 3, i ≠ j → #({i, j}ᶜ : Finset (Fin 3)) ≤ 1 := by decide
  have h := upDeficit_add_downDeficit_le hp hF hij (R := {i, j}ᶜ) (S := ∅)
    (disjoint_empty_right _) (union_empty _)
  rw [pairSum_eq_zero _ (hc i j hij), pairSum_eq_zero _ (by simp), add_zero, add_zero] at h
  exact h

private theorem cubic_le_of_deficits {x s w u d H E : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hud : u + d ≤ H)
    (he : x * H + E ≤ (w + x) * u + (s + x) * d) : E ≤ max s w * H := by
  have hw : w + x ≤ max s w + x := add_le_add (le_max_right s w) le_rfl
  have hs' : s + x ≤ max s w + x := add_le_add (le_max_left s w) le_rfl
  have hM : 0 ≤ max s w + x := add_nonneg (le_max_of_le_left hs) hx
  have h1 : (w + x) * u + (s + x) * d ≤ (max s w + x) * (u + d) :=
    calc (w + x) * u + (s + x) * d
        ≤ (max s w + x) * u + (max s w + x) * d :=
          add_le_add (mul_le_mul_of_nonneg_right hw hu) (mul_le_mul_of_nonneg_right hs' hd)
      _ = (max s w + x) * (u + d) := (mul_add ..).symm
  have h2 : (max s w + x) * (u + d) ≤ (max s w + x) * H :=
    mul_le_mul_of_nonneg_left hud hM
  have h := he.trans (h1.trans h2)
  rw [add_mul, add_comm (max s w * H)] at h
  exact le_of_add_le_add_left h

/-- For three colours the cross-deficit estimates imply both inequalities cutting out the
image-law region. It suffices to choose the smaller of two up-deficits. -/
theorem H_nonneg_and_e_three_le_max_mul_H_three (hp : FullSupport p) {F : (ι → Bool) → Mk 3}
    (hF : Monotone F) :
    0 ≤ H (readingLaw p F) ∧ e 3 (readingLaw p F) ≤
      max (readingLaw p F .bot) (readingLaw p F .top) * H (readingLaw p F) := by
  obtain ⟨i, hi⟩ : ∃ i, upDeficit p F i + downDeficit p F i ≤ H (readingLaw p F) := by
    rcases le_total (upDeficit p F 0) (upDeficit p F 1) with h | h
    · exact ⟨0, (add_le_add_left h _).trans
        (cross_deficits_three hp hF (i := 1) (j := 0) (by decide))⟩
    · exact ⟨1, (add_le_add_left h _).trans
        (cross_deficits_three hp hF (i := 0) (j := 1) (by decide))⟩
  have hu := upDeficit_nonneg hp hF i
  have hd := downDeficit_nonneg hp hF i
  have he := mul_add_le_upDeficit_add_downDeficit hp hF i
  rw [mul_add, atom_mul_pairSum_compl_three] at he
  exact ⟨(add_nonneg hu hd).trans hi, cubic_le_of_deficits
    (readingLaw_nonneg hp.isBias F _) (readingLaw_nonneg hp.isBias F _) hu hd hi he⟩

end PosetLaws.Mk
