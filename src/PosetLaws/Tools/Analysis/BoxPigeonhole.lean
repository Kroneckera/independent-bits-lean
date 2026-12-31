/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Many close pairs among bounded points of a finite-dimensional space

Mathlib-only tool. Outline: GUIDE.md §7, the choice of a pair of bits of small folding cost.

Statement in words: if `l` points get one of `K` labels, at least `l² / K` ordered pairs of them
(the diagonal included) share a label (`sq_card_le_card_mul_card_filter_eq`, by Cauchy–Schwarz
on the label counts). Cut `[-ρ, ρ]` into `k` equal cells (`boxIndex`); two numbers of
`[-ρ, ρ]` in the same cell differ by at most `2ρ/k` (`abs_sub_le_of_boxIndex_eq`). Hence `l`
points of norm at most `ρ` in a real inner product space of dimension `d`, put into the `k^d`
boxes of orthonormal coordinates, have at least `l²/k^d - l` ordered pairs of distinct indices
at squared distance at most `d (2ρ/k)²` (`sq_card_div_sub_card_le_card_close_pairs`). The same
holds for vectors of `ℝ^P` with coordinate sum zero, a space of dimension `|P| - 1`
(`sq_card_div_sub_card_le_card_close_pairs_of_sum_eq_zero`).

Used for the pair of bits of small folding cost, GUIDE.md §7.4.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset Module

/-! ### Pigeonhole for pairs -/

/-- **Pigeonhole for pairs**: if the points of `s` get labels in a type of `K` elements, at
least `#s² / K` ordered pairs of points of `s` (the diagonal included) share a label. -/
theorem sq_card_le_card_mul_card_filter_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (β : ι → κ) :
    #s ^ 2 ≤ Fintype.card κ * #{p ∈ s ×ˢ s | β p.1 = β p.2} := by
  have h1 : #s = ∑ c : κ, #{i ∈ s | β i = c} :=
    card_eq_sum_card_fiberwise (fun i _ => mem_univ (β i))
  have h2 : #{p ∈ s ×ˢ s | β p.1 = β p.2} = ∑ c : κ, #{i ∈ s | β i = c} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : ι × ι => β p.1) (t := univ)
      (fun p _ => mem_univ _)]
    refine sum_congr rfl fun c _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product]
    grind
  rw [h2, h1, ← card_univ]
  exact sq_sum_le_card_mul_sum_sq

/-! ### Cells of an interval -/

/-- The index of the cell containing `t` when `[-ρ, ρ]` is cut into `k` equal cells
`[-ρ + 2ρj/k, -ρ + 2ρ(j+1)/k)`, the last one closed. -/
noncomputable def boxIndex (ρ : ℝ) (k : ℕ) (t : ℝ) : ℕ :=
  min ⌊(t + ρ) * k / (2 * ρ)⌋₊ (k - 1)

theorem boxIndex_lt {ρ : ℝ} {k : ℕ} (hk : 0 < k) (t : ℝ) : boxIndex ρ k t < k :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hk one_pos)

theorem boxIndex_le {ρ t : ℝ} {k : ℕ} (hρ : 0 < ρ) (ht : -ρ ≤ t) :
    (boxIndex ρ k t : ℝ) ≤ (t + ρ) * k / (2 * ρ) := by
  have hu : 0 ≤ (t + ρ) * k / (2 * ρ) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hu)

theorem le_boxIndex_add_one {ρ t : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 0 < k) (ht : t ≤ ρ) :
    (t + ρ) * k / (2 * ρ) ≤ boxIndex ρ k t + 1 := by
  rcases le_total ⌊(t + ρ) * k / (2 * ρ)⌋₊ (k - 1) with h | h
  · rw [boxIndex, min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [boxIndex, min_eq_right h]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      exact_mod_cast Nat.sub_add_cancel hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [hcast, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ρ)]
    have := mul_le_mul_of_nonneg_right (show t + ρ ≤ 2 * ρ by linarith) hk0
    linarith

/-- Two numbers of `[-ρ, ρ]` in the same cell differ by at most `2ρ/k`. -/
theorem abs_sub_le_of_boxIndex_eq {ρ t u : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 0 < k) (ht : |t| ≤ ρ)
    (hu : |u| ≤ ρ) (h : boxIndex ρ k t = boxIndex ρ k u) : |t - u| ≤ 2 * ρ / k := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have a1 := boxIndex_le (k := k) hρ ht1
  have a2 := le_boxIndex_add_one hρ hk ht2
  have b1 := boxIndex_le (k := k) hρ hu1
  have b2 := le_boxIndex_add_one hρ hk hu2
  rw [h] at a1 a2
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : t - u = ((t + ρ) * k / (2 * ρ) - (u + ρ) * k / (2 * ρ)) * (2 * ρ / k) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ / k)]
  exact mul_le_of_le_one_left (by positivity) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)

/-! ### Close pairs in an inner product space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem abs_repr_apply_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E)
    (c : ι) : |b.repr x c| ≤ ‖x‖ :=
  (Real.norm_eq_abs _ ▸ (b.repr x).norm_apply_le c).trans_eq (b.repr.norm_map x)

private theorem norm_sub_sq_eq_sum_repr {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x y : E) : ‖x - y‖ ^ 2 = ∑ c, (b.repr x c - b.repr y c) ^ 2 := by
  rw [← b.repr.norm_map, map_sub, EuclideanSpace.real_norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]

/-- **Box pigeonhole**: among points `x i` (`i ∈ s`) of norm at most `ρ` in a real inner product
space of dimension `d`, at least `#s² / k^d - #s` ordered pairs of distinct indices are at
squared distance at most `d (2ρ/k)²`. -/
theorem sq_card_div_sub_card_le_card_close_pairs [FiniteDimensional ℝ E] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (x : ι → E) {ρ : ℝ} (hρ : 0 < ρ) (hx : ∀ i ∈ s, ‖x i‖ ≤ ρ)
    {k : ℕ} (hk : 0 < k) :
    (#s : ℝ) ^ 2 / k ^ finrank ℝ E - #s ≤
      #{p ∈ s ×ˢ s | p.1 ≠ p.2 ∧ ‖x p.1 - x p.2‖ ^ 2 ≤ finrank ℝ E * (2 * ρ / k) ^ 2} := by
  set d := finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  let β : ι → Fin d → Fin k := fun i c => ⟨boxIndex ρ k (b.repr (x i) c), boxIndex_lt hk _⟩
  have hpig := sq_card_le_card_mul_card_filter_eq s β
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpig
  have hsub : {p ∈ s ×ˢ s | β p.1 = β p.2} ⊆
      {p ∈ s ×ˢ s | p.1 ≠ p.2 ∧ ‖x p.1 - x p.2‖ ^ 2 ≤ d * (2 * ρ / k) ^ 2} ∪ s.diag := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    rw [mem_union, mem_filter, mem_product, mem_diag]
    by_cases hne : p.1 = p.2
    · exact Or.inr ⟨hp.1.1, hne⟩
    · refine Or.inl ⟨hp.1, hne, ?_⟩
      rw [norm_sub_sq_eq_sum_repr b]
      calc ∑ c, (b.repr (x p.1) c - b.repr (x p.2) c) ^ 2 ≤ ∑ _c : Fin d, (2 * ρ / k) ^ 2 := by
            refine sum_le_sum fun c _ => ?_
            have hc : boxIndex ρ k (b.repr (x p.1) c) = boxIndex ρ k (b.repr (x p.2) c) :=
              congrArg Fin.val (congrFun hp.2 c)
            have h1 := (abs_repr_apply_le b (x p.1) c).trans (hx _ hp.1.1)
            have h2 := (abs_repr_apply_le b (x p.2) c).trans (hx _ hp.1.2)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_boxIndex_eq hρ hk h1 h2 hc) 2
        _ = d * (2 * ρ / k) ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [diag_card] at hcard
  have hK : (0 : ℝ) < (k : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hk) d
  rw [sub_le_iff_le_add, div_le_iff₀ hK]
  have hpig' : (#s : ℝ) ^ 2 ≤ (k : ℝ) ^ d * #{p ∈ s ×ˢ s | β p.1 = β p.2} := by
    exact_mod_cast hpig
  have hcard' : (#{p ∈ s ×ˢ s | β p.1 = β p.2} : ℝ) ≤
      #{p ∈ s ×ˢ s | p.1 ≠ p.2 ∧ ‖x p.1 - x p.2‖ ^ 2 ≤ d * (2 * ρ / k) ^ 2} + #s := by
    exact_mod_cast hcard
  calc (#s : ℝ) ^ 2 ≤ (k : ℝ) ^ d * #{p ∈ s ×ˢ s | β p.1 = β p.2} := hpig'
    _ ≤ (k : ℝ) ^ d *
        (#{p ∈ s ×ˢ s | p.1 ≠ p.2 ∧ ‖x p.1 - x p.2‖ ^ 2 ≤ d * (2 * ρ / k) ^ 2} + #s) := by
        gcongr
    _ = _ := mul_comm _ _

/-! ### Vectors of coordinate sum zero -/

variable {P : Type*} [Fintype P]

/-- The hyperplane of coordinate sum zero, the orthogonal complement of the all-ones vector of
`EuclideanSpace ℝ P`, has dimension `|P| - 1`. -/
theorem finrank_orthogonal_span_toLp_one [Nonempty P] :
    finrank ℝ (ℝ ∙ (WithLp.toLp 2 (fun _ : P => (1 : ℝ)) : EuclideanSpace ℝ P))ᗮ =
      Fintype.card P - 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ P) = (Fintype.card P - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := P); omega⟩
  refine Submodule.finrank_orthogonal_span_singleton fun h => ?_
  have h1 := congrArg (fun z : EuclideanSpace ℝ P => z.ofLp (Classical.arbitrary P)) h
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

theorem toLp_mem_orthogonal_span_toLp_one_iff (x : P → ℝ) :
    (WithLp.toLp 2 x : EuclideanSpace ℝ P) ∈
        (ℝ ∙ (WithLp.toLp 2 (fun _ : P => (1 : ℝ)) : EuclideanSpace ℝ P))ᗮ ↔ ∑ v, x v = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, star_trivial, mul_one]

/-- **Box pigeonhole for vectors of coordinate sum zero**: among vectors `x i` (`i ∈ s`) of
`ℝ^P` with coordinate sum zero and `∑ᵥ (x i v)² ≤ ρ²`, at least `#s² / k^(|P|-1) - #s` ordered
pairs of distinct indices have `∑ᵥ (x i v - x j v)² ≤ (|P| - 1) (2ρ/k)²`. -/
theorem sq_card_div_sub_card_le_card_close_pairs_of_sum_eq_zero [Nonempty P] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (x : ι → P → ℝ) (hsum : ∀ i ∈ s, ∑ v, x i v = 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i ∈ s, ∑ v, x i v ^ 2 ≤ ρ ^ 2) {k : ℕ} (hk : 0 < k) :
    (#s : ℝ) ^ 2 / k ^ (Fintype.card P - 1) - #s ≤
      #{p ∈ s ×ˢ s | p.1 ≠ p.2 ∧
        ∑ v, (x p.1 v - x p.2 v) ^ 2 ≤ (Fintype.card P - 1 : ℕ) * (2 * ρ / k) ^ 2} := by
  classical
  set W := (ℝ ∙ (WithLp.toLp 2 (fun _ : P => (1 : ℝ)) : EuclideanSpace ℝ P))ᗮ
  let y : ι → W := fun i =>
    if h : ∑ v, x i v = 0 then ⟨WithLp.toLp 2 (x i), (toLp_mem_orthogonal_span_toLp_one_iff _).2 h⟩
    else 0
  have hy : ∀ i ∈ s, (y i : EuclideanSpace ℝ P) = WithLp.toLp 2 (x i) := fun i hi => by
    simp [y, hsum i hi]
  have hyn : ∀ i ∈ s, ‖y i‖ ≤ ρ := fun i hi => by
    rw [← Submodule.norm_coe, hy i hi]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hx i hi
  have key := sq_card_div_sub_card_le_card_close_pairs s y hρ hyn hk
  rw [finrank_orthogonal_span_toLp_one] at key
  refine key.trans_eq ?_
  congr 2
  refine filter_congr fun p hp => ?_
  rw [mem_product] at hp
  rw [← Submodule.norm_coe, Submodule.coe_sub, hy _ hp.1, hy _ hp.2, ← WithLp.toLp_sub,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Pi.sub_apply]

end PosetLaws.Tools
