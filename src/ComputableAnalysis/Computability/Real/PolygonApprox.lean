/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Polygon
public import ComputableAnalysis.Computability.Partrec
public import ComputableAnalysis.Computability.Primrec.Nat
public import Mathlib.Computability.Primrec.List

/-!
# Approximating Lipschitz functions by rational polygons

On a rational closed interval `J`, the polygon through `N + 1` equally spaced sample points with
rational ordinates within `η` of the values of an `L`-Lipschitz function `f` is within
`η + L |J| / N` of `f` on `J`. With `N` and the sampling precision chosen from `L`, `J` and the
target precision `k`, this gives polygons within `2⁻ᵏ` of `f`, computable from `(J, k)` whenever
the rational approximations of `f` at rational points and the Lipschitz constant are computable.

## Main definitions

* `RatPolygon.ofSamples J N v`: the polygon through `N + 1` equally spaced points of `J` with the
  ordinates `v 0, …, v N`.

## Main statements

* `RatPolygon.isValid_ofSamples`, `RatPolygon.abs_eval_ofSamples_sub_le`: validity and the
  interpolation error.
* `RatPolygon.exists_computable_approx`: polygons within `2⁻ᵏ` of a Lipschitz family with
  computable rational values, computable from the parameter, the interval and `k`.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000, §6.1 (computable functions on compact
  intervals; polygonal approximation of functions with a computable modulus of continuity).
-/

@[expose] public section

open Set

namespace RatPolygon

/-- The polygon through `N + 1` equally spaced points of `J`, with the ordinates `v 0, …, v N`. -/
def ofSamples (J : ℚ × ℚ) (N : ℕ) (v : ℕ → ℚ) : RatPolygon :=
  (List.range (N + 1)).map fun i : ℕ => (J.1 + i * (J.2 - J.1) / N, v i)

/-- The polygon through equally spaced points of a nondegenerate interval is valid. -/
theorem isValid_ofSamples {J : ℚ × ℚ} (hJ : J.1 < J.2) {N : ℕ} (hN : 0 < N) (v : ℕ → ℚ) :
    (ofSamples J N v).IsValid := by
  refine ⟨fun h => ?_, ?_⟩
  · have hlen := congrArg List.length h
    simp [ofSamples] at hlen
  · unfold ofSamples
    rw [List.pairwise_map]
    have hpos : 0 < (J.2 - J.1) / N := div_pos (sub_pos.2 hJ) (by exact_mod_cast hN)
    have e : ∀ k : ℕ, J.1 + (k : ℚ) * (J.2 - J.1) / N = J.1 + k * ((J.2 - J.1) / N) :=
      fun k => by rw [mul_div_assoc]
    have hr : List.Pairwise (fun a b : ℕ => a < b) (List.range (N + 1)) :=
      List.pairwise_lt_range
    refine hr.imp fun {i j} hij => ?_
    change J.1 + (i : ℚ) * (J.2 - J.1) / N < J.1 + (j : ℚ) * (J.2 - J.1) / N
    rw [e i, e j]
    have hij' : (i : ℚ) < j := by exact_mod_cast hij
    have := mul_lt_mul_of_pos_right hij' hpos
    linarith

/-- A valid polygon takes at each of its vertices the value of the vertex ordinate. -/
private theorem eval_vertex_of_isValid {P : RatPolygon} (hP : P.IsValid) {p : ℚ × ℚ}
    (hp : p ∈ P) : P.eval (p.1 : ℝ) = (p.2 : ℝ) := by
  induction P with
  | nil => simp at hp
  | cons u Q ih =>
    obtain ⟨-, hpw⟩ := hP
    cases Q with
    | nil =>
      rw [List.mem_singleton] at hp
      subst hp
      rw [eval_singleton]
    | cons v R =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨huQ, hpwQ⟩ := hpw
      have hQ : RatPolygon.IsValid (v :: R) := ⟨List.cons_ne_nil _ _, hpwQ⟩
      have hvR : ∀ w ∈ R, v.1 < w.1 := (List.pairwise_cons.1 hpwQ).1
      have huv : u.1 < v.1 := huQ v List.mem_cons_self
      rw [List.mem_cons] at hp
      rw [eval_cons_cons]
      rcases hp with h | hpQ
      · rw [h, ite_eq_left le_rfl]
      · have h1 : u.1 < p.1 := huQ p hpQ
        have c1 : ¬ ((p.1 : ℚ) : ℝ) ≤ ((u.1 : ℚ) : ℝ) := by
          rw [not_le, Rat.cast_lt]
          exact h1
        rw [ite_eq_right c1]
        by_cases c2 : ((p.1 : ℚ) : ℝ) ≤ ((v.1 : ℚ) : ℝ)
        · rw [ite_eq_left c2]
          rcases List.mem_cons.1 hpQ with h' | hpR
          · have hne : ((v.1 : ℚ) : ℝ) - ((u.1 : ℚ) : ℝ) ≠ 0 := by
              rw [sub_ne_zero]
              exact_mod_cast huv.ne'
            rw [h', div_self hne]
            ring
          · exact absurd c2 (by rw [not_le, Rat.cast_lt]; exact hvR p hpR)
        · rw [ite_eq_right c2]
          exact ih hQ hpQ

/-- Convex combinations: if `A`, `B` are within `η` of `α`, `β`, and `α`, `β` are within `d` of
`y`, then `A + (B - A) λ` is within `η + d` of `y`, for `λ ∈ [0, 1]`. -/
private theorem abs_add_mul_sub_le {A B α β y η d lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hA : |A - α| ≤ η) (hB : |B - β| ≤ η) (hα : |α - y| ≤ d) (hβ : |β - y| ≤ d) :
    |A + (B - A) * lam - y| ≤ η + d := by
  rw [abs_le] at hA hB hα hβ ⊢
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hα1, hα2⟩ := hα
  obtain ⟨hβ1, hβ2⟩ := hβ
  have h1 : 0 ≤ 1 - lam := sub_nonneg.2 hl1
  constructor
  · nlinarith [mul_nonneg h1 (show 0 ≤ (A - y) + (η + d) by linarith),
      mul_nonneg hl0 (show 0 ≤ (B - y) + (η + d) by linarith)]
  · nlinarith [mul_nonneg h1 (show 0 ≤ (η + d) - (A - y) by linarith),
      mul_nonneg hl0 (show 0 ≤ (η + d) - (B - y) by linarith)]

/-- A Lipschitz function moves by at most `L` times a bound on the distance of the points. -/
private theorem abs_sub_le_mul_of_lipschitzOn {f : ℝ → ℝ} {s : Set ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f s) {p q : ℝ} (hp : p ∈ s) (hq : q ∈ s) {d : ℝ}
    (hd : |p - q| ≤ d) : |f p - f q| ≤ L * d :=
  (hf.dist_le_mul p hp q hq).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)

/-- For `a < b` and `N > 0`, a point `x` of `[a, b]` lies in some segment
`[a + i h, a + (i + 1) h]` with `i < N`, where `h = (b - a) / N`. -/
private theorem exists_segment_index {a b x : ℝ} {N : ℕ} (hN : 0 < N) (hab : a < b)
    (hx : x ∈ Icc a b) :
    ∃ i : ℕ, i < N ∧ a + i * ((b - a) / N) ≤ x ∧ x ≤ a + (i + 1) * ((b - a) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (b - a) / N := ⟨_, rfl⟩
  rw [← hH]
  have hHpos : 0 < H := by rw [hH]; exact div_pos (sub_pos.2 hab) hNR
  have hNH : (N : ℝ) * H = b - a := by rw [hH]; field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - a) / H := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (sub_nonneg.2 hx.1) hHpos.le
  have hsN : s ≤ N := by
    rw [hs, div_le_iff₀ hHpos]
    linarith [hx.2]
  have hxs : x - a = s * H := by rw [hs, div_mul_cancel₀ _ hHpos.ne']
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = min ⌊s⌋₊ (N - 1) := ⟨_, rfl⟩
  have hiN : i < N := by
    rw [hi]
    exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)
  have hi_le : (i : ℝ) ≤ s := by
    rw [hi]
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hs0)
  have hs_le : s ≤ (i : ℝ) + 1 := by
    rcases le_total ⌊s⌋₊ (N - 1) with h | h
    · rw [hi, min_eq_left h]
      exact (Nat.lt_floor_add_one s).le
    · rw [hi, min_eq_right h]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have h1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
        exact_mod_cast h1
      rw [hcast]
      exact hsN
  refine ⟨i, hiN, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hi_le hHpos.le
    linarith
  · have := mul_le_mul_of_nonneg_right hs_le hHpos.le
    linarith

/-- **Interpolation error.** If `f` is `L`-Lipschitz on `J` and the ordinates are within `η` of
the values of `f` at the sample points, the polygon is within `η + L (J.2 - J.1) / N` of `f` on
`J`. -/
theorem abs_eval_ofSamples_sub_le {J : ℚ × ℚ} (hJ : J.1 < J.2) {N : ℕ} (hN : 0 < N)
    {v : ℕ → ℚ} {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzOnWith L f (Icc (J.1 : ℝ) J.2))
    {η : ℝ}
    (hv : ∀ i ≤ N, |(v i : ℝ) - f ((J.1 + i * (J.2 - J.1) / N : ℚ) : ℝ)| ≤ η) :
    ∀ x ∈ Icc (J.1 : ℝ) J.2,
      |(ofSamples J N v).eval x - f x| ≤ η + L * (((J.2 : ℝ) - J.1) / N) := by
  intro x hx
  have hJR : (J.1 : ℝ) < J.2 := by exact_mod_cast hJ
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((J.2 : ℝ) - J.1) / N := ⟨_, rfl⟩
  have hHpos : 0 < H := by rw [hH]; exact div_pos (sub_pos.2 hJR) hNR
  have hNH : (N : ℝ) * H = (J.2 : ℝ) - J.1 := by
    have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
    rw [hH]
    field_simp
  obtain ⟨i, hiN, hi1, hi2⟩ := exists_segment_index hN hJR hx
  rw [← hH] at hi1 hi2 ⊢
  have hP := isValid_ofSamples hJ hN v
  -- the abscissas of the polygon in real form
  have hcast : ∀ k : ℕ, ((J.1 + k * (J.2 - J.1) / N : ℚ) : ℝ) = (J.1 : ℝ) + k * H := by
    intro k
    rw [hH]
    push_cast
    ring
  have hvert : ∀ k ≤ N, (ofSamples J N v).eval ((J.1 : ℝ) + k * H) = (v k : ℝ) := by
    intro k hk
    have hmem : ((J.1 + k * (J.2 - J.1) / N : ℚ), v k) ∈ ofSamples J N v := by
      unfold ofSamples
      exact List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩
    rw [← hcast k]
    exact eval_vertex_of_isValid hP hmem
  have hv' : ∀ k ≤ N, |(v k : ℝ) - f ((J.1 : ℝ) + k * H)| ≤ η := by
    intro k hk
    have := hv k hk
    rwa [hcast k] at this
  -- the segment `[u, w]` contains no abscissa in its interior
  -- the right endpoint of the segment, in the form `J.1 + (i + 1) H`
  have hvert' : (ofSamples J N v).eval ((J.1 : ℝ) + ((i : ℝ) + 1) * H) = (v (i + 1) : ℝ) := by
    exact_mod_cast hvert (i + 1) hiN
  have hB : |(v (i + 1) : ℝ) - f ((J.1 : ℝ) + ((i : ℝ) + 1) * H)| ≤ η := by
    exact_mod_cast hv' (i + 1) hiN
  have huw : (J.1 : ℝ) + i * H < (J.1 : ℝ) + ((i : ℝ) + 1) * H := by
    nlinarith
  have hPuw : ∀ p ∈ ofSamples J N v,
      ((p.1 : ℚ) : ℝ) ∉ Ioo ((J.1 : ℝ) + i * H) ((J.1 : ℝ) + ((i : ℝ) + 1) * H) := by
    intro p hp' hpI
    unfold ofSamples at hp'
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp'
    dsimp only at hpI
    rw [hcast k] at hpI
    obtain ⟨h1, h2⟩ := hpI
    have h1' : (i : ℝ) < k := lt_of_mul_lt_mul_right (by linarith) hHpos.le
    have h2' : (k : ℝ) < (i : ℝ) + 1 := lt_of_mul_lt_mul_right (by linarith) hHpos.le
    have h1'' : i < k := by exact_mod_cast h1'
    have h2'' : k < i + 1 := by exact_mod_cast h2'
    omega
  have hxI : x ∈ Icc ((J.1 : ℝ) + i * H) ((J.1 : ℝ) + ((i : ℝ) + 1) * H) := ⟨hi1, hi2⟩
  have hint := eval_eq_of_forall_notMem_Ioo hP huw hPuw hxI
  have hlam0 : 0 ≤ (x - ((J.1 : ℝ) + i * H)) /
      (((J.1 : ℝ) + ((i : ℝ) + 1) * H) - ((J.1 : ℝ) + i * H)) :=
    div_nonneg (by linarith) (by linarith)
  have hlam1 : (x - ((J.1 : ℝ) + i * H)) /
      (((J.1 : ℝ) + ((i : ℝ) + 1) * H) - ((J.1 : ℝ) + i * H)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  -- the abscissas of the segment lie in `J`
  have hiN1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N from hiN)
  have hwJ : (J.1 : ℝ) + ((i : ℝ) + 1) * H ≤ J.2 := by
    have := mul_le_mul_of_nonneg_right hiN1 hHpos.le
    linarith
  have hu_mem : (J.1 : ℝ) + i * H ∈ Icc (J.1 : ℝ) J.2 :=
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hHpos.le],
      by linarith [hx.2]⟩
  have hw_mem : (J.1 : ℝ) + ((i : ℝ) + 1) * H ∈ Icc (J.1 : ℝ) J.2 :=
    ⟨by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) hHpos.le], hwJ⟩
  have hd1 : |((J.1 : ℝ) + i * H) - x| ≤ H := by
    rw [abs_le]
    constructor <;> linarith
  have hd2 : |((J.1 : ℝ) + ((i : ℝ) + 1) * H) - x| ≤ H := by
    rw [abs_le]
    constructor <;> linarith
  rw [hint, hvert i hiN.le, hvert']
  exact abs_add_mul_sub_le hlam0 hlam1 (hv' i hiN.le) hB
    (abs_sub_le_mul_of_lipschitzOn hf hu_mem hx hd1)
    (abs_sub_le_mul_of_lipschitzOn hf hw_mem hx hd2)

/-- **Polygons approximating Lipschitz functions**: a family `f a` that is Lipschitz on `s a`
with a computable constant and has computable rational approximations at the rational points of
`s a` has valid polygons within `2⁻ᵏ` on every rational closed interval `J ⊆ s a`, computable
from `(a, J, k)`. -/
theorem exists_computable_approx {α : Type*} [Primcodable α] {f : α → ℝ → ℝ}
    {s : α → Set ℝ} {g : α → ℚ → ℕ → ℚ}
    (hg : Computable fun x : α × ℚ × ℕ => g x.1 x.2.1 x.2.2)
    (hgf : ∀ a (x : ℚ), (x : ℝ) ∈ s a → ∀ k, |(g a x k : ℝ) - f a x| ≤ ((2 : ℝ) ^ k)⁻¹)
    {L : α → ℕ} (hL : Computable L) (hfL : ∀ a, LipschitzOnWith (L a) (f a) (s a)) :
    ∃ P : α → ℚ × ℚ → ℕ → RatPolygon,
      Computable (fun x : α × (ℚ × ℚ) × ℕ => P x.1 x.2.1 x.2.2) ∧
        ∀ a J k, J.1 ≤ J.2 → Icc (J.1 : ℝ) J.2 ⊆ s a → (P a J k).IsValid ∧
          ∀ x ∈ Icc (J.1 : ℝ) J.2, |(P a J k).eval x - f a x| ≤ ((2 : ℝ) ^ k)⁻¹ := by
  -- the number of subintervals and the sample points
  let M : α → ℚ × ℚ → ℕ → ℕ := fun a J k => (L a * ⌈J.2 - J.1⌉.toNat + 1) * 2 ^ (k + 1)
  let t : α → ℚ × ℚ → ℕ → ℕ → ℚ := fun a J k i => J.1 + i * (J.2 - J.1) / M a J k
  refine ⟨fun a J k => if J.1 < J.2 then ofSamples J (M a J k) (fun i => g a (t a J k i) (k + 1))
    else [(J.1, g a J.1 k)], ?_, fun a J k hJ hJs => ?_⟩
  · -- computability
    -- the number of subintervals, from `(L a, J, k)`
    have hLp : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => p.1 := Primrec.fst
    have hJ1p : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => p.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hJ2p : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => p.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hkp : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
    have hcp0 := Primrec.int_toNat.comp (Primrec.rat_ceil.comp (Primrec.rat_sub.comp hJ2p hJ1p))
    have hcp : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => ⌈p.2.1.2 - p.2.1.1⌉.toNat := hcp0
    have h1p0 := Primrec.nat_add.comp (Primrec.nat_mul.comp hLp hcp)
      (Primrec.const (α := ℕ × (ℚ × ℚ) × ℕ) 1)
    have h1p : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => p.1 * ⌈p.2.1.2 - p.2.1.1⌉.toNat + 1 := h1p0
    have h2p0 := Primrec.nat_pow.comp (Primrec.const (α := ℕ × (ℚ × ℚ) × ℕ) 2)
      (Primrec.succ.comp hkp)
    have h2p : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ => 2 ^ (p.2.2 + 1) := h2p0
    have hMp0 := Primrec.nat_mul.comp h1p h2p
    have hMp : Primrec fun p : ℕ × (ℚ × ℚ) × ℕ =>
        (p.1 * ⌈p.2.1.2 - p.2.1.1⌉.toNat + 1) * 2 ^ (p.2.2 + 1) := hMp0
    have hLx0 := (hL.comp (Computable.fst (α := α) (β := (ℚ × ℚ) × ℕ))).pair
      (Computable.snd (α := α) (β := (ℚ × ℚ) × ℕ))
    have hLx : Computable fun x : α × (ℚ × ℚ) × ℕ => (L x.1, x.2) := hLx0
    have hM0 := hMp.to_comp.comp hLx
    have hM : Computable fun x : α × (ℚ × ℚ) × ℕ => M x.1 x.2.1 x.2.2 := hM0
    -- the sample points, from `(J, N, i)`
    have hJ1q : Primrec fun q : (ℚ × ℚ) × ℕ × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
    have hJ2q : Primrec fun q : (ℚ × ℚ) × ℕ × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
    have hNq : Primrec fun q : (ℚ × ℚ) × ℕ × ℕ => (q.2.1 : ℚ) :=
      Primrec.rat_natCast.comp (Primrec.fst.comp Primrec.snd)
    have hiq : Primrec fun q : (ℚ × ℚ) × ℕ × ℕ => (q.2.2 : ℚ) :=
      Primrec.rat_natCast.comp (Primrec.snd.comp Primrec.snd)
    have htp0 := Primrec.rat_add.comp hJ1q
      (Primrec.rat_div.comp (Primrec.rat_mul.comp hiq (Primrec.rat_sub.comp hJ2q hJ1q)) hNq)
    have htp : Primrec fun q : (ℚ × ℚ) × ℕ × ℕ =>
        q.1.1 + (q.2.2 : ℚ) * (q.1.2 - q.1.1) / (q.2.1 : ℚ) := htp0
    -- the vertices, from `((a, J, k), i)`
    have hy1 : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => y.1 := Computable.fst
    have hy2 : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => y.2 := Computable.snd
    have hya : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => y.1.1 := Computable.fst.comp hy1
    have hyJ : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => y.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp hy1)
    have hyk : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => y.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp hy1)
    have hq0 := hyJ.pair ((hM.comp hy1).pair hy2)
    have hq : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ =>
        (y.1.2.1, M y.1.1 y.1.2.1 y.1.2.2, y.2) := hq0
    have ht0 := htp.to_comp.comp hq
    have ht : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ => t y.1.1 y.1.2.1 y.1.2.2 y.2 := ht0
    have hv0 := hg.comp (hya.pair (ht.pair (Computable.succ.comp hyk)))
    have hv : Computable fun y : (α × (ℚ × ℚ) × ℕ) × ℕ =>
        g y.1.1 (t y.1.1 y.1.2.1 y.1.2.2 y.2) (y.1.2.2 + 1) := hv0
    have hR0 := Primrec.list_range.to_comp.comp (Computable.succ.comp hM)
    have hR : Computable fun x : α × (ℚ × ℚ) × ℕ => List.range (M x.1 x.2.1 x.2.2 + 1) := hR0
    have hS0 := Computable.list_map hR (ht.pair hv).to₂
    have hS : Computable fun x : α × (ℚ × ℚ) × ℕ =>
        ofSamples x.2.1 (M x.1 x.2.1 x.2.2) (fun i => g x.1 (t x.1 x.2.1 x.2.2 i) (x.2.2 + 1)) :=
      hS0
    -- the test and the degenerate polygon
    have hxa : Computable fun x : α × (ℚ × ℚ) × ℕ => x.1 := Computable.fst
    have hxk : Computable fun x : α × (ℚ × ℚ) × ℕ => x.2.2 :=
      Computable.snd.comp Computable.snd
    have hJ1 : Computable fun x : α × (ℚ × ℚ) × ℕ => x.2.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hJ2 : Computable fun x : α × (ℚ × ℚ) × ℕ => x.2.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hc0 := Primrec.rat_lt.decide.to_comp.comp hJ1 hJ2
    have hc : Computable fun x : α × (ℚ × ℚ) × ℕ => decide (x.2.1.1 < x.2.1.2) := hc0
    have hE0 := Computable.list_cons.comp (hJ1.pair (hg.comp (hxa.pair (hJ1.pair hxk))))
      (Computable.const (α := α × (ℚ × ℚ) × ℕ) ([] : RatPolygon))
    have hE : Computable fun x : α × (ℚ × ℚ) × ℕ => [(x.2.1.1, g x.1 x.2.1.1 x.2.2)] := hE0
    exact (Computable.cond hc hS hE).of_eq fun x => Bool.cond_decide _ _ _
  -- correctness
  have hJ1 : (J.1 : ℝ) ∈ Icc (J.1 : ℝ) J.2 := ⟨le_rfl, Rat.cast_le.2 hJ⟩
  by_cases h : J.1 < J.2
  · simp only [h, ↓reduceIte]
    have hw : 0 < J.2 - J.1 := sub_pos.2 h
    have hc : J.2 - J.1 ≤ (⌈J.2 - J.1⌉.toNat : ℚ) := by
      calc J.2 - J.1 ≤ (⌈J.2 - J.1⌉ : ℚ) := Int.le_ceil _
        _ ≤ ((⌈J.2 - J.1⌉.toNat : ℤ) : ℚ) := by exact_mod_cast Int.self_le_toNat _
        _ = (⌈J.2 - J.1⌉.toNat : ℚ) := Int.cast_natCast _
    have hN : 0 < M a J k := by positivity
    refine ⟨isValid_ofSamples h hN _, fun x hx => ?_⟩
    have hf : LipschitzOnWith (L a) (f a) (Icc (J.1 : ℝ) J.2) := (hfL a).mono hJs
    have hmem : ∀ i ≤ M a J k, ((t a J k i : ℚ) : ℝ) ∈ Icc (J.1 : ℝ) J.2 := fun i hi => by
      have hNq : (0 : ℚ) < M a J k := by exact_mod_cast hN
      have hiq : (i : ℚ) ≤ M a J k := by exact_mod_cast hi
      have h0 : 0 ≤ (i : ℚ) * (J.2 - J.1) / M a J k := by positivity
      have h1 : (i : ℚ) * (J.2 - J.1) / M a J k ≤ J.2 - J.1 := by
        rw [div_le_iff₀ hNq]
        nlinarith
      constructor
      · exact_mod_cast (le_add_of_nonneg_right h0 : J.1 ≤ t a J k i)
      · exact_mod_cast (by linarith : t a J k i ≤ J.2)
    have hv : ∀ i ≤ M a J k, |((g a (t a J k i) (k + 1) : ℚ) : ℝ) - f a ((t a J k i : ℚ) : ℝ)| ≤
        ((2 : ℝ) ^ (k + 1))⁻¹ := fun i hi =>
      hgf a _ (hJs (hmem i hi)) (k + 1)
    refine (abs_eval_ofSamples_sub_le h hN hf hv x hx).trans ?_
    have hcR : (J.2 : ℝ) - J.1 ≤ (⌈J.2 - J.1⌉.toNat : ℝ) := by exact_mod_cast hc
    have hNR : (0 : ℝ) < M a J k := by exact_mod_cast hN
    have hMR : (M a J k : ℝ) = ((L a : ℝ) * (⌈J.2 - J.1⌉.toNat : ℕ) + 1) * 2 ^ (k + 1) := by
      simp only [M]
      push_cast
      ring
    have hb : ((L a : NNReal) : ℝ) * (((J.2 : ℝ) - J.1) / M a J k) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [NNReal.coe_natCast, ← mul_div_assoc, div_le_iff₀ hNR, hMR]
      have h2 : ((2 : ℝ) ^ (k + 1))⁻¹ * (((L a : ℝ) * (⌈J.2 - J.1⌉.toNat : ℕ) + 1) * 2 ^ (k + 1))
          = (L a : ℝ) * (⌈J.2 - J.1⌉.toNat : ℕ) + 1 := by
        field_simp
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left hcR (Nat.cast_nonneg (α := ℝ) (L a))]
    calc ((2 : ℝ) ^ (k + 1))⁻¹ + ((L a : NNReal) : ℝ) * (((J.2 : ℝ) - J.1) / M a J k)
        ≤ ((2 : ℝ) ^ (k + 1))⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ := by gcongr
      _ = ((2 : ℝ) ^ k)⁻¹ := by rw [pow_succ]; ring
  · simp only [h, ↓reduceIte]
    have hJe : J.1 = J.2 := le_antisymm hJ (not_lt.1 h)
    refine ⟨⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩, fun x hx => ?_⟩
    have hxJ : x = J.1 := by
      have := hx.2
      rw [← hJe] at this
      exact le_antisymm this hx.1
    subst hxJ
    exact hgf a J.1 (hJs hJ1) k

end RatPolygon
