/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Alternative
public import Percolation.Lattice.Phase.PathStep

/-!
# Good scales

Source: *Monotone Functions of Independent Bits*, the chapter on the continuity of the transition.

A scale `h ≥ 6 d` is good for `p` if for all sites `u_0, …, u_R`, `R = ⌊h / (6 d)⌋`, with
`‖u_i - u_j‖ ≥ |i - j|` and all choices of quarter-faces of the cubes of radius `h` around them,
with probability at most `κ = (1 / (6400 (d + 6))) ³` no `u_i` is joined to its quarter-face inside
its cube.

* `Lattice.exists_isGoodScale`: if `n π_p(n) ^ A > C`, there is a good scale `h ≤ n`. The constants
  `A = armExp d` and `C = 4 ^ (flatStart d + 1)` depend only on the dimension.
* `Lattice.IsGoodScale.bernProb_hitEvent_sdiff_le`: one step
  (`Lattice.FaceBound.bernProb_hitEvent_sdiff_le`) on a good scale. Suppose that every site near a
  finite set `K` has a quarter-face in `T`. A site `o` far from `K` is joined to `K` and not to `T`
  with probability at most `κ ^ (1/3)`. The bonds outside a region around `K` may have any
  probabilities.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- **A good scale**: `h ≥ 6 d`, and for `R = ⌊h / (6 d)⌋` with probability at most
`(1 / (6400 (d + 6))) ³` none of the separated sites `u_0, …, u_R` is joined to its prescribed
quarter-face inside its cube of radius `h`. -/
def IsGoodScale (d : ℕ) (p : unitInterval) (h : ℕ) : Prop :=
  6 * d ≤ h ∧ FaceBound d p h (h / (6 * d) + 1) ((1 / 6400 / (d + 6)) ^ 3)

/-- `6 d + 1 ≤ 2 ^ (d + 5)`. -/
private theorem six_mul_add_one_le (d : ℕ) : 6 * d + 1 ≤ 2 ^ (d + 5) := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have h1 := Nat.one_le_two_pow (n := n)
    have h : 2 ^ (n + 5) = 32 * 2 ^ n := by ring
    rw [show n + 1 + 5 = (n + 5) + 1 by ring, pow_succ]
    omega

/-- `6400 (d + 6) ≤ 2 ^ (d + 16)`. -/
private theorem mul_add_six_le (d : ℕ) : 6400 * (d + 6) ≤ 2 ^ (d + 16) := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 16 = (n + 16) + 1 by ring, pow_succ]
    omega

/-- **There is a good scale**: if `n π_p(n) ^ A > C` with `A = armExp d` and
`C = 4 ^ (flatStart d + 1)`, some `h ≤ n` is a good scale for `p`. -/
theorem exists_isGoodScale (hd : 0 < d) {n : ℕ}
    (hn : (4 : ℝ) ^ (flatStart d + 1) < n * armProb d p n ^ armExp d) :
    ∃ h ≤ n, IsGoodScale d p h := by
  have ht : 0 < armProb d p n := (armProb_nonneg d p n).lt_of_ne fun h0 => by
    rw [← h0, zero_pow (armExp_pos d).ne', mul_zero] at hn
    exact absurd hn (not_lt.2 (by positivity))
  obtain ⟨L, hL, htL, h4⟩ :=
    exists_scale_four_pow_mul_le d ht (armProb_le_one d p n)
  have hLn : 4 ^ L < n := by
    have := lt_of_mul_lt_mul_right (h4.trans_lt hn) (pow_nonneg ht.le _)
    exact_mod_cast this
  obtain ⟨m, hLm, hm, hface⟩ := exists_faceBound (p := p) hd hL <| htL.trans <| by
    have h1 := one_lt_one_add_div_flatBase d
    have h2 := armProb_antitone d p hLn.le
    have h3 := ht.le
    gcongr
  have hdm : d + 5 ≤ m := by
    have : flatStart d = 2 * (flatExp d + d + 9) := rfl
    omega
  have h6 := six_mul_add_one_le d
  have hpow : 2 ^ m = 2 ^ (m - (d + 5)) * 2 ^ (d + 5) := by rw [← pow_add, Nat.sub_add_cancel hdm]
  have hle : 2 ^ (d + 5) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hdm
  have h4L : 2 ^ m ≤ 4 ^ L := (Nat.pow_le_pow_right two_pos hm).trans_eq (pow_mul 2 2 L)
  have hN : 2 ^ (m - (d + 5)) ≤ (2 ^ m - 1) / (6 * d) + 1 := by
    rw [← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le (by omega)]
    have h1 := Nat.one_le_two_pow (n := m - (d + 5))
    have h2 := Nat.mul_le_mul_left (2 ^ (m - (d + 5))) (show 6 * d ≤ 2 ^ (d + 5) by omega)
    rw [← hpow] at h2
    rw [Nat.sub_mul]
    omega
  refine ⟨2 ^ m - 1, by omega, by omega, fun x φ hx => ?_⟩
  refine ((measureReal_mono ?_).trans
    (hface x φ fun i hi j hj => hx i (hi.trans_le hN) j hj)).trans ?_
  · exact fun ω hω i hi => hω i (hi.trans_le hN)
  have hd6 : (0 : ℝ) < d + 6 := by positivity
  gcongr
  rw [div_pow, one_pow, div_div, one_div_le_one_div (by positivity) (by positivity)]
  exact_mod_cast mul_add_six_le d

variable {F : Finset (Bond d)} {q : F → ℝ} {h : ℕ}

/-- **One step on a good scale.** Let `h` be a good scale and `R = ⌊h / (6 d)⌋`. Suppose that every
site within the distance `R` of the finite set `K` has a quarter-face of radius `h` in `T`, and that
its cube of radius `h` lies in the region `D`. The bonds inside `D` have probabilities at least `p`,
the other bonds of the finite set `F` have any probabilities. Then a site `o` at a distance at least
`R` from `K` is joined to `K` and not to `T` with probability at most `1 / (6400 (d + 6))`. -/
theorem IsGoodScale.bernProb_hitEvent_sdiff_le (hh : IsGoodScale d p h) (hq : IsBias q)
    {D : Set (Site d)} (hF : ∀ e, ((network d).members e : Set (Site d)) ⊆ D → e ∈ F)
    (hpq : ∀ e : F, ((network d).members e : Set (Site d)) ⊆ D → (p : ℝ) ≤ q e)
    {K T : Finset (Site d)}
    (hstep : ∀ x : Site d, (∃ y ∈ K, supNorm (x - y) ≤ h / (6 * d)) →
      ∃ φ, (∀ y ∈ face h φ, x + y ∈ T) ∧ (cuboid x fun _ => h : Set (Site d)) ⊆ D)
    {o : Site d} (ho : ∀ y ∈ K, h / (6 * d) ≤ supNorm (o - y)) :
    bernProb q ((bondNetwork F).hitEvent K o \ (bondNetwork F).hitEvent T o) ≤
      1 / 6400 / (d + 6) :=
  hh.2.bernProb_hitEvent_sdiff_le hq (by positivity) hF hpq hstep ho

end Percolation.Lattice
