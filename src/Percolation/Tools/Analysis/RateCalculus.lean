/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Expansions `f = a + O(g)`

Outline: `GUIDE.md` §10.6 (completeness of the polynomial test of nine registers).

Along a filter `l`, for a function `g` tending to `0`, write `f = a + O(g)` for
`(fun x => f x - a) =O[l] g`. Such functions tend to `a`, and the expansions are closed under
products, powers and inverses:

* `Asymptotics.IsBigO.tendsto_of_sub`: `f = a + O(g)` tends to `a`;
* `Asymptotics.IsBigO.mul_sub_mul`: `(a + O(g)) (b + O(g)) = a b + O(g)`;
* `Asymptotics.IsBigO.pow_sub_pow`: `(a + O(g)) ^ n = a ^ n + O(g)`;
* `Asymptotics.IsBigO.inv_sub_inv`: `(a + O(g))⁻¹ = a⁻¹ + O(g)` for `a ≠ 0`;
* `Asymptotics.IsBigO.sq_isLittleO`: the square of an `O(g)` function is `o(g)`.
-/

@[expose] public section

open Filter Topology

namespace Asymptotics.IsBigO

variable {α E F R 𝕜 : Type*} [NormedAddCommGroup F] {l : Filter α} {g : α → F}

/-- A function `a + O(g)`, for `g` tending to `0`, tends to `a`. -/
theorem tendsto_of_sub [NormedAddCommGroup E] {f : α → E} {a : E}
    (hf : (fun x => f x - a) =O[l] g) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 a) :=
  tendsto_sub_nhds_zero_iff.1 (hf.trans_tendsto hg)

/-- Products of expansions: `(a + O(g)) (b + O(g)) = a b + O(g)` for `g` tending to `0`. -/
theorem mul_sub_mul [NormedRing R] {f f' : α → R} {a b : R} (hf : (fun x => f x - a) =O[l] g)
    (hf' : (fun x => f' x - b) =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x => f x * f' x - a * b) =O[l] g := by
  have h : (fun x => (f x - a) * f' x) =O[l] g :=
    isBigO_norm_right.1 ((hf.norm_right.mul ((hf'.tendsto_of_sub hg).isBigO_one ℝ)).congr_right
      fun _ => mul_one _)
  exact (h.add (hf'.const_mul_left a)).congr_left fun x => by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]

/-- Powers of expansions: `(a + O(g)) ^ n = a ^ n + O(g)` for `g` tending to `0`. -/
theorem pow_sub_pow [NormedRing R] {f : α → R} {a : R} (hf : (fun x => f x - a) =O[l] g)
    (hg : Tendsto g l (𝓝 0)) (n : ℕ) : (fun x => f x ^ n - a ^ n) =O[l] g := by
  induction n with
  | zero => simpa only [pow_zero, sub_self] using isBigO_zero g l
  | succ n ih => simpa only [pow_succ] using ih.mul_sub_mul hf hg

/-- Inverses of expansions: `(a + O(g))⁻¹ = a⁻¹ + O(g)` for `a ≠ 0` and `g` tending to `0`. -/
theorem inv_sub_inv [NormedDivisionRing 𝕜] {f : α → 𝕜} {a : 𝕜} (ha : a ≠ 0)
    (hf : (fun x => f x - a) =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x => (f x)⁻¹ - a⁻¹) =O[l] g := by
  have hlim := hf.tendsto_of_sub hg
  have hsub : (fun x => a - f x) =O[l] fun x => ‖g x‖ := by
    simpa only [neg_sub] using hf.neg_left.norm_right
  have h : (fun x => (a - f x) * (f x)⁻¹) =O[l] g :=
    isBigO_norm_right.1 ((hsub.mul ((hlim.inv₀ ha).isBigO_one ℝ)).congr_right fun _ => mul_one _)
  refine (h.const_mul_left a⁻¹).congr' ?_ EventuallyEq.rfl
  filter_upwards [hlim.eventually_ne ha] with x hx
  rw [sub_mul, mul_inv_cancel₀ hx, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- The square of an `O(g)` function, for `g` tending to `0`, is `o(g)`. -/
theorem sq_isLittleO [NormedRing R] {f : α → R} (hf : f =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x => f x ^ 2) =o[l] g := by
  refine isLittleO_norm_right.1 (((hf.norm_right.mul_isLittleO
    ((isLittleO_one_iff ℝ).2 (hf.trans_tendsto hg))).congr_right fun _ => mul_one _).congr_left
      fun x => ?_)
  rw [sq]

end Asymptotics.IsBigO
