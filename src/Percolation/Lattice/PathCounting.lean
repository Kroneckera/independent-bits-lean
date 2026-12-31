/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Network.Inside
public import Percolation.Network.OpenPath

/-!
# Bounds by counting paths

Outline: `GUIDE.md` §12.3.

A connection between distant vertices contains a long open path without repeated vertices, and the
mean number of such paths is easy to bound (`Percolation.Network.OpenPath`).

* `Lattice.twoPoint_le_sum_step`: `τ(x, y)` is at most `p` times the sum of `τ(u, y)` over the
  neighbours `u` of `x` (the first step of a connection, `Network.connProb_le_sum_mul`).
* On `ℤ^d` a path of `n + 1` steps has at most `2 d` choices for the first step and `2 d - 1` for
  every other step, so it exists with probability at most `2 d p ((2 d - 1) p) ^ n`
  (`Lattice.measureReal_hasOpenPath_le_mul_pow`). Hence `τ(x, y) ≤ (2 d p) ^ ‖y - x‖₁`
  (`Lattice.twoPoint_le_pow_oneNorm`) and `π(n) ≤ (2 d p) ^ n` (`Lattice.armProb_le_pow`), without
  a condition on `p`; `Lattice.twoPoint_le_mul_pow` and
  `Lattice.armProb_succ_le_mul_pow` are the sharper forms.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-- A path that has just left a neighbour has `2 d - 1` choices for each step. -/
private theorem measureReal_hasOpenPath_le_pow_of_mem (p : unitInterval) (n : ℕ) {S : Set (Site d)}
    {x : Site d} {e₀ : Bond d} (hx : x ∈ (network d).members e₀)
    (hS : ∃ z ∈ (network d).members e₀, z ∈ S) (hxS : x ∉ S) :
    (law d p).real {ω | (network d).HasOpenPath ω n S x} ≤ ((2 * d - 1) * p : ℝ) ^ n := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Fin.pos e₀.2
  have hc : (0 : ℝ) ≤ (2 * d - 1) * p := mul_nonneg (by linarith) p.property.1
  induction n generalizing S x e₀ with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, hz, hzS⟩ := hS
    refine ((isBond_network d).measureReal_hasOpenPath_succ_le (fun _ => p)
      (T := (incidentBonds x).erase e₀) (pow_nonneg hc n) ?_
      fun e _ he y hy hyS => ih hy ⟨x, he, Set.mem_insert x S⟩ hyS).trans_eq ?_
    · rintro e he ⟨y, hy, hyS⟩
      refine Finset.mem_erase.2 ⟨?_, mem_incidentBonds.2 he⟩
      rintro rfl
      -- the bond `e₀` leads from `x` to `z ∈ S` only
      have hxz : x ≠ z := fun h => hxS (h ▸ hzS)
      rcases (isBond_network d).eq_or_eq_of_mem hx hz hxz hy with rfl | rfl
      exacts [hyS (Set.mem_insert y S), hyS (Set.mem_insert_of_mem x hzS)]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (mem_incidentBonds.2 hx), card_incidentBonds,
        nsmul_eq_mul, Nat.cast_pred (by have := Fin.pos e₀.2; omega), pow_succ']
      push_cast
      ring

/-- **Counting paths**: an open path of `n + 1` steps from `x` without repeated sites exists with
probability at most `2 d p ((2 d - 1) p) ^ n`. -/
theorem measureReal_hasOpenPath_le_mul_pow (p : unitInterval) (n : ℕ) (x : Site d) :
    (law d p).real {ω | (network d).HasOpenPath ω (n + 1) ∅ x} ≤
      2 * d * p * ((2 * d - 1) * p : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : {ω | (network 0).HasOpenPath ω (n + 1) ∅ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨e, _⟩ => e.2.elim0
    simp [this]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ((isBond_network d).measureReal_hasOpenPath_succ_le (fun _ => p) (T := incidentBonds x)
    (pow_nonneg (mul_nonneg (by linarith) p.property.1) n) (fun e he _ => mem_incidentBonds.2 he)
    fun e _ he y hy hyS => measureReal_hasOpenPath_le_pow_of_mem p n hy
      ⟨x, he, Set.mem_insert x ∅⟩ hyS).trans_eq (by simp)

/-- An open path of `n` steps from `x` without repeated sites exists with probability at most
`(2 d p) ^ n`. -/
theorem measureReal_hasOpenPath_le_pow (p : unitInterval) (n : ℕ) (x : Site d) :
    (law d p).real {ω | (network d).HasOpenPath ω n ∅ x} ≤ (2 * d * p : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    refine (measureReal_hasOpenPath_le_mul_pow p n x).trans ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hp := p.property.1
    rw [pow_succ']
    gcongr
    · exact mul_nonneg (by linarith) hp
    · linarith

/-! ### The two-point function -/

/-- **The first step**: a connection from `x` to `y ≠ x` starts with one of the `2 d` bonds at `x`,
so `τ(x, y)` is at most `p` times the sum of `τ(u, y)` over the neighbours `u` of `x`. -/
theorem twoPoint_le_sum_step (p : unitInterval) {x y : Site d} (h : x ≠ y) :
    twoPoint p x y ≤ p * ∑ i, (twoPoint p (x + step i) y + twoPoint p (x - step i) y) := by
  refine (Network.connProb_le_sum_mul (fun _ => p) (T := incidentBonds x)
    (fun e he _ => mem_incidentBonds.2 he) h).trans_eq ?_
  have h1 : ∀ i, ((network d).members (x, i)).erase x = {x + step i} := fun i => by
    rw [members_network, Finset.erase_insert (by simp)]
  have h2 : ∀ i, ((network d).members (x - step i, i)).erase x = {x - step i} := fun i => by
    rw [members_network, Finset.pair_comm, sub_add_cancel,
      Finset.erase_insert (by simp [eq_sub_iff_add_eq])]
  simp only [sum_incidentBonds, h1, h2, Finset.sum_singleton, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  rfl

/-- Sites at the `ℓ¹` distance `n` are connected only if there is an open path of `n` steps. -/
theorem hasOpenPath_of_conn_oneNorm {ω : Bond d → Bool} {x : Site d}
    (h : (network d).conn ω 0 x) : (network d).HasOpenPath ω (oneNorm x) ∅ 0 :=
  Network.hasOpenPath_of_conn (N := oneNorm) (fun _ _ hu _ hv => oneNorm_le_add_one_of_mem hu hv) h
    (by simp)

/-- **Decay of the two-point function by counting paths**: `τ(x, y) ≤ (2 d p) ^ ‖y - x‖₁`, for every
bias. -/
theorem twoPoint_le_pow_oneNorm (p : unitInterval) (x y : Site d) :
    twoPoint p x y ≤ (2 * d * p : ℝ) ^ oneNorm (y - x) := by
  rw [twoPoint_eq_zero_sub]
  exact (measureReal_mono fun ω h => hasOpenPath_of_conn_oneNorm h).trans
    (measureReal_hasOpenPath_le_pow p _ 0)

/-- The sharper form of `twoPoint_le_pow_oneNorm`, with `2 d - 1` choices for every step after the
first. -/
theorem twoPoint_le_mul_pow (p : unitInterval) {x y : Site d} (h : x ≠ y) :
    twoPoint p x y ≤ 2 * d * p * ((2 * d - 1) * p : ℝ) ^ (oneNorm (y - x) - 1) := by
  have hn : oneNorm (y - x) - 1 + 1 = oneNorm (y - x) :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun h' => h (sub_eq_zero.1
      (oneNorm_eq_zero.1 h')).symm)
  rw [twoPoint_eq_zero_sub]
  refine (measureReal_mono fun ω h => ?_).trans (measureReal_hasOpenPath_le_mul_pow p _ 0)
  rw [Set.mem_ofPred_eq, hn]
  exact hasOpenPath_of_conn_oneNorm h

/-! ### The one-arm probability -/

/-- The site `0` is connected to the sphere of radius `n` only if there is an open path of `n`
steps. -/
theorem hasOpenPath_of_conn_sphere {ω : Bond d → Bool} {n : ℕ}
    (h : ∃ x ∈ sphere d n, (network d).conn ω 0 x) : (network d).HasOpenPath ω n ∅ 0 := by
  obtain ⟨x, hx, h⟩ := h
  exact Network.hasOpenPath_of_conn (N := supNorm)
    (fun _ _ hu _ hv => supNorm_le_add_one_of_mem hu hv) h (by simp [mem_sphere.1 hx])

/-- **Decay of the one-arm probability by counting paths**: `π(n) ≤ (2 d p) ^ n`, for every bias. -/
theorem armProb_le_pow (d : ℕ) (p : unitInterval) (n : ℕ) :
    armProb d p n ≤ (2 * d * p : ℝ) ^ n :=
  (measureReal_mono fun _ h => hasOpenPath_of_conn_sphere h).trans
    (measureReal_hasOpenPath_le_pow p n 0)

/-- The sharper form of `armProb_le_pow`, with `2 d - 1` choices for every step after the first. -/
theorem armProb_succ_le_mul_pow (d : ℕ) (p : unitInterval) (n : ℕ) :
    armProb d p (n + 1) ≤ 2 * d * p * ((2 * d - 1) * p : ℝ) ^ n :=
  (measureReal_mono fun _ h => hasOpenPath_of_conn_sphere h).trans
    (measureReal_hasOpenPath_le_mul_pow p n 0)

end Percolation.Lattice
