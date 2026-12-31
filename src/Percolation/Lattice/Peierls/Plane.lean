/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Lattice.Peierls.Square

/-!
# A square through two sites of `ℤ^d`

Outline: `GUIDE.md` §12.9.

Two sites of `ℤ^d`, `d ≥ 2`, need not lie in a coordinate plane, but they lie on a square that is
bent along a shortest path.

* `Lattice.exists_geodesic`: a shortest path between two sites that does not move the coordinates in
  which they agree.
* `Lattice.exists_square_through`: an injective map of a square `[0, a]²` into `ℤ^d` that carries
  neighbours to neighbours, the corner `(0, 0)` to `x` and a site `(a, b)` of the right side to `y`.
  The first coordinate of the square follows a shortest path, the second a coordinate direction in
  which `y - x` is smallest.
-/

@[expose] public section

open SimpleGraph

namespace Percolation.Lattice

variable {d : ℕ}

/-- **Shortest paths**: a path `γ 0 = x, …, γ n = y` of neighbours with `n = ‖y - x‖₁` steps, whose
`s`-th site has the `ℓ¹` distance `s` from `x`. It does not move the coordinates in which `x` and
`y` agree. -/
theorem exists_geodesic (x y : Site d) : ∃ γ : ℕ → Site d,
    γ 0 = x ∧ γ (oneNorm (y - x)) = y ∧
    (∀ s < oneNorm (y - x), (graph d).Adj (γ s) (γ (s + 1))) ∧
    (∀ s ≤ oneNorm (y - x), oneNorm (γ s - x) = s) ∧ ∀ i, y i = x i → ∀ s, γ s i = x i := by
  induction hn : oneNorm (y - x) generalizing y with
  | zero =>
    obtain rfl := sub_eq_zero.1 (oneNorm_eq_zero.1 hn)
    exact ⟨fun _ => y, rfl, rfl, by simp, by simp, fun _ _ _ => rfl⟩
  | succ n ih =>
    have hxy : y - x ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨z, i, hz, hzi⟩ := exists_oneNorm_add_one hxy
    have hz' : ∀ j ≠ i, z j = (y - x) j := fun j hj => by
      rcases hzi with h | h <;> rw [h] <;> simp [step_of_ne hj]
    have hzx : ∀ j, y j = x j → z j = 0 := fun j hj => by
      by_contra hzj
      obtain rfl : j = i := by
        by_contra hji
        exact hzj (by rw [hz' j hji, Pi.sub_apply, hj, sub_self])
      have : oneNorm (y - x) ≤ oneNorm z := Finset.sum_le_sum fun l _ => by
        rcases eq_or_ne l j with rfl | hl
        · simp [hj]
        · rw [hz' l hl]
      omega
    obtain ⟨γ, h₀, h₁, hadj, hnorm, hcoord⟩ := ih (x + z) (by rw [add_sub_cancel_left]; omega)
    refine ⟨fun s => if s ≤ n then γ s else y, by simp [h₀], by simp, fun s hs => ?_,
      fun s hs => ?_, fun j hj s => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hs | rfl
      · simpa [hs.le, Nat.succ_le_iff.2 hs] using hadj s hs
      · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, h₁]
        refine graph_adj.2 ⟨i, hzi.imp (fun h => ?_) fun h => ?_⟩
        · rw [add_assoc, ← h, add_sub_cancel]
        · rw [h]; abel
    · rcases hs.lt_or_eq with hs | rfl
      · simpa [Nat.lt_succ_iff.1 hs] using hnorm s (Nat.lt_succ_iff.1 hs)
      · simpa using hn
    · dsimp only
      split_ifs
      exacts [hcoord j (by simp [hzx j hj]) s, hj]

/-- **A square through two sites.** For `d ≥ 2` and sites `x`, `y` of `ℤ^d` there is a square
`[0, a]²` with a site `(a, b)`, `b ≤ a`, of its right side and an injective map `φ` of the square
into `ℤ^d` that carries neighbours to neighbours, `(0, 0)` to `x` and `(a, b)` to `y`. The image
lies in the box around `x` of the radius `‖y - x‖₁`. -/
theorem exists_square_through (hd : 2 ≤ d) (x y : Site d) :
    ∃ (a b : ℕ) (φ : squareGraph a →g graph d), b ≤ a ∧ φ (0, 0) = x ∧ φ (a, b) = y ∧
      Set.InjOn φ (Set.Iic (a, a)) ∧ ∀ u ≤ (a, a), φ u - x ∈ box d (oneNorm (y - x)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  -- `k` is a direction in which `y - x` is smallest, `σ` the sign of `y - x` in this direction
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => ((y - x) i).natAbs)
    Finset.univ_nonempty
  obtain ⟨m, hmk⟩ := exists_ne k
  obtain ⟨σ, hσ, hσk⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ((y - x) k).natAbs * σ = (y - x) k := by
    rcases le_total 0 ((y - x) k) with h | h
    exacts [⟨1, .inl rfl, by omega⟩, ⟨-1, .inr rfl, by omega⟩]
  set b := ((y - x) k).natAbs
  -- the path `γ` leads from `x` to the projection `w` of `y` along the direction `k`
  set w : Site d := y - (y - x) k • step k with hw
  have hwk : w k = x k := by simp [hw]
  have hwi : ∀ i ≠ k, w i = y i := fun i hi => by simp [hw, step_of_ne hi]
  obtain ⟨γ, h₀, h₁, hadj, hnorm, hcoord⟩ := exists_geodesic x w
  set a := oneNorm (w - x)
  have hb : b ≤ a := (hk m (Finset.mem_univ m)).trans <| by
    rw [Pi.sub_apply, ← hwi m hmk]
    exact (natAbs_le_supNorm (w - x) m).trans (supNorm_le_oneNorm _)
  have ha : a ≤ oneNorm (y - x) := Finset.sum_le_sum fun i _ => by
    rcases eq_or_ne i k with rfl | hi
    · simp [hwk]
    · simp [hwi i hi]
  let φ : ℕ × ℕ → Site d := fun u => γ u.1 + ((u.2 : ℤ) * σ) • step k
  have hφk : ∀ u, φ u k = x k + u.2 * σ := fun u => by simp [φ, hcoord k hwk]
  have hφi : ∀ u, ∀ i ≠ k, φ u i = γ u.1 i := fun u i hi => by simp [φ, step_of_ne hi]
  have hφ : ∀ u v, (squareGraph a).Adj u v → (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) →
      (graph d).Adj (φ u) (φ v) := by
    rintro u v ⟨hu, hv, -⟩ (rfl | rfl)
    · exact graph_adj_add_right (hadj _ hv.1) _
    · refine graph_adj.2 ⟨k, hσ.imp ?_ ?_⟩ <;> rintro rfl <;> simp only [φ] <;> push_cast <;>
        module
  refine ⟨a, b, ⟨φ, fun {u v} h => h.2.2.elim (hφ u v h) fun h' => (hφ v u h.symm h').symm⟩, hb,
    by simp [φ, h₀], ?_, ?_, ?_⟩
  · change γ a + ((b : ℤ) * σ) • step k = y
    rw [h₁, hσk, hw, sub_add_cancel]
  · intro u hu v hv huv
    replace huv : φ u = φ v := huv
    have h2 : u.2 = v.2 := by
      have := congrFun huv k
      rw [hφk, hφk] at this
      rcases hσ with rfl | rfl <;> omega
    have h1 : γ u.1 = γ v.1 := by simpa [φ, h2] using huv
    refine Prod.ext ?_ h2
    rw [← hnorm u.1 hu.1, ← hnorm v.1 hv.1, h1]
  · intro u hu
    rw [mem_box, supNorm_le_iff]
    intro i
    refine le_trans ?_ ha
    change ((φ u - x) i).natAbs ≤ a
    rcases eq_or_ne i k with rfl | hi
    · have : u.2 ≤ a := hu.2
      rw [Pi.sub_apply, hφk, add_sub_cancel_left]
      rcases hσ with rfl | rfl <;> omega
    · rw [Pi.sub_apply, hφi u i hi, ← Pi.sub_apply]
      exact ((natAbs_le_supNorm _ i).trans (supNorm_le_oneNorm _)).trans
        ((hnorm _ hu.1).le.trans hu.1)

end Percolation.Lattice
