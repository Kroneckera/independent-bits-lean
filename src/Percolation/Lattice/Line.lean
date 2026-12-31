/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Lattice.Norms

/-!
# Bond percolation on the line

On the line `ℤ`, the lattice of dimension `1`, two sites are connected exactly if all bonds between
them are open. So the two-point function is a power of the bias:
`Lattice.twoPoint_line`: `τ_p(x, y) = p ^ |y - x|`.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

/-- If `0` and the site `n` of the line are connected, then the bonds between them are open. -/
theorem forall_eq_true_of_conn_line {ω : Bond 1 → Bool} {n : ℕ}
    (h : (network 1).conn ω 0 (n • step 0)) {k : ℕ} (hk : k < n) : ω (k • step 0, 0) = true := by
  by_contra hω
  -- the half-line to the left of the closed bond is a union of clusters
  have h₁ := (network 1).mem_of_conn (W := {x : Site 1 | x 0 ≤ k}) (ω := ω) ?_ h (by simp)
  · simp at h₁
    omega
  · rintro ⟨v, i⟩ he a ha hak b hb
    obtain rfl := Subsingleton.elim i 0
    have hv : v 0 ≠ k := fun hv => hω <| by
      have : v = k • step 0 := by
        ext j
        obtain rfl := Subsingleton.elim j 0
        simpa using hv
      rwa [← this]
    rw [members_network, Finset.mem_insert, Finset.mem_singleton] at ha hb
    dsimp only at ha hb
    rw [Set.mem_ofPred_eq] at hak ⊢
    have hs : (v + step 0 : Site 1) 0 = v 0 + 1 := by simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

/-- **The two-point function of the line**: `τ_p(x, y) = p ^ |y - x|`. -/
theorem twoPoint_line (p : unitInterval) (x y : Site 1) :
    twoPoint p x y = (p : ℝ) ^ (y 0 - x 0).natAbs := by
  have hnorm : ∀ z : Site 1, oneNorm z = (z 0).natAbs := fun z => by simp [oneNorm]
  have key : ∀ n : ℕ, twoPoint p 0 (n • step (0 : Fin 1)) ≤ (p : ℝ) ^ n := fun n => by
    have h := bernMeasure_forall_mem (fun _ : Bond 1 => p)
      ((Finset.range n).image fun k : ℕ => ((k • step 0, 0) : Bond 1))
    rw [Finset.prod_const, Finset.card_image_of_injective, Finset.card_range] at h
    · rw [← h]
      refine measureReal_mono fun ω hω e he => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
      exact forall_eq_true_of_conn_line hω (Finset.mem_range.1 hk)
    · intro k l hkl
      simpa using congrFun (congrArg Prod.fst hkl) 0
  refine le_antisymm ?_ ?_
  · rw [twoPoint_eq_zero_sub]
    obtain ⟨n, hn | hn⟩ := (y 0 - x 0).eq_nat_or_neg
    · have h : y - x = n • step 0 := by
        ext i
        obtain rfl := Subsingleton.elim i 0
        simpa using hn
      rw [h, hn, Int.natAbs_natCast]
      exact key n
    · have h : y - x = -(n • step 0) := by
        ext i
        obtain rfl := Subsingleton.elim i 0
        simpa using hn
      rw [h, hn, Int.natAbs_neg, Int.natAbs_natCast, twoPoint_zero_neg]
      exact key n
  · rw [twoPoint_eq_zero_sub]
    simpa only [hnorm, Pi.sub_apply] using pow_oneNorm_le_twoPoint p (y - x)

end Percolation.Lattice
