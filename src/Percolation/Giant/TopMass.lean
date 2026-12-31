/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ThresholdTransfer
public import Percolation.Giant.CappedMerger

/-!
# Variance of the sum of the largest masses

The penalized mass majorizes the top mass and agrees with it when the next cluster is
small. Its variance is bounded uniformly over all biases, so threshold transfer gives
both a lower-deviation estimate and the linear variance bound. See `GUIDE.md` §8.4.
-/

@[expose] public section

open Finset BernoulliCube

namespace Percolation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E}
  {p : E → ℝ} {w : V → ℝ}

/-! ### Capped mergers of the top masses -/

omit [Fintype E] in
/-- `S_k` has mergers capped by `1 / (k + 1)`. -/
theorem hasCappedMergers_topMass (hG : G.IsBond) (hw : IsProbWeight w) (k : ℕ) :
    HasCappedMergers G w (1 / (k + 1)) fun r => r.topMass w k := by
  intro ω e x hx y hy hxy
  rw [hG.conn_update_true hx hy hxy]
  have h1 := Setoid.topMass_sup_block_le (r := G.conn ω) (x := x) (y := y) hw.nonneg k
  have h2 : (G.conn ω).topMass w k ≤ (G.conn ω ⊔ Setoid.block {x, y}).topMass w k :=
    Setoid.topMass_mono hw.nonneg le_sup_left le_rfl
  rw [abs_of_nonneg (sub_nonneg.2 h2), sub_le_iff_le_add']
  exact h1.trans (by gcongr; exact Setoid.nthMass_succ_le_inv hw k)

omit [Fintype E] in
/-- `T_{k,a}` has mergers capped by `a`. -/
theorem hasCappedMergers_penalizedMass (hG : G.IsBond) (hw : ∀ v, 0 ≤ w v) (k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) : HasCappedMergers G w a fun r => r.penalizedMass w k a := by
  intro ω e x hx y hy hxy
  rw [hG.conn_update_true hx hy hxy]
  have h1 := Setoid.penalizedMass_sup_block_le (r := G.conn ω) (x := x) (y := y) hw k ha
  have h2 : (G.conn ω).penalizedMass w k a ≤
      (G.conn ω ⊔ Setoid.block {x, y}).penalizedMass w k a :=
    Setoid.penalizedMass_mono hw le_sup_left
  rw [abs_of_nonneg (sub_nonneg.2 h2), sub_le_iff_le_add']
  exact h1

omit [Fintype E] in
/-- `T_{k,a} - T_{k,b}` has mergers capped by `b` when `a ≤ b`: both terms increase by at most
`min {x, y, b}`, so their difference changes by at most this amount. -/
theorem hasCappedMergers_penalizedMass_sub (hG : G.IsBond) (hw : ∀ v, 0 ≤ w v) (k : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    HasCappedMergers G w b fun r => r.penalizedMass w k a - r.penalizedMass w k b := by
  intro ω e x hx y hy hxy
  rw [hG.conn_update_true hx hy hxy]
  set r := G.conn ω
  have ha1 := Setoid.penalizedMass_sup_block_le (r := r) (x := x) (y := y) hw k ha
  have hb1 := Setoid.penalizedMass_sup_block_le (r := r) (x := x) (y := y) hw k (ha.trans hab)
  have ha2 : r.penalizedMass w k a ≤ (r ⊔ Setoid.block {x, y}).penalizedMass w k a :=
    Setoid.penalizedMass_mono hw le_sup_left
  have hb2 : r.penalizedMass w k b ≤ (r ⊔ Setoid.block {x, y}).penalizedMass w k b :=
    Setoid.penalizedMass_mono hw le_sup_left
  have hmin : min (min (r.mass w {x}) (r.mass w {y})) a ≤
      min (min (r.mass w {x}) (r.mass w {y})) b := min_le_min_left _ hab
  rw [abs_le]
  constructor <;> linarith

/-! ### Two bounds without logarithms -/

/-- **Variance of the mass of the `k` largest clusters, uniformly in the graph**:
`Var S_k ≤ 11 / (k + 1)`. -/
theorem bernCov_topMass_le_rank (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      11 / (k + 1) := by
  have h := (hasCappedMergers_topMass hG hw k).bernCov_le hG hp hw (by positivity)
  rwa [mul_one_div] at h

/-- **Variance of the mass of the `k` largest clusters near saturation**, for every network of
hyperedges: `Var S_k ≤ (k / (k + 1))² (1 - (k + 1) E L_{k+1})`. -/
theorem bernCov_topMass_le_saturation (G : Network V E) (hp : IsBias p) (hw : IsProbWeight w)
    (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      (k / (k + 1)) ^ 2 * (1 - (k + 1) * bernExp p (fun ω => (G.conn ω).nthMass w (k + 1))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [bernCov, bernExp_const]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set b : ℝ := k / (k + 1)
  -- pointwise, `|S_k - k / (k + 1)| ≤ k / (k + 1) z` with `z = 1 - (k + 1) L_{k+1} ∈ [0, 1]`
  have hpt : ∀ ω, ((G.conn ω).topMass w k - b) ^ 2 ≤
      b ^ 2 * (1 - (k + 1) * (G.conn ω).nthMass w (k + 1)) := by
    intro ω
    set r := G.conn ω
    have h1 : k * r.nthMass w (k + 1) ≤ r.topMass w k := Setoid.mul_nthMass_le_topMass hw.nonneg k
    have h2 : r.topMass w k + r.nthMass w (k + 1) ≤ 1 := by
      rw [Setoid.nthMass_succ, add_sub_cancel, ← hw.sum_eq_one]
      exact Setoid.topMass_le_sum hw.nonneg (k + 1)
    have h3 : (k + 1) * r.nthMass w (k + 1) ≤ 1 := by
      have := Setoid.succ_mul_nthMass_le_sum (r := r) hw.nonneg k
      rwa [hw.sum_eq_one] at this
    have h4 := Setoid.nthMass_nonneg (r := r) hw.nonneg (k + 1)
    set c := r.nthMass w (k + 1)
    set S := r.topMass w k
    have hK : (0 : ℝ) < k + 1 := by positivity
    have hb : b * (k + 1) = k := div_mul_cancel₀ _ hK.ne'
    -- `b z = b - k c`, `c ≤ 1 - b`, and `k ≥ 1`
    have hbz : b * (1 - (k + 1) * c) = b - k * c := by
      rw [mul_sub, mul_one, ← mul_assoc, hb]
    have hc1 : c ≤ 1 - b :=
      le_of_mul_le_mul_left (by rw [mul_sub, mul_one, mul_comm _ b, hb]; linarith) hK
    have hmul : (k - 1) * c ≤ (k - 1) * (1 - b) := mul_le_mul_of_nonneg_left hc1 (by linarith)
    have habs : |S - b| ≤ b * (1 - (k + 1) * c) := by
      rw [abs_le, hbz]
      constructor <;> linarith
    have hz : 0 ≤ 1 - (k + 1) * c := by linarith
    have hz1 : 1 - (k + 1) * c ≤ 1 := by linarith [mul_nonneg hK.le h4]
    calc (S - b) ^ 2 = |S - b| ^ 2 := (sq_abs _).symm
      _ ≤ (b * (1 - (k + 1) * c)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = b ^ 2 * (1 - (k + 1) * c) * (1 - (k + 1) * c) := by ring
      _ ≤ b ^ 2 * (1 - (k + 1) * c) * 1 :=
          mul_le_mul_of_nonneg_left hz1 (mul_nonneg (sq_nonneg b) hz)
      _ = _ := mul_one _
  calc _ ≤ bernExp p (fun ω => ((G.conn ω).topMass w k - b) ^ 2) :=
        bernCov_self_le_bernExp_sub_sq p _ b
    _ ≤ bernExp p (fun ω => b ^ 2 * (1 - (k + 1) * (G.conn ω).nthMass w (k + 1))) :=
        bernExp_mono hp hpt
    _ = _ := by rw [bernExp_const_mul, bernExp_sub, bernExp_const, bernExp_const_mul]

/-! ### Transfer from penalized mass -/

namespace Network.IsBond

/-- The penalized masses are level majorants at the scale of the next cluster. -/
theorem hasLevelMajorants_topMass (hG : G.IsBond) (hw : IsProbWeight w) (k : ℕ) :
    HasLevelMajorants (fun ω => (G.conn ω).topMass w k)
      (fun ω => (G.conn ω).nthMass w (k + 1)) 11 := by
  intro s hs
  refine ⟨fun ω => (G.conn ω).penalizedMass w k s, ?_, ?_, ?_⟩
  · intro ω
    exact Setoid.topMass_le_penalizedMass (r := G.conn ω)
  · intro ω h
    exact Setoid.penalizedMass_eq_topMass (r := G.conn ω) hw.nonneg h
  · intro q hq
    have hcap := hasCappedMergers_penalizedMass hG hw.nonneg k hs.le
    exact HasCappedMergers.bernCov_le (F := fun π => π.penalizedMass w k s) hG hq hw hs.le hcap

/-- Mean square of the downward deviation of the sum of the `k` largest masses. -/
theorem bernExp_posPart_sub_topMass_sq_le (hG : G.IsBond) (hp : IsBias p)
    (hw : IsProbWeight w) (k : ℕ) :
    bernExp p (fun ω => max ((bernExp p fun ξ => (G.conn ξ).topMass w k) -
      (G.conn ω).topMass w k) 0 ^ 2) ≤ 539 * bernExp p (fun ω => (G.conn ω).nthMass w (k + 1)) := by
  simpa only [show (49 : ℝ) * 11 = 539 by norm_num] using
    bernExp_posPart_sub_sq_le_of_thresholdTransfer hp (fun _ => Setoid.nthMass_nonneg hw.nonneg _)
      (by norm_num) (hG.hasLevelMajorants_topMass hw k)

/-- The variance of the top `k` masses is at most `800` times the mean next mass. -/
theorem bernCov_topMass_le (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      800 * bernExp p (fun ω => (G.conn ω).nthMass w (k + 1)) := by
  have hL : 0 ≤ fun ω => (G.conn ω).nthMass w (k + 1) :=
    fun _ => Setoid.nthMass_nonneg hw.nonneg _
  exact ((hG.hasLevelMajorants_topMass hw k).bernCov_self_le hp hL (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (bernExp_nonneg hp hL))

/-- The variance of the largest mass is controlled by the mean second largest mass. -/
theorem bernCov_nthMass_one_le (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w) :
    bernCov p (fun ω => (G.conn ω).nthMass w 1) (fun ω => (G.conn ω).nthMass w 1) ≤
      800 * bernExp p (fun ω => (G.conn ω).nthMass w 2) := by
  simpa only [Setoid.nthMass_one] using hG.bernCov_topMass_le hp hw 1

end Network.IsBond

end Percolation
