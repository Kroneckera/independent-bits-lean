/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.CellMeans

/-!
# Finite laws inside equal cells

See `GUIDE.md` §10. Clamp a common refinement to each cell. Empty pieces retain weight
zero, so every cell uses the same finite index type. The quadrature formula applies to
any observable of the four values, including kernels with the other argument fixed.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset MeasureTheory

/-- A cell law with four nondecreasing channels on a common ordered support. -/
structure Cell (n : ℕ) where
  /-- Normalised piece lengths. -/
  wt : Fin n → ℝ
  /-- The four values on a piece. -/
  v : Fin 4 → Fin n → ℝ
  /-- Zero weights allow empty pieces. -/
  nn : ∀ p, 0 ≤ wt p
  /-- A cell carries unit mass after rescaling. -/
  mass : ∑ p, wt p = 1
  /-- Values lie in the unit interval. -/
  mem : ∀ i p, v i p ∈ Set.Icc (0 : ℝ) 1
  /-- Values are sorted within a cell. -/
  mono : ∀ i, Monotone (v i)

namespace Cell

variable {n : ℕ} (a : Cell n)

/-- Mean of a single channel. -/
noncomputable def mean (i : Fin 4) : ℝ := lawExp a.wt (a.v i)

/-- Product of the selected readings on a piece. -/
noncomputable def mixed (B : Finset (Fin 4)) (p : Fin n) : ℝ := ∏ i ∈ B, a.v i p

/-- Positive part of a channel increment, zero for reversed pairs. -/
noncomputable def rise (i : Fin 4) (p q : Fin n) : ℝ := max (a.v i q - a.v i p) 0

/-- Ordered increment in the rescaled cell. -/
noncomputable def inc (i : Fin 4) : ℝ := lawExp a.wt fun p => lawExp a.wt (a.rise i p)

/-- Constants are fixed by the conditional expectation. -/
@[simp] theorem avg_const (z : ℝ) : lawExp a.wt (fun _ => z) = z := by
  rw [lawExp_apply, ← sum_mul, a.mass, one_mul]

/-- A pointwise upper bound passes to the conditional expectation. -/
theorem avg_le {f : Fin n → ℝ} {z : ℝ} (h : ∀ p, f p ≤ z) : lawExp a.wt f ≤ z :=
  (lawExp_mono a.nn (show f ≤ fun _ => z from h)).trans_eq (a.avg_const z)

/-- A pointwise lower bound passes to the conditional expectation. -/
theorem le_avg {f : Fin n → ℝ} {z : ℝ} (h : ∀ p, z ≤ f p) : z ≤ lawExp a.wt f :=
  (a.avg_const z).symm.le.trans (lawExp_mono a.nn h)

/-- The mean is in the unit interval. -/
theorem mean_mem (i : Fin 4) : a.mean i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨a.le_avg fun p => (a.mem i p).1, a.avg_le fun p => (a.mem i p).2⟩

/-- Products of channel values remain in the unit interval. -/
theorem mixed_mem (B : Finset (Fin 4)) (p : Fin n) : a.mixed B p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun i _ => (a.mem i p).1,
    prod_le_one₀ (fun i _ => (a.mem i p).1) fun i _ => (a.mem i p).2⟩

/-- The positive part of an increment lies between zero and one. -/
theorem rise_mem (i : Fin 4) (p q : Fin n) : a.rise i p q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le ((sub_le_self _ (a.mem i p).1).trans (a.mem i q).2) zero_le_one⟩

/-- The ordered increment lies between zero and one. -/
theorem inc_mem (i : Fin 4) : a.inc i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨a.le_avg fun p => a.le_avg fun q => (a.rise_mem i p q).1,
    a.avg_le fun p => a.avg_le fun q => (a.rise_mem i p q).2⟩

end Cell

/-- Across successive cells, all the channels are still ordered. -/
def OrderedCells {k n : ℕ} (a : Fin k → Cell n) : Prop :=
  ∀ l m, l < m → ∀ i p q, (a l).v i p ≤ (a m).v i q

/-- Conditional quadrature on every cell, for every observable of the four values. -/
def Represents {k n : ℕ} (a : Fin k → Cell n) (x : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ (l : Fin k) (F : (Fin 4 → ℝ) → ℝ),
    (k : ℝ) * (∫ t in cut l.castSucc..cut l.succ, F (fun i => x i t)) =
      lawExp (a l).wt fun p => F (fun i => (a l).v i p)

private theorem clip_integral {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : Monotone c)
    (hc0 : c 0 = 0) (hc1 : c (Fin.last n) = 1) {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : ∀ r : Fin n, ∀ u ∈ Set.Ioo (c r.castSucc) (c r.succ),
      ∀ v ∈ Set.Ioo (c r.castSucc) (c r.succ), f u = f v) :
    let d := fun m => max a (min b (c m))
    (∫ t in a..b, f t) = ∑ r : Fin n, (d r.succ - d r.castSucc) *
      f ((d r.castSucc + d r.succ) / 2) := by
  intro d
  have hd : Monotone d := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (hc h))
  have h0 : d 0 = a := by simp [d, hc0, ha, ha.trans hab]
  have h1 : d (Fin.last n) = b := by simp [d, hc1, hb, hab]
  have hsub (r : Fin n) : Set.Ioo (d r.castSucc) (d r.succ) ⊆
      Set.Ioo (c r.castSucc) (c r.succ) := by
    intro t ht
    have hat := (le_max_left _ _).trans_lt ht.1
    have ht' := (lt_max_iff.mp ht.2).resolve_left hat.not_gt
    exact ⟨(min_lt_iff.mp ((le_max_right _ _).trans_lt ht.1)).resolve_left
      ((lt_min_iff.mp ht').1.not_gt), (lt_min_iff.mp ht').2⟩
  have hpiece (r : Fin n) (t) (ht : t ∈ Set.Ioo (d r.castSucc) (d r.succ)) :
      f t = f ((d r.castSucc + d r.succ) / 2) :=
    hf r _ (hsub r ht) _ (hsub r ⟨by linarith only [ht.1, ht.2], by linarith only [ht.1, ht.2]⟩)
  have hi (r : Fin n) := grid_intervalIntegrable_of_const
    (hd (Fin.castSucc_lt_succ (i := r)).le) (hpiece r)
  let Q (m) := ∫ t in a..d m, f t
  have hQ (m) : IntervalIntegrable f volume a (d m) := by
    induction m using Fin.induction with
    | zero => rw [h0]
    | succ r ih => exact ih.trans (hi r)
  have he (r : Fin n) : Q r.succ - Q r.castSucc =
      (d r.succ - d r.castSucc) * f ((d r.castSucc + d r.succ) / 2) :=
    (intervalIntegral.integral_interval_sub_left (hQ _) (hQ _)).trans
      (grid_integral_of_const (hd Fin.castSucc_lt_succ.le) (hpiece r))
  have ht := grid_sum_telescope Q (Fin.last n)
  simp only [Fin.val_last, Fin.isLt, ite_true, he] at ht
  rw [ht]
  simp [Q, h0, h1]

/-- The common refinement induces ordered finite laws even when a cut is itself a knot. -/
theorem exists_cells {x : Fin 4 → ℝ → ℝ} (hx : ∀ i, IsStepProfile (x i))
    {n k : ℕ} {c : Fin (n + 1) → ℝ} (hc0 : c 0 = 0) (hc1 : c (Fin.last n) = 1)
    (hc : StrictMono c) {v : Fin 4 → Fin n → ℝ} (hv : ∀ i, MatchesGrid c (v i) (x i))
    (hk : 0 < k) : ∃ a : Fin k → Cell n, OrderedCells a ∧ Represents a x := by
  let d (l : Fin k) (m : Fin (n + 1)) := max (cut l.castSucc) (min (cut l.succ) (c m))
  let t (l : Fin k) (r : Fin n) := (d l r.castSucc + d l r.succ) / 2
  have hd (l) : Monotone (d l) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (hc.monotone h))
  have hlo (l m) : cut l.castSucc ≤ d l m := le_max_left _ _
  have hhi (l m) : d l m ≤ cut l.succ :=
    max_le ((cut_strictMono hk Fin.castSucc_lt_succ).le) (min_le_left _ _)
  have ht (l r) : t l r ∈ Set.Icc (cut l.castSucc) (cut l.succ) := by
    unfold t
    exact ⟨by linarith only [hlo l r.castSucc, hlo l r.succ],
      by linarith only [hhi l r.castSucc, hhi l r.succ]⟩
  have hm (l r) : t l r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(cut_mem hk _).1.trans (ht l r).1, (ht l r).2.trans (cut_mem hk _).2⟩
  have formula (l : Fin k) (F : (Fin 4 → ℝ) → ℝ) :
      (∫ u in cut l.castSucc..cut l.succ, F (fun i => x i u)) =
      ∑ r, (d l r.succ - d l r.castSucc) * F (fun i => x i (t l r)) := by
    apply clip_integral hc.monotone hc0 hc1 (cut_mem hk _).1
      (cut_strictMono hk Fin.castSucc_lt_succ).le (cut_mem hk _).2
    intro r u hu z hz
    exact congrArg F (funext fun i => ((hv i).2.2 r u hu).trans ((hv i).2.2 r z hz).symm)
  let a (l : Fin k) : Cell n := {
    wt := fun r => k * (d l r.succ - d l r.castSucc)
    v := fun i r => x i (t l r)
    nn := fun r => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hd l Fin.castSucc_lt_succ.le))
    mass := by
      have h := formula l (fun _ => 1)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, cut_sub] at h
      rw [← mul_sum, ← h, mul_one_div, div_self (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne']
    mem := fun i r => (hx i).mapsTo (hm l r)
    mono := fun i p q hpq => (hx i).1 (hm l p) (hm l q)
      (div_le_div_of_nonneg_right (add_le_add (hd l (Fin.castSucc_le_castSucc_iff.mpr hpq))
        (hd l (Fin.succ_le_succ_iff.mpr hpq))) (by norm_num)) }
  refine ⟨a, fun l m hlm i p q => (hx i).1 (hm l p) (hm m q) ?_, ?_⟩
  · exact (ht l p).2.trans (((cut_strictMono hk).monotone
      (show l.succ ≤ m.castSucc from hlm)).trans (ht m q).1)
  · intro l F
    rw [formula l F, mul_sum, lawExp_apply]
    exact sum_congr rfl fun r _ => (mul_assoc _ _ _).symm

/-- The unconditioned law is the uniform mixture of the cell laws. -/
theorem Represents.integral {k n : ℕ} {x : Fin 4 → ℝ → ℝ} {a : Fin k → Cell n}
    (ha : Represents a x) (hk : 0 < k) (hx : ∀ i, IsStepProfile (x i))
    (F : (Fin 4 → ℝ) → ℝ) :
    (∫ t in (0 : ℝ)..1, F (fun i => x i t)) =
      (∑ l, lawExp (a l).wt fun p => F (fun i => (a l).v i p)) / k := by
  obtain ⟨N, c, v, -, hc0, hc1, hc, hv⟩ := grid_common_refinement x hx
  have hi : IntervalIntegrable (fun t => F (fun i => x i t)) volume 0 1 := by
    rw [← hc1]
    apply grid_intervalIntegrable_prefix hc0
    intro r
    exact grid_intervalIntegrable_of_const (hc Fin.castSucc_lt_succ).le
      (w := F fun i => v i r) fun t ht => congrArg F (funext fun i => (hv i).2.2 _ _ ht)
  rw [integral_eq_sum_cells hk hi, eq_div_iff (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne',
    mul_comm, mul_sum]
  exact sum_congr rfl fun l _ => ha l F

end Percolation.BondChain.ColourWord
