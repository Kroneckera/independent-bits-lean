/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import PosetLaws.Laws.Covariance
public import PosetLaws.Mk.UpwardMoves

/-!
# Gladkov's inequality with its remainder

Every law `(o; x₁, …, x_k; w)` on the star `Mₖ` that is a limit of laws of increasing maps of
independent bits satisfies `∑_{i < h} xᵢ xₕ ≤ o w`, that is, `H ≥ 0`, for every number `k` of
colors (`Mk.H_nonneg_of_mem_closure`). The proof reveals one bit at a time.

Let `f` be an increasing map of independent bits with the biases `p` into the star.
* `Mk.bitGain p f j` is the gain `Q_j(f)` of the upward moves that the bit `j` causes while the
  other bits are random. Revealing the bit `j` gives
  `H(f) = (1 - p_j) H(f_{j→0}) + p_j H(f_{j→1}) + p_j (1 - p_j) Q_j(f)`
  (`Mk.H_readingLaw_eq_add_bitGain`), so `p_j (1 - p_j) Q_j(f) ≤ H(f)`
  (`Mk.bitGain_le_H_readingLaw`).
* Revealing all bits, one after the other, gives the exact remainder
  `H(f) = ∑_j p_j (1 - p_j) E Q_j(f⁽ʲ⁾)`, where the bits before `j` are set to their random values
  in `f⁽ʲ⁾` (`Mk.H_readingLaw_eq_sum`).
* If all biases lie in `(0, 1)`, then `H(f) = 0` exactly if `Q_j(f) = 0` for every bit `j`
  (`Mk.H_readingLaw_eq_zero_iff`). In words: no bit moves the bottom directly to the top, every bit
  reaches at most one color from the bottom and moves at most one color to the top, and these two
  colors are different (`Mk.bitGain_eq_zero_iff`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce. The inequality is due to N. Gladkov.
-/

@[expose] public section

open Finset Function BernoulliCube PosetLaws.Laws

namespace PosetLaws.Mk

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f : (ι → Bool) → Mk k}

/-! ### Revealing one bit -/

/-- The gain `Q_j(f)` of the upward moves caused by the bit `j`: the gain of the joint law of the
values of `f` with the bit `j` set to `0` and to `1`, the other bits being random. -/
noncomputable def bitGain (p : ι → ℝ) (f : (ι → Bool) → Mk k) (j : ι) : ℝ :=
  moveGain (readingLaw p fun x => (f (update x j false), f (update x j true)))

/-- The gain of a bit is nonnegative. -/
theorem bitGain_nonneg (hp : IsBias p) (f : (ι → Bool) → Mk k) (j : ι) :
    0 ≤ bitGain p f j :=
  moveGain_nonneg (readingLaw_nonneg hp _)

/-- **Revealing one bit**: the slack of the law of `f` is the mean of the slacks of the two
restrictions plus the gain of the bit. -/
theorem H_readingLaw_eq_add_bitGain (p : ι → ℝ) (hf : Monotone f) (j : ι) :
    Mk.H (readingLaw p f) =
      (1 - p j) * Mk.H (readingLaw p fun x => f (update x j false)) +
        p j * Mk.H (readingLaw p fun x => f (update x j true)) +
        p j * (1 - p j) * bitGain p f j := by
  have h := H_mixture_eq_add_moveGain
    (μ := readingLaw p fun x => (f (update x j false), f (update x j true)))
    (fun x y hxy => (bernExp_congr p fun z => ite_eq_right fun hz => hxy ?_).trans
      (bernExp_const p 0)) (p j)
  · rw [pushMass_readingLaw, pushMass_readingLaw] at h
    refine (congrArg Mk.H (funext fun v => ?_)).trans h
    rw [readingLaw, bernExp_split p _ j, add_comm]
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    exact hf (update_mono (Bool.false_le true))

/-! ### Revealing all bits -/

/-- A point mass has no slack. -/
theorem H_ite_eq (v : Mk k) : Mk.H (fun w => if v = w then 1 else 0) = 0 := by
  have h := two_mul_e_two fun w : Mk k => if v = w then (1 : ℝ) else 0
  rw [Mk.H]
  cases v <;> simp at h ⊢ <;> exact h

/-- **The remainder in Gladkov's inequality**: reveal the bits one after the other. In the
summand of `j` the bits before `j` are set to their random values. -/
theorem H_readingLaw_eq_sum {n : ℕ} (p : Fin n → ℝ) {f : (Fin n → Bool) → Mk k}
    (hf : Monotone f) :
    Mk.H (readingLaw p f) = ∑ j, p j * (1 - p j) *
      bernExp p fun x => bitGain p (fun y => f fun i => if i < j then x i else y i) j := by
  -- the mean slack after the first `m` bits have been revealed
  set G : ℕ → ℝ := fun m => bernExp p fun x =>
    Mk.H (readingLaw p fun y => f fun i => if (i : ℕ) < m then x i else y i) with hG
  have h0 : G 0 = Mk.H (readingLaw p f) := by
    simp only [hG, Nat.not_lt_zero, ite_false, bernExp_const]
  have hn : G n = 0 := by
    have h : ∀ x, Mk.H (readingLaw p fun _ => f x) = 0 := fun x => by
      rw [readingLaw_const, H_ite_eq]
    simp only [hG, Fin.is_lt, ite_true, h, bernExp_const]
  have hstep : ∀ j : Fin n, G j - G (j + 1) = p j * (1 - p j) *
      bernExp p fun x => bitGain p (fun y => f fun i => if i < j then x i else y i) j := by
    intro j
    have hs : G (j + 1) = _ := bernExp_split p _ j
    have hu : ∀ (x y : Fin n → Bool) (b : Bool),
        (fun i : Fin n => if (i : ℕ) < j + 1 then update x j b i else y i) =
          fun i : Fin n => if (i : ℕ) < j then x i else update y j b i := fun x y b => by
      funext i
      rcases lt_trichotomy i j with h | rfl | h
      · simp [Nat.lt_succ_of_lt h, Fin.lt_def.1 h, h.ne]
      · simp
      · simp [not_le.2 (Fin.lt_def.1 h), (Fin.lt_def.1 h).not_gt, h.ne']
    simp only [hu, ← bernExp_const_mul, ← bernExp_add] at hs
    rw [hs, hG, ← bernExp_sub, ← bernExp_const_mul]
    refine bernExp_congr p fun x => ?_
    have hm : Monotone fun y : Fin n → Bool => f fun i => if (i : ℕ) < j then x i else y i :=
      fun y z hyz => hf fun i => by
        dsimp only
        split_ifs
        exacts [le_rfl, hyz i]
    rw [H_readingLaw_eq_add_bitGain p hm j]
    simp only [Fin.lt_def]
    ring
  rw [← sum_congr rfl fun j _ => hstep j, Fin.sum_univ_eq_sum_range fun m => G m - G (m + 1),
    sum_range_sub', h0, hn, sub_zero]

/-- **Gladkov's inequality**: every limit of laws of increasing maps of independent bits into the
star `Mₖ` satisfies `∑_{i < h} xᵢ xₕ ≤ o w`, that is, `0 ≤ H ν`. -/
theorem H_nonneg_of_mem_closure {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) : 0 ≤ Mk.H ν := by
  have hcl : IsClosed {ν : Mk k → ℝ | 0 ≤ Mk.H ν} :=
    isClosed_le continuous_const (by unfold Mk.H Mk.e; fun_prop)
  refine closure_minimal (fun ν hν => ?_) hcl hν
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  rw [Set.mem_ofPred_eq, H_readingLaw_eq_sum p hf]
  exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp j).1.le (sub_pos.2 (hp j).2).le)
    (bernExp_nonneg hp.isBias fun x => bitGain_nonneg hp.isBias _ j)

/-- Gladkov's inequality for the law of an increasing map. -/
theorem H_readingLaw_nonneg (hp : IsBias p) (hf : Monotone f) :
    0 ≤ Mk.H (readingLaw p f) :=
  H_nonneg_of_mem_closure (subset_closure (readingLaw_mem_finiteImageLaws hp hf))

/-- The slack is at least the gain of any single bit. -/
theorem bitGain_le_H_readingLaw (hp : IsBias p) (hf : Monotone f) (j : ι) :
    p j * (1 - p j) * bitGain p f j ≤ Mk.H (readingLaw p f) := by
  have hm : ∀ b, Monotone fun x => f (update x j b) := fun b x y hxy =>
    hf (update_le_update_iff.2 ⟨le_rfl, fun i _ => hxy i⟩)
  rw [H_readingLaw_eq_add_bitGain p hf j]
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (sub_nonneg.2 (hp j).2) (H_readingLaw_nonneg hp (hm false)))
    (mul_nonneg (hp j).1 (H_readingLaw_nonneg hp (hm true))))

/-! ### Slack zero -/

/-- The bit `j` has no gain exactly if it never moves the bottom to the top, moves the bottom to at
most one color, moves at most one color to the top, and these two colors are different. -/
theorem bitGain_eq_zero_iff (hp : FullSupport p) {j : ι} :
    bitGain p f j = 0 ↔
      (∀ x, f (update x j false) = .bot → f (update x j true) ≠ .top) ∧
      (∀ x y i h, f (update x j false) = .bot → f (update x j true) = .atom i →
        f (update y j false) = .bot → f (update y j true) = .atom h → i = h) ∧
      (∀ x y i h, f (update x j false) = .atom i → f (update x j true) = .top →
        f (update y j false) = .atom h → f (update y j true) = .top → i = h) ∧
      ∀ x y i h, f (update x j false) = .bot → f (update x j true) = .atom i →
        f (update y j false) = .atom h → f (update y j true) = .top → i ≠ h := by
  rw [bitGain, moveGain_eq_zero_iff (readingLaw_nonneg hp.isBias _)]
  simp only [readingLaw_eq_zero_iff hp, ne_eq, Prod.mk.injEq, not_and]
  refine and_congr Iff.rfl (and_congr ⟨fun H x y i h hx hx' hy hy' => ?_, fun H i h hih => ?_⟩
    (and_congr ⟨fun H x y i h hx hx' hy hy' => ?_, fun H i h hih => ?_⟩
      ⟨fun H x y i h hx hx' hy hy' => ?_, fun H i => ?_⟩))
  · by_contra hih
    exact (H i h hih).elim (fun H => H x hx hx') fun H => H y hy hy'
  · by_contra! hne
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
    exact hih (H x y i h hx hx' hy hy')
  · by_contra hih
    exact (H i h hih).elim (fun H => H x hx hx') fun H => H y hy hy'
  · by_contra! hne
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
    exact hih (H x y i h hx hx' hy hy')
  · rintro rfl
    exact (H i).elim (fun H => H x hx hx') fun H => H y hy hy'
  · by_contra! hne
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
    exact H x y i i hx hx' hy hy' rfl

/-- **Slack zero**: for biases in `(0, 1)` the slack of the law of an increasing map into the star
vanishes exactly if no bit has a gain. -/
theorem H_readingLaw_eq_zero_iff {n : ℕ} {p : Fin n → ℝ} (hp : FullSupport p)
    {f : (Fin n → Bool) → Mk k} (hf : Monotone f) :
    Mk.H (readingLaw p f) = 0 ↔ ∀ j, bitGain p f j = 0 := by
  have hpos : ∀ j, 0 < p j * (1 - p j) := fun j => mul_pos (hp j).1 (sub_pos.2 (hp j).2)
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · refine le_antisymm ?_ (bitGain_nonneg hp.isBias f j)
    exact nonpos_of_mul_nonpos_right ((bitGain_le_H_readingLaw hp.isBias hf j).trans h.le) (hpos j)
  · rw [H_readingLaw_eq_sum p hf]
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _
      ((bernExp_congr p fun x => ?_).trans (bernExp_const p 0))
    -- a move of the bit `j` after some bits have been revealed is a move of the bit `j` before
    have hu : ∀ (y : Fin n → Bool) (b : Bool), (fun i => if i < j then x i else update y j b i) =
        update (fun i => if i < j then x i else y i) j b := fun y b => by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [hi]
    obtain ⟨h1, h2, h3, h4⟩ := (bitGain_eq_zero_iff hp).1 (h j)
    rw [bitGain_eq_zero_iff hp]
    simp only [hu]
    exact ⟨fun y => h1 _, fun y z => h2 _ _, fun y z => h3 _ _, fun y z => h4 _ _⟩

end PosetLaws.Mk
