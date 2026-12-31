/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LowerBias
public import Percolation.Influence.Explicit.ArmScan
public import Percolation.Influence.Explicit.Scores

/-!
# Terminal arms on the main scales

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

The **core network**: all hyperedges random with one bias, the terminals `x ≠ y` of mass `m`
(`terminalMass x y m`), hyperedges of mass `1`, at most `m` hyperedges with at most `m + 2` members
each, and `b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`. The main scales are `s = 16 ^ j`, `2 b ≤ j < 7 b`; at a
level `u_j` in the window of the scale `j` the marker of the hyperedge `i` is the event
`k_{i,s} ≥ 2` that two clusters of mass at least `s` meet `i` once `i` is closed. Let `f` be the
connection of `x` and `y`, `Iᵢ` its influences at `1 / 2` and `I = ∑ᵢ Iᵢ`.

* `Network.two_le_contacts_of_not_armFails`: if `i` is pivotal and the arms of both terminals
  through `i` survive the thinning, then `k_{i,s} ≥ 2` at the lower level.
* `Network.sum_bernExp_coordDeriv_mul_armFails_le_mainScales`: summed over the main scales, the arm
  of `x` fails while `i` is pivotal with probability at most `5 b (3 / 50 · Iᵢ + 21 / (20 m))`.
* `Network.mul_sum_influence_sub_le_sum_bernExp_twoContacts`: hence
  `∑_{j,i} E[1{k_{i,s} ≥ 2} Dᵢ f] ≥ 5 b (22 / 25 · I - 21 / 10)`.
* `Network.arms_le_half_sqrt`: the scores of the windows bound the left side, so that
  `5 b (22 / 25 · I - 21 / 10)` is, up to a factor `1 - 10 ^ (-6)`, at most half of
  `√(∑_j (1 / (v_j - u_j) + 2) ∑ᵢ P_{u_j}(k_{i,s} ≥ 2))`, `v_j` the upper end of the window.

A bound for the density of the markers therefore bounds `I`. The bound `12 (m + 2 s) / √s` of a
single scale gives `Influence/Explicit/OneLog`; choosing the levels `u_j` gives
`Influence/Explicit/Bound`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Two arms -/

/-- **Two surviving arms give two contacts**: if `x` and `y` are not joined at `z` once `i` is
closed, `ω ≤ z`, and neither arm through `i` fails at the threshold `s`, then `k_{i,s} ≥ 2` at
`ω`. -/
theorem two_le_contacts_of_not_armFails {w : V → ℝ} {ν : E → ℝ} {s : ℝ} {i : E} {x y : V}
    {ω z : E → Bool} (hωz : ω ≤ z) (hxy : ¬G.conn (Function.update z i false) x y)
    (hx : ¬G.ArmFails w ν s i x ω z) (hy : ¬G.ArmFails w ν s i y ω z) :
    2 ≤ G.contacts w ν s ω i := by
  have hω' : Function.update ω i false ≤ Function.update z i false :=
    update_le_update_iff.2 ⟨le_rfl, fun e _ => hωz e⟩
  simp only [armFails_def, not_forall] at hx hy
  push Not at hx hy
  obtain ⟨v, hvm, hxv, hsv⟩ := hx
  obtain ⟨v', hvm', hyv', hsv'⟩ := hy
  exact G.two_le_contacts hvm hvm' (fun h => hxy (Setoid.trans' _ (Setoid.trans' _ hxv
    (G.conn_mono hω' h)) (Setoid.symm' _ hyv'))) hsv hsv'

variable {x y : V} {m : ℕ} {u : ℕ → ℝ}

/-- **Pointwise arm inequality**: if `i` is pivotal and the arms of `x` and of `y` through `i`
survive at `ω`, then two clusters of mass at least `s` meet `i` at `ω`. -/
private theorem coordDeriv_sub_armFails_le {s : ℝ} (i : E) (ω η : E → Bool) :
    coordDeriv ({ω | G.conn ω x y}.indicator (1 : (E → Bool) → ℝ)) i (ω ⊔ η) -
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ η) *
          {η | G.ArmFails (terminalMass x y m) 1 s i x ω (ω ⊔ η)}.indicator 1 η -
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ η) *
          {η | G.ArmFails (terminalMass x y m) 1 s i y ω (ω ⊔ η)}.indicator 1 η ≤
      {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i}.indicator 1 ω *
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ η) := by
  classical
  have hf := G.isUpperSet_setOf_conn x y
  have hD := coordDeriv_nonneg hf.monotone_indicator_one i (ω ⊔ η)
  have h : coordDeriv ({ω | G.conn ω x y}.indicator (1 : (E → Bool) → ℝ)) i (ω ⊔ η) = 0 ∨
      1 ≤ {η | G.ArmFails (terminalMass x y m) 1 s i x ω (ω ⊔ η)}.indicator
          (1 : (E → Bool) → ℝ) η +
        {η | G.ArmFails (terminalMass x y m) 1 s i y ω (ω ⊔ η)}.indicator
          (1 : (E → Bool) → ℝ) η +
        {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i}.indicator (1 : (E → Bool) → ℝ) ω := by
    refine or_iff_not_imp_left.2 fun hne => ?_
    have hp := (isPivotal_iff_of_isUpperSet hf i _).1
      (not_not.1 (mt coordDeriv_indicator_eq_zero_iff.2 hne))
    have h2 := G.two_le_contacts_of_not_armFails (w := terminalMass x y m) (ν := 1) (s := s)
      le_sup_left hp.2
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num
    exact absurd (h2 ‹_› ‹_›) ‹_›
  rcases h with h | h
  · simp [h]
  · linarith [mul_le_mul_of_nonneg_left h hD]

/-- **One scale of the terminal arms**: at a level `t ∈ [0, 1 / 2]`, the pivotal probability of `i`
minus the two arm-failure terms at the threshold `s` is at most the marked expectation. -/
theorem influence_sub_armFails_le {s t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (i : E) :
    influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i -
        bernExp (fun _ => t) (fun ω => bernExp (fun _ => (1 / 2 - t) / (1 - t)) fun ω' =>
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') *
            {ω' | G.ArmFails (terminalMass x y m) 1 s i x ω (ω ⊔ ω')}.indicator 1 ω') -
        bernExp (fun _ => t) (fun ω => bernExp (fun _ => (1 / 2 - t) / (1 - t)) fun ω' =>
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') *
            {ω' | G.ArmFails (terminalMass x y m) 1 s i y ω (ω ⊔ ω')}.indicator 1 ω') ≤
      bernExp (fun _ => t) (fun ω => bernExp (fun _ => (1 / 2 - t) / (1 - t)) fun ω' =>
        {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i}.indicator 1 ω *
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω')) := by
  have hp : IsBias (fun _ : E => t) := fun _ => ⟨ht0, by linarith⟩
  have hq : IsBias (fun _ : E => (1 / 2 - t) / (1 - t)) := fun _ =>
    ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hI : influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i =
      bernExp (fun _ => t) fun ω => bernExp (fun _ => (1 / 2 - t) / (1 - t)) fun ω' =>
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') :=
    (bernExp_sup_tiltBias (p' := fun _ => t) (p := fun _ => 1 / 2)
      (fun _ h => absurd h (by linarith)) _).symm
  rw [hI, ← bernExp_sub, ← bernExp_sub]
  refine bernExp_mono hp fun ω => ?_
  rw [← bernExp_sub, ← bernExp_sub]
  exact bernExp_mono hq fun η => G.coordDeriv_sub_armFails_le i ω η

/-! ### The survival of the arms on the main scales -/

/-- **The constant of survival on the main scales** `16 ^ j`, `2 b ≤ j < 7 b`, with the prefix
factor `4`, the threshold `m ^ (-2)`, `K = 2` and thinnings `η_j ≤ 1 / (400 · 4 ^ j)`: at most
`3 / 50` for each scale. -/
private theorem survivalConst_mainScales_le {m b : ℕ} (hlog : Real.log m ≤ 22.268 * b) {η : ℕ → ℝ}
    (hη : ∀ j ∈ Ico (2 * b) (7 * b), 0 ≤ η j ∧ η j ≤ 1 / 400 / 4 ^ j) :
    √(2 * 2 ^ 2 * Real.log (((m : ℝ) ^ 2)⁻¹)⁻¹ *
        ∑ k ∈ range (4 * (Ico (2 * b) (7 * b)).sup (16 ^ ·)),
          probeWeight (Ico (2 * b) (7 * b)) (16 ^ ·) η 4 k ^ 2) +
      2 ^ 2 * (4 : ℕ) * ∑ j ∈ Ico (2 * b) (7 * b), ((16 ^ j : ℕ) : ℝ) * η j ^ 2 ≤
        5 * b * (3 / 50) := by
  refine (survivalConst_le (Ico (2 * b) (7 * b)) (N := 5 * b) (C := 1 / 400) (K := 2)
    (δ := 0.0599) 4 ?_ hη (by norm_num) ?_).trans_eq ?_
  · rw [card_Ico_two_seven, Nat.cast_mul, Nat.cast_ofNat]
  · rw [inv_inv, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith
  · rw [Nat.cast_ofNat]
    ring

/-- The errors of the scan of at most `m + 2` members of one hyperedge:
`(m + 3) (m ^ (-2) + m ^ (-4)) ≤ 21 / (20 m)` for `m ≥ 100`. -/
private theorem card_mul_error_le {m n : ℕ} (hm : 100 ≤ m) (hn : n ≤ m + 2) :
    ((n + 1 : ℕ) : ℝ) * (((m : ℝ) ^ 2)⁻¹ + ((m : ℝ) ^ 4)⁻¹) ≤ 21 / (20 * m) := by
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ m + 3 := by exact_mod_cast Nat.succ_le_succ hn
  generalize (m : ℝ) = M at hm' hn' ⊢
  have hM : 0 < M := by linarith
  calc _ ≤ (M + 3) * ((M ^ 2)⁻¹ + (M ^ 4)⁻¹) := by gcongr
    _ = (M + 3) * (M ^ 2 + 1) / M ^ 4 := by field_simp
    _ ≤ 21 / (20 * M) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : 0 ≤ M ^ 3 - 60 * M ^ 2 - 20 * M - 60 := by nlinarith [mul_pos hM hM]
        linarith [mul_nonneg hM.le h2]

/-- **Survival of one arm on the main scales** `16 ^ j`, `2 b ≤ j < 7 b`, with
`b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, at levels `u_j` in the windows of the scales: the probabilities that
`i` is pivotal at `1 / 2` while the arm of `x` fails at the level `u_j` sum to at most
`5 b (3 / 50 · Iᵢ + 21 / (20 m))`. -/
theorem sum_bernExp_coordDeriv_mul_armFails_le_mainScales (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m)
    (hmem : ∀ i, #(G.members i) ≤ m + 2)
    (hu : ∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
      scaleLow (1 / 2) j ≤ u j ∧ u j ≤ scaleHigh (1 / 2) j) (i : E) :
    ∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
        bernExp (fun _ => u j) (fun ω => bernExp (fun _ => (1 / 2 - u j) / (1 - u j)) fun ω' =>
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') *
            {ω' | G.ArmFails (terminalMass x y m) 1 (16 ^ j) i x ω (ω ⊔ ω')}.indicator 1 ω') ≤
      5 * Nat.log (2 ^ 32) m *
        (3 / 50 * influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i +
          21 / (20 * m)) := by
  have hm : 0 < m := pos_of_one_le_log (Nat.one_le_two_pow.trans hb)
  have h16 : 16 ^ (8 * Nat.log (2 ^ 32) m) ≤ m := sixteen_pow_log_le hm.ne'
  have hlev : ∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
      0.498 ≤ u j ∧ u j ≤ 1 / 2 := fun j hj =>
    level_mem_of_mem_window (by have := (mem_Ico.1 hj).1; omega) (hu j hj)
  have hE := sum_exp_mul_pow_le_card_mul hb (J := Ico (2 * Nat.log (2 ^ 32) m)
    (7 * Nat.log (2 ^ 32) m)) (fun j hj => by have := (mem_Ico.1 hj).1; omega)
    fun j hj => ⟨(hlev j hj).1, (hlev j hj).2.trans (by norm_num)⟩
  have hC := survivalConst_mainScales_le (log_le_mul_natLog hb) (η := fun j => 1 / 2 - u j)
    fun j hj => ⟨sub_nonneg.2 (hlev j hj).2, (sub_le_sub_left (hu j hj).1 _).trans_eq
      (by rw [sub_scaleLow, div_div])⟩
  rw [card_Ico_two_seven] at hE
  generalize Nat.log (2 ^ 32) m = b at *
  have hS := G.sum_bernExp_coordDeriv_mul_armFails_le (x := x) (y := y) (m := m) (u := u)
    (a := 2 * b) (n := 5 * b) (θ := ((m : ℝ) ^ 2)⁻¹) 4 (by positivity)
  rw [show 2 * b + 5 * b = 7 * b by ring] at hS
  have hS := hS (fun j hj => by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by
        have := (mem_Ico.1 hj).2
        omega) : 16 ^ j ≤ 16 ^ (8 * b)).trans h16)
    (fun j hj => ⟨le_trans (by norm_num) (hlev j hj).1, (hlev j hj).2⟩)
    (fun j hj hj' => (hu j hj).2.trans
      ((scaleHigh_le_scaleLow _ j.lt_succ_self).trans (hu _ hj').1)) i
  have hI : 0 ≤ influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i :=
    influence_nonneg (fun _ => ⟨by norm_num, by norm_num⟩)
      (G.isUpperSet_setOf_conn x y).monotone_indicator_one i
  have h100 : 100 ≤ m := ((by norm_num : 100 ≤ 16 ^ 2).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))).trans h16
  have hA := mul_le_mul_of_nonneg_left (card_mul_error_le h100 (hmem i))
    (by positivity : (0 : ℝ) ≤ 5 * b)
  refine hS.trans ((add_le_add (mul_le_mul_of_nonneg_right hC hI)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (Nat.cast_nonneg _))).trans ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hA]

/-! ### The marked influences -/

/-- The terminal arms at one hyperedge `i`: the influence `Iᵢ` minus the failures of two arms. -/
private theorem mul_influence_sub_le_sum_bernExp_twoContacts (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m)
    (hmem : ∀ i, #(G.members i) ≤ m + 2)
    (hu : ∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
      scaleLow (1 / 2) j ≤ u j ∧ u j ≤ scaleHigh (1 / 2) j) (i : E) :
    5 * Nat.log (2 ^ 32) m *
        (22 / 25 * influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i -
          21 / (10 * m)) ≤
      ∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
        bernExp (fun _ => u j) (fun ω => bernExp (fun _ => (1 / 2 - u j) / (1 - u j)) fun ω' =>
          {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i}.indicator 1 ω *
            coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω')) := by
  have hX := G.sum_bernExp_coordDeriv_mul_armFails_le_mainScales (x := x) (y := y) hb hmem hu i
  have hY := G.sum_bernExp_coordDeriv_mul_armFails_le_mainScales (x := y) (y := x) hb hmem hu i
  rw [show {ω : E → Bool | G.conn ω y x} = {ω | G.conn ω x y} from
    Set.ext fun ω => (G.conn ω).comm', show terminalMass y x (m : ℝ) = terminalMass x y m from
    funext fun v => by simp only [terminalMass, or_comm]] at hY
  have h := sum_le_sum fun j (hj : j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m)) => by
    have hlev := level_mem_of_mem_window (by have := (mem_Ico.1 hj).1; omega) (hu j hj)
    exact G.influence_sub_armFails_le (x := x) (y := y) (m := m) (s := (16 : ℝ) ^ j)
      (le_trans (by norm_num) hlev.1) hlev.2 i
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_Ico_two_seven, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at h
  have e : (21 : ℝ) / (10 * m) = 21 / (20 * m) + 21 / (20 * m) := by ring
  rw [e]
  linarith only [h, hX, hY]

/-- **Terminal arms** on the main scales `16 ^ j`, `2 b ≤ j < 7 b`, with
`b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`: for the markers `k_{i,16 ^ j} ≥ 2` read at levels `u_j` in the
windows of the scales and the connection `f` of the terminals at `1 / 2`,
`∑_{j,i} E[g_{j,i} Dᵢ f] ≥ 5 b (22 / 25 · ∑ᵢ Iᵢ - 21 / 10)`. -/
theorem mul_sum_influence_sub_le_sum_bernExp_twoContacts (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hmem : ∀ i, #(G.members i) ≤ m + 2)
    (hu : ∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
      scaleLow (1 / 2) j ≤ u j ∧ u j ≤ scaleHigh (1 / 2) j) :
    5 * Nat.log (2 ^ 32) m *
        (22 / 25 * ∑ i, influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i - 21 / 10) ≤
      ∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m), ∑ i,
        bernExp (fun _ => u j) (fun ω => bernExp (fun _ => (1 / 2 - u j) / (1 - u j)) fun ω' =>
          {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i}.indicator 1 ω *
            coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω')) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (pos_of_one_le_log (Nat.one_le_two_pow.trans hb))
  have hcard : (Fintype.card E : ℝ) * (21 / (10 * m)) ≤ 21 / 10 :=
    calc (Fintype.card E : ℝ) * (21 / (10 * m)) ≤ m * (21 / (10 * m)) := by gcongr
      _ = 21 / 10 := by field_simp
  rw [sum_comm]
  refine le_trans ?_
    (sum_le_sum fun i _ => G.mul_influence_sub_le_sum_bernExp_twoContacts hb hmem hu i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  gcongr

/-- **The arms against the density of the markers**: let each main scale `16 ^ j` have a level `u_j`
between `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j`, with the window from `u_j` to
`v_j = scaleHigh (1 / 2) j`. Then `(1 - 10 ^ (-6)) 5 b (22 / 25 · ∑ᵢ Iᵢ - 21 / 10)` is at most half
of `√(∑_j (1 / (v_j - u_j) + 2) ∑ᵢ P_{u_j}(k_{i,16 ^ j} ≥ 2))`. -/
theorem arms_le_half_sqrt (hE : Fintype.card E ≤ m) (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m)
    (hmem : ∀ i, #(G.members i) ≤ m + 2)
    (hu : ∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
      scaleLow (1 / 2) j ≤ u j ∧ u j ≤ scaleMid (1 / 2) j) :
    (1 - 1 / 10 ^ 6) * (5 * Nat.log (2 ^ 32) m *
        (22 / 25 * ∑ i, influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i - 21 / 10)) ≤
      √(∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
        ((scaleHigh (1 / 2) j - u j)⁻¹ + 2) * ∑ i, bernProb (fun _ => u j)
          {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i}) / 2 := by
  have harms := G.mul_sum_influence_sub_le_sum_bernExp_twoContacts (x := x) (y := y) hE hb hmem
    fun j hj => ⟨(hu j hj).1, (hu j hj).2.trans (scaleMid_lt_scaleHigh _ j).le⟩
  have hb3 : 3 ≤ Nat.log (2 ^ 32) m := (by norm_num : 3 ≤ 2 ^ 8).trans hb
  generalize Nat.log (2 ^ 32) m = b at harms hu hb3 ⊢
  -- the scales `j = 2 b + k`, `k < 5 b`
  rw [sum_Ico_eq_sum_range, show 7 * b - 2 * b = 5 * b by omega] at harms ⊢
  have hu : ∀ k < 5 * b, scaleLow (1 / 2) (2 * b + k) ≤ u (2 * b + k) ∧
      u (2 * b + k) ≤ scaleMid (1 / 2) (2 * b + k) := fun k hk =>
    hu _ (mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩)
  have hu0 : ∀ k < 5 * b, 0 ≤ u (2 * b + k) := fun k hk =>
    (scaleLow_half_nonneg _).trans (hu k hk).1
  have hv := fun k => scaleHigh_lt (1 / 2) (2 * b + k)
  have h01 : ∀ (A : Set (E → Bool)) ω, 0 ≤ A.indicator (1 : (E → Bool) → ℝ) ω := fun A ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hcore := mul_sum_bernExp_mul_coordDeriv_le_sqrt (n := 5 * b)
    (u := fun k => u (2 * b + k)) (v := fun k => scaleHigh (1 / 2) (2 * b + k)) (q := 1 / 2)
    (r := 1 - 1 / 10 ^ 6) (hu0 0 (by omega))
    (fun k hk => (hu k hk).2.trans_lt (scaleMid_lt_scaleHigh _ _))
    (fun k hk => (scaleHigh_le_scaleLow _ (by omega)).trans (hu (k + 1) hk).1)
    (fun k _ => (hv k).le) (by norm_num) (fun k _ => mul_one_sub_scaleHigh_le le_rfl (by omega))
    (fun k i => {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ (2 * b + k)) ω i}.indicator 1)
    (fun k i ω ω' h => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        G.dependsOn_contacts (terminalMass x y m) 1 (16 ^ (2 * b + k)) i h, Pi.one_apply])
    (fun k i => h01 _) (G.isUpperSet_setOf_conn x y).monotone_indicator_one (h01 _)
    (Set.indicator_le_self' fun _ _ => zero_le_one)
  refine (mul_le_mul_of_nonneg_left harms (by norm_num)).trans (hcore.trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sum_le_sum fun k hk => ?_)) zero_le_two))
  have hk := mem_range.1 hk
  have hinv : (1 - scaleHigh (1 / 2) (2 * b + k))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [hv k]) two_pos]
    linarith [hv k]
  have hP : ∀ i, bernExp (fun _ => u (2 * b + k)) (fun ω => {ω | 2 ≤ G.contacts
      (terminalMass x y m) 1 (16 ^ (2 * b + k)) ω i}.indicator (1 : (E → Bool) → ℝ) ω ^ 2) =
        bernProb (fun _ => u (2 * b + k)) {ω | 2 ≤ G.contacts (terminalMass x y m) 1
          (16 ^ (2 * b + k)) ω i} := fun i => by
    rw [bernProb_def]
    refine bernExp_congr _ fun ω => ?_
    by_cases h : ω ∈ {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ (2 * b + k)) ω i} <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h, not_false_eq_true,
        Pi.one_apply, one_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero]
  simp only [hP]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hinv) (sum_nonneg fun i _ =>
    bernProb_nonneg (fun _ => ⟨hu0 k hk,
      (hu k hk).2.trans ((scaleMid_lt _ _).le.trans (by norm_num))⟩) _)

end Percolation.Network
