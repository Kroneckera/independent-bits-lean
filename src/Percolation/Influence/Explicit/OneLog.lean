/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.MajorityInfluence
public import Percolation.Influence.ClusterMass
public import Percolation.Influence.Explicit.Arms
public import Percolation.Influence.Reduction

/-!
# The influence bound with one logarithm

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Let `I` be the sum of the influences of the random hyperedges on the event that two vertices of a
finite hyperedge network are joined, with at most `m` random hyperedges, all fair.

* `Network.sum_influence_le_hundred_mul_sqrt`: `I ≤ 100 √(m / ln m)` for every `m ≥ 2`.
* `Network.sum_influence_le_of_log_log_le`: hence `I ≤ 3000 √(m / ln m) / ln ln m` as long as
  `ln ln m ≤ 30`.

For `b = ⌊log_{2 ^ 32} m⌋ < 2 ^ 8` the trivial bound `I ≤ √m` (`Network.sum_influence_le_sqrt`)
suffices. For `b ≥ 2 ^ 8` the markers of the main scales `s = 16 ^ j`, `2 b ≤ j < 7 b`, are read at
the lower ends `scaleLow (1 / 2) j` of their windows, where a single scale has the density
`∑ᵢ P(k_{i,s} ≥ 2) ≤ 12 (m + 2 s) / √s`
(`Network.sum_bernProb_two_le_contacts_terminalMass_le`): the event that a cluster has mass at least
`s` does not change when the terminals get the mass `s` instead of `m`
(`Network.contacts_terminalMass_congr`). The terminal arms (`Network.arms_le_half_sqrt`) turn this
into the bound for `I`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Two large clusters at a hyperedge -/

omit [DecidableEq E] in
/-- A cluster of mass at least `s` for the terminal mass `m ≥ s` is one for every terminal mass
`m' ≥ s`: with a terminal its mass is at least `s`, and without one the masses are equal. -/
private theorem clusterMass_terminalMass_iff {x y : V} {s m m' : ℝ} (hs : 0 ≤ s) (hm : s ≤ m)
    (hm' : s ≤ m') (ω : E → Bool) (U : Finset V) :
    s ≤ G.clusterMass (terminalMass x y m) 1 ω U ↔
      s ≤ G.clusterMass (terminalMass x y m') 1 ω U := by
  by_cases h : x ∈ G.cluster ω U ∨ y ∈ G.cluster ω U
  · have key : ∀ n : ℝ, s ≤ n → s ≤ G.clusterMass (terminalMass x y n) 1 ω U := fun n hn => by
      obtain ⟨v, hv, e⟩ : ∃ v ∈ G.cluster ω U, terminalMass x y n v = n := by
        rcases h with h | h
        · exact ⟨x, h, by simp [terminalMass]⟩
        · exact ⟨y, h, by simp [terminalMass]⟩
      exact hn.trans (e.symm.le.trans (G.le_clusterMass_of_mem
        (terminalMass_nonneg (hs.trans hn)) (fun _ => zero_le_one) hv))
    exact iff_of_true (key m hm) (key m' hm')
  · have hv : ∀ v ∈ G.cluster ω U, ¬(v = x ∨ v = y) := by
      rintro v hv (rfl | rfl)
      exacts [h (.inl hv), h (.inr hv)]
    have hsum : ∑ v ∈ G.cluster ω U, terminalMass x y m v =
        ∑ v ∈ G.cluster ω U, terminalMass x y m' v :=
      sum_congr rfl fun v hv' => by simp [terminalMass, hv v hv']
    rw [clusterMass_def, clusterMass_def, hsum]

/-- **The terminal mass is irrelevant above the threshold**: for `0 ≤ s ≤ m, m'`, the clusters of
mass at least `s` that meet `i` are the same for the terminal masses `m` and `m'`. -/
theorem contacts_terminalMass_congr (x y : V) {s m m' : ℝ} (hs : 0 ≤ s) (hm : s ≤ m)
    (hm' : s ≤ m') (ω : E → Bool) (i : E) :
    G.contacts (terminalMass x y m) 1 s ω i = G.contacts (terminalMass x y m') 1 s ω i := by
  rw [contacts_def, contacts_def]
  congr 1
  exact Finset.filter_congr fun C _ => G.clusterMass_terminalMass_iff hs hm hm' _ C

/-- **Two large contacts with terminals**: `∑ᵢ P_u(k_{i,s} ≥ 2) ≤ 12 (m + 2 s) / √s` for
`3 / 8 ≤ u ≤ 1 / 2`, `1 ≤ s ≤ m`, at most `m` hyperedges and terminals of mass `m`. -/
theorem sum_bernProb_two_le_contacts_terminalMass_le (x y : V) {u s : ℝ} (hu : 3 / 8 ≤ u)
    (hu' : u ≤ 1 / 2) (hs : 1 ≤ s) {m : ℕ} (hsm : s ≤ m) (hE : Fintype.card E ≤ m) :
    ∑ i, bernProb (fun _ => u) {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i} ≤
      12 * (m + 2 * s) / √s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hE' : (Fintype.card E : ℝ) ≤ m := Nat.cast_le.2 hE
  simp only [G.contacts_terminalMass_congr x y hs0 hsm le_rfl]
  refine (G.sum_bernProb_two_le_contacts_le_sum_mass (terminalMass_nonneg hs0) (fun _ => le_rfl)
    hu hu' hs).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg s))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith [sum_terminalMass_le x y hs0]

/-! ### The bound for the core network -/

variable {x y : V} {m : ℕ}

/-- One main scale at the level `scaleLow (1 / 2) j`: the coefficient of the window times the
density of the markers is at most `6480 m`, if `2000 · 16 ^ j ≤ m`. -/
private theorem mainWindow_le (hE : Fintype.card E ≤ m) {j : ℕ} (hj : 2 ≤ j)
    (hm : 2000 * 16 ^ j ≤ m) :
    ((scaleHigh (1 / 2) j - scaleLow (1 / 2) j)⁻¹ + 2) * ∑ i, bernProb (fun _ => scaleLow (1 / 2) j)
      {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i} ≤ 6480 * m := by
  have hm' : (2000 : ℝ) * 16 ^ j ≤ m := by exact_mod_cast hm
  have hs : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have hP := G.sum_bernProb_two_le_contacts_terminalMass_le x y (s := 16 ^ j)
    ((by norm_num : (3 : ℝ) / 8 ≤ 0.498).trans (le_scaleLow (by norm_num) hj))
    ((scaleLow_lt_scaleHigh _ j).trans (scaleHigh_lt _ j)).le hs (by linarith) hE
  rw [sqrt_sixteen_pow] at hP
  rw [scaleHigh_sub_scaleLow, inv_div]
  have hX : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ j = X at hP hX ⊢
  generalize (16 : ℝ) ^ j = s at hP hm' hs ⊢
  have hX0 : 0 < X := one_pos.trans_le hX
  calc _ ≤ (1600 * X / 3 + 2) * (12 * (m + 2 * s) / X) := by gcongr
    _ = (6400 + 24 / X) * (m + 2 * s) := by
        field_simp
        ring
    _ ≤ (6400 + 24) * (m + 2 * s) := by
        gcongr
        exact div_le_self (by norm_num) hX
    _ ≤ 6480 * m := by linarith

/-- The one-logarithm algebra: the arm bound `(1 - 10 ^ (-6)) 5 b (22 / 25 · I - 21 / 10) ≤ √T / 2`
with `T ≤ 5 b · 6480 M` and `L ≤ 22.268 b` gives `I ≤ 100 √(M / L)`, since `√(M / L) ≥ 1`. -/
private theorem le_hundred_mul_sqrt_of_half_sqrt {I T b M L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hLM : L ≤ M) (hlog : L ≤ 22.268 * b) (hT : T ≤ 5 * b * (6480 * M))
    (hA : (1 - 1 / 10 ^ 6) * (5 * b * (22 / 25 * I - 21 / 10)) ≤ √T / 2) :
    I ≤ 100 * √(M / L) := by
  have hM : 0 ≤ M := hL.le.trans hLM
  have hQ : 1 ≤ √(M / L) := Real.one_le_sqrt.2 ((one_le_div hL).2 hLM)
  have hkey : 5 * b * (6480 * M) ≤ (850 * b) ^ 2 * (M / L) := by
    rw [← mul_div_assoc, le_div_iff₀ hL]
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 32400 * (b * M)),
      (by positivity : (0 : ℝ) ≤ b ^ 2 * M)]
  have hroot : √T ≤ 850 * b * √(M / L) :=
    calc √T ≤ √((850 * b) ^ 2 * (M / L)) := Real.sqrt_le_sqrt (hT.trans hkey)
      _ = 850 * b * √(M / L) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h : b * ((1 - 1 / 10 ^ 6) * (22 / 25 * I - 21 / 10)) ≤ b * (85 * √(M / L)) := by
    linarith only [hA, hroot]
  linarith only [le_of_mul_le_mul_left h hb, hQ]

/-- **The one-logarithm bound for the core network**: `∑ᵢ Iᵢ ≤ 100 √(m / ln m)` if
`⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`. -/
theorem sum_influence_le_hundred_mul_sqrt_core {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) {x y : V} {m : ℕ} (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hmem : ∀ i, #(G.members i) ≤ m + 2) :
    ∑ i, influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i ≤
      100 * √(m / Real.log m) := by
  classical
  have := Fintype.ofFinite V
  have hm := pos_of_one_le_log (Nat.one_le_two_pow.trans hb)
  have h16 := sixteen_pow_log_le hm.ne'
  have hA := G.arms_le_half_sqrt (x := x) (y := y) (u := scaleLow (1 / 2)) hE hb hmem
    fun j _ => ⟨le_rfl, (scaleLow_lt_scaleMid _ j).le⟩
  have hlog := log_le_mul_natLog hb
  generalize Nat.log (2 ^ 32) m = b at hA hlog h16 hb
  have hb3 : 3 ≤ b := (by norm_num : 3 ≤ 2 ^ 8).trans hb
  have hm1 : (1 : ℝ) < m :=
    Nat.one_lt_cast.2 ((Nat.one_lt_pow (by omega) (by norm_num)).trans_le h16)
  refine le_hundred_mul_sqrt_of_half_sqrt (Nat.cast_pos.2 (by omega : 0 < b)) (Real.log_pos hm1)
    ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) hlog
    ((sum_le_card_nsmul _ _ (6480 * (m : ℝ)) fun j hj => ?_).trans_eq ?_) hA
  · have hj := mem_Ico.1 hj
    refine G.mainWindow_le hE (by omega) (le_trans ?_ h16)
    calc 2000 * 16 ^ j ≤ 16 ^ 3 * 16 ^ j := Nat.mul_le_mul_right _ (by norm_num)
      _ = 16 ^ (3 + j) := (pow_add _ _ _).symm
      _ ≤ 16 ^ (8 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [card_Ico_two_seven, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end Network

/-! ### Fair networks -/

section Fair

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- `√m ≤ 100 √(m / ln m)` when `m ≥ 2` and `⌊log_{2 ^ 32} m⌋ < 2 ^ 8`, since `ln m ≤ 10 ^ 4`. -/
private theorem sqrt_le_hundred_mul_sqrt_div_log {m : ℕ} (hm : 2 ≤ m)
    (hb : Nat.log (2 ^ 32) m < 2 ^ 8) : √(m : ℝ) ≤ 100 * √((m : ℝ) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hlog := log_le_mul_natLog_add_one m
  generalize Nat.log (2 ^ 32) m = b at hb hlog
  have hb' : (b : ℝ) + 1 ≤ 2 ^ 8 := by exact_mod_cast hb
  have hlog4 : Real.log m ≤ 10 ^ 4 :=
    calc Real.log m ≤ 32 * Real.log 2 * (b + 1) := hlog
      _ ≤ 32 * 1 * 2 ^ 8 := by gcongr; linarith [Real.log_two_lt_d9]
      _ ≤ 10 ^ 4 := by norm_num
  rw [show (100 : ℝ) = √(10 ^ 4) by rw [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num), ← mul_div_assoc]
  refine Real.sqrt_le_sqrt ((le_div_iff₀ hL).2 ?_)
  rw [mul_comm]
  gcongr

/-- **The influence bound with one logarithm**: in a finite hyperedge network whose random
hyperedges are fair, at most `m ≥ 2` of them, the influences on the connection of two vertices sum
to at most `100 √(m / ln m)`. -/
theorem Network.sum_influence_le_hundred_mul_sqrt {p : E → ℝ}
    (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ} (hm : 2 ≤ m)
    (hcard : #(randomEdges p) ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      100 * √(m / Real.log m) := by
  rcases le_or_gt (2 ^ 8) (Nat.log (2 ^ 32) m) with hb | hb
  · exact G.sum_influence_conn_le_of_core hp (by norm_num) (by norm_num) x y (by positivity)
      fun G' hG' => G'.sum_influence_le_hundred_mul_sqrt_core
        ((Fintype.card_coe _).trans_le hcard) hb fun i =>
          (hG' i).2.trans (Nat.add_le_add_right hcard 2)
  · exact (G.sum_influence_le_sqrt hp x y hcard).trans (sqrt_le_hundred_mul_sqrt_div_log hm hb)

/-- The bound with two logarithms and the constant `3000` as long as `ln ln m ≤ 30`: there it is
weaker than the bound with one logarithm. -/
theorem Network.sum_influence_le_of_log_log_le {p : E → ℝ}
    (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ} (hm : 3 ≤ m)
    (hm' : Real.log (Real.log m) ≤ 30) (hcard : #(randomEdges p) ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      3000 * √(m / Real.log m) / Real.log (Real.log m) := by
  have hlog := Real.log_pos (Real.one_lt_log_of_three_le (Nat.ofNat_le_cast.2 hm))
  refine (G.sum_influence_le_hundred_mul_sqrt hp x y (by omega) hcard).trans ?_
  rw [le_div_iff₀ hlog]
  linarith [mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg ((m : ℝ) / Real.log m))]

end Fair

end Percolation
