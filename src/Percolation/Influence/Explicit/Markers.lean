/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Explicit.Births
public import Percolation.Influence.Explicit.Cuts
public import Percolation.Influence.Explicit.Seeds
public import Percolation.Influence.Explicit.SmallSide
public import Percolation.Tools.Algebra.BigOperators

/-!
# The marker density on the main scales

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Give the vertices the masses `terminalMass x y m` and the hyperedges the mass `1`, with at most `m`
hyperedges and `b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`. Fix cuts `D ≥ 1`, `ρ ≥ D + 1`, `β > 1` with
`ρ β ≤ b`. At the main scale `s = 16 ^ j`, `2 b ≤ j < 7 b`, let `d = ⌈D s⌉`, `R = ρ s` and
`T = ρ β s < m`. The mean value theorem `Network.exists_level_sum_bernProb_contacts_le` picks a
level `u_j` between `l = scaleLow (1 / 2) j` and `h = scaleMid (1 / 2) j` with
`∑ᵢ P_{u_j}(k_{i,s} ≥ 2) ≤ A + (3200 / 3) √s (E_h Φ - E_l Φ)`, where `A` is the bound for the
births of mass at most `T` (`Network.sum_bernProb_contacts_le_seedDeletion`) and
`Φ = G_R / R + Ψ / s + Θ / d` is the birth potential. Multiply by `√s` and sum over the scales:

* the seeds give `√s A ≤ (1600 / 3) m √(ρ β / b)`;
* the excess gives `3 m / ρ` for each scale, since `G_R ≤ 3 m`;
* the doubling potentials are summed in `Network.sum_bernExp_doubling_sub_le`;
* the jump potential `Θ` does not depend on the scale, its expectation grows with the level and the
  windows are ordered, so these terms telescope to `E_{1/2} Θ / D`, and
  `E_{1/2} Θ ≤ m (ln 3 + (6 b + 8) ln 16) / (2 ln β)`
  (`Network.bernExp_half_mainJump_le`).

Altogether `∑_j √s ∑ᵢ P_{u_j}(k_{i,s} ≥ 2) ≤ (3200 / 3) 5 b m B` with `B = cutDensity b D ρ β`
(`Network.exists_levels_sum_bernProb_contacts_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The arithmetic of one scale -/

/-- The seed term of one scale: `4 ^ j A ≤ (1600 / 3) m √(ρ β / b)`. -/
private theorem seedTerm_le {b m ρ β : ℝ} {j : ℕ} (hj : 1 ≤ j) (hb : 1 ≤ b) (hρβ : 1 ≤ ρ * β)
    (hm : 16 ^ j * b ≤ m) :
    (4 : ℝ) ^ j * (525 * m * √(ρ * 16 ^ j * β / b) / 16 ^ j + 23) ≤
      1600 / 3 * (m * √(ρ * β / b)) := by
  have h16 : (16 : ℝ) ^ j = 4 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  have h4 : (4 : ℝ) ≤ 4 ^ j := le_self_pow₀ (by norm_num) (by omega)
  have hb0 : 0 < b := one_pos.trans_le hb
  rw [h16] at hm ⊢
  generalize (4 : ℝ) ^ j = X at hm h4 ⊢
  have hX : 0 < X := by linarith
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ X * X * b).trans hm
  have hroot : √(ρ * (X * X) * β / b) = X * √(ρ * β / b) := by
    rw [show ρ * (X * X) * β / b = X ^ 2 * (ρ * β / b) by ring, Real.sqrt_mul (sq_nonneg X),
      Real.sqrt_sq hX.le]
  have hinv : 1 / b ≤ √(ρ * β / b) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (1 / b) ^ 2 = 1 / b * (1 / b) := sq _
      _ ≤ 1 * (1 / b) := by gcongr; exact (div_le_one hb0).2 hb
      _ ≤ ρ * β / b := by rw [one_mul]; gcongr
  -- `23 X ≤ 8 X ^ 2 ≤ 8 m / b`
  have h23 : 23 * X ≤ 8 * (m * √(ρ * β / b)) :=
    calc 23 * X ≤ 8 * (X * X) := by nlinarith
      _ = 8 * (X * X * b * (1 / b)) := by field_simp
      _ ≤ 8 * (m * √(ρ * β / b)) := by gcongr
  rw [hroot]
  calc _ = 525 * (m * √(ρ * β / b)) + 23 * X := by field_simp
    _ ≤ 1600 / 3 * (m * √(ρ * β / b)) := by linarith [(by positivity : 0 ≤ 23 * X)]

/-- The arithmetic of one scale: with the window `3 / (3200 X)`, `X = 4 ^ j`, `s = X ^ 2`, the
density `X P` is at most `3200 / 3` times the four parts. -/
private theorem mainScale_arith {X P A S G₁ G₀ Ψ Θ ρ d D m : ℝ} (hX : 0 < X) (hρ : 0 < ρ)
    (hD : 0 < D) (hd : D * (X * X) ≤ d) (hG₀ : 0 ≤ G₀) (hG₁ : G₁ ≤ 3 * m) (hΘ : 0 ≤ Θ)
    (hA : X * A ≤ 1600 / 3 * S)
    (hP : P ≤ A + ((G₁ - G₀) / (ρ * (X * X)) + Ψ / (X * X) + Θ / d) / (3 / (3200 * X))) :
    X * P ≤ 3200 / 3 * (S / 2 + 3 * m / ρ + Ψ + Θ / D) := by
  have hXX : 0 < X * X := mul_pos hX hX
  have h1 : (G₁ - G₀) / (ρ * (X * X)) ≤ 3 * m / ρ / (X * X) := by
    rw [div_div]
    gcongr
    linarith
  have h2 : Θ / d ≤ Θ / D / (X * X) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hΘ (mul_pos hD hXX) hd
  have h3 : ((G₁ - G₀) / (ρ * (X * X)) + Ψ / (X * X) + Θ / d) / (3 / (3200 * X)) ≤
      ((3 * m / ρ + Ψ + Θ / D) / (X * X)) / (3 / (3200 * X)) := by
    gcongr
    rw [add_div, add_div]
    gcongr
  have e : X * (((3 * m / ρ + Ψ + Θ / D) / (X * X)) / (3 / (3200 * X))) =
      3200 / 3 * (3 * m / ρ + Ψ + Θ / D) := by
    generalize 3 * m / ρ + Ψ + Θ / D = Y
    field_simp
  calc X * P ≤ X * (A + ((3 * m / ρ + Ψ + Θ / D) / (X * X)) / (3 / (3200 * X))) := by
        gcongr
        exact hP.trans (by gcongr)
    _ = X * A + 3200 / 3 * (3 * m / ρ + Ψ + Θ / D) := by rw [mul_add, e]
    _ ≤ _ := by linarith

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}

/-! ### The jump potential -/

/-- A sum of unit hyperedge masses over a finset is at most `m` when `|E| ≤ m`. -/
private theorem sum_one_le_of_card_le {s : Finset E} {m : ℝ} (hE : (Fintype.card E : ℝ) ≤ m) :
    ∑ e ∈ s, (1 : E → ℝ) e ≤ m := by
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (Nat.cast_le.2 (Finset.card_le_univ s)).trans hE

/-- With terminal masses `m` and unit hyperedge masses, a cluster has mass at most `3 m` when
there are at most `m` hyperedges. -/
theorem clusterMass_terminalMass_le {x y : V} {m : ℝ} (hm : 0 ≤ m)
    (hE : (Fintype.card E : ℝ) ≤ m) (ω : E → Bool) (U : Finset V) :
    G.clusterMass (terminalMass x y m) 1 ω U ≤ 3 * m := by
  rw [G.clusterMass_def]
  have h1 : ∑ v ∈ G.cluster ω U, terminalMass x y m v ≤ 2 * m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun v _ _ => terminalMass_nonneg hm v).trans (sum_terminalMass_le x y hm)
  have h2 := sum_one_le_of_card_le (s := G.openCluster ω U) hE
  linarith

/-- The excess at a threshold `R ≥ 0` is at most `3 m` under the same conditions. -/
theorem excessMass_terminalMass_le {x y : V} {m R : ℝ} (hm : 0 ≤ m) (hR : 0 ≤ R)
    (hE : (Fintype.card E : ℝ) ≤ m) (ω : E → Bool) :
    G.excessMass (terminalMass x y m) 1 R ω ≤ 3 * m := by
  have hw : ∀ v, 0 ≤ terminalMass x y m v := terminalMass_nonneg hm
  have hν : ∀ e : E, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  have h1 := G.excessMass_le hw hν hR ω
  have h2 := sum_terminalMass_le x y hm
  have h3 := sum_one_le_of_card_le (s := Finset.univ) hE
  linarith

variable [DecidableEq E]

/-- The jump potential of the ratio `β` with the base `16 ^ (2 b)`, `b = ⌊log_{2 ^ 32} m⌋`, the
least main scale, for terminal masses `m` and unit hyperedge masses. -/
noncomputable abbrev mainJump (G : Network V E) (x y : V) (m : ℕ) (β : ℝ) : (E → Bool) → ℝ :=
  G.edgePotential (terminalMass x y m) 1
    fun t => (logCount β (16 ^ (2 * Nat.log (2 ^ 32) m)) t : ℝ)

/-- The expectation of the jump potential increases with the level. -/
private theorem monotoneOn_bernExp_mainJump (x y : V) (m : ℕ) {β : ℝ} (hβ : 1 < β) :
    MonotoneOn (fun t => bernExp (fun _ => t) (G.mainJump x y m β)) (Set.Icc 0 (1 / 2)) :=
  fun t ht t' ht' htt' =>
    bernExp_mono_bias (fun _ => ⟨ht.1, ht.2.trans (by norm_num)⟩)
      (fun _ => ⟨ht'.1, ht'.2.trans (by norm_num)⟩) (fun _ => htt')
      (monotone_edgePotential (G := G) (terminalMass_nonneg (Nat.cast_nonneg m))
        (fun _ => zero_le_one) (monotoneOn_logCount hβ (by positivity))
        fun _ _ => Nat.cast_nonneg _)

/-- **The jumps at the fair level**: `E_{1/2} Θ ≤ m (ln 3 + (6 b + 8) ln 16) / (2 ln β)`, since a
mass is at most `3 m < 3 · 16 ^ (8 b + 8)`. -/
theorem bernExp_half_mainJump_le (G : Network V E) {x y : V} {m : ℕ} (hE : Fintype.card E ≤ m)
    (hb : 1 ≤ Nat.log (2 ^ 32) m) {β : ℝ} (hβ : 1 < β) :
    bernExp (fun _ => (1 / 2 : ℝ)) (G.mainJump x y m β) ≤
      m * (Real.log 3 + (6 * Nat.log (2 ^ 32) m + 8) * Real.log 16) / (2 * Real.log β) := by
  have hm := pos_of_one_le_log hb
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hE' : (Fintype.card E : ℝ) ≤ m := Nat.cast_le.2 hE
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hlogm := log_le_mul_natLog_add_one m
  have hle : (16 : ℝ) ^ (2 * Nat.log (2 ^ 32) m) ≤ m := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (sixteen_pow_log_le hm.ne')
  refine (bernExp_half_edgePotential_le (terminalMass_nonneg hm0.le) (fun _ => zero_le_one)
    (monotoneOn_logCount hβ (by positivity)) (clusterMass_terminalMass_le hm0.le hE')).trans ?_
  generalize Nat.log (2 ^ 32) m = b at hlogm hle ⊢
  have hc := logCount_le_logb hβ (by positivity) (hle.trans (by linarith : (m : ℝ) ≤ 3 * m))
  have hnum : Real.log (3 * m / 16 ^ (2 * b)) ≤ Real.log 3 + (6 * b + 8) * Real.log 16 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hm0.ne',
      Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    linarith
  calc (Fintype.card E : ℝ) * ((logCount β (16 ^ (2 * b)) (3 * m) : ℝ) / 2)
      ≤ m * ((Real.log 3 + (6 * b + 8) * Real.log 16) / Real.log β / 2) := by
        gcongr
        exact hc.trans (div_le_div_of_nonneg_right hnum hlogβ.le)
    _ = _ := by field_simp

/-- **The jump potential telescopes** over the windows of the scales: its increments add up to at
most `E_{1/2} Θ`. -/
private theorem sum_bernExp_mainJump_sub_le (x y : V) (m : ℕ) {β : ℝ} (hβ : 1 < β) (a c : ℕ) :
    ∑ j ∈ Ico a c, (bernExp (fun _ => scaleMid (1 / 2) j) (G.mainJump x y m β) -
        bernExp (fun _ => scaleLow (1 / 2) j) (G.mainJump x y m β)) ≤
      bernExp (fun _ => (1 / 2 : ℝ)) (G.mainJump x y m β) := by
  have hl : ∀ j, scaleLow (1 / 2) j ∈ Set.Icc (0 : ℝ) (1 / 2) := fun j =>
    ⟨scaleLow_half_nonneg j, ((scaleLow_lt_scaleMid _ j).trans (scaleMid_lt _ j)).le⟩
  have hh : ∀ j, scaleMid (1 / 2) j ∈ Set.Icc (0 : ℝ) (1 / 2) := fun j =>
    ⟨(hl j).1.trans (scaleLow_lt_scaleMid _ j).le, (scaleMid_lt _ j).le⟩
  refine ((monotoneOn_bernExp_mainJump x y m hβ).sum_Ico_sub_le hl hh
    (scaleMid_le_scaleLow_succ _) (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num) (hl a)
    (hl a).2 le_rfl fun j => (hh j).2).trans (sub_le_self _ (bernExp_nonneg
      (fun _ => ⟨(hl a).1, (hl a).2.trans (by norm_num)⟩) fun ω => ?_))
  exact edgePotential_nonneg (G := G) (terminalMass_nonneg (Nat.cast_nonneg m))
    (fun _ => zero_le_one) (fun _ _ => Nat.cast_nonneg _) ω

/-! ### The levels of the markers -/

variable (G)

/-- **One scale**: a level `u` between `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j` with the
density of the markers bounded by the seeds, the excess and the increments of the potentials. -/
theorem exists_level_mainScale (x y : V) {m j : ℕ} (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m)
    (hj : j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m)) {D ρ β : ℝ} (hD : 1 ≤ D)
    (hDρ : D + 1 ≤ ρ) (hβ : 1 < β) (hρβ : ρ * β ≤ Nat.log (2 ^ 32) m) :
    ∃ u, (scaleLow (1 / 2) j ≤ u ∧ u ≤ scaleMid (1 / 2) j) ∧
      (4 : ℝ) ^ j * ∑ i, bernProb (fun _ => u)
          {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i} ≤
        3200 / 3 * (m * √(ρ * β / Nat.log (2 ^ 32) m) / 2 + 3 * m / ρ +
          (bernExp (fun _ => scaleMid (1 / 2) j) (G.mainDoubling x y m D j) -
            bernExp (fun _ => scaleLow (1 / 2) j) (G.mainDoubling x y m D j)) +
          (bernExp (fun _ => scaleMid (1 / 2) j) (G.mainJump x y m β) -
            bernExp (fun _ => scaleLow (1 / 2) j) (G.mainJump x y m β)) / D) := by
  have hj' := mem_Ico.1 hj
  have hb1 : (1 : ℝ) ≤ Nat.log (2 ^ 32) m := Nat.one_le_cast.2 (Nat.one_le_two_pow.trans hb)
  have hs : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have hjm := sixteen_pow_mul_lt hj'.2
  -- the cuts `s ≤ d ≤ R < T < m`
  obtain ⟨hsd, hd⟩ := le_ceil_mul_and_ceil_mul_le hD hs
  have hdR : (⌈D * 16 ^ j⌉₊ : ℝ) ≤ ρ * 16 ^ j := hd.trans (by gcongr)
  have hsR : (16 : ℝ) ^ j ≤ ρ * 16 ^ j := hsd.trans hdR
  have hρ : 0 < ρ := by linarith
  have hR : 0 < ρ * (16 : ℝ) ^ j := by positivity
  have hRT : ρ * 16 ^ j < ρ * 16 ^ j * β := lt_mul_of_one_lt_right hR hβ
  have hTm : ρ * 16 ^ j * β < m :=
    calc ρ * 16 ^ j * β = 16 ^ j * (ρ * β) := by ring
      _ ≤ 16 ^ j * Nat.log (2 ^ 32) m := by gcongr
      _ < m := hjm
  -- the levels
  have hl := scaleLow_half_nonneg j
  have hlh := scaleLow_lt_scaleMid (1 / 2) j
  have hh := scaleMid_lt (1 / 2) j
  obtain ⟨u, hu, hle⟩ := exists_level_sum_bernProb_contacts_le (G := G) (x := x) (y := y) (m := m)
    (T := ρ * 16 ^ j * β) (a := 16 ^ (2 * Nat.log (2 ^ 32) m)) hs hsd hdR (hRT.trans hTm).le hβ
    le_rfl (by positivity) ((pow_le_pow_right₀ (by norm_num) hj'.1).trans hsR) hl hlh
    (hh.le.trans (by norm_num)) fun v hv => G.sum_bernProb_contacts_le_seedDeletion x y hE hb hj'.1
      (hR.trans hRT) hTm ((le_scaleLow_half (by omega)).trans hv.1) (hv.2.trans hh.le)
  refine ⟨u, ⟨hu.1.le, hu.2.le⟩, ?_⟩
  have hq : IsBias (fun _ : E => scaleMid (1 / 2) j) := fun _ =>
    ⟨hl.trans hlh.le, hh.le.trans (by norm_num)⟩
  have hp : IsBias (fun _ : E => scaleLow (1 / 2) j) := fun e => ⟨hl, hlh.le.trans (hq e).2⟩
  have hG₀ := bernExp_nonneg hp fun ω => G.excessMass_nonneg (terminalMass x y m) 1 (ρ * 16 ^ j) ω
  have hG₁ := (bernExp_mono hq fun ω => excessMass_terminalMass_le (G := G) (x := x) (y := y)
    (Nat.cast_nonneg m) hR.le (Nat.cast_le.2 hE) ω).trans_eq (bernExp_const _ _)
  have hΘ := sub_nonneg.2 (monotoneOn_bernExp_mainJump (G := G) x y m hβ
    ⟨hl, (hlh.trans hh).le⟩ ⟨hl.trans hlh.le, hh.le⟩ hlh.le)
  have h16 : (16 : ℝ) ^ j = 4 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  rw [bernExp_birthPotential, bernExp_birthPotential, scaleMid_sub_scaleLow] at hle
  refine mainScale_arith (d := ⌈D * 16 ^ j⌉₊) (by positivity) (by linarith) (by linarith)
    (h16 ▸ Nat.le_ceil _) hG₀ hG₁ hΘ (seedTerm_le (by omega) hb1
      (one_le_mul_of_one_le_of_one_le (by linarith) hβ.le) hjm.le) (hle.trans_eq ?_)
  rw [← h16]
  ring

/-- **The density of the markers**: for cuts `D ≥ 1`, `ρ ≥ D + 1`, `β > 1` with `ρ β ≤ b`, levels
`u_j` between `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j` can be chosen for the main scales with
`∑_j 4 ^ j ∑ᵢ P_{u_j}(k_{i,16 ^ j} ≥ 2) ≤ (3200 / 3) 5 b m B`, `B = cutDensity b D ρ β`. -/
theorem exists_levels_sum_bernProb_contacts_le (x y : V) {m : ℕ} (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) {D ρ β : ℝ} (hD : 1 ≤ D) (hDρ : D + 1 ≤ ρ) (hβ : 1 < β)
    (hρβ : ρ * β ≤ Nat.log (2 ^ 32) m) :
    ∃ u : ℕ → ℝ, (∀ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
        scaleLow (1 / 2) j ≤ u j ∧ u j ≤ scaleMid (1 / 2) j) ∧
      ∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
          (4 : ℝ) ^ j * ∑ i, bernProb (fun _ => u j)
            {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i} ≤
        3200 / 3 * (5 * Nat.log (2 ^ 32) m * m * cutDensity (Nat.log (2 ^ 32) m) D ρ β) := by
  choose! u hu hle using fun j hj =>
    G.exists_level_mainScale x y (j := j) hE hb hj hD hDρ hβ hρβ
  refine ⟨u, hu, (sum_le_sum hle).trans ?_⟩
  have hb1 := Nat.one_le_two_pow.trans hb
  have hb0 : (0 : ℝ) < Nat.log (2 ^ 32) m := Nat.cast_pos.2 hb1
  have hD0 : 0 < D := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hΨ := sum_bernExp_doubling_sub_le (G := G) (x := x) (y := y) hE hb1 hD
  have hΘ := div_le_div_of_nonneg_right ((sum_bernExp_mainJump_sub_le (G := G) x y m hβ
    (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m)).trans
      (G.bernExp_half_mainJump_le hE hb1 hβ)) hD0.le
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_Ico_two_seven,
    ← sum_div, cutDensity_def, Nat.cast_mul, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl hΨ) hΘ).trans_eq ?_)
    (by norm_num)
  field_simp
  ring

end Network

end Percolation
