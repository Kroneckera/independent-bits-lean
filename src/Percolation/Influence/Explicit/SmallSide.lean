/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Analysis.ExpBounds
public import Percolation.Influence.Explicit.LowerLevel
public import Percolation.Influence.Explicit.Potentials
public import Percolation.Influence.Explicit.Scales
public import Percolation.Tools.Algebra.BigOperators

/-!
# The small side: increments of the doubling potentials between two levels

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

On a main scale `s = 16 ^ j` with the cut `d = ⌈D s⌉`, `D ≥ 1`, the doubling potential
`Ψ = ∑ₑ 1[ωₑ] ψ(Yₑ)` of `Percolation.Network.le_coordDeriv_doubling` grows between the levels
`l = scaleLow (1 / 2) j` and `h = scaleMid (1 / 2) j` by at most
`ψ(2 d) (P_l(a ≤ Nₑ < 2 d) + P_h(Nₑ ≥ a) - P_l(Nₑ ≥ a))` for each hyperedge `e`
(`Percolation.Network.bernExp_doubling_sub_le`), where `Nₑ` is the mass of the cluster of `e`
(`Network.atomMass`, `0` if `e` is closed) and `a = s / b ^ 4`: in the two-level coupling a positive
increment needs `Nₑ(l) < 2 d` and `Nₑ(h) ≥ s`.

* `doublingCount_two_mul_le`: `ψ(2 d) ≤ log₂ (4 (D + 1))`.
* `Network.bernProb_mainSize_sub_le`: the second difference is a size test
  (`Network.bernProb_atomMass_sub_le_of_three_eighths_le`), at most `1 / (2 b ^ 2)`.
* `Network.bernProb_mainWindow_le`: the first probability is compared with the fair level by the
  likelihood ratio of the exploration of the cluster of `e` stopped at mass `2 d`
  (`Network.bernProb_atomMass_mem_Ico_le`); this costs the factor `e ^ ((D + 1) / 10 ^ 4)` and a
  square root.
* `card_filter_scales_le`: for a given value of `Nₑ` only `log₁₆ (2 (D + 1) b ^ 4) + 1` scales have
  `a ≤ Nₑ < 2 d`, so Cauchy–Schwarz over the scales gives
  `Network.sum_bernExp_doubling_sub_le`: the increments over the main scales `2 b ≤ j < 7 b` add up
  to at most `5 b m` times
  `log₂ (4 (D + 1)) (e ^ ((D + 1) / 10 ^ 4) √((log₁₆ (2 (D + 1) b ^ 4) + 1) / (5 b)) + 1 / b ^ 2)`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The doubling count and the cut of a scale -/

/-- The doubling count is at most its value at the cap `2 d`. -/
theorem doublingCount_le {s d y : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hy : 0 ≤ y) :
    doublingCount s d y ≤ doublingCount s d (2 * d) := by
  rw [doublingCount_def, doublingCount_def, min_self]
  exact logCount_mono one_lt_two (half_pos hs) (le_min hy (by linarith)) (min_le_right _ _)

/-- The doubling count at the cap is at most `log₂ (4 (D + 1))`, for `0 < s ≤ d ≤ (D + 1) s`. -/
theorem doublingCount_two_mul_le {s d D : ℝ} (hs : 0 < s) (hsd : s ≤ d) (hd : d ≤ (D + 1) * s) :
    (doublingCount s d (2 * d) : ℝ) ≤ Real.logb 2 (4 * (D + 1)) := by
  have hd0 : 0 < d := hs.trans_le hsd
  have hx : 0 < 2 * d / (s / 2) := by positivity
  have hcap : s / 2 ≤ 2 * d := by linarith
  have hlog := logCount_le_logb one_lt_two (half_pos hs) hcap
  rw [doublingCount_def, min_self]
  refine hlog.trans (Real.logb_le_logb_of_le one_lt_two hx ?_)
  rw [div_le_iff₀ (half_pos hs), show 4 * (D + 1) * (s / 2) = 2 * ((D + 1) * s) by ring]
  linarith

/-- The cut `⌈D s⌉` of a scale `s ≥ 1` lies between `s` and `(D + 1) s`, for `D ≥ 1`. -/
theorem le_ceil_mul_and_ceil_mul_le {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s) :
    s ≤ ⌈D * s⌉₊ ∧ (⌈D * s⌉₊ : ℝ) ≤ (D + 1) * s :=
  ⟨(le_mul_of_one_le_left (by linarith) hD).trans (Nat.le_ceil _), by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ D * s)]⟩

/-- The Chernoff factor of a scale: for `0.498 ≤ l ≤ 1` and `s ≤ d`,
`e ^ (2 d) (1 - l + l / e) ^ (8 d) ≤ e ^ (-s / 2)`. -/
private theorem exp_two_mul_mul_pow_le {l s : ℝ} (hl : 0.498 ≤ l) (hl1 : l ≤ 1) {d : ℕ}
    (hsd : s ≤ d) :
    Real.exp (2 * d) * (1 - l + l / Real.exp 1) ^ (8 * d) ≤ Real.exp (-(s / 2)) := by
  have hc : 5 / 16 ≤ (1 - Real.exp (-1)) * l :=
    calc (5 / 16 : ℝ) ≤ (1 - 0.368) * 0.498 := by norm_num
      _ ≤ (1 - Real.exp (-1)) * l := by
          gcongr
          · linarith [Real.exp_neg_one_lt_d9]
          · linarith [Real.exp_neg_one_lt_d9]
  calc _ ≤ Real.exp (2 * d) * Real.exp (-((1 - Real.exp (-1)) * ((8 * d : ℕ) * l))) := by
        gcongr
        exact Real.one_sub_add_div_exp_one_pow_le hl1 _
    _ = Real.exp (2 * d - 8 * d * ((1 - Real.exp (-1)) * l)) := by
        rw [← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ Real.exp (-(s / 2)) := Real.exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 8 * d)])

/-- The likelihood-ratio factor of a scale: for the thinning `1 / (400 · 4 ^ j)` and
`d ≤ (D + 1) 16 ^ j`, `√((1 + 4 η ^ 2) ^ (8 d)) ≤ e ^ ((D + 1) / 10 ^ 4)`. -/
private theorem sqrt_one_add_four_mul_sq_pow_le {D : ℝ} {d j : ℕ}
    (hd : (d : ℝ) ≤ (D + 1) * 16 ^ j) :
    √((1 + 4 * (1 / (400 * 4 ^ j)) ^ 2) ^ (8 * d)) ≤ Real.exp ((D + 1) / 10 ^ 4) := by
  refine (Real.sqrt_one_add_pow_le (by positivity) (8 * d)).trans (Real.exp_le_exp.2 ?_)
  have h16 : (16 : ℝ) ^ j = 4 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  calc ((8 * d : ℕ) : ℝ) * (4 * (1 / (400 * (4 : ℝ) ^ j)) ^ 2) / 2
      = d * (16 * (1 / (400 * (4 : ℝ) ^ j)) ^ 2) := by
        push_cast
        ring
    _ ≤ (D + 1) * 16 ^ j * (16 * (1 / (400 * (4 : ℝ) ^ j)) ^ 2) := by gcongr
    _ = (D + 1) / 10 ^ 4 := by
        rw [h16]
        field_simp
        ring

/-- The exceptions of the explorations: `e ^ (-16 ^ j / 2) ≤ 1 / (2 b ^ 2)` for `j ≥ 2 b`, since
`4 b ^ 2 ≤ 4 ^ (2 b)`. -/
private theorem exp_neg_sixteen_pow_le {b j : ℕ} (hb : 1 ≤ b) (hj : 2 * b ≤ j) :
    Real.exp (-((16 : ℝ) ^ j / 2)) ≤ 1 / (2 * (b : ℝ) ^ 2) := by
  have h : 4 * b ^ 2 ≤ 16 ^ j :=
    calc 4 * b ^ 2 = (2 * b) ^ 2 := by ring
      _ ≤ (2 ^ (2 * b)) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 4 ^ (2 * b) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 16 ^ (2 * b) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h' : (4 : ℝ) * b ^ 2 ≤ 16 ^ j := by exact_mod_cast h
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.add_one_le_exp ((16 : ℝ) ^ j / 2)])

/-- Two scales that see a common mass are less than `log₁₆ (2 (D + 1) b ^ 4)` apart. -/
private theorem scale_gap {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 1 ≤ D) {j j' : ℕ} (hjj : j ≤ j')
    {z : ℝ} (h₁ : (16 : ℝ) ^ j' / (b : ℝ) ^ 4 ≤ z) (h₂ : z < 2 * ⌈D * 16 ^ j⌉₊) :
    ((j' - j : ℕ) : ℝ) < Real.logb 16 (2 * (D + 1) * (b : ℝ) ^ 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjj
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hs : (0 : ℝ) < 16 ^ j := by positivity
  have hd := (le_ceil_mul_and_ceil_mul_le hD (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 16 ^ j)).2
  have hz := (div_le_iff₀ (by positivity)).1 (h₁.trans (h₂.le.trans
    (mul_le_mul_of_nonneg_left hd zero_le_two)))
  have hz' := (div_lt_iff₀ (by positivity)).1 (h₁.trans_lt (h₂.trans_le
    (mul_le_mul_of_nonneg_left hd zero_le_two)))
  rw [Nat.add_sub_cancel_left, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),
    Real.rpow_natCast]
  refine lt_of_mul_lt_mul_left ?_ hs.le
  rw [← pow_add]
  linarith

/-- **Few scales see a given mass**: for every `z`, at most `log₁₆ (2 (D + 1) b ^ 4) + 1` scales
`16 ^ j` have `16 ^ j / b ^ 4 ≤ z < 2 ⌈D 16 ^ j⌉`. -/
theorem card_filter_scales_le (J : Finset ℕ) {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 1 ≤ D) (z : ℝ) :
    (#{j ∈ J | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤ z ∧ z < 2 * ⌈D * 16 ^ j⌉₊} : ℝ) ≤
      Real.logb 16 (2 * (D + 1) * (b : ℝ) ^ 4) + 1 := by
  set S := {j ∈ J | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤ z ∧ z < 2 * ⌈D * 16 ^ j⌉₊}
  rcases S.eq_empty_or_nonempty with h | h
  · have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
    have := Real.logb_nonneg (b := 16) (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2 * (D + 1)) (one_le_pow₀ hb1 (n := 4)))
    rw [h, card_empty, Nat.cast_zero]
    linarith
  · -- the least and the greatest scale of `S` are close
    have hle := S.min'_le _ (S.max'_mem h)
    have hgap := scale_gap hb hD hle (mem_filter.1 (S.max'_mem h)).2.1
      (mem_filter.1 (S.min'_mem h)).2.2
    have hcard : #S ≤ #(Icc (S.min' h) (S.max' h)) :=
      card_le_card fun j hj => mem_Icc.2 ⟨S.min'_le j hj, S.le_max' j hj⟩
    rw [Nat.card_Icc] at hcard
    have hcard' : (#S : ℝ) ≤ (S.max' h - S.min' h : ℕ) + 1 := by exact_mod_cast (by omega)
    linarith

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
  {w : V → ℝ} {ν : E → ℝ}

/-! ### Increments of the doubling potential -/

omit [DecidableEq E] in
/-- **An increment of the doubling count of a hyperedge**. Between
`x ≤ y`, the term `1[e open] ψ(Yₑ)` of the doubling potential of `s ≤ d` grows only if
`a ≤ Nₑ(x) < 2 d`, or `Nₑ(x) < a ≤ Nₑ(y)`, for any `a ≤ s`. -/
theorem doublingTerm_increment (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {s d a : ℝ} (hs : 0 < s)
    (hsd : s ≤ d) (has : a ≤ s) (e : E) {x y : E → Bool} (hxy : x ≤ y)
    (hlt : (if x e = true then (doublingCount s d (G.clusterMass w ν x (G.members e)) : ℝ)
      else 0) < if y e = true then (doublingCount s d (G.clusterMass w ν y (G.members e)) : ℝ)
      else 0) :
    (a ≤ G.atomMass w ν x (.inr e) ∧ G.atomMass w ν x (.inr e) < 2 * d) ∨
      (G.atomMass w ν x (.inr e) < a ∧ a ≤ G.atomMass w ν y (.inr e)) := by
  have hd : 0 < d := hs.trans_le hsd
  have hyt : y e = true := by
    by_contra hne
    have hyf : y e = false := by simpa using hne
    have hxf : x e = false := by
      have key : ∀ p q : Bool, p ≤ q → q = false → p = false := by decide
      exact key _ _ (hxy e) hyf
    simp [hxf, hyf] at hlt
  simp only [hyt, ↓reduceIte] at hlt
  have hpos : (0 : ℝ) < doublingCount s d (G.clusterMass w ν y (G.members e)) :=
    lt_of_le_of_lt (by split_ifs <;> positivity) hlt
  have hpos' : 0 < doublingCount s d (G.clusterMass w ν y (G.members e)) := by
    exact_mod_cast hpos
  have hYy : 0 ≤ G.clusterMass w ν y (G.members e) :=
    G.clusterMass_nonneg hw hν y _
  rw [doublingCount_def] at hpos'
  have hsY : s ≤ G.clusterMass w ν y (G.members e) := by
    have h2 := mul_le_of_logCount_pos one_lt_two (half_pos hs)
      (le_min hYy (by linarith)) hpos'
    have h3 := min_le_left (G.clusterMass w ν y (G.members e)) (2 * d)
    linarith
  have hay : a ≤ G.atomMass w ν y (.inr e) := by
    simp only [atomMass_inr, hyt, ↓reduceIte]
    linarith
  have hax : G.atomMass w ν x (.inr e) < 2 * d := by
    by_cases hxt : x e = true
    · simp only [atomMass_inr, hxt, ↓reduceIte]
      by_contra hge
      rw [not_lt] at hge
      have hYx := G.clusterMass_mono hw hν hxy (G.members e)
      have h1 : 2 * d ≤ G.clusterMass w ν x (G.members e) := hge
      have h2 : 2 * d ≤ G.clusterMass w ν y (G.members e) := h1.trans hYx
      simp only [hxt, ↓reduceIte] at hlt
      have heq : doublingCount s d (G.clusterMass w ν x (G.members e)) =
          doublingCount s d (G.clusterMass w ν y (G.members e)) := by
        rw [doublingCount_def, doublingCount_def, min_eq_right h1, min_eq_right h2]
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · simp only [atomMass_inr, hxt, Bool.false_eq_true, ↓reduceIte]
      linarith
  by_cases hax' : a ≤ G.atomMass w ν x (.inr e)
  · exact Or.inl ⟨hax', hax⟩
  · exact Or.inr ⟨not_le.1 hax', hay⟩

/-- **The doubling potential between two levels**, one scale: for `a ≤ s ≤ d` and levels
`0 ≤ l ≤ h < 1`,
`E_h Ψ - E_l Ψ ≤ ψ(2 d) ∑ₑ (P_l(a ≤ Nₑ < 2 d) + P_h(Nₑ ≥ a) - P_l(Nₑ ≥ a))`. -/
theorem bernExp_doubling_sub_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {s d a l h : ℝ}
    (hs : 0 < s) (hsd : s ≤ d) (has : a ≤ s) (hl : 0 ≤ l) (hlh : l ≤ h)
    (hh : h < 1) :
    bernExp (fun _ => h) (G.edgePotential w ν fun t => (doublingCount s d t : ℝ)) -
        bernExp (fun _ => l) (G.edgePotential w ν fun t => (doublingCount s d t : ℝ)) ≤
      doublingCount s d (2 * d) * ∑ e, (bernProb (fun _ => l)
          {ω | a ≤ G.atomMass w ν ω (.inr e) ∧ G.atomMass w ν ω (.inr e) < 2 * d} +
        (bernProb (fun _ => h) {ω | a ≤ G.atomMass w ν ω (.inr e)} -
          bernProb (fun _ => l) {ω | a ≤ G.atomMass w ν ω (.inr e)})) := by
  have hlow : IsLowerBias (fun _ : E => l) fun _ => h := .const hl hlh hh
  have hsum : ∀ q : E → ℝ, bernExp q (G.edgePotential w ν fun t => (doublingCount s d t : ℝ)) =
      ∑ e, bernExp q fun ω =>
        if ω e = true then (doublingCount s d (G.clusterMass w ν ω (G.members e)) : ℝ) else 0 :=
    fun q => bernExp_finset_sum q univ _
  rw [hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun e _ => bernExp_sub_le_of_increment hlow.isBias_left hlow.isBias_right
    (fun _ => hlh) ?_ ?_ ?_
  · intro x y _
    have h1 : (if y e = true then (doublingCount s d (G.clusterMass w ν y (G.members e)) : ℝ)
        else 0) ≤ doublingCount s d (2 * d) := by
      split_ifs
      · exact Nat.cast_le.2 (doublingCount_le hs (hs.le.trans hsd) (G.clusterMass_nonneg hw hν _ _))
      · exact Nat.cast_nonneg _
    have h0 : (0 : ℝ) ≤ if x e = true then
        (doublingCount s d (G.clusterMass w ν x (G.members e)) : ℝ) else 0 := by
      split_ifs <;> positivity
    linarith
  · exact fun x y hxy hx => le_trans hx (G.monotone_atomMass hw hν (.inr e) hxy)
  · intro x y hxy hlt
    rcases doublingTerm_increment hw hν hs hsd has e hxy hlt with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨not_le.2 h1.1, h1.2⟩

/-! ### The main scales -/

/-- The doubling potential of the scale `s = 16 ^ j` with the cut `d = ⌈D s⌉`, for terminal masses
`m` and unit hyperedge masses. -/
noncomputable abbrev mainDoubling (G : Network V E) (x y : V) (m : ℕ) (D : ℝ) (j : ℕ) :
    (E → Bool) → ℝ :=
  G.edgePotential (terminalMass x y m) 1 fun t => (doublingCount (16 ^ j) ⌈D * 16 ^ j⌉₊ t : ℝ)

/-- **The first event on a scale** `j ≥ 2` (`Network.bernProb_atomMass_mem_Ico_le` with `K = 8 d`,
`p = 1 / 2`): with `a > 0`, `d = ⌈D 16 ^ j⌉` and `l = scaleLow (1 / 2) j`, `P_l(a ≤ Nₑ < 2 d)` is at
most `e ^ (-16 ^ j / 2) + e ^ ((D + 1) / 10 ^ 4) √(P_{1/2}(a ≤ Nₑ < 2 d))`. -/
theorem bernProb_mainWindow_le {x y : V} {m j : ℕ} (hj : 2 ≤ j) {a D : ℝ} (ha : 0 < a)
    (hD : 1 ≤ D) (e : E) :
    bernProb (fun _ => scaleLow (1 / 2) j)
        {ω | a ≤ G.atomMass (terminalMass x y m) 1 ω (.inr e) ∧
          G.atomMass (terminalMass x y m) 1 ω (.inr e) < 2 * ⌈D * 16 ^ j⌉₊} ≤
      Real.exp (-((16 : ℝ) ^ j / 2)) + Real.exp ((D + 1) / 10 ^ 4) *
        √(bernProb (fun _ => 1 / 2)
          {ω | a ≤ G.atomMass (terminalMass x y m) 1 ω (.inr e) ∧
            G.atomMass (terminalMass x y m) 1 ω (.inr e) < 2 * ⌈D * 16 ^ j⌉₊}) := by
  obtain ⟨hsd, hd⟩ := le_ceil_mul_and_ceil_mul_le hD
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 16 ^ j)
  have hl := le_scaleLow (by norm_num : (0.4985 : ℝ) ≤ 1 / 2) hj
  have hl' := ((scaleLow_lt_scaleHigh (1 / 2) j).trans (scaleHigh_lt _ j)).le
  have h := G.bernProb_atomMass_mem_Ico_le (w := terminalMass x y (m : ℝ)) (ν := 1)
    (D := 2 * (⌈D * 16 ^ j⌉₊ : ℝ)) (l := scaleLow (1 / 2) j) (p := 1 / 2)
    (terminalMass_nonneg (Nat.cast_nonneg m)) (fun _ => le_rfl) ha (by linarith) hl' (by norm_num)
    (8 * ⌈D * 16 ^ j⌉₊) (.inr e)
  rw [show 1 + ((1 / 2 : ℝ) - scaleLow (1 / 2) j) ^ 2 / ((1 / 2 : ℝ) * (1 - 1 / 2)) =
    1 + 4 * (1 / (400 * 4 ^ j)) ^ 2 by rw [sub_scaleLow]; ring, Real.sqrt_mul (by positivity)] at h
  exact h.trans (add_le_add (exp_two_mul_mul_pow_le hl (hl'.trans (by norm_num)) hsd)
    (mul_le_mul_of_nonneg_right (sqrt_one_add_four_mul_sq_pow_le hd) (Real.sqrt_nonneg _)))

/-- **The second event on a scale** `j ≥ 2 b`: the size test `Nₑ ≥ 16 ^ j / b ^ 4` gains at most
`1 / (2 b ^ 2)` between the levels `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j`. -/
theorem bernProb_mainSize_sub_le {x y : V} {m b j : ℕ} (hb : 1 ≤ b) (hj : 2 * b ≤ j) (e : E) :
    bernProb (fun _ => scaleMid (1 / 2) j)
        {ω | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤ G.atomMass (terminalMass x y m) 1 ω (.inr e)} -
      bernProb (fun _ => scaleLow (1 / 2) j)
        {ω | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤ G.atomMass (terminalMass x y m) 1 ω (.inr e)} ≤
      1 / (2 * (b : ℝ) ^ 2) := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hl := le_scaleLow (by norm_num : (0.4985 : ℝ) ≤ 1 / 2) (by omega : 2 ≤ j)
  -- the threshold is a square `Y ^ 2` with `Y = 4 ^ j / b ^ 2 ≥ 1`
  have hbj : b ^ 2 ≤ 4 ^ j :=
    calc b ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY1 : (1 : ℝ) ≤ 4 ^ j / (b : ℝ) ^ 2 :=
    (one_le_div (by positivity)).2 (by exact_mod_cast hbj)
  have hY : (16 : ℝ) ^ j / (b : ℝ) ^ 4 = (4 ^ j / (b : ℝ) ^ 2) ^ 2 := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm j, pow_mul]
    norm_num
  have hroot : √((16 : ℝ) ^ j / (b : ℝ) ^ 4 + 1) ≤ 2 * (4 ^ j / (b : ℝ) ^ 2) := by
    rw [hY]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  refine (G.bernProb_atomMass_sub_le_of_three_eighths_le (w := terminalMass x y m) (ν := 1)
    (terminalMass_nonneg (Nat.cast_nonneg m)) (fun _ => le_rfl) (by linarith)
    (scaleLow_lt_scaleMid _ j).le (scaleMid_lt _ j).le (by positivity) (.inr e)).trans ?_
  rw [scaleMid_sub_scaleLow]
  calc _ ≤ 4 * (2 * (4 ^ j / (b : ℝ) ^ 2)) * (3 / (3200 * 4 ^ j)) := by gcongr
    _ = 3 / 200 * (1 / (2 * (b : ℝ) ^ 2)) := by
        field_simp
        norm_num
    _ ≤ 1 / (2 * (b : ℝ) ^ 2) := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- **Cauchy–Schwarz over the scales**: for each hyperedge and each finite set `J` of scales,
`∑_j √(P_{1/2}(16 ^ j / b ^ 4 ≤ Nₑ < 2 ⌈D 16 ^ j⌉)) ≤ √(#J (log₁₆ (2 (D + 1) b ^ 4) + 1))`. -/
theorem sum_sqrt_bernProb_mainWindow_le {x y : V} {m : ℕ} (J : Finset ℕ) {b : ℕ} (hb : 1 ≤ b)
    {D : ℝ} (hD : 1 ≤ D) (e : E) :
    ∑ j ∈ J, √(bernProb (fun _ => 1 / 2)
        {ω | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤ G.atomMass (terminalMass x y m) 1 ω (.inr e) ∧
          G.atomMass (terminalMass x y m) 1 ω (.inr e) < 2 * ⌈D * 16 ^ j⌉₊}) ≤
      √(#J * (Real.logb 16 (2 * (D + 1) * (b : ℝ) ^ 4) + 1)) := by
  have hp : IsBias (fun _ : E => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  refine Real.sum_sqrt_le_sqrt_card_mul (fun j _ => bernProb_nonneg hp _) ?_
  simp only [bernProb_def]
  rw [← bernExp_finset_sum]
  refine (bernExp_mono hp fun ω => ?_).trans_eq (bernExp_const _ _)
  simpa only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, Set.mem_ofPred_eq] using
    card_filter_scales_le J hb hD (G.atomMass (terminalMass x y m) 1 ω (.inr e))

/-- One scale of the doubling potential: the increment between the two levels is at most
`log₂ (4 (D + 1))` times a sum over the hyperedges. -/
private theorem mainDoubling_sub_le {x y : V} {m b j : ℕ} (hb : 1 ≤ b) (hj : 2 * b ≤ j)
    {D : ℝ} (hD : 1 ≤ D) :
    bernExp (fun _ => scaleMid (1 / 2) j) (G.mainDoubling x y m D j) -
      bernExp (fun _ => scaleLow (1 / 2) j) (G.mainDoubling x y m D j) ≤
    Real.logb 2 (4 * (D + 1)) * ∑ e : E, (Real.exp ((D + 1) / 10 ^ 4) *
      √(bernProb (fun _ => 1 / 2) {ω | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤
        G.atomMass (terminalMass x y m) 1 ω (.inr e) ∧
        G.atomMass (terminalMass x y m) 1 ω (.inr e) < 2 * ⌈D * 16 ^ j⌉₊}) + 1 / (b : ℝ) ^ 2) := by
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
  have hs : (0 : ℝ) < 16 ^ j := by positivity
  obtain ⟨hsd, hd⟩ := le_ceil_mul_and_ceil_mul_le hD
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 16 ^ j)
  refine (bernExp_doubling_sub_le (w := terminalMass x y m) (ν := 1)
    (terminalMass_nonneg (Nat.cast_nonneg m)) (fun _ => zero_le_one) hs hsd
    (div_le_self hs.le (one_le_pow₀ hb1 : 1 ≤ (b : ℝ) ^ 4)) (scaleLow_half_nonneg j)
    (scaleLow_lt_scaleMid _ j).le ((scaleMid_lt _ j).trans (by norm_num))).trans
      ((mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (doublingCount_two_mul_le hs hsd hd) (by positivity)))
  have h1 := bernProb_mainWindow_le (G := G) (x := x) (y := y) (m := m) (by omega : 2 ≤ j)
    (by positivity : (0 : ℝ) < 16 ^ j / (b : ℝ) ^ 4) hD e
  have h2 := bernProb_mainSize_sub_le (G := G) (x := x) (y := y) (m := m) hb hj e
  have h3 := exp_neg_sixteen_pow_le hb hj
  have h4 : 1 / (2 * (b : ℝ) ^ 2) + 1 / (2 * (b : ℝ) ^ 2) = 1 / (b : ℝ) ^ 2 := by ring
  linarith

/-- **The doubling potentials over the main scales**: with terminal masses `m` and unit hyperedge
masses, at most `m` hyperedges, a cut `D ≥ 1` and a number `b ≥ 1`, the increments between the
levels `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j` over `2 b ≤ j < 7 b` add up to at most `5 b m`
times the second part of `cutDensity`. -/
theorem sum_bernExp_doubling_sub_le {x y : V} {m b : ℕ} (hE : Fintype.card E ≤ m) (hb : 1 ≤ b)
    {D : ℝ} (hD : 1 ≤ D) :
    ∑ j ∈ Ico (2 * b) (7 * b), (bernExp (fun _ => scaleMid (1 / 2) j) (G.mainDoubling x y m D j) -
        bernExp (fun _ => scaleLow (1 / 2) j) (G.mainDoubling x y m D j)) ≤
      5 * b * m * (Real.logb 2 (4 * (D + 1)) * (Real.exp ((D + 1) / 10 ^ 4) *
        √((Real.logb 16 (2 * (D + 1) * (b : ℝ) ^ 4) + 1) / (5 * b)) + 1 / (b : ℝ) ^ 2)) := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hL : 0 ≤ Real.logb 2 (4 * (D + 1)) := Real.logb_nonneg one_lt_two (by linarith)
  -- Cauchy–Schwarz at one hyperedge, with `√(5 b c) = 5 b √(c / (5 b))`
  have hroot : ∀ c, √(5 * b * c) = 5 * b * √(c / (5 * b)) := fun c => by
    rw [show 5 * b * c = (5 * (b : ℝ)) ^ 2 * (c / (5 * b)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hper : ∀ e : E, ∑ j ∈ Ico (2 * b) (7 * b), (Real.exp ((D + 1) / 10 ^ 4) *
      √(bernProb (fun _ => 1 / 2) {ω | (16 : ℝ) ^ j / (b : ℝ) ^ 4 ≤
        G.atomMass (terminalMass x y m) 1 ω (.inr e) ∧
        G.atomMass (terminalMass x y m) 1 ω (.inr e) < 2 * ⌈D * 16 ^ j⌉₊}) + 1 / (b : ℝ) ^ 2) ≤
      5 * b * (Real.exp ((D + 1) / 10 ^ 4) * √((Real.logb 16 (2 * (D + 1) * (b : ℝ) ^ 4) + 1) /
        (5 * b)) + 1 / (b : ℝ) ^ 2) := fun e => by
    have h := mul_le_mul_of_nonneg_left (sum_sqrt_bernProb_mainWindow_le (G := G) (x := x)
      (y := y) (m := m) (Ico (2 * b) (7 * b)) hb hD e) (Real.exp_pos ((D + 1) / 10 ^ 4)).le
    rw [card_Ico_two_seven, Nat.cast_mul, Nat.cast_ofNat, hroot] at h
    rw [sum_add_distrib, ← mul_sum, sum_const, card_Ico_two_seven, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith
  refine (sum_le_sum fun j hj => mainDoubling_sub_le hb (mem_Ico.1 hj).1 hD).trans ?_
  rw [← mul_sum, sum_comm, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun e _ => hper e).trans ?_) hL
  rw [sum_const, card_univ, nsmul_eq_mul, mul_right_comm (5 * (b : ℝ)), mul_comm _ (m : ℝ)]
  gcongr

end Network

end Percolation
