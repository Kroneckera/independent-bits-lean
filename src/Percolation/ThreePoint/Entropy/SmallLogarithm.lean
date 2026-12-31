/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Entropy.SmallLogarithmStep
public import Percolation.ThreePoint.Isolation.Basic
public import Percolation.ThreePoint.ReverseHarris.Basic

/-!
# An entropy bound with a smaller logarithm

Outline: `GUIDE.md` §7.6. Source: *Monotone Functions of Independent Bits*, the section on a smaller
logarithm.

Let `a`, `b`, `c` be vertices of a finite bond network. Write `p = P(a ∼ b)`, `v` for the covariance
of the events `a ∼ b` and `a ∼ c`, `δ = P(b ∼ c, a ≁ b)`, and `x = P(a ∼ c, a ≁ b)`. The entropy
bound of `ThreePoint/Entropy/Basic` compares `δ` with the probability of `b ∼ c` without the help
of `a`. Here the logarithm is smaller:

* `Network.bernCov_conn_le_eight_mul_log`: `v ≤ 8 δ log (8 (x + δ) / δ)`;
* `Network.bernCov_conn_le_eight_mul_log_mul`: `v ≤ 8 δ log (24 (1 - p) P(b ∼ c) / δ)`, where
  `(1 - p) P(b ∼ c)` would be the defect if `a ≁ b` and `b ∼ c` were independent.

Both follow from a lower bound for the probability that `c` is isolated, if the defect is small
(`Network.smallLogBound_le_isolationProb`): induction over the edges at `c`, with the scalar step
`smallLogBound_step`, the losses along an edge (`Network.isolation_loss`), the reverse Harris
inequality, and `v = 0` for `δ = 0`. A large defect needs no logarithm, by the reverse Harris
inequality. For the second bound with `p < 1 / 2` the bound with the deleted root is enough.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} {p : E → ℝ}

/-- The reverse Harris inequality with the root `2`, in the masses of the law: with
`κ = o - u (o + z)`, where `o`, `x₀`, `x₁`, `z` are the masses of `⊥` and of the partitions with
one terminal alone, and `u = o + x₀ + x₁`, it says `κ ≤ (x₀ + x₁) / 2`. -/
private theorem kappa_le_half (hG : G.IsBond) (hp : IsBias p) (t : Fin 3 → V) :
    let μ := G.termLaw t p
    μ ⊥ - (μ ⊥ + μ (alone 0) + μ (alone 1)) * (μ ⊥ + μ (alone 2)) ≤
      (μ (alone 1) + μ (alone 0)) / 2 := by
  classical
  intro μ
  have hsum : ∑ π, μ π = 1 := G.sum_termLaw_eq_one t p
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hsum
  have h := G.reverseHarris hG hp (t 2) (t 0) (t 1)
  have h1 : bernProb p {ω | G.conn ω (t 2) (t 0) ∨ G.conn ω (t 2) (t 1)} =
      μ ⊤ + (μ (alone 0) + μ (alone 1)) := by
    refine (lawProb_termLaw G t p {π | π 2 0 ∨ π 2 1}).symm.trans ?_
    rw [lawProb, sum_setoid_fin_three, Fin.sum_univ_three]
    simp [alone_rel, Setoid.top_def, μ]
  have h2 : bernProb p {ω | ¬G.conn ω (t 0) (t 1)} = μ ⊥ + (μ (alone 0) + μ (alone 1)) := by
    refine (lawProb_termLaw G t p {π | ¬π 0 1}).symm.trans ?_
    rw [lawProb, sum_setoid_fin_three, Fin.sum_univ_three]
    simp [alone_rel, Setoid.top_def, μ]
  have h3 : bernProb p {ω | (G.conn ω (t 2) (t 0) ∨ G.conn ω (t 2) (t 1)) ∧
      ¬G.conn ω (t 0) (t 1)} = μ (alone 0) + μ (alone 1) := by
    refine (lawProb_termLaw G t p {π | (π 2 0 ∨ π 2 1) ∧ ¬π 0 1}).symm.trans ?_
    rw [lawProb, sum_setoid_fin_three, Fin.sum_univ_three]
    simp [alone_rel, Setoid.top_def, μ]
  rw [h1, h2, h3] at h
  rw [show μ ⊥ + μ (alone 2) = 1 - (μ ⊤ + (μ (alone 0) + μ (alone 1))) by linarith]
  linarith

/-- A bond network without a defect has `κ ≤ 0`: the covariance vanishes with the defect. -/
private theorem kappa_nonpos_of_alone_eq_zero (hG : G.IsBond) (hp : IsBias p) (t : Fin 3 → V)
    (h0 : G.termLaw t p (alone 0) = 0) :
    let μ := G.termLaw t p
    μ ⊥ - (μ ⊥ + μ (alone 0) + μ (alone 1)) * (μ ⊥ + μ (alone 2)) ≤ 0 := by
  classical
  intro μ
  have hsum : ∑ π, μ π = 1 := G.sum_termLaw_eq_one t p
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hsum
  have hv := (G.bernCov_conn_le_four_mul_log hp hG (t 0) (t 1) (t 2)).2
  rw [← termLaw_alone G t p (by decide) (by decide) (by decide), h0, mul_zero, zero_mul,
    ← rootCov_termLaw G t p (by decide) (by decide) (by decide),
    rootCov_fin_three _ (by decide) (by decide) (by decide)] at hv
  change μ ⊤ - (μ ⊤ + μ (alone 2)) * (μ ⊤ + μ (alone 1)) ≤ 0 at hv
  change μ (alone 0) = 0 at h0
  rw [h0] at hsum ⊢
  have e1 : μ ⊥ + 0 + μ (alone 1) = 1 - (μ ⊤ + μ (alone 2)) := by linarith
  have e2 : μ ⊥ + μ (alone 2) = 1 - (μ ⊤ + μ (alone 1)) := by linarith
  rw [e1, e2]
  linarith

/-- **The isolation bound for a small defect.** Let `o` be the probability that the three
terminals are separated and `I₀`, `I₁`, `I₂` the probabilities that a terminal is isolated. If the
defect `δ = I₀ - o` is positive, `15 δ ≤ o`, and `29 δ ≤ I₁ - o`, then
`smallLogBound o I₀ I₁ ≤ I₂`. Induction over the edges at the terminal `2`. -/
theorem smallLogBound_le_isolationProb (hG : G.IsBond) (hp : IsBias p) (t : Fin 3 → V) :
    0 < G.isolationProb t p univ 0 - G.separationProb t p univ →
    15 * (G.isolationProb t p univ 0 - G.separationProb t p univ) ≤ G.separationProb t p univ →
    29 * (G.isolationProb t p univ 0 - G.separationProb t p univ) ≤
      G.isolationProb t p univ 1 - G.separationProb t p univ →
    smallLogBound (G.separationProb t p univ) (G.isolationProb t p univ 0)
      (G.isolationProb t p univ 1) ≤ G.isolationProb t p univ 2 := by
  classical
  have := Fintype.ofFinite V
  have hiso : ∀ (G : Network V E) (t : Fin 3 → V) (p : E → ℝ) (i : Fin 3),
      G.isolationProb t p univ i = G.termLaw t p ⊥ + G.termLaw t p (alone i) := fun G t p i => by
    rw [← isolProb_termLaw_eq, isolProb_fin_three]
  refine IsBond.induction_at (2 : Fin 3) (P := fun G t =>
    0 < G.isolationProb t p univ 0 - G.separationProb t p univ →
    15 * (G.isolationProb t p univ 0 - G.separationProb t p univ) ≤ G.separationProb t p univ →
    29 * (G.isolationProb t p univ 0 - G.separationProb t p univ) ≤
      G.isolationProb t p univ 1 - G.separationProb t p univ →
    smallLogBound (G.separationProb t p univ) (G.isolationProb t p univ 0)
      (G.isolationProb t p univ 1) ≤ G.isolationProb t p univ 2) ?_ ?_ hG t
  · -- no edge at the terminal `2`: there is no defect
    intro G t hG hx hδ h15 _
    have hO : 0 < G.separationProb t p univ := by linarith
    have hne : ∀ j : Fin 3, j ≠ 2 → t j ≠ t 2 := fun j hj h => hO.ne'
      (G.separationProb_eq_zero_of_eq t (mem_univ j) (mem_univ 2) hj h)
    have hu : (univ : Finset (Fin 3)) = insert 2 {0, 1} := by decide
    obtain ⟨h1, -, h3⟩ := G.isolationProb_insert_of_forall_members t (S := {0, 1}) (i := 2)
      (p := p) (by decide) hx (fun j hj => hne j (by rintro rfl; revert hj; decide))
    have h4 := h3 0 (by decide)
    rw [hu, h1, h4, G.isolationProb_pair t (by decide), sub_self] at hδ
    exact (lt_irrefl _ hδ).elim
  · intro G t e w hG hw he h₀ h₁
    have hu : (univ : Finset (Fin 3)) = insert 2 {0, 1} := by decide
    obtain ⟨d, hd, hds⟩ := (G.erase e).isolation_loss t hp (S := {0, 1}) (i := 2) (by decide) w
    rw [← hu] at hd hds
    rw [sum_pair (by decide)] at hds
    -- the probabilities along the edge
    have hsepU : ∀ q : ℝ, G.termLaw t (Function.update p e q) ⊥ =
        (1 - q) * (G.erase e).separationProb t p univ +
          q * ((G.erase e).map (contractTo (t 2) w)).separationProb (contractTo (t 2) w ∘ t) p
            univ := fun q => by
      rw [G.termLaw_update t p he q ⊥, termLaw_bot, termLaw_bot]
    have hisoU : ∀ (q : ℝ) (i : Fin 3), G.termLaw t (Function.update p e q) ⊥ +
        G.termLaw t (Function.update p e q) (alone i) =
        (1 - q) * (G.erase e).isolationProb t p univ i +
          q * ((G.erase e).map (contractTo (t 2) w)).isolationProb (contractTo (t 2) w ∘ t) p
            univ i := fun q i => by
      rw [G.termLaw_update t p he q ⊥, G.termLaw_update t p he q (alone i), hiso, hiso]
      ring
    rw [G.separationProb_eq_erase_add_contract t p he,
      G.isolationProb_eq_erase_add_contract t p he, G.isolationProb_eq_erase_add_contract t p he,
      G.isolationProb_eq_erase_add_contract t p he]
    refine smallLogBound_step (hp e).1 (hp e).2 (separationProb_nonneg _ _ hp _)
      ((G.erase e).separationProb_map_contractTo_le t hp _ _ _)
      (separationProb_le_isolationProb _ _ hp (mem_univ _))
      (separationProb_le_isolationProb _ _ hp (mem_univ _))
      ((G.erase e).isolationProb_map_contractTo_le t hp _ _ _ _)
      (separationProb_le_isolationProb _ _ hp (mem_univ _))
      (separationProb_le_isolationProb _ _ hp (mem_univ _))
      ((G.erase e).isolationProb_map_contractTo_le t hp _ _ _ _)
      (isolationProb_nonneg _ _ hp _ _) (isolationProb_nonneg _ _ hp _ _)
      (hd 0 (by decide)) (hd 1 (by decide)) hds rfl rfl rfl rfl ?_ ?_ h₀ h₁
    · intro q hq
      have h := kappa_le_half hG (hp.update e ⟨hq.1, hq.2⟩) t
      dsimp only at h ⊢
      rw [← hsepU, ← hisoU, ← hisoU, ← hisoU]
      linarith
    · intro q hq h0
      rw [← hsepU, ← hisoU] at h0
      have h := kappa_nonpos_of_alone_eq_zero hG (hp.update e ⟨hq.1, hq.2⟩) t (by linarith)
      rw [← hsepU, ← hisoU, ← hisoU, ← hisoU]
      linarith

/-- **Entropy bound with a small logarithm.** In a bond network let `v` be the covariance of
`a ∼ b` and `a ∼ c`, let `δ = P(b ∼ c, a ≁ b)` and `x = P(a ∼ c, a ≁ b)`. Then
`v ≤ 8 δ log (8 (x + δ) / δ)`; for `δ = 0` this says `v ≤ 0`. -/
theorem bernCov_conn_le_eight_mul_log (hG : G.IsBond) (hp : IsBias p) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      8 * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        Real.log (8 * (bernProb p {ω | G.conn ω a c ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) /
            bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  let t : Fin 3 → V := ![a, b, c]
  let μ := G.termLaw t p
  have hμ : ∀ π, 0 ≤ μ π := fun π => bernProb_nonneg hp _
  have hsum : ∑ π, μ π = 1 := G.sum_termLaw_eq_one t p
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hsum
  have eδ : bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} = μ (alone 0) :=
    (termLaw_alone G t p (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)).symm
  have ex : bernProb p {ω | G.conn ω a c ∧ ¬G.conn ω a b} = μ (alone 1) := by
    refine Eq.trans ?_
      (termLaw_alone G t p (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)).symm
    simp only [(G.conn _).comm' (x := t 1)]
    rfl
  have ev : bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      μ ⊤ - (μ ⊤ + μ (alone 2)) * (μ ⊤ + μ (alone 1)) := by
    rw [← rootCov_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    exact (rootCov_termLaw G t p (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide)).symm
  have hhalf := kappa_le_half hG hp t
  have hzero := kappa_nonpos_of_alone_eq_zero hG hp t
  have hbound := smallLogBound_le_isolationProb hG hp t
  simp only [← isolProb_termLaw_eq, ← termLaw_bot, isolProb_fin_three] at hbound
  rw [eδ, ex, ev]
  change μ ⊥ - (μ ⊥ + μ (alone 0) + μ (alone 1)) * (μ ⊥ + μ (alone 2)) ≤
    (μ (alone 1) + μ (alone 0)) / 2 at hhalf
  change μ (alone 0) = 0 →
    μ ⊥ - (μ ⊥ + μ (alone 0) + μ (alone 1)) * (μ ⊥ + μ (alone 2)) ≤ 0 at hzero
  have h0 := hμ ⊥
  have h1 := hμ ⊤
  have h2 := hμ (alone 1)
  have h3 := hμ (alone 2)
  have h4 : 0 ≤ μ (alone 0) := hμ (alone 0)
  change 0 < μ ⊥ + μ (alone 0) - μ ⊥ → 15 * (μ ⊥ + μ (alone 0) - μ ⊥) ≤ μ ⊥ →
    29 * (μ ⊥ + μ (alone 0) - μ ⊥) ≤ μ ⊥ + μ (alone 1) - μ ⊥ →
      smallLogBound (μ ⊥) (μ ⊥ + μ (alone 0)) (μ ⊥ + μ (alone 1)) ≤ μ ⊥ + μ (alone 2) at hbound
  generalize μ ⊥ = o at *
  generalize μ ⊤ = w at *
  generalize μ (alone 0) = δ at *
  generalize μ (alone 1) = x at *
  generalize μ (alone 2) = z at *
  -- the covariance is `p δ + κ`
  have hv : w - (w + z) * (w + x) = (w + z) * δ + (o - (o + δ + x) * (o + z)) := by
    have e1 : o + δ + x = 1 - (w + z) := by linarith
    have e2 : o + z = 1 - (w + x) - δ := by linarith
    have e3 : o = 1 - w - δ - x - z := by linarith
    rw [e1, e2, e3]
    ring
  have hp1 : (w + z) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) h4
  rw [hv]
  rcases h4.eq_or_lt with hδ | hδ
  · have := hzero hδ.symm
    rw [← hδ] at this ⊢
    simpa using this
  have hlog8 : (2 : ℝ) ≤ Real.log 8 := by
    rw [Real.le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rcases le_or_gt (o - (o + δ + x) * (o + z)) (15 * δ) with hκ | hκ
  · -- the defect is not small
    have h5 : Real.log 8 ≤ Real.log (8 * (x + δ) / δ) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hδ]
      linarith
    have := mul_le_mul_of_nonneg_left (hlog8.trans h5) (by linarith : 0 ≤ 8 * δ)
    linarith
  · have h5 : 0 ≤ (o + δ + x) * (o + z) := by positivity
    have h6 : 29 * δ ≤ x := by linarith
    have hx : 0 < x := by linarith
    have hb := le_mul_log_of_smallLogBound_le (o := o) (a := o + δ) (b := o + x) (by linarith)
      (by linarith) (by linarith) (by linarith : 0 ≤ o + z)
      (hbound (by linarith) (by linarith) (by linarith))
    simp only [add_sub_cancel_left] at hb
    rw [show o + δ + (o + x) - o = o + δ + x by ring] at hb
    have h7 : 1 / 8 + Real.log (16 * x / (15 * δ)) ≤ Real.log (8 * (x + δ) / δ) := by
      have h8 : (1 : ℝ) ≤ Real.log (15 / 2) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      calc 1 / 8 + Real.log (16 * x / (15 * δ))
          ≤ Real.log (15 / 2) + Real.log (16 * x / (15 * δ)) := by linarith
        _ = Real.log (8 * x / δ) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]
            congr 1
            field_simp
            ring
        _ ≤ Real.log (8 * (x + δ) / δ) :=
            Real.log_le_log (by positivity) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 8 * δ)
    linarith

/-- **Entropy bound with the small logarithm of `(1 - p) P(b ∼ c) / δ`.** In a bond network let `v`
be the covariance of `a ∼ b` and `a ∼ c`, let `δ = P(b ∼ c, a ≁ b)` and `p = P(a ∼ b)`. Then
`v ≤ 8 δ log (24 (1 - p) P(b ∼ c) / δ)`. By Harris' inequality `δ ≤ (1 - p) P(b ∼ c)`. -/
theorem bernCov_conn_le_eight_mul_log_mul (hG : G.IsBond) (hp : IsBias p) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      8 * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        Real.log (24 * (1 - bernProb p {ω | G.conn ω a b}) * bernProb p {ω | G.conn ω b c} /
          bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  have hfirst := bernCov_conn_le_eight_mul_log hG hp a b c
  have hroot := G.bernCov_conn_le_four_mul_log hp hG a b c
  have hharris := G.bernCov_conn_nonneg hp a b b c
  have hdel : bernProb p {ω | G.conn (G.avoid {a} ω) b c} ≤ bernProb p {ω | G.conn ω b c} :=
    bernProb_mono hp fun ω h => G.conn_mono (G.avoid_le _ _) h
  -- the events in terms of `w = P(a ∼ b ∼ c)`
  have hbc := bernProb_inter_add_bernProb_diff p {ω | G.conn ω b c} {ω | G.conn ω a b}
  have hac := bernProb_inter_add_bernProb_diff p {ω | G.conn ω a c} {ω | G.conn ω a b}
  have hset : {ω | G.conn ω a c} ∩ {ω | G.conn ω a b} =
      {ω | G.conn ω b c} ∩ {ω | G.conn ω a b} := by
    ext ω
    exact ⟨fun h => ⟨(G.conn ω).trans' ((G.conn ω).symm' h.2) h.1, h.2⟩,
      fun h => ⟨(G.conn ω).trans' h.2 h.1, h.2⟩⟩
  have hd1 : {ω | G.conn ω b c} \ {ω | G.conn ω a b} =
      {ω | G.conn ω b c ∧ ¬G.conn ω a b} := rfl
  have hd2 : {ω | G.conn ω a c} \ {ω | G.conn ω a b} =
      {ω | G.conn ω a c ∧ ¬G.conn ω a b} := rfl
  rw [hd1] at hbc
  rw [hset, hd2] at hac
  have ht0 := bernProb_nonneg hp {ω | G.conn (G.avoid {a} ω) b c}
  have hδ0 := bernProb_nonneg hp {ω | G.conn ω b c ∧ ¬G.conn ω a b}
  have hx0 := bernProb_nonneg hp {ω | G.conn ω a c ∧ ¬G.conn ω a b}
  have hw0 := bernProb_nonneg hp ({ω | G.conn ω b c} ∩ {ω | G.conn ω a b})
  have hp0 := bernProb_nonneg hp {ω | G.conn ω a b}
  have hp1 := bernProb_le_one hp {ω | G.conn ω a b}
  rw [bernCov_indicator_one, Set.inter_comm, hset] at hroot hfirst ⊢
  rw [bernCov_indicator_one, Set.inter_comm] at hharris
  rw [← hac] at hroot hfirst ⊢
  rw [← hbc] at hharris hdel ⊢
  generalize bernProb p {ω | G.conn (G.avoid {a} ω) b c} = t at *
  generalize bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} = δ at *
  generalize bernProb p {ω | G.conn ω a c ∧ ¬G.conn ω a b} = x at *
  generalize bernProb p ({ω | G.conn ω b c} ∩ {ω | G.conn ω a b}) = w at *
  generalize bernProb p {ω | G.conn ω a b} = q at *
  rcases hδ0.eq_or_lt with hδ | hδ
  · rw [← hδ] at hfirst ⊢
    simpa using hfirst
  have hR : δ ≤ (1 - q) * (w + δ) := by linarith
  rcases le_or_gt (1 / 2) q with h | h
  · refine hfirst.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
      (by linarith))
    refine div_le_div_of_nonneg_right ?_ hδ.le
    have h1 : x ≤ 2 * ((1 - q) * w) := by nlinarith [hroot.1]
    have h2 : 0 ≤ (1 - q) * δ := mul_nonneg (by linarith) hδ.le
    linarith
  · refine hroot.2.trans ?_
    have h1 : 1 ≤ 24 * (1 - q) * (w + δ) / δ := by
      rw [one_le_div hδ]
      linarith
    have h2 : t / δ ≤ 24 * (1 - q) * (w + δ) / δ := by
      refine div_le_div_of_nonneg_right (hdel.trans ?_) hδ.le
      nlinarith
    have h3 : Real.log (t / δ) ≤ Real.log (24 * (1 - q) * (w + δ) / δ) := by
      rcases ht0.eq_or_lt with ht | ht
      · rw [← ht, zero_div, Real.log_zero]
        exact Real.log_nonneg h1
      · exact Real.log_le_log (div_pos ht hδ) h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 4 * δ)
    have h5 := mul_nonneg (by linarith : 0 ≤ 4 * δ) (Real.log_nonneg h1)
    linarith

end Network

end Percolation

