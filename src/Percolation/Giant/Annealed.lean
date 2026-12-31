/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Merger.Poincare

/-!
# The annealed four-point inequality

Outline: `GUIDE.md` §8.

Give each ordered pair of vertices a real weight. A merger adds to the weight of connected
pairs exactly the weights of the pairs straddling the two merged classes, in either order.
Squaring this increment and summing over mergers gives the two crossing events in the
four-point inequality. The comparison therefore holds for signed matrices, without a
symmetry or normalization hypothesis. One edge shows that the exponent one is optimal.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {V E : Type*}

/-! ### The two orientations of a class pair -/

open Classical in
/-- A disconnected ordered pair gains a connection at just one merger. For a connected
pair the corresponding diagonal is excluded from `classPairs`. -/
private theorem conn_increment [Finite V] (π : Setoid V) {P : Sym2 (Quotient π)}
    (hP : P ∈ π.classPairs) (a b : V) :
    (if π.mergePair P a b then (1 : ℝ) else 0) - (if π a b then 1 else 0) =
      if P = s(⟦a⟧, ⟦b⟧) then 1 else 0 := by
  by_cases hab : π a b
  · have hne : P ≠ s(⟦a⟧, ⟦b⟧) := by
      rintro rfl
      exact Setoid.mk_mem_classPairs.mp hP (Quotient.sound hab)
    rw [ite_eq_left (π.le_mergePair P hab), ite_eq_left hab, ite_eq_right hne, sub_self]
  · have hne : (⟦a⟧ : Quotient π) ≠ ⟦b⟧ := mt Quotient.exact hab
    simp only [π.mergePair_apply, hab, false_or, Sym2.mem_and_mem_iff hne, ite_false, sub_zero]

open Classical in
/-- Two ordered pairs select the same off-diagonal class pair in exactly two mutually
exclusive ways: their orientations agree or are reversed. -/
private theorem sum_classPairs_indicator_mul [Finite V] (π : Setoid V) (a b c d : V) :
    ∑ P ∈ π.classPairs, (if P = s(⟦a⟧, ⟦b⟧) then (1 : ℝ) else 0) *
        (if P = s(⟦c⟧, ⟦d⟧) then 1 else 0) =
      (if π a c ∧ π b d ∧ ¬π a b then 1 else 0) +
        (if π a d ∧ π b c ∧ ¬π a b then 1 else 0) := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Setoid.mk_mem_classPairs, ne_eq,
    Sym2.eq_iff, Quotient.eq]
  by_cases hab : π a b
  · simp [hab]
  by_cases h : π a c ∧ π b d
  · have hbc : ¬π b c := fun h' => hab (π.trans' h.1 (π.symm' h'))
    simp [hab, h, hbc]
  · simp [hab, h]

section Matrix

variable [Fintype V]

open Classical in
/-- The weight of the ordered pairs in the same class. -/
private noncomputable def connectedWeight (m : V → V → ℝ) (π : Setoid V) : ℝ :=
  ∑ x : V × V, m x.1 x.2 * (if π x.1 x.2 then 1 else 0)

open Classical in
/-- The product weight of two ordered pairs straddling the same two distinct classes. -/
private noncomputable def crossingWeight (m : V → V → ℝ) (π : Setoid V) : ℝ :=
  ∑ x : V × V, ∑ y : V × V, m x.1 x.2 * m y.1 y.2 *
    ((if π x.1 y.1 ∧ π x.2 y.2 ∧ ¬π x.1 x.2 then 1 else 0) +
      (if π x.1 y.2 ∧ π x.2 y.1 ∧ ¬π x.1 x.2 then 1 else 0))

/-- The crossing form is exactly the merger energy, before averaging over the network. -/
private theorem sum_sq_connectedWeight_mergePair (m : V → V → ℝ) (π : Setoid V) :
    ∑ P ∈ π.classPairs, (connectedWeight m (π.mergePair P) - connectedWeight m π) ^ 2 =
      crossingWeight m π := by
  simp only [connectedWeight, crossingWeight, ← sum_sub_distrib, ← mul_sub, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_classPairs_indicator_mul, mul_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [conn_increment π hP, conn_increment π hP, mul_mul_mul_comm]

/-! ### Averaging over open clusters -/

variable [Fintype E] [DecidableEq E]

private theorem bernCov_connectedWeight (G : Network V E) (p : E → ℝ) (m : V → V → ℝ) :
    bernCov p (fun ω => connectedWeight m (G.conn ω)) (fun ω => connectedWeight m (G.conn ω)) =
      ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
        (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
          bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d}) := by
  unfold connectedWeight
  rw [bernCov_sum_mul_self]
  simp only [Fintype.sum_prod_type, bernCov, ite_mul, one_mul, zero_mul, ← ite_and,
    bernExp_ite_one]

private theorem bernExp_crossingWeight (G : Network V E) (p : E → ℝ) (m : V → V → ℝ) :
    bernExp p (fun ω => crossingWeight m (G.conn ω)) =
      ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
        (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b}) := by
  simp only [crossingWeight, Fintype.sum_prod_type, bernExp_finset_sum, bernExp_const_mul,
    bernExp_add, bernExp_ite_one]

/-- The annealed four-point inequality as a quadratic form on arbitrary real matrices.
The two terms on the right correspond to the two ways to match distinct clusters. -/
theorem Network.IsBond.sum_mul_mul_bernCov_conn_le {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) (m : V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
        (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
          bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d}) ≤
      10 ^ 6 * ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
        (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b}) := by
  simpa only [bernCov_connectedWeight, sum_sq_connectedWeight_mergePair, bernExp_crossingWeight]
    using hG.bernCov_le_allPairsMergerEnergy hp (connectedWeight m)

/-- Product weights in the four-point inequality, with either factor allowed to be signed. -/
theorem Network.IsBond.annealedFourPoint_linear {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) (w w' : V → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, w a * w' b * w c * w' d *
        (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
          bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d}) ≤
      10 ^ 6 * ∑ a, ∑ b, ∑ c, ∑ d, w a * w' b * w c * w' d *
        (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b}) := by
  simpa only [← mul_assoc] using hG.sum_mul_mul_bernCov_conn_le hp (fun a b => w a * w' b)

end Matrix

/-! ### Sharpness on two vertices -/

open Filter Topology in
/-- After division by the crossing average, the proposed bound tends to zero as the
opening probability tends to one, whereas the covariance ratio tends to one. -/
private theorem exists_bias_rpow_lt {α : ℝ} (hα : 1 < α) (C : ℝ) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, C * ((1 - p) / 4) ^ α < p * ((1 - p) / 4) := by
  have hc : ContinuousAt (fun p : ℝ => C * ((1 - p) / 4) ^ (α - 1)) 1 :=
    continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div_const 4).rpow_const
      (.inr (sub_nonneg.mpr hα.le)))
  have h : ∀ᶠ p : ℝ in 𝓝 1, C * ((1 - p) / 4) ^ (α - 1) < p :=
    hc.eventually_lt continuousAt_id (by simp [Real.zero_rpow (sub_pos.mpr hα).ne'])
  have hi : ∀ᶠ p : ℝ in 𝓝[<] 1, p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨p, hp, hlt⟩ := (hi.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < (1 - p) / 4 := div_pos (sub_pos.mpr hp.2) (by norm_num)
  rw [Real.rpow_sub_one hpos.ne', ← mul_div_assoc, div_lt_iff₀ hpos] at hlt
  exact ⟨p, hp, hlt⟩

/-- No power greater than one works uniformly, even with uniform weights on the two ends
of one edge. At opening probability `p`, the crossing average is `(1 - p) / 4` and the
averaged covariance is `p` times as large. -/
theorem exists_not_annealedFourPoint_rpow_gt_one {α : ℝ} (hα : 1 < α) (C : ℝ) :
    ∃ (G : Network (Fin 2) Unit) (p : Unit → ℝ),
      G.IsBond ∧ IsBias p ∧
      let w : Fin 2 → ℝ := fun _ => 1 / 2
      C * (∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
        (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b})) ^ α <
        ∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
          (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
            bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d}) := by
  obtain ⟨p, hp, hlt⟩ := exists_bias_rpow_lt hα C
  let G : Network (Fin 2) Unit := ⟨fun _ => univ⟩
  refine ⟨G, fun _ => p, fun _ => by simp [G], fun _ => ⟨hp.1.le, hp.2.le⟩, ?_⟩
  intro w
  let m : Fin 2 → Fin 2 → ℝ := fun a b => w a * w b
  have hopen : G.conn (fun _ => true) = ⊤ := Network.conn_eq_top (e := ()) rfl rfl
  have htop : connectedWeight m ⊤ = 1 := by
    simp [connectedWeight, Setoid.top_def, m, w]
    ring
  have hbot : connectedWeight m ⊥ = 1 / 2 := by
    simp [connectedWeight, Fintype.sum_prod_type, m, w]
  have htop' : crossingWeight m ⊤ = 0 := by simp [crossingWeight, Setoid.top_def]
  have hbot' : crossingWeight m ⊥ = 1 / 4 := by
    simp [crossingWeight, Fintype.sum_prod_type, m, w, Fin.sum_univ_two]
    ring
  have hcross : bernExp (fun _ => p) (fun ω => crossingWeight m (G.conn ω)) = (1 - p) / 4 := by
    rw [bernExp_unique, hopen, G.conn_false, htop', hbot']
    ring
  have hcov : bernCov (fun _ => p) (fun ω => connectedWeight m (G.conn ω))
      (fun ω => connectedWeight m (G.conn ω)) = p * ((1 - p) / 4) := by
    simp only [bernCov, bernExp_unique, hopen, G.conn_false, htop, hbot]
    ring
  rw [bernExp_crossingWeight] at hcross
  rw [bernCov_connectedWeight] at hcov
  simp only [m, ← mul_assoc] at hcross hcov
  rw [hcross, hcov]
  exact hlt

end Percolation
