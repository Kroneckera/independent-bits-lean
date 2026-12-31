/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamondLaw
public import PosetLaws.Mk.Dual
public import PosetLaws.Tools.Probability.OverlapBound

/-!
# The double diamond with one independent pair: the cubic condition

Let `ν` be a law on the double diamond with the masses `o` at the bottom and `w` at the top. Let `x`
be the larger one of the masses of the two lower points, and `y` the larger one of the masses of
the two upper points. If `ν` is a limit of laws of increasing maps of independent bits, and the
two up-sets above the lower points are independent, or the two up-sets above the upper points are,
then `x y ≤ (o + x) (w + y) (x + y)` (`cubic_of_independent_pair`).

The main step is the inequality `u v ≤ a (w + u) (w + v)` for the masses `u`, `v` of the two upper
points and `a = o + x`, if the lower pair is independent (`upper_mul_upper_le`). It is the limit of
the quadratic inequality of the overlap (`exists_overlap_quadratic`) along laws of increasing maps
of independent bits. The case of an independent upper pair follows by turning the order round
(`DoubleDiamond.dualIso`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

/-! ### Turning the double diamond round -/

/-- The double diamond is isomorphic to its dual: exchange the bottom with the top, and the lower
points with the upper points. -/
def PosetLaws.DoubleDiamond.dualIso : DoubleDiamond ≃o DoubleDiamondᵒᵈ where
  toFun
    | bot => OrderDual.toDual top
    | lower i => OrderDual.toDual (upper i)
    | upper i => OrderDual.toDual (lower i)
    | top => OrderDual.toDual bot
  invFun v := match OrderDual.ofDual v with
    | bot => top
    | lower i => upper i
    | upper i => lower i
    | top => bot
  left_inv v := by cases v <;> rfl
  right_inv v := by
    induction v using OrderDual.rec with
    | toDual v => cases v <;> rfl
  map_rel_iff' := by
    intro v w
    cases v <;> cases w <;> simp [OrderDual.toDual_le_toDual, DoubleDiamond.le_iff,
      DoubleDiamond.rank, eq_comm]

namespace PosetLaws.Laws

open Finset BernoulliCube PosetLaws.Tools

/-! ### The limit of the quadratic inequality -/

/-- **One independent pair, the main step**: if `ν` is a limit of laws of increasing maps of
independent bits on the double diamond and the two up-sets above the lower points are independent,
then the masses `u`, `v` of the upper points satisfy `u v ≤ a (w + u) (w + v)`, where `w` is the
mass of the top and `a` is the mass of the bottom plus the larger mass of a lower point. -/
theorem upper_mul_upper_le {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    (h : setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 0) :
    ν (.upper false) * ν (.upper true) ≤
      (ν .bot + max (ν (.lower false)) (ν (.lower true))) * (ν .top + ν (.upper false)) *
        (ν .top + ν (.upper true)) := by
  classical
  have hnn := nonneg_of_mem_closure hν
  have hsum := sum_eq_one_of_mem_closure hν
  rw [DoubleDiamond.sum_univ] at hsum
  set u := ν (.upper false) with hu
  set v := ν (.upper true) with hv
  have ha0 : 0 ≤ ν .bot + max (ν (.lower false)) (ν (.lower true)) :=
    add_nonneg (hnn _) ((hnn _).trans (le_max_left _ _))
  rcases (hnn (.upper false)).eq_or_lt with h0 | hu0
  · rw [hu, ← h0, zero_mul]
    exact mul_nonneg (mul_nonneg ha0 (add_nonneg (hnn _) le_rfl)) (add_nonneg (hnn _) (hnn _))
  rcases (hnn (.upper true)).eq_or_lt with h0 | hv0
  · rw [hv, ← h0, mul_zero]
    exact mul_nonneg (mul_nonneg ha0 (add_nonneg (hnn _) (hnn _))) (add_nonneg (hnn _) le_rfl)
  have hw0 := hnn .top
  -- the masses of the events under a law `μ` near `ν`
  let L : Bool → Finset DoubleDiamond := fun i => univ.filter (.lower i ≤ ·)
  let U : Bool → Finset DoubleDiamond := fun j => univ.filter (.upper j ≤ ·)
  let m : (DoubleDiamond → ℝ) → Finset DoubleDiamond → ℝ := fun μ A => ∑ v ∈ A, μ v
  have hmc : ∀ A, Continuous fun μ => m μ A := fun A => by fun_prop
  let π : (DoubleDiamond → ℝ) → ℝ := fun μ => m μ (L true) * m μ (L false)
  let a : (DoubleDiamond → ℝ) → ℝ := fun μ => max (1 - m μ (L true)) (1 - m μ (L false))
  set A := u / (u + ν .top) with hA
  have hA0 : 0 < A := div_pos hu0 (add_pos_of_pos_of_nonneg hu0 hw0)
  -- the inequality with errors defines a closed set
  let S : Set ((DoubleDiamond → ℝ) × ℝ × ℝ × ℝ) := {y |
    (π y.1 - y.2.1) * (π y.1 - y.2.2.1) ≤ 1 / 2 * (A * (y.2.1 * (π y.1 - y.2.1)) +
      (a y.1 + y.2.2.2) / A * (y.2.2.1 * (π y.1 - y.2.2.1))) + 2 * y.2.2.2}
  have hS : IsClosed S := by
    have h1 := hmc (L true)
    have h2 := hmc (L false)
    exact isClosed_le (by fun_prop) (by fun_prop)
  suffices hmem : (ν, m ν (U false), m ν (U true), (0 : ℝ)) ∈ S by
    have hπ : π ν = u + v + ν .top := by
      have h1 := setCov_lower ν
      rw [h, eq_comm, sub_eq_zero] at h1
      simp only [π, m, L, sum_lower_le]
      linarith
    have ha : a ν = ν .bot + max (ν (.lower false)) (ν (.lower true)) := by
      simp only [a, m, L, sum_lower_le]
      rw [← max_add_add_left]
      congr 1 <;> linarith
    simp only [S, Set.mem_ofPred_eq, hπ, ha, m, U, sum_upper_le, mul_zero, add_zero] at hmem
    rw [← hu, ← hv] at hmem
    have hu' : 0 < u := hu0
    have hub : 0 < u + ν .top := add_pos_of_pos_of_nonneg hu0 hw0
    have e1 : A * ((u + ν .top) * (u + v + ν .top - (u + ν .top))) = u * v := by
      rw [hA]
      field_simp
      ring
    have e2 : (ν .bot + max (ν (.lower false)) (ν (.lower true))) / A *
        ((v + ν .top) * (u + v + ν .top - (v + ν .top))) =
        (ν .bot + max (ν (.lower false)) (ν (.lower true))) * (ν .top + u) * (ν .top + v) := by
      rw [hA]
      field_simp
      ring
    rw [e1, e2] at hmem
    linarith
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  -- the parameters
  obtain ⟨s, hs0, hs1, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 3 * s < δ :=
    ⟨min 1 (δ / 4), lt_min one_pos (by positivity), min_le_left _ _, by
      linarith [min_le_right 1 (δ / 4)]⟩
  have hopen : IsOpen {μ : DoubleDiamond → ℝ | (∀ v, |μ v - ν v| < s) ∧
      setCov μ (L true) (L false) < s ^ 6 ∧ 0 < m μ (L true)} := by
    have h1 : IsOpen {μ : DoubleDiamond → ℝ | ∀ v, |μ v - ν v| < s} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun v => isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {μ : DoubleDiamond → ℝ | setCov μ (L true) (L false) < s ^ 6} :=
      isOpen_lt (continuous_setCov _ _) continuous_const
    have h3 : IsOpen {μ : DoubleDiamond → ℝ | 0 < m μ (L true)} :=
      isOpen_lt continuous_const (hmc _)
    exact h1.inter (h2.inter h3)
  obtain ⟨μ, ⟨hμν, hμh, hμP⟩, hμ⟩ := mem_closure_iff.1 hν _ hopen
    ⟨fun v => by rwa [sub_self, abs_zero], by
      rw [setCov_comm]
      exact h.trans_lt (pow_pos hs0 6), by
      simp only [m, L, sum_lower_le]
      linarith [hnn (.lower true)]⟩
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hμ
  have hup : ∀ x : DoubleDiamond, IsUpperSet ((univ.filter (x ≤ ·) : Finset DoubleDiamond) :
      Set DoubleDiamond) := fun x b c hbc hb => by
    simpa using (show x ≤ b by simpa using hb).trans hbc
  have hBD : f ⁻¹' (U false) ∪ f ⁻¹' (U true) = f ⁻¹' (L true) ∩ f ⁻¹' (L false) := by
    have h1 : U false ∪ U true = L true ∩ L false := by decide
    rw [← Set.preimage_union, ← Set.preimage_inter, ← coe_union, ← coe_inter, h1]
  have hprob : ∀ C : Finset DoubleDiamond, bernProb p (f ⁻¹' C) = m (readingLaw p f) C :=
    fun C => (sum_readingLaw_mem p f C).symm
  have haA : a (readingLaw p f) < A * ((a (readingLaw p f) + s) / A) := by
    rw [mul_div_cancel₀ _ hA0.ne']
    linarith
  have ha0' : 0 ≤ a (readingLaw p f) := (sub_nonneg.2 (by
    rw [← hprob]
    exact bernProb_le_one hp.isBias _)).trans (le_max_left _ _)
  obtain ⟨R, hR, Z, hZ, hq⟩ := exists_overlap_quadratic hp ((hup _).preimage hf)
    ((hup _).preimage hf) ((hup _).preimage hf) ((hup _).preimage hf) hBD
    (by rw [hprob]; exact hμP) hA0 (C := (a (readingLaw p f) + s) / A)
    (div_pos (by linarith) hA0) (by rw [hprob]; exact (le_max_left _ _).trans haA.le)
    (by rw [hprob]; exact (le_max_right _ _).trans haA.le) (t := (s ^ 4)⁻¹) (ε := s ^ 2) (κ := s)
    ((one_le_inv₀ (pow_pos hs0 4)).2 (pow_le_one₀ hs0.le hs1)) (pow_pos hs0 2) hs0
  rw [← setCov_readingLaw] at hR hZ hq
  simp only [hprob] at hR hZ hq
  have hth : (s ^ 4)⁻¹ * setCov (readingLaw p f) (L true) (L false) ≤ s ^ 2 := by
    rw [inv_mul_le_iff₀ (pow_pos hs0 4)]
    linarith [hμh.le]
  have hs2 : s ^ 2 ≤ s := by
    rw [sq]
    exact mul_le_of_le_one_left hs0.le hs1
  -- the error
  have herr : (2 * (s ^ 4)⁻¹ * setCov (readingLaw p f) (L true) (L false) + s ^ 2 +
      1 / (2 * s ^ 2 * (s ^ 4)⁻¹)) / (4 * s) ≤ s := by
    have e : 1 / (2 * s ^ 2 * (s ^ 4)⁻¹) = s ^ 2 / 2 := by field_simp
    rw [e, div_le_iff₀ (by linarith)]
    linarith [sq_nonneg s]
  refine ⟨(readingLaw p f, R, Z, s), hq.trans (by linarith), ?_⟩
  -- the distance
  have hdist : ∀ (j : Bool) {y : ℝ}, y ∈ Set.Icc (m (readingLaw p f) (U j) - (s ^ 4)⁻¹ *
      setCov (readingLaw p f) (L true) (L false)) (m (readingLaw p f) (U j)) →
      dist (m ν (U j)) y < δ := fun j y hy => by
    have h1 := abs_lt.1 (hμν (.upper j))
    have h2 := abs_lt.1 (hμν .top)
    simp only [m, U, sum_upper_le] at hy ⊢
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, h1.1, h1.2, h2.1, h2.2]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_lt ((dist_pi_lt_iff hδ).2 fun v => ?_) (max_lt (hdist false hR) (max_lt (hdist true hZ)
    ?_))
  · rw [dist_comm, Real.dist_eq]
    exact (hμν v).trans (by linarith)
  · rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos hs0]
    linarith

/-! ### The cubic condition -/

/-- The cubic condition from the inequality for the upper masses: algebra. -/
private theorem cubic_of_upper {o x x' u v w : ℝ} (ho : 0 ≤ o) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : o + (x + x') + (u + v) + w = 1)
    (hind : u + v + w - (x + (u + v + w)) * (x' + (u + v + w)) = 0)
    (h : u * v ≤ (o + x) * (w + u) * (w + v)) : x * u ≤ (o + x) * (w + u) * (x + u) := by
  have ho' : o = 1 - (x + x') - (u + v) - w := by linarith
  -- the smaller one of the two lower events has probability `x' + u + v + w`
  have key : (x' + (u + v + w)) * (x * u - (o + x) * (w + u) * (x + u)) =
      (o + x) * (u * v - (o + x) * (w + u) * (w + v)) := by
    rw [ho']
    linear_combination (-(u - (1 - x' - (u + v) - w) * (w + u))) * hind
  rcases (add_nonneg hx' (add_nonneg (add_nonneg hu hv) hw)).eq_or_lt with h0 | h0
  · have : u = 0 := by linarith
    rw [this, mul_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg ho hx) (add_nonneg hw le_rfl)) (add_nonneg hx le_rfl)
  · have h1 : (x' + (u + v + w)) * (x * u - (o + x) * (w + u) * (x + u)) ≤ 0 := by
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg ho hx) (by linarith)
    linarith [nonpos_of_mul_nonpos_right h1 h0]

/-- The cubic condition if the lower pair is independent. -/
theorem cubic_of_independent_lower {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    (h : setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 0) :
    max (ν (.lower false)) (ν (.lower true)) * max (ν (.upper false)) (ν (.upper true)) ≤
      (ν .bot + max (ν (.lower false)) (ν (.lower true))) *
        (ν .top + max (ν (.upper false)) (ν (.upper true))) *
        (max (ν (.lower false)) (ν (.lower true)) + max (ν (.upper false)) (ν (.upper true))) := by
  have hnn := nonneg_of_mem_closure hν
  have hsum := sum_eq_one_of_mem_closure hν
  have key := upper_mul_upper_le hν h
  rw [DoubleDiamond.sum_univ] at hsum
  rw [setCov_lower] at h
  rcases max_cases (ν (.lower false)) (ν (.lower true)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases max_cases (ν (.upper false)) (ν (.upper true)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1] at key ⊢ <;> rw [h2]
  · exact cubic_of_upper (hnn _) (hnn _) (hnn (.lower true)) (hnn _) (hnn (.upper true)) (hnn _)
      (by linarith) (by linarith) (by linarith)
  · exact cubic_of_upper (hnn _) (hnn _) (hnn (.lower true)) (hnn _) (hnn (.upper false)) (hnn _)
      (by linarith) (by linarith) (by linarith)
  · exact cubic_of_upper (hnn _) (hnn _) (hnn (.lower false)) (hnn _) (hnn (.upper true)) (hnn _)
      (by linarith) (by linarith) (by linarith)
  · exact cubic_of_upper (hnn _) (hnn _) (hnn (.lower false)) (hnn _) (hnn (.upper false)) (hnn _)
      (by linarith) (by linarith) (by linarith)

/-- Turning the order round keeps the limits of the laws of increasing maps of independent
bits. -/
theorem comp_dualIso_mem_closure {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ closure (finiteImageLaws DoubleDiamond)) :
    (fun v => ν (OrderDual.ofDual (DoubleDiamond.dualIso v))) ∈
      closure (finiteImageLaws DoubleDiamond) := by
  refine map_mem_closure (f := fun (ν : DoubleDiamond → ℝ) v =>
    ν (OrderDual.ofDual (DoubleDiamond.dualIso v))) (by fun_prop) hν fun μ hμ => ?_
  rw [finiteImageLaws_eq_iUnion] at hμ ⊢
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hμ
  exact Set.mem_iUnion.2 ⟨m, Mk.comp_orderIso_dual_mem_finiteImageLawsDim DoubleDiamond.dualIso hm⟩

/-- **One independent pair.** Let `ν` be a limit of laws of increasing maps of independent bits on
the double diamond, with the masses `o` at the bottom and `w` at the top, and let `x`, `y` be the
larger masses of a lower and of an upper point. If the two up-sets above the lower points are
independent, or the two up-sets above the upper points are, then
`x y ≤ (o + x) (w + y) (x + y)`. -/
theorem cubic_of_independent_pair {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    (h : setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 0 ∨
      setCov ν (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) = 0) :
    max (ν (.lower false)) (ν (.lower true)) * max (ν (.upper false)) (ν (.upper true)) ≤
      (ν .bot + max (ν (.lower false)) (ν (.lower true))) *
        (ν .top + max (ν (.upper false)) (ν (.upper true))) *
        (max (ν (.lower false)) (ν (.lower true)) + max (ν (.upper false)) (ν (.upper true))) := by
  rcases h with h | h
  · exact cubic_of_independent_lower hν h
  have hsum := sum_eq_one_of_mem_closure hν
  rw [DoubleDiamond.sum_univ] at hsum
  have key := cubic_of_independent_lower (comp_dualIso_mem_closure hν) (by
    rw [setCov_upper] at h
    rw [setCov_lower]
    change ν (.lower false) + ν (.lower true) + ν .bot -
      (ν (.upper false) + (ν (.lower false) + ν (.lower true) + ν .bot)) *
        (ν (.upper true) + (ν (.lower false) + ν (.lower true) + ν .bot)) = 0
    have e : ν (.lower false) + ν (.lower true) + ν .bot =
        1 - (ν (.upper false) + ν (.upper true)) - ν .top := by linarith
    rw [e]
    linear_combination h)
  change max (ν (.upper false)) (ν (.upper true)) * max (ν (.lower false)) (ν (.lower true)) ≤
    (ν .top + max (ν (.upper false)) (ν (.upper true))) *
      (ν .bot + max (ν (.lower false)) (ν (.lower true))) *
      (max (ν (.upper false)) (ν (.upper true)) + max (ν (.lower false)) (ν (.lower true))) at key
  linarith

end PosetLaws.Laws
