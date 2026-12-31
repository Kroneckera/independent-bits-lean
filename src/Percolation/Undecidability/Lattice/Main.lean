/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Algorithm
public import Percolation.Undecidability.Lattice.FixedBias.Main
public import Percolation.Undecidability.Lattice.Soundness.Main
public import Percolation.Undecidability.Lattice.Tests.Placement
public import Percolation.Undecidability.Lattice.Tests.Sound
public import Percolation.Undecidability.Lattice.UniformFlag.Main
public import Percolation.Undecidability.Reduction.Equations

/-!
# One pair polynomial for the subcritical phase, and undecidability

Outline: `GUIDE.md` §§10.12, 10.17–10.18.

* `fixedBiasPairReduction` and `uniformPairReduction` bound the number of labels at one bias
  and on the subcritical interval, respectively. Unlike `pairPolynomialReduction`, they give no
  criterion above criticality.
* `EncodesEquations.complete` gives c.e.-hardness of the target property, non-enumerability of
  its bounded complement, and an encoding of programs. It does not assume the bias computable.

* `not_valid_pairPolynomial_iff`: the polynomial `pairPolynomial d b g P` of the algorithm is
  negative at the two-point function of `ℤ^d` with the bias `p ∈ [0, 1]`, for some placement of the
  labels, exactly if `0 < p < p_c` and `P` has a zero in positive integers.
* `pairPolynomialReduction`, `pairValidityUndecidable`, `pairInequalityOfProgram`: the statements of
  `Percolation.Undecidability.Lattice.Statements`. The undecidability uses that the equations of
  some fixed degree in nine unknowns describe all computably enumerable sets
  (`exists_equationsUniversal_nine`).
-/

@[expose] public section

open Filter Finset
open scoped Topology
open PosetLaws

namespace Percolation

namespace Lattice

open Layout

variable {d b g : ℕ} {P : PolyList ℕ} {p : unitInterval}

/-! ### Soundness -/

/-- **Soundness of the algorithm.** If the list of tests accepts the readings of some placement,
then the bias is strictly between `0` and `p_c`, and `P` has a zero in positive integers. -/
theorem exists_zero_of_accepts_testList (hd : 2 ≤ d) (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) {x : ℕ → Site d} (h : Accepts (testList d b g P) (pairReading p x)) :
    (0 < p ∧ p < criticalBias d) ∧ P.HasPosRoot := by
  have : NeZero d := ⟨by omega⟩
  have hm := two_le_clockSide (by omega : 0 < d)
  have hl := side_pos d
  -- the groups of tests
  have hstart : Accepts (startTests d b g) (pairReading p x) := AcceptsWithin.left h
  have h' := AcceptsWithin.right h
  have hreader : Accepts (readerTests d b) (pairReading p x) := h'.left
  have hheight := h'.right.left
  have harith : Accepts [arithTest d b g P] (pairReading p x) := h'.right.right
  have hanchor := AcceptsWithin.right hstart
  have hshort := hanchor.right
  have hclock₁ := hshort.right
  have horder := AcceptsWithin.right hreader
  have hdistinct := horder.right
  have hinverse := hdistinct.right
  have hfit := hinverse.right
  -- the phase and the reader
  obtain ⟨⟨hp, hpc⟩, ⟨hw, -⟩, hB⟩ := phase_of_accepts hd (AcceptsWithin.left hstart)
  obtain ⟨a, ha⟩ := exists_readerAt (4 * b) (clockSide d) (side d) (clock₁ d) (clock₂ d) (grid d)
    (probe d) (unknown d) x
  have hacc := ha.accepts (H := height d b P) hp hm hl hw (Nat.succ_pos _) hclock₁.left
    (AcceptsWithin.left hreader) hclock₁.right horder.left hheight hdistinct.left hinverse.left
    hfit.left hfit.right
  have hsh := ha.isShort hd hp hpc (Nat.succ_ne_zero _) hanchor.left hshort.left
  obtain ⟨y, T, ε, hy, hT, hε, hqT, hyT, hqy, herr⟩ := hacc.exists_value_approx
    (H := height d b P) hd
    (invCorrLength_pos (by omega) hp hpc) hB (one_le_stepBound (by omega)) (Nat.succ_pos _) hsh
  -- the arithmetic test
  have hval : ∀ j : Fin (4 * b), (value d j).eval (pairReading p x) = a.value p j :=
    ha.eval_valueForm hp hl hacc.det_slope_ne_zero
  obtain ⟨y', hy'⟩ : ∃ y' : ℕ → ℝ, ∀ j : Fin (4 * b), y' j = y j :=
    ⟨fun j => if hj : j < 4 * b then y ⟨j, hj⟩ else 0, fun j => dite_eq_left j.isLt⟩
  refine ⟨⟨hp, hpc⟩, exists_pos_zero_of_abs_eval_zeroTest_lt_one hP hg (q := value d)
    (fun j _ => ha.defined_valueForm hp hl hacc.det_slope_ne_zero j) (y := y') hT hε
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_
    (harith.abs_eval_lt_one (List.mem_singleton.2 rfl))⟩
  · exact hy' ⟨j, hj⟩ ▸ hy ⟨j, hj⟩
  · exact hval ⟨j, hj⟩ ▸ hqT ⟨j, hj⟩
  · exact hy' ⟨j, hj⟩ ▸ hyT ⟨j, hj⟩
  · have h₁ := hqy ⟨j, hj⟩
    rwa [← hval, ← hy'] at h₁
  · have hH : ((P.zeroPoly (denom d) b).coeffSum : ℝ) ≤ height d b P := by
      exact_mod_cast Nat.le_succ _
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    calc 2 * (((P.zeroPoly (denom d) b).coeffSum : ℝ) * zeroDegree (denom d) b g *
          T ^ (zeroDegree (denom d) b g - 1) * ε)
        ≤ 2 * ((height d b P : ℝ) * arithDegree d b g * T ^ (arithDegree d b g - 1) * ε) := by
          rw [arithDegree]
          gcongr
      _ ≤ 1 := by linarith

/-! ### Completeness -/

/-- Some placement of the labels of the algorithm carries the witnesses of the phase test with the
step length `n`, the anchor `0, eᵢ, 2 eᵢ`, and the reader `a`. -/
theorem exists_placement_layout (n : ℕ) (i : Fin d) (a : Reader d (Fin (4 * b))) :
    ∃ x : ℕ → Site d, ChainAt 0 n i x ∧
      (x (anchor d) = 0 ∧ x (anchor d + 1) = step i ∧ x (anchor d + 2) = 2 • step i) ∧
        ReaderAt (clockSide d) (side d) (clock₁ d) (clock₂ d) (grid d) (probe d) (unknown d) x a :=
  exists_placement (clockSide d) (side d) n i a rfl rfl rfl rfl rfl rfl

/-- **Completeness of the algorithm.** Below the critical bias, if `P` has a zero in positive
integers, then the list of tests accepts the readings of some placement. -/
theorem exists_accepts_testList (hd : 2 ≤ d) (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (hp : 0 < p) (hpc : p < criticalBias d) (hsol : P.HasPosRoot) :
    ∃ x : ℕ → Site d, Accepts (testList d b g P) (pairReading p x) := by
  have : NeZero d := ⟨by omega⟩
  have hp₁ : p < 1 := hpc.trans_le unitInterval.le_one'
  have hm := two_le_clockSide (by omega : 0 < d)
  have hl := side_pos d
  have hD : 0 < denom d := Nat.factorial_pos _
  obtain ⟨k, hk⟩ := exists_int_vanishes_zeroTest hD hP hg hsol
  -- the chain of the phase test
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x : ℕ → Site d, ChainAt 0 n (0 : Fin d) x →
      AcceptsWithin (1 / 8) (phaseTests 0 d) (pairReading p x) := by
    have h := eventually_acceptsWithin (c := 1 / 8) (by norm_num) (vanishes_phaseTests hd hp hpc
      (ι := {a : ℕ × (ℕ → Site d) // ChainAt 0 a.1 (0 : Fin d) a.2})
      (l := comap (fun a => a.val.1) atTop) tendsto_comap fun a => a.property)
    obtain ⟨n, hn⟩ := (eventually_comap.1 h).exists
    exact ⟨n, fun x hx => hn ⟨(n, x), hx⟩ rfl⟩
  obtain ⟨x₀, hx₀, -⟩ := exists_placement_layout n (0 : Fin d)
    (Reader.ofSpacing (fun j : Fin (4 * b) => k j) 0 0)
  set w₀ := (scaleForm 0 d).eval (pairReading p x₀) with hw₀
  have hw₀pos : 0 < w₀ := hx₀.scaleForm_pos hp hp₁
  have hw : ∀ x, ChainAt 0 n (0 : Fin d) x → (scaleForm 0 d).eval (pairReading p x) = w₀ :=
    fun x hx => hx.eval_scaleForm_eq hx₀
  have hwd : ∀ x : ℕ → Site d, (scaleForm 0 d).Defined (pairReading p x) := fun x => by
    have h₁ : (d : ℝ) ≠ 0 := by positivity
    have h₂ : (phaseScale d : ℝ) ≠ 0 := by
      rw [phaseScale]
      positivity
    simp only [scaleForm, massForm, RatForm.defined_div, RatForm.defined_mul, RatForm.defined_sub,
      defined_pairVar, RatForm.defined_one, RatForm.defined_const, RatForm.eval_const,
      RatForm.defined_list_prod, List.forall_mem_map, chainStep, true_and, and_true]
    exact ⟨⟨by push_cast; positivity, fun j _ => (defined_pairVar _ _ _).pow _⟩,
      by exact_mod_cast h₂⟩
  -- the first clock
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℕ, ∀ x : ℕ → Site d, ChainAt 0 n (0 : Fin d) x →
      ClockAt (clockSide d) (clock₁ d) x (.ofSpacing d h₁) →
        AcceptsWithin (1 / 8) (clockTests (clock₁ d) d (clockSide d) ++
          [(firstForm (clock₁ d) (margin d b g) (scaleForm 0 d)).testPos]) (pairReading p x) := by
    let ι := {a : ℕ × (ℕ → Site d) // ChainAt 0 n (0 : Fin d) a.2 ∧
      ClockAt (clockSide d) (clock₁ d) a.2 (.ofSpacing d a.1)}
    have ht : Tendsto (fun a : ι => a.val.1) (comap (fun a => a.val.1) atTop) atTop := tendsto_comap
    have h := eventually_acceptsWithin (c := 1 / 8) (by norm_num) (List.forall_mem_append.2
      ⟨vanishes_clockTests hd hp hpc (by omega) ht fun a => a.property.2,
        List.forall_mem_singleton.2 (vanishes_firstForm hd hp hpc hm ht
          (fun a => a.property.2) hw₀pos (fun a => hwd _) (fun a => hw _ a.property.1)
          (margin d b g))⟩)
    obtain ⟨h₁, hh₁⟩ := (eventually_comap.1 h).exists
    exact ⟨h₁, fun x hx hx' => hh₁ ⟨(h₁, x), hx, hx'⟩ rfl⟩
  -- the second clock, the reader and the arithmetic test
  choose x hchain hanchor hreader using fun h : ℕ => exists_placement_layout n (0 : Fin d)
    (Reader.ofSpacing (fun j : Fin (4 * b) => k j) h₁ h)
  have hdet := Reader.eventually_det_slope_ofSpacing_ne_zero (d := d) (p := p)
    (fun j : Fin (4 * b) => k j) h₁ hd hp hpc
  have ht : Tendsto (fun h : ℕ => h) atTop atTop := tendsto_id
  have harith : (arithTest d b g P).Vanishes atTop fun h => pairReading p (x h) := by
    refine hk (fun j _ => hdet.mono fun h hh => (hreader h).defined_valueForm hp hl hh j)
      fun j hj => ?_
    refine (Reader.tendsto_value_ofSpacing (fun j : Fin (4 * b) => k j) h₁ hd hp hpc
      ⟨j, hj⟩).congr' (hdet.mono fun h hh => ?_)
    exact ((hreader h).eval_valueForm hp hl hh ⟨j, hj⟩).symm
  have hvanish : ∀ r ∈ readerTests d b ++ ((heights d b g (height d b P)).map LogForm.testPos ++
      [arithTest d b g P]), r.Vanishes atTop fun h => pairReading p (x h) := by
    simp only [readerTests, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
    exact ⟨⟨vanishes_clockTests hd hp hpc (by omega) ht fun h => (hreader h).clock₂,
      vanishes_orderForms hd hp hpc ht hreader, vanishes_distinctTests hp₁ hreader,
      vanishes_inverseTests hd hp hpc hm hl ht hreader,
      vanishes_fitTests hd hp hpc hm hl ht hreader,
      vanishes_rangeForms hd hp hpc hm ht hreader⟩,
      vanishes_heightForms hd hp hpc hm ht hreader hw₀pos (fun h => hwd _)
        (fun h => hw _ (hchain h)) _ (Nat.succ_pos _), harith⟩
  obtain ⟨h, hh⟩ := (eventually_acceptsWithin (c := 1 / 8) (by norm_num) hvanish).exists
  refine ⟨x h, AcceptsWithin.accepts (((hn _ (hchain h)).append
    ((acceptsWithin_anchorTests hp hp₁ (0 : Fin d) (hanchor h).1 (hanchor h).2.1
      (hanchor h).2.2).append
      ((acceptsWithin_shortTests hp rfl ?_).append
        (hh₁ _ (hchain h) (hreader h).clock₁)))).append hh) (by norm_num)⟩
  rw [(hanchor h).1, (hanchor h).2.1]
  exact (hreader h).twoPoint_shortPairs

/-- **One pair polynomial for the subcritical phase.** Let `d ≥ 2`, and let `P` be an integer
polynomial of degree at most `g` in the unknowns `0, …, b - 1`. At every bias `p ∈ [0, 1]`, the
polynomial `pairPolynomial d b g P` is negative at the two-point function `τ_p(xᵢ, xⱼ)` for some
placement `x` of the labels on `ℤ^d`, exactly if `0 < p < p_c(ℤ^d)` and `P` has a zero in positive
integers. -/
theorem not_valid_pairPolynomial_iff (hd : 2 ≤ d) (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) (p : unitInterval) : ¬Valid d p (pairPolynomial d b g P) ↔
      0 < p ∧ p < criticalBias d ∧ P.HasPosRoot := by
  rw [pairPolynomial, not_valid_testPoly_iff, ← and_assoc]
  exact ⟨fun ⟨x, hx⟩ => exists_zero_of_accepts_testList hd hP hg hx, fun ⟨⟨hp, hpc⟩, hsol⟩ =>
    exists_accepts_testList hd hP hg hp hpc hsol⟩

end Lattice

open Percolation.Lattice

/-- **Diophantine equations as inequalities for the two-point function.** -/
theorem pairPolynomialReduction : PairPolynomialReduction := by
  refine ⟨fun a => pairLabels a.1 a.2.1, fun a => pairDegree a.1 a.2.1 a.2.2,
    fun a => pairPolynomial a.1 a.2.1 a.2.2.1 a.2.2.2, Primrec.to_comp (by primrec),
    Primrec.to_comp (by primrec), Primrec.to_comp (by primrec), fun d b g hd P hP hg =>
      ⟨usesLabels_pairPolynomial (by omega) hP, degree_pairPolynomial_le hP hg,
        not_valid_pairPolynomial_iff hd hP hg⟩⟩

/-! ### Undecidability -/

/-- A bounded encoding makes `V` c.e.-hard. Within the same bounds the complement of `V` is
neither computably enumerable nor decidable, and it remains undecidable without the bounds.
One computable map realizes halting at input zero within the bounds. -/
theorem EncodesEquations.complete {N D : ℕ} {V : PolyList (ℕ × ℕ) → Prop}
    (h : EncodesEquations N D V) :
    (∀ W : ℕ → Prop, REPred W → W ≤₀ fun G => (UsesLabels N G ∧ G.degree ≤ D) ∧ V G) ∧
    (¬REPred fun G => (UsesLabels N G ∧ G.degree ≤ D) ∧ ¬V G) ∧
    (¬ComputablePred fun G => (UsesLabels N G ∧ G.degree ≤ D) ∧ ¬V G) ∧
    (¬ComputablePred fun G => ¬V G) ∧
    ∃ G : Nat.Partrec.Code → PolyList (ℕ × ℕ), Computable G ∧ ∀ c,
      (UsesLabels N (G c) ∧ (G c).degree ≤ D) ∧ (V (G c) ↔ (c.eval 0).Dom) := by
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
  have hr : IsEquationReduction 9 g F (fun G => UsesLabels N G ∧ G.degree ≤ D) V :=
    fun P _ _ => ⟨⟨(h P).1, (h P).2.1⟩, (h P).2.2⟩
  obtain ⟨hh, hre, hc, hc'⟩ := hr.complete hF hU
  exact ⟨hh, hre, hc, hc', hr.exists_program hF hU⟩

/-- The pair polynomials as a reduction from equations, for every set `I` of biases that meets the
subcritical phase. -/
theorem Lattice.isEquationReduction_pairPolynomial {d b g : ℕ} (hd : 2 ≤ d) {I : Set unitInterval}
    (hI : ∃ p ∈ I, 0 < p ∧ p < criticalBias d) : IsEquationReduction b g (pairPolynomial d b g)
      (fun G => UsesLabels (pairLabels d b) G ∧ G.degree ≤ pairDegree d b g)
        fun G => ∃ p ∈ I, ¬Valid d p G := fun P hP hg => by
  refine ⟨⟨usesLabels_pairPolynomial (by omega) hP, degree_pairPolynomial_le hP hg⟩, ?_⟩
  simp only [not_valid_pairPolynomial_iff hd hP hg]
  obtain ⟨p, hp, h₀, h₁⟩ := hI
  exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨p, hp, h₀, h₁, h⟩⟩

/-- **Validity of inequalities for the two-point function is undecidable below criticality.** -/
theorem pairValidityUndecidable : PairValidityUndecidable := by
  obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
  intro d hd
  have hF : Computable (pairPolynomial d 9 g) := Primrec.to_comp (by primrec)
  refine ⟨pairLabels d 9, pairDegree d 9 g, fun W hW => ?_, fun I hI => ?_⟩
  · obtain ⟨P, hP, hPj, hW⟩ := hU W hW
    have h (I : Set unitInterval) (hI : ∃ p ∈ I, 0 < p ∧ p < criticalBias d) (j : ℕ) :=
      isEquationReduction_pairPolynomial hd hI (P j) (hPj j).1 (hPj j).2
    exact ⟨fun j => pairPolynomial d 9 g (P j), hF.comp hP,
      fun j => ⟨usesLabels_pairPolynomial (by omega) (hPj j).1,
        degree_pairPolynomial_le (hPj j).1 (hPj j).2⟩, fun I hI j => (hW j).trans (h I hI j).2.symm⟩
  · have h := (isEquationReduction_pairPolynomial hd hI).complete hF hU
    simp only [not_exists, not_and, not_not, and_assoc] at h
    exact ⟨h.2.1, h.2.2.2⟩

/-- **Every program as an inequality for the two-point function.** -/
theorem pairInequalityOfProgram : PairInequalityOfProgram := by
  obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
  obtain ⟨P, hP, hPc, hc⟩ := hU.exists_program
  have hF : Primrec fun a : ℕ × PolyList ℕ => pairPolynomial a.1 9 g a.2 := by primrec
  refine ⟨fun d => pairLabels d 9, fun d => pairDegree d 9 g,
    fun a => pairPolynomial a.1 9 g (P a.2),
      (hF.to_comp.comp (Computable.fst.pair (hP.comp Computable.snd)) :), fun d c hd =>
        ⟨usesLabels_pairPolynomial (by omega) (hPc c).1,
          degree_pairPolynomial_le (hPc c).1 (hPc c).2, fun p => ?_⟩⟩
  rw [← hc c]
  exact not_valid_pairPolynomial_iff hd (hPc c).1 (hPc c).2 p

end Percolation
