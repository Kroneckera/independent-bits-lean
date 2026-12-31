/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Measure
public import BernoulliCube.Tools.Probability.TailMoment

/-!
# An exponential tail from a uniform variance bound

`bernProb_le_pow_of_bernCov_le`: if one coordinate changes `f` by at most `c` and `Var f ≤ θ h²`
under every product law, then `P(|f - E f| ≥ r (h + c)) ≤ θ ^ r`.

For the proof reveal the coordinates in a fixed order and stop at the first time at which the
conditional mean has moved by at least `h` from the mean. By Chebyshev's inequality the walk exits
with probability at most `θ`; at the exit it has moved by less than `h + c`, and the claim for `r`
applies to the conditional law after the exit. No martingale theory is used. See `GUIDE.md`,
section 17.

`bernExp_indicator_sq_le_of_tail`: a function with an exponential tail has a small second moment on
a rare event.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-! ### The first exit along an order of the coordinates -/

section Exit

variable (σ : ι ≃ Fin (Fintype.card ι))

/-- The first `j` coordinates in the order `σ`. -/
private def initSeg (j : ℕ) : Finset ι :=
  {i | (σ i : ℕ) < j}

omit [DecidableEq ι] in
/-- No coordinate comes before the first. -/
private theorem initSeg_zero : initSeg σ 0 = ∅ := by
  ext i
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_lt, Nat.zero_le]

omit [DecidableEq ι] in
/-- All coordinates come before the index `j ≥ card ι`. -/
private theorem initSeg_of_le {j : ℕ} (hj : Fintype.card ι ≤ j) : initSeg σ j = univ := by
  ext i
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le (σ i).isLt hj

omit [DecidableEq ι] in
/-- Initial segments grow with the index. -/
private theorem initSeg_mono {j k : ℕ} (h : j ≤ k) : initSeg σ j ⊆ initSeg σ k := by
  intro i hi
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi h

/-- The next initial segment adds the coordinate of index `j`. -/
private theorem initSeg_succ {j : ℕ} (hj : j < Fintype.card ι) :
    initSeg σ (j + 1) = insert (σ.symm ⟨j, hj⟩) (initSeg σ j) := by
  ext i
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Equiv.eq_symm_apply, Fin.ext_iff]
  constructor <;> intro h <;> omega

omit [DecidableEq ι] in
/-- The coordinate of index `j` is not among the first `j`. -/
private theorem symm_notMem_initSeg {j : ℕ} (hj : j < Fintype.card ι) :
    σ.symm ⟨j, hj⟩ ∉ initSeg σ j := by
  simp [initSeg]

open Classical in
/-- The first `j` at which the conditional mean given the first `j` coordinates is at distance at
least `h` from the mean, or the number of coordinates if there is no such `j`. -/
private noncomputable def exitTime (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) (x : ι → Bool) :
    ℕ :=
  Nat.find (p := fun j => Fintype.card ι ≤ j ∨ h ≤ |condOn p (initSeg σ j) f x - bernExp p f|)
    ⟨_, Or.inl le_rfl⟩

/-- The coordinates revealed up to the exit. -/
private noncomputable def exitSet (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) (x : ι → Bool) :
    Finset ι :=
  initSeg σ (exitTime σ p f h x)

/-- The exit time satisfies the exit condition. -/
private theorem exitTime_spec (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) (x : ι → Bool) :
    Fintype.card ι ≤ exitTime σ p f h x ∨
      h ≤ |condOn p (initSeg σ (exitTime σ p f h x)) f x - bernExp p f| := by
  unfold exitTime
  exact Nat.find_spec (p := fun j => Fintype.card ι ≤ j ∨
    h ≤ |condOn p (initSeg σ j) f x - bernExp p f|) _

/-- No index before the exit time satisfies the exit condition. -/
private theorem not_exit_of_lt (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) (x : ι → Bool)
    {j : ℕ} (hj : j < exitTime σ p f h x) :
    ¬(Fintype.card ι ≤ j ∨ h ≤ |condOn p (initSeg σ j) f x - bernExp p f|) := by
  unfold exitTime at hj
  exact Nat.find_min _ hj

/-- The exit time is at most every index satisfying the exit condition. -/
private theorem exitTime_le_of_exit (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) (x : ι → Bool)
    {j : ℕ} (hj : Fintype.card ι ≤ j ∨ h ≤ |condOn p (initSeg σ j) f x - bernExp p f|) :
    exitTime σ p f h x ≤ j := by
  unfold exitTime
  exact Nat.find_min' _ hj

/-- The coordinates revealed up to the exit form a stopping set. -/
private theorem isStoppingSet_exitSet (p : ι → ℝ) (f : (ι → Bool) → ℝ) (h : ℝ) :
    IsStoppingSet (exitSet σ p f h) := by
  intro x y hxy
  have hxy' : ∀ i ∈ initSeg σ (exitTime σ p f h x), x i = y i := hxy
  -- agreement on the coordinates revealed by the exit fixes the conditional means before it
  have hcond : ∀ j ≤ exitTime σ p f h x,
      condOn p (initSeg σ j) f y = condOn p (initSeg σ j) f x := by
    intro j hj
    exact dependsOn_condOn p (initSeg σ j) f fun i hi => (hxy' i (initSeg_mono σ hj hi)).symm
  have hP : ∀ j ≤ exitTime σ p f h x,
      (Fintype.card ι ≤ j ∨ h ≤ |condOn p (initSeg σ j) f y - bernExp p f|) ↔
        (Fintype.card ι ≤ j ∨ h ≤ |condOn p (initSeg σ j) f x - bernExp p f|) := by
    intro j hj
    rw [hcond j hj]
  have hy : exitTime σ p f h y = exitTime σ p f h x := by
    apply le_antisymm
    · exact exitTime_le_of_exit σ p f h y ((hP _ le_rfl).2 (exitTime_spec σ p f h x))
    · by_contra hlt
      push Not at hlt
      exact not_exit_of_lt σ p f h x hlt ((hP _ hlt.le).1 (exitTime_spec σ p f h y))
  unfold exitSet
  rw [hy]

/-- Without an exit all coordinates are revealed. -/
private theorem condOn_exitSet_of_lt {f : (ι → Bool) → ℝ} {h : ℝ} {x : ι → Bool}
    (hx : |condOn p (exitSet σ p f h x) f x - bernExp p f| < h) :
    condOn p (exitSet σ p f h x) f x = f x := by
  have hcard : Fintype.card ι ≤ exitTime σ p f h x := by
    rcases exitTime_spec σ p f h x with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 hx)
  unfold exitSet at hx ⊢
  rw [initSeg_of_le σ hcard, condOn_univ]

/-- At the exit the conditional mean has moved by less than `h + c`. -/
private theorem abs_condOn_exitSet_sub_lt (hp : IsBias p) {f : (ι → Bool) → ℝ} {c h : ℝ}
    (hc : 0 ≤ c) (hh : 0 < h)
    (hf : ∀ x i, |f (Function.update x i true) - f (Function.update x i false)| ≤ c)
    (x : ι → Bool) : |condOn p (exitSet σ p f h x) f x - bernExp p f| < h + c := by
  unfold exitSet
  rcases Nat.eq_zero_or_pos (exitTime σ p f h x) with h0 | hpos
  · rw [h0, initSeg_zero, condOn_empty, sub_self, abs_zero]
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, exitTime σ p f h x = j + 1 := ⟨exitTime σ p f h x - 1, by omega⟩
    have hnot := not_exit_of_lt σ p f h x (show j < exitTime σ p f h x by omega)
    rw [not_or, not_le, not_le] at hnot
    obtain ⟨hcard, hb⟩ := hnot
    rw [hj, initSeg_succ σ hcard]
    have hstep := abs_condOn_insert_sub_le hp hf (symm_notMem_initSeg σ hcard) x
    have key : condOn p (insert (σ.symm ⟨j, hcard⟩) (initSeg σ j)) f x - bernExp p f =
        (condOn p (insert (σ.symm ⟨j, hcard⟩) (initSeg σ j)) f x - condOn p (initSeg σ j) f x) +
          (condOn p (initSeg σ j) f x - bernExp p f) := by ring
    rw [key]
    calc _ ≤ |condOn p (insert (σ.symm ⟨j, hcard⟩) (initSeg σ j)) f x
            - condOn p (initSeg σ j) f x| + |condOn p (initSeg σ j) f x - bernExp p f| :=
          abs_add_le _ _
      _ < h + c := by linarith

end Exit

/-- **Exponential concentration from a uniform variance bound** (the John–Nirenberg argument): if
one coordinate changes `f` by at most `c ≥ 0` and `Var f ≤ θ h²` under every product law, then
`P(|f - E f| ≥ r (h + c)) ≤ θ ^ r`. -/
theorem bernProb_le_pow_of_bernCov_le {f : (ι → Bool) → ℝ} {c h θ : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hf : ∀ x i, |f (Function.update x i true) - f (Function.update x i false)| ≤ c)
    (hvar : ∀ q : ι → ℝ, IsBias q → bernCov q f f ≤ θ * h ^ 2) (r : ℕ) (hp : IsBias p) :
    bernProb p {x | r * (h + c) ≤ |f x - bernExp p f|} ≤ θ ^ r := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    set σ := Fintype.equivFin ι
    set S := exitSet σ p f h
    set m := bernExp p f
    set A : Finset ι → Set (ι → Bool) := fun J => {x | h ≤ |condOn p J f x - m|}
    have hA : ∀ J, DependsOn (· ∈ A J) (J : Set ι) := fun J x y hxy => by
      simp only [A, Set.mem_ofPred_eq, dependsOn_condOn p J f hxy]
    have hθ : 0 ≤ θ := nonneg_of_mul_nonneg_left ((bernCov_self_nonneg hp f).trans (hvar p hp))
      (by positivity)
    have hexit : bernProb p {x | x ∈ A (S x)} ≤ θ := by
      calc bernProb p {x | x ∈ A (S x)}
          = bernProb p {x | h ^ 2 ≤ (condOn p (S x) f x - m) ^ 2} := by
            congr 1
            ext x
            simp only [A, Set.mem_ofPred_eq, ← sq_abs (condOn p (S x) f x - m)]
            exact (pow_le_pow_iff_left₀ hh.le (abs_nonneg _) two_ne_zero).symm
        _ ≤ bernExp p (fun x => (condOn p (S x) f x - m) ^ 2) / h ^ 2 :=
            bernProb_le_bernExp_div hp (fun x => sq_nonneg _) (by positivity)
        _ ≤ bernCov p f f / h ^ 2 := by
            gcongr
            exact bernExp_condOn_stoppingSet_sub_sq_le hp (isStoppingSet_exitSet σ p f h) f
        _ ≤ θ := by
            rw [div_le_iff₀ (by positivity)]
            exact hvar p hp
    have hsub : {x | ((r + 1 : ℕ) : ℝ) * (h + c) ≤ |f x - m|} ⊆
        {x | x ∈ A (S x) ∧ r * (h + c) ≤ |f x - condOn p (S x) f x|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, A] at hx ⊢
      push_cast at hx
      by_cases hex : h ≤ |condOn p (S x) f x - m|
      · refine ⟨hex, ?_⟩
        have h₁ := abs_condOn_exitSet_sub_lt σ hp hc hh hf x
        have h₂ := abs_sub_abs_le_abs_sub (f x - m) (condOn p (S x) f x - m)
        rw [show f x - m - (condOn p (S x) f x - m) = f x - condOn p (S x) f x by ring] at h₂
        nlinarith
      · push Not at hex
        rw [condOn_exitSet_of_lt σ hex] at hex
        have : h ≤ (r + 1) * (h + c) := by nlinarith
        linarith
    calc bernProb p {x | ((r + 1 : ℕ) : ℝ) * (h + c) ≤ |f x - m|}
        ≤ bernProb p {x | x ∈ A (S x) ∧ r * (h + c) ≤ |f x - condOn p (S x) f x|} :=
          bernProb_mono hp hsub
      _ ≤ θ ^ r * bernProb p {x | x ∈ A (S x)} :=
          bernProb_inter_le_mul_of_stoppingSet hp (isStoppingSet_exitSet σ p f h)
            (fun q hq => ih hq) A hA
      _ ≤ θ ^ r * θ := by gcongr
      _ = θ ^ (r + 1) := (pow_succ θ r).symm

/-! ### The second moment on a rare event -/

open MeasureTheory ProbabilityTheory in
/-- **Second moment on a rare event**: if `P(|X| ≥ u) ≤ 4 exp (-u / B)` for all `u ≥ 0`, then
`E[X² 1_A] ≤ B² q (3 - log q)²` for every event `A` of probability `q`. -/
theorem bernExp_indicator_sq_le_of_tail (hp : IsBias p) {X : (ι → Bool) → ℝ} {B : ℝ}
    (hB : 0 < B) (hX : ∀ u, 0 ≤ u → bernProb p {x | u ≤ |X x|} ≤ 4 * Real.exp (-(u / B)))
    (A : Set (ι → Bool)) :
    bernExp p (A.indicator fun x => X x ^ 2) ≤
      B ^ 2 * bernProb p A * (3 - Real.log (bernProb p A)) ^ 2 := by
  let p' : ι → unitInterval := fun i => ⟨p i, hp i⟩
  have hP : ∀ S, bernProb p S = (Measure.pi fun i => Ber(true, false, p' i)).real S :=
    bernProb_eq_measureReal p'
  rw [bernExp_eq_integral p', integral_indicator A.toFinite.measurableSet, hP]
  exact setIntegral_sq_le_of_tail hB (fun u hu => (hP _).symm.trans_le (hX u hu))
    ((hP A).symm.trans_le (bernProb_le_one hp A))

end BernoulliCube
