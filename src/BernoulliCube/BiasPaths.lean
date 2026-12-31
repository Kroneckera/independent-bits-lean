/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths of biases: moving one bias at a time

An expectation on the cube is affine in the bias of each coordinate
(`bernExp_update_bias_eq_endpoints`). Moving the bias of one coordinate to the end point `0` or `1`
at which the expectation is smaller, along a segment, keeps the expectation below its initial value;
doing so for every coordinate joins a bias vector, among the biases under which the expectation
stays at most a given level, to the bias vector of a word, under which the expectation is the value
at the word (`bernExp_ite_word`). See `GUIDE.md`, section 19.

* `exists_bernExp_update_le`, `joinedIn_update`: one coordinate moved to an end point.
* `exists_joinedIn_ite`: **paths to a word**.
-/

@[expose] public section

open Function

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Moving the bias of `i` to one of the end points `0`, `1` does not increase a given
expectation. -/
theorem exists_bernExp_update_le {p : ι → ℝ} (hp : IsBias p) (f : (ι → Bool) → ℝ) (i : ι) :
    ∃ b : Bool, bernExp (Function.update p i (if b then 1 else 0)) f ≤ bernExp p f := by
  have h := bernExp_update_bias_eq_endpoints p f i (p i)
  rw [update_eq_self] at h
  rcases le_total (bernExp (Function.update p i 0) f) (bernExp (Function.update p i 1) f)
    with hle | hle
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hle (hp i).1]
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte]
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 (hp i).2)]

/-- If moving the bias of `i` to `c ∈ [0, 1]` does not increase the expectation of `f`, the
segment from `p` to the moved bias vector stays among the bias vectors under which `f` has
expectation at most `ε`. -/
theorem joinedIn_update {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → ℝ} {ε : ℝ}
    (hpε : bernExp p f ≤ ε) (i : ι) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hcf : bernExp (Function.update p i c) f ≤ bernExp p f) :
    JoinedIn {q | IsBias q ∧ bernExp q f ≤ ε} p (Function.update p i c) := by
  apply JoinedIn.of_segment_subset
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have hz : a • p + b • Function.update p i c = Function.update p i (a * p i + b * c) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, ← add_mul, hab]
  have hp' := bernExp_update_bias_eq_endpoints p f i (p i)
  rw [update_eq_self] at hp'
  have hexp : bernExp (Function.update p i (a * p i + b * c)) f =
      a * bernExp p f + b * bernExp (Function.update p i c) f := by
    rw [bernExp_update_bias_eq_endpoints p f i (a * p i + b * c),
      bernExp_update_bias_eq_endpoints p f i c, hp']
    linear_combination (-bernExp (Function.update p i 0) f) * hab
  rw [hz, Set.mem_ofPred_eq, hexp]
  refine ⟨hp.update i ⟨add_nonneg (mul_nonneg ha (hp i).1) (mul_nonneg hb hc.1),
    (add_le_add (mul_le_of_le_one_right ha (hp i).2) (mul_le_of_le_one_right hb hc.2)).trans
      hab.le⟩, ?_⟩
  calc a * bernExp p f + b * bernExp (Function.update p i c) f
      ≤ a * bernExp p f + b * bernExp p f := by gcongr
    _ = bernExp p f := by rw [← add_mul, hab, one_mul]
    _ ≤ ε := hpε

/-- Induction on a set `s` of coordinates outside which the biases are `0` or `1`: moves the
biases of `s` to end points one at a time. -/
private theorem exists_joinedIn_ite_of_forall_notMem (s : Finset ι) {p : ι → ℝ} (hp : IsBias p)
    {f : (ι → Bool) → ℝ} {ε : ℝ} (hpε : bernExp p f ≤ ε) (hs : ∀ i ∉ s, p i = 0 ∨ p i = 1) :
    ∃ ω : ι → Bool,
      JoinedIn {q | IsBias q ∧ bernExp q f ≤ ε} p fun i => if ω i then 1 else 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨fun i => decide (p i = 1), ?_⟩
    have hword : (fun i => if decide (p i = 1) then (1 : ℝ) else 0) = p := funext fun i => by
      rcases hs i (Finset.notMem_empty i) with h | h <;> simp [h]
    rw [hword]
    exact JoinedIn.refl ⟨hp, hpε⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb⟩ := exists_bernExp_update_le hp f i
    have hc : 0 ≤ (if b then (1 : ℝ) else 0) ∧ (if b then (1 : ℝ) else 0) ≤ 1 := by
      cases b <;> simp
    obtain ⟨ω, hω⟩ := ih (hp.update i hc) (hb.trans hpε) fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · cases b <;> simp
      · rw [update_of_ne hji]
        exact hs j (by simp [hji, hj])
    exact ⟨ω, (joinedIn_update hp hpε i hc hb).trans hω⟩

/-- **Paths to a word.** If `f` has expectation at most `ε` under the bias vector `p`, then `p` is
joined, among the bias vectors under which `f` has expectation at most `ε`, to the bias vector of
some word `ω`, whose coordinates are `0` and `1`. -/
theorem exists_joinedIn_ite {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → ℝ} {ε : ℝ}
    (hpε : bernExp p f ≤ ε) :
    ∃ ω : ι → Bool,
      JoinedIn {q | IsBias q ∧ bernExp q f ≤ ε} p fun i => if ω i then 1 else 0 :=
  exists_joinedIn_ite_of_forall_notMem Finset.univ hp hpε fun i hi => absurd (Finset.mem_univ i) hi

end BernoulliCube
