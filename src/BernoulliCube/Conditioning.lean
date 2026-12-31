/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import BernoulliCube.Variance

/-!
# Conditioning on revealed coordinates and stopping sets

The conditional expectation `condOn p J f x` of `f` given the coordinates of `x` in `J`
(`BernoulliCube/Fresh`) is the expectation under the biases pinned to the observed bits on `J`
(`condOn_eq_bernExp_piecewise`). For `J ⊆ J'` it is a mean of the conditional expectations given
`J'` (`condOn_eq_bernExp_condOn`); one more coordinate is revealed by fixing it (`condOn_insert`),
and coordinates that `f` does not read may be revealed (`condOn_congr_of_dependsOn`). Conditioning
preserves increasing functions (`monotone_condOn`).

A stopping set (`IsStoppingSet`) decides from the revealed coordinates when to stop, and the
coordinates outside it may be resampled (`bernExp_stoppingSet`). Stopping does not raise the
variance (`bernExp_condOn_stoppingSet_sub_sq_le`), and a tail bound that holds under every product
law may be restarted at a stopping set (`bernProb_inter_le_mul_of_stoppingSet`). See `GUIDE.md`,
section 17.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-! ### Conditioning on a set of coordinates -/

omit [Fintype ι] in
/-- Pinning the coordinates of `J` to the bits of `x` keeps the biases in `[0, 1]`. -/
theorem IsBias.piecewise_bitInd (hp : IsBias p) (J : Finset ι) (x : ι → Bool) :
    IsBias (J.piecewise (fun i => bitInd (x i)) p) := by
  intro i
  by_cases hi : i ∈ J
  · rw [Finset.piecewise_eq_of_mem J _ _ hi]
    exact ⟨bitInd_nonneg _, bitInd_le_one _⟩
  · rw [Finset.piecewise_eq_of_notMem J _ _ hi]
    exact hp i

/-- Pinning the bias of `i` to the bit `x i` is the same as restricting `f` to the coordinate `i`
fixed at `x i`. -/
private theorem bernExp_update_bit (q : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι)
    (x : ι → Bool) :
    bernExp (Function.update q i (bitInd (x i))) f =
      bernExp q (fun z => f (Function.update z i (x i))) := by
  rw [bernExp_split (Function.update q i (bitInd (x i))) f i, Function.update_self,
    bernExp_update_bias q f i _ true, bernExp_update_bias q f i _ false]
  cases h : x i <;> simp

/-- Conditioning on `insert i T` is conditioning on `T` with the coordinate `i` fixed. -/
theorem condOn_insert (p : ι → ℝ) (i : ι) (T : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p (insert i T) f x = condOn p T (fun y => f (Function.update y i (x i))) x := by
  simp only [condOn_apply, Finset.piecewise_insert]

/-- **Conditioning is a change of biases**: the conditional expectation given the coordinates in
`J` is the expectation under the biases pinned to the bits of `x` on `J`. -/
theorem condOn_eq_bernExp_piecewise (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : condOn p J f x = bernExp (J.piecewise (fun i => bitInd (x i)) p) f := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp only [condOn_apply, Finset.piecewise_empty]
  | insert i J hi ih =>
    rw [condOn_insert, ih, Finset.piecewise_insert]
    exact (bernExp_update_bit _ f i x).symm

/-- Conditioning on all coordinates changes nothing. -/
@[simp]
theorem condOn_univ (p : ι → ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p univ f x = f x := by
  simp only [condOn_apply, Finset.piecewise_univ, bernExp_const]

/-- Conditioning on no coordinate gives the expectation. -/
@[simp]
theorem condOn_empty (p : ι → ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p ∅ f x = bernExp p f := by
  simp only [condOn_apply, Finset.piecewise_empty]

/-- Conditioning preserves increasing functions. -/
theorem monotone_condOn (hp : IsBias p) (J : Finset ι) {f : (ι → Bool) → ℝ}
    (hf : Monotone f) : Monotone (condOn p J f) := fun _ _ hx =>
  bernExp_mono hp fun _ => hf (J.piecewise_le_piecewise hx le_rfl)

/-- A function of the other coordinates, conditioned on any set, still ignores the coordinate
`i`. -/
theorem condOn_update_of_forall {i : ι} {T : Finset ι} {f : (ι → Bool) → ℝ}
    (hf : ∀ y b, f (Function.update y i b) = f y) (x : ι → Bool) (b : Bool) :
    condOn p T f (Function.update x i b) = condOn p T f x := by
  refine bernExp_congr p fun y => ?_
  rw [← hf _ false, ← hf (T.piecewise x y) false]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · by_cases hjT : j ∈ T <;> simp [hj, hjT]

/-- The conditional mean is the mean over the two values of a bit that has not been read. -/
theorem condOn_split (p : ι → ℝ) {K : Finset ι} {j : ι} (hj : j ∉ K)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : condOn p K f x =
      p j * condOn p K (fun y => f (Function.update y j true)) x +
        (1 - p j) * condOn p K (fun y => f (Function.update y j false)) x := by
  have h : ∀ (y : ι → Bool) b, K.piecewise x (Function.update y j b) =
      Function.update (K.piecewise x y) j b := fun y b => by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [hj]
    · by_cases hiK : i ∈ K <;> simp [hi, hiK]
  simp only [condOn_apply]
  rw [bernExp_split p _ j]
  simp only [h]

/-- Conditioning commutes with subtracting a constant. -/
theorem condOn_sub_const (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ) (c : ℝ)
    (x : ι → Bool) : condOn p J (fun y => f y - c) x = condOn p J f x - c := by
  rw [condOn_apply, condOn_apply, bernExp_sub, bernExp_const]

/-- **Jensen's inequality** for the conditional expectation. -/
theorem sq_condOn_le (hp : IsBias p) (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p J f x ^ 2 ≤ condOn p J (fun y => f y ^ 2) x := by
  simp only [condOn_apply]
  have h := bernExp_mul_sq_le hp (fun _ => (1 : ℝ)) (fun y => f (J.piecewise x y))
  simp only [one_mul, one_pow, bernExp_const] at h
  exact h

/-- A factor that reads only the coordinates in `J` may be taken out of the conditional
expectation given `J`. -/
theorem condOn_mul_of_dependsOn (p : ι → ℝ) (J : Finset ι) {g : (ι → Bool) → ℝ}
    (hg : DependsOn g (J : Set ι)) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p J (fun y => g y * f y) x = g x * condOn p J f x := by
  have hgx : ∀ y, g (J.piecewise x y) = g x := fun y =>
    hg fun i hi => Finset.piecewise_eq_of_mem J _ _ hi
  simp only [condOn_apply, hgx, bernExp_const_mul]

/-- **Tower property** for two sets `J ⊆ J'` of revealed coordinates: the conditional expectation
given `J` is the mean of the conditional expectation given `J'` when the coordinates outside `J` are
resampled. -/
theorem condOn_eq_bernExp_condOn (p : ι → ℝ) {J J' : Finset ι} (h : J ⊆ J')
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p J f x = bernExp p fun y => condOn p J' f (J.piecewise x y) := by
  rw [condOn_apply, ← bernExp_condOn p J']
  refine bernExp_congr p fun y => bernExp_congr p fun z => congrArg f (funext fun i => ?_)
  by_cases hi : i ∈ J
  · simp [hi, h hi]
  · by_cases hi' : i ∈ J' <;> simp [hi, hi']

/-- Let `f` read only the coordinates in `T`. Revealing coordinates outside `T` in addition to those
in `J` does not change the conditional expectation of `f`. -/
theorem condOn_congr_of_dependsOn (p : ι → ℝ) {J J' : Finset ι} {f : (ι → Bool) → ℝ} {T : Set ι}
    (hf : DependsOn f T) (h : J ⊆ J') (hT : ∀ i ∈ J', i ∈ T → i ∈ J) {x z : ι → Bool}
    (hz : ∀ i ∈ J, z i = x i) : condOn p J' f z = condOn p J f x := by
  refine bernExp_congr p fun y => hf fun i hi => ?_
  by_cases hiJ : i ∈ J
  · simp [hiJ, h hiJ, hz i hiJ]
  · simp [hiJ, show i ∉ J' from fun h' => hiJ (hT i h' hi)]

omit [Fintype ι] in
/-- Changing the value of one coordinate of `f` by at most `c` in each direction. -/
private theorem abs_sub_update_bool_le {f : (ι → Bool) → ℝ} {c : ℝ}
    (hf : ∀ x i, |f (Function.update x i true) - f (Function.update x i false)| ≤ c)
    (w : ι → Bool) (i : ι) (a b : Bool) :
    |f (Function.update w i a) - f (Function.update w i b)| ≤ c := by
  cases a <;> cases b
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans (hf w i)
  · rw [abs_sub_comm]; exact hf w i
  · exact hf w i
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans (hf w i)

/-- If one coordinate changes `f` by at most `c`, then revealing one more coordinate changes the
conditional expectation by at most `c`. -/
theorem abs_condOn_insert_sub_le (hp : IsBias p) {f : (ι → Bool) → ℝ} {c : ℝ}
    (hf : ∀ x i, |f (Function.update x i true) - f (Function.update x i false)| ≤ c)
    {J : Finset ι} {i : ι} (hi : i ∉ J) (x : ι → Bool) :
    |condOn p (insert i J) f x - condOn p J f x| ≤ c := by
  have key : ∀ y, |f ((insert i J).piecewise x y) - f (J.piecewise x y)| ≤ c := by
    intro y
    have hz : (insert i J).piecewise x y = Function.update (J.piecewise x y) i (x i) := by
      rw [Finset.piecewise_insert]
    have hz' : J.piecewise x y = Function.update (J.piecewise x y) i (y i) := by
      rw [eq_comm, Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem J _ _ hi]
    rw [hz, congrArg f hz']
    exact abs_sub_update_bool_le hf _ i _ _
  rw [condOn_apply, condOn_apply, ← bernExp_sub]
  exact (abs_bernExp_le hp (fun y => key y)).trans (bernExp_const p c).le

/-! ### Stopping sets -/

/-- **Stopping does not raise the variance**: the conditional mean given a stopping set deviates
from the mean by at most the standard deviation in mean square. -/
theorem bernExp_condOn_stoppingSet_sub_sq_le (hp : IsBias p) {S : (ι → Bool) → Finset ι}
    (hS : IsStoppingSet S) (f : (ι → Bool) → ℝ) :
    bernExp p (fun x => (condOn p (S x) f x - bernExp p f) ^ 2) ≤ bernCov p f f := by
  have hpt : ∀ x, (condOn p (S x) f x - bernExp p f) ^ 2 ≤
      condOn p (S x) (fun y => (f y - bernExp p f) ^ 2) x := by
    intro x
    rw [← condOn_sub_const p (S x) f (bernExp p f) x]
    exact sq_condOn_le hp (S x) (fun y => f y - bernExp p f) x
  calc bernExp p (fun x => (condOn p (S x) f x - bernExp p f) ^ 2)
      ≤ bernExp p (fun x => condOn p (S x) (fun y => (f y - bernExp p f) ^ 2) x) :=
        bernExp_mono hp hpt
    _ = bernExp p (fun y => (f y - bernExp p f) ^ 2) :=
        (bernExp_stoppingSet p hS (fun _ y => (f y - bernExp p f) ^ 2)).symm
    _ = bernCov p f f := (bernCov_self_eq_bernExp_sub_sq p f).symm

open Classical in
/-- Conditioning on `J` a product of the indicator of `A` and of the deviation event of `f` from its
conditional mean is at most `θ` times the indicator of `A`, provided every product law gives the
deviation `t` probability at most `θ`. -/
private theorem condOn_indicator_mul_le (hp : IsBias p) {f : (ι → Bool) → ℝ} {t θ : ℝ}
    (hf : ∀ q : ι → ℝ, IsBias q → bernProb q {x | t ≤ |f x - bernExp q f|} ≤ θ)
    (J : Finset ι) (A : Set (ι → Bool)) (hA : DependsOn (· ∈ A) (J : Set ι)) (x : ι → Bool) :
    condOn p J (fun y => (if y ∈ A then (1 : ℝ) else 0) *
      (if t ≤ |f y - condOn p J f y| then 1 else 0)) x ≤ θ * (if x ∈ A then 1 else 0) := by
  have hwin : ∀ y, condOn p J f (J.piecewise x y) = condOn p J f x := fun y =>
    dependsOn_condOn p J f (fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi)
  have hAy : ∀ y, (J.piecewise x y ∈ A) = (x ∈ A) := fun y =>
    hA (fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi)
  have hfac : condOn p J (fun y => (if y ∈ A then (1 : ℝ) else 0) *
      (if t ≤ |f y - condOn p J f y| then 1 else 0)) x =
      (if x ∈ A then (1 : ℝ) else 0) *
        condOn p J (fun z => if t ≤ |f z - condOn p J f x| then 1 else 0) x := by
    rw [condOn_apply, condOn_apply, ← bernExp_const_mul]
    refine bernExp_congr p fun y => ?_
    simp only [hAy, hwin]
  rw [hfac, condOn_eq_bernExp_piecewise p J
    (fun z => if t ≤ |f z - condOn p J f x| then 1 else 0) x, condOn_eq_bernExp_piecewise p J f x]
  have hq := bernExp_ite_one (J.piecewise (fun i => bitInd (x i)) p)
    (fun z => t ≤ |f z - bernExp (J.piecewise (fun i => bitInd (x i)) p) f|)
  have hbound := hf _ (hp.piecewise_bitInd J x)
  rw [hq]
  split_ifs with hx
  · linarith
  · linarith

/-- **Restart at a stopping set**: if every product law gives the deviation `t` probability at
most `θ`, then the deviation `t` from the conditional mean after a stopping set, on the event `A`
of the revealed coordinates, has probability at most `θ P(A)`. -/
theorem bernProb_inter_le_mul_of_stoppingSet (hp : IsBias p) {S : (ι → Bool) → Finset ι}
    (hS : IsStoppingSet S) {f : (ι → Bool) → ℝ} {t θ : ℝ}
    (hf : ∀ q : ι → ℝ, IsBias q → bernProb q {x | t ≤ |f x - bernExp q f|} ≤ θ)
    (A : Finset ι → Set (ι → Bool)) (hA : ∀ J, DependsOn (· ∈ A J) (J : Set ι)) :
    bernProb p {x | x ∈ A (S x) ∧ t ≤ |f x - condOn p (S x) f x|} ≤
      θ * bernProb p {x | x ∈ A (S x)} := by
  classical
  set Φ : Finset ι → (ι → Bool) → ℝ := fun J y =>
    (if y ∈ A J then (1 : ℝ) else 0) * (if t ≤ |f y - condOn p J f y| then 1 else 0) with hΦ
  have hleft : bernProb p {x | x ∈ A (S x) ∧ t ≤ |f x - condOn p (S x) f x|} =
      bernExp p (fun x => Φ (S x) x) := by
    rw [bernProb_def]
    refine bernExp_congr p fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hΦ]
    by_cases h1 : x ∈ A (S x) <;> by_cases h2 : t ≤ |f x - condOn p (S x) f x| <;>
      simp [h1, h2]
  have hpt : ∀ x, condOn p (S x) (Φ (S x)) x ≤ θ * (if x ∈ A (S x) then 1 else 0) :=
    fun x => condOn_indicator_mul_le hp hf (S x) (A (S x)) (hA (S x)) x
  calc bernProb p {x | x ∈ A (S x) ∧ t ≤ |f x - condOn p (S x) f x|}
      = bernExp p (fun x => Φ (S x) x) := hleft
    _ = bernExp p (fun x => condOn p (S x) (Φ (S x)) x) := bernExp_stoppingSet p hS Φ
    _ ≤ bernExp p (fun x => θ * (if x ∈ A (S x) then (1 : ℝ) else 0)) :=
        bernExp_mono hp hpt
    _ = θ * bernProb p {x | x ∈ A (S x)} := by
        rw [bernExp_const_mul]
        exact congrArg (θ * ·) (bernExp_ite_one p (fun x => x ∈ A (S x)))

end BernoulliCube
