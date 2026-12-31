/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import BernoulliCube.Product

/-!
# Mixed laws over a stopping set

Let `S` be a stopping set. A word drawn with the biases `p` on `S` and `q` off `S` has the weight
`∏_{i ∈ S ω} p(ωᵢ) ∏_{i ∉ S ω} q(ωᵢ)`, where `S ω` is read on the word itself. See `GUIDE.md`,
section 20.

* `bernExp_piecewise_bias`: biases `p` on a fixed set `J` and `q` off `J` integrate in two steps.
* `IsStoppingSet.bernExp_mul`: `E[f g] = E[E[f ∣ S] g]` for a factor `g` known from `S`.
* `IsStoppingSet.bernExp_condOn`: the mixed law of a stopping set.
* `IsStoppingSet.bernExp_eq_sum_of_forall`: a function decided by the stopping set does not see the
  biases `q`.
* `IsStoppingSet.bernExp_piecewise_sup`: **the hybrid law**. For independent words `x` and `y`, the
  word equal to `x` on `S x` and to `x ⊔ y` elsewhere has the mixed law.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Piecewise biases**: the biases `p` on `J` and `q` off `J` integrate first the coordinates of
`J` under `p`, then the others under `q`. -/
theorem bernExp_piecewise_bias (J : Finset ι) (p q : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (J.piecewise p q) f = bernExp p fun x => bernExp q fun z => f (J.piecewise x z) := by
  have hglue : ∀ a b a' b', J.piecewise (glue (J : Set ι) a b) (glue (J : Set ι) a' b') =
      glue (J : Set ι) a b' := fun a b a' b' => funext fun i => by
    by_cases hi : i ∈ J <;> simp [hi]
  have hp : (fun i : {i // i ∈ (J : Set ι)} => J.piecewise p q i) =
      fun i : {i // i ∈ (J : Set ι)} => p i :=
    funext fun i => piecewise_eq_of_mem _ _ _ i.property
  have hq : (fun i : {i // i ∉ (J : Set ι)} => J.piecewise p q i) =
      fun i : {i // i ∉ (J : Set ι)} => q i :=
    funext fun i => piecewise_eq_of_notMem _ _ _ i.property
  rw [bernExp_block (J : Set ι), bernExp_block (J : Set ι) p, hp, hq]
  simp only [bernExp_block (J : Set ι) q fun z => f (J.piecewise _ z), hglue, bernExp_const]

namespace IsStoppingSet

variable {S : (ι → Bool) → Finset ι}

/-- A factor `g` that is known from a stopping set comes out of the conditional mean:
`E[f g] = E[E[f ∣ S] g]`. -/
theorem bernExp_mul (hS : IsStoppingSet S) (p : ι → ℝ) (f : (ι → Bool) → ℝ)
    {g : (ι → Bool) → ℝ} (hg : ∀ x y, g ((S x).piecewise x y) = g x) :
    bernExp p (fun x => f x * g x) = bernExp p fun x => condOn p (S x) f x * g x := by
  refine (bernExp_stoppingSet p hS fun _ x => f x * g x).trans (bernExp_congr p fun x => ?_)
  simp only [condOn_apply, hg, mul_comm _ (g x), bernExp_const_mul]

/-- **The mixed law of a stopping set**: drawing `x` with the biases `p`, then the coordinates
outside the stopping set `S x` afresh with the biases `q`, gives the word `ω` with the weight of
the biases `p` on `S ω` and `q` elsewhere. -/
theorem bernExp_condOn (hS : IsStoppingSet S) (p q : ι → ℝ) (F : (ι → Bool) → ℝ) :
    (bernExp p fun x => condOn q (S x) F x) =
      ∑ ω, bernWeight ((S ω).piecewise p q) ω * F ω := by
  have hJ : ∀ J : Finset ι, bernExp p (fun x => if S x = J then condOn q J F x else 0) =
      ∑ ω, bernWeight (J.piecewise p q) ω * (if S ω = J then F ω else 0) := fun J => by
    refine Eq.trans (bernExp_congr p fun x => ?_)
      (bernExp_piecewise_bias J p q fun ω => if S ω = J then F ω else 0).symm
    simp only [hS.piecewise_eq_iff]
    split_ifs
    · exact condOn_apply q J F x
    · exact (bernExp_const q 0).symm
  calc bernExp p (fun x => condOn q (S x) F x)
      = ∑ J : Finset ι, bernExp p (fun x => if S x = J then condOn q J F x else 0) := by
        rw [← bernExp_finset_sum]
        exact bernExp_congr p fun x => by simp
    _ = ∑ ω, bernWeight ((S ω).piecewise p q) ω * F ω := by
        rw [sum_congr rfl fun J _ => hJ J, sum_comm]
        simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]

/-- A function decided by a stopping set has the same mean under the mixed law. -/
theorem bernExp_eq_sum_of_forall (hS : IsStoppingSet S) (p q : ι → ℝ) {F : (ι → Bool) → ℝ}
    (hF : ∀ x y, (∀ i ∈ S x, x i = y i) → F y = F x) :
    bernExp p F = ∑ ω, bernWeight ((S ω).piecewise p q) ω * F ω := by
  rw [← hS.bernExp_condOn p q F]
  refine bernExp_congr p fun x => ?_
  rw [condOn_apply, ← bernExp_const q (F x)]
  exact bernExp_congr q fun y =>
    (hF x _ fun i hi => (piecewise_eq_of_mem _ _ _ hi).symm).symm

/-- **The hybrid law over a stopping set.** For `x` of bias `p` and an independent `y` of bias `q`,
the word equal to `x` on `S x` (read on the lower word `x`) and to `x ⊔ y` elsewhere has the mixed
law: bias `p` on `S ω` and the bias `1 - (1 - p)(1 - q)` of `x ⊔ y` elsewhere. -/
theorem bernExp_piecewise_sup (hS : IsStoppingSet S) (p q : ι → ℝ) (F : (ι → Bool) → ℝ) :
    (bernExp p fun x => bernExp q fun y => F ((S x).piecewise x (x ⊔ y))) =
      ∑ ω, bernWeight ((S ω).piecewise p fun i => 1 - (1 - p i) * (1 - q i)) ω * F ω := by
  have hpt : ∀ (J : Finset ι) (x z y : ι → Bool),
      J.piecewise (J.piecewise x z) (J.piecewise x z ⊔ y) = J.piecewise x (z ⊔ y) :=
    fun J x z y => funext fun i => by by_cases hi : i ∈ J <;> simp [hi]
  rw [← hS.bernExp_condOn, bernExp_stoppingSet p hS
    fun J x => bernExp q fun y => F (J.piecewise x (x ⊔ y))]
  refine bernExp_congr p fun x => ?_
  simp only [condOn_apply, hpt]
  exact (bernExp_sup p q fun w => F ((S x).piecewise x w)).symm

end IsStoppingSet

end BernoulliCube
