/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.Basic
public import Tarski.RealAlgebraicGeometry.Semialgebraic.Formula
public import Tarski.ModelTheory.RealClosed.QuantifierElimination
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The Tarski–Seidenberg projection theorem

Let `K` be a real closed ordered field and `R` a commutative ring with a ring map to `K`. The image
of an `R`-semialgebraic subset of `Kⁿ⁺¹` under the projection that forgets one coordinate is
`R`-semialgebraic (`IsSemialgebraicIn.image_init`, `IsSemialgebraicIn.image_tail`).

An `R`-semialgebraic set is the set of a quantifier-free formula `φ` with parameters in `R`
(`IsSemialgebraicIn.exists_isQF_eq_setOf_holds`). Its image forgetting the first coordinate is
the set of `∃ x₀, φ`, which is the set of the quantifier-free formula `qe (∃ x₀, φ)` by
quantifier elimination (`Tarski.Formula.holds_qe`), hence `R`-semialgebraic
(`IsSemialgebraicIn.setOf_holds`). Forgetting the last coordinate reduces to forgetting the first
by a permutation of the coordinates. By induction, forgetting the last `k` coordinates preserves
semialgebraic sets, and so do images under polynomial maps: such an image is the projection of the
graph of the map.

## Main results

* `IsSemialgebraicIn.image_tail`: projection forgetting the first coordinate.
* `IsSemialgebraicIn.image_init`: projection forgetting the last coordinate (**Tarski–Seidenberg**).
* `IsSemialgebraicIn.image_castAdd`: projection forgetting the last `k` coordinates.
* `IsSemialgebraicIn.image_aeval`: images under polynomial maps `Kⁿ → Kᵐ`; for `K = ℝ` this is
  `IsSemialgebraic.image_aeval`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.4,
  Theorem 2.92, and §2.5.1, Theorem 2.94 (quantifier elimination) and its consequence for
  projections.
-/

@[expose] public section

open MvPolynomial Set Tarski

variable {K : Type*} {R : Type*} [CommRing R] {n : ℕ}

namespace IsSemialgebraicIn

/-- Forgetting the last coordinate is forgetting the first after a cyclic permutation of the
coordinates. -/
theorem image_init_eq_image_tail_preimage (s : Set (Fin (n + 1) → K)) :
    (Fin.init : (Fin (n + 1) → K) → Fin n → K) '' s =
      (Fin.tail : (Fin (n + 1) → K) → Fin n → K) ''
        ((fun x : Fin (n + 1) → K => x ∘ finRotate (n + 1)) ⁻¹' s) := by
  have hrot : ∀ (v : Fin n → K) (a : K),
      (Fin.cons a v : Fin (n + 1) → K) ∘ finRotate (n + 1) = Fin.snoc v a :=
    fun v a => (Fin.snoc_eq_cons_rotate v a).symm
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Fin.cons (w (Fin.last n)) (Fin.init w), ?_, Fin.tail_cons _ _⟩
    rwa [mem_preimage, hrot, Fin.snoc_init_self]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, hv, ?_⟩
    beta_reduce
    rw [← Fin.cons_self_tail v, hrot, Fin.init_snoc, Fin.tail_cons]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Algebra R K]

/-- The projection forgetting the first coordinate maps semialgebraic sets to semialgebraic
sets. -/
theorem image_tail {s : Set (Fin (n + 1) → K)} (hs : IsSemialgebraicIn K R s) :
    IsSemialgebraicIn K R ((Fin.tail : (Fin (n + 1) → K) → Fin n → K) '' s) := by
  obtain ⟨φ, c, -, rfl⟩ := hs.exists_isQF_eq_setOf_holds
  convert setOf_holds (K := K) (n := n) (Formula.isQF_qe φ.ex) c using 1
  ext x
  simp only [mem_image, mem_ofPred_eq, Formula.holds_qe, Formula.holds_ex, consEnv_joinEnv]
  exact ⟨fun ⟨w, hw, hx⟩ => ⟨w 0, by rwa [← hx, Fin.cons_self_tail]⟩,
    fun ⟨y, hy⟩ => ⟨_, hy, Fin.tail_cons _ _⟩⟩

/-- **Tarski–Seidenberg**: the projection forgetting the last coordinate maps semialgebraic sets
to semialgebraic sets. -/
theorem image_init {s : Set (Fin (n + 1) → K)} (hs : IsSemialgebraicIn K R s) :
    IsSemialgebraicIn K R ((Fin.init : (Fin (n + 1) → K) → Fin n → K) '' s) := by
  rw [image_init_eq_image_tail_preimage]
  exact (hs.preimage_comp _).image_tail

/-- **Tarski–Seidenberg**: forgetting the last `k` coordinates maps semialgebraic subsets of
`K^(m + k)` to semialgebraic subsets of `Kᵐ`. -/
theorem image_castAdd {m k : ℕ} {s : Set (Fin (m + k) → K)} (hs : IsSemialgebraicIn K R s) :
    IsSemialgebraicIn K R
      ((fun x : Fin (m + k) → K => fun i : Fin m => x (Fin.castAdd k i)) '' s) := by
  induction k with
  | zero =>
    have e : (fun x : Fin (m + 0) → K => fun i : Fin m => x (Fin.castAdd 0 i)) = id := rfl
    rwa [e, image_id]
  | succ k ih =>
    have e : (fun x : Fin (m + (k + 1)) → K => fun i : Fin m => x (Fin.castAdd (k + 1) i)) =
        (fun y : Fin (m + k) → K => fun i : Fin m => y (Fin.castAdd k i)) ∘
          (Fin.init : (Fin (m + k + 1) → K) → Fin (m + k) → K) := rfl
    rw [e, image_comp]
    exact ih hs.image_init

/-- **Images under polynomial maps** `Kⁿ → Kᵐ` of semialgebraic sets are semialgebraic: the image
is the projection of the graph of the map (Tarski–Seidenberg). -/
theorem image_aeval {m : ℕ} {s : Set (Fin n → K)} (hs : IsSemialgebraicIn K R s)
    (f : Fin m → MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R ((fun x : Fin n → K => fun i => aeval x (f i)) '' s) := by
  -- the graph `{(F x, x) : x ∈ s}` in `K^(m + n)`, projected to `Kᵐ`
  let y : (Fin (m + n) → K) → Fin n → K := fun z j => z (Fin.natAdd m j)
  have hG : IsSemialgebraicIn K R
      {z | y z ∈ s ∧ ∀ i, z (Fin.castAdd n i) = aeval (y z) (f i)} := by
    convert (hs.preimage_aeval fun j => X (Fin.natAdd m j)).inter
      (biInter_finset Finset.univ fun i _ => IsSemialgebraicIn.zero
        (X (Fin.castAdd n i) - rename (Fin.natAdd m) (f i))) using 1
    ext z
    simp [y, sub_eq_zero, aeval_rename, Function.comp_def]
  convert hG.image_castAdd using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Fin.append (fun i => aeval x (f i)) x, ⟨by simpa [y] using hx, by simp [y]⟩,
      by simp⟩
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨y z, hz, funext fun i => (hz' i).symm⟩

end IsSemialgebraicIn

/-- **Images of semialgebraic subsets of `ℝⁿ`** under polynomial maps `ℝⁿ → ℝᵐ` are semialgebraic
(Tarski–Seidenberg). -/
theorem IsSemialgebraic.image_aeval [Algebra R ℝ] {m : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic R s) (f : Fin m → MvPolynomial (Fin n) R) :
    IsSemialgebraic R ((fun x : Fin n → ℝ => fun i => aeval x (f i)) '' s) :=
  IsSemialgebraicIn.image_aeval hs f
