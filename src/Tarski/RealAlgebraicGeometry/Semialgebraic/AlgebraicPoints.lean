/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.TarskiSeidenberg
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Semialgebraic sets defined over `ℚ` have algebraic points

A nonempty `ℚ`-semialgebraic subset of `ℝⁿ` contains a point whose coordinates are algebraic over
`ℚ` (`IsSemialgebraic.exists_mem_forall_isAlgebraic`).

The proof is by induction on `n`, through the projection theorem. The projection of `s` forgetting
the last coordinate is a nonempty `ℚ`-semialgebraic subset of `ℝⁿ⁻¹`
(`IsSemialgebraicIn.image_init`), so it has a point `a` with algebraic coordinates. The fibre of `s`
over `a` is a nonempty subset of the line, semialgebraic over the field of real algebraic numbers
(`IsSemialgebraicIn.fibre_snoc`). Such a subset of the line contains an algebraic point
(`IsSemialgebraicIn.exists_mem_isAlgebraic_of_fin_one`): either a point of the set is a root of a
nonzero polynomial with algebraic coefficients, hence algebraic, or the set contains an open
interval, hence a rational point.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1
  (Theorem 2.98, the Tarski–Seidenberg principle; only its consequence for algebraic points is
  proved here, directly from the projection theorem).
-/

@[expose] public section

open MvPolynomial Set

namespace IsSemialgebraicIn

/-- A nonempty subset of the line that is semialgebraic over the real algebraic numbers contains
an algebraic point. -/
theorem exists_mem_isAlgebraic_of_fin_one {s : Set (Fin 1 → ℝ)}
    (hs : IsSemialgebraicIn ℝ (algebraicClosure ℚ ℝ) s) (hne : s.Nonempty) :
    ∃ y ∈ s, IsAlgebraic ℚ (y 0) := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨l, rfl⟩ := hs.exists_eq_biUnion_basicSet
  obtain ⟨⟨e, qs⟩, hmem, hyb⟩ := Set.mem_iUnion₂.mp hy
  -- the one-variable translation: `aeval z p = Polynomial.aeval (z 0) (g p)`
  let g : MvPolynomial (Fin 1) (algebraicClosure ℚ ℝ) → Polynomial (algebraicClosure ℚ ℝ) :=
    fun p => MvPolynomial.aeval (fun _ => Polynomial.X) p
  have hg : ∀ (p : MvPolynomial (Fin 1) (algebraicClosure ℚ ℝ)) (z : Fin 1 → ℝ),
      aeval z p = Polynomial.aeval (z 0) (g p) := fun p z => by
    rw [comp_aeval_apply, Polynomial.aeval_X]
    exact congrArg (aeval · p) (funext fun i => congrArg z (Subsingleton.elim i 0))
  by_cases h0 : g e = 0
  · -- the equation is trivial on the line: the set contains an open interval
    have hU : IsOpen {t : ℝ | ∀ q ∈ qs, 0 < Polynomial.aeval t (g q)} := by
      simp only [Set.ofPred_forall]
      exact qs.finite_toSet.isOpen_biInter fun q _ =>
        isOpen_lt continuous_const (Polynomial.continuous_aeval _)
    have hyU : y 0 ∈ {t : ℝ | ∀ q ∈ qs, 0 < Polynomial.aeval t (g q)} := fun q hq => by
      rw [← hg q y]
      exact (mem_basicSet.mp hyb).2 q hq
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hU ⟨y 0, hyU⟩
    refine ⟨fun _ => (r : ℝ), Set.mem_iUnion₂.mpr ⟨(e, qs), hmem, mem_basicSet.mpr ⟨?_, ?_⟩⟩,
      isAlgebraic_ratCast ℚ r⟩
    · rw [hg e, h0, map_zero]
    · exact fun q hq => (hg q _).symm ▸ hr q hq
  · -- a root of the nonzero polynomial `g e` is algebraic over the algebraic closure, hence over ℚ
    have h1 : Polynomial.aeval (y 0) (g e) = 0 := (hg e y).symm.trans (mem_basicSet.mp hyb).1
    have hK : IsAlgebraic (algebraicClosure ℚ ℝ) (y 0) := ⟨g e, h0, h1⟩
    exact ⟨y, Set.mem_iUnion₂.mpr ⟨(e, qs), hmem, hyb⟩, IsAlgebraic.restrictScalars (R := ℚ) hK⟩

/-- The fibre of a `ℚ`-semialgebraic subset of `ℝⁿ⁺¹` over a point with algebraic coordinates is
semialgebraic over the real algebraic numbers. -/
theorem fibre_snoc {n : ℕ} {s : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraicIn ℝ ℚ s)
    {a : Fin n → ℝ} (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    IsSemialgebraicIn ℝ (algebraicClosure ℚ ℝ)
      {y : Fin 1 → ℝ | (Fin.snoc a (y 0) : Fin (n + 1) → ℝ) ∈ s} := by
  let b : Fin n → algebraicClosure ℚ ℝ := fun i => ⟨a i, mem_algebraicClosure_iff.mpr (ha i)⟩
  let f : Fin (n + 1) → MvPolynomial (Fin 1) (algebraicClosure ℚ ℝ) :=
    Fin.snoc (fun i => C (b i)) (X 0)
  have key : ∀ y : Fin 1 → ℝ, (fun i => aeval y (f i)) = Fin.snoc a (y 0) := by
    intro y
    funext i
    induction i using Fin.lastCases with
    | last => simp [f, aeval_X]
    | cast j => simp [f, b]
  simpa only [Set.preimage, key] using (hs.of_isScalarTower (algebraicClosure ℚ ℝ)).preimage_aeval f

end IsSemialgebraicIn

/-- **Algebraic points**: a nonempty `ℚ`-semialgebraic subset of `ℝⁿ` contains a point whose
coordinates are algebraic over `ℚ`. -/
theorem IsSemialgebraic.exists_mem_forall_isAlgebraic {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic ℚ s) (hne : s.Nonempty) : ∃ x ∈ s, ∀ i, IsAlgebraic ℚ (x i) := by
  induction n with
  | zero => exact hne.imp fun x hx => ⟨hx, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, ⟨x, hx, rfl⟩, ha⟩ := ih hs.image_init (hne.image _)
    obtain ⟨y, hy, hyalg⟩ := (hs.fibre_snoc ha).exists_mem_isAlgebraic_of_fin_one
      ⟨fun _ => x (Fin.last n), by simpa [Fin.snoc_init_self] using hx⟩
    refine ⟨Fin.snoc (Fin.init x) (y 0), hy, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa using hyalg
    | cast j => simpa using ha j
