/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.ContinuousOn
public import ComputableAnalysis.Computability.Real.PolygonApprox
public import ComputableAnalysis.Computability.Real.PolygonCompare

/-!
# Computable continuous functions: Lipschitz functions, bounds and quotients

Three constructions of codes computing functions by polygons on the certified intervals of a
name of an effectively open set `O ⊆ [0, 1]`.

* A family of functions with computable rational values at rational points and computable
  Lipschitz constants on the rational closed intervals inside `O` is computable continuous,
  uniformly in the parameter: the polygons are interpolations at equally spaced points.
* From a code computing `g`, a search finds `n` with `2⁻ⁿ ≤ g` on every certified interval on
  which `g` is positive, and `n` with `|g| ≤ 2ⁿ` on every certified interval. The search tests a
  polygon approximation against a rational bound, which is decidable; it halts because `g` is
  continuous on the compact interval.
* From codes computing `f` and `g`, with `g` positive on the certified intervals, a computable
  operation gives a code computing `f / g`: approximations of `f` and `g` to a precision found
  from the bounds give a quotient of polygons, which is Lipschitz on the interval with a computable
  constant and is interpolated in turn.

## Main statements

* `exists_computable_isComputableContinuousFor_of_lipschitz`.
* `IsComputableContinuousFor.exists_partrec_lowerBound`,
  `IsComputableContinuousFor.exists_partrec_upperBound`.
* `IsComputableContinuousFor.exists_computable₂_div`.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000, §6.1 (computable real functions;
  Lipschitz functions with computable values; computable bounds on compact sets), §4.3
  (arithmetic, division by a function bounded away from `0`).
-/

@[expose] public section

open Set Filter Topology
open Nat.Partrec (Code)

/-- **Lipschitz functions with computable rational values are computable continuous**, for every
name of `O`, uniformly in a parameter: a family `f a` with computable rational approximations at
the rational points of `O` and with computable Lipschitz constants on the rational closed
intervals inside `O`. -/
theorem exists_computable_isComputableContinuousFor_of_lipschitz {α : Type*} [Primcodable α]
    {cO : Code} {O : Set ℝ} (hO : IsUnitOpenName cO O) {f : α → ℝ → ℝ} {g : α → ℚ → ℕ → ℚ}
    (hg : Computable fun x : α × ℚ × ℕ => g x.1 x.2.1 x.2.2)
    (hgf : ∀ a (x : ℚ), (x : ℝ) ∈ O → ∀ k, |(g a x k : ℝ) - f a x| ≤ ((2 : ℝ) ^ k)⁻¹)
    {L : α → ℚ × ℚ → ℕ} (hL : Computable fun x : α × (ℚ × ℚ) => L x.1 x.2)
    (hfL : ∀ a (J : ℚ × ℚ), Icc (J.1 : ℝ) J.2 ⊆ O →
      LipschitzOnWith (L a J) (f a) (Icc (J.1 : ℝ) J.2)) :
    ∃ h : α → Code, Computable h ∧ ∀ a, IsComputableContinuousFor cO (h a) (f a) := by
  -- the approximation problem with the interval as a further parameter
  let s' : α × (ℚ × ℚ) → Set ℝ := fun b =>
    {x | x ∈ Icc (b.2.1 : ℝ) b.2.2 ∧ Icc (b.2.1 : ℝ) b.2.2 ⊆ O}
  have hpr : Computable fun x : (α × (ℚ × ℚ)) × ℚ × ℕ => (x.1.1, x.2) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hg0 := hg.comp hpr
  have hg' : Computable fun x : (α × (ℚ × ℚ)) × ℚ × ℕ => g x.1.1 x.2.1 x.2.2 := hg0
  obtain ⟨P, hP, hPf⟩ := RatPolygon.exists_computable_approx (α := α × (ℚ × ℚ))
    (f := fun b => f b.1) (s := s') (g := fun b => g b.1)
    hg' (fun b x hx k => hgf b.1 x (hx.2 hx.1) k) (L := fun b => L b.1 b.2) hL
    (fun b x hx y hy => hfL b.1 b.2 hx.2 hx.1 hy.1)
  have hq : Computable fun x : α × (ℚ × ℚ) × List ℕ × ℕ => ((x.1, x.2.1), x.2.1, x.2.2.2) :=
    (Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      ((Computable.fst.comp Computable.snd).pair
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hp0 := (hP.comp hq).partrec
  have hp : Partrec₂ fun (a : α) (y : (ℚ × ℚ) × List ℕ × ℕ) =>
      (P (a, y.1) y.1 y.2.2 : Part RatPolygon) := hp0
  refine exists_computable_isComputableContinuousFor_of_partrec (cO := fun _ => cO) hp
    fun a J F k hJF => ⟨P (a, J) J k, Part.mem_some _, ?_⟩
  have hJO : Icc (J.1 : ℝ) J.2 ⊆ O := hJF.subset hO
  have hJs : Icc (J.1 : ℝ) J.2 ⊆ s' (a, J) := fun x hx => ⟨hx, hJO⟩
  exact hPf (a, J) J k hJF.2.1 hJs

/-- The test of the search for a lower bound, on `((P, J), n)`: the polygon `P` is valid and
`2⁻ⁿ + 2⁻⁽ⁿ⁺²⁾ ≤ P` on `J`, written as an instance of `RatPolygon.primrecPred_forall_le_add`. -/
private def LowerBoundTest (x : (RatPolygon × (ℚ × ℚ)) × ℕ) : Prop :=
  x.1.1.IsValid ∧ x.1.1.IsValid ∧ ∀ y ∈ Icc (x.1.2.1 : ℝ) x.1.2.2,
    ((((2 : ℚ) ^ x.2)⁻¹ + ((2 : ℚ) ^ (x.2 + 2))⁻¹ : ℚ) : ℝ) ≤
      ((1 : ℚ) : ℝ) * x.1.1.eval y + ((0 : ℚ) : ℝ) * x.1.1.eval y

/-- The test of the search for a lower bound is primitive recursive. -/
private theorem primrecPred_lowerBoundTest : PrimrecPred LowerBoundTest := by
  have hP : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have hJ : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.2 := Primrec.snd
  have hn2 : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.2 + 2 :=
    Primrec.nat_add.comp hn (Primrec.const 2)
  have hc0 := Primrec.rat_add.comp (Primrec.rat_inv_two_pow.comp hn)
    (Primrec.rat_inv_two_pow.comp hn2)
  have hc : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ =>
      ((2 : ℚ) ^ x.2)⁻¹ + ((2 : ℚ) ^ (x.2 + 2))⁻¹ := hc0
  have hf0 := (hP.pair hP).pair (hJ.pair ((Primrec.const (1 : ℚ)).pair
    ((Primrec.const (0 : ℚ)).pair hc)))
  have hf : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ =>
      ((x.1.1, x.1.1), x.1.2, (1 : ℚ), (0 : ℚ), ((2 : ℚ) ^ x.2)⁻¹ + ((2 : ℚ) ^ (x.2 + 2))⁻¹) :=
    hf0
  exact (RatPolygon.primrecPred_forall_le_add.comp hf).of_eq fun x => Iff.rfl

/-- **Positive lower bounds are found by search**: from a code computing `g` on the certified
intervals of a name, a partial computable search finds `n` with `2⁻ⁿ ≤ g` on every certified
interval on which `g` is positive. -/
theorem IsComputableContinuousFor.exists_partrec_lowerBound :
    ∃ m : Code → (ℚ × ℚ) × List ℕ →. ℕ, Partrec₂ m ∧
      ∀ (cO cg : Code) (g : ℝ → ℝ) (J : ℚ × ℚ) (F : List ℕ),
        IsComputableContinuousFor cO cg g → IsCertifiedInterval cO J F →
          (∀ x ∈ Icc (J.1 : ℝ) J.2, 0 < g x) →
            ∃ n ∈ m cg (J, F), ∀ x ∈ Icc (J.1 : ℝ) J.2, ((2 : ℝ) ^ n)⁻¹ ≤ g x := by
  classical
  have h1 : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.1 :=
    Computable.fst.comp Computable.fst
  have hJ : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hF : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hn2 : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.2 + 2 :=
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)).to_comp
  have h3 := (Nat.Partrec.Code.evalDecode_part (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).comp h1 (hJ.pair (hF.pair hn2))
  have hev : Partrec fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ =>
      x.1.1.evalDecode (β := RatPolygon) (x.1.2.1, x.1.2.2, x.2 + 2) := h3
  have h4 : Primrec fun y : ((Code × ((ℚ × ℚ) × List ℕ)) × ℕ) × RatPolygon =>
      ((y.2, y.1.1.2.1), y.1.2) :=
    (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
      (Primrec.snd.comp Primrec.fst)
  have h5 := (PrimrecPred.decide primrecPred_lowerBoundTest).comp h4
  have hdec : Computable₂ fun (x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ) (P : RatPolygon) =>
      decide (LowerBoundTest ((P, x.1.2.1), x.2)) := h5.to_comp
  have hp : Partrec₂ fun (a : Code × ((ℚ × ℚ) × List ℕ)) (n : ℕ) =>
      (a.1.evalDecode (β := RatPolygon) (a.2.1, a.2.2, n + 2)).map fun P =>
        decide (LowerBoundTest ((P, a.2.1), n)) := hev.map hdec
  refine ⟨fun c JF => Nat.rfind fun n => (c.evalDecode (β := RatPolygon) (JF.1, JF.2, n + 2)).map
    fun P => decide (LowerBoundTest ((P, JF.1), n)), Partrec.rfind hp, ?_⟩
  intro cO cg g J F hg hJF hpos
  -- `g` has a positive minimum `μ` on `J`
  have hne : (Icc (J.1 : ℝ) J.2).Nonempty := nonempty_Icc.2 (by exact_mod_cast hJF.2.1)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (hg.continuousOn_Icc hJF)
  have hμ : 0 < g x₀ := hpos x₀ hx₀
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hμ) (by norm_num : (1 / 2 : ℝ) < 1)
  have hN' : ((2 : ℝ) ^ N)⁻¹ < g x₀ / 2 := by rwa [one_div, inv_pow] at hN
  have h4 : ∀ k : ℕ, ((2 : ℝ) ^ (k + 2))⁻¹ = ((2 : ℝ) ^ k)⁻¹ / 4 := fun k => by
    rw [pow_add, mul_inv]; norm_num; ring
  -- every stage of the search is defined, and the stage `N` succeeds
  have hdom : ∀ k : ℕ, ((cg.evalDecode (β := RatPolygon) (J, F, k + 2)).map
      fun P => decide (LowerBoundTest ((P, J), k))).Dom := fun k => by
    obtain ⟨P, hP, -⟩ := hg J F (k + 2) hJF
    exact Part.dom_iff_mem.2 ⟨_, Part.mem_map _ hP⟩
  have htrue : true ∈ (cg.evalDecode (β := RatPolygon) (J, F, N + 2)).map
      fun P => decide (LowerBoundTest ((P, J), N)) := by
    obtain ⟨P, hP, hPv, hPr⟩ := hg J F (N + 2) hJF
    refine (Part.mem_map_iff _).2 ⟨P, hP, decide_eq_true ⟨hPv, hPv, fun y hy => ?_⟩⟩
    have hy₀ : g x₀ ≤ g y := hmin hy
    have hPy := (abs_le.1 (hPr y hy)).1
    rw [h4] at hPy
    push_cast
    rw [h4]
    linarith
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 (Nat.rfind_dom'.2 ⟨N, htrue, fun {k} _ => hdom k⟩)
  refine ⟨n, hn, fun x hx => ?_⟩
  obtain ⟨P, hP, hPT⟩ := (Part.mem_map_iff _).1 (Nat.rfind_spec hn)
  obtain ⟨P', hP', -, hP'r⟩ := hg J F (n + 2) hJF
  obtain rfl := Part.mem_unique hP hP'
  have hPx := (of_decide_eq_true hPT).2.2 x hx
  have hPr := (abs_le.1 (hP'r x hx)).2
  rw [h4] at hPr
  push_cast at hPx
  rw [h4] at hPx
  linarith

/-- The test of the search for an upper bound, on `((P, J), n)`: the polygon `P` is valid and
`1 - 2ⁿ ≤ -P` and `1 - 2ⁿ ≤ P` on `J`, written as two instances of
`RatPolygon.primrecPred_forall_le_add`. -/
private def UpperBoundTest (x : (RatPolygon × (ℚ × ℚ)) × ℕ) : Prop :=
  (x.1.1.IsValid ∧ x.1.1.IsValid ∧ ∀ y ∈ Icc (x.1.2.1 : ℝ) x.1.2.2,
    ((1 - (2 : ℚ) ^ x.2 : ℚ) : ℝ) ≤
      ((-1 : ℚ) : ℝ) * x.1.1.eval y + ((0 : ℚ) : ℝ) * x.1.1.eval y) ∧
  (x.1.1.IsValid ∧ x.1.1.IsValid ∧ ∀ y ∈ Icc (x.1.2.1 : ℝ) x.1.2.2,
    ((1 - (2 : ℚ) ^ x.2 : ℚ) : ℝ) ≤
      ((1 : ℚ) : ℝ) * x.1.1.eval y + ((0 : ℚ) : ℝ) * x.1.1.eval y)

/-- The test of the search for an upper bound is primitive recursive. -/
private theorem primrecPred_upperBoundTest : PrimrecPred UpperBoundTest := by
  have hP : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have hJ : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => x.2 := Primrec.snd
  have hc0 := Primrec.rat_sub.comp (Primrec.const (1 : ℚ))
    (Primrec.rat_pow.comp (Primrec.const (2 : ℚ)) hn)
  have hc : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ => 1 - (2 : ℚ) ^ x.2 := hc0
  have hf0 := (hP.pair hP).pair (hJ.pair ((Primrec.const (-1 : ℚ)).pair
    ((Primrec.const (0 : ℚ)).pair hc)))
  have hf : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ =>
      ((x.1.1, x.1.1), x.1.2, (-1 : ℚ), (0 : ℚ), 1 - (2 : ℚ) ^ x.2) := hf0
  have hg0 := (hP.pair hP).pair (hJ.pair ((Primrec.const (1 : ℚ)).pair
    ((Primrec.const (0 : ℚ)).pair hc)))
  have hg : Primrec fun x : (RatPolygon × (ℚ × ℚ)) × ℕ =>
      ((x.1.1, x.1.1), x.1.2, (1 : ℚ), (0 : ℚ), 1 - (2 : ℚ) ^ x.2) := hg0
  exact ((RatPolygon.primrecPred_forall_le_add.comp hf).and
    (RatPolygon.primrecPred_forall_le_add.comp hg)).of_eq fun x => Iff.rfl

/-- **Upper bounds are found by search**: from a code computing `f` on the certified intervals of
a name, a partial computable search finds `n` with `|f| ≤ 2ⁿ` on every certified interval. -/
theorem IsComputableContinuousFor.exists_partrec_upperBound :
    ∃ m : Code → (ℚ × ℚ) × List ℕ →. ℕ, Partrec₂ m ∧
      ∀ (cO cf : Code) (f : ℝ → ℝ) (J : ℚ × ℚ) (F : List ℕ),
        IsComputableContinuousFor cO cf f → IsCertifiedInterval cO J F →
          ∃ n ∈ m cf (J, F), ∀ x ∈ Icc (J.1 : ℝ) J.2, |f x| ≤ (2 : ℝ) ^ n := by
  classical
  have h1 : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.1 :=
    Computable.fst.comp Computable.fst
  have hJ : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hF : Computable fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ => x.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have h3 := (Nat.Partrec.Code.evalDecode_part (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).comp h1 (hJ.pair (hF.pair (Computable.const 0)))
  have hev : Partrec fun x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ =>
      x.1.1.evalDecode (β := RatPolygon) (x.1.2.1, x.1.2.2, 0) := h3
  have h4 : Primrec fun y : ((Code × ((ℚ × ℚ) × List ℕ)) × ℕ) × RatPolygon =>
      ((y.2, y.1.1.2.1), y.1.2) :=
    (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
      (Primrec.snd.comp Primrec.fst)
  have h5 := (PrimrecPred.decide primrecPred_upperBoundTest).comp h4
  have hdec : Computable₂ fun (x : (Code × ((ℚ × ℚ) × List ℕ)) × ℕ) (P : RatPolygon) =>
      decide (UpperBoundTest ((P, x.1.2.1), x.2)) := h5.to_comp
  have hp : Partrec₂ fun (a : Code × ((ℚ × ℚ) × List ℕ)) (n : ℕ) =>
      (a.1.evalDecode (β := RatPolygon) (a.2.1, a.2.2, 0)).map fun P =>
        decide (UpperBoundTest ((P, a.2.1), n)) := hev.map hdec
  refine ⟨fun c JF => Nat.rfind fun n => (c.evalDecode (β := RatPolygon) (JF.1, JF.2, 0)).map
    fun P => decide (UpperBoundTest ((P, JF.1), n)), Partrec.rfind hp, ?_⟩
  intro cO cf f J F hf hJF
  obtain ⟨P, hP, hPv, hPr⟩ := hf J F 0 hJF
  -- the polygon is bounded on `J`, and the stage `N` of the search succeeds
  have hne : (Icc (J.1 : ℝ) J.2).Nonempty := nonempty_Icc.2 (by exact_mod_cast hJF.2.1)
  have hcP := (RatPolygon.continuous_eval hPv).continuousOn (s := Icc (J.1 : ℝ) J.2)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_Icc.exists_isMinOn hne hcP
  obtain ⟨x₂, -, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne hcP
  have hC : ∀ y ∈ Icc (J.1 : ℝ) J.2, |P.eval y| ≤ |P.eval x₁| + |P.eval x₂| := fun y hy => by
    have h₁ : P.eval x₁ ≤ P.eval y := hx₁ hy
    have h₂ : P.eval y ≤ P.eval x₂ := hx₂ hy
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (P.eval x₁), abs_nonneg (P.eval x₂)]
    · linarith [le_abs_self (P.eval x₂), abs_nonneg (P.eval x₁)]
  set C := |P.eval x₁| + |P.eval x₂|
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C + 1) (by norm_num : (1 : ℝ) < 2)
  have hdom : ∀ k : ℕ, ((cf.evalDecode (β := RatPolygon) (J, F, 0)).map
      fun P => decide (UpperBoundTest ((P, J), k))).Dom := fun k =>
    Part.dom_iff_mem.2 ⟨_, Part.mem_map _ hP⟩
  have htrue : true ∈ (cf.evalDecode (β := RatPolygon) (J, F, 0)).map
      fun P => decide (UpperBoundTest ((P, J), N)) := by
    refine (Part.mem_map_iff _).2 ⟨P, hP, decide_eq_true ⟨⟨hPv, hPv, fun y hy => ?_⟩,
      ⟨hPv, hPv, fun y hy => ?_⟩⟩⟩
    · have hy' := abs_le.1 (hC y hy)
      push_cast
      linarith
    · have hy' := abs_le.1 (hC y hy)
      push_cast
      linarith
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 (Nat.rfind_dom'.2 ⟨N, htrue, fun {k} _ => hdom k⟩)
  refine ⟨n, hn, fun x hx => ?_⟩
  obtain ⟨P', hP', hPT⟩ := (Part.mem_map_iff _).1 (Nat.rfind_spec hn)
  obtain rfl := Part.mem_unique hP' hP
  have hT := of_decide_eq_true hPT
  have hx₁ := hT.1.2.2 x hx
  have hx₂ := hT.2.2.2 x hx
  have hfx := abs_le.1 (hPr x hx)
  rw [pow_zero, inv_one] at hfx
  push_cast at hx₁ hx₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A difference of quotients, bounded through the differences of the numerators and of the
denominators, for denominators at least `T⁻¹`. -/
private theorem abs_div_sub_div_le_of_inv_le {a b c e T M δ₁ δ₂ : ℝ} (hT : 0 < T)
    (hb : T⁻¹ ≤ b) (he : T⁻¹ ≤ e) (hc : |c| ≤ M) (h₁ : |a - c| ≤ δ₁) (h₂ : |b - e| ≤ δ₂) :
    |a / b - c / e| ≤ δ₁ * T + M * δ₂ * (T * T) := by
  have hT' : 0 < T⁻¹ := inv_pos.2 hT
  have hb0 : 0 < b := hT'.trans_le hb
  have he0 : 0 < e := hT'.trans_le he
  have hbT : b⁻¹ ≤ T := inv_le_of_inv_le₀ hT hb
  have heT : e⁻¹ ≤ T := inv_le_of_inv_le₀ hT he
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hδ₁ : 0 ≤ δ₁ := (abs_nonneg _).trans h₁
  have hδ₂ : 0 ≤ δ₂ := (abs_nonneg _).trans h₂
  have hid : a / b - c / e = (a - c) * b⁻¹ + c * (e - b) * (b⁻¹ * e⁻¹) := by
    field_simp
    ring
  have hi1 : |(a - c) * b⁻¹| ≤ δ₁ * T := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hb0)]
    exact mul_le_mul h₁ hbT (inv_nonneg.2 hb0.le) hδ₁
  have hi2 : |c * (e - b) * (b⁻¹ * e⁻¹)| ≤ M * δ₂ * (T * T) := by
    rw [abs_mul, abs_mul, abs_sub_comm e b, abs_of_pos (mul_pos (inv_pos.2 hb0) (inv_pos.2 he0))]
    exact mul_le_mul (mul_le_mul hc h₂ (abs_nonneg _) hM) (mul_le_mul hbT heT
      (inv_nonneg.2 he0.le) hT.le) (mul_nonneg (inv_nonneg.2 hb0.le) (inv_nonneg.2 he0.le))
      (mul_nonneg hM hδ₂)
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hi1 hi2)

/-- The error budget of the quotient algorithm: with `2^(k + B + 2n + 4)`-approximations of the
numerator and the denominator, the quotients differ by at most `2⁻⁽ᵏ⁺¹⁾`. -/
private theorem inv_two_pow_mul_add_le_inv_two_pow_succ (k B n : ℕ) :
    ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ * 2 ^ (n + 1) +
      2 ^ B * ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ * (2 ^ (n + 1) * 2 ^ (n + 1)) ≤
        ((2 : ℝ) ^ (k + 1))⁻¹ := by
  have h1 : (1 : ℝ) ≤ 2 ^ B * 2 ^ (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hT : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have h2 : (2 : ℝ) ^ (n + 1) + 2 ^ B * (2 ^ (n + 1) * 2 ^ (n + 1)) ≤ 2 ^ (B + 2 * n + 3) := by
    have h3 : (2 : ℝ) ^ (B + 2 * n + 3) = 2 * (2 ^ B * (2 ^ (n + 1) * 2 ^ (n + 1))) := by ring
    rw [h3]
    nlinarith
  have hj : (2 : ℝ) ^ (k + B + 2 * n + 4) = 2 ^ (k + 1) * 2 ^ (B + 2 * n + 3) := by ring
  have hpos : (0 : ℝ) < 2 ^ (B + 2 * n + 3) := by positivity
  calc ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ * 2 ^ (n + 1) +
        2 ^ B * ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ * (2 ^ (n + 1) * 2 ^ (n + 1))
      = ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ *
          (2 ^ (n + 1) + 2 ^ B * (2 ^ (n + 1) * 2 ^ (n + 1))) := by ring
    _ ≤ ((2 : ℝ) ^ (k + B + 2 * n + 4))⁻¹ * 2 ^ (B + 2 * n + 3) := by gcongr
    _ = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [hj, mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- A `2⁻ʲ`-approximation, `j > n`, of a function at least `2⁻ⁿ` is at least `2⁻⁽ⁿ⁺¹⁾`. -/
private theorem inv_two_pow_succ_le_of_abs_sub_le {g p : ℝ} {n j : ℕ}
    (hg : ((2 : ℝ) ^ n)⁻¹ ≤ g) (hp : |p - g| ≤ ((2 : ℝ) ^ j)⁻¹) (hj : n + 1 ≤ j) :
    ((2 : ℝ) ^ (n + 1))⁻¹ ≤ p := by
  have h1 : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := inv_pow_le_inv_pow_of_le (by norm_num) hj
  have h2 : ((2 : ℝ) ^ n)⁻¹ = 2 * ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [pow_succ, mul_inv]
    ring
  have h3 := (abs_le.1 hp).1
  linarith

/-- A `2⁻ʲ`-approximation of a function at most `2 ^ B` in absolute value is at most
`2 ^ (B + 1)` in absolute value. -/
private theorem abs_le_two_pow_succ_of_abs_sub_le {f p : ℝ} {B j : ℕ} (hf : |f| ≤ 2 ^ B)
    (hp : |p - f| ≤ ((2 : ℝ) ^ j)⁻¹) : |p| ≤ 2 ^ (B + 1) := by
  have h1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h2 : (1 : ℝ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub p f
  rw [pow_succ]
  linarith

/-- The quotient of two valid polygons is Lipschitz where the denominator is at least
`2⁻⁽ⁿ⁺¹⁾` and the numerator is at most `2 ^ (B + 1)` in absolute value. -/
private theorem lipschitzOnWith_eval_div_eval (P Q : RatPolygon) (n B : ℕ) :
    LipschitzOnWith ((P.lipschitzBound * 2 ^ (n + 1) +
      2 ^ (B + 1) * Q.lipschitzBound * (2 ^ (n + 1) * 2 ^ (n + 1)) : ℕ) : NNReal)
      (fun y => P.eval y / Q.eval y)
      {y | P.IsValid ∧ Q.IsValid ∧ ((2 : ℝ) ^ (n + 1))⁻¹ ≤ Q.eval y ∧
        |P.eval y| ≤ 2 ^ (B + 1)} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  obtain ⟨hP, hQ, hQx, -⟩ := hx
  obtain ⟨-, -, hQy, hPy⟩ := hy
  have hd := abs_div_sub_div_le_of_inv_le (by positivity) hQx hQy hPy
    (RatPolygon.abs_eval_sub_eval_le hP x y) (RatPolygon.abs_eval_sub_eval_le hQ x y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  push_cast
  exact hd.trans_eq (by ring)

/-- **Quotients.** A computable operation on codes computes `f / g` from codes computing `f` and
`g`, for every name on whose certified intervals `g` is positive. -/
theorem IsComputableContinuousFor.exists_computable₂_div :
    ∃ d : Code → Code → Code, Computable₂ d ∧
      ∀ (cO cf cg : Code) (f g : ℝ → ℝ), IsComputableContinuousFor cO cf f →
        IsComputableContinuousFor cO cg g →
        (∀ J F, IsCertifiedInterval cO J F → ∀ x ∈ Icc (J.1 : ℝ) J.2, 0 < g x) →
          IsComputableContinuousFor cO (d cf cg) fun x => f x / g x := by
  obtain ⟨mlb, hmlb, hlb⟩ := IsComputableContinuousFor.exists_partrec_lowerBound
  obtain ⟨mub, hmub, hub⟩ := IsComputableContinuousFor.exists_partrec_upperBound
  -- the quotient of two polygons, approximated by polygons where it is under control
  have hP1 : Primrec fun x : (RatPolygon × RatPolygon × ℕ × ℕ) × ℚ × ℕ => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hP2 : Primrec fun x : (RatPolygon × RatPolygon × ℕ × ℕ) × ℚ × ℕ => x.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec fun x : (RatPolygon × RatPolygon × ℕ × ℕ) × ℚ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hq0 := Primrec.rat_div.comp (RatPolygon.primrec₂_evalRat.comp hP1 hx)
    (RatPolygon.primrec₂_evalRat.comp hP2 hx)
  have hq : Computable fun x : (RatPolygon × RatPolygon × ℕ × ℕ) × ℚ × ℕ =>
      x.1.1.evalRat x.2.1 / x.1.2.1.evalRat x.2.1 := hq0.to_comp
  have hgf : ∀ (a : RatPolygon × RatPolygon × ℕ × ℕ) (x : ℚ) (k : ℕ),
      |((a.1.evalRat x / a.2.1.evalRat x : ℚ) : ℝ) - a.1.eval x / a.2.1.eval x| ≤
        ((2 : ℝ) ^ k)⁻¹ := by
    intro a x k
    rw [Rat.cast_div, RatPolygon.cast_evalRat, RatPolygon.cast_evalRat, sub_self, abs_zero]
    positivity
  have hLf : Primrec fun a : RatPolygon × RatPolygon × ℕ × ℕ => a.1.lipschitzBound :=
    RatPolygon.primrec_lipschitzBound.comp Primrec.fst
  have hLg : Primrec fun a : RatPolygon × RatPolygon × ℕ × ℕ => a.2.1.lipschitzBound :=
    RatPolygon.primrec_lipschitzBound.comp (Primrec.fst.comp Primrec.snd)
  have hT0 := Primrec.nat_pow.comp (Primrec.const (α := RatPolygon × RatPolygon × ℕ × ℕ) 2)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hT : Primrec fun a : RatPolygon × RatPolygon × ℕ × ℕ => 2 ^ (a.2.2.1 + 1) := hT0
  have hM0 := Primrec.nat_pow.comp (Primrec.const (α := RatPolygon × RatPolygon × ℕ × ℕ) 2)
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hM : Primrec fun a : RatPolygon × RatPolygon × ℕ × ℕ => 2 ^ (a.2.2.2 + 1) := hM0
  have hL0 := Primrec.nat_add.comp (Primrec.nat_mul.comp hLf hT)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hM hLg) (Primrec.nat_mul.comp hT hT))
  have hL : Computable fun a : RatPolygon × RatPolygon × ℕ × ℕ =>
      a.1.lipschitzBound * 2 ^ (a.2.2.1 + 1) +
        2 ^ (a.2.2.2 + 1) * a.2.1.lipschitzBound * (2 ^ (a.2.2.1 + 1) * 2 ^ (a.2.2.1 + 1)) :=
    hL0.to_comp
  obtain ⟨Q, hQ, hQf⟩ := RatPolygon.exists_computable_approx
    (α := RatPolygon × RatPolygon × ℕ × ℕ) (f := fun a y => a.1.eval y / a.2.1.eval y)
    (s := fun a => {y | a.1.IsValid ∧ a.2.1.IsValid ∧
      ((2 : ℝ) ^ (a.2.2.1 + 1))⁻¹ ≤ a.2.1.eval y ∧ |a.1.eval y| ≤ 2 ^ (a.2.2.2 + 1)})
    (g := fun a x _ => a.1.evalRat x / a.2.1.evalRat x) hq (fun a x _ k => hgf a x k) hL
    (fun a => lipschitzOnWith_eval_div_eval a.1 a.2.1 a.2.2.1 a.2.2.2)
  -- the algorithm: bounds `n`, `B`, then approximations `Pf`, `Pg`, then the polygon of `Q`
  have hcfT : Computable fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ => y.1.1 :=
    Computable.fst.comp Computable.fst
  have hcgT : Computable fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ => y.1.2 :=
    Computable.snd.comp Computable.fst
  have hJT : Computable fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ => y.2.1 :=
    Computable.fst.comp Computable.snd
  have hFT : Computable fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ => y.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hkT : Computable fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ => y.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  -- states `((y, n), B)`
  have hu1 : Computable fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ => u.1.1 :=
    Computable.fst.comp Computable.fst
  have hnU : Computable fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ => u.1.2 :=
    Computable.snd.comp Computable.fst
  have hBU : Computable fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ => u.2 :=
    Computable.snd
  have hjU0 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (hkT.comp hu1) hBU)
      (Primrec.nat_mul.to_comp.comp
        (Computable.const (α := (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) 2) hnU))
    (Computable.const (α := (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) 4)
  have hjU : Computable fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ =>
      u.1.1.2.2.2 + u.2 + 2 * u.1.2 + 4 := hjU0
  have hargsU : Computable fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ =>
      (u.1.1.2.1, u.1.1.2.2.1, u.1.1.2.2.2 + u.2 + 2 * u.1.2 + 4) :=
    (hJT.comp hu1).pair ((hFT.comp hu1).pair hjU)
  -- states `(((y, n), B), Pf)` and `((((y, n), B), Pf), Pg)`
  have hargsW : Computable fun w : ((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon => (w.1.1.1.2.1, w.1.1.1.2.2.1, w.1.1.1.2.2.2 + w.1.2 + 2 * w.1.1.2 + 4) :=
    hargsU.comp Computable.fst
  have hcgW : Computable fun w : ((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon => w.1.1.1.1.2 :=
    hcgT.comp (hu1.comp Computable.fst)
  have hPgW0 := (Nat.Partrec.Code.evalDecode_part (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).comp hcgW hargsW
  have hPgW : Partrec fun w : ((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon => w.1.1.1.1.2.evalDecode (β := RatPolygon)
        (w.1.1.1.2.1, w.1.1.1.2.2.1, w.1.1.1.2.2.2 + w.1.2 + 2 * w.1.1.2 + 4) := hPgW0
  have hvU : Computable fun v : (((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon) × RatPolygon => v.1.1 :=
    Computable.fst.comp Computable.fst
  have hvPf : Computable fun v : (((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon) × RatPolygon => v.1.2 :=
    Computable.snd.comp Computable.fst
  have hvPg : Computable fun v : (((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon) × RatPolygon => v.2 :=
    Computable.snd
  have hQarg0 := (hvPf.pair (hvPg.pair ((hnU.comp hvU).pair (hBU.comp hvU)))).pair
    ((hJT.comp (hu1.comp hvU)).pair (Computable.succ.comp (hkT.comp (hu1.comp hvU))))
  have hQarg : Computable fun v : (((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon) × RatPolygon =>
      ((v.1.2, v.2, v.1.1.1.2, v.1.1.2), v.1.1.1.1.2.1, v.1.1.1.1.2.2.2 + 1) := hQarg0
  have hQV0 := hQ.comp hQarg
  have hQV : Computable₂ fun (w : ((((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ) ×
      RatPolygon) (Pg : RatPolygon) =>
      Q (w.2, Pg, w.1.1.2, w.1.2) w.1.1.1.2.1 (w.1.1.1.2.2.2 + 1) := hQV0
  have hlev3₀ := Partrec.map hPgW hQV
  have hlev3 : Partrec₂ fun (u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ)
      (Pf : RatPolygon) => (u.1.1.1.2.evalDecode (β := RatPolygon)
        (u.1.1.2.1, u.1.1.2.2.1, u.1.1.2.2.2 + u.2 + 2 * u.1.2 + 4)).map fun Pg =>
          Q (Pf, Pg, u.1.2, u.2) u.1.1.2.1 (u.1.1.2.2.2 + 1) := hlev3₀
  -- the approximation of the numerator
  have hPfU0 := (Nat.Partrec.Code.evalDecode_part (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).comp (hcfT.comp hu1) hargsU
  have hPfU : Partrec fun u : (((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) × ℕ =>
      u.1.1.1.1.evalDecode (β := RatPolygon)
        (u.1.1.2.1, u.1.1.2.2.1, u.1.1.2.2.2 + u.2 + 2 * u.1.2 + 4) := hPfU0
  have hlev2₀ := Partrec.bind hPfU hlev3
  have hlev2 : Partrec₂ fun (z : ((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ) (B : ℕ) =>
      (z.1.1.1.evalDecode (β := RatPolygon)
        (z.1.2.1, z.1.2.2.1, z.1.2.2.2 + B + 2 * z.2 + 4)).bind fun Pf =>
      (z.1.1.2.evalDecode (β := RatPolygon)
        (z.1.2.1, z.1.2.2.1, z.1.2.2.2 + B + 2 * z.2 + 4)).map fun Pg =>
          Q (Pf, Pg, z.2, B) z.1.2.1 (z.1.2.2.2 + 1) := hlev2₀
  -- the bound on the numerator
  have hz1 : Computable fun z : ((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ => z.1 :=
    Computable.fst
  have hmubZ0 := hmub.comp (hcfT.comp hz1) ((hJT.comp hz1).pair (hFT.comp hz1))
  have hmubZ : Partrec fun z : ((Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) × ℕ =>
      mub z.1.1.1 (z.1.2.1, z.1.2.2.1) := hmubZ0
  have hlev1₀ := Partrec.bind hmubZ hlev2
  have hlev1 : Partrec₂ fun (y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ) (n : ℕ) =>
      (mub y.1.1 (y.2.1, y.2.2.1)).bind fun B =>
      (y.1.1.evalDecode (β := RatPolygon) (y.2.1, y.2.2.1, y.2.2.2 + B + 2 * n + 4)).bind
        fun Pf =>
      (y.1.2.evalDecode (β := RatPolygon) (y.2.1, y.2.2.1, y.2.2.2 + B + 2 * n + 4)).map
        fun Pg => Q (Pf, Pg, n, B) y.2.1 (y.2.2.2 + 1) := hlev1₀
  -- the lower bound of the denominator
  have hmlbT0 := hmlb.comp hcgT (hJT.pair hFT)
  have hmlbT : Partrec fun y : (Code × Code) × (ℚ × ℚ) × List ℕ × ℕ =>
      mlb y.1.2 (y.2.1, y.2.2.1) := hmlbT0
  have hlev0 := Partrec.bind hmlbT hlev1
  have hp : Partrec₂ fun (c : Code × Code) (x : (ℚ × ℚ) × List ℕ × ℕ) =>
      (mlb c.2 (x.1, x.2.1)).bind fun n => (mub c.1 (x.1, x.2.1)).bind fun B =>
      (c.1.evalDecode (β := RatPolygon) (x.1, x.2.1, x.2.2 + B + 2 * n + 4)).bind fun Pf =>
      (c.2.evalDecode (β := RatPolygon) (x.1, x.2.1, x.2.2 + B + 2 * n + 4)).map fun Pg =>
        Q (Pf, Pg, n, B) x.1 (x.2.2 + 1) := hlev0
  obtain ⟨G, hG, hGp⟩ := Nat.Partrec.Code.exists_computable_evalDecode_eq hp
  refine ⟨fun cf cg => G (cf, cg), hG.comp (Computable.fst.pair Computable.snd), ?_⟩
  -- correctness
  intro cO cf cg f g hf hg hpos J F k hJF
  obtain ⟨n, hn, hgn⟩ := hlb cO cg g J F hg hJF (hpos J F hJF)
  obtain ⟨B, hB, hfB⟩ := hub cO cf f J F hf hJF
  obtain ⟨Pf, hPf, hPfv, hPfa⟩ := hf J F (k + B + 2 * n + 4) hJF
  obtain ⟨Pg, hPg, hPgv, hPga⟩ := hg J F (k + B + 2 * n + 4) hJF
  have hlow : ∀ x ∈ Icc (J.1 : ℝ) J.2, ((2 : ℝ) ^ (n + 1))⁻¹ ≤ Pg.eval x := fun x hx =>
    inv_two_pow_succ_le_of_abs_sub_le (hgn x hx) (hPga x hx) (by omega)
  have hup : ∀ x ∈ Icc (J.1 : ℝ) J.2, |Pf.eval x| ≤ 2 ^ (B + 1) := fun x hx =>
    abs_le_two_pow_succ_of_abs_sub_le (hfB x hx) (hPfa x hx)
  obtain ⟨hQv, hQa⟩ := hQf (Pf, Pg, n, B) J (k + 1) hJF.2.1
    fun x hx => ⟨hPfv, hPgv, hlow x hx, hup x hx⟩
  refine ⟨Q (Pf, Pg, n, B) J (k + 1), ?_, hQv, fun x hx => ?_⟩
  · rw [hGp]
    exact Part.mem_bind hn (Part.mem_bind hB (Part.mem_bind hPf (Part.mem_map _ hPg)))
  · have h1 : |(Q (Pf, Pg, n, B) J (k + 1)).eval x - Pf.eval x / Pg.eval x| ≤
        ((2 : ℝ) ^ (k + 1))⁻¹ := hQa x hx
    have hge : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ g x :=
      (inv_pow_le_inv_pow_of_le (by norm_num) (Nat.le_succ n)).trans (hgn x hx)
    have h2 : |Pf.eval x / Pg.eval x - f x / g x| ≤ ((2 : ℝ) ^ (k + 1))⁻¹ :=
      (abs_div_sub_div_le_of_inv_le (by positivity) (hlow x hx) hge (hfB x hx) (hPfa x hx)
        (hPga x hx)).trans (inv_two_pow_mul_add_le_inv_two_pow_succ k B n)
    calc |(Q (Pf, Pg, n, B) J (k + 1)).eval x - f x / g x|
        ≤ |(Q (Pf, Pg, n, B) J (k + 1)).eval x - Pf.eval x / Pg.eval x| +
            |Pf.eval x / Pg.eval x - f x / g x| := abs_sub_le _ _ _
      _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ := add_le_add h1 h2
      _ = ((2 : ℝ) ^ k)⁻¹ := by rw [pow_succ]; ring
