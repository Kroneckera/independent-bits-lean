/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Enumeration.Violation
public import Percolation.Undecidability.Hub.PolynomialComplete
public import Percolation.Undecidability.Hub.PolynomialSound
public import Percolation.Undecidability.Reduction.LinearComplete
public import Percolation.Undecidability.Reduction.PolynomialTest
public import Percolation.Undecidability.Site.ExplicitRegister

/-!
# Equations as inequalities for networks: the algorithms

Four executable functions turn an equation `P = 0` in `b` unknowns, for a bound `g` of its degree,
into an inequality between the partition probabilities of `n` terminals.

* `hubInequality n b g P`, `siteInequality n b g P`: a polynomial, for the bond networks without an
  edge between two hidden vertices (`4 b ≤ n`) and for site percolation, that is, all networks with
  roads and ferries (`313 b + 4 ≤ n`);
* `hubQuadratic n b g P`, `siteQuadratic n q m b g P`: a pair `(L, Z)` of a list of linear forms and
  a linear form, for the inequality `∑ⱼ Lⱼ² ≥ Z²`, for the same classes, with
  `b (5 + max 4 g) + g + 25 ≤ n` and with `(314 + 3 q) b + 3 m + 92 ≤ n`.

For every set `V` of laws between the class and its closure the inequality is violated at a law of
`V` exactly if the equation is solvable in positive integers (`exists_eval_hubInequality_neg_iff`,
`exists_eval_siteInequality_neg_iff`, `tfae_hubQuadratic`, `tfae_siteQuadratic`). So validity is
undecidable (`hubInequality_complete`, `siteInequality_complete`, `hubQuadratic_complete`,
`siteQuadratic_complete`), for every pair `(b, g)` for which the equations describe all computably
enumerable sets.
-/

@[expose] public section

open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

open RegisterData

/-! ### Pairs of forms -/

/-- The translation of a pair `(L, Z)` of forms in the probabilities of connection events into a
pair of forms in the partition probabilities of `n` terminals. -/
def toMassPair (n : ℕ) (e : List (LinForm (List (ℕ × ℕ))) × LinForm (List (ℕ × ℕ))) :
    List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) :=
  (e.1.map (toMassForm n), toMassForm n e.2)

/-- The translation of pairs is primitive recursive. -/
@[fun_prop]
theorem primrec_toMassPair {n : ℕ} {α : Type*} [Primcodable α]
    {e : α → List (LinForm (List (ℕ × ℕ))) × LinForm (List (ℕ × ℕ))} (he : Primrec e) :
    Primrec fun x => toMassPair n (e x) := by
  unfold toMassPair
  primrec

/-- The signal of the quadratic test has nonnegative coefficients in the partition
probabilities. -/
theorem RegisterData.nonneg_of_mem_linearTest (r : RegisterData) (S : ChainSizes)
    (n n₀ b g : ℕ) (P : PolyList ℕ) :
    ∀ t ∈ (toMassPair n (r.linearTest S n₀ b g P)).2, 0 ≤ t.2 := fun _ ht =>
  nonneg_of_mem_toMassForm (by simp [linearTest, signalForm]) ht

namespace RegisterData.IsFor

variable {r : RegisterData} {S : ChainSizes} {V₀ : (n : ℕ) → Set (Setoid (Fin n) → ℝ)}
  {outer : ℕ → ℕ} {n b g : ℕ} {P : PolyList ℕ}

/-- **The polynomial test on all sets between a class and its closure.** -/
theorem exists_eval_testPoly_neg_iff (h : r.IsFor V₀ outer) (hn : r.size * b + 1 + (3 + b) ≤ n)
    (hg₁ : 1 ≤ g) (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    {V : Set (Setoid (Fin n) → ℝ)} (h₁ : V₀ n ⊆ V) (h₂ : V ⊆ closure (V₀ n)) :
    (∃ μ ∈ V, (toMassPoly n (r.testPoly (outer n) b g P)).eval μ < 0) ↔ P.HasPosRoot := by
  constructor
  · rintro ⟨μ, hμ, hneg⟩
    rw [eval_toMassPoly] at hneg
    exact h.solvable_of_eval_testPoly_neg hP hg₁ hg hn (h₂ hμ) hneg
  · intro hsol
    obtain ⟨μ, hμ, hneg⟩ := h.exists_eval_testPoly_neg hP hg hn hsol
    exact ⟨μ, h₁ hμ, by rwa [eval_toMassPoly]⟩

/-- **The quadratic test on all sets between a class and its closure.** -/
theorem tfae_linearTest (h : r.IsFor V₀ outer) (hS : Fits r S g)
    (hn : r.size * b + 1 + S.leafCount b ≤ n) (hg₁ : 1 ≤ g) (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) {V : Set (Setoid (Fin n) → ℝ)} (h₁ : V₀ n ⊆ V)
    (h₂ : V ⊆ closure (V₀ n)) :
    [P.HasPosRoot, ∃ μ ∈ V, oneNegSquare (toMassPair n (r.linearTest S (outer n) b g P)) μ < 0,
      ∃ μ ∈ V, 0 < (toMassPair n (r.linearTest S (outer n) b g P)).2.eval μ ∧
        ∀ L ∈ (toMassPair n (r.linearTest S (outer n) b g P)).1,
          |L.eval μ| ≤ (toMassPair n (r.linearTest S (outer n) b g P)).2.eval μ].TFAE := by
  have hsq (μ : Setoid (Fin n) → ℝ) : oneNegSquare (toMassPair n (r.linearTest S (outer n) b g P))
      μ = ((r.linearTest S (outer n) b g P).1.map fun F => F.eval (connReading μ) ^ 2).sum -
        (r.linearTest S (outer n) b g P).2.eval (connReading μ) ^ 2 := by
    simp only [oneNegSquare_def, toMassPair, List.map_map, Function.comp_def, eval_toMassForm]
  have hZ {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ V) :
      0 ≤ (r.linearTest S (outer n) b g P).2.eval (connReading μ) :=
    LinForm.eval_nonneg (by simp [linearTest, signalForm]) fun l =>
      lawProb_nonneg_of_mem_closure (closure_minimal (h.subset n) isClosed_closure (h₂ hμ)) _
  tfae_have 1 → 2 := fun hsol => by
    obtain ⟨μ, hμ, -, hlt⟩ := h.exists_linearTest_lt hS hP hg hn hsol
    exact ⟨μ, h₁ hμ, by rwa [hsq, sub_neg]⟩
  tfae_have 2 → 3 := fun ⟨μ, hμ, hneg⟩ => by
    rw [hsq, sub_neg] at hneg
    obtain ⟨h₃, h₄⟩ := pos_and_abs_le_of_sum_sq_lt (l := (r.linearTest S (outer n) b g P).1.map
      fun F => F.eval (connReading μ)) (hZ hμ) (by simpa [Function.comp_def] using hneg)
    refine ⟨μ, hμ, ?_, ?_⟩ <;>
      simp only [toMassPair, List.forall_mem_map, eval_toMassForm]
    exacts [h₃, List.forall_mem_map.1 h₄]
  tfae_have 3 → 1 := fun ⟨μ, hμ, h₃, h₄⟩ => by
    simp only [toMassPair, List.forall_mem_map, eval_toMassForm] at h₃ h₄
    exact h.solvable_of_linearTest hS hP hg₁ hg (by omega) (h₂ hμ) h₃ h₄
  tfae_finish

end RegisterData.IsFor

/-! ### Hub networks -/

/-- **The polynomial of an equation for hub networks** with `n` terminals. -/
def hubInequality (n b g : ℕ) (P : PolyList ℕ) : PolyList (Setoid (Fin n)) :=
  toMassPoly n (hubPolynomial n b g P)

/-- `hubInequality` is primitive recursive in the equation and its bounds. -/
@[fun_prop]
theorem primrec_hubInequality {n : ℕ} {α : Type*} [Primcodable α] {b g : α → ℕ}
    {P : α → PolyList ℕ} (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => hubInequality n (b x) (g x) (P x) := by
  unfold hubInequality
  primrec

section Hub

variable {n b g : ℕ} {P : PolyList ℕ}

/-- The degree of the polynomial of an equation for hub networks. -/
theorem degree_hubInequality_le (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) :
    (hubInequality n b g P).degree ≤ 100 * b * g + 9652 * b + 8 :=
  (degree_toMassPoly_le _ _).trans (degree_hubPolynomial_le hP hg)

/-- **An equation is solvable exactly if its inequality fails for hub networks**: for an equation of
degree at most `g`, `g ≥ 1`, in `b ≥ 1` unknowns, for `n ≥ 4 b` terminals, and for every set `V`
between the laws of hub networks and their closure. -/
theorem exists_eval_hubInequality_neg_iff (hb : 1 ≤ b) (hn : 4 * b ≤ n) (hg₁ : 1 ≤ g)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) {V : Set (Setoid (Fin n) → ℝ)}
    (h₁ : hubLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    (∃ μ ∈ V, (hubInequality n b g P).eval μ < 0) ↔ P.HasPosRoot := by
  constructor
  · rintro ⟨μ, hμ, hneg⟩
    rw [hubInequality, eval_toMassPoly] at hneg
    exact solvable_of_eval_hubPolynomial_neg hn hb hP hg₁ hg (h₂ hμ) hneg
  · intro hsol
    obtain ⟨μ, hμ, hneg⟩ := exists_eval_hubPolynomial_neg hn hb hP hg hsol
    exact ⟨μ, h₁ hμ, by rwa [hubInequality, eval_toMassPoly]⟩

/-- The sizes of the squaring chains for hub networks and equations of degree at most `g`. -/
def hubSizes (g : ℕ) : ChainSizes :=
  ⟨5, g + 6, 0, max 4 g⟩

/-- The chains are long enough. -/
theorem fits_hubSizes (g : ℕ) : Fits hubRegister (hubSizes g) g where
  scale := by
    simp only [scaleExp, hubRegister, hubSizes]
    omega
  degree := by
    simp only [hubRegister, hubSizes]
    omega
  equation := by
    simp only [hubSizes]
    omega
  one := by
    simp only [hubSizes]
    omega
  leaf_scale := by
    simp only [hubSizes]
    omega
  leaf_param := by
    simp only [hubSizes]
    omega

/-- **The pair `(L, Z)` of an equation for hub networks** with `n` terminals. -/
def hubQuadratic (n b g : ℕ) (P : PolyList ℕ) :
    List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) :=
  toMassPair n (hubRegister.linearTest (hubSizes g) n b g P)

/-- `hubQuadratic` is primitive recursive in the equation and its bounds. -/
@[fun_prop]
theorem primrec_hubQuadratic {n : ℕ} {α : Type*} [Primcodable α] {b g : α → ℕ}
    {P : α → PolyList ℕ} (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => hubQuadratic n (b x) (g x) (P x) := by
  unfold hubQuadratic hubSizes
  primrec

/-- The coefficients of the signal are nonnegative. -/
theorem nonneg_of_mem_hubQuadratic (n b g : ℕ) (P : PolyList ℕ) :
    ∀ t ∈ (hubQuadratic n b g P).2, 0 ≤ t.2 :=
  nonneg_of_mem_linearTest _ _ _ _ _ _ _

/-- **An equation is solvable exactly if `∑ⱼ Lⱼ² ≥ Z²` fails for hub networks**, and exactly if the
linear conditions `Z > 0`, `|Lⱼ| ≤ Z` can be satisfied. -/
theorem tfae_hubQuadratic (hn : b * (5 + max 4 g) + g + 25 ≤ n) (hg₁ : 1 ≤ g)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) {V : Set (Setoid (Fin n) → ℝ)}
    (h₁ : hubLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    [P.HasPosRoot, ∃ μ ∈ V, oneNegSquare (hubQuadratic n b g P) μ < 0,
      ∃ μ ∈ V, 0 < (hubQuadratic n b g P).2.eval μ ∧
        ∀ L ∈ (hubQuadratic n b g P).1, |L.eval μ| ≤ (hubQuadratic n b g P).2.eval μ].TFAE := by
  refine hubRegister_isFor.tfae_linearTest (fits_hubSizes g) ?_ hg₁ hP hg h₁ h₂
  refine le_trans (le_of_eq ?_) hn
  simp only [hubRegister, ChainSizes.leafCount, ChainSizes.sizeX, ChainSizes.sizeS, hubSizes]
  ring

end Hub

/-! ### All networks -/

/-- **The polynomial of an equation for site percolation** with `n` terminals. -/
def siteInequality (n b g : ℕ) (P : PolyList ℕ) : PolyList (Setoid (Fin n)) :=
  toMassPoly n (siteRegister.testPoly 0 b g P)

/-- `siteInequality` is primitive recursive in the equation and its bounds. -/
@[fun_prop]
theorem primrec_siteInequality {n : ℕ} {α : Type*} [Primcodable α] {b g : α → ℕ}
    {P : α → PolyList ℕ} (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => siteInequality n (b x) (g x) (P x) := by
  unfold siteInequality
  primrec

section Site

variable {n q m b g : ℕ} {P : PolyList ℕ}

/-- The degree of the polynomial of an equation for site percolation. -/
theorem degree_siteInequality_le (n b g : ℕ) (P : PolyList ℕ) :
    (siteInequality n b g P).degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322 := by
  refine (degree_toMassPoly_le _ _).trans ((siteRegister_isFor.degree_testPoly_le 0 b g P).trans
    (le_of_eq ?_))
  simp only [scaleExp, siteRegister]
  ring

/-- **An equation is solvable exactly if its inequality fails for site percolation**, that is, for
the laws of all networks with roads and ferries: for an equation of degree at most `g`, `g ≥ 1`, in
`b` unknowns, for `n ≥ 313 b + 4` terminals, and for every set `V` between these laws and their
closure. -/
theorem exists_eval_siteInequality_neg_iff (hn : 313 * b + 4 ≤ n) (hg₁ : 1 ≤ g)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) {V : Set (Setoid (Fin n) → ℝ)}
    (h₁ : siteLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    (∃ μ ∈ V, (siteInequality n b g P).eval μ < 0) ↔ P.HasPosRoot :=
  siteRegister_isFor.exists_eval_testPoly_neg_iff
    (by simp only [siteRegister]; omega) hg₁ hP hg h₁ h₂

/-- The sizes of the squaring chains for site percolation. -/
def siteSizes (q m : ℕ) : ChainSizes :=
  ⟨m + 29, 1, q, 1⟩

/-- The chains are long enough. -/
theorem fits_siteSizes (hq : 7 ≤ q) (hgq : g < 2 ^ (q + 1)) (hm : g + 4098 < 2 ^ m) :
    Fits siteRegister (siteSizes q m) g where
  scale := by
    simp only [scaleExp, siteRegister, siteSizes]
    calc (4096 + g + 2) * 2 ^ 30 < 2 ^ m * 2 ^ 30 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = (1 + 1) * 2 ^ (m + 29) := by ring
  degree := by
    have h : 2 ^ 7 ≤ 2 ^ q := Nat.pow_le_pow_right two_pos hq
    simp only [siteRegister, siteSizes]
    omega
  equation := by
    simp only [siteSizes]
    rwa [pow_succ, mul_comm] at hgq
  one := by
    have h : 0 < 2 ^ q := by positivity
    simp only [siteSizes]
    omega
  leaf_scale := le_rfl
  leaf_param := le_rfl

/-- **The pair `(L, Z)` of an equation for site percolation** with `n` terminals. -/
def siteQuadratic (n q m b g : ℕ) (P : PolyList ℕ) :
    List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) :=
  toMassPair n (siteRegister.linearTest (siteSizes q m) 0 b g P)

/-- `siteQuadratic` is primitive recursive in the equation and its bounds. -/
@[fun_prop]
theorem primrec_siteQuadratic {n : ℕ} {α : Type*} [Primcodable α] {q m b g : α → ℕ}
    {P : α → PolyList ℕ} (hq : Primrec q) (hm : Primrec m) (hb : Primrec b) (hg : Primrec g)
    (hP : Primrec P) : Primrec fun x => siteQuadratic n (q x) (m x) (b x) (g x) (P x) := by
  unfold siteQuadratic siteSizes
  primrec

/-- The coefficients of the signal are nonnegative. -/
theorem nonneg_of_mem_siteQuadratic (n q m b g : ℕ) (P : PolyList ℕ) :
    ∀ t ∈ (siteQuadratic n q m b g P).2, 0 ≤ t.2 :=
  nonneg_of_mem_linearTest _ _ _ _ _ _ _

/-- **An equation is solvable exactly if `∑ⱼ Lⱼ² ≥ Z²` fails for site percolation**, that is, for
the laws of all networks with roads and ferries, and exactly if the linear conditions `Z > 0`,
`|Lⱼ| ≤ Z` can be satisfied. -/
theorem tfae_siteQuadratic (hq : 7 ≤ q) (hgq : g < 2 ^ (q + 1)) (hm : g + 4098 < 2 ^ m)
    (hn : (314 + 3 * q) * b + 3 * m + 92 ≤ n) (hg₁ : 1 ≤ g) (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) {V : Set (Setoid (Fin n) → ℝ)} (h₁ : siteLaws (Fin n) ⊆ V)
    (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    [P.HasPosRoot, ∃ μ ∈ V, oneNegSquare (siteQuadratic n q m b g P) μ < 0,
      ∃ μ ∈ V, 0 < (siteQuadratic n q m b g P).2.eval μ ∧
        ∀ L ∈ (siteQuadratic n q m b g P).1,
          |L.eval μ| ≤ (siteQuadratic n q m b g P).2.eval μ].TFAE := by
  refine siteRegister_isFor.tfae_linearTest (fits_siteSizes hq hgq hm) ?_ hg₁ hP hg h₁ h₂
  refine le_trans (le_of_eq ?_) hn
  simp only [siteRegister, ChainSizes.leafCount, ChainSizes.sizeX, ChainSizes.sizeS, siteSizes]
  ring

end Site

end Percolation
