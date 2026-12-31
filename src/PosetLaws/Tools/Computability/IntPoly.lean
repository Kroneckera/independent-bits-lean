/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Computability.PolyExprRec
public import ComputableAnalysis.Computability.Primrec.Int
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Basic.Real.Basic

/-!
# Integer polynomials in one variable as `Mrdp.PolyExpr` syntax

Integer polynomials in one variable as `Mrdp.PolyExpr` syntax, and the primitive recursive
operations that the certificates of real feasibility need (GUIDE.md §8).

A polynomial expression `g` is read as a polynomial in one variable `t` by setting every
variable to `t` (`IntPoly.eval1`, `IntPoly.toPoly`). Statements in words:
* a syntactic degree bound (`IntPoly.degBound`) bounds the degree of `toPoly g`, and every
  polynomial over `ℤ` is `toPoly g` for some `g`;
* homogenized evaluation at a rational `a / b`, `b > 0`, gives an integer `v` and an exponent
  `e` with `v = b ^ e · g(a / b)` (`IntPoly.homEval`), so the sign of `g(a / b)` is that of `v`;
* homogenized substitution of `q 0 / d, q 1 / d, …` into a multivariate expression `P` gives a
  univariate expression `G` and an exponent `e` with `G(t) = d ^ e · P(q(t) / d)`
  (`IntPoly.homSubst`);
* a syntactic fold gives bounds `B'` on `|g|` and `L` on the Lipschitz constant of `g` on
  `[-B, B]` (`IntPoly.lipBound`), and `g` is continuous on `ℝ` (`IntPoly.continuous_eval1`);
* a polynomial identity `k · G = m · h` holds as soon as it holds at `deg + 1` integer points
  (`IntPoly.IdentityCheck`);
* all these operations are primitive recursive.

Design note: polynomials stay `PolyExpr` throughout and every check is an evaluation, so no
coefficient-list arithmetic and no pseudo-remainder is needed.
-/

@[expose] public section

namespace PosetLaws.Tools.IntPoly

open Mrdp Polynomial

/-- The univariate reading of a polynomial expression: every variable is `t`. -/
abbrev eval1 {R : Type*} [CommRing R] (g : PolyExpr) (t : R) : R :=
  g.eval fun _ => t

/-- The polynomial over `ℤ` read from a polynomial expression, every variable being `X`. -/
noncomputable def toPoly (g : PolyExpr) : ℤ[X] :=
  g.eval fun _ => X

/-- The polynomial `toPoly g` evaluates to the univariate reading of `g`. -/
theorem aeval_toPoly {R : Type*} [CommRing R] (g : PolyExpr) (t : R) :
    aeval t (toPoly g) = eval1 g t := by
  induction g with
  | var i => simp [toPoly, eval1]
  | const c => simp [toPoly, eval1]
  | add p q hp hq =>
    simp only [toPoly, eval1, PolyExpr.eval_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul p q hp hq =>
    simp only [toPoly, eval1, PolyExpr.eval_mul, map_mul] at hp hq ⊢
    rw [hp, hq]

/-- Every polynomial over `ℤ` is read from some polynomial expression. -/
theorem exists_toPoly_eq (f : ℤ[X]) : ∃ g : PolyExpr, toPoly g = f := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨.const a, by simp [toPoly]⟩
  | add p q hp hq =>
    obtain ⟨g, rfl⟩ := hp
    obtain ⟨h, rfl⟩ := hq
    exact ⟨.add g h, by simp [toPoly]⟩
  | monomial n a _ =>
    exact ⟨.mul (.const a) ((PolyExpr.var 0).pow (n + 1)),
      by simp [toPoly, PolyExpr.eval_pow]⟩

/-! ### Degree bound -/

/-- A syntactic bound on the degree of the univariate reading. -/
def degBound : PolyExpr → ℕ :=
  PolyExpr.fold (fun _ => 1) (fun _ => 0) max (· + ·)

/-- `degBound g` bounds the degree of `toPoly g`. -/
theorem natDegree_toPoly_le (g : PolyExpr) : (toPoly g).natDegree ≤ degBound g := by
  induction g with
  | var i => simp [toPoly, degBound]
  | const c => simp [toPoly, degBound]
  | add p q hp hq =>
    have hd : degBound (.add p q) = max (degBound p) (degBound q) := by
      simp only [degBound, PolyExpr.fold_add]
    have ht : toPoly (.add p q) = toPoly p + toPoly q := by simp [toPoly]
    rw [hd, ht]
    exact (natDegree_add_le _ _).trans (max_le_max hp hq)
  | mul p q hp hq =>
    have hd : degBound (.mul p q) = degBound p + degBound q := by
      simp only [degBound, PolyExpr.fold_mul]
    have ht : toPoly (.mul p q) = toPoly p * toPoly q := by simp [toPoly]
    rw [hd, ht]
    exact natDegree_mul_le.trans (add_le_add hp hq)

/-! ### Homogenized evaluation at rationals -/

/-- Homogenized evaluation at `a / b`: a pair `(v, e)` with `v = b ^ e * g (a / b)`. -/
def homEval (a : ℤ) (b : ℕ) : PolyExpr → ℤ × ℕ :=
  PolyExpr.fold (fun _ => (a, 1)) (fun c => (c, 0))
    (fun u v => (u.1 * (b : ℤ) ^ (max u.2 v.2 - u.2) + v.1 * (b : ℤ) ^ (max u.2 v.2 - v.2),
      max u.2 v.2))
    (fun u v => (u.1 * v.1, u.2 + v.2))

@[simp] theorem homEval_var (a : ℤ) (b i : ℕ) : homEval a b (.var i) = (a, 1) := rfl

@[simp] theorem homEval_const (a : ℤ) (b : ℕ) (c : ℤ) : homEval a b (.const c) = (c, 0) := rfl

theorem homEval_add (a : ℤ) (b : ℕ) (p q : PolyExpr) :
    homEval a b (.add p q) =
      let u := homEval a b p; let v := homEval a b q
      (u.1 * (b : ℤ) ^ (max u.2 v.2 - u.2) + v.1 * (b : ℤ) ^ (max u.2 v.2 - v.2), max u.2 v.2) :=
  rfl

theorem homEval_mul (a : ℤ) (b : ℕ) (p q : PolyExpr) :
    homEval a b (.mul p q) = ((homEval a b p).1 * (homEval a b q).1,
      (homEval a b p).2 + (homEval a b q).2) := rfl

/-- Bringing two homogenized terms to the common power `b ^ M`. -/
private theorem pow_mul_mul_pow_sub_add (b X Y : ℝ) {e₁ e₂ M : ℕ} (h₁ : e₁ ≤ M)
    (h₂ : e₂ ≤ M) :
    b ^ e₁ * X * b ^ (M - e₁) + b ^ e₂ * Y * b ^ (M - e₂) = b ^ M * (X + Y) := by
  calc b ^ e₁ * X * b ^ (M - e₁) + b ^ e₂ * Y * b ^ (M - e₂)
      = X * (b ^ (M - e₁) * b ^ e₁) + Y * (b ^ (M - e₂) * b ^ e₂) := by ring
    _ = b ^ M * (X + Y) := by rw [pow_sub_mul_pow b h₁, pow_sub_mul_pow b h₂]; ring

/-- Homogenized evaluation: `v = b ^ e * g (a / b)` for `(v, e) = homEval a b g`. -/
theorem homEval_fst {b : ℕ} (hb : b ≠ 0) (a : ℤ) (g : PolyExpr) :
    ((homEval a b g).1 : ℝ) = (b : ℝ) ^ (homEval a b g).2 * eval1 g ((a : ℝ) / b) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  induction g with
  | var i => simp [eval1, mul_div_cancel₀ _ hb']
  | const c => simp [eval1]
  | add p q hp hq =>
    rw [homEval_add]
    dsimp only
    simp only [eval1, PolyExpr.eval_add] at hp hq ⊢
    push_cast
    rw [hp, hq]
    exact pow_mul_mul_pow_sub_add _ _ _ (le_max_left _ _) (le_max_right _ _)
  | mul p q hp hq =>
    simp only [homEval_mul, eval1, PolyExpr.eval_mul] at hp hq ⊢
    push_cast
    rw [hp, hq, pow_add]
    ring

/-! ### Homogenized substitution -/

/-- Homogenized substitution of `qs[i] / d` for the variable `i`: a pair `(G, e)` with
`G(t) = d ^ e * P (qs[0](t) / d, qs[1](t) / d, …)`, missing entries being `0`. -/
def homSubst (qs : List PolyExpr) (d : ℕ) : PolyExpr → PolyExpr × ℕ :=
  PolyExpr.fold (fun i => (qs.getD i (.const 0), 1)) (fun c => (.const c, 0))
    (fun u v => (.add (.mul u.1 (.const ((d : ℤ) ^ (max u.2 v.2 - u.2))))
        (.mul v.1 (.const ((d : ℤ) ^ (max u.2 v.2 - v.2)))), max u.2 v.2))
    (fun u v => (.mul u.1 v.1, u.2 + v.2))

@[simp] theorem homSubst_var (qs : List PolyExpr) (d i : ℕ) :
    homSubst qs d (.var i) = (qs.getD i (.const 0), 1) := rfl

@[simp] theorem homSubst_const (qs : List PolyExpr) (d : ℕ) (c : ℤ) :
    homSubst qs d (.const c) = (.const c, 0) := rfl

theorem homSubst_add (qs : List PolyExpr) (d : ℕ) (p q : PolyExpr) :
    homSubst qs d (.add p q) =
      let u := homSubst qs d p; let v := homSubst qs d q
      (.add (.mul u.1 (.const ((d : ℤ) ^ (max u.2 v.2 - u.2))))
        (.mul v.1 (.const ((d : ℤ) ^ (max u.2 v.2 - v.2)))), max u.2 v.2) := rfl

theorem homSubst_mul (qs : List PolyExpr) (d : ℕ) (p q : PolyExpr) :
    homSubst qs d (.mul p q) = (.mul (homSubst qs d p).1 (homSubst qs d q).1,
      (homSubst qs d p).2 + (homSubst qs d q).2) := rfl

/-- Homogenized substitution: `G t = d ^ e * P (qs[0] t / d, …)` for
`(G, e) = homSubst qs d P`. -/
theorem eval1_homSubst {d : ℕ} (hd : d ≠ 0) (qs : List PolyExpr) (P : PolyExpr) (t : ℝ) :
    eval1 (homSubst qs d P).1 t =
      (d : ℝ) ^ (homSubst qs d P).2 * P.eval fun i => eval1 (qs.getD i (.const 0)) t / d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  induction P with
  | var i =>
    simp only [homSubst_var, pow_one, PolyExpr.eval_var]
    exact (mul_div_cancel₀ _ hd').symm
  | const c => simp [eval1]
  | add p q hp hq =>
    rw [homSubst_add]
    dsimp only
    simp only [eval1, PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const] at hp hq ⊢
    push_cast
    rw [hp, hq]
    exact pow_mul_mul_pow_sub_add _ _ _ (le_max_left _ _) (le_max_right _ _)
  | mul p q hp hq =>
    simp only [homSubst_mul, eval1, PolyExpr.eval_mul] at hp hq ⊢
    rw [hp, hq, pow_add]
    ring

/-! ### Value and Lipschitz bounds -/

/-- Bounds on `[-B, B]`: a pair `(B', L)` with `|g t| ≤ B'` and `|g s - g t| ≤ L |s - t|`. -/
def lipBound (B : ℕ) : PolyExpr → ℕ × ℕ :=
  PolyExpr.fold (fun _ => (B, 1)) (fun c => (c.natAbs, 0))
    (fun u v => (u.1 + v.1, u.2 + v.2)) (fun u v => (u.1 * v.1, u.2 * v.1 + u.1 * v.2))

@[simp] theorem lipBound_var (B i : ℕ) : lipBound B (.var i) = (B, 1) := rfl

@[simp] theorem lipBound_const (B : ℕ) (c : ℤ) : lipBound B (.const c) = (c.natAbs, 0) := rfl

@[simp] theorem lipBound_add (B : ℕ) (p q : PolyExpr) : lipBound B (.add p q) =
    ((lipBound B p).1 + (lipBound B q).1, (lipBound B p).2 + (lipBound B q).2) := rfl

@[simp] theorem lipBound_mul (B : ℕ) (p q : PolyExpr) : lipBound B (.mul p q) =
    ((lipBound B p).1 * (lipBound B q).1,
      (lipBound B p).2 * (lipBound B q).1 + (lipBound B p).1 * (lipBound B q).2) := rfl

/-- `(lipBound B g).1` bounds `|g|` on `[-B, B]`. -/
theorem abs_eval1_le (B : ℕ) (g : PolyExpr) {t : ℝ} (ht : |t| ≤ B) :
    |eval1 g t| ≤ (lipBound B g).1 := by
  induction g with
  | var i => simpa [eval1] using ht
  | const c => simp [eval1, Nat.cast_natAbs]
  | add p q hp hq =>
    simp only [lipBound_add, Nat.cast_add, eval1, PolyExpr.eval_add] at hp hq ⊢
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [lipBound_mul, Nat.cast_mul, eval1, PolyExpr.eval_mul, abs_mul] at hp hq ⊢
    exact mul_le_mul hp hq (abs_nonneg _) (Nat.cast_nonneg _)

/-- `(lipBound B g).2` is a Lipschitz constant of `g` on `[-B, B]`. -/
theorem abs_eval1_sub_le (B : ℕ) (g : PolyExpr) {s t : ℝ} (hs : |s| ≤ B) (ht : |t| ≤ B) :
    |eval1 g s - eval1 g t| ≤ (lipBound B g).2 * |s - t| := by
  induction g with
  | var i => simp [eval1]
  | const c => simp [eval1]
  | add p q hp hq =>
    rw [lipBound_add]
    have key : eval1 (.add p q) s - eval1 (.add p q) t =
        (eval1 p s - eval1 p t) + (eval1 q s - eval1 q t) := by
      simp only [eval1, PolyExpr.eval_add]; ring
    rw [key, Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    rw [lipBound_mul]
    have key : eval1 (.mul p q) s - eval1 (.mul p q) t =
        (eval1 p s - eval1 p t) * eval1 q s + eval1 p t * (eval1 q s - eval1 q t) := by
      simp only [eval1, PolyExpr.eval_mul]; ring
    have hfs : |eval1 p t| ≤ ((lipBound B p).1 : ℝ) := abs_eval1_le B p ht
    have hgs : |eval1 q s| ≤ ((lipBound B q).1 : ℝ) := abs_eval1_le B q hs
    have h1 : |eval1 p s - eval1 p t| * |eval1 q s| ≤
        ((lipBound B p).2 : ℝ) * |s - t| * ((lipBound B q).1 : ℝ) :=
      mul_le_mul hp hgs (abs_nonneg _) (by positivity)
    have h2 : |eval1 p t| * |eval1 q s - eval1 q t| ≤
        ((lipBound B p).1 : ℝ) * (((lipBound B q).2 : ℝ) * |s - t|) :=
      mul_le_mul hfs hq (abs_nonneg _) (Nat.cast_nonneg _)
    rw [key, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    linarith

/-- The univariate reading of a polynomial expression is continuous on `ℝ`. -/
theorem continuous_eval1 (g : PolyExpr) : Continuous fun t : ℝ => eval1 g t :=
  (Polynomial.continuous_aeval (toPoly g)).congr fun t => aeval_toPoly g t

/-- The bounds grow with the interval. -/
theorem lipBound_mono {B B' : ℕ} (h : B ≤ B') (g : PolyExpr) :
    (lipBound B g).1 ≤ (lipBound B' g).1 ∧ (lipBound B g).2 ≤ (lipBound B' g).2 := by
  induction g with
  | var i => exact ⟨h, le_rfl⟩
  | const c => exact ⟨le_rfl, le_rfl⟩
  | add p q hp hq => exact ⟨Nat.add_le_add hp.1 hq.1, Nat.add_le_add hp.2 hq.2⟩
  | mul p q hp hq =>
    exact ⟨Nat.mul_le_mul hp.1 hq.1,
      Nat.add_le_add (Nat.mul_le_mul hp.2 hq.1) (Nat.mul_le_mul hp.1 hq.2)⟩

/-! ### Polynomial identities checked at points -/

/-- The identity `k * G = m * h`, checked at the integers `0, …, D`, where `D` bounds the
degrees. -/
def IdentityCheck (k : ℤ) (G m h : PolyExpr) : Prop :=
  ∀ j < degBound G + degBound m + degBound h + 1,
    k * eval1 G (j : ℤ) = eval1 m (j : ℤ) * eval1 h (j : ℤ)

instance (k : ℤ) (G m h : PolyExpr) : Decidable (IdentityCheck k G m h) :=
  inferInstanceAs (Decidable (∀ j < _, _))

/-- An identity checked at `deg + 1` integer points holds at every real point. -/
theorem eval1_eq_of_identityCheck {k : ℤ} {G m h : PolyExpr} (hc : IdentityCheck k G m h)
    (t : ℝ) : k * eval1 G t = eval1 m t * eval1 h t := by
  have h1 := natDegree_toPoly_le G
  have h2 := natDegree_toPoly_le m
  have h3 := natDegree_toPoly_le h
  have hdeg : (C k * toPoly G - toPoly m * toPoly h).natDegree
      < degBound G + degBound m + degBound h + 1 := by
    have h4 : (C k * toPoly G - toPoly m * toPoly h).natDegree
        ≤ degBound G + degBound m + degBound h := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have hk := natDegree_mul_le (p := C k) (q := toPoly G)
        rw [natDegree_C, zero_add] at hk
        exact hk.trans (h1.trans (by omega))
      · exact natDegree_mul_le.trans (by omega)
    omega
  have e : ∀ (g : PolyExpr) (j : ℕ), (toPoly g).eval (j : ℤ) = eval1 g (j : ℤ) := by
    intro g j
    rw [← aeval_toPoly, Polynomial.coe_aeval_eq_eval]
  have hev : ∀ j : ℕ, j < degBound G + degBound m + degBound h + 1 →
      (C k * toPoly G - toPoly m * toPoly h).eval ((j : ℕ) : ℤ) = 0 := by
    intro j hj
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, e]
    exact sub_eq_zero.mpr (hc j hj)
  have hF0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (C k * toPoly G - toPoly m * toPoly h)
    (f := fun j : Fin (degBound G + degBound m + degBound h + 1) => ((j : ℕ) : ℤ))
    (fun a b hab => Fin.ext (Nat.cast_injective hab))
    (fun j => hev j j.isLt)
    (by rw [Fintype.card_fin]; exact hdeg)
  have h5 := congrArg (aeval t) hF0
  simp only [map_sub, map_mul, map_zero, aeval_C, aeval_toPoly, algebraMap_int_eq,
    Int.coe_castRingHom] at h5
  linarith

/-- A polynomial identity passes the check at points. -/
theorem identityCheck_of_toPoly {k : ℤ} {G m h : PolyExpr}
    (hc : C k * toPoly G = toPoly m * toPoly h) : IdentityCheck k G m h := by
  intro j _
  have h1 := congrArg (aeval (j : ℤ)) hc
  simp only [map_mul, aeval_C, aeval_toPoly, algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_id] at h1
  exact h1

/-! ### Primitive recursiveness -/

/-- The univariate reading is a fold in which every variable is `t`. -/
theorem eval1_eq_fold (g : PolyExpr) (t : ℤ) :
    eval1 g t = g.fold (fun _ => t) (fun c => c) (· + ·) (· * ·) := by
  induction g with
  | var i => simp [eval1]
  | const c => simp [eval1]
  | add p q hp hq =>
    rw [PolyExpr.fold_add, ← hp, ← hq]
    simp [eval1]
  | mul p q hp hq =>
    rw [PolyExpr.fold_mul, ← hp, ← hq]
    simp [eval1]

/-- Evaluation of the univariate reading at an integer is primitive recursive. -/
theorem primrec_eval1 : Primrec₂ fun (g : PolyExpr) (t : ℤ) => eval1 g t := by
  have hv : Primrec₂ fun (t : ℤ) (_ : ℕ) => t := Primrec₂.left
  have hc : Primrec₂ fun (_ : ℤ) (c : ℤ) => c := Primrec₂.right
  have ha : Primrec₂ fun (_ : ℤ) (s : ℤ × ℤ) => s.1 + s.2 :=
    Primrec₂.mk (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hm : Primrec₂ fun (_ : ℤ) (s : ℤ × ℤ) => s.1 * s.2 :=
    Primrec₂.mk (Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have h := PolyExpr.primrec_fold (α := ℤ) (σ := ℤ) (fv := fun t _ => t) (fc := fun _ c => c)
    (fa := fun _ a b => a + b) (fm := fun _ a b => a * b) hv hc ha hm
  exact h.swap.of_eq fun g t => (eval1_eq_fold g t).symm

/-- The degree bound is primitive recursive. -/
theorem primrec_degBound : Primrec degBound := by
  have hv : Primrec₂ fun (_ : Unit) (_ : ℕ) => (1 : ℕ) := Primrec₂.const 1
  have hc : Primrec₂ fun (_ : Unit) (_ : ℤ) => (0 : ℕ) := Primrec₂.const 0
  have hmx : Primrec₂ fun (_ : Unit) (s : ℕ × ℕ) => max s.1 s.2 :=
    Primrec₂.mk (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hadd : Primrec₂ fun (_ : Unit) (s : ℕ × ℕ) => s.1 + s.2 :=
    Primrec₂.mk (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have h := PolyExpr.primrec_fold (α := Unit) (σ := ℕ) (fv := fun _ _ => 1)
    (fc := fun _ _ => 0) (fa := fun _ a b => max a b) (fm := fun _ a b => a + b) hv hc hmx hadd
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun p => rfl

/-- Homogenized evaluation is primitive recursive. -/
theorem primrec_homEval : Primrec fun x : (ℤ × ℕ) × PolyExpr => homEval x.1.1 x.1.2 x.2 := by
  have hv : Primrec₂ fun (x : ℤ × ℕ) (_ : ℕ) => (x.1, (1 : ℕ)) :=
    Primrec₂.mk (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const 1))
  have hc : Primrec₂ fun (_ : ℤ × ℕ) (c : ℤ) => (c, (0 : ℕ)) :=
    Primrec₂.mk (Primrec.pair Primrec.snd (Primrec.const 0))
  -- the power of the denominator `b = x.2` in the homogenized addition
  have hb : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hu1 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu2 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hv1 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv2 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) => max p.2.1.2 p.2.2.2 :=
    Primrec.nat_max.comp hu2 hv2
  have hpw1 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) =>
      (p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.1.2) :=
    Primrec.int_natCast_pow.comp hb (Primrec.nat_sub.comp hk hu2)
  have hpw2 : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) =>
      (p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.2.2) :=
    Primrec.int_natCast_pow.comp hb (Primrec.nat_sub.comp hk hv2)
  have hsum : Primrec fun p : (ℤ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ)) =>
      p.2.1.1 * (p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.1.2) +
        p.2.2.1 * (p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.2.2) :=
    Primrec.int_add.comp (Primrec.int_mul.comp hu1 hpw1) (Primrec.int_mul.comp hv1 hpw2)
  have ha : Primrec₂ fun (x : ℤ × ℕ) (s : (ℤ × ℕ) × (ℤ × ℕ)) =>
      (s.1.1 * (x.2 : ℤ) ^ (max s.1.2 s.2.2 - s.1.2) +
        s.2.1 * (x.2 : ℤ) ^ (max s.1.2 s.2.2 - s.2.2), max s.1.2 s.2.2) :=
    Primrec₂.mk (Primrec.pair hsum hk)
  have hm : Primrec₂ fun (_ : ℤ × ℕ) (s : (ℤ × ℕ) × (ℤ × ℕ)) => (s.1.1 * s.2.1, s.1.2 + s.2.2) :=
    Primrec₂.mk (Primrec.pair
      (Primrec.int_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have h := PolyExpr.primrec_fold (α := ℤ × ℕ) (σ := ℤ × ℕ) (fv := fun x _ => (x.1, 1))
    (fc := fun _ c => (c, 0))
    (fa := fun x u v => (u.1 * (x.2 : ℤ) ^ (max u.2 v.2 - u.2) +
      v.1 * (x.2 : ℤ) ^ (max u.2 v.2 - v.2), max u.2 v.2))
    (fm := fun _ u v => (u.1 * v.1, u.2 + v.2)) hv hc ha hm
  exact (h.comp Primrec.fst Primrec.snd).of_eq fun x => rfl

/-- Homogenized substitution is primitive recursive. -/
theorem primrec_homSubst :
    Primrec fun x : (List PolyExpr × ℕ) × PolyExpr => homSubst x.1.1 x.1.2 x.2 := by
  have hv : Primrec₂ fun (x : List PolyExpr × ℕ) (i : ℕ) =>
      (x.1.getD i (PolyExpr.const 0), (1 : ℕ)) :=
    Primrec₂.mk (Primrec.pair ((Primrec.list_getD (PolyExpr.const 0)).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 1))
  have hc : Primrec₂ fun (_ : List PolyExpr × ℕ) (c : ℤ) => (PolyExpr.const c, (0 : ℕ)) :=
    Primrec₂.mk (Primrec.pair (PolyExpr.primrec_const.comp Primrec.snd) (Primrec.const 0))
  -- the projections of the pair `p = (x, (s₁, s₂))`, `x = (qs, d)`
  have hd : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hu1 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu2 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hv1 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv2 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      max p.2.1.2 p.2.2.2 := Primrec.nat_max.comp hu2 hv2
  have hc1 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      PolyExpr.const ((p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.1.2)) :=
    PolyExpr.primrec_const.comp (Primrec.int_natCast_pow.comp hd (Primrec.nat_sub.comp hk hu2))
  have hc2 : Primrec fun p : (List PolyExpr × ℕ) × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      PolyExpr.const ((p.1.2 : ℤ) ^ (max p.2.1.2 p.2.2.2 - p.2.2.2)) :=
    PolyExpr.primrec_const.comp (Primrec.int_natCast_pow.comp hd (Primrec.nat_sub.comp hk hv2))
  have ha : Primrec₂ fun (x : List PolyExpr × ℕ) (s : (PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (PolyExpr.add (PolyExpr.mul s.1.1 (PolyExpr.const ((x.2 : ℤ) ^
          (max s.1.2 s.2.2 - s.1.2))))
        (PolyExpr.mul s.2.1 (PolyExpr.const ((x.2 : ℤ) ^ (max s.1.2 s.2.2 - s.2.2)))),
        max s.1.2 s.2.2) :=
    Primrec₂.mk (Primrec.pair
      (PolyExpr.primrec₂_add.comp (PolyExpr.primrec₂_mul.comp hu1 hc1)
        (PolyExpr.primrec₂_mul.comp hv1 hc2)) hk)
  have hm : Primrec₂ fun (_ : List PolyExpr × ℕ) (s : (PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (PolyExpr.mul s.1.1 s.2.1, s.1.2 + s.2.2) :=
    Primrec₂.mk (Primrec.pair (PolyExpr.primrec₂_mul.comp hu1 hv1)
      (Primrec.nat_add.comp hu2 hv2))
  have h := PolyExpr.primrec_fold (α := List PolyExpr × ℕ) (σ := PolyExpr × ℕ)
    (fv := fun x i => (x.1.getD i (PolyExpr.const 0), 1))
    (fc := fun _ c => (PolyExpr.const c, 0))
    (fa := fun x u v => (PolyExpr.add (PolyExpr.mul u.1 (PolyExpr.const ((x.2 : ℤ) ^
        (max u.2 v.2 - u.2)))) (PolyExpr.mul v.1 (PolyExpr.const ((x.2 : ℤ) ^
        (max u.2 v.2 - v.2)))), max u.2 v.2))
    (fm := fun _ u v => (PolyExpr.mul u.1 v.1, u.2 + v.2)) hv hc ha hm
  exact (h.comp Primrec.fst Primrec.snd).of_eq fun x => rfl

/-- The value and Lipschitz bounds are primitive recursive. -/
theorem primrec_lipBound : Primrec₂ lipBound := by
  have hv : Primrec₂ fun (B : ℕ) (_ : ℕ) => (B, (1 : ℕ)) :=
    Primrec₂.mk (Primrec.pair Primrec.fst (Primrec.const 1))
  have hc : Primrec₂ fun (_ : ℕ) (c : ℤ) => (c.natAbs, (0 : ℕ)) :=
    Primrec₂.mk (Primrec.pair (Primrec.int_natAbs.comp Primrec.snd) (Primrec.const 0))
  have ha : Primrec₂ fun (_ : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) => (s.1.1 + s.2.1, s.1.2 + s.2.2) :=
    Primrec₂.mk (Primrec.pair
      (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hm : Primrec₂ fun (_ : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) =>
      (s.1.1 * s.2.1, s.1.2 * s.2.1 + s.1.1 * s.2.2) :=
    Primrec₂.mk (Primrec.pair
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h := PolyExpr.primrec_fold (α := ℕ) (σ := ℕ × ℕ) (fv := fun B _ => (B, 1))
    (fc := fun _ c => (c.natAbs, 0)) (fa := fun _ u v => (u.1 + v.1, u.2 + v.2))
    (fm := fun _ u v => (u.1 * v.1, u.2 * v.1 + u.1 * v.2)) hv hc ha hm
  exact Primrec₂.of_eq h fun B g => rfl

/-- The check of an identity at points is primitive recursive. -/
theorem primrecPred_identityCheck :
    PrimrecPred fun x : ℤ × PolyExpr × PolyExpr × PolyExpr =>
      IdentityCheck x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hf : Primrec fun x : ℤ × PolyExpr × PolyExpr × PolyExpr =>
      degBound x.2.1 + degBound x.2.2.1 + degBound x.2.2.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (primrec_degBound.comp (Primrec.fst.comp Primrec.snd))
      (primrec_degBound.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_degBound.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.const 1)
  have hk : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hG : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hh : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hjz : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ => (p.2 : ℤ) :=
    Primrec.int_natCast.comp Primrec.snd
  have hL : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ =>
      p.1.1 * eval1 p.1.2.1 (p.2 : ℤ) :=
    Primrec.int_mul.comp hk (primrec_eval1.comp hG hjz)
  have hRR : Primrec fun p : (ℤ × PolyExpr × PolyExpr × PolyExpr) × ℕ =>
      eval1 p.1.2.2.1 (p.2 : ℤ) * eval1 p.1.2.2.2 (p.2 : ℤ) :=
    Primrec.int_mul.comp (primrec_eval1.comp hm hjz) (primrec_eval1.comp hh hjz)
  have hR : PrimrecRel fun (x : ℤ × PolyExpr × PolyExpr × PolyExpr) (j : ℕ) =>
      x.1 * eval1 x.2.1 (j : ℤ) = eval1 x.2.2.1 (j : ℤ) * eval1 x.2.2.2 (j : ℤ) :=
    Primrec.eq.comp hL hRR
  exact (PrimrecRel.forall_lt_comp hf hR).of_eq fun x => Iff.rfl

end PosetLaws.Tools.IntPoly
