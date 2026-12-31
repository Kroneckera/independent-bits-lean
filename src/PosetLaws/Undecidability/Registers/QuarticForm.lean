/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Registers.Quartic
public import ComputableAnalysis.Computability.Primrec.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination

/-!
# Natural quadratic systems as one packed quartic question

Systems of equations between natural quadratic forms, as one packed quartic question
(GUIDE.md §6.3, the front end of the register compiler).

A natural quadratic form is a list of terms `(c, i, j)` for `c · n i · n j`; an equation is a
pair `(L, R)` of forms, read `L = R`. A system `E` holds at `n` exactly when
`∑ (L² + R²) = ∑ 2 L R`. Both sides are quartic forms with natural coefficients `pos a`, `neg a`
at the multi-indices `a = i + K j + K² r + K³ q < K ⁴` (unknowns below `K`). With `M` the sum of
all coefficients of the right side and `w a = M + pos a - neg a`, and since the monomials
`quartMono K n a` add up to `(∑ i < K, n i) ⁴`, the packed quartic question on
`quarticDatum K E = (K, M, w)` asks exactly for a solution of `E` with `n 0 = 1`
(`quarticQuestion_quarticDatum_iff`). The datum is primitive recursive in `K` and `E`
(`primrec₂_quarticDatum`).
-/

@[expose] public section

open Finset

namespace PosetLaws.Undecidability

/-- A quadratic form with natural coefficients: a term `(c, i, j)` stands for `c * n i * n j`. -/
abbrev NatQuad : Type := List (ℕ × ℕ × ℕ)

/-- An equation `L = R` between two natural quadratic forms. -/
abbrev NatQuadEq : Type := NatQuad × NatQuad

namespace NatQuad

/-- The value of a natural quadratic form at `n`. -/
def eval (Q : NatQuad) (n : ℕ → ℕ) : ℕ :=
  (Q.map fun t => t.1 * n t.2.1 * n t.2.2).sum

/-- Every unknown of `Q` has index below `K`. -/
def IndicesLT (Q : NatQuad) (K : ℕ) : Prop :=
  ∀ t ∈ Q, t.2.1 < K ∧ t.2.2 < K

@[simp] theorem eval_nil (n : ℕ → ℕ) : eval [] n = 0 := rfl

@[simp] theorem eval_cons (t : ℕ × ℕ × ℕ) (Q : NatQuad) (n : ℕ → ℕ) :
    eval (t :: Q) n = t.1 * n t.2.1 * n t.2.2 + eval Q n := by
  simp [eval]

theorem IndicesLT.mono {Q : NatQuad} {K K' : ℕ} (h : Q.IndicesLT K) (hK : K ≤ K') :
    Q.IndicesLT K' := fun t ht => ⟨(h t ht).1.trans_le hK, (h t ht).2.trans_le hK⟩

end NatQuad

/-! ### Quartic forms -/

/-- The value of a quartic form given by its terms `(c, a)`, for `c * quartMono K n a`. -/
def quartEval (K : ℕ) (T : List (ℕ × ℕ)) (n : ℕ → ℕ) : ℕ :=
  (T.map fun t => t.1 * quartMono K n t.2).sum

/-- The product of two natural quadratic forms, as a quartic form. -/
def mulQuad (K : ℕ) (Q Q' : NatQuad) : List (ℕ × ℕ) :=
  Q.flatMap fun t => Q'.map fun t' => (t.1 * t'.1, quartIndex K t.2.1 t.2.2 t'.2.1 t'.2.2)

/-- The quartic form `∑ (L² + R²)` of a system of equations `L = R`. -/
def posForm (K : ℕ) (E : List NatQuadEq) : List (ℕ × ℕ) :=
  E.flatMap fun e => mulQuad K e.1 e.1 ++ mulQuad K e.2 e.2

/-- The quartic form `∑ 2 L R` of a system of equations `L = R`. -/
def negForm (K : ℕ) (E : List NatQuadEq) : List (ℕ × ℕ) :=
  E.flatMap fun e => mulQuad K e.1 e.2 ++ mulQuad K e.1 e.2

/-- The coefficient of a quartic form at the multi-index `a`. -/
def coeffAt (T : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  (T.map fun t => if t.2 = a then t.1 else 0).sum

/-- The sum of all coefficients of `negForm K E`, a bound for each of them. -/
def negMass (K : ℕ) (E : List NatQuadEq) : ℕ :=
  ((negForm K E).map Prod.fst).sum

/-- The datum `(K, M, w)` of the packed quartic question for a system `E` of equations between
natural quadratic forms in the unknowns below `K`: `M = negMass K E` and
`w a = M + pos a - neg a` for `a < K ⁴`. -/
def quarticDatum (K : ℕ) (E : List NatQuadEq) : ℕ × ℕ × List ℕ :=
  (K, negMass K E, (List.range (K ^ 4)).map fun a =>
    negMass K E + coeffAt (posForm K E) a - coeffAt (negForm K E) a)

theorem length_quarticDatum (K : ℕ) (E : List NatQuadEq) :
    (quarticDatum K E).2.2.length = (quarticDatum K E).1 ^ 4 := by
  simp [quarticDatum]

/-! ### Values -/

section values

variable {K : ℕ} {E : List NatQuadEq}

theorem quartEval_append (K : ℕ) (T T' : List (ℕ × ℕ)) (n : ℕ → ℕ) :
    quartEval K (T ++ T') n = quartEval K T n + quartEval K T' n := by
  simp [quartEval, List.map_append, List.sum_append]

theorem quartEval_flatMap {β : Type*} (K : ℕ) (l : List β) (f : β → List (ℕ × ℕ))
    (n : ℕ → ℕ) : quartEval K (l.flatMap f) n = (l.map fun b => quartEval K (f b) n).sum := by
  induction l with
  | nil => simp [quartEval]
  | cons b l ih => simp [List.flatMap_cons, quartEval_append, ih]

theorem quartEval_mulQuad {Q Q' : NatQuad} (hQ : Q.IndicesLT K) (hQ' : Q'.IndicesLT K)
    (n : ℕ → ℕ) : quartEval K (mulQuad K Q Q') n = Q.eval n * Q'.eval n := by
  rw [mulQuad, quartEval_flatMap, NatQuad.eval, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [quartEval, NatQuad.eval, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t' ht' => ?_)
  simp only [Function.comp_apply, quartMono_quartIndex n (hQ t ht).1 (hQ t ht).2 (hQ' t' ht').1
    (hQ' t' ht').2]
  ring

theorem quartEval_posForm (hE : ∀ e ∈ E, e.1.IndicesLT K ∧ e.2.IndicesLT K) (n : ℕ → ℕ) :
    quartEval K (posForm K E) n = (E.map fun e => e.1.eval n ^ 2 + e.2.eval n ^ 2).sum := by
  unfold posForm
  rw [quartEval_flatMap]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [quartEval_append, quartEval_mulQuad (hE e he).1 (hE e he).1 n,
    quartEval_mulQuad (hE e he).2 (hE e he).2 n]
  ring

theorem quartEval_negForm (hE : ∀ e ∈ E, e.1.IndicesLT K ∧ e.2.IndicesLT K) (n : ℕ → ℕ) :
    quartEval K (negForm K E) n = (E.map fun e => 2 * (e.1.eval n * e.2.eval n)).sum := by
  unfold negForm
  rw [quartEval_flatMap]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [quartEval_append, quartEval_mulQuad (hE e he).1 (hE e he).2 n]
  ring

/-- A sum of termwise-dominated terms `B ≤ A` is equal exactly when all terms are equal. -/
theorem list_map_sum_eq_iff_of_le {β : Type*} (l : List β) (A B : β → ℕ)
    (h : ∀ b ∈ l, B b ≤ A b) :
    (l.map A).sum = (l.map B).sum ↔ ∀ b ∈ l, A b = B b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hx := h x (by simp)
    have hl : (l.map B).sum ≤ (l.map A).sum :=
      List.sum_le_sum fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro e
      exact ⟨by omega, ih'.1 (by omega)⟩
    · rintro ⟨e1, e2⟩
      have := ih'.2 e2
      omega

/-- A sum of `f² + g²` equals the sum of `2 f g` exactly when `f = g` termwise. -/
theorem sum_sq_add_sq_eq_iff {β : Type*} (l : List β) (f g : β → ℕ) :
    (l.map fun b => f b ^ 2 + g b ^ 2).sum = (l.map fun b => 2 * (f b * g b)).sum ↔
      ∀ b ∈ l, f b = g b := by
  have key : ∀ b, f b ^ 2 + g b ^ 2 = 2 * (f b * g b) ↔ f b = g b := by
    intro b
    constructor
    · intro e
      have e'' := congrArg (fun x : ℕ => (x : ℤ)) e
      push_cast at e''
      have e' : ((f b : ℤ) - g b) ^ 2 = 0 := by linear_combination e''
      have : (f b : ℤ) - g b = 0 := (pow_eq_zero_iff two_ne_zero).1 e'
      omega
    · intro e
      rw [e]
      ring
  have hle : ∀ b ∈ l, 2 * (f b * g b) ≤ f b ^ 2 + g b ^ 2 := by
    intro b _
    zify
    nlinarith [sq_nonneg ((f b : ℤ) - g b)]
  exact (list_map_sum_eq_iff_of_le l (fun b => f b ^ 2 + g b ^ 2)
    (fun b => 2 * (f b * g b)) hle).trans
    ⟨fun h b hb => (key b).1 (h b hb), fun h b hb => (key b).2 (h b hb)⟩

theorem lt_of_mem_mulQuad {Q Q' : NatQuad} (hQ : Q.IndicesLT K) (hQ' : Q'.IndicesLT K) :
    ∀ t ∈ mulQuad K Q Q', t.2 < K ^ 4 := by
  intro t ht
  unfold mulQuad at ht
  obtain ⟨t1, ht1, ht2⟩ := List.mem_flatMap.1 ht
  obtain ⟨t2, ht2', rfl⟩ := List.mem_map.1 ht2
  exact quartIndex_lt (hQ t1 ht1).1 (hQ t1 ht1).2 (hQ' t2 ht2').1 (hQ' t2 ht2').2

theorem lt_of_mem_forms (hE : ∀ e ∈ E, e.1.IndicesLT K ∧ e.2.IndicesLT K) :
    (∀ t ∈ posForm K E, t.2 < K ^ 4) ∧ ∀ t ∈ negForm K E, t.2 < K ^ 4 := by
  simp only [posForm, negForm, List.mem_flatMap, List.mem_append]
  constructor <;> rintro t ⟨e, he, h | h⟩ <;>
    first
    | exact lt_of_mem_mulQuad (hE e he).1 (hE e he).1 t h
    | exact lt_of_mem_mulQuad (hE e he).2 (hE e he).2 t h
    | exact lt_of_mem_mulQuad (hE e he).1 (hE e he).2 t h

theorem coeffAt_le_sum (T : List (ℕ × ℕ)) (a : ℕ) : coeffAt T a ≤ (T.map Prod.fst).sum := by
  induction T with
  | nil => simp [coeffAt]
  | cons t T ih =>
    simp only [coeffAt, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega

/-- Summing the coefficients against the monomials recovers the value of a quartic form. -/
theorem sum_coeffAt_mul_quartMono {T : List (ℕ × ℕ)} (hT : ∀ t ∈ T, t.2 < K ^ 4)
    (n : ℕ → ℕ) : ∑ a ∈ range (K ^ 4), coeffAt T a * quartMono K n a = quartEval K T n := by
  induction T with
  | nil => simp [coeffAt, quartEval]
  | cons t T ih =>
    have ht : t.2 < K ^ 4 := hT t (List.mem_cons_self)
    have ih' := ih fun s hs => hT s (List.mem_cons_of_mem _ hs)
    have h1 : ∀ a, coeffAt (t :: T) a * quartMono K n a =
        (if t.2 = a then t.1 * quartMono K n a else 0) + coeffAt T a * quartMono K n a := by
      intro a
      simp only [coeffAt, List.map_cons, List.sum_cons]
      split_ifs <;> ring
    rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, ih']
    simp only [quartEval, List.map_cons, List.sum_cons]
    rw [Finset.sum_ite_eq]
    simp [ht]

theorem getD_quarticDatum {a : ℕ} (ha : a < K ^ 4) :
    (quarticDatum K E).2.2.getD a 0 =
      negMass K E + coeffAt (posForm K E) a - coeffAt (negForm K E) a := by
  unfold quarticDatum
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
  simp

/-- The weighted sum of the packed question, with the right side `∑ 2 L R` added, is `M` times
the fourth power of `∑ n i` plus the left side `∑ (L² + R²)`. -/
theorem sum_weights_add (hE : ∀ e ∈ E, e.1.IndicesLT K ∧ e.2.IndicesLT K) (n : ℕ → ℕ) :
    ∑ a ∈ range (K ^ 4), (quarticDatum K E).2.2.getD a 0 * quartMono K n a +
        quartEval K (negForm K E) n =
      negMass K E * (∑ i ∈ range K, n i) ^ 4 + quartEval K (posForm K E) n := by
  rw [← sum_coeffAt_mul_quartMono (lt_of_mem_forms hE).2,
    ← sum_coeffAt_mul_quartMono (lt_of_mem_forms hE).1, ← sum_quartMono, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [getD_quarticDatum (mem_range.1 ha), ← add_mul, ← add_mul]
  congr 1
  have := coeffAt_le_sum (negForm K E) a
  unfold negMass
  omega

/-- **The packed quartic question of a system.** For a system of equations between natural
quadratic forms in the unknowns below `K`, the quartic question on `quarticDatum K E` asks for a
solution with `n 0 = 1`. -/
theorem quarticQuestion_quarticDatum_iff (hE : ∀ e ∈ E, e.1.IndicesLT K ∧ e.2.IndicesLT K) :
    QuarticQuestion (quarticDatum K E) ↔
      ∃ n : ℕ → ℕ, n 0 = 1 ∧ ∀ e ∈ E, e.1.eval n = e.2.eval n := by
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have key := sum_weights_add hE n
  change ∑ a ∈ range (K ^ 4), (quarticDatum K E).2.2.getD a 0 * quartMono K n a =
      negMass K E * (∑ i ∈ range K, n i) ^ 4 ↔ _
  rw [← sum_sq_add_sq_eq_iff E (fun e => e.1.eval n) (fun e => e.2.eval n),
    ← quartEval_posForm hE, ← quartEval_negForm hE]
  omega

end values

/-! ### Computability -/

theorem primrec_quartIndex {α : Type*} [Primcodable α] {K i j r q : α → ℕ} (hK : Primrec K)
    (hi : Primrec i) (hj : Primrec j) (hr : Primrec r) (hq : Primrec q) :
    Primrec fun a => quartIndex (K a) (i a) (j a) (r a) (q a) :=
  Primrec.nat_add.comp hi <| Primrec.nat_mul.comp hK <| Primrec.nat_add.comp hj <|
    Primrec.nat_mul.comp hK <| Primrec.nat_add.comp hr <| Primrec.nat_mul.comp hK hq

theorem primrec₂_mulQuad :
    Primrec₂ fun (K : ℕ) (Q : NatQuad × NatQuad) => mulQuad K Q.1 Q.2 := by
  -- the term `(c c', quartIndex K i j i' j')` of `t = (c, i, j)` and `t' = (c', i', j')`
  have hterm : Primrec₂ fun (z : (ℕ × NatQuad × NatQuad) × (ℕ × ℕ × ℕ)) (t' : ℕ × ℕ × ℕ) =>
      (z.2.1 * t'.1, quartIndex z.1.1 z.2.2.1 z.2.2.2 t'.2.1 t'.2.2) :=
    Primrec₂.mk <| Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst)) (Primrec.fst.comp Primrec.snd)) <| primrec_quartIndex
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrow : Primrec₂ fun (p : ℕ × NatQuad × NatQuad) (t : ℕ × ℕ × ℕ) =>
      p.2.2.map fun t' => (t.1 * t'.1, quartIndex p.1 t.2.1 t.2.2 t'.2.1 t'.2.2) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hterm
  exact (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hrow).of_eq fun _ => rfl

/-- `(K, E) ↦ E.flatMap fun e => mulQuad K (f e) (g e) ++ mulQuad K (f' e) (g' e)` is primitive
recursive for primitive recursive selections `f, g, f', g'` of the sides of `e`. -/
theorem primrec₂_flatMap_mulQuad {f g f' g' : NatQuadEq → NatQuad} (hf : Primrec f)
    (hg : Primrec g) (hf' : Primrec f') (hg' : Primrec g') :
    Primrec₂ fun (K : ℕ) (E : List NatQuadEq) =>
      E.flatMap fun e => mulQuad K (f e) (g e) ++ mulQuad K (f' e) (g' e) := by
  have hK : Primrec fun q : (ℕ × List NatQuadEq) × NatQuadEq => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have h : Primrec₂ fun (a : ℕ × List NatQuadEq) (e : NatQuadEq) =>
      mulQuad a.1 (f e) (g e) ++ mulQuad a.1 (f' e) (g' e) :=
    Primrec.list_append.comp
      (primrec₂_mulQuad.comp hK (Primrec.pair (hf.comp Primrec.snd) (hg.comp Primrec.snd)))
      (primrec₂_mulQuad.comp hK (Primrec.pair (hf'.comp Primrec.snd) (hg'.comp Primrec.snd)))
  exact (Primrec.list_flatMap Primrec.snd h).of_eq fun _ => rfl

theorem primrec₂_posForm : Primrec₂ posForm :=
  primrec₂_flatMap_mulQuad Primrec.fst Primrec.fst Primrec.snd Primrec.snd

theorem primrec₂_negForm : Primrec₂ negForm :=
  primrec₂_flatMap_mulQuad Primrec.fst Primrec.snd Primrec.fst Primrec.snd

theorem primrec₂_coeffAt : Primrec₂ coeffAt :=
  Primrec.list_sum <| Primrec.list_map Primrec.fst <| Primrec₂.mk <|
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd) (Primrec.const 0)

theorem primrec₂_quarticDatum : Primrec₂ quarticDatum := by
  have hneg : Primrec fun q : ℕ × List NatQuadEq => negMass q.1 q.2 :=
    Primrec.list_sum <| Primrec.list_map primrec₂_negForm (Primrec.fst.comp Primrec.snd)
  have hcoeff {F : ℕ → List NatQuadEq → List (ℕ × ℕ)} (hF : Primrec₂ F) :
      Primrec fun r : (ℕ × List NatQuadEq) × ℕ => coeffAt (F r.1.1 r.1.2) r.2 :=
    primrec₂_coeffAt.comp (hF.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hw : Primrec₂ fun (q : ℕ × List NatQuadEq) (a : ℕ) =>
      negMass q.1 q.2 + coeffAt (posForm q.1 q.2) a - coeffAt (negForm q.1 q.2) a :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp (hneg.comp Primrec.fst) (hcoeff primrec₂_posForm))
      (hcoeff primrec₂_negForm)
  have hK4 : Primrec fun q : ℕ × List NatQuadEq => q.1 ^ 4 :=
    Primrec.nat_pow.comp Primrec.fst (Primrec.const 4)
  exact (Primrec.pair Primrec.fst (Primrec.pair hneg
    (Primrec.list_map (Primrec.list_range.comp hK4) hw))).of_eq fun _ => rfl

end PosetLaws.Undecidability
