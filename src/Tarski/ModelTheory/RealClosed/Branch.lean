/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.Primrec
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.List.Forall2

/-!
# Guarded case distinctions

Quantifier elimination computes with polynomials whose coefficients are terms in parameters, and
must distinguish cases according to the signs of such terms. A `Tarski.Branch α` records such a
computation as the list of its outcomes: each branch is a quantifier-free *guard* formula in the
parameters together with a value. `Branch.pure`, `Branch.bind` and `Branch.map` make it a monad
(the guards of nested branches are conjoined); `Branch.sign t` distinguishes the three signs of a
term and `Branch.isZero t` whether it vanishes; `Branch.traverse` runs a computation on each
element of a list; `Branch.iterate` iterates a step.

The meaning of a branching under an environment is given by `Branch.Spec env m P`: some guard
holds, and every branch whose guard holds has a value satisfying `P` (a Hoare-style
specification). Specifications compose along `bind`, `traverse` and `iterate`. A branching with
Boolean values gives the quantifier-free formula `Branch.toFormula`, the disjunction of the
guards of the branches with value `true`; it holds iff the value of the branch that applies is
`true`.

All these operations are primitive recursive when their arguments are.

## References

* [C. Cohen, A. Mahboubi, *Formal proofs in real algebraic geometry*][cohen12], §4 (quantifier
  elimination programs written in continuation passing style over formulas).
-/

@[expose] public section

namespace Tarski

/-- A guarded case distinction: a list of branches, each a quantifier-free guard formula and a
value. -/
abbrev Branch (α : Type*) := List (Formula × α)

namespace Branch

variable {α β γ : Type*}

/-- The branching with a single branch, with the true guard. -/
def pure (a : α) : Branch α := [(.top, a)]

/-- Continue each branch of `m` with the branching `f` of its value, conjoining the guards. -/
def bind (m : Branch α) (f : α → Branch β) : Branch β :=
  List.flatMap (fun b => List.map (fun c => (b.1.and c.1, c.2)) (f b.2)) m

/-- Apply a function to the values. -/
def map (f : α → β) (m : Branch α) : Branch β := List.map (fun b => (b.1, f b.2)) m

/-- Case distinction on the sign of a term: the values are `0`, `1` and `-1`. -/
def sign (t : Term) : Branch ℤ := [(.eqZero t, 0), (.pos t, 1), (.pos t.neg, -1)]

/-- Case distinction on whether a term vanishes. -/
def isZero (t : Term) : Branch Bool := [(.eqZero t, true), (.not (.eqZero t), false)]

/-- Run a branching computation on each element of a list, collecting the values. -/
def traverse (f : α → Branch β) (l : List α) : Branch (List β) :=
  l.foldr (fun a m => bind (f a) fun b => map (b :: ·) m) (pure [])

/-- Iterate a branching step `n` times. -/
def iterate (f : α → Branch α) (n : ℕ) (m : Branch α) : Branch α := (fun m => bind m f)^[n] m

/-- The quantifier-free formula of a branching with Boolean values: the disjunction of the guards
of its branches with value `true`. -/
def toFormula (m : Branch Bool) : Formula :=
  Formula.disj (List.map (fun b => if b.2 then b.1 else .bot) m)

/-- All guards are quantifier free. -/
def IsQF (m : Branch α) : Prop := ∀ b ∈ m, b.1.IsQF

/-! ### Specifications -/

section Spec

variable {K : Type*} [CommRing K] [LT K] (env : ℕ → K)

/-- The specification `P` of a branching under the environment `env`: some guard holds, and every
branch whose guard holds has a value satisfying `P`. -/
def Spec (m : Branch α) (P : α → Prop) : Prop :=
  (∃ b ∈ m, b.1.Holds env) ∧ ∀ b ∈ m, b.1.Holds env → P b.2

variable {env}

theorem spec_pure {P : α → Prop} {a : α} (h : P a) : Spec env (pure a) P := by
  unfold Spec Branch.pure
  refine ⟨⟨(.top, a), List.mem_singleton.2 rfl, Formula.holds_top⟩, ?_⟩
  intro b hb _
  rw [List.mem_singleton.1 hb]
  exact h

theorem Spec.mono {m : Branch α} {P Q : α → Prop} (h : Spec env m P) (hPQ : ∀ a, P a → Q a) :
    Spec env m Q := by
  unfold Spec at *
  exact ⟨h.1, fun b hb hg => hPQ _ (h.2 b hb hg)⟩

theorem Spec.bind {m : Branch α} {f : α → Branch β} {P : α → Prop} {Q : β → Prop}
    (hm : Spec env m P) (hf : ∀ a, P a → Spec env (f a) Q) : Spec env (m.bind f) Q := by
  unfold Spec at *
  obtain ⟨⟨b₀, hb₀, hg₀⟩, hm2⟩ := hm
  obtain ⟨⟨c₀, hc₀, hgc₀⟩, -⟩ := hf _ (hm2 b₀ hb₀ hg₀)
  refine ⟨⟨(b₀.1.and c₀.1, c₀.2), ?_, ?_⟩, ?_⟩
  · unfold Branch.bind
    exact List.mem_flatMap.2 ⟨b₀, hb₀, List.mem_map.2 ⟨c₀, hc₀, rfl⟩⟩
  · exact (Formula.holds_and _ _).2 ⟨hg₀, hgc₀⟩
  · intro b hb hg
    unfold Branch.bind at hb
    obtain ⟨b', hb', hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hg' := (Formula.holds_and _ _).1 hg
    have key := hf b'.2 (hm2 b' hb' hg'.1)
    exact key.2 c hc hg'.2

theorem Spec.map {m : Branch α} {f : α → β} {P : β → Prop} (hm : Spec env m fun a => P (f a)) :
    Spec env (m.map f) P := by
  unfold Spec at *
  obtain ⟨⟨b, hb, hg⟩, h2⟩ := hm
  refine ⟨⟨(b.1, f b.2), ?_, hg⟩, ?_⟩
  · unfold Branch.map
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  · intro c hc hg'
    unfold Branch.map at hc
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc
    exact h2 b' hb' hg'

theorem spec_isZero (t : Term) : Spec env (isZero t) fun b => b = true ↔ t.eval env = 0 := by
  unfold Spec
  refine ⟨?_, ?_⟩
  · by_cases h : t.eval env = 0
    · exact ⟨(.eqZero t, true), by simp [isZero], h⟩
    · exact ⟨(.not (.eqZero t), false), by simp [isZero], h⟩
  · simp only [isZero, List.mem_cons, List.mem_nil_iff, or_false]
    rintro b (rfl | rfl) hg <;> simpa using hg

theorem spec_traverse {f : α → Branch β} {R : α → β → Prop} {l : List α}
    (h : ∀ a ∈ l, Spec env (f a) (R a)) : Spec env (traverse f l) (List.Forall₂ R l) := by
  induction l with
  | nil => exact spec_pure List.Forall₂.nil
  | cons a l ih =>
    change Spec env (bind (f a) fun b => map (b :: ·) (traverse f l)) (List.Forall₂ R (a :: l))
    refine Spec.bind (h a (by simp)) fun b hb => ?_
    refine Spec.map (Spec.mono (ih fun a' ha' => h a' (by simp [ha'])) fun c hc => ?_)
    exact List.Forall₂.cons hb hc

/-- Iteration of a step that lowers the index of a family of specifications. -/
theorem spec_iterate {f : α → Branch α} {P : ℕ → α → Prop}
    (hf : ∀ k a, P (k + 1) a → Spec env (f a) (P k)) (n : ℕ) {m : Branch α}
    (hm : Spec env m (P n)) : Spec env (iterate f n m) (P 0) := by
  induction n generalizing m with
  | zero => exact hm
  | succ n ih =>
    change Spec env (iterate f n (bind m f)) (P 0)
    exact ih (Spec.bind hm (hf n))

theorem holds_toFormula {m : Branch Bool} {Q : Prop} (h : Spec env m fun b => b = true ↔ Q) :
    (toFormula m).Holds env ↔ Q := by
  obtain ⟨⟨b₀, hb₀, hg₀⟩, h2⟩ := h
  simp only [toFormula, Formula.holds_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hholds⟩
    cases hv : b.2
    · simp [hv] at hholds
    · exact (h2 b hb (by simpa [hv] using hholds)).1 hv
  · exact fun hQ => ⟨b₀.1, ⟨b₀, hb₀, by simp [(h2 b₀ hb₀ hg₀).2 hQ]⟩, hg₀⟩

end Spec

theorem spec_sign {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (env : ℕ → K)
    (t : Term) : Spec env (sign t) (· = (SignType.sign (t.eval env) : ℤ)) := by
  unfold Spec
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (t.eval env) 0 with h | h | h
    · exact ⟨(.pos t.neg, -1), by simp [sign], by simpa using h⟩
    · exact ⟨(.eqZero t, 0), by simp [sign], h⟩
    · exact ⟨(.pos t, 1), by simp [sign], h⟩
  · simp only [sign, List.mem_cons, List.mem_nil_iff, or_false]
    rintro b (rfl | rfl | rfl) hg
    · simp [(Formula.holds_eqZero t).1 hg]
    · simp [sign_pos ((Formula.holds_pos t).1 hg)]
    · simp [sign_neg (by simpa using hg : t.eval env < 0)]

/-! ### Quantifier-free guards -/

theorem isQF_pure (a : α) : (pure a).IsQF := by
  unfold IsQF Branch.pure
  intro b hb
  rw [List.mem_singleton.1 hb]
  exact Formula.isQF_top

theorem IsQF.bind {m : Branch α} {f : α → Branch β} (hm : m.IsQF) (hf : ∀ a, (f a).IsQF) :
    (m.bind f).IsQF := by
  unfold IsQF Branch.bind at *
  intro b hb
  obtain ⟨b', hb', hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact Formula.isQF_and.2 ⟨hm b' hb', hf b'.2 c hc⟩

theorem IsQF.map {m : Branch α} (f : α → β) (hm : m.IsQF) : (m.map f).IsQF := by
  unfold IsQF Branch.map at *
  intro b hb
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
  exact hm b' hb'

theorem isQF_sign (t : Term) : (sign t).IsQF := by
  unfold IsQF sign
  intro b hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp

theorem isQF_isZero (t : Term) : (isZero t).IsQF := by
  unfold IsQF isZero
  intro b hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl <;> simp

theorem isQF_traverse {f : α → Branch β} (hf : ∀ a, (f a).IsQF) (l : List α) :
    (traverse f l).IsQF := by
  induction l with
  | nil => exact isQF_pure _
  | cons a l ih =>
    change (bind (f a) fun b => map (b :: ·) (traverse f l)).IsQF
    exact IsQF.bind (hf a) fun b => IsQF.map (b :: ·) ih

theorem IsQF.iterate {f : α → Branch α} (hf : ∀ a, (f a).IsQF) (n : ℕ) {m : Branch α}
    (hm : m.IsQF) : (iterate f n m).IsQF := by
  induction n generalizing m with
  | zero => exact hm
  | succ n ih =>
    change (Branch.iterate f n (Branch.bind m f)).IsQF
    exact ih (IsQF.bind hm hf)

theorem IsQF.toFormula {m : Branch Bool} (hm : m.IsQF) : m.toFormula.IsQF := by
  unfold IsQF at hm
  unfold Branch.toFormula
  apply Formula.isQF_disj
  intro φ hφ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hφ
  split
  · exact hm b hb
  · exact Formula.isQF_bot

/-! ### Primitive recursiveness -/

variable [Primcodable α] [Primcodable β] [Primcodable γ]

theorem primrec_pure : Primrec (pure : α → Branch α) :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.const _) Primrec.id) (Primrec.const [])

theorem primrec_bind {f : γ → Branch α} {g : γ → α → Branch β} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun c => (f c).bind (g c) := by
  have hA : Primrec fun p : γ × (Formula × α) => g p.1 p.2.2 :=
    hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hB : Primrec₂ fun (p : γ × (Formula × α)) (x : Formula × β) => (p.2.1.and x.1, x.2) :=
    Primrec₂.mk (Primrec.pair
      (Formula.primrec₂_and.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  have hC : Primrec₂ fun (c : γ) (b : Formula × α) =>
      List.map (fun x : Formula × β => (b.1.and x.1, x.2)) (g c b.2) :=
    Primrec₂.mk (Primrec.list_map hA hB)
  exact Primrec.list_flatMap hf hC

theorem primrec_map {f : γ → Branch α} {g : γ → α → β} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun c => (f c).map (g c) := by
  have hA : Primrec₂ fun (c : γ) (b : Formula × α) => (b.1, g c b.2) :=
    Primrec₂.mk (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_map hf hA

theorem primrec_sign : Primrec sign := by
  have e₁ : Primrec fun t : Term => (Formula.eqZero t, (0 : ℤ)) :=
    Primrec.pair (Formula.primrec_eqZero.comp Primrec.id) (Primrec.const _)
  have e₂ : Primrec fun t : Term => (Formula.pos t, (1 : ℤ)) :=
    Primrec.pair (Formula.primrec_pos.comp Primrec.id) (Primrec.const _)
  have e₃ : Primrec fun t : Term => (Formula.pos t.neg, (-1 : ℤ)) :=
    Primrec.pair (Formula.primrec_pos.comp Term.primrec_neg) (Primrec.const _)
  exact Primrec.list_cons.comp e₁ (Primrec.list_cons.comp e₂
    (Primrec.list_cons.comp e₃ (Primrec.const ([] : List (Formula × ℤ)))))

theorem primrec_isZero : Primrec isZero := by
  have e₁ : Primrec fun t : Term => (Formula.eqZero t, true) :=
    Primrec.pair (Formula.primrec_eqZero.comp Primrec.id) (Primrec.const _)
  have e₂ : Primrec fun t : Term => (Formula.not (Formula.eqZero t), false) :=
    Primrec.pair (Formula.primrec_not.comp (Formula.primrec_eqZero.comp Primrec.id))
      (Primrec.const _)
  exact Primrec.list_cons.comp e₁ (Primrec.list_cons.comp e₂
    (Primrec.const ([] : List (Formula × Bool))))

theorem primrec_traverse {f : γ → α → Branch β} {l : γ → List α} (hf : Primrec₂ f)
    (hl : Primrec l) : Primrec fun c => traverse (f c) (l c) := by
  -- the step `(c, (a, s)) ↦ bind (f c a) (fun b => map (b :: ·) s)`
  have hmap : Primrec₂ fun (p : γ × (α × Branch (List β))) (b : β) =>
      (p.2.2).map fun x => b :: x :=
    Primrec₂.mk (primrec_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hbind : Primrec fun p : γ × (α × Branch (List β)) =>
      (f p.1 p.2.1).bind fun b => (p.2.2).map fun x => b :: x :=
    primrec_bind (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) hmap
  have hstep : Primrec₂ fun (c : γ) (q : α × Branch (List β)) =>
      (f c q.1).bind fun b => (q.2).map fun x => b :: x :=
    Primrec₂.mk hbind
  exact Primrec.list_foldr hl (primrec_pure.comp (Primrec.const ([] : List β))) hstep

theorem primrec_iterate {f : γ → α → Branch α} {n : γ → ℕ} {m : γ → Branch α} (hf : Primrec₂ f)
    (hn : Primrec n) (hm : Primrec m) : Primrec fun c => iterate (f c) (n c) (m c) := by
  have hbind : Primrec₂ fun (c : γ) (x : Branch α) => x.bind (f c) :=
    Primrec₂.mk (primrec_bind Primrec.snd (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  exact Primrec.nat_iterate hn hm hbind

theorem primrec_toFormula : Primrec toFormula := by
  have hF : Primrec fun b : Formula × Bool => bif b.2 then b.1 else Formula.bot :=
    Primrec.cond Primrec.snd Primrec.fst (Primrec.const _)
  have hG : Primrec₂ fun (_ : Branch Bool) (b : Formula × Bool) =>
      bif b.2 then b.1 else Formula.bot :=
    Primrec₂.mk (hF.comp Primrec.snd)
  have h := Formula.primrec_disj.comp (Primrec.list_map Primrec.id hG)
  exact h.of_eq fun m => by
    unfold toFormula
    congr 1
    apply List.map_congr_left
    rintro ⟨φ, _ | _⟩ _ <;> rfl

end Branch

end Tarski
