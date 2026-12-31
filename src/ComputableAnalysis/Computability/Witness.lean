/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.RE

/-!
# Computably enumerable predicates: witnesses and lists

Two descriptions of the computably enumerable predicates on a `Primcodable` type.

* `rePred_iff_exists_computablePred`: `p` is computably enumerable if and only if `p a` says that a
  number `t` with a decidable property `R (a, t)` exists. For one direction the witness `t` is the
  number of steps after which a program for `p` stops on `a`, so `R` is even primitive recursive
  (`REPred.exists_primrecPred`).
* `rePred_iff_exists_computable_enumeration`: `p` is computably enumerable if and only if some
  algorithm without input prints elements of `p`, one after another, so that every element is
  printed at some time. The algorithm is a computable `f : ℕ → Option α`, and `f n = none` means
  that nothing is printed at time `n`; so the empty predicate is not an exception.

* `ComputablePred.exists_computable_range_eq_image`: the image of a nonempty decidable set under a
  computable map is the set of the values of an infinite computable sequence.
* `REPred.exists_and_not_of_not_rePred`: **no complete list**. If the elements of a computably
  enumerable predicate `q` with a property `v` do not form a computably enumerable predicate, then a
  computably enumerable predicate that contains only elements with the property `v` misses one of
  them.

That an existential quantifier over a computably enumerable predicate gives a computably enumerable
predicate is `REPred.exists`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter II, §1.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)

variable {α : Type*} [Primcodable α] {p : α → Prop}

/-- A computably enumerable predicate has primitive recursive witnesses: `p a` holds if and only if
`R (a, t)` holds for some number `t`. -/
theorem REPred.exists_primrecPred (hp : REPred p) :
    ∃ R : α × ℕ → Prop, PrimrecPred R ∧ ∀ a, p a ↔ ∃ t, R (a, t) := by
  obtain ⟨c, hc⟩ := hp.exists_code
  refine ⟨fun x => (c.evaln x.2 (encode x.1)).isSome = true, ⟨inferInstance, ?_⟩, fun a => ?_⟩
  · refine (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair
      (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).of_eq fun x => ?_
    simp
  · simp only [hc a, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists,
      Option.mem_def]
    exact exists_comm

/-- **Witnesses.** A predicate is computably enumerable if and only if it says that a number with a
decidable property exists. -/
theorem rePred_iff_exists_computablePred :
    REPred p ↔ ∃ R : α × ℕ → Prop, ComputablePred R ∧ ∀ a, p a ↔ ∃ t, R (a, t) := by
  refine ⟨fun hp => ?_, fun ⟨R, hR, h⟩ => ?_⟩
  · obtain ⟨R, ⟨hd, hR⟩, h⟩ := hp.exists_primrecPred
    exact ⟨R, ⟨hd, hR.to_comp⟩, h⟩
  · exact (REPred.exists (p := fun a t => R (a, t)) hR.to_re).of_eq fun a => (h a).symm

/-- **Lists.** A predicate is computably enumerable if and only if some algorithm without input
prints elements of it, one after another, so that every element is printed at some time. Here
`f n = none` means that nothing is printed at time `n`. -/
theorem rePred_iff_exists_computable_enumeration :
    REPred p ↔ ∃ f : ℕ → Option α, Computable f ∧ ∀ a, p a ↔ ∃ n, f n = some a := by
  refine ⟨fun hp => ?_, fun ⟨f, hf, h⟩ => ?_⟩
  · obtain ⟨R, ⟨hd, hR⟩, h⟩ := hp.exists_primrecPred
    -- time `n` codes an element `a` and a witness `t`; print `a` if `t` is a witness for `a`
    refine ⟨fun n => (decode (α := α × ℕ) n).bind fun x => bif decide (R x) then some x.1 else none,
      (Primrec.option_bind Primrec.decode (Primrec.cond (hR.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const none)).to₂).to_comp, fun a => ?_⟩
    rw [h a]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨encode (a, t), by
        simp only [encodek, Option.bind_some, ht, decide_true, Bool.cond_true]⟩
    · rintro ⟨n, hn⟩
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hn
      by_cases hR : R x
      · simp only [hR, decide_true, Bool.cond_true, Option.some.injEq] at hx
        exact ⟨x.2, hx ▸ hR⟩
      · simp [hR] at hx
  · have hm : ComputablePred fun x : α × ℕ => f x.2 = some x.1 := by
      obtain ⟨hd, h⟩ := Primrec.eq (α := Option α)
      exact ⟨fun x => hd (f x.2, some x.1), h.to_comp.comp ((hf.comp Computable.snd).pair
        (Computable.option_some.comp Computable.fst))⟩
    exact (REPred.exists (p := fun a n => f n = some a) hm.to_re).of_eq fun a => (h a).symm

/-- **Listing an image.** The image of a nonempty decidable set under a computable map is the set of
the values of an infinite computable sequence. -/
theorem ComputablePred.exists_computable_range_eq_image {β : Type*} [Primcodable β] {T : α → Prop}
    (hT : ComputablePred T) (hne : ∃ a, T a) {g : α → β} (hg : Computable g) :
    ∃ v : ℕ → β, Computable v ∧ Set.range v = g '' {a | T a} := by
  obtain ⟨hd, hT⟩ := hT
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨fun n => ((decode (α := α) n).bind fun a =>
    bif decide (T a) then some (g a) else none).getD (g a₀), ?_, Set.ext fun b => ⟨?_, ?_⟩⟩
  · exact Computable.option_getD (Computable.option_bind Computable.decode
      (Computable.cond (hT.comp Computable.snd) (Computable.option_some.comp (hg.comp
        Computable.snd)) (Computable.const none)).to₂) (Computable.const _)
  · rintro ⟨n, rfl⟩
    dsimp only
    rcases hn : decode (α := α) n with _ | a
    · exact ⟨a₀, ha₀, by simp⟩
    · by_cases ha : T a
      · exact ⟨a, ha, by simp [ha]⟩
      · exact ⟨a₀, ha₀, by simp [ha]⟩
  · rintro ⟨a, ha, rfl⟩
    have ha' : T a := ha
    exact ⟨encode a, by simp [encodek, ha']⟩

/-- **No complete list.** Let `q` be computably enumerable, and suppose that the elements of `q`
with the property `v` do not form a computably enumerable predicate. Then every computably
enumerable predicate `s` that is sound for `v` misses some element of `q` with the property `v`. -/
theorem REPred.exists_and_not_of_not_rePred {q v s : α → Prop} (hq : REPred q) (hs : REPred s)
    (hv : ¬REPred fun a => q a ∧ v a) (hsv : ∀ a, s a → v a) : ∃ a, q a ∧ v a ∧ ¬s a := by
  by_contra h
  push Not at h
  exact hv ((hq.and hs).of_eq fun a =>
    ⟨fun ha => ⟨ha.1, hsv a ha.2⟩, fun ha => ⟨ha.1, h a ha.1 ha.2⟩⟩)
