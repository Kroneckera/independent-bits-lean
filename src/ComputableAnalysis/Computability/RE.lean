/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.RE
public import ComputableAnalysis.Computability.Partrec

/-!
# Closure properties of computably enumerable predicates

Mathlib defines `REPred p` (the predicate `p` is the domain of a partial computable function) and
proves that computable predicates are computably enumerable. This file adds the closure
properties used in computable analysis: preimages under computable maps, conjunction,
disjunction (by `Partrec.merge`), existential quantification over a `Primcodable` type
(dovetailing with `Nat.Partrec.Code.evaln`), universal quantification over the members of a
computable list (one common stage for the finitely many members), membership in the values of a
partial computable function, and the presentation of a computably enumerable predicate as the
halting set of a code.

## Main statements

* `REPred.preimage`, `REPred.and`, `REPred.or`, `REPred.exists`, `REPred.forall_mem_list`.
* `REPred.exists_code`: a computably enumerable predicate is the halting set of a code.
* `REPred.exists_partrec_choice`, `REPred.exists_computable_choice`: to every `a` for which a
  computably enumerable relation has some `b`, such a `b` can be computed.
* `Partrec.rePred_mem`: `b ∈ f a` is computably enumerable for partial computable `f`.

`REPred.preimage` is not called `REPred.comp`, because Mrdp, used together with this library,
already declares a root-namespace `REPred.comp`.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §5.1–5.2 (closure properties of r.e. sets).
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter II.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)

section REPred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- The preimage of a computably enumerable predicate under a computable map is computably
enumerable. (Named `preimage` because Mrdp, used together with this library, already has a
root-namespace `REPred.comp`.) -/
theorem REPred.preimage {p : β → Prop} (hp : REPred p) {f : α → β} (hf : Computable f) :
    REPred fun a => p (f a) := by
  unfold REPred at hp ⊢
  exact hp.comp hf

/-- A computably enumerable predicate is the halting set of a code on the encoded input. -/
theorem REPred.exists_code {p : α → Prop} (h : REPred p) :
    ∃ c : Code, ∀ a, p a ↔ (c.eval (encode a)).Dom := by
  have h' : Nat.Partrec fun n => Part.bind (decode (α := α) n)
      fun a => (Part.assert (p a) fun _ => Part.some ()).map encode := h
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h'
  refine ⟨c, fun a => ?_⟩
  have he : c.eval (encode a) = (Part.assert (p a) fun _ => Part.some ()).map encode := by
    rw [congrFun hc (encode a)]
    simp [encodek]
  rw [he]
  simp [Part.dom_iff_mem, Part.mem_map_iff, Part.mem_assert_iff]

/-- The conjunction of two computably enumerable predicates is computably enumerable. -/
theorem REPred.and {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∧ q a := by
  unfold REPred at hp hq ⊢
  refine (Partrec.bind (g := fun a (_ : Unit) => Part.assert (q a) fun _ => Part.some ())
    hp (hq.comp Computable.fst)).of_eq fun a => Part.ext fun u => ?_
  by_cases hpa : p a <;> by_cases hqa : q a <;> simp [hpa, hqa]

/-- The disjunction of two computably enumerable predicates is computably enumerable. -/
theorem REPred.or {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  unfold REPred at hp hq ⊢
  obtain ⟨k, hk, hmem⟩ := Partrec.merge hp hq fun _ _ _ _ _ => Subsingleton.elim _ _
  refine hk.of_eq fun a => Part.ext fun u => ?_
  rw [hmem]
  simp [Part.mem_assert_iff]

/-- **Computable search**: for a computably enumerable relation `p` some partial computable function
finds to every `a` for which there is a `b` with `p a b` such a `b`, and is undefined at the other
`a`. The search runs over the candidates and the numbers of steps at the same time (dovetailing). -/
theorem REPred.exists_partrec_choice {p : α → β → Prop} (h : REPred fun x : α × β => p x.1 x.2) :
    ∃ f : α →. β, Partrec f ∧ (∀ a, ∀ b ∈ f a, p a b) ∧ ∀ a, (f a).Dom ↔ ∃ b, p a b := by
  obtain ⟨c, hc⟩ := REPred.exists_code h
  -- the number `n` codes a candidate `b` and a bound for the number of steps
  let F (a : α) (n : ℕ) : Option β := (decode (α := β) n.unpair.1).bind fun b =>
    (c.evaln n.unpair.2 (encode (a, b))).map fun _ => b
  have hF : Primrec₂ F := by
    refine Primrec.option_bind (f := fun q : α × ℕ => decode (α := β) q.2.unpair.1) ?_ ?_
    · exact Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    · refine Primrec.option_map (f := fun q : (α × ℕ) × β =>
          c.evaln q.1.2.unpair.2 (encode (q.1.1, q.2))) (g := fun q _ => q.2) ?_
        (Primrec.snd.comp Primrec.fst)
      exact Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const c))
        (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  have hsound (a : α) (b : β) (hb : b ∈ Nat.rfindOpt (F a)) : p a b := by
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
    obtain ⟨b', -, hb'⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hn)
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact (hc (a, b')).2 (Part.dom_iff_mem.2 ⟨x, Nat.Partrec.Code.evaln_sound hx⟩)
  refine ⟨fun a => Nat.rfindOpt (F a), Partrec.rfindOpt hF.to_comp, hsound, fun a =>
    ⟨fun hd => ⟨_, hsound a _ (Part.get_mem hd)⟩, fun ⟨b, hb⟩ => ?_⟩⟩
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 ((hc (a, b)).1 hb)
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hx
  refine Nat.rfindOpt_dom.2 ⟨Nat.pair (encode b) k, b, ?_⟩
  simp only [F, Nat.unpair_pair, encodek, Option.bind_some, Option.mem_def.1 hk, Option.map_some,
    Option.mem_def]

/-- An existential quantifier over a `Primcodable` type preserves computable enumerability
(dovetailing). -/
theorem REPred.exists {p : α → β → Prop} (h : REPred fun x : α × β => p x.1 x.2) :
    REPred fun a => ∃ b, p a b := by
  obtain ⟨f, hf, -, hdom⟩ := h.exists_partrec_choice
  exact hf.dom_re.of_eq hdom

/-- **Computable choice**: if a computably enumerable relation relates every `a` to some `b`, then
some computable function chooses such a `b`. -/
theorem REPred.exists_computable_choice {p : α → β → Prop}
    (h : REPred fun x : α × β => p x.1 x.2) (hp : ∀ a, ∃ b, p a b) :
    ∃ g : α → β, Computable g ∧ ∀ a, p a (g a) := by
  obtain ⟨f, hf, hsound, hdom⟩ := h.exists_partrec_choice
  exact ⟨fun a => (f a).get ((hdom a).2 (hp a)), hf.of_eq_tot fun a => Part.get_mem _,
    fun a => hsound a _ (Part.get_mem _)⟩

/-- A Boolean value equals the decision of its being `true`. -/
private theorem bool_eq_decide_eq_true (b : Bool) : b = decide (b = true) := by
  cases b <;> rfl

omit [Primcodable β] in
/-- A family of predicates that is monotone in a stage, and holds for each member of a list at
some stage, holds for all members of the list at one common stage. -/
private theorem exists_forall_mem_of_mono {P : β → ℕ → Prop}
    (hP : ∀ b k₁ k₂, k₁ ≤ k₂ → P b k₁ → P b k₂) (l : List β)
    (h : ∀ b ∈ l, ∃ k, P b k) :
    ∃ k, ∀ b ∈ l, P b k := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨k₁, hk₁⟩ := h x (by simp)
    obtain ⟨k₂, hk₂⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨max k₁ k₂, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hP _ _ _ (le_max_left _ _) hk₁
    · exact hP _ _ _ (le_max_right _ _) (hk₂ b hb)

/-- A universal quantifier over the members of a computable list preserves computable
enumerability. -/
theorem REPred.forall_mem_list {L : α → List β} (hL : Computable L) {p : α → β → Prop}
    (h : REPred fun x : α × β => p x.1 x.2) : REPred fun a => ∀ b ∈ L a, p a b := by
  obtain ⟨c, hc⟩ := REPred.exists_code h
  have hg : Primrec fun q : (α × ℕ) × β => (c.evaln q.1.2 (encode (q.1.1, q.2))).isSome :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair
      (Primrec.snd.comp Primrec.fst) (Primrec.const c))
      (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))))
  have hmap : Computable fun q : α × ℕ => (L q.1).map fun b =>
      (c.evaln q.2 (encode (q.1, b))).isSome :=
    Computable.list_map (hL.comp Computable.fst)
      (g := fun (q : α × ℕ) (b : β) => (c.evaln q.2 (encode (q.1, b))).isSome) hg.to_comp
  have hB : Computable fun q : α × ℕ => ((L q.1).map fun b =>
      (c.evaln q.2 (encode (q.1, b))).isSome).all id :=
    (Primrec.list_all (p := fun (_ : List Bool) (x : Bool) => x) Primrec.id
      Primrec.snd).to_comp.comp hmap
  have hQ : REPred fun q : α × ℕ =>
      ∀ b ∈ L q.1, (c.evaln q.2 (encode (q.1, b))).isSome := by
    have hcp : ComputablePred fun q : α × ℕ => ((L q.1).map fun b =>
        (c.evaln q.2 (encode (q.1, b))).isSome).all id = true := by
      exact ⟨inferInstance, Computable.of_eq hB fun q => bool_eq_decide_eq_true _⟩
    refine REPred.of_eq hcp.to_re fun q => ?_
    simp [List.all_eq_true]
  have hex : REPred fun a => ∃ k, ∀ b ∈ L a, (c.evaln k (encode (a, b))).isSome :=
    REPred.exists (p := fun a k => ∀ b ∈ L a, (c.evaln k (encode (a, b))).isSome) hQ
  refine REPred.of_eq hex fun a => ⟨fun ⟨k, hk⟩ b hb => ?_, fun hall => ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hk b hb)
    exact (hc (a, b)).2
      (Part.dom_iff_mem.2 ⟨x, Nat.Partrec.Code.evaln_sound (Option.mem_def.2 hx)⟩)
  · refine exists_forall_mem_of_mono (P := fun b k => (c.evaln k (encode (a, b))).isSome)
      ?_ (L a) fun b hb => ?_
    · intro b k₁ k₂ hk h1
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
      exact Option.isSome_iff_exists.2 ⟨x, Option.mem_def.1
        (Nat.Partrec.Code.evaln_mono hk (Option.mem_def.2 hx))⟩
    · obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 ((hc (a, b)).1 (hall b hb))
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hx
      exact ⟨k, Option.isSome_iff_exists.2 ⟨x, Option.mem_def.1 hk⟩⟩

/-- Membership in the value of a partial computable function is computably enumerable. -/
theorem Partrec.rePred_mem {f : α →. β} (hf : Partrec f) :
    REPred fun x : α × β => x.2 ∈ f x.1 := by
  have hc : Computable fun q : (α × β) × β => decide (encode q.2 = encode q.1.2) := by
    have e1 : Primrec fun q : (α × β) × β => encode q.2 := Primrec.encode.comp Primrec.snd
    have e2 : Primrec fun q : (α × β) × β => encode q.1.2 :=
      Primrec.encode.comp (Primrec.snd.comp Primrec.fst)
    obtain ⟨_, h⟩ := (Primrec.eq (α := ℕ)).comp e1 e2
    exact h.to_comp.of_eq fun q => by congr
  have hG : Partrec₂ fun (x : α × β) (b : β) =>
      (if encode b = encode x.2 then Part.some () else Part.none : Part Unit) :=
    (Partrec.cond hc (Partrec.const' (Part.some ())) Partrec.none).of_eq fun q => by
      by_cases he : encode q.2 = encode q.1.2 <;> simp [he]
  have hF : Partrec fun x : α × β =>
      (f x.1).bind fun b => (if encode b = encode x.2 then Part.some () else Part.none) :=
    Partrec.bind (hf.comp Computable.fst) hG
  unfold REPred
  refine hF.of_eq fun x => Part.ext fun u => ?_
  simp only [Part.mem_bind_iff, Part.mem_assert_iff]
  constructor
  · rintro ⟨b, hb, hu⟩
    split_ifs at hu with he
    · rw [encode_injective he] at hb
      exact ⟨hb, by simp⟩
    · simp at hu
  · rintro ⟨hx, -⟩
    exact ⟨x.2, hx, by simp⟩

end REPred
