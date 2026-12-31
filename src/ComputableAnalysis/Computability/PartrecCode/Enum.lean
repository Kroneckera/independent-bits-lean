/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.PartrecCode
public import ComputableAnalysis.Computability.RE

/-!
# Codes as maps between `Primcodable` types, and the sets they enumerate

A code `c : Nat.Partrec.Code` computes a partial function `ℕ →. ℕ`. Reading its input and its
output through the codes of `Primcodable` types makes it a partial map `α →. β`
(`Nat.Partrec.Code.evalDecode`): `c` is run on the code of `a`, and its output, if any, is decoded.
The set enumerated by `c` (`Nat.Partrec.Code.enum`) is the set of the elements of `α` it lists at
some index `n`, that is, the decodings of the outputs `c.eval n`. This is the usual notion of an
algorithm enumerating a (finite or infinite) sequence of finite objects: an index at which `c`
does not halt lists nothing.

The codes are always those of the `Primcodable` instances, the ones Mathlib's `Computable` and
`Partrec` use. This matters for `ℚ`: the `Encodable ℚ` instance found by instance search is
`Rat.instEncodable`, whose code differs from the code of `Primcodable ℚ`
(`Primcodable.ofDenumerable ℚ`). A statement that wrote `encode` on rational data directly would
silently use the other code.

## Main definitions

* `Nat.Partrec.Code.evalDecode`: a code read as a partial map between `Primcodable` types.
* `Nat.Partrec.Code.enum`: the set of elements of a `Primcodable` type enumerated by a code.

## Main statements

* `Nat.Partrec.Code.evalDecode_part`: evaluation of codes is partial computable.
* `Nat.Partrec.Code.rePred_mem_evalDecode`, `rePred_mem_enum`: outputs and enumerated sets are
  computably enumerable, uniformly in the code.
* `Nat.Partrec.Code.exists_computable_evalDecode_eq`: the s-m-n theorem for `Primcodable` codes;
  `exists_evalDecode_eq` is its case without parameter.
* `Nat.Partrec.Code.exists_computable_eval_dom_iff`, `exists_computable_enum_eq`: a computably
  enumerable family of predicates or sets has codes computable from the parameter.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (notations for finite objects).
* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §1.8 (the s-m-n theorem).
-/

@[expose] public section

open Encodable

namespace Nat.Partrec.Code

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- The code `c` read as a partial map from `α` to `β`: it is run on the code of `a`, and its
output is decoded as an element of `β`. The value is defined when `c` halts on the code of `a`
with the code of an element of `β`. The codes are those of the `Primcodable` instances. -/
def evalDecode (c : Code) (a : α) : Part β :=
  (c.eval (encode a)).bind fun m => Part.ofOption (decode m)

/-- The set of elements of `α` enumerated by the code `c`: `a` is listed when, for some index
`n`, the code `c` halts on `n` with an output that decodes to `a`. -/
def enum (c : Code) : Set α :=
  {a | ∃ n : ℕ, a ∈ c.evalDecode n}

/-- Membership in the set enumerated by a code, unfolded. -/
theorem mem_enum {c : Code} {a : α} : a ∈ c.enum ↔ ∃ n : ℕ, a ∈ c.evalDecode n :=
  Iff.rfl

end Nat.Partrec.Code

namespace Nat.Partrec.Code

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A code outputs `b` on `a`, read through the `Primcodable` codes, iff it outputs on the code
of `a` a number that decodes to `b`. -/
theorem mem_evalDecode_iff {c : Code} {a : α} {b : β} :
    b ∈ c.evalDecode a ↔ ∃ m ∈ c.eval (encode a), decode m = some b := by
  simp [evalDecode, Part.mem_bind_iff, Part.mem_ofOption]

/-- A code that outputs the code of `b` on the code of `a` outputs `b` on `a`. -/
theorem mem_evalDecode_of_encode_mem {c : Code} {a : α} {b : β}
    (h : encode b ∈ c.eval (encode a)) : b ∈ c.evalDecode a :=
  mem_evalDecode_iff.2 ⟨_, h, encodek b⟩

/-- If `c` outputs `b` on `a`, read through the codes, then `c` halts on the code of `a`. -/
theorem dom_of_mem_evalDecode {c : Code} {a : α} {b : β} (h : b ∈ c.evalDecode a) :
    (c.eval (encode a)).Dom :=
  let ⟨_, hm, _⟩ := mem_evalDecode_iff.1 h
  Part.dom_iff_mem.2 ⟨_, hm⟩

/-- Evaluation of codes between `Primcodable` types is partial computable. -/
theorem evalDecode_part : Partrec₂ fun (c : Code) (a : α) => c.evalDecode (β := β) a := by
  have h1 : Partrec fun q : Code × α => q.1.eval (encode q.2) :=
    eval_part.comp Computable.fst (_root_.Primrec.encode.to_comp.comp Computable.snd)
  have h2 : Partrec₂ fun (q : Code × α) (m : ℕ) => Part.ofOption (decode (α := β) m) :=
    Computable.ofOption (_root_.Primrec.decode.comp _root_.Primrec.snd).to_comp
  exact (_root_.Partrec.bind h1 h2).of_eq fun q => rfl

/-- The outputs of codes form a computably enumerable relation, uniformly in the code. -/
theorem rePred_mem_evalDecode :
    REPred fun x : Code × α × β => x.2.2 ∈ x.1.evalDecode x.2.1 :=
  (Partrec.rePred_mem (f := fun y : Code × α => y.1.evalDecode (β := β) y.2)
    evalDecode_part).preimage ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))

/-- The sets enumerated by codes form a computably enumerable relation, uniformly in the code. -/
theorem rePred_mem_enum : REPred fun x : Code × α => x.2 ∈ x.1.enum := by
  have h1 : REPred fun z : (Code × α) × ℕ => z.1.2 ∈ z.1.1.evalDecode (β := α) z.2 :=
    (rePred_mem_evalDecode (α := ℕ) (β := α)).preimage
      (f := fun z : (Code × α) × ℕ => (z.1.1, z.2, z.1.2))
      ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst)))
  have h2 := REPred.exists
    (p := fun (x : Code × α) (n : ℕ) => x.2 ∈ x.1.evalDecode (β := α) n) h1
  exact REPred.of_eq h2 fun x => mem_enum.symm

/-- Encoding a partial value and decoding it again gives back the value. -/
private theorem bind_map_encode_decode {δ : Type*} [Primcodable δ] (x : Part δ) :
    (x.map encode).bind (fun m => Part.ofOption (decode (α := δ) m)) = x := by
  refine Part.ext fun u => ?_
  simp [encodek]

/-- A partial map of two arguments, applied to the decoding of the second argument, is partial
computable. -/
private theorem partrec_bind_decode {σ : Type*} [Primcodable σ] {G : α → β →. σ}
    (hG : Partrec₂ G) :
    Partrec fun q : α × ℕ => (Part.ofOption (decode (α := β) q.2)).bind fun b => G q.1 b :=
  _root_.Partrec.bind (Computable.ofOption (_root_.Primrec.decode.comp _root_.Primrec.snd).to_comp)
    (hG.comp (Computable.fst.comp Computable.fst) Computable.snd)

/-- The S-m-n theorem for partial computable maps on `α × ℕ`: codes computable from `a` compute
the sections `n ↦ F (a, n)`. -/
theorem exists_computable_eval_eq_of_partrec {F : α × ℕ →. ℕ} (hF : Partrec F) :
    ∃ g : α → Code, Computable g ∧ ∀ a n, (g a).eval n = F (a, n) := by
  have h2 : Partrec fun q : ℕ × α => F (q.2, q.1.unpair.2) :=
    hF.comp (Computable.snd.pair
      (_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.fst)).to_comp)
  have hH : Partrec fun m : ℕ => (Part.ofOption (decode (α := α) m.unpair.1)).bind
      fun a => F (a, m.unpair.2) :=
    _root_.Partrec.bind
      (Computable.ofOption (_root_.Primrec.decode.comp
        (_root_.Primrec.fst.comp _root_.Primrec.unpair)).to_comp)
      h2
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (_root_.Partrec.nat_iff.1 hH)
  refine ⟨fun a => curry c (encode a), ?_, fun a n => ?_⟩
  · exact (primrec₂_curry.comp (_root_.Primrec.const c) _root_.Primrec.encode).to_comp
  · rw [eval_curry, congrFun hc]
    simp [encodek]

/-- **s-m-n with `Primcodable` codes**: a partial computable function of two arguments is
evaluated by codes computable from the first argument. -/
theorem exists_computable_evalDecode_eq {f : α → β →. γ} (hf : Partrec₂ f) :
    ∃ g : α → Code, Computable g ∧ ∀ a b, (g a).evalDecode b = f a b := by
  have he : Primrec (encode : γ → ℕ) := _root_.Primrec.encode
  have hG : Partrec₂ fun (a : α) (b : β) => (f a b).map encode :=
    _root_.Partrec.map (f := fun q : α × β => f q.1 q.2) hf (he.comp _root_.Primrec.snd).to_comp
  have hF : Partrec fun q : α × ℕ =>
      (Part.ofOption (decode (α := β) q.2)).bind fun b => (f q.1 b).map encode :=
    partrec_bind_decode (G := fun a b => (f a b).map encode) hG
  obtain ⟨g, hg, hg'⟩ := exists_computable_eval_eq_of_partrec hF
  have hval : ∀ a b, (g a).eval (encode b) = (f a b).map encode := by
    intro a b
    rw [hg']
    simp [encodek]
  refine ⟨g, hg, fun a b => ?_⟩
  simp only [evalDecode, hval]
  exact bind_map_encode_decode (f a b)

/-- Every partial computable map between `Primcodable` types is evaluated by a code. -/
theorem exists_evalDecode_eq {f : α →. β} (hf : Partrec f) :
    ∃ c : Code, ∀ a, c.evalDecode a = f a := by
  obtain ⟨g, -, hg⟩ := exists_computable_evalDecode_eq (f := fun (_ : Unit) a => f a)
    (hf.comp Computable.snd)
  exact ⟨g (), hg ()⟩

/-- A partial map that asserts a computably enumerable predicate and then returns a computable
value is partial computable. -/
private theorem partrec_assert_some {σ : Type*} [Primcodable σ] {p : α → β → Prop}
    {k : α × β → σ}
    (hk : Computable k) (h : REPred fun x : α × β => p x.1 x.2) :
    Partrec fun q : α × β => Part.assert (p q.1 q.2) fun _ => Part.some (k q) := by
  have h' : Partrec fun q : α × β => Part.assert (p q.1 q.2) fun _ => Part.some () := h
  refine (_root_.Partrec.bind h' (g := fun q (_ : Unit) => Part.some (k q))
    (_root_.Partrec.some.comp (hk.comp Computable.fst))).of_eq fun q => ?_
  by_cases hp : p q.1 q.2 <;> simp [hp, Part.assert_pos, Part.assert_neg]

/-- A computably enumerable family of predicates is the family of halting sets of codes
computable from the parameter. -/
theorem exists_computable_eval_dom_iff {p : α → β → Prop}
    (h : REPred fun x : α × β => p x.1 x.2) :
    ∃ g : α → Code, Computable g ∧ ∀ a b, ((g a).eval (encode b)).Dom ↔ p a b := by
  have hG : Partrec fun q : α × β => Part.assert (p q.1 q.2) fun _ => Part.some (0 : ℕ) :=
    partrec_assert_some (k := fun _ : α × β => (0 : ℕ)) (Computable.const 0) h
  obtain ⟨g, hg, hg'⟩ := exists_computable_eval_eq_of_partrec (F := fun q : α × ℕ =>
      (Part.ofOption (decode (α := β) q.2)).bind fun b =>
        Part.assert (p q.1 b) fun _ => Part.some (0 : ℕ))
    (partrec_bind_decode (G := fun a b => Part.assert (p a b) fun _ => Part.some (0 : ℕ)) hG)
  refine ⟨g, hg, fun a b => ?_⟩
  rw [hg']
  by_cases hp : p a b <;> simp [hp, encodek, Part.assert_pos, Part.assert_neg]

/-- A computably enumerable family of sets is the family of sets enumerated by codes computable
from the parameter. -/
theorem exists_computable_enum_eq {p : α → β → Prop}
    (h : REPred fun x : α × β => p x.1 x.2) :
    ∃ g : α → Code, Computable g ∧ ∀ a, (g a).enum = {b | p a b} := by
  have hG : Partrec fun q : α × β => Part.assert (p q.1 q.2) fun _ => Part.some q.2 :=
    partrec_assert_some (k := fun q : α × β => q.2) Computable.snd h
  obtain ⟨g, hg, hg'⟩ := exists_computable_evalDecode_eq (α := α) (β := ℕ) (γ := β)
    (f := fun a n => (Part.ofOption (decode (α := β) n)).bind fun b =>
      Part.assert (p a b) fun _ => Part.some b)
    (partrec_bind_decode (G := fun a b => Part.assert (p a b) fun _ => Part.some b) hG)
  refine ⟨g, hg, fun a => Set.ext fun b => ?_⟩
  refine Iff.trans mem_enum ?_
  constructor
  · rintro ⟨n, hn⟩
    rw [hg'] at hn
    obtain ⟨b', -, hb⟩ := Part.mem_bind_iff.1 hn
    obtain ⟨hpb, hb2⟩ := Part.mem_assert_iff.1 hb
    exact (Part.mem_some_iff.1 hb2) ▸ hpb
  · intro hp
    have hp' : p a b := hp
    refine ⟨encode b, ?_⟩
    rw [hg']
    simp [Part.mem_assert_iff, encodek, hp']

end Nat.Partrec.Code
