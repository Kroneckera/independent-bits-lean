/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.Basic
public import Mathlib.Computability.RE

/-!
# Diophantine sets are recursively enumerable

Every Diophantine relation on `ℕⁿ` is recursively enumerable (`Dioph.rePred`): search all values
of the finitely many witnesses (`Dioph.exists_poly_fin`), since a polynomial is computable.

* `Poly.exists_primrec_sub`: a polynomial in primitive recursive arguments is the difference of
  two primitive recursive natural-number functions. (Mathlib has no primitive recursive
  arithmetic on `ℤ`.)
* `ComputablePred.exists_re`: the projection `∃ b, p a b` of a computable predicate is
  recursively enumerable.

This is the easy half of the DPRM theorem: M. Davis, *Hilbert's tenth problem is unsolvable*,
Amer. Math. Monthly 80 (1973), §8, first half of the proof of Theorem 8.1.
-/

@[expose] public section

/-- A polynomial whose variables are primitive recursive functions of a parameter is the
difference of two primitive recursive natural-number functions of that parameter. -/
theorem Poly.exists_primrec_sub {α β : Type*} [Primcodable β] (p : Poly α) {f : β → α → ℕ}
    (hf : ∀ i, Primrec fun b => f b i) :
    ∃ g h : β → ℕ, Primrec g ∧ Primrec h ∧ ∀ b, p (f b) = (g b : ℤ) - h b := by
  induction p using Poly.induction with
  | H1 i => exact ⟨fun b => f b i, fun _ => 0, hf i, Primrec.const 0, fun b => by simp⟩
  | H2 z =>
    refine ⟨fun _ => z.toNat, fun _ => (-z).toNat, Primrec.const _, Primrec.const _, fun b => ?_⟩
    simp only [Poly.const_apply]
    omega
  | H3 p q hp hq =>
    obtain ⟨g₁, h₁, hg₁, hh₁, e₁⟩ := hp
    obtain ⟨g₂, h₂, hg₂, hh₂, e₂⟩ := hq
    refine ⟨fun b => g₁ b + h₂ b, fun b => h₁ b + g₂ b, Primrec.nat_add.comp hg₁ hh₂,
      Primrec.nat_add.comp hh₁ hg₂, fun b => ?_⟩
    rw [sub_apply, e₁, e₂]
    push_cast
    ring
  | H4 p q hp hq =>
    obtain ⟨g₁, h₁, hg₁, hh₁, e₁⟩ := hp
    obtain ⟨g₂, h₂, hg₂, hh₂, e₂⟩ := hq
    refine ⟨fun b => g₁ b * g₂ b + h₁ b * h₂ b, fun b => g₁ b * h₂ b + h₁ b * g₂ b,
      Primrec.nat_add.comp (Primrec.nat_mul.comp hg₁ hg₂) (Primrec.nat_mul.comp hh₁ hh₂),
      Primrec.nat_add.comp (Primrec.nat_mul.comp hg₁ hh₂) (Primrec.nat_mul.comp hh₁ hg₂),
      fun b => ?_⟩
    rw [mul_apply, e₁, e₂]
    push_cast
    ring

/-- The projection of a computable predicate is recursively enumerable: search all values of the
second argument. -/
theorem ComputablePred.exists_re {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → β → Prop} (hp : ComputablePred fun x : α × β => p x.1 x.2) :
    REPred fun a => ∃ b, p a b := by
  obtain ⟨f, hf, e⟩ := ComputablePred.computable_iff.1 hp
  have hpf : ∀ a b, p a b ↔ f (a, b) = true := fun a b => by
    have h := congrFun e (a, b)
    simpa using h
  have hc : Computable fun x : (α × ℕ) × β => f (x.1.1, x.2) :=
    hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hg : Computable fun q : α × ℕ =>
      (Encodable.decode (α := β) q.2).bind fun b => cond (f (q.1, b)) (some b) none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact Computable.to₂ (Computable.cond hc (Computable.option_some.comp Computable.snd)
      (Computable.const none))
  refine (Partrec.dom_re (Partrec.rfindOpt (f := fun a k =>
    (Encodable.decode (α := β) k).bind fun b => cond (f (a, b)) (some b) none) hg)).of_eq
    fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k, b, hb⟩
    simp only [Option.mem_def] at hb
    cases hd : Encodable.decode (α := β) k with
    | none => simp [hd] at hb
    | some c =>
      simp only [hd, Option.bind_some] at hb
      cases hfc : f (a, c) with
      | false => simp [hfc] at hb
      | true => exact ⟨c, (hpf a c).2 hfc⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, b, ?_⟩
    simp only [Option.mem_def, Encodable.encodek, Option.bind_some, (hpf a b).1 hb]
    simp

/-- Every Diophantine relation on `ℕⁿ` is recursively enumerable. -/
theorem Dioph.rePred {n : ℕ} {S : Set (Fin n → ℕ)} (h : Dioph S) : REPred (· ∈ S) := by
  obtain ⟨m, p, hp⟩ := Dioph.exists_poly_fin h
  obtain ⟨g, k, hg, hk, e⟩ :=
    p.exists_primrec_sub (f := fun x : (Fin n → ℕ) × (Fin m → ℕ) => Sum.elim x.1 x.2) (by
      rintro (i | i)
      · exact Primrec.fin_app.comp Primrec.fst (Primrec.const i)
      · exact Primrec.fin_app.comp Primrec.snd (Primrec.const i))
  have hP : ComputablePred fun x : (Fin n → ℕ) × (Fin m → ℕ) => g x = k x :=
    (Primrec.eq.comp hg hk).computablePred
  refine (ComputablePred.exists_re (p := fun v t => g (v, t) = k (v, t)) hP).of_eq fun v => ?_
  refine (exists_congr fun t => ?_).trans (hp v).symm
  rw [e (v, t), sub_eq_zero, Nat.cast_inj]
