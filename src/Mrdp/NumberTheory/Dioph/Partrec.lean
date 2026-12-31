/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.BoundedForall
public import Mathlib.Computability.PartrecBasis
public import Mathlib.Computability.RE
public import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Recursively enumerable sets are Diophantine

The graph of every partial recursive function is Diophantine (`Nat.Partrec'.diophPFun`), and
hence every recursively enumerable relation on `ℕⁿ` is Diophantine (`Dioph.of_rePred`). This is the
Davis–Putnam–Robinson–Matiyasevich theorem.

The proof is by induction on Mathlib's basis `Nat.Partrec'` of the partial recursive functions,
as in the proof of Theorem 6.1 of M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math.
Monthly 80 (1973), §6: composition is substitution (`Dioph.diophFn_comp_finite`,
`Dioph.diophPFun_comp_finite`); primitive recursion (`Dioph.diophFn_nat_rec`) is coded by Gödel's
β-function (Davis's Sequence Number Theorem 1.3, here Mathlib's `Nat.beta_unbeta_coe`) under a
bounded universal quantifier (`Dioph.forall_lt_dioph`); and minimization (`Dioph.dioph_rfind`) is
a bounded universal quantifier. The step from partial recursive functions to recursively
enumerable relations is Davis's Theorem 8.1 (§8), with Mathlib's `REPred` in place of Davis's
Definition 8.1.
-/

@[expose] public section

local infixr:67 " ::ₒ " => Option.elim'

open Dioph List.Vector

namespace Nat

/-- The value of a primitive recursion, coded by Gödel's β-function. -/
theorem rec_eq_iff_exists_mod {F : ℕ} {G : ℕ → ℕ → ℕ} {x z : ℕ} :
    (Nat.rec F (fun y IH => G y IH) x : ℕ) = z ↔
      ∃ c d : ℕ, c % (d + 1) = F ∧
        (∀ y < x, c % ((y + 2) * d + 1) = G y (c % ((y + 1) * d + 1))) ∧
        c % ((x + 1) * d + 1) = z := by
  constructor
  · intro hz
    -- Gödel's β-function lemma, `Nat.beta_unbeta_coe`, codes the first `x + 1` values.
    set l := List.ofFn fun i : Fin (x + 1) => (Nat.rec F (fun y IH => G y IH) i : ℕ)
    set c := (unbeta l).unpair.1
    set d := (unbeta l).unpair.2
    have key : ∀ i (hi : i ≤ x),
        c % ((i + 1) * d + 1) = (Nat.rec F (fun y IH => G y IH) i : ℕ) := by
      intro i hi
      have h := beta_unbeta_coe l ⟨i, by simp only [l, List.length_ofFn]; omega⟩
      simp only [l, Fin.getElem_fin, List.getElem_ofFn] at h
      exact h
    refine ⟨c, d, ?_, ?_, ?_⟩
    · have h0 := key 0 (Nat.zero_le _)
      rw [show (0 + 1) * d + 1 = d + 1 by ring] at h0
      exact h0
    · intro y hy
      have h1 := key (y + 1) (by omega)
      have h2 := key y (by omega)
      rw [show (y + 2) * d + 1 = (y + 1 + 1) * d + 1 by ring, h1, h2]
    · have hx := key x le_rfl
      rw [hz] at hx
      exact hx
  · rintro ⟨c, d, h0, hstep, hend⟩
    have main : ∀ y, y ≤ x →
        c % ((y + 1) * d + 1) = (Nat.rec F (fun y IH => G y IH) y : ℕ) := by
      intro y
      induction y with
      | zero =>
        intro _
        rw [show (0 + 1) * d + 1 = d + 1 by ring]
        exact h0
      | succ n ih =>
        intro hn
        rw [show (n + 1 + 1) * d + 1 = (n + 2) * d + 1 by ring, hstep n (by omega),
          ih (by omega)]
    have hx := main x le_rfl
    rw [hend] at hx
    exact hx.symm

end Nat

namespace Dioph

variable {α : Type}

/-- Diophantine functions are closed under primitive recursion. -/
theorem diophFn_nat_rec {f : (α → ℕ) → ℕ} (df : DiophFn f) {g : (Option (Option α) → ℕ) → ℕ}
    (dg : DiophFn g) {x : (α → ℕ) → ℕ} (dx : DiophFn x) :
    DiophFn fun v => (Nat.rec (f v) (fun y IH => g (y ::ₒ IH ::ₒ v)) (x v) : ℕ) := by
  -- Variables of `u : Option (Option (Option α)) → ℕ`: `u none = d`, `u (some none) = c`,
  -- `u (some (some none)) = z`, `u ∘ some ∘ some ∘ some = v`.
  have dA : Dioph {u : Option (Option (Option α)) → ℕ |
      u (some none) % (u none + 1) = f (u ∘ (some ∘ some ∘ some))} :=
    eq_dioph (mod_dioph (proj_dioph _) (add_dioph (proj_dioph _) (const_dioph 1)))
      (reindex_diophFn _ df)
  have dC : Dioph {u : Option (Option (Option α)) → ℕ |
      u (some none) % ((x (u ∘ (some ∘ some ∘ some)) + 1) * u none + 1) = u (some (some none))} :=
    eq_dioph (mod_dioph (proj_dioph _) (add_dioph (mul_dioph (add_dioph (reindex_diophFn _ dx)
      (const_dioph 1)) (proj_dioph _)) (const_dioph 1))) (proj_dioph _)
  -- Variables of `r : Option (Option (Option (Option α))) → ℕ`: `r none = y`,
  -- `r (some none) = d`, `r (some (some none)) = c`, `r ∘ some ∘ some ∘ some ∘ some = v`.
  have dT : Dioph {r : Option (Option (Option (Option α))) → ℕ |
      r (some (some none)) % ((r none + 2) * r (some none) + 1) =
        g (r none ::ₒ r (some (some none)) % ((r none + 1) * r (some none) + 1) ::ₒ
          (r ∘ (some ∘ some ∘ some ∘ some)))} :=
    eq_dioph (mod_dioph (proj_dioph _) (add_dioph (mul_dioph (add_dioph (proj_dioph _)
      (const_dioph 2)) (proj_dioph _)) (const_dioph 1)))
      (diophFn_comp_cons₂ dg (proj_dioph _) (mod_dioph (proj_dioph _) (add_dioph (mul_dioph
        (add_dioph (proj_dioph _) (const_dioph 1)) (proj_dioph _)) (const_dioph 1))) _)
  have dB := forall_lt_dioph dT (reindex_diophFn (some ∘ some ∘ some) dx)
  refine Dioph.ext (ex1_dioph (ex1_dioph (dA.inter (dB.inter dC)))) fun w => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [Nat.rec_eq_iff_exists_mod]
  rfl

/-- The graph of minimization is Diophantine: `w none` is the least `k` with
`f (k ::ₒ (w ∘ some)) = 0`. -/
theorem dioph_rfind {f : (Option α → ℕ) → ℕ} (df : DiophFn f) :
    Dioph {w : Option α → ℕ | f w = 0 ∧ ∀ k < w none, f (k ::ₒ (w ∘ some)) ≠ 0} := by
  have h2 := forall_lt_dioph (ne_dioph (reindex_diophFn (Option.map some) df) (const_dioph 0))
    (proj_dioph (none : Option α))
  refine Dioph.ext ((eq_dioph df (const_dioph 0)).inter h2) fun w => ?_
  have e : ∀ k, (k ::ₒ w) ∘ Option.map some = k ::ₒ (w ∘ some) :=
    fun k => funext fun o => by cases o <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, e]
  rfl

end Dioph

namespace List.Vector

/-- Membership in `List.Vector.mOfFn` for the monad `Part`. -/
theorem mem_mOfFn_part {n : ℕ} {f : Fin n → Part ℕ} {z : List.Vector ℕ n} :
    z ∈ List.Vector.mOfFn f ↔ ∀ i, z.get i ∈ f i := by
  induction n with
  | zero =>
    rw [List.Vector.eq_nil z]
    simp [List.Vector.mOfFn]
  | succ n ih =>
    rw [List.Vector.mOfFn]
    simp only [Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some, Part.mem_some_iff, ih]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hv j
    · intro h
      exact ⟨z.head, by simpa using h 0, z.tail, fun i => by simpa using h i.succ,
        (List.Vector.cons_head_tail z).symm⟩

end List.Vector

/-- A recursively enumerable relation on `ℕⁿ` is the domain of a function in Mathlib's basis
`Nat.Partrec'`. -/
theorem REPred.exists_partrec' {n : ℕ} {S : Set (Fin n → ℕ)} (h : REPred (· ∈ S)) :
    ∃ g : List.Vector ℕ n →. ℕ, Nat.Partrec' g ∧
      ∀ v : Fin n → ℕ, (g (List.Vector.ofFn v)).Dom ↔ v ∈ S := by
  refine ⟨fun w => (Part.assert (w.get ∈ S) fun _ => Part.some ()).map fun _ => 0, ?_, ?_⟩
  · refine Nat.Partrec'.part_iff.2 ?_
    have hr : Partrec fun a : Fin n → ℕ => Part.assert (a ∈ S) fun _ => Part.some () := h
    have hc : Computable (fun w : List.Vector ℕ n => w.get) := Primrec.vector_get'.to_comp
    have hg : Computable₂ fun (_ : List.Vector ℕ n) (_ : Unit) => (0 : ℕ) := Computable.const 0
    exact (hr.comp hc).map hg
  · intro v
    have hv : (List.Vector.ofFn v).get = v := funext fun i => List.Vector.get_ofFn v i
    simp [Part.dom_iff_mem, Part.mem_map_iff, hv]

/-- Every primitive recursive function in Mathlib's basis `Nat.Primrec'` is Diophantine. -/
theorem Nat.Primrec'.diophFn {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    DiophFn fun v : Fin n → ℕ => f (List.Vector.ofFn v) := by
  induction hf with
  | zero => exact Dioph.const_dioph 0
  | succ =>
    simp only [List.Vector.head_ofFn]
    exact Dioph.add_dioph (Dioph.proj_dioph 0) (Dioph.const_dioph 1)
  | get i =>
    simp only [List.Vector.get_ofFn]
    exact Dioph.proj_dioph i
  | comp g _ _ ihf ihg => exact Dioph.diophFn_comp_finite ihf ihg
  | @prec n f g _ _ ihf ihg =>
    let e : Fin (n + 2) → Option (Option (Fin (n + 1))) :=
      Fin.cons none (Fin.cons (some none) fun i => some (some i.succ))
    have key : ∀ (v : Fin (n + 1) → ℕ) (y IH : ℕ),
        y ::ᵥ IH ::ᵥ List.Vector.ofFn (fun i => v i.succ) =
          List.Vector.ofFn ((y ::ₒ IH ::ₒ v) ∘ e) := by
      intro v y IH
      ext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;>
        simp only [e, Function.comp_apply, List.Vector.get_ofFn, List.Vector.get_cons_succ,
          List.Vector.get_cons_zero, Fin.cons_succ, Fin.cons_zero, Option.elim']
    have h := Dioph.diophFn_nat_rec (Dioph.reindex_diophFn Fin.succ ihf)
      (Dioph.reindex_diophFn e ihg) (Dioph.proj_dioph 0)
    convert h using 1
    funext v
    simp only [List.Vector.head_ofFn, List.Vector.tail_ofFn, key]
    rfl

/-- The graph of every partial recursive function in Mathlib's basis `Nat.Partrec'` is
Diophantine. -/
theorem Nat.Partrec'.diophPFun {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    DiophPFun fun v : Fin n → ℕ => f (List.Vector.ofFn v) := by
  induction hf with
  | prim hf =>
    have h := hf.diophFn
    rw [Dioph.diophFn_iff_pFun] at h
    exact h
  | comp g _ _ ihf ihg =>
    refine Dioph.ext (Dioph.diophPFun_comp_finite ihf ihg) fun w => ?_
    refine Iff.trans ?_ Part.mem_bind_iff.symm
    simp only [List.Vector.mem_mOfFn_part]
    constructor
    · rintro ⟨z, hz, hw⟩
      exact ⟨List.Vector.ofFn z, by simpa using hz, hw⟩
    · rintro ⟨z, hz, hw⟩
      exact ⟨z.get, hz, by simpa using hw⟩
  | @rfind n f _ ihf =>
    let e : Fin (n + 1) → Option (Fin n) := Fin.cons none some
    have key : ∀ (v : Fin n → ℕ) (k : ℕ),
        k ::ᵥ List.Vector.ofFn v = List.Vector.ofFn ((k ::ₒ v) ∘ e) := by
      intro v k
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
    have hf : DiophFn fun v : Fin (n + 1) → ℕ => f (List.Vector.ofFn v) := by
      rw [Dioph.diophFn_iff_pFun]
      exact ihf
    refine Dioph.ext (Dioph.dioph_rfind (Dioph.reindex_diophFn e hf)) fun w => ?_
    refine Iff.trans ?_ Nat.mem_rfind.symm
    simp [key]

/-- **DPRM theorem.** Every recursively enumerable relation on `ℕⁿ` is Diophantine. -/
theorem Dioph.of_rePred {n : ℕ} {S : Set (Fin n → ℕ)} (h : REPred (· ∈ S)) : Dioph S := by
  obtain ⟨g, hg, hdom⟩ := REPred.exists_partrec' h
  exact Dioph.ext (Dioph.dom_dioph hg.diophPFun) fun v => hdom v
