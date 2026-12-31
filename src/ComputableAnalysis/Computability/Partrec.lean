/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Partrec

/-!
# Computable maps on lists

Mathlib proves `Primrec.list_map` but not its computable analogue. Mapping a computable function
of two arguments over a computable list is computable: the image is built by recursion on the
length, appending the image of the next element.

## Main statements

* `Computable.list_map`.

## References

* `Mathlib/Computability/Partrec.lean`, `Mathlib/Computability/Primrec/List.lean`.
-/

@[expose] public section

section ListMap

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Mapping a computable function over a computable list is computable. -/
theorem Computable.list_map {f : α → List β} {g : α → β → γ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => (f a).map (g a) := by
  let S : α × (ℕ × List γ) → List γ := fun q =>
    q.2.2 ++ Option.casesOn ((f q.1)[q.2.1]?) [] (fun x => [g q.1 x])
  have hS : Computable S := by
    have ho : Computable fun q : α × (ℕ × List γ) => (f q.1)[q.2.1]? :=
      list_getElem?.comp (hf.comp fst) (fst.comp snd)
    have hg1 : Computable₂ fun (q : α × (ℕ × List γ)) (x : β) => [g q.1 x] :=
      list_cons.comp (hg.comp (fst.comp fst) snd) (const [])
    exact list_append.comp (snd.comp snd) (option_casesOn ho (const []) hg1)
  have hN : Computable fun a => Nat.rec (motive := fun _ => List γ) ([] : List γ)
      (fun y IH => S (a, (y, IH))) (f a).length :=
    nat_rec (list_length.comp hf) (const [])
      (show Computable₂ (fun (a : α) (p : ℕ × List γ) => S (a, p)) from hS)
  refine hN.of_eq fun a => ?_
  have key : ∀ n, Nat.rec (motive := fun _ => List γ) ([] : List γ)
      (fun y IH => S (a, (y, IH))) n = ((f a).take n).map (g a) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      change Nat.rec (motive := fun _ => List γ) ([] : List γ)
          (fun y IH => S (a, (y, IH))) k ++ Option.casesOn ((f a)[k]?) [] (fun x => [g a x])
        = ((f a).take (k + 1)).map (g a)
      rw [ih, List.take_add_one, List.map_append]
      congr 1
      generalize (f a)[k]? = o
      cases o <;> rfl
  rw [key, List.take_length]

end ListMap
