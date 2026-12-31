/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# The mirror argument for chains of gadgets

A chain has a row of vertices `0, 1, …, n` and some posts. At the place `i` it has a *gadget* with
three terminals `0, 1, 2`: the terminal `0` is at the post `post i`, the terminal `1` at the left
end `i`, and the terminal `2` at the right end `i + 1`. On the second floor there is another copy of
the row, and at every place another gadget at the same post. The posts belong to both floors.

A gadget is in one of five *states*, which say which of its terminals are joined. The states in
which all joins go through the terminal `0` are described by two bits `(l, r)`: `l` says whether `0`
is joined to `1`, and `r` whether `0` is joined to `2`. The fifth state, `none`, joins `1` to `2`
and not to `0`.

* `gadgetPartition` is the partition of the terminals in a given state, and `gadgetState` its
  inverse.
* `chainPartition post c` is the partition of the vertices of both floors when `c i` are the states
  of the two gadgets at the place `i`, the lower one first.
* `chainPartition_mirror`: **the mirror for gadgets**. Suppose that at the place `i` no gadget is in
  the state `none`. Exchange the bits `r` of the two gadgets at the place `i`, and exchange the
  states of the two gadgets at every later place (`mirror i`). This has the same effect on the
  partition as exchanging the two floors of the row after the place `i`. In particular a connection
  from `0` to `n` on the same floor becomes a connection to `n` on the other floor, and conversely
  (`chainPartition_mirror_iff`).
* `chainSum post ν` is the sum of `(∏ i, ν i (c i)) * χ c` over all families `c` of pairs of states,
  where `χ c` is the indicator of `0 ∼ n'` minus the indicator of `0 ∼ n` (`chainDiff`). It is
  linear in every `ν i`, and it vanishes when the mirror at some place preserves the weights
  (`chainSum_eq_zero_of_mirror`).

The source is the chapter on the bunk bed in the book *Monotone Functions of Independent Bits*. The
network of six places with three posts is due to L. Hollom.
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### The states of a gadget -/

/-- The state of a gadget with the terminals `0, 1, 2`. In the state `some (l, r)` all joins go
through `0`, which is joined to `1` if `l` and to `2` if `r`. In the state `none` only `1` and `2`
are joined. -/
abbrev GadgetState : Type :=
  Option (Bool × Bool)

/-- The partition of the three terminals in a given state. -/
def gadgetPartition : GadgetState → Setoid (Fin 3)
  | none => Setoid.block {1, 2}
  | some (l, r) => edgePairPartition l r

/-- In the state `none` the terminal `0` is alone. -/
@[simp]
theorem gadgetPartition_none : gadgetPartition none = alone 0 :=
  block_pair_fin_three (by decide) (by decide) (by decide)

/-- In the state `(l, r)` the terminals are joined as by two edges at the terminal `0`. -/
@[simp]
theorem gadgetPartition_some (l r : Bool) : gadgetPartition (some (l, r)) = edgePairPartition l r :=
  rfl

/-- Different states have different partitions, and every partition is the partition of a state. -/
theorem gadgetPartition_bijective : Function.Bijective gadgetPartition := by
  have hbot := fun i : Fin 3 => (alone_fin_three_ne_bot i).symm
  have htop := fun i : Fin 3 => (alone_fin_three_ne_top i).symm
  constructor
  · rintro (_ | ⟨_ | _, _ | _⟩) (_ | ⟨_ | _, _ | _⟩) h <;>
      simp [alone_fin_three_ne_bot, alone_fin_three_ne_top, hbot, htop, bot_ne_top, top_ne_bot,
        alone_fin_three_injective.eq_iff] at h ⊢
  · intro π
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨some (false, false), by simp⟩
    · exact ⟨some (true, true), by simp⟩
    · fin_cases i
      exacts [⟨none, by simp⟩, ⟨some (false, true), by simp⟩, ⟨some (true, false), by simp⟩]

/-- The state of a gadget with a given partition of its terminals. -/
noncomputable def gadgetState : Setoid (Fin 3) ≃ GadgetState :=
  (Equiv.ofBijective _ gadgetPartition_bijective).symm

/-- The state of the partition of a state. -/
@[simp]
theorem gadgetPartition_gadgetState (π : Setoid (Fin 3)) : gadgetPartition (gadgetState π) = π :=
  (Equiv.ofBijective _ gadgetPartition_bijective).apply_symm_apply π

/-- A partition has the state `c` when it is the partition of `c`. -/
theorem gadgetState_eq_iff {π : Setoid (Fin 3)} {c : GadgetState} :
    gadgetState π = c ↔ π = gadgetPartition c :=
  Equiv.symm_apply_eq _

/-! ### Chains of gadgets on two floors -/

section Chain

variable {n : ℕ} {P : Type*} (post : Fin n → P)

/-- The terminals of the gadget at the place `i`: a post, the left end and the right end. -/
def chainEnds (i : Fin n) : Fin 3 → P ⊕ Fin (n + 1) :=
  ![.inl (post i), .inr i.castSucc, .inr i.succ]

/-- The terminals of the gadget at the place `i` on the floor `b`. The posts belong to both floors
and are represented on the lower floor. -/
def chainPlace (i : Fin n) (b : Bool) : Fin 3 → (P ⊕ Fin (n + 1)) × Bool :=
  ![(.inl (post i), false), (.inr i.castSucc, b), (.inr i.succ, b)]

/-- The partition of the vertices of both floors when the gadgets at the place `i` are in the states
`c i`, the lower one first. -/
def chainPartition (c : Fin n → GadgetState × GadgetState) : Setoid ((P ⊕ Fin (n + 1)) × Bool) :=
  ⨆ i, (gadgetPartition (c i).1).map (chainPlace post i false) ⊔
    (gadgetPartition (c i).2).map (chainPlace post i true)

/-- The map that exchanges the two floors of the row after the place `i`. -/
def flipAfter (i : Fin n) (x : (P ⊕ Fin (n + 1)) × Bool) : (P ⊕ Fin (n + 1)) × Bool :=
  (x.1, x.2 ^^ x.1.elim (fun _ => false) fun k => decide (i.castSucc < k))

/-- Exchanging the floors twice changes nothing. -/
theorem flipAfter_involutive (i : Fin n) : Function.Involutive (flipAfter (P := P) i) := fun x => by
  simp [flipAfter]

/-- Before the place `i` nothing moves. -/
theorem flipAfter_comp_chainPlace_of_lt {i j : Fin n} (h : j < i) (b : Bool) :
    flipAfter i ∘ chainPlace post j b = chainPlace post j b := by
  have h1 : ¬i < j := h.not_gt
  have h2 : ¬i.castSucc < j.succ := fun h' => (Fin.castSucc_lt_succ_iff.1 h').not_gt h
  funext t
  fin_cases t <;> simp [flipAfter, chainPlace, h1, h2]

/-- After the place `i` the two gadgets of a place exchange their places. -/
theorem flipAfter_comp_chainPlace_of_gt {i j : Fin n} (h : i < j) (b : Bool) :
    flipAfter i ∘ chainPlace post j b = chainPlace post j !b := by
  have h2 : i.castSucc < j.succ := (Fin.castSucc_lt_castSucc_iff.2 h).trans j.castSucc_lt_succ
  funext t
  fin_cases t <;> simp [flipAfter, chainPlace, h, h2]

/-- At the place `i` the post and the left ends stay, and the right ends are exchanged. -/
theorem flipAfter_chainPlace_self (i : Fin n) (b : Bool) :
    flipAfter i (chainPlace post i b 0) = chainPlace post i b 0 ∧
      flipAfter i (chainPlace post i b 1) = chainPlace post i b 1 ∧
        flipAfter i (chainPlace post i b 2) = chainPlace post i (!b) 2 := by
  simp [flipAfter, chainPlace]

/-- Exchange of the right halves of two gadgets: the bits `r` of the two states change places. If
one of the states is `none`, nothing happens. -/
def exchange : GadgetState × GadgetState → GadgetState × GadgetState
  | (some (l, r), some (l', r')) => (some (l, r'), some (l', r))
  | c => c

/-- Exchanging the right halves twice changes nothing. -/
theorem exchange_involutive : Function.Involutive exchange := by
  rintro ⟨_ | ⟨l, r⟩, _ | ⟨l', r'⟩⟩ <;> rfl

/-- The mirror at the place `i`: exchange the right halves of the gadgets at the place `i`, and
exchange the gadgets at every later place. -/
def mirror (i : Fin n) (c : Fin n → GadgetState × GadgetState) :
    Fin n → GadgetState × GadgetState :=
  fun j => if j < i then c j else if j = i then exchange (c j) else (c j).swap

/-- The mirror applied twice changes nothing. -/
theorem mirror_involutive (i : Fin n) : Function.Involutive (mirror i) := fun c => by
  funext j
  simp only [mirror]
  split_ifs <;> simp [exchange_involutive _]

/-- **The mirror for gadgets.** Let no gadget at the place `i` be in the state `none`. Then the
mirror at `i` has the same effect on the clusters as exchanging the two floors of the row after the
place `i`. -/
theorem chainPartition_mirror {c : Fin n → GadgetState × GadgetState} {i : Fin n}
    (h₁ : (c i).1 ≠ none) (h₂ : (c i).2 ≠ none) :
    chainPartition post (mirror i c) = (chainPartition post c).map (flipAfter i) := by
  rw [chainPartition, chainPartition, Setoid.map_iSup]
  refine iSup_congr fun j => ?_
  rw [Setoid.map_sup, Setoid.map_map, Setoid.map_map]
  rcases lt_trichotomy j i with h | rfl | h
  · simp only [flipAfter_comp_chainPlace_of_lt post h, mirror, ite_eq_left h]
  · obtain ⟨⟨l, r⟩, hc₁⟩ := Option.ne_none_iff_exists'.1 h₁
    obtain ⟨⟨l', r'⟩, hc₂⟩ := Option.ne_none_iff_exists'.1 h₂
    have hc : c j = (some (l, r), some (l', r')) := Prod.ext hc₁ hc₂
    simp only [mirror, lt_irrefl, ite_true, ite_false, hc, exchange, gadgetPartition_some,
      map_edgePairPartition, Function.comp_apply, flipAfter_chainPlace_self, Bool.not_true,
      Bool.not_false]
    rw [sup_sup_sup_comm, sup_comm (if r' = true then _ else _), sup_sup_sup_comm]
    rfl
  · simp only [flipAfter_comp_chainPlace_of_gt post h, mirror, ite_eq_right h.not_gt,
      ite_eq_right h.ne', Prod.fst_swap, Prod.snd_swap, Bool.not_false, Bool.not_true]
    exact sup_comm _ _

/-- **The mirror exchanges the two targets.** Let no gadget at the place `i` be in the state `none`.
Then `0` is joined to the vertex `n` of the floor `b` after the mirror at `i` exactly when it was
joined to the vertex `n` of the other floor before. -/
theorem chainPartition_mirror_iff {c : Fin n → GadgetState × GadgetState} {i : Fin n}
    (h₁ : (c i).1 ≠ none) (h₂ : (c i).2 ≠ none) (b : Bool) :
    chainPartition post (mirror i c) (.inr 0, false) (.inr (Fin.last n), b) ↔
      chainPartition post c (.inr 0, false) (.inr (Fin.last n), !b) := by
  have h0 : (flipAfter i (.inr 0, false) : (P ⊕ Fin (n + 1)) × Bool) = (.inr 0, false) := by
    simp [flipAfter]
  have hn : (flipAfter i (.inr (Fin.last n), !b) : (P ⊕ Fin (n + 1)) × Bool) =
      (.inr (Fin.last n), b) := by
    simp [flipAfter, Fin.castSucc_lt_last]
  rw [chainPartition_mirror post h₁ h₂, ← Setoid.map_rel_map_iff _
    (flipAfter_involutive i).injective (a := (.inr 0, false)) (b := (.inr (Fin.last n), !b)),
    h0, hn]

/-! ### Weighted sums over the states -/

open scoped Classical in
/-- The indicator of the event that `0` is joined to the vertex `n` of the other floor, minus the
indicator of the event that `0` is joined to the vertex `n` of its own floor. -/
noncomputable def chainDiff (c : Fin n → GadgetState × GadgetState) : ℝ :=
  (if chainPartition post c (.inr 0, false) (.inr (Fin.last n), true) then 1 else 0) -
    if chainPartition post c (.inr 0, false) (.inr (Fin.last n), false) then 1 else 0

/-- The difference of two indicators is at least `-1`. -/
theorem neg_one_le_chainDiff (c : Fin n → GadgetState × GadgetState) : -1 ≤ chainDiff post c := by
  rw [chainDiff]
  split_ifs <;> norm_num

/-- The mirror changes the sign of the difference. -/
theorem chainDiff_mirror {c : Fin n → GadgetState × GadgetState} {i : Fin n}
    (h₁ : (c i).1 ≠ none) (h₂ : (c i).2 ≠ none) :
    chainDiff post (mirror i c) = -chainDiff post c := by
  classical
  simp only [chainDiff, chainPartition_mirror_iff post h₁ h₂, Bool.not_true, Bool.not_false,
    neg_sub]

/-- The sum of `(∏ i, ν i (c i)) * chainDiff post c` over all families `c` of pairs of states. If
the pairs `c i` are independent with the laws `ν i`, this is the probability that `0` is joined to
the vertex `n` of the other floor, minus the probability that it is joined to the vertex `n` of its
own floor. -/
noncomputable def chainSum (ν : Fin n → GadgetState × GadgetState → ℝ) : ℝ :=
  ∑ c : Fin n → GadgetState × GadgetState, (∏ i, ν i (c i)) * chainDiff post c

/-- Unfolding of `chainSum`. -/
theorem chainSum_def (ν : Fin n → GadgetState × GadgetState → ℝ) :
    chainSum post ν = ∑ c, (∏ i, ν i (c i)) * chainDiff post c :=
  rfl

/-- The sum is additive in the weights at each place. -/
theorem chainSum_update_add (ν : Fin n → GadgetState × GadgetState → ℝ) (i : Fin n)
    (μ μ' : GadgetState × GadgetState → ℝ) :
    chainSum post (Function.update ν i (μ + μ')) =
      chainSum post (Function.update ν i μ) + chainSum post (Function.update ν i μ') := by
  simp only [chainSum, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun c _ => congrArg (· * _) ?_
  have h : ∀ μ : GadgetState × GadgetState → ℝ, ∏ j, Function.update ν i μ j (c j) =
      μ (c i) * ∏ j ∈ univ.erase i, ν j (c j) := fun μ => by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [h, h, h, Pi.add_apply, add_mul]

/-- **The mirror cancels.** Suppose that at the place `i` the weights are invariant under the
exchange of the right halves and vanish when a gadget is in the state `none`, and that at the later
places they are invariant under the exchange of the two gadgets. Then the sum is zero. -/
theorem chainSum_eq_zero_of_mirror {ν : Fin n → GadgetState × GadgetState → ℝ} {i : Fin n}
    (hex : ∀ x, ν i (exchange x) = ν i x) (h₁ : ∀ x, ν i (none, x) = 0)
    (h₂ : ∀ x, ν i (x, none) = 0) (hswap : ∀ j, i < j → ∀ x, ν j x.swap = ν j x) :
    chainSum post ν = 0 := by
  have hprod : ∀ c, ∏ j, ν j (mirror i c j) = ∏ j, ν j (c j) := fun c =>
    prod_congr rfl fun j _ => by
      rw [mirror]
      split_ifs with h h'
      exacts [rfl, h' ▸ hex _, hswap j ((not_lt.1 h).lt_of_ne' h') _]
  have hneg : chainSum post ν = -chainSum post ν := by
    conv_lhs => rw [chainSum, ← Equiv.sum_comp (mirror_involutive i).toPerm]
    rw [chainSum, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Function.Involutive.coe_toPerm, hprod]
    by_cases hc : (c i).1 = none ∨ (c i).2 = none
    · have h0 : ν i (c i) = 0 := by
        rcases hc with hc | hc
        · rw [← Prod.mk.eta (p := c i), hc, h₁]
        · rw [← Prod.mk.eta (p := c i), hc, h₂]
      rw [prod_eq_zero (mem_univ i) h0, zero_mul, zero_mul, neg_zero]
    · rw [not_or] at hc
      rw [chainDiff_mirror post hc.1 hc.2, mul_neg]
  linarith

end Chain

end Percolation
