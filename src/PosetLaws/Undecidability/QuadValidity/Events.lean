/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Nat
public import PosetLaws.Undecidability.CubeNumbering
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise

/-!
# The payload events of the display construction

Outline: GUIDE.md §6.8.

Statement in words: an event of the payload `B 12` is given by a natural number code
(`eventOf`): a code `e < 4096` is the event that every bit among the binary digits of `e` is set
(bit events `bitEv`, pairs `pairEv`, the monomial events `monoEv` of the table displays), and
`4096 + r` is the atom at the `r`-th payload pattern (`atomEv`). As sets of payload patterns
(`evSet`), a pair event is the intersection of its two bit events and a monomial event the
intersection of the bit events of its bits (`evSet_pairEv`, `evSet_monoEv`; the bits `monoBits`
are below `10`); the mass of an event under a payload law is `evMass`. The product of the
factors `A`, `q`, `T^(2^s)` over the bits of `monoEv a j` is the monomial `q Aᵃ Tʲ`
(`prod_monoFactor`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-! ### Event codes -/

/-- The payload patterns, in a fixed order. -/
def payList : List (Cube 12) := cubeList 12

/-- Event codes: `e < 4096` is the event that every bit among the binary digits of `e` is set
(`0` is the sure event); `4096 + r` is the atom at the `r`-th payload pattern. -/
def eventOf (e : ℕ) (y : Cube 12) : Bool :=
  if e < 4096 then decide (∀ j : Fin 12, e.testBit j = true → y j = true)
  else decide (y = payList.getD (e - 4096) fun _ => false)

/-- The event that bit `j` is set. -/
def bitEv (j : ℕ) : ℕ := 2 ^ j

/-- The event that bits `j` and `j'` are set (`j ≠ j'`). -/
def pairEv (j j' : ℕ) : ℕ := 2 ^ j + 2 ^ j'

/-- The monomial event on a table display: bit `5`, bits `0, …, a - 1` and the bits `6 + s` for
the binary digits `s` of `j` (`a ≤ 5`, `j < 16`). -/
def monoEv (a j : ℕ) : ℕ := 32 + (2 ^ a - 1) + 64 * j

/-- The atom event at the payload pattern `y`. -/
def atomEv (y : Cube 12) : ℕ := 4096 + payList.idxOf y

/-- The bits of the monomial event `monoEv a j`: bit `5`, the bits below `a`, and the bits
`6 + s` for the binary digits `s` of `j`. -/
def monoBits (a j : ℕ) : Finset ℕ :=
  (range 12).filter fun r => r = 5 ∨ r < a ∨ (6 ≤ r ∧ j.testBit (r - 6))

/-- The event `e` as a set of payload patterns. -/
def evSet (e : ℕ) : Finset (Cube 12) := univ.filter fun y => eventOf e y = true

/-- The mass of the event `e` under a payload law. -/
noncomputable def evMass (ν : Cube 12 → ℝ) (e : ℕ) : ℝ := ∑ y ∈ evSet e, ν y

/-! ### Bit patterns of the codes -/

/- Bounds and bit patterns of the event codes, checked by evaluation. -/
private theorem pairEv_lt_4096 : ∀ j < 12, ∀ j' < 12, j ≠ j' → pairEv j j' < 4096 := by
  decide

private theorem testBit_pairEv : ∀ j < 12, ∀ j' < 12, ∀ m < 12, j ≠ j' →
    (pairEv j j').testBit m = decide (m = j ∨ m = j') := by
  decide

private theorem monoEv_lt_4096 : ∀ a < 6, ∀ j < 16, monoEv a j < 4096 := by
  decide

private theorem testBit_monoEv : ∀ a < 6, ∀ j < 16, ∀ m : Fin 12,
    (monoEv a j).testBit m =
      decide ((m : ℕ) = 5 ∨ (m : ℕ) < a ∨ (6 ≤ (m : ℕ) ∧ j.testBit (m - 6))) := by
  decide

theorem eventOf_zero (y : Cube 12) : eventOf 0 y = true := by
  simp [eventOf]

theorem eventOf_bitEv (j : Fin 12) (y : Cube 12) : eventOf (bitEv j) y = y j := by
  have hlt : bitEv j < 4096 := Nat.pow_lt_pow_right (n := 12) (by norm_num) j.isLt
  simp only [eventOf, hlt, ↓reduceIte]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [bitEv, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => h j rfl, fun h m hm => Fin.ext hm ▸ h⟩

theorem eventOf_pairEv {j j' : Fin 12} (h : j ≠ j') (y : Cube 12) :
    eventOf (pairEv j j') y = (y j && y j') := by
  have hne : (j : ℕ) ≠ j' := Fin.val_ne_of_ne h
  have key (m : Fin 12) : (pairEv j j').testBit m = decide ((m : ℕ) = j ∨ (m : ℕ) = j') :=
    testBit_pairEv j j.isLt j' j'.isLt m m.isLt hne
  simp only [eventOf, pairEv_lt_4096 j j.isLt j' j'.isLt hne, ↓reduceIte, key,
    decide_eq_true_eq, ← Fin.ext_iff]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨fun hall => ⟨hall j (.inl rfl), hall j' (.inr rfl)⟩, fun hy m hm => ?_⟩
  rcases hm with rfl | rfl
  exacts [hy.1, hy.2]

theorem eventOf_monoEv {a j : ℕ} (ha : a ≤ 5) (hj : j < 16) (y : Cube 12) :
    eventOf (monoEv a j) y =
      decide (∀ r : Fin 12, ((r : ℕ) = 5 ∨ (r : ℕ) < a ∨ (6 ≤ (r : ℕ) ∧ j.testBit (r - 6))) →
        y r = true) := by
  simp only [eventOf, monoEv_lt_4096 a (by omega) j hj, ↓reduceIte,
    testBit_monoEv a (by omega) j hj, decide_eq_true_eq]

theorem mem_payList (y : Cube 12) : y ∈ payList := by
  simp [payList]

theorem eventOf_atomEv (y y' : Cube 12) : eventOf (atomEv y) y' = decide (y' = y) := by
  have hlt : payList.idxOf y < payList.length := List.idxOf_lt_length_iff.2 (mem_payList y)
  simp only [eventOf, atomEv, show ¬4096 + payList.idxOf y < 4096 by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

/-! ### Events as sets of payload patterns -/

theorem evSet_zero : evSet 0 = univ := by
  ext y
  simp [evSet, eventOf_zero]

theorem mem_evSet_bitEv {j : ℕ} (hj : j < 12) {y : Cube 12} :
    y ∈ evSet (bitEv j) ↔ y ⟨j, hj⟩ = true := by
  simp [evSet, ← eventOf_bitEv ⟨j, hj⟩ y]

/-- A pair event is the intersection of its two bit events. -/
theorem evSet_pairEv {j j' : ℕ} (hj : j < 12) (hj' : j' < 12) (h : j ≠ j') :
    evSet (pairEv j j') = evSet (bitEv j) ∩ evSet (bitEv j') := by
  ext y
  rw [mem_inter, mem_evSet_bitEv hj, mem_evSet_bitEv hj', evSet, mem_filter,
    eventOf_pairEv (j := ⟨j, hj⟩) (j' := ⟨j', hj'⟩) (fun e => h (congrArg Fin.val e)) y]
  simp

/-- A monomial event is the intersection of the bit events of its bits. -/
theorem evSet_monoEv {a j : ℕ} (ha : a ≤ 5) (hj : j < 16) :
    evSet (monoEv a j) = (monoBits a j).inf fun r => evSet (bitEv r) := by
  ext y
  simp only [evSet, mem_filter, mem_univ, true_and, eventOf_monoEv ha hj, decide_eq_true_eq,
    mem_inf, monoBits, mem_range]
  constructor
  · rintro h r ⟨hr, hc⟩
    exact (eventOf_bitEv ⟨r, hr⟩ y).trans (h ⟨r, hr⟩ hc)
  · exact fun h r hc => (eventOf_bitEv r y).symm.trans (h r ⟨r.isLt, hc⟩)

theorem evSet_atomEv (y : Cube 12) : evSet (atomEv y) = {y} := by
  ext y'
  simp [evSet, eventOf_atomEv]

theorem evMass_atomEv (ν : Cube 12 → ℝ) (y : Cube 12) : evMass ν (atomEv y) = ν y := by
  rw [evMass, evSet_atomEv, sum_singleton]

/-- The bits of a monomial event are below `10`. -/
theorem lt_ten_of_mem_monoBits {a j r : ℕ} (ha : a ≤ 5) (hj : j < 16) (hr : r ∈ monoBits a j) :
    r < 10 := by
  simp only [monoBits, mem_filter, mem_range] at hr
  rcases hr with ⟨hr, h | h | ⟨h6, hb⟩⟩
  · omega
  · omega
  · by_contra h10
    rw [Nat.testBit_eq_false_of_lt (hj.trans_le (Nat.pow_le_pow_right two_pos (by omega) :
      2 ^ 4 ≤ 2 ^ (r - 6)))] at hb
    exact Bool.false_ne_true hb

/-- The factor of bit `r` in the monomial `q A^a T^j` of a table display. -/
noncomputable def monoFactor (A q T : ℝ) (r : ℕ) : ℝ :=
  if r < 5 then A else if r = 5 then q else T ^ 2 ^ (r - 6)

/-- The product of the factors of the bits of `monoEv a j` is the monomial `q Aᵃ Tʲ`. -/
theorem prod_monoFactor (A q T : ℝ) {a j : ℕ} (ha : a ≤ 5) (hj : j < 16) :
    ∏ r ∈ monoBits a j, monoFactor A q T r = q * A ^ a * T ^ j := by
  have hsplit : ∀ r ∈ range 12, (if r = 5 ∨ r < a ∨ (6 ≤ r ∧ j.testBit (r - 6)) then
      monoFactor A q T r else 1) = (if r < a then A else 1) * (if r = 5 then q else 1) *
        T ^ (if 6 ≤ r ∧ j.testBit (r - 6) then 2 ^ (r - 6) else 0) := fun r _ => by
    rcases lt_trichotomy r 5 with h | rfl | h
    · simp [monoFactor, h, h.ne, show ¬6 ≤ r by omega]
    · simp [monoFactor, show ¬5 < a by omega]
    · simp [monoFactor, show ¬r < a by omega, show ¬r < 5 by omega, h.ne']
  have hA : ∏ r ∈ range 12, (if r < a then A else 1) = A ^ a := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, show (range 12).filter (· < a) = range a by
      ext r; simp; omega, card_range]
  have hT : ∑ r ∈ range 12, (if 6 ≤ r ∧ j.testBit (r - 6) then 2 ^ (r - 6) else 0) = j := by
    have key : ∀ j < 16,
        ∑ r ∈ range 12, (if 6 ≤ r ∧ j.testBit (r - 6) then 2 ^ (r - 6) else 0) = j := by decide
    exact key j hj
  have hq : ∏ r ∈ range 12, (if r = 5 then q else 1) = q := by simp [prod_ite_eq']
  rw [monoBits, prod_filter, prod_congr rfl hsplit, prod_mul_distrib, prod_mul_distrib, hA, hq,
    prod_pow_eq_pow_sum, hT]
  ring

/-! ### Sums over the payload patterns -/

theorem sum_payList_map (h : Cube 12 → ℝ) : (payList.map h).sum = ∑ y, h y :=
  sum_cubeList_map h

theorem sum_payList_filter (p : Cube 12 → Bool) (h : Cube 12 → ℝ) :
    ((payList.filter p).map h).sum = ∑ y with p y = true, h y := by
  rw [sum_filter, ← sum_payList_map, List.sum_map_ite]
  simp

/-! ### Computability -/

theorem primrec_bitEv : Primrec bitEv :=
  Primrec.nat_pow.comp (Primrec.const 2) Primrec.id

/-- Whether a payload pattern lies in the event with a given code is primitive recursive. -/
theorem primrecRel_eventOf : PrimrecRel fun (e : ℕ) (y : Cube 12) => eventOf e y = true := by
  have hbit : PrimrecRel fun (j : Fin 12) (x : ℕ × Cube 12) =>
      ¬x.1.testBit j = true ∨ x.2 j = true :=
    ((Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fin_val.comp Primrec.fst)) (Primrec.const true)).not).or
      (Primrec.eq.comp ((Primrec.dom_finite fun z : Cube 12 × Fin 12 => z.1 z.2).comp
        (Primrec.pair (Primrec.snd.comp Primrec.snd) Primrec.fst)) (Primrec.const true))
  have hatom (Y : List (Cube 12)) : PrimrecPred fun x : ℕ × Cube 12 =>
      x.2 = Y.getD (x.1 - 4096) fun _ => false :=
    Primrec.eq.comp Primrec.snd ((Primrec.list_getD fun _ => false).comp (Primrec.const Y)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 4096)))
  have hall : PrimrecPred fun x : ℕ × Cube 12 =>
      ∀ j ∈ List.finRange 12, ¬x.1.testBit j = true ∨ x.2 j = true :=
    hbit.forall_mem_list.comp (Primrec.const (List.finRange 12)) Primrec.id
  have hlt : PrimrecPred fun x : ℕ × Cube 12 => x.1 < 4096 :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.const 4096)
  refine ((hlt.and hall).or (hlt.not.and (hatom payList))).of_eq fun x => ?_
  by_cases h : x.1 < 4096 <;> simp [eventOf, h, imp_iff_not_or]

end PosetLaws.Undecidability
