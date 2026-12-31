/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Program
public import PosetLaws.Undecidability.Display.Gluing

/-!
# The layout of the display gate machine

Where the machine reads its slots on `B_{d+12}`: `d` tag bits and twelve payload bits.

* Events (`Event d`, `evSet`): a tag pattern `b` and a set `E` of payload words, the words
  `Fin.append b y`, `y ∈ E`; its reading is `2^d ∑_{y ∈ E} μ(b, y)` (`reading_evSet`), the nominal
  reading of `E` at `b`.
* Displays (`Disp k hd gd`): one register display per register, `hd` home displays and `gd` gate
  displays. A layout (`Layout`) gives each display a center, each home slot a home display and a
  payload position, and each product of the extended program a gate display and a quarter
  (positions `3m, 3m+1, 3m+2` carry the gate bits `X₁, X₂, X₃`).
* Readings of slots (`Layout.slotEv`): a home slot reads its home bit at the center of its home
  display; `qᵢ` reads the bottom word at the center of the register display `Wᵢ`.
* Existence (`exists_layout`): for an admissible `d`, there is a layout whose centers form a
  display system, with `hd = ⌈(|V| + 9 + 62k)/12⌉` and `gd = ⌈(n + 9 + 60k)/4⌉`.

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset Displays

/-! ### Events -/

/-- A payload event: a tag pattern and a set of payload words. -/
abbrev Event (d : ℕ) : Type := Cube d × Finset (Cube 12)

/-- The words `Fin.append b y`, `y ∈ E`, of the event `(b, E)`. -/
def evSet {d : ℕ} (e : Event d) : Finset (Cube (d + 12)) :=
  e.2.map ⟨Fin.append e.1, Fin.append_right_injective e.1⟩

/-- The reading of an event is the nominal reading `2^d ∑_{y ∈ E} μ(b, y)`. -/
theorem reading_evSet {d : ℕ} (e : Event d) (μ : Cube (d + 12) → ℝ) :
    reading d (evSet e) μ = 2 ^ d * ∑ y ∈ e.2, μ (Fin.append e.1 y) := by
  simp only [reading, evSet, Finset.sum_map, Function.Embedding.coeFn_mk]

/-- The payload words with bit `j` set. -/
def bitSet (j : Fin 12) : Finset (Cube 12) := {y | y j = true}

/-- The payload words with bit `j` set form an upper set. -/
theorem isUpperSet_bitSet (j : Fin 12) : IsUpperSet (bitSet j : Set (Cube 12)) := by
  intro a b hab ha
  have h := hab j
  simp only [bitSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  rw [ha, Bool.le_iff_imp] at h
  exact h rfl

/-! ### Displays and layouts -/

/-- The displays: `k` register displays, `hd` home displays and `gd` gate displays. -/
abbrev Disp (k hd gd : ℕ) : Type := Fin k ⊕ Fin hd ⊕ Fin gd

/-- The payload position of the gate bit `X_{u+1}` in the quarter `m` of a gate display. -/
def gateBit (m : Fin 4) (u : Fin 3) : Fin 12 := ⟨3 * m + u, by omega⟩

/-- A layout of the machine for `n` user products: the centers of the displays, the home display
and position of each home slot, and the gate display and quarter of each product. -/
structure Layout (V : Type*) (k d hd gd n : ℕ) where
  /-- The center of each display. -/
  center : Disp k hd gd → Cube d
  /-- The home display and payload position of each home slot. -/
  home : HomeSlot V k ↪ Fin hd × Fin 12
  /-- The gate display and quarter of each product of the extended program. -/
  gate : ExtProd n k ↪ Fin gd × Fin 4

namespace Layout

variable {V : Type*} {k d hd gd n : ℕ} (L : Layout V k d hd gd n)

/-- The center of the register display `Wᵢ`. -/
def regCenter (i : Fin k) : Cube d := L.center (.inl i)

/-- The event read by a slot: the home bit at the center of its home display, or the bottom
word at the center of `Wᵢ` for `qᵢ`. -/
def slotEv : ExtSlot V k → Event d
  | .inl h => (L.center (.inr (.inl (L.home h).1)), bitSet (L.home h).2)
  | .inr i => (L.regCenter i, {⊥})

/-- The reading set of a user slot. -/
def S (v : V) : Finset (Cube (d + 12)) := evSet (L.slotEv (.user v))

/-- The center of the gate display of the product `e`. -/
def gateCenter (e : ExtProd n k) : Cube d := L.center (.inr (.inr (L.gate e).1))

/-- The event `X_{u+1} = 1` of the gate of the product `e`. -/
def gateEv (e : ExtProd n k) (u : Fin 3) : Event d :=
  (L.gateCenter e, bitSet (gateBit (L.gate e).2 u))

/-- The event `X_{u+1} X₃ = 1` of the gate of the product `e`. -/
def gateEv₃ (e : ExtProd n k) (u : Fin 3) : Event d :=
  (L.gateCenter e, bitSet (gateBit (L.gate e).2 u) ∩ bitSet (gateBit (L.gate e).2 2))

end Layout

/-- **Existence of layouts.** For an admissible dimension there is a layout whose centers form a
display system. -/
theorem exists_layout (V : Type*) [Fintype V] (k d n : ℕ)
    (hd : AdmissibleDim d (displayCount (Fintype.card V) n k)) :
    ∃ L : Layout V k d ((Fintype.card V + 9 + 62 * k) ⌈/⌉ 12) ((n + 9 + 60 * k) ⌈/⌉ 4) n,
      IsDisplaySystem L.center := by
  obtain ⟨-, h4, hL⟩ := hd
  have hcard : Fintype.card (Disp k ((Fintype.card V + 9 + 62 * k) ⌈/⌉ 12)
      ((n + 9 + 60 * k) ⌈/⌉ 4)) = displayCount (Fintype.card V) n k := by
    simp only [Disp, displayCount, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := exists_isDisplaySystem h4 (ι := Disp k ((Fintype.card V + 9 + 62 * k) ⌈/⌉ 12)
    ((n + 9 + 60 * k) ⌈/⌉ 4)) (by rw [hcard]; exact hL)
  obtain ⟨home⟩ := Function.Embedding.nonempty_of_card_le (α := HomeSlot V k)
    (β := Fin ((Fintype.card V + 9 + 62 * k) ⌈/⌉ 12) × Fin 12) (by
      rw [card_homeSlot, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.ceilDiv_eq_add_pred_div]
      omega)
  obtain ⟨gate⟩ := Function.Embedding.nonempty_of_card_le (α := ExtProd n k)
    (β := Fin ((n + 9 + 60 * k) ⌈/⌉ 4) × Fin 4) (by
      rw [card_extProd, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.ceilDiv_eq_add_pred_div]
      omega)
  exact ⟨⟨c, home, gate⟩, hc⟩

end PosetLaws.Undecidability.GateMachine
