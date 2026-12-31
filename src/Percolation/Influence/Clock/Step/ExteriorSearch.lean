/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.DelayData

/-!
# Exterior searches and promotion

Masking the incidence of a revealed edge keeps its whole length available for the completion.
In particular the low atoms inserted on scanned lengths cannot change the interior history.
Promotion keeps every occupied edge and preserves joint success. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E L : Type*} {G : Network V E} {all : Bool} {S : Finset V} {D : Finset E}

/-- Every choice is new and incident, and the rank search only chooses crossing edges. -/
theorem frontier_some {e : E} (h : frontier G all S D = some e) :
    e ∉ D ∧ (∃ x ∈ G.members e, x ∈ S) ∧ (all = true ∨ ∃ y ∈ G.members e, y ∉ S) := by
  unfold frontier at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact hex.choose_spec
  · contradiction

/-- A stopped frontier has no eligible edge. -/
theorem frontier_none (h : frontier G all S D = none) :
    ∀ e, e ∉ D → (∃ x ∈ G.members e, x ∈ S) →
      (all = true ∨ ∃ y ∈ G.members e, y ∉ S) → False := by
  unfold frontier at h
  split at h
  · contradiction
  · rename_i hn
    exact fun e he hx hy => hn ⟨e, he, hx, hy⟩

private theorem rem_eq_of_never_chosen [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (π : Setoid V) (ch : Finset V → Finset E → Option E) (all : Bool)
    (N k n : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E) (W M : ℕ → ℝ) (f : E)
    (hf : ∀ S D, ch S D ≠ some f) :
    (scanPrefixWithFuel G π ch all N k n r S D W M).2.1 f = r f := by
  induction k generalizing n r S D W M with
  | zero => rfl
  | succ k ih =>
    induction n generalizing r D W with
    | zero => rfl
    | succ n retry =>
      rw [scanPrefixWithFuel_step]
      cases he : ch S D with
      | none => rfl
      | some e =>
        have hne : f ≠ e := fun h => hf S D (h.symm ▸ he)
        dsimp only
        split
        · dsimp only
          rw [ih, Function.update_of_ne hne, ite_eq_right hne, ite_self, add_zero]
        · rw [retry, Function.update_of_ne hne]

namespace ArmState

variable (γ : ArmState L V E)

/-- The interior reads only revealed coordinates, even for contradictory requirements. -/
theorem dependsOn_interior (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed) :
    DependsOn γ.Interior (γ.revealed : Set E) := by
  intro x y h
  exact propext (and_congr (forall_congr' fun e => forall_congr' fun he => by rw [h e (ho he)])
    (forall_congr' fun e => forall_congr' fun he => by rw [h e (hc he)]))

variable [DecidableEq E] (G : Network V E)

/-- A revealed name has no incident vertices in the exterior network. -/
@[simp] theorem mem_exterior_members {e : E} {x : V} :
    x ∈ (γ.exterior G).members e ↔ e ∉ γ.revealed ∧ x ∈ G.members e := by
  by_cases h : e ∈ γ.revealed <;> simp [exterior, h]

/-- Success is connectivity in the masked network with the initial partition. -/
theorem success_iff_exterior (π : Setoid V) (tgt : V) (ω : E → Bool) :
    γ.Success G π tgt ω ↔ (π ⊔ (γ.exterior G).conn ω) γ.seed tgt := by
  rw [γ.conn_exterior, γ.success_iff]

/-- Adding occupied edges preserves exterior success. -/
theorem monotone_success (π : Setoid V) (tgt : V) : Monotone (γ.Success G π tgt) := by
  intro x y hxy hx
  rw [γ.success_iff_exterior] at hx ⊢
  exact sup_le_sup_left ((γ.exterior G).conn_mono hxy) π hx

variable [Fintype V] [Fintype E] (state : ClockState V E) (all : Bool)

/-- The masking is on incidences, not on intensities. -/
@[simp] theorem search_rate : (γ.search G state all).rate = state.rate := rfl

/-- The starting set is the entire public class of the seed. -/
@[simp] theorem mem_search_initial {x : V} :
    x ∈ (γ.search G state all).initial ↔ state.eqv γ.seed x := by
  classical
  simp [search]

variable [DecidableEq V] (k : ℕ) (W M : ℕ → ℝ)

/-- Every atom in the observed prefix is exterior, for arbitrary waits and marks. -/
theorem run_notMem_revealed (p : E × ℝ) (hp : p ∈ ((γ.search G state all).run k W M).1) :
    p.1 ∉ γ.revealed := by
  let s := γ.search G state all
  have hi : ∀ S D e, s.chooseNext S D = some e → ∃ x ∈ s.network.members e, x ∈ S :=
    fun _ _ _ h => (frontier_some h).2.1
  obtain ⟨⟨x, hx⟩, _⟩ := scanPrefix_incident_marks s.network s.partition s.chooseNext hi
    s.allAtoms s.fuel k s.rate s.initial s.done W M (fun _ => Set.mem_univ _) p hp
  exact ((γ.mem_exterior_members G).mp hx).1

/-- Even after exhaustion, a revealed coordinate retains its original length. -/
theorem run_rem_eq {e : E} (he : e ∈ γ.revealed) :
    ((γ.search G state all).run k W M).2.1 e = state.rate e := by
  let s := γ.search G state all
  refine rem_eq_of_never_chosen s.network s.partition s.chooseNext s.allAtoms s.fuel k s.fuel
    s.rate s.initial s.done W M e ?_
  intro S D h
  obtain ⟨x, hx, _⟩ := (frontier_some h).2.1
  exact ((γ.mem_exterior_members G).mp hx).1 he

/-- The low process on the examined lengths can activate only exterior names. -/
theorem notMem_revealed_of_pos_diff {u : ℝ} {e : E}
    (h : 0 < u * (state.rate e - ((γ.search G state all).run k W M).2.1 e)) :
    e ∉ γ.revealed := by
  intro he
  rw [γ.run_rem_eq G state all k W M he, sub_self, mul_zero] at h
  exact lt_irrefl _ h

/-- On the difference-rate support, promotion preserves the interior and cannot destroy
an exterior connection. No restriction on the completion or on the marks is needed. -/
theorem joint_promote (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed)
    (tgt : V) (u : ℝ) (lo rem : List (E × ℝ))
    (hlo : ∀ x ∈ lo, 0 < u * (state.rate x.1 - ((γ.search G state all).run k W M).2.1 x.1)) :
    let pre := ((γ.search G state all).run k W M).1
    let x := wordOccupied (pre ++ rem)
    let y := wordOccupied (pre.map (fun p => (p.1, u + (1 - u) * p.2)) ++
      lo.map (fun p => (p.1, u * p.2)) ++ rem)
    γ.Interior x ∧ γ.Success G state.eqv tgt x → γ.Interior y ∧ γ.Success G state.eqv tgt y := by
  intro pre x y h
  have hy : y = x ⊔ wordOccupied lo := by
    funext e
    simp only [x, y, wordOccupied_append, wordOccupied_map_snd (fun _ m => u + (1 - u) * m),
      wordOccupied_map_snd (fun _ m => u * m), Pi.sup_apply, Bool.sup_eq_bor, Bool.or_right_comm]
  rw [hy]
  refine ⟨?_, γ.monotone_success G state.eqv tgt le_sup_left h.2⟩
  apply (γ.dependsOn_interior hc ho (x := x) (y := x ⊔ wordOccupied lo) ?_).mp h.1
  intro e he
  have hz : wordOccupied lo e = false := by
    rw [wordOccupied, decide_eq_false_iff_not]
    rintro ⟨p, hp, rfl⟩
    exact γ.notMem_revealed_of_pos_diff G state all k W M (hlo p hp) he
  simp only [Pi.sup_apply, Bool.sup_eq_bor, hz, Bool.or_false]

/-- Indicator form of joint preservation for the pointwise comparison in the transfer. -/
theorem jointTest_le_promote (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed)
    (tgt : V) (u : ℝ) (lo rem : List (E × ℝ))
    (hlo : ∀ x ∈ lo, 0 < u * (state.rate x.1 - ((γ.search G state all).run k W M).2.1 x.1)) :
    let pre := ((γ.search G state all).run k W M).1
    γ.jointTest G state.eqv tgt (pre ++ rem) ≤ γ.jointTest G state.eqv tgt
      (pre.map (fun p => (p.1, u + (1 - u) * p.2)) ++ lo.map (fun p => (p.1, u * p.2)) ++ rem) := by
  intro pre
  unfold jointTest
  split
  · rename_i h
    rw [ite_eq_left (γ.joint_promote G state all k W M hc ho tgt u lo rem hlo h)]
  · exact bot_le

end ArmState
end Percolation.Influence.Clock
