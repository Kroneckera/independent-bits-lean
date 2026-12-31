/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Scan.Prefix

/-!
# Exhaustion and growth of the reached set

A scan that runs out of boundary edges before its last scheduled arrival separates the
source from a missing target, even after completing the unobserved lengths. For rules that
only inspect incident edges, all reached vertices are connected using the prefix alone.
Each crossing hit adds at least one initial class.

See `GUIDE.md` §11.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V]
  (G : Network V E) (eqv : Setoid V)

private theorem expand_subset (S : Finset V) (e : E) : S ⊆ scanExpand G eqv S e :=
  fun _ hx => (mem_scanExpand ..).2 (.inl hx)

private theorem members_subset_expand (S : Finset V) (e : E) :
    G.members e ⊆ scanExpand G eqv S e :=
  fun x hx => (mem_scanExpand ..).2 (.inr ⟨x, hx, eqv.refl' _⟩)

private theorem expand_saturated {S : Finset V} (e : E)
    (hS : ∀ x ∈ S, ∀ y, eqv x y → y ∈ S) :
    ∀ x ∈ scanExpand G eqv S e, ∀ y, eqv x y → y ∈ scanExpand G eqv S e := by
  intro x hx y hxy
  rw [mem_scanExpand] at hx ⊢
  rcases hx with h | ⟨z, hz, hzx⟩
  · exact .inl (hS x h y hxy)
  · exact .inr ⟨z, hz, eqv.trans' hzx hxy⟩

variable [DecidableEq E] (chooseNext : Finset V → Finset E → Option E) (allAtoms : Bool)

section Boundary

variable [Fintype E] {tgt : V}
  (hch_new : ∀ S D e, chooseNext S D = some e → e ∉ D)
  (hch_none : ∀ S D, chooseNext S D = none → tgt ∉ S →
    ∀ e : E, e ∉ D → (∃ u ∈ G.members e, u ∈ S) → (∃ w ∈ G.members e, w ∉ S) → False)

include hch_new hch_none in
private theorem boundary_with_fuel (k s : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E)
    (W M : ℕ → ℝ) (hfuel : Fintype.card E ≤ s + D.card) (hD : ∀ f ∈ D, r f = 0)
    (hS : ∀ x ∈ S, ∀ y, eqv x y → y ∈ S) :
    let res := scanPrefixWithFuel G eqv chooseNext allAtoms (Fintype.card E) k s r S D W M
    S ⊆ res.2.2 ∧
    (∀ x ∈ res.2.2, ∀ y, eqv x y → y ∈ res.2.2) ∧
    (∀ p ∈ res.1, ∀ x ∈ G.members p.1, x ∈ res.2.2) ∧
    (res.1.length < k → tgt ∉ res.2.2 →
      ∀ e : E, 0 < res.2.1 e → (∃ u ∈ G.members e, u ∈ res.2.2) →
        ∀ w ∈ G.members e, w ∈ res.2.2) := by
  induction k generalizing s r S D W M with
  | zero => exact ⟨Subset.rfl, hS, by simp, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    induction s generalizing r D W with
    | zero =>
      have hall : D = univ := Finset.eq_univ_of_card D (le_antisymm (card_le_univ _)
        (by simpa only [zero_add] using hfuel))
      refine ⟨Subset.rfl, hS, by simp, fun _ _ e he => ?_⟩
      exact ((hD e (hall.symm ▸ mem_univ e)).not_gt he).elim
    | succ s retry =>
      rw [scanPrefixWithFuel_step]
      cases hd : chooseNext S D with
      | none =>
        refine ⟨Subset.rfl, hS, by simp, fun _ ht e he hu w hw => ?_⟩
        by_contra hn
        exact hch_none S D hd ht e (fun h => (hD e h).not_gt he) hu ⟨w, hw, hn⟩
      | some e =>
        have he := hch_new S D e hd
        have hz (b : ℝ) (f : E) (hf : f ∈ D) : Function.update r e b f = 0 := by
          rw [Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf)), hD f hf]
        have hd' : ∀ f ∈ insert e D, Function.update r e 0 f = 0 := by
          intro f hf
          rcases mem_insert.mp hf with rfl | h
          · exact Function.update_self ..
          · exact hz 0 f h
        dsimp only
        split
        · have hdone : ∀ f ∈ (if allAtoms then D else insert e D),
              Function.update r e (if allAtoms then r e - W 0 else 0) f = 0 := by
            cases allAtoms <;> [exact hd'; exact hz _]
          obtain ⟨hsub, hsat, hem, hstop⟩ := ih (Fintype.card E) _ (scanExpand G eqv S e) _
            (fun i => W (i + 1)) (fun i => M (i + 1)) (Nat.le_add_right _ _) hdone
            (expand_saturated G eqv e hS)
          have hmem := (members_subset_expand G eqv S e).trans hsub
          refine ⟨(expand_subset G eqv S e).trans hsub, hsat, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | h
            · exact fun _ hx => hmem hx
            · exact hem p h
          · intro hl ht f hf hu w hw
            by_cases hfe : f = e
            · subst f; exact hmem hw
            · apply hstop (Nat.lt_of_succ_lt_succ hl) ht f _ hu w hw
              simpa [hfe] using hf
        · apply retry _ _ _ _ hd'
          rw [card_insert_of_notMem he, ← add_assoc, Nat.add_right_comm]
          exact hfuel

include hch_new hch_none in
/-- The reached set stays saturated and covers the emitted edges. If the prefix stops
short and the target is missing, every remaining edge meeting the set lies inside it. -/
theorem scanPrefix_boundary_inv (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E)
    (W M : ℕ → ℝ) (hdone0 : ∀ f ∈ done, r f = 0)
    (hsat : ∀ x ∈ reached, ∀ y, eqv x y → y ∈ reached)
    (_hr : ∀ f, 0 ≤ r f) (_hW : ∀ i, 0 ≤ W i) :
    let res := scanPrefix G eqv chooseNext allAtoms (Fintype.card E) k r reached done W M
    reached ⊆ res.2.2 ∧
    (∀ x ∈ res.2.2, ∀ y, eqv x y → y ∈ res.2.2) ∧
    (∀ p ∈ res.1, ∀ x ∈ G.members p.1, x ∈ res.2.2) ∧
    (res.1.length < k → tgt ∉ res.2.2 →
      ∀ e : E, 0 < res.2.1 e → (∃ u ∈ G.members e, u ∈ res.2.2) →
        ∀ w ∈ G.members e, w ∈ res.2.2) :=
  boundary_with_fuel G eqv chooseNext allAtoms hch_new hch_none k _ r reached done W M
    (Nat.le_add_right _ _) hdone0 hsat

include hch_new hch_none in
/-- A prefix that stops short and misses the target rules out connection in every completion
using only edges of positive remaining length. -/
theorem scanPrefix_exhaust_no_conn {v₀ : V} (k : ℕ) (r : E → ℝ) (reached : Finset V)
    (done : Finset E) (W M : ℕ → ℝ) (hdone0 : ∀ f ∈ done, r f = 0)
    (hsat : ∀ x ∈ reached, ∀ y, eqv x y → y ∈ reached)
    (hv₀ : v₀ ∈ reached) (hr : ∀ f, 0 ≤ r f) (hW : ∀ i, 0 ≤ W i) :
    let res := scanPrefix G eqv chooseNext allAtoms (Fintype.card E) k r reached done W M
    res.1.length < k → tgt ∉ res.2.2 →
    ∀ w : List (E × ℝ), (∀ p ∈ w, 0 < res.2.1 p.1) →
      ¬(eqv ⊔ G.conn (wordOccupied (res.1 ++ w))) v₀ tgt := by
  intro res hl ht w hw hconn
  obtain ⟨hsub, hs, hem, hstop⟩ := scanPrefix_boundary_inv G eqv chooseNext allAtoms
    hch_new hch_none k r reached done W M hdone0 hsat hr hW
  let C := Setoid.ker (fun x => x ∈ res.2.2)
  have hi : eqv ≤ C := fun x y h => Setoid.ker_def.mpr (propext
    ⟨fun hx => hs x hx y h, fun hy => hs y hy x (eqv.symm' h)⟩)
  have ho : G.conn (wordOccupied (res.1 ++ w)) ≤ C := by
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨e, he, hx, hy⟩
    obtain ⟨p, hp, rfl⟩ := of_decide_eq_true he
    refine Setoid.ker_def.mpr (propext ?_)
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨fun _ => hem p hp y hy, fun _ => hem p hp x hx⟩
    · have h := hstop hl ht p.1 (hw p hp)
      exact ⟨fun h' => h ⟨x, hx, h'⟩ y hy, fun h' => h ⟨y, hy, h'⟩ x hx⟩
  exact ht ((Setoid.ker_def.mp (sup_le hi ho hconn)).mp (hsub hv₀))

end Boundary


/-! ### Connections witnessed by the prefix -/

variable (maxSteps : ℕ)

private theorem reached_with_fuel {v₀ : V}
    (hch_inc : ∀ S D e, chooseNext S D = some e → ∃ u ∈ G.members e, u ∈ S)
    (O : E → Bool) (k s : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E) (W M : ℕ → ℝ)
    (hS : ∀ x ∈ S, (eqv ⊔ G.conn O) v₀ x) :
    let res := scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k s r S D W M
    (∀ p ∈ res.1, O p.1 = true) → ∀ x ∈ res.2.2, (eqv ⊔ G.conn O) v₀ x := by
  induction k generalizing s r S D W M with
  | zero => exact fun _ => hS
  | succ k ih =>
    induction s generalizing r D W with
    | zero => exact fun _ => hS
    | succ s retry =>
      rw [scanPrefixWithFuel_step]
      split
      · exact fun _ => hS
      · rename_i e he
        split
        · dsimp only
          intro ho
          have hopen : O e = true := ho (e, M 0) List.mem_cons_self
          obtain ⟨u, hu, hus⟩ := hch_inc S D e he
          refine ih _ _ _ _ _ _ ?_ (fun p hp => ho p (List.mem_cons_of_mem _ hp))
          intro x hx
          rcases (mem_scanExpand ..).mp hx with h | ⟨z, hz, hzx⟩
          · exact hS _ h
          · have hc := Network.conn_of_mem_members (G := G) hopen hu hz
            exact (eqv ⊔ G.conn O).trans' (hS u hus)
              ((eqv ⊔ G.conn O).trans' ((le_sup_right : G.conn O ≤ eqv ⊔ G.conn O) hc)
                ((le_sup_left : eqv ≤ eqv ⊔ G.conn O) hzx))
        · exact retry _ _ _

/-- An incident-edge rule reaches only vertices connected to the source by the observed
prefix and the initial partition. -/
theorem scanPrefix_reached_conn {v₀ : V}
    (hch_inc : ∀ S D e, chooseNext S D = some e → ∃ u ∈ G.members e, u ∈ S)
    (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E) (W M : ℕ → ℝ)
    (hreach : ∀ x ∈ reached, (eqv ⊔ G.conn (wordOccupied ([] : List (E × ℝ)))) v₀ x) :
    ∀ x ∈ (scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M).2.2,
      (eqv ⊔ G.conn (wordOccupied
        (scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M).1)) v₀ x := by
  let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
  have hle : wordOccupied ([] : List (E × ℝ)) ≤ wordOccupied res.1 := fun e => by
    simp [wordOccupied]
  refine reached_with_fuel G eqv chooseNext allAtoms maxSteps hch_inc (wordOccupied res.1)
    k maxSteps r reached done W M (fun x hx => sup_le_sup_left (G.conn_mono hle) eqv
      (hreach x hx)) ?_
  exact fun p hp => decide_eq_true ⟨p, hp, rfl⟩

/-! ### Number of reached classes -/

/-- Number of initial classes whose chosen representative lies in `S`. -/
noncomputable def scanEqvClassCard (S : Finset V) : ℕ := by
  classical
  exact #{q : Quotient eqv | q.out ∈ S}

/-- The empty set contains no class representative. -/
@[simp]
theorem scanEqvClassCard_empty : scanEqvClassCard eqv ∅ = 0 := by
  simp [scanEqvClassCard]

omit [DecidableEq E] in
private theorem card_lt_expand {S : Finset V} {e : E}
    (hS : ∀ x ∈ S, ∀ y, eqv x y → y ∈ S) (he : ∃ w ∈ G.members e, w ∉ S) :
    scanEqvClassCard eqv S < scanEqvClassCard eqv (scanExpand G eqv S e) := by
  classical
  obtain ⟨w, hw, hn⟩ := he
  apply Finset.card_lt_card
  refine ⟨fun _ hq => mem_filter.mpr ⟨mem_univ _,
    expand_subset G eqv S e (mem_filter.mp hq).2⟩, fun h => ?_⟩
  have hr := Quotient.mk_out (s := eqv) w
  have ho : (Quotient.mk eqv w).out ∈ scanExpand G eqv S e :=
    (mem_scanExpand ..).2 (.inr ⟨w, hw, eqv.symm' hr⟩)
  exact hn (hS _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, ho⟩))).2 w hr)

/-- Under a crossing rule, every recorded hit adds a new initial class. -/
theorem scanPrefix_classes_card_ge
    (hch_cross : ∀ S D e, chooseNext S D = some e → ∃ w ∈ G.members e, w ∉ S)
    (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E) (W M : ℕ → ℝ)
    (hsat : ∀ x ∈ reached, ∀ y, eqv x y → y ∈ reached) :
    scanEqvClassCard eqv reached +
        (scanPrefix G eqv chooseNext false maxSteps k r reached done W M).1.length ≤
      scanEqvClassCard eqv
        (scanPrefix G eqv chooseNext false maxSteps k r reached done W M).2.2 := by
  unfold scanPrefix
  induction k generalizing r reached done W M with
  | zero => exact le_rfl
  | succ k ih =>
    suffices ∀ s r D W,
        let res := scanPrefixWithFuel G eqv chooseNext false maxSteps (k + 1) s r reached D W M
        scanEqvClassCard eqv reached + res.1.length ≤ scanEqvClassCard eqv res.2.2
        from this maxSteps r done W
    intro s
    induction s with
    | zero => exact fun _ _ _ => le_rfl
    | succ s retry =>
      intro r D W
      rw [scanPrefixWithFuel_step]
      split
      · exact le_rfl
      · rename_i e he
        split
        · have hlt := card_lt_expand G eqv hsat (hch_cross reached D e he)
          dsimp only [List.length_cons]
          rw [← Nat.add_assoc, Nat.add_right_comm]
          exact (Nat.add_le_add_right hlt _).trans (ih _ _ _ _ _ (expand_saturated G eqv e hsat))
        · exact retry ..

end Percolation.Influence.Clock
