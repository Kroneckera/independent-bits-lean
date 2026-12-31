/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Planar.Crossing

/-!
# Walks in the plane that have to meet

Outline: `GUIDE.md` §12.15a.

The dual lattice of `ℤ²` has a site in the centre of every unit cell. For a walk `w` in `ℤ²` let the
parity of a cell be the number modulo 2 of passages of `w` through the horizontal bonds below the
centre of the cell. The parity does not change across a bond that `w` does not use, except in the
columns of the ends of `w`. It is `0` below `w`, and `1` above `w` in the columns between its ends.
So a dual walk from below to above in these columns crosses a bond of `w`.

* `Lattice.dualBond`: the dual bond that crosses a given bond.
* `Lattice.crossParity`: the parity of a cell.
* `Lattice.exists_bondEdge_dualBond_mem`: a walk and a dual walk that cross.
* `Lattice.exists_mem_inter_of_horiz_vert_walk`: a walk that crosses a rectangle from left to right
  and one that crosses it from below to above have a common site;
  `Lattice.IsOpenWalk.conn_of_horiz_vert`: if both are open, they lie in one cluster.
-/

@[expose] public section

open SimpleGraph

namespace Percolation.Lattice

/-! ### The dual bond -/

/-- The dual lattice has the site `z` in the centre of the unit cell with the lower left corner `z`.
The bond `(v, 0)` crosses the dual bond from `v - e₁` to `v`, and the bond `(v, 1)` crosses the dual
bond from `v - e₀` to `v`. -/
def dualBond : Bond 2 ≃ Bond 2 where
  toFun e := if e.2 = 0 then (e.1 - step 1, 1) else (e.1 - step 0, 0)
  invFun e := if e.2 = 0 then (e.1 + step 0, 1) else (e.1 + step 1, 0)
  left_inv := by
    rintro ⟨v, i⟩
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨v, i⟩
    fin_cases i <;> simp

/-- The dual of a horizontal bond. -/
theorem dualBond_zero (v : Site 2) : dualBond (v, 0) = (v - step 1, 1) := rfl

/-- The dual of a vertical bond. -/
theorem dualBond_one (v : Site 2) : dualBond (v, 1) = (v - step 0, 0) := rfl

/-- The edge of the dual of a horizontal bond. -/
theorem bondEdge_dualBond_zero (v : Site 2) : bondEdge (dualBond (v, 0)) = s(v - step 1, v) := by
  rw [dualBond_zero, bondEdge_def, sub_add_cancel]

/-- The edge of the dual of a vertical bond. -/
theorem bondEdge_dualBond_one (v : Site 2) : bondEdge (dualBond (v, 1)) = s(v - step 0, v) := by
  rw [dualBond_one, bondEdge_def, sub_add_cancel]

/-! ### The parity of the passages below a cell -/

variable {u v f g z : Site 2}

open Classical in
/-- The parity of the number of passages of a walk through the horizontal bonds `((z₀, k), 0)` with
`k ≤ z₁`, that is, below the centre of the cell `z`. -/
noncomputable def crossParity (w : (graph 2).Walk u v) (z : Site 2) : ZMod 2 :=
  (w.edges.map fun e => if ∃ k ≤ z 1, e = bondEdge (![z 0, k], 0) then 1 else 0).sum

/-- A horizontal bond at height `k` in the column `c` is the bond of the site `p` when `p` lies in
the column `c` and `p 1 ≤ z 1`. -/
private theorem exists_horiz_iff (z p : Site 2) (c : ℤ) :
    (∃ k ≤ z 1, s(p, p + step 0) = bondEdge (![c, k], 0)) ↔ p 0 = c ∧ p 1 ≤ z 1 := by
  have key : ∀ k : ℤ, s(p, p + step 0) = bondEdge (![c, k], 0) ↔ p = ![c, k] := fun k => by
    change bondEdge (p, 0) = bondEdge (![c, k], 0) ↔ _
    rw [bondEdge_injective.eq_iff, Prod.mk.injEq, and_iff_left rfl]
  simp only [key]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by simp, by simpa using hk⟩
  · rintro ⟨h0, h1⟩
    exact ⟨p 1, h1, funext fun i => by fin_cases i <;> simp [h0]⟩

/-- A vertical bond is not a horizontal bond. -/
private theorem vert_ne_horiz (p : Site 2) (c k : ℤ) :
    s(p, p + step 1) ≠ bondEdge (![c, k], 0) := fun h => by
  simpa using congrArg Prod.snd (bondEdge_injective (show bondEdge (p, 1) = _ from h))

/-- A horizontal bond is not the vertical bond `(z, 1)`. -/
private theorem horiz_ne_vert (p z : Site 2) : s(p, p + step 0) ≠ bondEdge (z, 1) := fun h => by
  simpa using congrArg Prod.snd (bondEdge_injective (show bondEdge (p, 0) = _ from h))

/-- The vertical bond at `p` is the bond `(z, 1)` when `p` and `z` have the same coordinates. -/
private theorem vert_eq_iff (p z : Site 2) :
    s(p, p + step 1) = bondEdge (z, 1) ↔ p 0 = z 0 ∧ p 1 = z 1 := by
  change bondEdge (p, 1) = bondEdge (z, 1) ↔ _
  rw [bondEdge_injective.eq_iff, Prod.mk.injEq, and_iff_left rfl]
  refine ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h0, h1⟩ => funext fun i => ?_⟩
  fin_cases i <;> simp [h0, h1]

/-- The parity does not change across a horizontal bond that the walk does not use. -/
theorem crossParity_sub_step_one (w : (graph 2).Walk u v) (h : bondEdge (z, 0) ∉ w.edges) :
    crossParity w (z - step 1) = crossParity w z := by
  have hz0 : (z - step 1 : Site 2) 0 = z 0 := by simp [step]
  have hz1 : (z - step 1 : Site 2) 1 = z 1 - 1 := by simp [step]
  unfold crossParity
  rw [hz0, hz1]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hne : e ≠ bondEdge (z, 0) := fun h' => h (h' ▸ he)
  have key : (∃ k ≤ z 1 - 1, e = bondEdge (![z 0, k], 0)) ↔
      ∃ k ≤ z 1, e = bondEdge (![z 0, k], 0) := by
    constructor
    · rintro ⟨k, hk, hke⟩
      exact ⟨k, by omega, hke⟩
    · rintro ⟨k, hk, hke⟩
      refine ⟨k, ?_, hke⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · omega
      · rw [site_two_eta] at hke
        exact absurd hke hne
  by_cases hP : ∃ k ≤ z 1 - 1, e = bondEdge (![z 0, k], 0)
  · simp only [hP, key.1 hP, ↓reduceIte]
  · have hQ : ¬∃ k ≤ z 1, e = bondEdge (![z 0, k], 0) := fun h' => hP (key.2 h')
    simp only [hP, hQ, ↓reduceIte]

open Classical in
/-- The indicator of one bond, summed along a walk that does not use the bond, is zero. -/
private theorem sum_ite_eq_zero {e₀ : Sym2 (Site 2)} (w : (graph 2).Walk u v)
    (h : e₀ ∉ w.edges) :
    (w.edges.map fun e => if e = e₀ then (1 : ZMod 2) else 0).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  refine ite_eq_right ?_
  rintro rfl
  exact h he

open Classical in
/-- Along the bond of `p` in the direction `i`, the two horizontal parities and the vertical bond
`(z, 1)` add up to the difference of the indicators of the sites `p` and `p + step i`. -/
private theorem crossParity_add_key (z p : Site 2) (i : Fin 2) :
    (if ∃ k ≤ z 1, s(p, p + step i) = bondEdge (![z 0 - 1, k], 0) then (1 : ZMod 2) else 0) +
      (if ∃ k ≤ z 1, s(p, p + step i) = bondEdge (![z 0, k], 0) then 1 else 0) +
      (if s(p, p + step i) = bondEdge (z, 1) then 1 else 0) =
    (if p 0 = z 0 ∧ p 1 ≤ z 1 then 1 else 0) +
      (if (p + step i : Site 2) 0 = z 0 ∧ (p + step i : Site 2) 1 ≤ z 1 then 1 else 0) := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have e0 : (p + step 0 : Site 2) 0 = p 0 + 1 := by simp [step]
    have e1 : (p + step 0 : Site 2) 1 = p 1 := by simp [step]
    simp only [exists_horiz_iff, horiz_ne_vert, e0, e1, ↓reduceIte, add_zero]
    split_ifs <;> first | decide | omega
  · have e0 : (p + step 1 : Site 2) 0 = p 0 := by simp [step]
    have e1 : (p + step 1 : Site 2) 1 = p 1 + 1 := by simp [step]
    simp only [vert_ne_horiz, vert_eq_iff, e0, e1, and_false, exists_false, ↓reduceIte,
      zero_add, add_zero]
    split_ifs <;> first | decide | omega

open Classical in
/-- Along an edge `s(a, b)` the two horizontal parities and the vertical bond `(z, 1)` add up to
the difference of the indicators of `a` and `b`. -/
private theorem crossParity_add_adj (z : Site 2) {a b : Site 2} (hab : (graph 2).Adj a b) :
    (if ∃ k ≤ z 1, s(a, b) = bondEdge (![z 0 - 1, k], 0) then (1 : ZMod 2) else 0) +
      (if ∃ k ≤ z 1, s(a, b) = bondEdge (![z 0, k], 0) then 1 else 0) +
      (if s(a, b) = bondEdge (z, 1) then 1 else 0) =
    (if a 0 = z 0 ∧ a 1 ≤ z 1 then 1 else 0) +
      (if b 0 = z 0 ∧ b 1 ≤ z 1 then 1 else 0) := by
  obtain ⟨i, rfl | rfl⟩ := graph_adj.1 hab
  · exact crossParity_add_key z a i
  · rw [Sym2.eq_swap]
    exact (crossParity_add_key z b i).trans (add_comm _ _)

/-- The parity does not change across a vertical bond that the walk does not use, unless the walk
ends in its column. -/
theorem crossParity_sub_step_zero (w : (graph 2).Walk u v) (h : bondEdge (z, 1) ∉ w.edges)
    (hu : u 0 ≠ z 0) (hv : v 0 ≠ z 0) : crossParity w (z - step 0) = crossParity w z := by
  classical
  have hz0 : (z - step 0 : Site 2) 0 = z 0 - 1 := by simp [step]
  have hz1 : (z - step 0 : Site 2) 1 = z 1 := by simp [step]
  unfold crossParity
  rw [hz0, hz1]
  have hsum := Walk.sum_map_edges
    (f := fun e => (if ∃ k ≤ z 1, e = bondEdge (![z 0 - 1, k], 0) then (1 : ZMod 2) else 0) +
      (if ∃ k ≤ z 1, e = bondEdge (![z 0, k], 0) then 1 else 0) +
      (if e = bondEdge (z, 1) then 1 else 0))
    (g := fun t => if t 0 = z 0 ∧ t 1 ≤ z 1 then 1 else 0)
    (fun _ _ hab => crossParity_add_adj z hab) w
  have hC := sum_ite_eq_zero w h
  have hu0 : (if u 0 = z 0 ∧ u 1 ≤ z 1 then (1 : ZMod 2) else 0) = 0 :=
    ite_eq_right fun h' => hu h'.1
  have hv0 : (if v 0 = z 0 ∧ v 1 ≤ z 1 then (1 : ZMod 2) else 0) = 0 :=
    ite_eq_right fun h' => hv h'.1
  simp only [List.sum_map_add, hC, hu0, hv0, add_zero] at hsum
  exact CharTwo.add_eq_zero.1 hsum

/-- The parity is zero below the walk. -/
theorem crossParity_eq_zero (w : (graph 2).Walk u v) (h : ∀ t ∈ w.support, z 1 < t 1) :
    crossParity w z = 0 := by
  classical
  unfold crossParity
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  refine ite_eq_right ?_
  rintro ⟨k, hk, rfl⟩
  have he' : s(![z 0, k], ![z 0, k] + step 0) ∈ w.edges := he
  have h1 := h _ (w.fst_mem_support_of_mem_edges he')
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  omega

/-- A walk sums an edge function modulo two to the difference of its ends, provided the function is
a gradient along the adjacent pairs of sites of the walk. -/
private theorem sum_map_edges_of_mem_support {V : Type*} {G : SimpleGraph V}
    {f : Sym2 V → ZMod 2} {g : V → ZMod 2} {x y : V} (w : G.Walk x y)
    (h : ∀ a b, G.Adj a b → a ∈ w.support → b ∈ w.support → f s(a, b) = g a + g b) :
    (w.edges.map f).sum = g x + g y := by
  induction w with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons a b c hab q ih =>
    have h' := ih fun a' b' hab' ha' hb' =>
      h a' b' hab' (List.mem_cons_of_mem _ ha') (List.mem_cons_of_mem _ hb')
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, h',
      h a b hab (by simp) (by simp [q.start_mem_support]), add_assoc, ← add_assoc (g b),
      CharTwo.add_self_eq_zero, zero_add]

/-- The parity is one above a walk that leads from the left of the cell to its right. -/
theorem crossParity_eq_one (w : (graph 2).Walk u v) (hu : u 0 ≤ z 0) (hv : z 0 < v 0)
    (h : ∀ t ∈ w.support, t 1 ≤ z 1) : crossParity w z = 1 := by
  classical
  have hfwd : ∀ p i, p ∈ w.support →
      (if ∃ k ≤ z 1, s(p, p + step i) = bondEdge (![z 0, k], 0) then (1 : ZMod 2) else 0) =
        (if p 0 ≤ z 0 then 1 else 0) + (if (p + step i : Site 2) 0 ≤ z 0 then 1 else 0) := by
    intro p i hp
    have hp1 := h p hp
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have e0 : (p + step 0 : Site 2) 0 = p 0 + 1 := by simp [step]
      simp only [exists_horiz_iff, e0]
      split_ifs <;> first | decide | omega
    · have e0 : (p + step 1 : Site 2) 0 = p 0 := by simp [step]
      have hn : ¬∃ k ≤ z 1, s(p, p + step 1) = bondEdge (![z 0, k], 0) := by
        rintro ⟨k, -, hk⟩
        exact vert_ne_horiz p _ _ hk
      rw [e0]
      simp only [hn, ↓reduceIte]
      split_ifs <;> decide
  have hgrad : ∀ a b, (graph 2).Adj a b → a ∈ w.support → b ∈ w.support →
      (if ∃ k ≤ z 1, s(a, b) = bondEdge (![z 0, k], 0) then (1 : ZMod 2) else 0) =
        (if a 0 ≤ z 0 then 1 else 0) + (if b 0 ≤ z 0 then 1 else 0) := by
    intro a b hab ha hb
    obtain ⟨i, rfl | rfl⟩ := graph_adj.1 hab
    · exact hfwd a i ha
    · rw [Sym2.eq_swap]
      exact (hfwd b i hb).trans (add_comm _ _)
  have hsum := sum_map_edges_of_mem_support w
    (f := fun e => if ∃ k ≤ z 1, e = bondEdge (![z 0, k], 0) then (1 : ZMod 2) else 0)
    (g := fun t => if t 0 ≤ z 0 then 1 else 0) hgrad
  unfold crossParity
  rw [hsum]
  simp [hu, not_le.2 hv]

/-- **A walk and a dual walk that cross.** Let `w` lead from `u` to `v`, and let the dual walk `w'`
stay in the columns between `u` and `v` and lead from below `w` to above `w`. Then `w'` uses the
dual of a bond of `w`. -/
theorem exists_bondEdge_dualBond_mem (w : (graph 2).Walk u v) (w' : (graph 2).Walk f g)
    (h : ∀ z ∈ w'.support, u 0 ≤ z 0 ∧ z 0 < v 0) (hf : ∀ t ∈ w.support, f 1 < t 1)
    (hg : ∀ t ∈ w.support, t 1 ≤ g 1) :
    ∃ e, bondEdge e ∈ w.edges ∧ bondEdge (dualBond e) ∈ w'.edges := by
  by_contra H
  have H' : ∀ e, bondEdge e ∈ w.edges → bondEdge (dualBond e) ∉ w'.edges :=
    fun e h₁ h₂ => H ⟨e, h₁, h₂⟩
  -- the parity changes by a step only across a dual bond that the walk does not use
  have hstep : ∀ (t : Site 2) (i : Fin 2), s(t, t + step i) ∈ w'.edges →
      (u 0 ≤ t 0 ∧ t 0 < v 0) →
      (u 0 ≤ (t + step i : Site 2) 0 ∧ (t + step i : Site 2) 0 < v 0) →
      crossParity w t = crossParity w (t + step i) := by
    intro t i he ht ht'
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have hb : bondEdge (dualBond (t + step 0, 1)) = s(t, t + step 0) := by
        rw [bondEdge_dualBond_one, add_sub_cancel_right]
      have hz : bondEdge (t + step 0, 1) ∉ w.edges := fun hm => H' _ hm (by rw [hb]; exact he)
      have h0 : (t + step 0 : Site 2) 0 = t 0 + 1 := by simp [step]
      have hc := crossParity_sub_step_zero w hz (by omega) (by omega)
      rwa [add_sub_cancel_right] at hc
    · have hb : bondEdge (dualBond (t + step 1, 0)) = s(t, t + step 1) := by
        rw [bondEdge_dualBond_zero, add_sub_cancel_right]
      have hz : bondEdge (t + step 1, 0) ∉ w.edges := fun hm => H' _ hm (by rw [hb]; exact he)
      have hc := crossParity_sub_step_one w hz
      rwa [add_sub_cancel_right] at hc
  -- along a walk in the strip the parity is constant
  have walk_eq : ∀ {x y : Site 2} (p : (graph 2).Walk x y),
      (∀ z ∈ p.support, u 0 ≤ z 0 ∧ z 0 < v 0) → (∀ e ∈ p.edges, e ∈ w'.edges) →
      crossParity w x = crossParity w y := by
    intro x y p
    induction p with
    | nil => intro _ _; rfl
    | @cons a b c hab q ih =>
      intro hs he
      have hq : ∀ z ∈ q.support, u 0 ≤ z 0 ∧ z 0 < v 0 := fun z hz => hs z (by simp [hz])
      have hqe : ∀ e ∈ q.edges, e ∈ w'.edges := fun e he' => he e (by simp [he'])
      have ha := hs a (by simp)
      have hb := hs b (by simp [q.start_mem_support])
      have hab' := he s(a, b) (by simp)
      obtain ⟨i, rfl | rfl⟩ := graph_adj.1 hab
      · exact (hstep a i hab' ha hb).trans (ih hq hqe)
      · rw [Sym2.eq_swap] at hab'
        exact (hstep b i hab' hb ha).symm.trans (ih hq hqe)
  have h1 := walk_eq w' h fun _ he => he
  have h0 : crossParity w f = 0 := crossParity_eq_zero w hf
  have h2 : crossParity w g = 1 :=
    crossParity_eq_one w (h g w'.end_mem_support).1 (h g w'.end_mem_support).2 hg
  rw [h0, h2] at h1
  exact absurd h1 (by decide)

/-- The lower left end of an edge of a walk that is prolonged by one step to the right lies on the
original walk. -/
private theorem mem_support_of_mem_edges_concat_step (w : (graph 2).Walk u v) {i : Fin 2}
    (h : s(z, z + step i) ∈ (w.concat (adj_add_step v 0)).edges) : z ∈ w.support := by
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact w.fst_mem_support_of_mem_edges h
  · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨h₁, h₂⟩
    · exact w.end_mem_support
    · have e₁ := congrFun h₁ 0
      have e₂ := congrFun h₂ 0
      simp only [Pi.add_apply, step_apply] at e₁ e₂
      split_ifs at e₁ e₂ <;> omega

/-- The upper right end of an edge of a walk that is prolonged by one step from below lies on the
original walk. -/
private theorem mem_support_of_mem_edges_cons_step (w : (graph 2).Walk u v)
    (hu : (graph 2).Adj (u - step 1) u) {i : Fin 2}
    (h : s(z - step i, z) ∈ (Walk.cons hu w).edges) : z ∈ w.support := by
  rw [Walk.edges_cons, List.mem_cons] at h
  rcases h with h | h
  · rcases Sym2.eq_iff.1 h with ⟨-, rfl⟩ | ⟨h₁, h₂⟩
    · exact w.start_mem_support
    · have e₁ := congrFun h₁ 1
      have e₂ := congrFun h₂ 1
      simp only [Pi.sub_apply, step_apply] at e₁ e₂
      split_ifs at e₁ e₂ <;> omega
  · exact w.snd_mem_support_of_mem_edges h

/-- **A horizontal and a vertical walk meet.** If a walk crosses `[a, b] × [c, d]` from left to
right in the strip of the heights `[c, d]`, and another one crosses it from below to above in the
strip of the columns `[a, b]`, they have a common site. -/
theorem exists_mem_inter_of_horiz_vert_walk {a b c d : ℤ} {u v u' v' : Site 2}
    (w : (graph 2).Walk u v) (hu : u 0 ≤ a) (hv : b ≤ v 0)
    (hw : ∀ z ∈ w.support, c ≤ z 1 ∧ z 1 ≤ d) (w' : (graph 2).Walk u' v') (hu' : u' 1 ≤ c)
    (hv' : d ≤ v' 1) (hw' : ∀ z ∈ w'.support, a ≤ z 0 ∧ z 0 ≤ b) :
    ∃ z ∈ w.support, z ∈ w'.support := by
  -- prolong `w` by one step to the right and `w'` by one step from below
  have hadj : (graph 2).Adj (u' - step 1) u' := by
    have h := adj_add_step (u' - step 1) 1
    rwa [sub_add_cancel] at h
  have hsupp : ∀ t ∈ (w.concat (adj_add_step v 0)).support, c ≤ t 1 ∧ t 1 ≤ d := fun t ht => by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hw t ht
    · simpa [step_apply] using hw v w.end_mem_support
  have hstrip : ∀ t ∈ (Walk.cons hadj w').support,
      u 0 ≤ t 0 ∧ t 0 < (v + step 0 : Site 2) 0 := fun t ht => by
    have h₀ : (v + step 0 : Site 2) 0 = v 0 + 1 := by simp
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have h₁ : (u' - step 1 : Site 2) 0 = u' 0 := by simp [step_apply]
      have := hw' u' w'.start_mem_support
      omega
    · have := hw' t ht
      omega
  have h₁ : (u' - step 1 : Site 2) 1 = u' 1 - 1 := by simp
  obtain ⟨⟨z, i⟩, he, he'⟩ := exists_bondEdge_dualBond_mem _ _ hstrip
    (fun t ht => by have := (hsupp t ht).1; omega)
    (fun t ht => (hsupp t ht).2.trans hv')
  refine ⟨z, mem_support_of_mem_edges_concat_step w he, ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact mem_support_of_mem_edges_cons_step w' hadj (bondEdge_dualBond_zero z ▸ he')
  · exact mem_support_of_mem_edges_cons_step w' hadj (bondEdge_dualBond_one z ▸ he')

/-- The starts of an open horizontal and an open vertical walk that cross the same rectangle are
joined. -/
theorem IsOpenWalk.conn_of_horiz_vert {ω : Bond 2 → Bool} {a b c d : ℤ} {u v u' v' : Site 2}
    {w : (graph 2).Walk u v} {w' : (graph 2).Walk u' v'} (h : IsOpenWalk ω w)
    (h' : IsOpenWalk ω w') (hu : u 0 ≤ a) (hv : b ≤ v 0)
    (hw : ∀ z ∈ w.support, c ≤ z 1 ∧ z 1 ≤ d) (hu' : u' 1 ≤ c) (hv' : d ≤ v' 1)
    (hw' : ∀ z ∈ w'.support, a ≤ z 0 ∧ z 0 ≤ b) : (network 2).conn ω u u' := by
  obtain ⟨z, hz, hz'⟩ := exists_mem_inter_of_horiz_vert_walk w hu hv hw w' hu' hv' hw'
  exact ((network 2).conn ω).trans' (h.conn_of_mem hz)
    (((network 2).conn ω).symm' (h'.conn_of_mem hz'))

end Percolation.Lattice
