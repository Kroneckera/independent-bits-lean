/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Layout
public import PosetLaws.Undecidability.CombLaw.Defs

/-!
# The residual forms of the display gate machine

The list `machineForms G L` of residual forms of a gate program `G` read through a layout `L`:
the forms `affForm d L.S a` of the user affine constraints, followed by the forms of the internal
constraints, all of slope `0`. The internal constraints are rational affine constraints on the
readings `ℓ(e) = 2^d ∑_{y ∈ E} μ(b, y)` of events `e = (b, E)` (`AffConstr.comb`):

* tag (`tagConstr τ`): `ℓ(τ, B₁₂) - 1`, for every tag pattern `τ`;
* neighbour (`nbrConstr c i j`): `ℓ(c, H_j) - ℓ(c', H_j)` for every center `c`, tag neighbour
  `c'` of `c` (flip of tag `i`) and payload position `j`;
* gate (`gateConstrs`), for every product `(a, b, c)` of the extended program on the quarter of
  a gate display with bits `X₁, X₂, X₃`: `ℓ(X₁) - ℓ_a`, `ℓ(X₂) + ℓ_a - 1`, `ℓ(X₃) - ℓ_b`,
  `ℓ(X₁X₃) + ℓ(X₂X₃) - ℓ(X₃)`, `ℓ_c - ℓ(X₁X₃)`;
* register (`regConstrs`): `9ℓ(gᵢ) - ℓ(vᵢ) - 8ℓ(x)` and `9ℓ(pᵢ) - ℓ(x)`;
* atom (`atomConstr i y`): `720 ℓ(Wᵢ, {y}) - ∑_{a ≤ 5, j ≤ 9} c(y, a, j) ℓ(M^i_{aj})`.

The main facts: only user forms have a nonzero slope (`exists_eq_affForm_of_slope_ne_zero`); on
a law of total mass one every internal constraint is within `η = resMax` of zero
(`abs_eval_le_resMax`), and the residuals all vanish when the user constraints and the internal
constraints vanish (`eval_eq_zero_of_forall`).

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset

/-! ### Linear combinations -/

/-- The affine constraint `c₀ + ∑_{i ∈ s} aᵢ w_{eᵢ} = 0`, with no parameter. -/
def AffConstr.comb {E ι : Type*} [DecidableEq E] (c₀ : ℚ) (s : Finset ι) (a : ι → ℚ)
    (e : ι → E) : AffConstr E where
  c₀ := c₀
  ct := 0
  cw x := ∑ i ∈ s, if e i = x then a i else 0

/-- The value of a linear combination. -/
theorem AffConstr.eval_comb {E ι : Type*} [Fintype E] [DecidableEq E] (c₀ : ℚ) (s : Finset ι)
    (a : ι → ℚ) (e : ι → E) (t : ℝ) (w : E → ℝ) :
    (AffConstr.comb c₀ s a e).eval t w = c₀ + ∑ i ∈ s, (a i : ℝ) * w (e i) := by
  simp only [AffConstr.eval, AffConstr.comb, Rat.cast_zero, zero_mul, add_zero]
  congr 1
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite (fun q : ℚ => (q : ℝ)), ite_mul, Finset.sum_ite_eq]

/-! ### The internal constraints -/

section Constraints

variable {V : Type*} {k d hd gd : ℕ}

/-- The tag constraint `ℓ(τ, B₁₂) - 1`. -/
def tagConstr (τ : Cube d) : AffConstr (Event d) :=
  .comb (-1) univ ![1] ![(τ, univ)]

/-- The neighbour constraint `ℓ(c, H_j) - ℓ(c', H_j)`, `c'` the flip of tag `i` of `c`. -/
def nbrConstr (c : Cube d) (i : Fin d) (j : Fin 12) : AffConstr (Event d) :=
  .comb 0 univ ![1, -1] ![(c, bitSet j), (Function.update c i (!c i), bitSet j)]

variable (G : GateProgram V k) (L : Layout V k d hd gd G.prods.length)

/-- The five gate constraints of the product `e = (a, b, c)`: `ℓ(X₁) - ℓ_a`,
`ℓ(X₂) + ℓ_a - 1`, `ℓ(X₃) - ℓ_b`, `ℓ(X₁X₃) + ℓ(X₂X₃) - ℓ(X₃)`, `ℓ_c - ℓ(X₁X₃)`. -/
def gateConstrs (e : ExtProd G.prods.length k) : List (AffConstr (Event d)) :=
  [.comb 0 univ ![1, -1] ![L.gateEv e 0, L.slotEv (extProd G e).1],
   .comb (-1) univ ![1, 1] ![L.gateEv e 1, L.slotEv (extProd G e).1],
   .comb 0 univ ![1, -1] ![L.gateEv e 2, L.slotEv (extProd G e).2.1],
   .comb 0 univ ![1, 1, -1] ![L.gateEv₃ e 0, L.gateEv₃ e 1, L.gateEv e 2],
   .comb 0 univ ![1, -1] ![L.slotEv (extProd G e).2.2, L.gateEv₃ e 0]]

open ExtSlot in
/-- The two affine constraints of register `i`: `9ℓ(gᵢ) - ℓ(vᵢ) - 8ℓ(x)` and
`9ℓ(pᵢ) - ℓ(x)`. -/
def regConstrs (i : Fin k) : List (AffConstr (Event d)) :=
  [.comb 0 univ ![9, -1, -8]
      ![L.slotEv (reg i 0), L.slotEv (user (G.reg i)), L.slotEv (user G.scale)],
   .comb 0 univ ![9, -1] ![L.slotEv (reg i 2), L.slotEv (user G.scale)]]

/-- The atom constraint `720 ℓ(Wᵢ, {y}) - ∑_{a ≤ 5, j ≤ 9} c(y, a, j) ℓ(M^i_{aj})`. -/
noncomputable def atomConstr (i : Fin k) (y : Cube 12) : AffConstr (Event d) :=
  .comb 0 univ (fun o : Option (Fin 6 × Fin 10) => o.elim 720 fun rj => -(combCoeff y rj.1 rj.2))
    fun o => o.elim (L.regCenter i, {y}) fun rj => L.slotEv (ExtSlot.mono i rj.1 rj.2)

/-- All internal constraints. -/
noncomputable def internalConstrs : List (AffConstr (Event d)) :=
  (univ : Finset (Cube d)).toList.map tagConstr ++
  (univ : Finset (Disp k hd gd × Fin d × Fin 12)).toList.map
    (fun x => nbrConstr (L.center x.1) x.2.1 x.2.2) ++
  (univ : Finset (ExtProd G.prods.length k)).toList.flatMap (gateConstrs G L) ++
  (univ : Finset (Fin k)).toList.flatMap (regConstrs G L) ++
  (univ : Finset (Fin k × Cube 12)).toList.map (fun x => atomConstr G L x.1 x.2)

/-- The residual forms of the machine: the user affine constraints read through `L.S`, then the
internal constraints read through the events. -/
noncomputable def machineForms [Fintype V] : List (ResForm (d + 12)) :=
  G.affs.map (affForm d L.S) ++ (internalConstrs G L).map (affForm d evSet)

end Constraints

/-! ### Values of the constraints -/

section Values

variable {V : Type*} {k d hd gd : ℕ} (t : ℝ) (w : Event d → ℝ)

/-- The value of the tag constraint. -/
theorem eval_tagConstr (τ : Cube d) : (tagConstr τ).eval t w = w (τ, univ) - 1 := by
  rw [tagConstr, AffConstr.eval_comb]
  simp
  ring

/-- The value of the neighbour constraint. -/
theorem eval_nbrConstr (c : Cube d) (i : Fin d) (j : Fin 12) :
    (nbrConstr c i j).eval t w =
      w (c, bitSet j) - w (Function.update c i (!c i), bitSet j) := by
  rw [nbrConstr, AffConstr.eval_comb]
  simp [Fin.sum_univ_two]
  ring

variable (G : GateProgram V k) (L : Layout V k d hd gd G.prods.length)

/-- The five gate constraints vanish or are small together: `P` holds for each value. -/
theorem forall_gateConstrs_iff (e : ExtProd G.prods.length k) (P : ℝ → Prop) :
    (∀ a ∈ gateConstrs G L e, P (a.eval t w)) ↔
      P (w (L.gateEv e 0) - w (L.slotEv (extProd G e).1)) ∧
      P (w (L.gateEv e 1) + w (L.slotEv (extProd G e).1) - 1) ∧
      P (w (L.gateEv e 2) - w (L.slotEv (extProd G e).2.1)) ∧
      P (w (L.gateEv₃ e 0) + w (L.gateEv₃ e 1) - w (L.gateEv e 2)) ∧
      P (w (L.slotEv (extProd G e).2.2) - w (L.gateEv₃ e 0)) := by
  simp only [gateConstrs, List.mem_cons, forall_eq_or_imp, forall_eq,
    List.mem_nil_iff, or_false]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  all_goals
    apply Iff.of_eq
    congr 1
    simp [AffConstr.eval_comb, Fin.sum_univ_two, Fin.sum_univ_three]
    ring

open ExtSlot in
/-- The two register constraints. -/
theorem forall_regConstrs_iff (i : Fin k) (P : ℝ → Prop) :
    (∀ a ∈ regConstrs G L i, P (a.eval t w)) ↔
      P (9 * w (L.slotEv (reg i 0)) - w (L.slotEv (user (G.reg i))) -
          8 * w (L.slotEv (user G.scale))) ∧
      P (9 * w (L.slotEv (reg i 2)) - w (L.slotEv (user G.scale))) := by
  simp only [regConstrs, List.mem_cons, forall_eq_or_imp, forall_eq,
    List.mem_nil_iff, or_false]
  refine and_congr ?_ ?_
  all_goals
    apply Iff.of_eq
    congr 1
    simp [AffConstr.eval_comb, Fin.sum_univ_two, Fin.sum_univ_three]
    ring

/-- The value of the atom constraint. -/
theorem eval_atomConstr (i : Fin k) (y : Cube 12) :
    (atomConstr G L i y).eval t w = 720 * w (L.regCenter i, {y}) -
      ∑ a ∈ range 6, ∑ j ∈ range 10,
        (combCoeff y a j : ℝ) * w (L.slotEv (ExtSlot.mono i a j)) := by
  rw [atomConstr, AffConstr.eval_comb, Fintype.sum_option]
  simp only [Option.elim]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_range, sub_eq_add_neg]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, zero_add]

end Values

/-! ### Membership and the largest residual -/

section Machine

variable {V : Type*} {k d hd gd : ℕ} (G : GateProgram V k)
  (L : Layout V k d hd gd G.prods.length)

/-- Every internal constraint has slope `0`. -/
theorem ct_eq_zero_of_mem_internalConstrs {a : AffConstr (Event d)}
    (ha : a ∈ internalConstrs G L) : a.ct = 0 := by
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and] at ha
  rcases ha with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨e, he⟩) | ⟨i, he⟩) | ⟨_, rfl⟩)
  · rfl
  · rfl
  · simp only [gateConstrs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [regConstrs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · rfl

/-- Induction over the internal constraints. -/
theorem forall_mem_internalConstrs {P : AffConstr (Event d) → Prop} (htag : ∀ τ, P (tagConstr τ))
    (hnbr : ∀ D i j, P (nbrConstr (L.center D) i j)) (hgate : ∀ e, ∀ a ∈ gateConstrs G L e, P a)
    (hreg : ∀ i, ∀ a ∈ regConstrs G L i, P a) (hatom : ∀ i y, P (atomConstr G L i y)) :
    ∀ a ∈ internalConstrs G L, P a := by
  intro a ha
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and] at ha
  rcases ha with ((((⟨τ, rfl⟩ | ⟨x, rfl⟩) | ⟨e, he⟩) | ⟨i, he⟩) | ⟨x, rfl⟩)
  · exact htag τ
  · exact hnbr x.1 x.2.1 x.2.2
  · exact hgate e a he
  · exact hreg i a he
  · exact hatom x.1 x.2

/-- The tag constraints are internal constraints. -/
theorem tagConstr_mem (τ : Cube d) : tagConstr τ ∈ internalConstrs G L := by
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨τ, rfl⟩)))

/-- The neighbour constraints at the display centers are internal constraints. -/
theorem nbrConstr_mem (D : Disp k hd gd) (i : Fin d) (j : Fin 12) :
    nbrConstr (L.center D) i j ∈ internalConstrs G L := by
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(D, i, j), rfl⟩)))

/-- The gate constraints are internal constraints. -/
theorem gateConstrs_subset (e : ExtProd G.prods.length k) :
    ∀ a ∈ gateConstrs G L e, a ∈ internalConstrs G L := by
  intro a ha
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨e, ha⟩))

/-- The register constraints are internal constraints. -/
theorem regConstrs_subset (i : Fin k) : ∀ a ∈ regConstrs G L i, a ∈ internalConstrs G L := by
  intro a ha
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, ha⟩)

/-- The atom constraints are internal constraints. -/
theorem atomConstr_mem (i : Fin k) (y : Cube 12) : atomConstr G L i y ∈ internalConstrs G L := by
  simp only [internalConstrs, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨(i, y), rfl⟩

/-- The forms of the user affine constraints are residual forms of the machine. -/
theorem affForm_mem_machineForms [Fintype V] {a : AffConstr V} (ha : a ∈ G.affs) :
    affForm d L.S a ∈ machineForms G L := by
  simp only [machineForms, List.mem_append, List.mem_map]
  exact Or.inl ⟨a, ha, rfl⟩

/-- Only the forms of user affine constraints have a nonzero slope. -/
theorem exists_eq_affForm_of_slope_ne_zero [Fintype V] {ρ : ResForm (d + 12)}
    (hρ : ρ ∈ machineForms G L) (hs : ρ.slope ≠ 0) : ∃ a ∈ G.affs, ρ = affForm d L.S a := by
  simp only [machineForms, List.mem_append, List.mem_map] at hρ
  rcases hρ with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨a, ha, rfl⟩
  · exact absurd (ct_eq_zero_of_mem_internalConstrs G L hc) hs

/-- On a law of total mass one, every internal constraint, evaluated at the readings of the
events, is at most the largest residual. -/
theorem abs_eval_le_resMax [Fintype V] {a : AffConstr (Event d)} (ha : a ∈ internalConstrs G L)
    (t : ℝ) {μ : Cube (d + 12) → ℝ} (hμ : ∑ y, μ y = 1) :
    |a.eval t (fun e => reading d (evSet e) μ)| ≤ resMax (machineForms G L) t μ := by
  have hρ : affForm d evSet a ∈ machineForms G L := by
    simp only [machineForms, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩
  have h1 := abs_le_resMax hρ t μ
  rwa [ResForm.eval_affForm d evSet a t hμ] at h1

/-- On a law of total mass one, every residual vanishes when the user affine constraints and
the internal constraints vanish at the readings. -/
theorem eval_eq_zero_of_forall [Fintype V] (t : ℝ) {μ : Cube (d + 12) → ℝ} (hμ : ∑ y, μ y = 1)
    (huser : ∀ a ∈ G.affs, a.eval t (fun v => reading d (L.S v) μ) = 0)
    (hint : ∀ a ∈ internalConstrs G L, a.eval t (fun e => reading d (evSet e) μ) = 0) :
    ∀ ρ ∈ machineForms G L, ρ.eval t μ = 0 := by
  intro ρ hρ
  simp only [machineForms, List.mem_append, List.mem_map] at hρ
  rcases hρ with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
  · rw [ResForm.eval_affForm d L.S a t hμ]
    exact huser a ha
  · rw [ResForm.eval_affForm d evSet c t hμ]
    exact hint c hc

end Machine

end PosetLaws.Undecidability.GateMachine
