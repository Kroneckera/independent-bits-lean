/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.State

/-!
# The open and incident labels of a component

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Set of open hyperedges belonging to the `(eqv ⊔ G.conn ω)`-component of `e₀`. -/
noncomputable def edgeCompOpen (G : Network V E) (eqv : Setoid V) (ω : E → Bool) (e₀ : E) :
    Finset E := by
  classical
  exact univ.filter fun e => ω e = true ∧
    ∃ u ∈ G.members e₀, ∃ v ∈ G.members e, (eqv ⊔ G.conn ω) u v

/-- Set of all hyperedges (open or closed) incident to the `(eqv ⊔ G.conn ω)`-component of `e₀`. -/
noncomputable def edgeCompInc (G : Network V E) (eqv : Setoid V) (ω : E → Bool) (e₀ : E) :
    Finset E := by
  classical
  exact univ.filter fun e => ∃ u ∈ G.members e₀, ∃ v ∈ G.members e, (eqv ⊔ G.conn ω) u v

/-- Atom mass `y_k` of atom `k`'s full connected component in `eqv ⊔ G.conn (occupied π)`. -/
noncomputable def edgeCompMass (G : Network V E) (eqv : Setoid V) {m : ℕ}
    (π : Fin m → E) (k : Fin m) : ℕ := by
  classical
  exact #{k' : Fin m | π k' ∈ edgeCompOpen G eqv (occupied π) (π k)}

/-- Total rate `B_k` of all hyperedges incident to atom `k`'s full connected component. -/
noncomputable def edgeCompRate (G : Network V E) (eqv : Setoid V) (r : E → ℝ) {m : ℕ}
    (π : Fin m → E) (k : Fin m) : ℝ :=
  ∑ e ∈ edgeCompInc G eqv (occupied π) (π k), r e

/-- Component-scan likelihood `Λ_t = exp (t * B_k) * (1 - t)^{y_k}` for atom `k`'s full
component. -/
noncomputable def edgeCompLikelihood (G : Network V E) (eqv : Setoid V) (r : E → ℝ) {m : ℕ}
    (π : Fin m → E) (k : Fin m) (t : ℝ) : ℝ :=
  Real.exp (t * edgeCompRate G eqv r π k) * (1 - t) ^ edgeCompMass G eqv π k

/-- Whether the open-edge component `S : Finset E` contains either terminal `a` or `b`. -/
def edgeCompHasTerm (G : Network V E) (eqv : Setoid V) (a b : V) (S : Finset E) : Prop :=
  ∃ e ∈ S, ∃ u ∈ G.members e,
    (eqv ⊔ G.conn (fun f => by classical exact decide (f ∈ S))) u a ∨
    (eqv ⊔ G.conn (fun f => by classical exact decide (f ∈ S))) u b

variable (G : Network V E) (eqv : Setoid V)

omit [DecidableEq E] in
/-- Incidence with the component is witnessed by a pair of ports. -/
theorem mem_edgeCompInc (ω : E → Bool) (e f : E) :
    f ∈ edgeCompInc G eqv ω e ↔
      ∃ u ∈ G.members e, ∃ v ∈ G.members f, (eqv ⊔ G.conn ω) u v := by
  simp only [edgeCompInc, mem_filter, mem_univ, true_and]

omit [DecidableEq E] in
/-- The open portion of a scan consists of the occupied incident edges. -/
theorem mem_edgeCompOpen (ω : E → Bool) (e f : E) :
    f ∈ edgeCompOpen G eqv ω e ↔ ω f = true ∧
      ∃ u ∈ G.members e, ∃ v ∈ G.members f, (eqv ⊔ G.conn ω) u v := by
  simp only [edgeCompOpen, mem_filter, mem_univ, true_and]

omit [DecidableEq E] in
/-- Opening edges can only enlarge the set of incident labels. -/
theorem edgeCompInc_mono {ω η : E → Bool} (h : ω ≤ η) (e : E) :
    edgeCompInc G eqv ω e ⊆ edgeCompInc G eqv η e := by
  intro f hf
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_edgeCompInc G eqv ω e f).mp hf
  exact (mem_edgeCompInc G eqv η e f).mpr ⟨u, hu, v, hv, sup_le_sup_left (G.conn_mono h) _ huv⟩

omit [DecidableEq E] in
/-- A path can be followed in a second configuration if every open edge incident to the
second cluster is still open there. This formulation allows arbitrary initial contractions. -/
theorem rel_of_inc_open {ω η : E → Bool} {e : E}
    (h : ∀ f ∈ edgeCompInc G eqv η e, ω f = true → η f = true) {x y : V}
    (hx : x ∈ G.members e) (hxy : (eqv ⊔ G.conn ω) x y) : (eqv ⊔ G.conn η) x y := by
  let R := eqv ⊔ G.conn η
  have step : ∀ f, ω f = true → ∀ u ∈ G.members f, ∀ v ∈ G.members f, R x u → R x v := by
    intro f hf u hu v hv hxu
    have hf' := h f ((mem_edgeCompInc G eqv η e f).mpr ⟨x, hx, u, hu, hxu⟩) hf
    exact R.trans' hxu ((le_sup_right : G.conn η ≤ R) (Network.conn_of_mem_members hf' hu hv))
  have cut : eqv ⊔ G.conn ω ≤ Setoid.ker (R x) := by
    refine sup_le (fun u v huv => propext ?_) (Setoid.eqvGen_le ?_)
    · have h' := (le_sup_left : eqv ≤ R) huv
      exact ⟨fun h => R.trans' h h', fun h => R.trans' h (R.symm' h')⟩
    · rintro u v ⟨f, hf, hu, hv⟩
      exact propext ⟨step f hf u hu v hv, step f hf v hv u hu⟩
  exact Eq.mp (cut hxy : R x x = R x y) (R.refl' x)

omit [DecidableEq E] in
/-- If two configurations agree on all labels inspected in one of them, they give the
same scan in both. No assumption is made on rates or on the uninspected labels. -/
theorem edgeCompInc_congr {ω η : E → Bool} {e : E} (hle : η ≤ ω)
    (h : ∀ f ∈ edgeCompInc G eqv η e, ω f = η f) :
    edgeCompInc G eqv ω e = edgeCompInc G eqv η e := by
  refine Subset.antisymm (fun f hf => ?_) (edgeCompInc_mono G eqv hle e)
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_edgeCompInc G eqv ω e f).mp hf
  exact (mem_edgeCompInc G eqv η e f).mpr
    ⟨u, hu, v, hv, rel_of_inc_open G eqv (fun g hg => (h g hg) ▸ id) hu huv⟩

/-- Restricting to the open labels of a component preserves its terminal test. -/
theorem edgeCompHasTerm_iff {ω : E → Bool} {e : E} (a b : V) (he : ω e = true)
    {x : V} (hx : x ∈ G.members e) :
    edgeCompHasTerm G eqv a b (edgeCompOpen G eqv ω e) ↔
      (eqv ⊔ G.conn ω) x a ∨ (eqv ⊔ G.conn ω) x b := by
  classical
  let η : E → Bool := fun f => decide (f ∈ edgeCompOpen G eqv ω e)
  have hle : η ≤ ω := fun f => Bool.le_iff_imp.mpr fun hf =>
    ((mem_edgeCompOpen G eqv ω e f).mp (of_decide_eq_true hf)).1
  let R := eqv ⊔ G.conn ω
  have mono : eqv ⊔ G.conn η ≤ R := sup_le_sup_left (G.conn_mono hle) _
  constructor
  · rintro ⟨f, hf, u, hu, ht⟩
    obtain ⟨hf', y, hy, z, hz, hyz⟩ := (mem_edgeCompOpen G eqv ω e f).mp hf
    have hxu : R x u := R.trans'
      ((le_sup_right : G.conn ω ≤ R) (Network.conn_of_mem_members he hx hy))
      (R.trans' hyz ((le_sup_right : G.conn ω ≤ R) (Network.conn_of_mem_members hf' hz hu)))
    exact ht.imp (fun h => R.trans' hxu (mono h)) (fun h => R.trans' hxu (mono h))
  · have h : ∀ f ∈ edgeCompInc G eqv η e, ω f = true → η f = true := by
      intro f hf ho
      exact decide_eq_true ((mem_edgeCompOpen G eqv ω e f).mpr
        ⟨ho, (mem_edgeCompInc G eqv ω e f).mp (edgeCompInc_mono G eqv hle e hf)⟩)
    intro ht
    exact ⟨e, (mem_edgeCompOpen G eqv ω e e).mpr ⟨he, x, hx, x, hx, R.refl' _⟩, x, hx,
      ht.imp (rel_of_inc_open G eqv h hx) (rel_of_inc_open G eqv h hx)⟩

variable {m : ℕ}

omit [Fintype E] in
/-- Every label used by an atom is occupied. -/
@[simp] theorem occupied_at_atom (π : Fin m → E) (k : Fin m) : occupied π (π k) = true :=
  decide_eq_true ⟨k, rfl⟩

/-- The scan mass counts all atoms of the incident labels, with multiplicity. -/
theorem edgeCompMass_eq_card (π : Fin m → E) (k : Fin m) :
    edgeCompMass G eqv π k = #{j | π j ∈ edgeCompInc G eqv (occupied π) (π k)} := by
  unfold edgeCompMass
  congr 1
  ext j
  simp only [mem_filter, mem_edgeCompOpen, occupied_at_atom, true_and, mem_edgeCompInc]

/-- An atom on a nonempty edge is counted in its own scan. -/
theorem one_le_edgeCompMass (π : Fin m → E) (k : Fin m) (hk : (G.members (π k)).Nonempty) :
    1 ≤ edgeCompMass G eqv π k := by
  obtain ⟨x, hx⟩ := hk
  rw [edgeCompMass_eq_card]
  exact card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, (mem_edgeCompInc G eqv _ _ _).mpr
    ⟨x, hx, x, hx, Setoid.refl' _ _⟩⟩⟩

/-- Incident rate is nonnegative. -/
theorem edgeCompRate_nonneg {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Fin m → E) (k : Fin m) :
    0 ≤ edgeCompRate G eqv r π k := sum_nonneg fun e _ => hr e

/-- Each label contributes its rate at most once. -/
theorem edgeCompRate_le_sum {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Fin m → E) (k : Fin m) :
    edgeCompRate G eqv r π k ≤ ∑ e, r e := sum_le_univ_sum_of_nonneg hr

/-- The likelihood is nonnegative up to complete thinning. -/
theorem edgeCompLikelihood_nonneg {r : E → ℝ} (π : Fin m → E) (k : Fin m) {t : ℝ}
    (ht1 : t ≤ 1) : 0 ≤ edgeCompLikelihood G eqv r π k t :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr ht1) _)

/-- Uniform upper bound on the component likelihood. -/
theorem edgeCompLikelihood_le_exp {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (π : Fin m → E) (k : Fin m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    edgeCompLikelihood G eqv r π k t ≤ Real.exp (t * ∑ e, r e) :=
  (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (sub_nonneg.mpr ht1) (sub_le_self _ ht0))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (edgeCompRate_le_sum G eqv hr π k) ht0))

end Percolation.Influence.HyperedgeClock
