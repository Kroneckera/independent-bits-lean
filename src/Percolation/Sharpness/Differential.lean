/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LowerBias
public import BernoulliCube.Russo
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Percolation.Sharpness.Exploration

/-!
# The differential inequality of Duminil-Copin and Tassion

Outline: `GUIDE.md` §12.4.

Let `Λ` be a finite set of vertices of a network with finitely many hyperedges, and `o ∈ Λ`. The
*exit event* `Network.hitEvent G Λᶜ o` says that `o` is joined to a point outside `Λ`. For a set
`S ∋ o` and a hyperedge `e` that leaves `S`, the event `Network.boundaryEvent G S o e` says that
`e` has an end in `S` that is joined to `o` inside `S`; it does not depend on the state of `e`.

If `S ⊆ Λ` is the set of the points of `Λ` that are *not* joined to the outside of `Λ`, and `o ∈ S`,
then every hyperedge in a boundary event of `S` is pivotal for the exit event. The set `S` is
decided by the hyperedges that are not contained in `S`, and the boundary events by the others. This
gives

`c (1 - P_p(exit)) ≤ ∑ₑ (1 - pₑ) Iₑ`, if `∑ₑ P_p(boundaryEvent S o e) ≥ c` for all `S`

(`Network.mul_one_sub_le_sum_influence_hitEvent`). Integration over a common bias from `p` to
`q` gives the lower bound `(q - p) / (q (1 - p))` for the probability of the exit event at `q`
(`Network.div_le_bernProb_hitEvent`).

Source: H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for
Bernoulli percolation on `ℤ^d`*, 2016.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### The boundary events -/

/-- The event that the hyperedge `e` leaves `S` from a point that is joined to `o` inside `S`. The
state of `e` does not matter. -/
def boundaryEvent (S : Set V) (o : V) (e : E) : Set (E → Bool) :=
  {ω | ¬(G.members e : Set V) ⊆ S ∧ ∃ x ∈ G.members e, x ∈ S ∧ G.conn (G.inside S ω) o x}

variable {G} in
/-- Unfolding of `Network.boundaryEvent`. -/
theorem mem_boundaryEvent {S : Set V} {o : V} {e : E} {ω : E → Bool} :
    ω ∈ G.boundaryEvent S o e ↔ ¬(G.members e : Set V) ⊆ S ∧
      ∃ x ∈ G.members e, x ∈ S ∧ G.conn (G.inside S ω) o x :=
  Iff.rfl

/-- The boundary events are increasing. -/
theorem isUpperSet_boundaryEvent (S : Set V) (o : V) (e : E) :
    IsUpperSet (G.boundaryEvent S o e) := fun _ _ h ⟨he, x, hx, hxS, hω⟩ =>
  ⟨he, x, hx, hxS, G.isUpperSet_setOf_conn_inside S o x h hω⟩

/-- The boundary events of `S` read only the hyperedges contained in `S`. -/
theorem dependsOn_boundaryEvent (S : Set V) (o : V) (e : E) :
    DependsOn (· ∈ G.boundaryEvent S o e) {e | (G.members e : Set V) ⊆ S} := fun _ _ h =>
  congrArg (fun η => ¬(G.members e : Set V) ⊆ S ∧ ∃ x ∈ G.members e, x ∈ S ∧ G.conn η o x)
    (G.dependsOn_inside S h)

/-! ### The points that do not reach the outside -/

open Classical in
/-- The points of `Λ` that are not joined to a point outside `Λ`. -/
private noncomputable def enclosed (Λ : Finset V) (ω : E → Bool) : Finset V :=
  {x ∈ Λ | ω ∉ G.hitEvent (Λ : Set V)ᶜ x}

variable {G} in
private theorem mem_enclosed {Λ : Finset V} {ω : E → Bool} {x : V} :
    x ∈ G.enclosed Λ ω ↔ x ∈ Λ ∧ ω ∉ G.hitEvent (Λ : Set V)ᶜ x := by
  simp only [enclosed, mem_filter]

/-- Whether the set of the enclosed points is `S` is decided by the hyperedges that are not
contained in `S`. -/
private theorem dependsOn_enclosed_eq (Λ S : Finset V) :
    DependsOn (fun ω : E → Bool => G.enclosed Λ ω = S) {e | (G.members e : Set V) ⊆ S}ᶜ := by
  have key : ∀ ω ω' : E → Bool, (∀ e ∈ {e | (G.members e : Set V) ⊆ S}ᶜ, ω e = ω' e) →
      G.enclosed Λ ω = S → G.enclosed Λ ω' = S := by
    rintro ω ω' h rfl
    -- a point joined to the outside, or outside, is not enclosed
    have hout : ∀ {x y}, G.conn ω x y → y ∉ G.enclosed Λ ω → x ∉ G.enclosed Λ ω :=
      fun {x y} hxy hy hx => (mem_enclosed.1 hx).2 <| mem_hitEvent_of_conn hxy <| by
        by_contra! hy'
        exact hy (mem_enclosed.2 ⟨by simpa using hy'.1, hy'.2⟩)
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨hxΛ, hx⟩ := mem_enclosed.1 hx
      by_contra hxS
      have : ω ∈ G.hitEvent (Λ : Set V)ᶜ x := by
        by_contra h'
        exact hxS (mem_enclosed.2 ⟨hxΛ, h'⟩)
      obtain ⟨y, hy, hxy⟩ := this
      refine hx ⟨y, hy, conn_of_forall_mem hxy fun e he a ha hxa => ?_⟩
      rw [← h e fun heS => ?_, he]
      exact hout ((G.conn ω).symm' hxa) hxS (heS ha)
    · refine mem_enclosed.2 ⟨(mem_enclosed.1 hx).1, fun ⟨y, hy, hxy⟩ => ?_⟩
      refine hy (mem_enclosed.1 (mem_of_conn (W := G.enclosed Λ ω) ?_ hxy hx)).1
      intro e he a ha haS b hb
      by_contra hbS
      have he' := (h e fun heS => hbS (heS hb)).trans he
      exact hout (conn_of_mem_members he' ha hb) hbS haS
  exact fun ω ω' h => propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩

variable {G} in
/-- If the set of the enclosed points is `S ∋ o`, then a hyperedge in a boundary event of `S` is
closed and pivotal for the exit event of `o`. -/
private theorem update_mem_hitEvent [DecidableEq E] {Λ : Finset V} {ω : E → Bool} {o : V} {e : E}
    (h : ω ∈ G.boundaryEvent (G.enclosed Λ ω) o e) :
    Function.update ω e true ∈ G.hitEvent (Λ : Set V)ᶜ o := by
  obtain ⟨he, x, hx, -, hox⟩ := h
  obtain ⟨b, hb, hbS⟩ := Set.not_subset.1 he
  have hle : ω ≤ Function.update ω e true := le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩
  have hob : G.conn (Function.update ω e true) o b := (G.conn _).trans'
    (G.conn_mono ((G.inside_le _ ω).trans hle) hox)
    (conn_of_mem_members (Function.update_self ..) hx (mem_coe.1 hb))
  refine mem_hitEvent_of_conn hob ?_
  by_contra! hb'
  exact hbS (mem_coe.2 (mem_enclosed.2 ⟨by simpa using hb'.1,
    fun hω => hb'.2 (G.isUpperSet_hitEvent _ _ hle hω)⟩))

/-! ### The differential inequality -/

variable [Fintype E] [DecidableEq E]

/-- **The inequality of Duminil-Copin and Tassion.** If for every `S ⊆ Λ` that contains `o` the mean
number of the hyperedges that leave `S` from the cluster of `o` inside `S` is at least `c`, then the
influences on the exit event from `Λ`, weighted by `1 - pₑ`, sum to at least `c` times the
probability that `o` is not joined to the outside of `Λ`. -/
theorem mul_one_sub_le_sum_influence_hitEvent {p : E → ℝ} (hp : IsBias p) {Λ : Finset V} {o : V}
    (ho : o ∈ Λ) {c : ℝ}
    (hc : ∀ S ⊆ Λ, o ∈ S → c ≤ ∑ e, bernProb p (G.boundaryEvent S o e)) :
    c * (1 - bernProb p (G.hitEvent (Λ : Set V)ᶜ o)) ≤
      ∑ e, (1 - p e) * influence p ((G.hitEvent (Λ : Set V)ᶜ o).indicator 1) e := by
  classical
  set A := G.hitEvent (Λ : Set V)ᶜ o with hA
  let 𝒮 : Finset (Finset V) := {S ∈ Λ.powerset | o ∈ S}
  let B : Finset V → Set (E → Bool) := fun S => {ω | G.enclosed Λ ω = S}
  have hB : ∀ (s : Finset (Finset V)) (D : Finset V → Set (E → Bool)),
      bernProb p (⋃ S ∈ s, B S ∩ D S) = ∑ S ∈ s, bernProb p (B S ∩ D S) := fun s D => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert S s hS ih =>
      rw [set_biUnion_insert, sum_insert hS, bernProb_union_disjoint, ih]
      refine Set.disjoint_iUnion₂_right.2 fun T hT => Set.disjoint_left.2 fun ω h h' => hS ?_
      exact (h.1.symm.trans h'.1 : S = T) ▸ hT
  have hcompl : 1 - bernProb p A = ∑ S ∈ 𝒮, bernProb p (B S) := by
    have h := hB 𝒮 fun _ => Set.univ
    simp only [Set.inter_univ] at h
    rw [← bernProb_compl, ← h]
    congr 1
    ext ω
    simp only [𝒮, B, hA, Set.mem_compl_iff, Set.mem_iUnion, mem_filter, mem_powerset,
      Set.mem_ofPred_eq, exists_prop, exists_eq_right', mem_enclosed]
    exact ⟨fun h => ⟨fun x hx => (mem_enclosed.1 hx).1, ho, h⟩, fun h => h.2.2⟩
  have hind : ∀ S e, bernProb p (B S ∩ G.boundaryEvent S o e) =
      bernProb p (B S) * bernProb p (G.boundaryEvent S o e) := fun S e => by
    have h1 : DependsOn ((B S).indicator (1 : (E → Bool) → ℝ))
        {e | (G.members e : Set V) ⊆ S}ᶜ := fun ω ω' h => by
      have := G.dependsOn_enclosed_eq Λ S h
      simp only [B, Set.indicator_apply, Set.mem_ofPred_eq, this, Pi.one_apply]
    have h2 : DependsOn ((G.boundaryEvent S o e).indicator (1 : (E → Bool) → ℝ))
        {e | (G.members e : Set V) ⊆ S} := fun ω ω' h => by
      have := G.dependsOn_boundaryEvent S o e h
      simp only [Set.indicator_apply, this, Pi.one_apply]
    rw [← bernExp_indicator_mul_indicator]
    exact bernExp_mul_of_dependsOn p disjoint_compl_left h1 h2
  calc c * (1 - bernProb p A) = ∑ S ∈ 𝒮, bernProb p (B S) * c := by
        rw [hcompl, mul_sum]
        exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ S ∈ 𝒮, bernProb p (B S) * ∑ e, bernProb p (G.boundaryEvent S o e) := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (bernProb_nonneg hp _)
        obtain ⟨h1, h2⟩ := mem_filter.1 hS
        exact hc S (mem_powerset.1 h1) h2
    _ = ∑ e, ∑ S ∈ 𝒮, bernProb p (B S ∩ G.boundaryEvent S o e) := by
        simp only [mul_sum, hind]
        exact sum_comm
    _ ≤ ∑ e, (1 - p e) * influence p (A.indicator 1) e := sum_le_sum fun e _ => by
        rw [one_sub_mul_influence_indicator p (G.isUpperSet_hitEvent _ o), ← hB]
        refine bernProb_mono hp (Set.iUnion₂_subset fun S hS ω hω => ?_)
        obtain ⟨rfl, hω⟩ := hω
        exact ⟨(mem_enclosed.1 (mem_filter.1 hS).2).2, update_mem_hitEvent hω⟩

/-- **The mean-field lower bound in a finite volume.** Suppose that at the bias `p`, for every
`S ⊆ Λ` that contains `o`, the mean number of the open hyperedges that leave `S` from the cluster of
`o` inside `S` is at least one. Then at every bias `q ∈ [p, 1]` the point `o` is joined to the
outside of `Λ` with probability at least `(q - p) / (q (1 - p))`. -/
theorem div_le_bernProb_hitEvent {Λ : Finset V} {o : V} (ho : o ∈ Λ) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) (h : ∀ S ⊆ Λ, o ∈ S →
      1 ≤ p * ∑ e, bernProb (fun _ => p) (G.boundaryEvent S o e)) :
    (q - p) / (q * (1 - p)) ≤ bernProb (fun _ => q) (G.hitEvent (Λ : Set V)ᶜ o) := by
  replace hp : 0 < p := hp.lt_of_ne fun h0 => by
    have := h Λ subset_rfl ho
    rw [← h0, zero_mul] at this
    exact absurd this (by norm_num)
  set A := G.hitEvent (Λ : Set V)ᶜ o
  let f : ℝ → ℝ := fun t => bernProb (fun _ => t) A
  let D : ℝ → ℝ := fun t => ∑ e, influence (fun _ => t) (A.indicator 1) e
  have hbias : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → IsBias fun _ : E => t := fun h0 h1 _ => ⟨h0, h1⟩
  have hf : ∀ t, HasDerivAt f (D t) t := hasDerivAt_bernExp_const _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  -- the differential inequality `1 - f ≤ t (1 - t) f'`
  have hD : ∀ t, p ≤ t → t < 1 → 1 - f t ≤ t * ((1 - t) * D t) := fun t hpt ht => by
    have ht0 : 0 < t := hp.trans_le hpt
    have := G.mul_one_sub_le_sum_influence_hitEvent (hbias ht0.le ht.le) ho (c := t⁻¹)
      fun S hS hoS => by
        rw [inv_le_iff_one_le_mul₀' ht0]
        refine (h S hS hoS).trans (mul_le_mul hpt (sum_le_sum fun e _ => ?_)
          (sum_nonneg fun e _ => bernProb_nonneg (hbias hp.le (hpt.trans ht.le)) _) ht0.le)
        exact bernProb_mono_bias (hbias hp.le (hpt.trans ht.le)) (hbias ht0.le ht.le)
          (fun _ => hpt) (G.isUpperSet_boundaryEvent _ o e)
    rwa [← mul_sum, inv_mul_le_iff₀ ht0] at this
  -- hence `(1 - f) t / (1 - t)` decreases
  have key : ∀ r ∈ Set.Ioo p 1, r - p ≤ f r * (r * (1 - p)) := fun r hr => by
    have hk : ∀ t ∈ Set.Icc p r, HasDerivAt (fun t => (1 - f t) * (t / (1 - t)))
        (-D t * (t / (1 - t)) + (1 - f t) * ((1 * (1 - t) - t * -1) / (1 - t) ^ 2)) t :=
      fun t ht => ((hf t).const_sub 1).mul ((hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1)
        (sub_pos.2 (ht.2.trans_lt hr.2)).ne')
    have hanti : AntitoneOn (fun t => (1 - f t) * (t / (1 - t))) (Set.Icc p r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p r)
        (fun t ht => (hk t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hk t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      replace ht := interior_subset ht
      have h1 : 0 < 1 - t := sub_pos.2 (ht.2.trans_lt hr.2)
      rw [(hk t ht).deriv]
      have h2 : -D t * (t / (1 - t)) + (1 - f t) * ((1 * (1 - t) - t * -1) / (1 - t) ^ 2) =
          (1 - f t - t * ((1 - t) * D t)) / (1 - t) ^ 2 := by
        field_simp
        ring
      rw [h2]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hD t ht.1 (sub_pos.1 h1))) (sq_nonneg _)
    have h3 := hanti ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le
    have hp1 : 0 < 1 - p := sub_pos.2 (hr.1.trans hr.2)
    have hr1 : 0 < 1 - r := sub_pos.2 hr.2
    have h4 : (1 - f r) * (r / (1 - r)) ≤ p / (1 - p) := h3.trans
      (mul_le_of_le_one_left (div_nonneg hp.le hp1.le)
        (sub_le_self 1 (bernProb_nonneg (hbias hp.le (hr.1.trans hr.2).le) A)))
    rw [← mul_div_assoc, div_le_div_iff₀ hr1 hp1] at h4
    linarith
  rcases hpq.eq_or_lt with rfl | hlt
  · simpa using bernProb_nonneg (hbias hp.le hq) A
  have hp1 : 0 < 1 - p := sub_pos.2 (hlt.trans_le hq)
  rw [div_le_iff₀ (mul_pos (hp.trans hlt) hp1)]
  have hclosed : IsClosed {r : ℝ | r - p ≤ f r * (r * (1 - p))} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Set.Ioo p 1 ⊆ {r : ℝ | r - p ≤ f r * (r * (1 - p))} := key
  have hmem : q ∈ closure (Set.Ioo p 1) := by
    rw [closure_Ioo (hlt.trans_le hq).ne]
    exact ⟨hpq, hq⟩
  exact closure_minimal hsub hclosed hmem

end Percolation.Network
