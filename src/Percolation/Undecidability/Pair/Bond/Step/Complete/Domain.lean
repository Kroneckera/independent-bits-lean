/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Complete.Exact
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Converse

/-!
# Strict side denominators

Any one kept label can be isolated while joining all the others: make the other old labels
one block and open the collapsed arms not incident to that label. Each remaining centre has
an available arm. The resulting atom witnesses strict positivity in both orientations of
the two-anchor comparison. See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

variable {A B : Type*} [Finite A] [Finite B]

/-- A point outside a mapped alphabet cannot reach a different point. -/
theorem connProb_lawMap_of_notMem_range (f : A → B) (μ : Setoid A → ℝ) {i j : B}
    (hi : i ∉ Set.range f) (hne : i ≠ j) : connProb (lawMap f μ) i j = 0 := by
  rw [connProb_def, lawProb_lawMap]
  refine Eq.trans (congrArg (lawProb μ) (Set.eq_empty_of_forall_notMem ?_)) (lawProb_empty _)
  exact fun σ h => hne ((Setoid.map_rel_iff_eq_of_notMem_range σ hi).mp h)

/-- An atom separating the anchor from a connected pair makes the residual positive. -/
theorem twoAnchorY_pos_of_atom {μ : Setoid A → ℝ} (hμ : μ ∈ bondLaws A)
    {π : Setoid A} (hp : 0 < μ π) {x i y : A} (hiy : π i y) (hyx : ¬π y x) :
    0 < twoAnchorY μ x i y := by
  have hf := subset_closure (hyperLaws_subset_finiteImageLaws _ (bondLaws_subset_hyperLaws _ hμ))
  have hn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ)
  have hd : 0 < twoAnchorDelta μ y x i := by
    rw [← lawProb_singleton μ π] at hp
    rw [twoAnchorDelta]
    exact hp.trans_le (lawProb_mono hn (Set.singleton_subset_iff.mpr ⟨hiy, hyx⟩))
  have hy : 0 ≤ connProb μ y x := lawProb_nonneg hn _
  have hu := twoAnchorU_nonneg hf y x i
  rw [twoAnchorU_def] at hu
  have hl := sub_nonneg.mp hu
  rw [twoAnchorY_def, mul_comm]
  exact (mul_pos (add_pos_of_pos_of_nonneg one_pos hy) hd).trans_le hl

/-- Positive mass on the discrete partition prevents forced connections. -/
theorem connProb_lt_one_of_bot_pos {μ : Setoid A → ℝ} (hμ : μ ∈ bondLaws A) (hp : 0 < μ ⊥)
    {i j : A} (hne : i ≠ j) : connProb μ i j < 1 := by
  obtain ⟨hn, hm⟩ := bondClosure_subset_simplex (bondLaws_subset_bondClosure _ hμ)
  have hd : Disjoint {π : Setoid A | π i j} {⊥} := by
    rw [Set.disjoint_singleton_right]; exact hne
  refine (lt_add_of_pos_right (connProb μ i j) hp).trans_le ?_
  rw [connProb_def, ← lawProb_singleton μ ⊥, ← lawProb_union _ hd]
  exact lawProb_le_one hn hm _

namespace BondPair

namespace StepGeom

variable (G : StepGeom)

/-- Each centre has an arm avoiding any one forbidden label. -/
theorem exists_arm_ne (w : G.Center) (z : G.KStruct) :
    ∃ i : G.Arm w, Sum.inl (G.armEmb w i) ≠ z := by
  have hcard : 1 < Fintype.card (G.Arm w) := by
    cases w
    · change 1 < Fintype.card (Fin G.m)
      rw [Fintype.card_fin]; exact G.hm
    · change 1 < Fintype.card G.T
      rw [G.card_T]; exact Nat.succ_lt_succ G.hc1
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
  by_cases hi : Sum.inl (G.armEmb w i) = z
  · exact ⟨j, fun hj => hij ((G.armEmb w).injective (Sum.inl.inj (hi.trans hj.symm)))⟩
  · exact ⟨i, hi⟩

private theorem join_avoiding (z : G.KStruct) :
    let S := {i : Fin G.n | (Sum.inl i : G.KStruct) ≠ z}
    let ω (a : G.PPath) := decide (G.endB a ≠ z ∧ G.endW a ≠ z)
    (Setoid.block S).map Sum.inl ⊔ (collapsedPathsNet G.endB G.endW).termPartition id ω =
      Setoid.block {x | x ≠ z} := by
  intro S ω
  let N := collapsedPathsNet G.endB G.endW
  let π := (Setoid.block S).map Sum.inl ⊔ N.termPartition id ω
  have ho (x : G.KStruct) (hx : x ≠ z) : ∃ i ∈ S, π x (.inl i) := by
    cases x with
    | inl i => exact ⟨i, hx, π.refl' _⟩
    | inr w =>
      obtain ⟨i, hi⟩ := G.exists_arm_ne w z
      refine ⟨G.armEmb w i, hi, (le_sup_right : N.termPartition id ω ≤ π) ?_⟩
      have he : ω ⟨w, i⟩ = true := decide_eq_true ⟨hi, hx⟩
      exact Network.conn_of_mem_members he ((mem_collapsedPathsNet _ _ _ _).mpr (.inr rfl))
        ((mem_collapsedPathsNet _ _ _ _).mpr (.inl rfl))
  apply le_antisymm
  · apply sup_le
    · rw [Setoid.map_block]
      exact Setoid.block_mono (by rintro _ ⟨i, hi, rfl⟩; exact hi)
    · refine Setoid.eqvGen_le fun x y ⟨a, ha, hx, hy⟩ => ?_
      have hh := of_decide_eq_true ha
      have hn (u) (hu : u ∈ N.members a) : u ≠ z :=
        ((mem_collapsedPathsNet _ _ _ _).mp hu).elim (fun e => e ▸ hh.1) (fun e => e ▸ hh.2)
      exact Setoid.block_rel.mpr (.inr ⟨hn _ hx, hn _ hy⟩)
  · refine Setoid.block_le_iff.mpr fun x hx y hy => ?_
    obtain ⟨i, hi, hxi⟩ := ho x hx
    obtain ⟨j, hj, hyj⟩ := ho y hy
    have hij : Setoid.block S i j := .inr ⟨hi, hj⟩
    have hm : π (.inl i) (.inl j) :=
      (le_sup_left : (Setoid.block S).map Sum.inl ≤ π) (Setoid.le_comap_map hij)
    exact π.trans' hxi (π.trans' hm (π.symm' hyj))

/-- The full collapsed trace has an atom joining all kept labels except any specified one. -/
theorem collapsed_avoiding_pos {μ : Setoid (Fin G.n) → ℝ} (hμ : μ ∈ bondLaws (Fin G.n))
    (hblock : ∀ S, 0 < μ (Setoid.block S)) {q : G.PPath → ℝ} (hq : FullSupport q)
    (z : G.KStruct) : 0 < lawJoin (lawMap Sum.inl μ)
      ((collapsedPathsNet G.endB G.endW).termLaw id q) (Setoid.block {x | x ≠ z}) := by
  let S := {i : Fin G.n | (Sum.inl i : G.KStruct) ≠ z}
  let ω (a : G.PPath) := decide (G.endB a ≠ z ∧ G.endW a ≠ z)
  let N := collapsedPathsNet G.endB G.endW
  have hn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ)
  have ha : 0 < lawMap (Sum.inl : Fin G.n → G.KStruct) μ ((Setoid.block S).map Sum.inl) := by
    rw [lawMap_eq_pushMass]
    exact pushMass_pos_of_apply_pos _ hn (hblock S)
  have hb : 0 < N.termLaw id q (N.termPartition id ω) := by
    rw [Network.termLaw_apply]
    exact bernProb_pos_of_mem hq.isBias (x := ω) rfl (bernWeight_pos hq _)
  rw [← G.join_avoiding z]
  exact lawJoin_pos_of_pos (lawMap_nonneg _ hn) (N.termLaw_nonneg id hq.isBias) ha hb

end StepGeom

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G) {μ : Setoid (Fin G.n) → ℝ}
  (hμ : μ ∈ bondLaws (Fin G.n)) (hblock : ∀ S, 0 < μ (Setoid.block S))

/-- The zero-scale structural law uses only old points. -/
theorem cleanCore_zero_conn (μ : Setoid (Fin G.n) → ℝ) {x y : G.Struct}
    (hx : x ∉ Set.range (Sum.inl ∘ (Sum.inl : Fin G.n → G.KStruct))) (hne : x ≠ y) :
    connProb (T.cleanCore μ 0) x y = 0 := by
  rw [T.cleanCore_zero, ← lawMap_comp]
  exact connProb_lawMap_of_notMem_range _ _ hx hne

/-- The closing bias of each square tends to zero with the path scale. -/
theorem tendsto_rest_zero (μ : Setoid (Fin G.n) → ℝ) (a : G.PPath) :
    Tendsto (fun τ => connProb (pathRestLaw G.endB G.endW a (T.pathBias τ) (lawMap Sum.inl μ))
      (G.endB a) (G.endW a)) (𝓝[>] 0) (𝓝 0) := by
  let N := (collapsedPathsNet G.endB G.endW).comp (Subtype.val : {b // b ≠ a} → G.PPath)
  let q (τ : ℝ) (b : {b // b ≠ a}) := T.pathBias τ b.val 0 * T.pathBias τ b.val 1 *
    T.pathBias τ b.val 2
  let R (τ : ℝ) := lawJoin (lawMap (Sum.inl : Fin G.n → G.KStruct) μ) (N.termLaw id (q τ))
  have hc : Continuous q := by unfold q pathBias bias; fun_prop
  have hconst : Continuous fun _ : ℝ => lawMap (Sum.inl : Fin G.n → G.KStruct) μ :=
    continuous_const
  have hc' := continuous_lawJoin.comp (hconst.prodMk ((N.continuous_termLaw id).comp hc))
  simp only [Function.comp_def] at hc'
  change Continuous R at hc'
  have hz : connProb (R 0) (G.endB a) (G.endW a) = 0 := by
    have he : q 0 = fun _ => 0 := by funext b; simp only [q, pathBias, bias, mul_zero]
    unfold R
    rw [he, lawJoin_termLaw_zero, connProb_comm]
    exact connProb_lawMap_of_notMem_range _ _ (by simp [StepGeom.endW]) (G.endB_ne_endW a).symm
  change Tendsto (fun τ => connProb (R τ) (G.endB a) (G.endW a)) (𝓝[>] 0) (𝓝 0)
  have ht := (continuous_connProb (G.endB a) (G.endW a)).comp hc'
  simp only [Function.comp_def] at ht
  have hh := (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  rwa [hz] at hh

include hμ hblock

/-- The old pair product at zero scale is strictly positive. -/
theorem p0Val_cleanLaw_zero_pos (v : ℝ) : 0 < G.p0Val (T.cleanLaw μ v 0) := by
  have hn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ)
  refine prod_pos fun p _ => ?_
  rw [← connProb_lawComap, T.cleanLaw_old_zero hμ, connProb_def]
  have h := hblock Set.univ
  rw [← lawProb_singleton μ (Setoid.block Set.univ)] at h
  exact h.trans_le (lawProb_mono hn (Set.singleton_subset_iff.mpr (.inr ⟨trivial, trivial⟩)))

/-- A positive path scale gives positive two-anchor residuals for all kept triples. -/
theorem cleanCore_Y_pos {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) {x i y : G.KStruct}
    (hi : i ≠ x) (hy : y ≠ x) :
    0 < twoAnchorY (T.cleanCore μ τ) (.inl x) (.inl i) (.inl y) := by
  have hc := T.cleanCore_mem hμ ⟨hτ.1.le, hτ.2⟩
  have hp : 0 < lawComap Sum.inl (T.cleanCore μ τ) (Setoid.block {z | z ≠ x}) := by
    rw [cleanCore, lawComap_inl_addPrivatePaths]
    have he (a) : T.pathBias τ a 0 * T.pathBias τ a 1 * T.pathBias τ a 2 = T.collapsedBias τ a := by
      rw [collapsedBias, pow_succ, sq]; rfl
    simp only [he]
    exact G.collapsed_avoiding_pos hμ hblock (T.collapsedBias_fullSupport hτ) x
  have h := twoAnchorY_pos_of_atom (lawComap_mem_bondLaws _ hc) hp (x := x) (i := i) (y := y)
    (.inr ⟨hi, hy⟩) (fun h => (h.resolve_left hy).2 rfl)
  simpa only [twoAnchorY_def, connProb_lawComap] using h

/-- At small positive scale the exact private-path converse applies simultaneously to all paths. -/
theorem eventually_cleanCore_tests : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ a,
    PassesPathTests G.endB G.endW (T.cleanCore μ τ) a
      (pathSquareBias G.endB G.endW a (T.pathBias τ) (lawMap Sum.inl μ)) 0 := by
  have hrest : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ a,
      connProb (pathRestLaw G.endB G.endW a (T.pathBias τ) (lawMap Sum.inl μ))
        (G.endB a) (G.endW a) ≤ 1 / 16 := by
    exact eventually_all.mpr fun a => ((T.tendsto_rest_zero μ a).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 16)).mono fun _ h => h.le
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hrest] with τ hτ hr a
  exact (privatePaths_converse G.endB_ne_endW (lawMap_mem_bondLaws _ hμ)
    (T.pathBias_interior hτ) hr (fun b _ hi hj =>
      ⟨T.cleanCore_Y_pos hμ hblock hτ hi (G.endB_ne_endW b).symm,
        T.cleanCore_Y_pos hμ hblock hτ hj (G.endB_ne_endW b)⟩) a).2

private theorem cleanCore_bot_pos {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    0 < T.cleanCore μ τ ⊥ := by
  have hn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ)
  have h := hblock ∅
  rw [Setoid.block_empty] at h
  have hl : 0 < lawMap (Sum.inl : G.KStruct → G.Struct) (lawMap Sum.inl μ) ⊥ := by
    rw [← lawMap_comp, lawMap_eq_pushMass]
    have hh := pushMass_pos_of_apply_pos
      (fun σ : Setoid (Fin G.n) => σ.map (Sum.inl ∘ (Sum.inl : Fin G.n → G.KStruct) :
        Fin G.n → G.Struct)) hn h
    rwa [Setoid.map_bot] at hh
  rw [cleanCore, addPrivatePaths, lawJoin_apply_bot, privatePathsLaw]
  exact mul_pos hl (Network.termLaw_bot_pos _ Function.injective_id
    (fun e => T.pathBias_isBias ⟨hτ.1.le, hτ.2⟩ e.1 e.2)
    (fun e => (T.pathBias_interior hτ e.1 e.2).2.trans_lt (by norm_num)))

/-- All strict domain conditions hold for sufficiently small nonsingular scales. -/
theorem eventually_cleanLaw_domain {v : ℝ} (hv : 0 < v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), T.det τ ≠ 0 → T.ChartDomain (T.cleanLaw μ v τ) := by
  have hc : Continuous fun τ => G.p0Val (T.cleanLaw μ v τ) := by
    unfold StepGeom.p0Val
    exact continuous_finsetProd _ fun _ _ =>
      (continuous_connProb _ _).comp (T.continuous_cleanLaw μ v)
  have hp := (hc.continuousWithinAt (s := Set.Ioi 0)).eventually_const_lt
    (T.p0Val_cleanLaw_zero_pos hμ hblock v)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hp, T.eventually_cleanCore_tests hμ hblock]
    with τ hτ hprod htests hd
  refine ⟨(T.valLeaf_cleanLaw hμ v τ).symm ▸ hv, ?_, hprod, ?_, ?_, ?_⟩
  · rw [T.tau_cleanLaw hμ]; exact hτ.1
  · rwa [T.tau_cleanLaw hμ]
  · intro x y hne
    rw [T.cleanLaw_conn hμ]
    exact connProb_lt_one_of_bot_pos (T.cleanCore_mem hμ ⟨hτ.1.le, hτ.2⟩)
      (T.cleanCore_bot_pos hμ hblock hτ) hne
  · intro a k hk
    obtain ⟨hb, hw⟩ := G.mem_others.mp hk
    have hn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _
      (T.cleanCore_mem hμ ⟨hτ.1.le, hτ.2⟩))
    have hs := (htests a).side k hb hw
    have hu := (add_nonneg (lawProb_nonneg hn _) (lawProb_nonneg hn _)).trans_lt hs.1
    simp only [StepGeom.quad, Function.comp_apply, StepGeom.kStructEmb, Function.Embedding.coeFn_mk,
      twoAnchorY_def, T.cleanLaw_conn hμ]
    exact ⟨hu, T.cleanCore_Y_pos hμ hblock hτ hb (G.endB_ne_endW a).symm,
      T.cleanCore_Y_pos hμ hblock hτ hw (G.endB_ne_endW a)⟩

end StepTemplate

end BondPair

end Percolation
