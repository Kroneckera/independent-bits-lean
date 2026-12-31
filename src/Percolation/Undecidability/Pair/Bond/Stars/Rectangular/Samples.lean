/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.LinearAlgebra.Sampling
public import Percolation.Undecidability.Pair.Bond.Stars.PointedIndependence
public import Percolation.Undecidability.Pair.Bond.Stars.Rectangular.Counts

/-!
# Simultaneous sampling of pointed star readings

See `GUIDE.md` §10. For a fixed trace on the overlap we need two kinds of columns:
the sum over all blocks except a specified one, and individual free blocks. In each
family the sums have disjoint supports in the independent family of pointed readings.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {B : Type*}

/-- Rates on the first star, zero at the new point. -/
def extB (t : B → ℝ) : Option B → ℝ := Option.elim' 0 t

/-- The first star has no arm at the extra point. -/
@[simp] theorem extB_none (t : B → ℝ) : extB t none = 0 := rfl

/-- The first star keeps the old rates. -/
@[simp] theorem extB_some (t : B → ℝ) (b : B) : extB t (some b) = t b := rfl

/-- The second star uses the overlap and the new point. -/
def embT (C : Finset B) : Option C → Option B := Option.map Subtype.val

/-- The second star contains the extra point. -/
@[simp] theorem embT_none (C : Finset B) : embT C none = none := rfl

/-- The old points of the second star lie in the overlap. -/
@[simp] theorem embT_some (C : Finset B) (c : C) : embT C (some c) = some c.val := rfl

/-- The labels of the second star are distinct. -/
theorem embT_injective (C : Finset B) : Function.Injective (embT C) :=
  Option.map_injective Subtype.val_injective

/-- Rates on the second star, extended by zero. -/
def extT [DecidableEq B] (C : Finset B) (s : Option C → ℝ) : Option B → ℝ
  | none => s none
  | some b => if h : b ∈ C then s (some ⟨b, h⟩) else 0

/-- The new point keeps its second-star rate. -/
@[simp] theorem extT_none [DecidableEq B] (C : Finset B) (s : Option C → ℝ) :
    extT C s none = s none := rfl

/-- The rate of an old point on the second star. -/
theorem extT_some [DecidableEq B] (C : Finset B) (s : Option C → ℝ) (b : B) :
    extT C s (some b) = if h : b ∈ C then s (some ⟨b, h⟩) else 0 := rfl

/-- Restricting the extended vector to the second star recovers its rates. -/
@[simp] theorem extT_embT [DecidableEq B] (C : Finset B) (s : Option C → ℝ) (x : Option C) :
    extT C s (embT C x) = s x := by
  cases x with
  | none => exact extT_none _ _
  | some c => rw [embT_some, extT_some, dite_eq_left c.property]

/-- No second-star rate is assigned outside the overlap and the new point. -/
theorem extT_of_notMem [DecidableEq B] (C : Finset B) (s : Option C → ℝ)
    {b : B} (hb : b ∉ C) : extT C s (some b) = 0 := by rw [extT_some, dite_eq_right hb]

namespace Rectangular

/-- Prescribe the values of a linear form on an independent family. -/
theorem exists_form {J M 𝕜 : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    {v : J → M} (hv : LinearIndependent 𝕜 v) (w : J → 𝕜) :
    ∃ φ : M →ₗ[𝕜] 𝕜, ∀ j, φ (v j) = w j := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination 𝕜 v) (linearIndependent_iff_ker.mp hv)
  refine ⟨(Finsupp.linearCombination 𝕜 w).comp g, fun j => ?_⟩
  have h := LinearMap.congr_fun hg (Finsupp.single j 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h
  rw [LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

variable [Fintype B] [DecidableEq B]

/-- The block corresponding to a quotient point. -/
noncomputable def classBlock (σ : Setoid B) (q : Quotient σ) : Finset B :=
  open scoped Classical in univ.filter fun b => Quotient.mk σ b = q

omit [DecidableEq B] in
/-- Membership in the block of a quotient point. -/
@[simp] theorem mem_classBlock (σ : Setoid B) (q : Quotient σ) (b : B) :
    b ∈ classBlock σ q ↔ Quotient.mk σ b = q := by simp [classBlock]

/-- Every quotient point represents a block. -/
theorem classBlock_mem (σ : Setoid B) (q : Quotient σ) : classBlock σ q ∈ blockSet σ := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact (mem_blockSet_iff _ _).2 ⟨x, fun b => (mem_classBlock _ _ _).trans
    (Quotient.eq.trans σ.comm')⟩

omit [DecidableEq B] in
/-- Distinct quotient points represent distinct blocks. -/
theorem classBlock_injective (σ : Setoid B) : Function.Injective (classBlock σ) := by
  intro q q' h
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  exact (mem_classBlock _ _ _).mp (h ▸ (mem_classBlock _ _ _).mpr rfl)

/-- The column on the first star when the new point joins the block of `b`. -/
noncomputable def otherBlocks (σ : Setoid B) (b : B) : Finset (Finset B) :=
  (blockSet σ).erase (classBlock σ (Quotient.mk σ b))

/-- All the pointed columns of the second star must be separated. -/
def SeparatesPoints {J : Type*} (s : J → B → ℝ) : Prop :=
  LinearIndependent ℝ fun (p : {p : Setoid B × Finset B // p.2 ∈ blockSet p.1}) (j : J) =>
    starPointedVal p.val.1 p.val.2 (s j)

omit [Fintype B] in
/-- The second-star sample uses one row for each pointed partition. -/
theorem exists_point_samples (C : Finset B) {S : Option C → Set ℝ}
    (hS : ∀ i, (S i).Infinite) (hS₁ : ∀ i, S i ⊆ Set.Ico 0 1) :
    ∃ s : Fin (rectL C.card) → Option C → ℝ, (∀ j x, s j x ∈ S x) ∧ SeparatesPoints s := by
  classical
  let T := Option C
  let J := {p : Setoid T × Finset T // p.2 ∈ blockSet p.1}
  have hj : Fintype.card J = Fintype.card (Fin (rectL C.card)) := by
    rw [card_pointedPartitions T, Fintype.card_option, Fintype.card_coe, Fintype.card_fin, rectL]
  let e := Fintype.equivOfCardEq hj
  obtain ⟨z, hz⟩ := exists_points_det_ne_zero_of_linearIndependent
    (linearIndependent_starPointedVal hS hS₁)
  refine ⟨fun j => (z (e.symm j)).val, fun j x => (z (e.symm j)).property x (Set.mem_univ _), ?_⟩
  have hi := Matrix.mulVec_injective_iff.mp
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hz)))
  unfold SeparatesPoints
  apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ e)
  convert hi using 1
  funext p j
  change starPointedVal p.val.1 p.val.2 (z (e.symm (e j))).val = _
  rw [e.symm_apply_apply]
  rfl

private theorem independent_sums {V J : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Setoid B → Finset B → V)
    (hv : LinearIndependent ℝ fun p : {p : Setoid B × Finset B // p.2 ∈ blockSet p.1} =>
      v p.val.1 p.val.2) (σ : J → Setoid B) (D : J → Finset (Finset B))
    (hd : ∀ j, (D j).Nonempty ∧ D j ⊆ blockSet (σ j))
    (hu : ∀ j k, σ j = σ k → ∀ L ∈ D j, L ∈ D k → j = k) :
    LinearIndependent ℝ fun j => ∑ L ∈ D j, v (σ j) L := by
  classical
  rw [linearIndependent_iff']
  intro F a h j hj
  obtain ⟨K, hK⟩ := (hd j).1
  obtain ⟨φ, hφ⟩ := exists_form hv fun p => if p.val = (σ j, K) then 1 else 0
  have test (k : J) : φ (∑ L ∈ D k, v (σ k) L) = if k = j then 1 else 0 := by
    rw [map_sum]
    by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl, sum_eq_single_of_mem K hK]
      · exact (hφ ⟨(σ j, K), (hd j).2 hK⟩).trans (ite_eq_left rfl)
      · intro L hL hne
        exact (hφ ⟨(σ j, L), (hd j).2 hL⟩).trans (ite_eq_right fun e => hne (congrArg Prod.snd e))
    · rw [ite_eq_right he]
      refine sum_eq_zero fun L hL => (hφ ⟨(σ k, L), (hd k).2 hL⟩).trans (ite_eq_right fun e => ?_)
      have hLK : L = K := congrArg Prod.snd e
      exact he (hu k j (congrArg Prod.fst e) L hL (hLK.symm ▸ hK))
  have hzero := congrArg φ h
  simp only [map_sum, map_smul, test, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero,
    sum_ite_eq', hj, ↓reduceIte] at hzero
  exact hzero

private theorem exists_group_samples [Nonempty B] {ι : Type*} [Finite ι]
    {J : ι → Type*} [∀ a, Fintype (J a)] {H : ℕ} (hc : ∀ a, Fintype.card (J a) ≤ H)
    (σ : ∀ a, J a → Setoid B) (D : ∀ a, J a → Finset (Finset B))
    (hd : ∀ a j, (D a j).Nonempty ∧ D a j ⊆ blockSet (σ a j))
    (hu : ∀ a j k, σ a j = σ a k → ∀ L ∈ D a j, L ∈ D a k → j = k)
    {S : B → Set ℝ} (hS : ∀ b, (S b).Infinite) (hS₁ : ∀ b, S b ⊆ Set.Ico 0 1) :
    ∃ t : Fin H → B → ℝ, (∀ i b, t i b ∈ S b) ∧
      ∀ a, LinearIndependent ℝ fun (j : J a) (i : Fin H) =>
        ∑ L ∈ D a j, starPointedVal (σ a j) L (t i) := by
  let z (x : ℝ) := (1 - x)⁻¹
  let U := fun b => z '' S b
  have hinj : Function.Injective z := fun _ _ h => sub_right_injective (inv_injective h)
  have hU (b : B) : (U b).Infinite := (hS b).image hinj.injOn
  let P := fun a (j : J a) => ∑ L ∈ D a j, (starBlockMono L - 1)
  let Q := fun a (j : J a) => starDenom (σ a j)
  have heval (a) (j : J a) (t : B → ℝ) :
      MvPolynomial.eval (z ∘ t) (P a j) / MvPolynomial.eval (z ∘ t) (Q a j) =
        ∑ L ∈ D a j, starPointedVal (σ a j) L t := by
    simp only [P, Q, map_sum, div_eq_mul_inv, sum_mul, starPointedVal_eq_eval, Function.comp_def, z]
  have hQ (a) (j : J a) (y : B → ℝ) (hy : ∀ b, y b ∈ U b) :
      MvPolynomial.eval y (Q a j) ≠ 0 := by
    choose t ht he using hy
    rw [← show z ∘ t = y from funext he]
    exact one_pos.trans_le (one_le_eval_starDenom (fun b => (hS₁ b (ht b)).1)
      (fun b => (hS₁ b (ht b)).2) (σ a j)) |>.ne'
  let toU (t : Set.univ.pi S) : {y : B → ℝ // ∀ b, y b ∈ U b} :=
    ⟨z ∘ t.val, fun b => ⟨_, t.property b (Set.mem_univ _), rfl⟩⟩
  have hli (a) : LinearIndependent ℝ (fun (j : J a) (y : {y : B → ℝ // ∀ b, y b ∈ U b}) =>
      MvPolynomial.eval y.val (P a j) / MvPolynomial.eval y.val (Q a j)) := by
    apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ toU)
    have hi := independent_sums (fun σ L (t : Set.univ.pi S) => starPointedVal σ L t.val)
      (linearIndependent_starPointedVal hS hS₁) (σ a) (D a) (hd a) (hu a)
    convert hi using 1
    funext j t
    simp only [Finset.sum_apply]
    exact heval a j t.val
  obtain ⟨pts, hpts, hi⟩ := exists_simultaneous_fullRank_of_linearIndependent hc hU P Q hQ hli
  choose t ht he using hpts
  refine ⟨t, ht, fun a => ?_⟩
  convert Matrix.mulVec_injective_iff.mp (hi a) using 1
  funext j i
  have heq : z ∘ t i = pts i := funext (he i)
  exact (heval a j (t i)).symm.trans (by rw [heq]; rfl)

/-- Extensions participating in a fibre that meets the overlap. -/
abbrev MeetColumn (C : Finset B) (α : Setoid C) :=
  {σ : Setoid B // σ.comap Subtype.val = α ∧ σ ≠ ⊤}

/-- Free pointed extensions, together with the one-block exception. -/
abbrev FreeColumn (C : Finset B) (α : Setoid C) :=
  {p : Setoid B × Finset B // p.1.comap Subtype.val = α ∧ p.2 ∈ blockSet p.1 ∧
    (Disjoint p.2 C ∨ p.1 = ⊤)}

/-- Both column families are independent on the same first-star sample. -/
structure SeparatesFibres (C : Finset B) {I : Type*} (t : I → B → ℝ) : Prop where
  /-- For a marked point of the overlap, omit its block. -/
  meet : ∀ (α : Setoid C) (c : C), LinearIndependent ℝ fun (x : MeetColumn C α) (i : I) =>
    ∑ L ∈ otherBlocks x.val c.val, starPointedVal x.val L (t i)
  /-- For a free block or the one-block exception, take a single pointed reading. -/
  free : ∀ α : Setoid C, LinearIndependent ℝ fun (x : FreeColumn C α) (i : I) =>
    starPointedVal x.val.1 x.val.2 (t i)

private theorem card_free_le [Nonempty B] (C : Finset B) (α : Setoid C) :
    Fintype.card (FreeColumn C α) ≤ rectM (Fintype.card B) C.card (blockSet α).card +
      if α = ⊤ then 1 else 0 := by
  let F := univ.filter fun p : Setoid B × Finset B =>
    p.1.comap Subtype.val = α ∧ p.2 ∈ blockSet p.1 ∧ Disjoint p.2 C
  let E : Finset (Setoid B × Finset B) := if α = ⊤ then {(⊤, univ)} else ∅
  have he : E.card = if α = ⊤ then 1 else 0 := by unfold E; split <;> simp
  have hf : F.card ≤ rectM (Fintype.card B) C.card (blockSet α).card := by
    simpa only [Fintype.card_subtype] using card_disjointPointedExtensions_le C α
  rw [Fintype.card_subtype]
  refine le_trans (card_le_card ?_) ((card_union_le F E).trans (Nat.add_le_add hf he.le))
  rintro ⟨σ, L⟩ h
  obtain ⟨hα, hL, hd | ht⟩ := (mem_filter.1 h).2
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hα, hL, hd⟩)
  · change σ = ⊤ at ht
    subst σ
    have ha : α = ⊤ := hα.symm
    have hu : L = univ := by simpa only [blockSet_top, mem_singleton] using hL
    exact mem_union_right _ (by simp [E, ha, hu])

private theorem family_bound (C : Finset B) (hC : C.Nonempty) (α : Setoid C) :
    max (rectN (Fintype.card B) C.card (blockSet α).card)
      (rectM (Fintype.card B) C.card (blockSet α).card + if α = ⊤ then 1 else 0) ≤
    rectH (Fintype.card B) C.card := by
  classical
  have : Nonempty C := hC.to_subtype
  have hr : (blockSet α).card ∈ Icc 1 C.card := by
    refine mem_Icc.2 ⟨?_, ?_⟩
    · exact card_pos.mpr ⟨_, classBlock_mem α (Quotient.mk α (Classical.arbitrary C))⟩
    · rw [card_blockSet_eq_card_quotient]
      exact (Nat.card_le_card_of_surjective (Quotient.mk α) Quotient.mk_surjective).trans_eq
        (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  simp only [← card_blockSet_eq_one_iff α]
  exact le_sup (f := fun r => max (rectN (Fintype.card B) C.card r)
    (rectM (Fintype.card B) C.card r + if r = 1 then 1 else 0)) hr

/-- Sample a common first-star grid for all traces and all marked overlap points. -/
theorem exists_fibre_samples [Nonempty B] (C : Finset B) (hC : C.Nonempty)
    {S : B → Set ℝ} (hS : ∀ b, (S b).Infinite) (hS₁ : ∀ b, S b ⊆ Set.Ico 0 1) :
    ∃ t : Fin (rectH (Fintype.card B) C.card) → B → ℝ,
      (∀ i b, t i b ∈ S b) ∧ SeparatesFibres C t := by
  let A := (Setoid C × C) ⊕ Setoid C
  let J : A → Type _
    | .inl p => MeetColumn C p.1
    | .inr α => FreeColumn C α
  let : ∀ a, Fintype (J a)
    | .inl _ => inferInstanceAs (Fintype (MeetColumn C _))
    | .inr _ => inferInstanceAs (Fintype (FreeColumn C _))
  let σ : ∀ a, J a → Setoid B
    | .inl _, x => x.val
    | .inr _, x => x.val.1
  let D : ∀ a, J a → Finset (Finset B)
    | .inl p, x => otherBlocks x.val p.2.val
    | .inr _, x => {x.val.2}
  have hc (a : A) : Fintype.card (J a) ≤ rectH (Fintype.card B) C.card := by
    rcases a with ⟨α, c⟩ | α
    · have h := (max_le_iff.mp (family_bound C hC α)).1
      refine le_trans ?_ ((card_extensions_le C α).trans h)
      exact Fintype.card_le_of_injective (fun x : MeetColumn C α =>
        (⟨x.val, x.property.1⟩ : {σ : Setoid B // σ.comap Subtype.val = α}))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    · exact (card_free_le C α).trans (max_le_iff.mp (family_bound C hC α)).2
  have hd (a : A) (j : J a) : (D a j).Nonempty ∧ D a j ⊆ blockSet (σ a j) := by
    rcases a with ⟨α, c⟩ | α
    · change MeetColumn C α at j
      refine ⟨card_pos.mp ?_, erase_subset _ _⟩
      rw [show D (.inl (α, c)) j = otherBlocks j.val c.val from rfl, otherBlocks,
        card_erase_of_mem (classBlock_mem _ _)]
      exact Nat.sub_pos_of_lt ((two_le_card_blockSet_iff j.val).mpr j.property.2)
    · change FreeColumn C α at j
      exact ⟨singleton_nonempty _, singleton_subset_iff.mpr j.property.2.1⟩
  have hu (a : A) (j k : J a) (e : σ a j = σ a k) (L) (hj : L ∈ D a j)
      (hk : L ∈ D a k) : j = k := by
    cases a with
    | inl p => exact Subtype.ext e
    | inr α =>
      exact Subtype.ext (Prod.ext e ((mem_singleton.mp hj).symm.trans (mem_singleton.mp hk)))
  obtain ⟨t, ht, hi⟩ := exists_group_samples hc σ D hd hu hS hS₁
  refine ⟨t, ht, fun α c => hi (.inl (α, c)), fun α => ?_⟩
  simpa only [D, σ, sum_singleton] using hi (.inr α)

end Rectangular

end Percolation.BondPair
