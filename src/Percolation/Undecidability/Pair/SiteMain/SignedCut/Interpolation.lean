/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Interpolation.ExtrapolationAtOne
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.Pairs

/-!
# Interpolation of the conditional two-star readings

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact degree-`≤ 54` polynomial representation `(3)` of `b_j ^ o * starNoConnProb` -/

/-- No left-to-right connection in background `π` among the selected `(port, armKind)` set `U`. -/
def noLRConn {n : ℕ} (hn : siteMainOverhead ≤ n) (π : Setoid (coreV n))
    (U : Finset (Port18 × ArmKind)) : Prop :=
  ∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁.2.side = false → p₂.2.side = true →
    ¬π (armEndptInV hn p₁.1 p₁.2) (armEndptInV hn p₂.1 p₂.2)

open scoped Classical in
/-- Univariate polynomial `(3)` of degree `≤ 54` whose value at `v_j` equals
`b_j ^ o * starNoConnProb`. -/
noncomputable def cutInterpPoly {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) (π : Setoid (coreV n)) : Polynomial ℝ :=
  ∑ U ∈ (activePairs role).powerset,
    if noLRConn hn π U then
      Polynomial.X ^ (U ∩ mandPairs role).card *
        (1 - Polynomial.X) ^ (mandPairs role \ U).card *
        (Polynomial.X * (1 - 2 * Polynomial.X)) ^ (U ∩ optPairs role).card
    else 0

/-- Counting the mandatory and optional arms bounds the interpolation degree by 54. -/
theorem natDegree_cutInterpPoly_le {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) (π : Setoid (coreV n)) :
    (cutInterpPoly hn role π).natDegree ≤ 54 := by
  classical
  unfold cutInterpPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨by omega, fun U hU => ?_⟩
  dsimp only [Function.comp_apply]
  split_ifs
  · have h1 : (Polynomial.X ^ (U ∩ mandPairs role).card : Polynomial ℝ).natDegree ≤
        (U ∩ mandPairs role).card := Polynomial.natDegree_X_pow_le _
    have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ (mandPairs role \ U).card).natDegree ≤
        (mandPairs role \ U).card := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hsub : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp
      exact (Nat.mul_le_mul_left _ hsub).trans (by simp)
    have h3 : ((Polynomial.X * (1 - 2 * Polynomial.X) : Polynomial ℝ) ^
        (U ∩ optPairs role).card).natDegree ≤ 2 * (U ∩ optPairs role).card := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hq : (Polynomial.X * (1 - 2 * Polynomial.X) : Polynomial ℝ).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h12 : (1 - 2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp only [Polynomial.natDegree_one, Polynomial.natDegree_neg, max_le_iff, zero_le,
            true_and]
          exact (Polynomial.natDegree_mul_le).trans (by simp)
        have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
        omega
      calc (U ∩ optPairs role).card *
            (Polynomial.X * (1 - 2 * Polynomial.X) : Polynomial ℝ).natDegree
          ≤ (U ∩ optPairs role).card * 2 := Nat.mul_le_mul_left _ hq
        _ = 2 * (U ∩ optPairs role).card := Nat.mul_comm _ _
    have hcard_m : (U ∩ mandPairs role).card + (mandPairs role \ U).card =
        (mandPairs role).card := by
      rw [inter_comm]; exact card_inter_add_card_sdiff (mandPairs role) U
    have hcard_o : (U ∩ optPairs role).card ≤ (optPairs role).card :=
      card_le_card inter_subset_right
    have h54 := card_mandPairs_add_two_optPairs_le role
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)) h3).trans ?_
    omega
  · simp

open scoped Classical in
/-- Signed inclusion-exclusion value at `v = 1`: mandatory arms are all present and each optional
arm contributes a factor `-1`. -/
noncomputable def signedCutVal {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) (π : Setoid (coreV n)) : ℝ :=
  ∑ W ∈ (optPairs role).powerset,
    if noLRConn hn π (mandPairs role ∪ W) then (-1 : ℝ) ^ W.card else 0

/-- At one the interpolation polynomial is the signed cut sum. -/
theorem eval_cutInterpPoly_one {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) (π : Setoid (coreV n)) :
    (cutInterpPoly hn role π).eval 1 = signedCutVal hn role π := by
  classical
  unfold cutInterpPoly signedCutVal
  change Polynomial.evalRingHom (1 : ℝ) _ = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hzero : ∀ U ∈ (activePairs role).powerset, ¬mandPairs role ⊆ U →
      (if noLRConn hn π U then
        Polynomial.X ^ (U ∩ mandPairs role).card *
          (1 - Polynomial.X) ^ (mandPairs role \ U).card *
          (Polynomial.X * (1 - 2 * Polynomial.X)) ^ (U ∩ optPairs role).card
      else (0 : Polynomial ℝ)).eval 1 = 0 := by
    intro U _ hnot
    split_ifs
    · have hne : (mandPairs role \ U).card ≠ 0 := by
        rw [ne_eq, card_eq_zero, sdiff_eq_empty_iff_subset]; exact hnot
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, sub_self, zero_pow hne, mul_zero, zero_mul]
    · simp
  rw [← sum_filter_of_ne (p := fun U => mandPairs role ⊆ U) fun U hU hne =>
    by_contra fun hnot => hne (hzero U hU hnot)]
  refine Finset.sum_bij (fun U _ => U ∩ optPairs role) (fun U hU => ?_)
    (fun U₁ hU₁ U₂ hU₂ hEq => ?_) (fun W hW => ?_) (fun U hU => ?_)
  · exact mem_powerset.2 inter_subset_right
  · simp only [mem_filter, mem_powerset] at hU₁ hU₂
    have hsplit : ∀ U, U ⊆ activePairs role → mandPairs role ⊆ U →
        U = mandPairs role ∪ (U ∩ optPairs role) := fun U hsub hmand => by
      ext p
      simp only [mem_union, mem_inter]
      constructor
      · intro hp
        have hpa := hsub hp
        rw [← mandPairs_union_optPairs] at hpa
        rcases mem_union.1 hpa with hm | ho
        · exact .inl hm
        · exact .inr ⟨hp, ho⟩
      · intro h; rcases h with hm | ho
        · exact hmand hm
        · exact ho.1
    rw [hsplit U₁ hU₁.1 hU₁.2, hsplit U₂ hU₂.1 hU₂.2, hEq]
  · rw [mem_powerset] at hW
    refine ⟨mandPairs role ∪ W, ?_, ?_⟩
    · simp only [mem_filter, mem_powerset]
      refine ⟨union_subset (filter_subset _ _) (hW.trans (filter_subset _ _)), subset_union_left⟩
    · ext p
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hm | hw, ho⟩
        · exact absurd hm (Finset.disjoint_right.1 (disjoint_mandPairs_optPairs role) ho)
        · exact hw
      · intro hw; exact ⟨.inr hw, hW hw⟩
  · simp only [mem_filter, mem_powerset] at hU
    have hsplit : U = mandPairs role ∪ (U ∩ optPairs role) := by
      ext p
      simp only [mem_union, mem_inter]
      constructor
      · intro hp
        have hpa := hU.1 hp
        rw [← mandPairs_union_optPairs] at hpa
        rcases mem_union.1 hpa with hm | ho
        · exact .inl hm
        · exact .inr ⟨hp, ho⟩
      · rintro (hm | ⟨hp, _⟩)
        · exact hU.2 hm
        · exact hp
    have hsdiff : (mandPairs role \ U).card = 0 := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset]; exact hU.2
    rw [← hsplit]
    split_ifs
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_ofNat, hsdiff, pow_zero, one_pow, mul_one, one_mul]
      norm_num
    · simp

/-- The magnitude of the signed cut sum is bounded by the number of optional subsets. -/
theorem abs_signedCutVal_le {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) (π : Setoid (coreV n)) :
    |signedCutVal hn role π| ≤ (2 : ℝ) ^ 18 := by
  classical
  unfold signedCutVal
  calc |∑ W ∈ (optPairs role).powerset,
          if noLRConn hn π (mandPairs role ∪ W) then (-1 : ℝ) ^ W.card else 0|
      ≤ ∑ W ∈ (optPairs role).powerset,
          |if noLRConn hn π (mandPairs role ∪ W) then (-1 : ℝ) ^ W.card else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _W ∈ (optPairs role).powerset, (1 : ℝ) :=
        sum_le_sum fun W _ => by split_ifs <;> simp
    _ = (2 : ℝ) ^ (optPairs role).card := by simp [card_powerset]
    _ ≤ (2 : ℝ) ^ 18 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (card_optPairs_le role)

/-- The active arms in layer `j` for assignment `id`. -/
private def activeLayerArms (id : AssignId) (j : Fin siteMainLayers) :
    Finset (Fin siteMainArms) :=
  univ.filter fun idx =>
    (decodeArm idx).1 = j ∧
    armUsedByRole (assignRole id (decodeArm idx).2.1) (decodeArm idx).2.2 = true

private theorem notMem_disabledArms_iff (id : AssignId) (j : Fin siteMainLayers) (side : Bool)
    {idx : Fin siteMainArms} (hside : (decodeArm idx).2.2.side = side) :
    idx ∉ disabledArms side (tagIdx id j) ↔ idx ∈ activeLayerArms id j := by
  have hdec : decodeTagIdx (tagIdx id j) = some (j, assignToFin id) := by
    unfold decodeTagIdx tagIdx
    have hne : 1 + j.val * siteMainAssigns + (assignToFin id).val ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have ha := (assignToFin id).isLt
    exact congrArg some (Prod.ext
      (Fin.ext (by dsimp; unfold siteMainAssigns at ha ⊢; omega))
      (Fin.ext (by dsimp; unfold siteMainAssigns at ha ⊢; omega)))
  unfold disabledArms activeLayerArms
  rw [hdec]
  rcases hda : decodeArm idx with ⟨l, x, k⟩
  rw [hda] at hside
  simp only [mem_filter, mem_univ, true_and, finToAssign_assignToFin, hda]
  exact ⟨fun h => by by_contra hn; exact h ⟨hside, hn⟩, fun h h' => h'.2 h⟩

private lemma bernExp_block_reindex {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (s : Set ι) [DecidablePred (· ∈ s)]
    (e : α ≃ {i // i ∈ s}) (p : ι → ℝ) (f : (ι → Bool) → ℝ) (g : (α → Bool) → ℝ)
    (hfg : ∀ (a : {i // i ∈ s} → Bool) (b : {i // i ∉ s} → Bool),
      f (glue s a b) = g (fun q => a (e q))) :
    bernExp p f = bernExp (fun q : α => p (e q).val) g := by
  rw [bernExp_block s]
  have h1 : ∀ a : {i // i ∈ s} → Bool,
      bernExp (fun i : {i // i ∉ s} => p i.val) (fun b => f (glue s a b)) =
        g (fun q => a (e q)) := fun a => by
    simp_rw [hfg a, bernExp_const]
  simp_rw [h1]
  exact bernExp_comp_equiv e (fun i : {i // i ∈ s} => p i.val) g

private lemma weighted_arm_product (role : Port18 → PortRole) (U : Finset (Port18 × ArmKind))
    (hU_sub : U ⊆ activePairs role) {r : ℝ} {j : Fin siteMainLayers} (hb_pos : 0 < layerB r j) :
    let prob : Port18 × ArmKind → ℝ := fun p =>
      if p.2.isOptional then layerV r j * (1 - 2 * layerV r j) / layerB r j else layerV r j
    layerB r j ^ (optPairs role).card *
        ((∏ p ∈ U, prob p) * ∏ p ∈ activePairs role \ U, (1 - prob p)) =
      (layerV r j) ^ (U ∩ mandPairs role).card *
        (1 - layerV r j) ^ (mandPairs role \ U).card *
        (layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card := by
  intro prob
  set P := activePairs role
  have hU_split : U = (U ∩ mandPairs role) ∪ (U ∩ optPairs role) := by
    ext p; simp only [mem_union, mem_inter]
    constructor
    · intro hp; have hpP : p ∈ activePairs role := hU_sub hp
      rw [← mandPairs_union_optPairs] at hpP
      rcases mem_union.1 hpP with hm | ho <;> [exact .inl ⟨hp, hm⟩; exact .inr ⟨hp, ho⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hD_split : P \ U = (mandPairs role \ U) ∪ (optPairs role \ U) := by
    ext p; simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨hpP, hpU⟩; change p ∈ activePairs role at hpP
      rw [← mandPairs_union_optPairs] at hpP
      rcases mem_union.1 hpP with hm | ho <;> [exact .inl ⟨hm, hpU⟩; exact .inr ⟨ho, hpU⟩]
    · rintro (⟨hm, hpU⟩ | ⟨ho, hpU⟩)
      · exact ⟨filter_subset _ _ hm, hpU⟩
      · exact ⟨filter_subset _ _ ho, hpU⟩
  have hdisjU : Disjoint (U ∩ mandPairs role) (U ∩ optPairs role) :=
    (disjoint_mandPairs_optPairs role).mono inter_subset_right inter_subset_right
  have hdisjD : Disjoint (mandPairs role \ U) (optPairs role \ U) :=
    (disjoint_mandPairs_optPairs role).mono sdiff_subset sdiff_subset
  have hPU_m : ∏ p ∈ U ∩ mandPairs role, prob p =
      (layerV r j) ^ (U ∩ mandPairs role).card := by
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have hm := (mem_filter.1 (mem_inter.1 hp).2).2
    simp [prob, hm]
  have hPU_o : ∏ p ∈ U ∩ optPairs role, prob p =
      (layerV r j * (1 - 2 * layerV r j) / layerB r j) ^ (U ∩ optPairs role).card := by
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have ho := (mem_filter.1 (mem_inter.1 hp).2).2
    simp [prob, ho]
  have hPD_m : ∏ p ∈ mandPairs role \ U, (1 - prob p) =
      (1 - layerV r j) ^ (mandPairs role \ U).card := by
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have hm := (mem_filter.1 (mem_sdiff.1 hp).1).2
    simp [prob, hm]
  have hPD_o : ∏ p ∈ optPairs role \ U, (1 - prob p) =
      (1 / layerB r j) ^ (optPairs role \ U).card := by
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have ho := (mem_filter.1 (mem_sdiff.1 hp).1).2
    simp only [prob, ho, ↓reduceIte]
    have hne := hb_pos.ne'
    rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne]
    unfold layerB; ring
  have hcard_o : (optPairs role).card =
      (U ∩ optPairs role).card + (optPairs role \ U).card := by
    rw [inter_comm]; exact (card_inter_add_card_sdiff (optPairs role) U).symm
  have hprodU : ∏ p ∈ U, prob p =
      (∏ p ∈ U ∩ mandPairs role, prob p) * ∏ p ∈ U ∩ optPairs role, prob p := by
    conv_lhs => rw [hU_split]
    exact prod_union hdisjU
  rw [hprodU, hD_split, prod_union hdisjD, hPU_m, hPU_o, hPD_m, hPD_o,
    hcard_o, pow_add, div_pow, div_pow, one_pow]
  have hne1 : (layerB r j) ^ (U ∩ optPairs role).card ≠ 0 := pow_ne_zero _ hb_pos.ne'
  have hne2 : (layerB r j) ^ (optPairs role \ U).card ≠ 0 := pow_ne_zero _ hb_pos.ne'
  have hpow_b : (layerB r j) ^ (U ∩ optPairs role).card *
      ((layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card /
        (layerB r j) ^ (U ∩ optPairs role).card) =
      (layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card :=
    mul_div_cancel₀ _ hne1
  have hpow_c : (layerB r j) ^ (optPairs role \ U).card *
      (1 / (layerB r j) ^ (optPairs role \ U).card) = 1 :=
    mul_div_cancel₀ _ hne2
  calc (layerB r j) ^ (U ∩ optPairs role).card * (layerB r j) ^ (optPairs role \ U).card *
        (((layerV r j) ^ (U ∩ mandPairs role).card *
          ((layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card /
            (layerB r j) ^ (U ∩ optPairs role).card)) *
         ((1 - layerV r j) ^ (mandPairs role \ U).card *
          (1 / (layerB r j) ^ (optPairs role \ U).card)))
      = ((layerB r j) ^ (U ∩ optPairs role).card *
          ((layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card /
            (layerB r j) ^ (U ∩ optPairs role).card)) *
        ((layerB r j) ^ (optPairs role \ U).card *
          (1 / (layerB r j) ^ (optPairs role \ U).card)) *
        ((layerV r j) ^ (U ∩ mandPairs role).card *
          (1 - layerV r j) ^ (mandPairs role \ U).card) := by ring
    _ = _ := by rw [hpow_b, hpow_c]; ring

/-- Exact symbolic evaluation `(3)` of `b_j ^ o * starNoConnProb` at layer `j` without ever
unfolding `4950`. -/
theorem layerB_pow_mul_starNoConnProb {n : ℕ} (hn : siteMainOverhead ≤ n) {r : ℝ}
    (_hr : 0 ≤ r) (hr2 : 55 * r ^ 2 ≤ 1 / 2) (id : AssignId) (j : Fin siteMainLayers)
    (π : Setoid (coreV n)) :
    (layerB r j) ^ assignOptCount (assignRole id) *
        (siteMainStarData n hn r).starNoConnProb π (tagIdx id j) (tagIdx id j) =
      (cutInterpPoly hn (assignRole id) π).eval (layerV r j) := by
  classical
  set sd := siteMainStarData n hn r
  set role := assignRole id
  set S : Finset (Fin siteMainArms) := activeLayerArms id j
  set P : Finset (Port18 × ArmKind) := activePairs role
  have hvb : layerV r j ≤ 1 / 2 := by
    unfold layerV
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ 55 := by exact_mod_cast j.isLt
    calc ((j.val + 1 : ℕ) : ℝ) * r ^ 2 ≤ 55 * r ^ 2 :=
          mul_le_mul_of_nonneg_right hj (sq_nonneg r)
      _ ≤ 1 / 2 := hr2
  have hvnn : 0 ≤ layerV r j := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg r)
  have hb_pos : 0 < layerB r j := by
    unfold layerB; nlinarith
  -- Step 1–2: reduce `starNoConnProb` over `Fin 4950` directly to `{p // p ∈ P}` via
  -- `bernExp_block_reindex` without ever touching `Finset.fintypeCoeSort` on `Fin 4950`.
  let eSP : {p // p ∈ (P : Set (Port18 × ArmKind))} ≃ {i // i ∈ (S : Set (Fin siteMainArms))} :=
    { toFun := fun p => ⟨encodeArm j p.val.1 p.val.2, by
        have hp := p.property
        simp only [P, activePairs, mem_coe, mem_filter, mem_univ, true_and] at hp
        simp only [S, activeLayerArms, mem_coe, mem_filter, mem_univ, true_and,
          decodeArm_encodeArm]
        exact hp⟩
      invFun := fun i => ⟨((decodeArm i.val).2.1, (decodeArm i.val).2.2), by
        have hi := i.property
        simp only [S, activeLayerArms, mem_coe, mem_filter, mem_univ, true_and] at hi
        simp only [P, activePairs, mem_coe, mem_filter, mem_univ, true_and]
        exact hi.2⟩
      left_inv := fun p => Subtype.ext (by simp [decodeArm_encodeArm])
      right_inv := fun i => Subtype.ext (by
        have hi := i.property
        simp only [S, activeLayerArms, mem_coe, mem_filter, mem_univ, true_and] at hi
        dsimp only
        rw [← hi.1]; exact encodeArm_decodeArm i.val) }
  unfold StarData.starNoConnProb
  rw [bernProb_def]
  rw [bernExp_block_reindex (S : Set (Fin siteMainArms)) eSP
    (fun i => (sd.arm i).rateX * (sd.arm i).rateY)
    (Set.indicator {sel | sd.starNoConnEvent π (tagIdx id j) (tagIdx id j) sel} 1)
    (fun f => if ∀ (p₁ p₂ : {p // p ∈ (P : Set (Port18 × ArmKind))}),
        p₁.val.2.side = false → p₂.val.2.side = true →
        f p₁ = true → f p₂ = true →
        ¬π (armEndptInV hn p₁.val.1 p₁.val.2) (armEndptInV hn p₂.val.1 p₂.val.2)
      then (1 : ℝ) else 0)
    (fun a b => by
      rw [Set.indicator_apply, Pi.one_apply]
      refine if_congr ?_ rfl rfl
      simp only [Set.mem_ofPred_eq, StarData.starNoConnEvent]
      constructor
      · intro h p₁ p₂ hs1 hs2 ha1 ha2
        have h1 : (eSP p₁).val ∉ sd.setL (tagIdx id j) :=
          (notMem_disabledArms_iff id j false (by
            simpa [eSP, decodeArm_encodeArm] using hs1)).2 (eSP p₁).property
        have h2 : (eSP p₂).val ∉ sd.setR (tagIdx id j) :=
          (notMem_disabledArms_iff id j true (by
            simpa [eSP, decodeArm_encodeArm] using hs2)).2 (eSP p₂).property
        have hg1 : glue (S : Set (Fin siteMainArms)) a b (eSP p₁).val = true := by
          simp [glue, (eSP p₁).property, ha1]
        have hg2 : glue (S : Set (Fin siteMainArms)) a b (eSP p₂).val = true := by
          simp [glue, (eSP p₂).property, ha2]
        have hres := h (eSP p₁).val (eSP p₂).val
          (by simpa [sd, siteMainStarData, eSP, decodeArm_encodeArm] using hs1)
          (by simpa [sd, siteMainStarData, eSP, decodeArm_encodeArm] using hs2)
          h1 h2 hg1 hg2
        have he1 : (⟨(sd.arm (eSP p₁).val).endpt, sd.arm_endpt_mem _⟩ : coreV n) =
            armEndptInV hn p₁.val.1 p₁.val.2 :=
          Subtype.ext (Fin.ext (by simp [sd, siteMainStarData, eSP, decodeArm_encodeArm,
            armEndptInV]))
        have he2 : (⟨(sd.arm (eSP p₂).val).endpt, sd.arm_endpt_mem _⟩ : coreV n) =
            armEndptInV hn p₂.val.1 p₂.val.2 :=
          Subtype.ext (Fin.ext (by simp [sd, siteMainStarData, eSP, decodeArm_encodeArm,
            armEndptInV]))
        rw [← he1, ← he2]; exact hres
      · intro h i₁ i₂ hs1 hs2 hn1 hn2 hg1 hg2
        have hm1 : i₁ ∈ S := (notMem_disabledArms_iff id j false hs1).1 hn1
        have hm2 : i₂ ∈ S := (notMem_disabledArms_iff id j true hs2).1 hn2
        set p₁ := eSP.symm ⟨i₁, hm1⟩
        set p₂ := eSP.symm ⟨i₂, hm2⟩
        have he1 : eSP p₁ = ⟨i₁, hm1⟩ := eSP.apply_symm_apply _
        have he2 : eSP p₂ = ⟨i₂, hm2⟩ := eSP.apply_symm_apply _
        have ha1 : a (eSP p₁) = true := by
          rw [he1]; simpa [glue, hm1] using hg1
        have ha2 : a (eSP p₂) = true := by
          rw [he2]; simpa [glue, hm2] using hg2
        have hres := h p₁ p₂ hs1 hs2 ha1 ha2
        have hv1 : armEndptInV hn p₁.val.1 p₁.val.2 =
            (⟨(sd.arm i₁).endpt, sd.arm_endpt_mem _⟩ : coreV n) :=
          Subtype.ext (Fin.ext (by simp [sd, siteMainStarData, p₁, eSP, armEndptInV]))
        have hv2 : armEndptInV hn p₂.val.1 p₂.val.2 =
            (⟨(sd.arm i₂).endpt, sd.arm_endpt_mem _⟩ : coreV n) :=
          Subtype.ext (Fin.ext (by simp [sd, siteMainStarData, p₂, eSP, armEndptInV]))
        rw [hv1, hv2] at hres; exact hres)]
  -- Step 3: expand `bernExp` over `P.powerset`
  set prob : Port18 × ArmKind → ℝ := fun p =>
    if p.2.isOptional then layerV r j * (1 - 2 * layerV r j) / layerB r j else layerV r j
  have hprob_eq : ∀ p : {p // p ∈ (P : Set (Port18 × ArmKind))},
      (sd.arm (eSP p).val).rateX * (sd.arm (eSP p).val).rateY = prob p.val := fun p => by
    simp only [sd, siteMainStarData, eSP, Equiv.coe_fn_mk, decodeArm_encodeArm, armRateY, prob,
      layerV]
    split_ifs <;> ring
  unfold bernExp
  rw [← card_optPairs_eq role, mul_sum]
  rw [show (cutInterpPoly hn role π).eval (layerV r j) =
      ∑ U ∈ P.powerset, if noLRConn hn π U then
        (layerV r j) ^ (U ∩ mandPairs role).card *
          (1 - layerV r j) ^ (mandPairs role \ U).card *
          (layerV r j * (1 - 2 * layerV r j)) ^ (U ∩ optPairs role).card
      else 0 by
    unfold cutInterpPoly
    change Polynomial.evalRingHom (layerV r j) _ = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom]
    refine sum_congr rfl fun U _ => ?_
    split_ifs <;> simp]
  -- Bijection between `({p // p ∈ P} → Bool)` and `P.powerset`
  refine Finset.sum_bij
    (fun (f : {p // p ∈ (P : Set (Port18 × ArmKind))} → Bool) _ =>
      P.filter fun p => if hp : p ∈ P then f ⟨p, hp⟩ = true else false)
    (fun f _ => mem_powerset.2 (filter_subset _ _))
    (fun f₁ _ f₂ _ hEq => by
      funext ⟨p, hp⟩
      have hp' : p ∈ P := hp
      have hmem := Finset.ext_iff.1 hEq p
      simp only [mem_filter, hp', ↓reduceDIte, true_and] at hmem
      cases h1 : f₁ ⟨p, hp'⟩ <;> cases h2 : f₂ ⟨p, hp'⟩ <;> simp_all)
    (fun U hU => by
      refine ⟨fun p => decide (p.val ∈ U), mem_univ _, ?_⟩
      ext p; simp only [mem_filter]
      constructor
      · intro ⟨hp, h⟩; simp only [hp, ↓reduceDIte, decide_eq_true_eq] at h; exact h
      · intro hpU; have hpP := mem_powerset.1 hU hpU; simp [hpP, hpU])
    (fun f _ => ?_)
  set U := P.filter fun p => if hp : p ∈ P then f ⟨p, hp⟩ = true else false
  have hU_sub : U ⊆ P := filter_subset _ _
  have hevt_U : (∀ (p₁ p₂ : {p // p ∈ (P : Set (Port18 × ArmKind))}),
      p₁.val.2.side = false → p₂.val.2.side = true →
      f p₁ = true → f p₂ = true →
      ¬π (armEndptInV hn p₁.val.1 p₁.val.2) (armEndptInV hn p₂.val.1 p₂.val.2)) ↔
      noLRConn hn π U := by
    constructor
    · intro h p₁ hp₁ p₂ hp₂ hs1 hs2
      have h1P := hU_sub hp₁; have h2P := hU_sub hp₂
      have hf1 : f ⟨p₁, h1P⟩ = true := by simpa [U, h1P] using (mem_filter.1 hp₁).2
      have hf2 : f ⟨p₂, h2P⟩ = true := by simpa [U, h2P] using (mem_filter.1 hp₂).2
      exact h ⟨p₁, h1P⟩ ⟨p₂, h2P⟩ hs1 hs2 hf1 hf2
    · intro h p₁ p₂ hs1 hs2 hf1 hf2
      have hp1 : p₁.val ∈ U := mem_filter.2 ⟨p₁.property, by simp [hf1]⟩
      have hp2 : p₂.val ∈ U := mem_filter.2 ⟨p₂.property, by simp [hf2]⟩
      exact h _ hp1 _ hp2 hs1 hs2
  have hwt : bernWeight (fun p => (sd.arm (eSP p).val).rateX * (sd.arm (eSP p).val).rateY) f =
      (∏ p ∈ U, prob p) * ∏ p ∈ P \ U, (1 - prob p) := by
    unfold bernWeight
    have h1 : (∏ p : {p // p ∈ (P : Set (Port18 × ArmKind))},
          if f p = true then (sd.arm (eSP p).val).rateX * (sd.arm (eSP p).val).rateY
          else 1 - (sd.arm (eSP p).val).rateX * (sd.arm (eSP p).val).rateY) =
        ∏ p ∈ P, if p ∈ U then prob p else 1 - prob p := by
      rw [← Finset.prod_coe_sort P]
      refine prod_congr rfl fun p _ => ?_
      rw [hprob_eq p]
      have hiff : p.val ∈ U ↔ f p = true := by simp [U]
      by_cases hfp : f p = true <;> simp [hiff, hfp]
    rw [h1, prod_ite, filter_mem_eq_inter, inter_eq_right.2 hU_sub,
      show P.filter (fun p => p ∉ U) = P \ U by ext p; simp [mem_sdiff]]
  rw [hwt]
  dsimp only
  by_cases hno : noLRConn hn π U
  · rw [ite_eq_left (hevt_U.2 hno), ite_eq_left hno, mul_one]
    exact weighted_arm_product role U hU_sub hb_pos
  · rw [ite_eq_right (mt hevt_U.1 hno), ite_eq_right hno, mul_zero, mul_zero]

/-- **Exact Lagrange interpolation of `starNoConnProb` equals `signedCutVal`**. -/
theorem sum_lagrange_starNoConnProb {n : ℕ} (hn : siteMainOverhead ≤ n) {r : ℝ}
    (hr : 0 < r) (hr2 : 55 * r ^ 2 ≤ 1 / 2) (id : AssignId) (π : Setoid (coreV n)) :
    ∑ j : Fin siteMainLayers,
      ((lagrangeCoeff 54 j : ℝ) * (∏ i ∈ univ.erase j, (1 - layerV r i)) /
        ((lagrangeFact54 : ℝ) * r ^ 108)) *
      (layerB r j) ^ assignOptCount (assignRole id) *
      (siteMainStarData n hn r).starNoConnProb π (tagIdx id j) (tagIdx id j) =
    signedCutVal hn (assignRole id) π := by
  have hfac_pos : (0 : ℝ) < (lagrangeFact54 : ℝ) * r ^ 108 :=
    mul_pos (by exact_mod_cast Nat.factorial_pos 54) (pow_pos hr 108)
  have h1 := lagrange_eval_one (n := 54) (s := r ^ 2) (cutInterpPoly hn (assignRole id) π)
    (natDegree_cutInterpPoly_le hn _ _) (pow_ne_zero _ hr.ne')
  rw [eval_cutInterpPoly_one, ← pow_mul] at h1
  calc ∑ j : Fin siteMainLayers,
        ((lagrangeCoeff 54 j : ℝ) * (∏ i ∈ univ.erase j, (1 - layerV r i)) /
          ((lagrangeFact54 : ℝ) * r ^ 108)) *
        (layerB r j) ^ assignOptCount (assignRole id) *
        (siteMainStarData n hn r).starNoConnProb π (tagIdx id j) (tagIdx id j)
      = (∑ j : Fin siteMainLayers, (lagrangeCoeff 54 j : ℝ) *
          (∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * r ^ 2)) *
          (cutInterpPoly hn (assignRole id) π).eval (((j.val + 1 : ℕ) : ℝ) * r ^ 2)) /
        ((lagrangeFact54 : ℝ) * r ^ 108) := by
          rw [sum_div]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_assoc, layerB_pow_mul_starNoConnProb hn hr.le hr2 id j π]
          unfold layerV; rw [div_mul_eq_mul_div]
    _ = ((lagrangeFact54 : ℝ) * r ^ 108 * signedCutVal hn (assignRole id) π) /
        ((lagrangeFact54 : ℝ) * r ^ 108) := by
          exact congrArg (· / ((lagrangeFact54 : ℝ) * r ^ 108)) h1
    _ = signedCutVal hn (assignRole id) π := mul_div_cancel_left₀ _ hfac_pos.ne'

end Percolation.SiteMain
