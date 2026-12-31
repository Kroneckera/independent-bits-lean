/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Scalars
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Gates
public import Percolation.Undecidability.Pair.SiteStars.Realize

/-!
# Exact scalar readings after the star probes are attached

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-- The exact scale is positive when its two inputs are positive. -/
lemma exactA_pos {g : ℕ} {H : ℤ} (hH : 1 ≤ H) {s x : ℝ} (hs0 : 0 < s) (hx0 : 0 < x) :
    0 < exactA g H s x := by
  unfold exactA
  have hH' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  positivity

/-- The free input bounds the exact scale from above. -/
lemma exactA_le_x {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {s x : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exactA g H s x ≤ x := by
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu0 : 0 ≤ s * x / (2 * (H : ℝ)) := by positivity
  have hu_le : s * x / (2 * (H : ℝ)) ≤ x := by
    rw [div_le_iff₀ (by linarith)]
    have hsx : s * x ≤ x := (mul_le_mul_of_nonneg_right hs1 hx0).trans (by linarith)
    nlinarith
  have hu1 : s * x / (2 * (H : ℝ)) ≤ 1 := hu_le.trans hx1
  unfold exactA
  rw [← pow_mul]
  have hexp : 1 ≤ g * 2 ^ 22 := Nat.mul_pos hg (Nat.pos_of_ne_zero (by positivity))
  calc (s * x / (2 * (H : ℝ))) ^ (g * 2 ^ 22)
      ≤ (s * x / (2 * (H : ℝ))) ^ 1 := pow_le_pow_of_le_one hu0 hu1 hexp
    _ = s * x / (2 * (H : ℝ)) := pow_one _
    _ ≤ x := hu_le

/-- The star perturbation fits the base-network error budget. -/
lemma four_starN_sq_mul_r_le {a s : ℝ} (hp : RulerParams a s) :
    4 * (siteMainStarN : ℝ) ^ 2 * a ^ 2000 ≤ a ^ 1990 := by
  have ha_sm := a_le_inv_million hp
  have h10 : a ^ 10 ≤ ((1000000 : ℝ)⁻¹) ^ 10 := pow_le_pow_left₀ hp.a_pos.le ha_sm 10
  have hnum : 4 * (siteMainStarN : ℝ) ^ 2 * ((1000000 : ℝ)⁻¹) ^ 10 ≤ 1 := by
    unfold siteMainStarN; norm_num
  have hprod : 4 * (siteMainStarN : ℝ) ^ 2 * a ^ 10 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h10 (by positivity)).trans hnum
  have hsplit : a ^ 2000 = a ^ 10 * a ^ 1990 := by rw [← pow_add]
  rw [hsplit, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hp.a_pos.le 1990) hprod

/-- The total monitor perturbation is bounded by the previous power of the tolerance. -/
lemma starN_mul_eps60_le {a s : ℝ} (hp : RulerParams a s) :
    (siteMainStarN : ℝ) * (a ^ 400000) ^ 60 ≤ (a ^ 400000) ^ 59 := by
  have ha_sm := a_le_inv_million hp
  have hN : (siteMainStarN : ℝ) * a ^ 400000 ≤ 1 := by
    have h2 : a ^ 400000 ≤ a ^ 2 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
    have h3 : a ^ 2 ≤ ((1000000 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hp.a_pos.le ha_sm 2
    have h4 : (siteMainStarN : ℝ) * ((1000000 : ℝ)⁻¹) ^ 2 ≤ 1 := by
      unfold siteMainStarN; norm_num
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _)).trans h4
  have hsp : (a ^ 400000) ^ 60 = a ^ 400000 * (a ^ 400000) ^ 59 := by
    rw [pow_succ']
  rw [hsp, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (pow_nonneg hp.a_pos.le _) _) hN

/-- Each exterior label in the compiler list represents an exterior terminal. -/
lemma mem_starExtSet_of_list {n : ℕ} (hn : siteMainOverhead ≤ n) (r : ℝ)
    {v : ℕ} (hv : v ∈ starExtList) :
    ∃ hv' : v < n, (⟨v, hv'⟩ : Fin n) ∈ (siteMainStarData n hn r).extSet := by
  unfold starExtList at hv
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h36 | rfl | rfl
  · refine ⟨h36.trans (by unfold siteMainOverhead at hn; omega), ?_⟩
    unfold StarData.extSet siteMainStarData
    simp [h36]
  · refine ⟨(starSlotIdx_lt_scalarBase .rootC).trans
        (by have := scalarBase_add_leaves_lt_overhead; omega), ?_⟩
    unfold StarData.extSet StarData.c siteMainStarData; simp
  · refine ⟨(starSlotIdx_lt_scalarBase .rootD).trans
        (by have := scalarBase_add_leaves_lt_overhead; omega), ?_⟩
    unfold StarData.extSet StarData.d siteMainStarData; simp

/-- A listed non-monitor label represents a non-monitor terminal. -/
lemma mem_starNonMonSet_of_list {n : ℕ} (hn : siteMainOverhead ≤ n) (r : ℝ)
    {v : ℕ} (hv : v ∈ starNonMonList) :
    ∃ hv' : v < n, (⟨v, hv'⟩ : Fin n) ∈ (siteMainStarData n hn r).nonMonSet := by
  let sd := siteMainStarData n hn r
  have hlt_slot : ∀ s : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide,
      starSlotIdx s < n := fun s =>
    (starSlotIdx_lt_scalarBase s).trans (by have := scalarBase_add_leaves_lt_overhead; omega)
  have hslot_eq : ∀ s, (⟨starSlotIdx s, hlt_slot s⟩ : Fin n) = sd.loc s := fun _ => rfl
  unfold starNonMonList at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_finRange, true_and] at hv
  rcases hv with (((((((((hext | ⟨j, rfl⟩) | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨a, rfl⟩) | ⟨b, rfl⟩
  · obtain ⟨hv', hm⟩ := mem_starExtSet_of_list hn r hext
    refine ⟨hv', ?_⟩
    change (⟨v, hv'⟩ : Fin n) ∈ sd.nonMonSet
    unfold StarData.nonMonSet StarData.probeL
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ hm
  · refine ⟨hlt_slot (.mid j), ?_⟩
    rw [hslot_eq]; change sd.u j ∈ sd.nonMonSet
    unfold StarData.nonMonSet StarData.probeL
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot .switchU, ?_⟩
    rw [hslot_eq]; change sd.U ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_singleton_self _)
  · refine ⟨hlt_slot (.markM j), ?_⟩
    rw [hslot_eq]; change sd.BM j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.sockM j), ?_⟩
    rw [hslot_eq]; change sd.AM j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.witM j), ?_⟩
    rw [hslot_eq]; change sd.CM j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.markH j), ?_⟩
    rw [hslot_eq]; change sd.BH j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.sockH j), ?_⟩
    rw [hslot_eq]; change sd.AH j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.witH j), ?_⟩
    rw [hslot_eq]; change sd.CH j ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_left _ <|
      mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine ⟨hlt_slot (.tagL a), ?_⟩
    rw [hslot_eq]; change sd.tagL a ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_left _ <| mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  · refine ⟨hlt_slot (.tagR b), ?_⟩
    rw [hslot_eq]; change sd.tagR b ∈ sd.nonMonSet
    unfold StarData.nonMonSet
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ b))

/-! ### Exact scalar preservation & vanishing of all `2016` gates on `cleanStarNet` -/

/-- Attaching the probe stars preserves all scalar values and satisfies every gate. -/
lemma scalar_exact_and_gates_zero {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (_hK : 1 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹)) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    exactScalarEnv g H (pairConn μ') = pairConn μ' ∧
    pairConn μ' (scalarVar idxS) = (K : ℝ)⁻¹ ∧
    pairConn μ' (scalarVar idxX) = x ∧
    ∀ k : Fin siteMainNumGates, (gatePoly g H k).eval (pairConn μ') = 0 := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let G₀ := baseNet hn thresh
  have hnot_loc : ∀ m : Fin n, scalarRoot ≤ m.val → ∀ sl, sd.loc sl ≠ m := fun m hm sl hEq => by
    have hlt : (sd.loc sl).val < scalarBase := starSlotIdx_lt_scalarBase sl
    rw [hEq] at hlt; unfold scalarRoot at hm; omega
  have hsc_eq : ∀ k : Fin siteMainUsedScalars,
      pairConn μ' (scalarVar k.val) = exactScalarVal g H s x k.val := fun k => by
    have hroot_lt : scalarRoot < n := scalarRoot_lt_n hn
    have hleaf_lt : scalarLeaf k.val < n := scalarLeaf_lt_n hn k
    have hpair : pairConn μ' (scalarVar k.val) =
        connProb μ' ⟨scalarRoot, hroot_lt⟩ ⟨scalarLeaf k.val, hleaf_lt⟩ := by
      unfold scalarVar
      exact pairConn_of_lt μ' hroot_lt hleaf_lt
    rw [hpair]
    have hdisj := cleanStarNet_connProb_eq_of_disjoint hpS.h_pos sd G₀ baseEmb
      (baseBias g H K x) (a ^ 400000) (scalarStarSet n K)
      (scalarStarSet_closed hn thresh) (scalarStarSet_disjoint_starArm hn_ov (a ^ 2000))
      (hnot_loc ⟨scalarRoot, hroot_lt⟩ le_rfl)
      (hnot_loc ⟨scalarLeaf k.val, hleaf_lt⟩ (by dsimp only; unfold scalarRoot scalarLeaf; omega))
      ⟨⟨scalarRoot, hroot_lt⟩, rfl, le_rfl,
        by dsimp only; unfold scalarRoot scalarLeaf siteMainUsedScalars; omega⟩
      ⟨⟨scalarLeaf k.val, hleaf_lt⟩, rfl,
        by dsimp only; unfold scalarRoot scalarLeaf; omega,
        by dsimp only; have := k.isLt; unfold scalarLeaf; omega⟩
    exact hdisj.trans (baseNet_scalar_connProb_eq hn thresh H x k)
  have hs_val : pairConn μ' (scalarVar idxS) = s := by
    have h := hsc_eq ⟨idxS, by unfold idxS siteMainUsedScalars; omega⟩
    exact h.trans (exactScalarVal_idxS g H s x)
  have hx_val : pairConn μ' (scalarVar idxX) = x := by
    have h := hsc_eq ⟨idxX, by unfold idxX siteMainUsedScalars; omega⟩
    exact h.trans (exactScalarVal_idxX g H s x)
  have henv : exactScalarEnv g H (pairConn μ') = pairConn μ' := by
    funext e
    by_cases he : ∃ k : Fin siteMainNumGates, e = scalarVar (k.val + 2)
    · obtain ⟨k, rfl⟩ := he
      have hk_lt : k.val + 2 < siteMainUsedScalars := by
        have := k.isLt; unfold siteMainNumGates siteMainUsedScalars at *; omega
      rw [exactScalarEnv_scalarVar g H (pairConn μ') hk_lt, hs_val, hx_val]
      exact (hsc_eq ⟨k.val + 2, hk_lt⟩).symm
    · push Not at he
      exact exactScalarEnv_of_ne_gate g H (pairConn μ') e he
  refine ⟨henv, hs_val, hx_val, fun k => ?_⟩
  rw [← henv]
  unfold gatePoly
  rw [PolyList.eval_sub, PolyList.eval_mul, eval_sVar]
  have h0 := exactScalarEnv_gate_eq hg hH
    (base := pairConn μ')
    (by rw [hs_val]; exact ⟨hp.s_pos.le, hp.s_le_one⟩)
    (by rw [hx_val]; exact ⟨hx0.le, hx1⟩) k
  linarith only [h0]

/-- Attaching both stars changes a core or output reading by at most the stated error. -/
lemma abs_connProb_cleanStar_sub_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (u v : Fin n) (hu : u.val < siteMainCoreCount)
    (hv : v.val < siteMainCoreCount ∨ siteMainOverhead ≤ v.val) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    |connProb μ' u v - connProb ((baseNet hn thresh).termLaw baseEmb (baseBias g H K x)) u v| ≤
      a ^ 1990 := by
  intro hn_ov a sd hpS G' f' p' μ'
  have hreal := cleanStars_realize_sharp sd hpS (baseNet hn thresh) baseEmb
    (isBias_baseBias hg hH hK hx0 hx1)
  have hnot (w : Fin n) (hw : w.val < siteMainCoreCount ∨ siteMainOverhead ≤ w.val) :
      ∀ sl, sd.loc sl ≠ w := fun sl hEq => by
    have hge := siteMainCoreCount_le_starSlotIdx sl
    have hlt := starSlotIdx_lt_scalarBase sl
    have hov := scalarBase_add_leaves_lt_overhead
    have hval := congrArg Fin.val hEq
    dsimp only [sd, siteMainStarData] at hval
    omega
  rw [connProb_termLaw, connProb_termLaw]
  dsimp only [f']
  rw [cleanStarEmb_of_notMem_range sd baseEmb (hnot u (.inl hu)),
    cleanStarEmb_of_notMem_range sd baseEmb (hnot v hv)]
  exact (hreal.2.2.2 {π : Setoid (BaseV n K) | π (baseEmb u) (baseEmb v)}).trans
    (four_starN_sq_mul_r_le hp)

end Percolation.SiteMain
