/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.ParallelRates

/-!
# Weak moments at a permitted break

See `GUIDE.md` §10. Harris bounds the first two moments. Higher moments vanish on an
exceptional stage and factor on a parallel one. For two active weak probes the only
nonzero centered term in a product expansion is the term indexed by that pair.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

private theorem many_hits_le (C : SerialChain (Fin 6)) (s : Fin C.len)
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {M h : ℝ} (hM : 1 ≤ M) (hh : 0 < h) (U : Finset (Fin 4)) (hU : 3 ≤ U.card)
    (hsingle : ∀ i : Fin 4, bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
      (C.stages s).hitsEnd (weakProbe i) ω} / breakScreenPermProb C s side T ≤ M * h) :
    bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
      ∀ i ∈ U, (C.stages s).hitsEnd (weakProbe i) ω} / breakScreenPermProb C s side T ≤
      M ^ 4 * h ^ U.card := by
  let S := C.stages s
  rcases C.stage_kind s with hp | ⟨a, b, _, he⟩
  · have hind := isParallel_stagePerm_weak_indep S hp hs side T ∅ ∅ U
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    simp only [notMem_empty, false_implies, implies_true, true_and, prod_empty, one_mul] at hind
    refine hind.trans_le ?_
    have h0 := (stagePerm_pos hs side T).le
    refine (prod_le_prod₀ (fun i _ => div_nonneg (bernProb_nonneg S.isBias _) h0)
      (fun i _ => hsingle i)).trans ?_
    rw [prod_const, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hM ((card_le_univ U).trans_eq (Fintype.card_fin 4))) (pow_nonneg hh.le _)
  · have hsub : ¬U.image weakProbe ⊆ {a, b} := by
      intro hab
      have hc := (card_le_card hab).trans card_le_two
      rw [card_image_of_injective _ weakProbe_injective] at hc
      exact (by decide : ¬3 ≤ 2) (hU.trans hc)
    obtain ⟨p, hp, hn⟩ := not_subset.mp hsub
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hn
    have hempty : {ω | stagePerm S side T ω ∧ ∀ i ∈ U, S.hitsEnd (weakProbe i) ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hw =>
        (stage_not_hitsEnd_of_not_mem S _ (he _ hn.1 hn.2) ω).2.2 (hw.2 i hi)
    rw [hempty, bernProb_empty, zero_div]
    positivity

private theorem stage_perm_weak_moment_card2_le (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {M K : ℝ} (hM : 1 ≤ M)
    (hHit : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ M * h)
    (hCov : ∀ i j : Fin 4, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ K * h ^ 2)
    {i j : Fin 4} (hij : i ≠ j) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    bernProb S.bias {ω | stagePerm S side T ω ∧
        S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} / P_perm ≤
      (M ^ 4 + K) * h ^ 2 := by
  intro S P_perm
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hup : IsUpperSet ({ω | S.hitsEnd (weakProbe i) ω} ∩
      {ω | S.hitsEnd (weakProbe j) ω}) :=
    (S.isUpperSet_hitsEnd _).inter (S.isUpperSet_hitsEnd _)
  have hle1 : bernProb S.bias {ω | stagePerm S side T ω ∧
      S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} ≤
      P_perm * bernProb S.bias ({ω | S.hitsEnd (weakProbe i) ω} ∩
        {ω | S.hitsEnd (weakProbe j) ω}) :=
    bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias
      (isLowerSet_stagePerm S side T) hup
  have hcov_eq : bernProb S.bias ({ω | S.hitsEnd (weakProbe i) ω} ∩
      {ω | S.hitsEnd (weakProbe j) ω}) =
      S.hitProb (weakProbe i) * S.hitProb (weakProbe j) +
        S.hitCov (weakProbe i) (weakProbe j) := by
    rw [SerialStage.hitCov, bernCov_indicator_one]; simp [SerialStage.hitProb]
  have hM2' : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by decide)
  calc bernProb S.bias {ω | stagePerm S side T ω ∧
          S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} / P_perm
      ≤ bernProb S.bias ({ω | S.hitsEnd (weakProbe i) ω} ∩
          {ω | S.hitsEnd (weakProbe j) ω}) := (div_le_iff₀ hP_pos).2 (by linarith only [hle1])
    _ = S.hitProb (weakProbe i) * S.hitProb (weakProbe j) +
          S.hitCov (weakProbe i) (weakProbe j) := hcov_eq
    _ ≤ (M * h) * (M * h) + K * h ^ 2 := add_le_add
          (mul_le_mul (hHit i) (hHit j) (bernProb_nonneg S.isBias _) (mul_nonneg hM0 hh.le))
          (hCov i j hij)
    _ = (M ^ 2 + K) * h ^ 2 := by ring
    _ ≤ (M ^ 4 + K) * h ^ 2 := mul_le_mul_of_nonneg_right
          (add_le_add_left hM2' _) (sq_nonneg h)

/-- A joint weak hit costs one power of the small scale per probe. -/
theorem stage_perm_weak_moment_le (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {M K : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hHit : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ M * h)
    (hCov : ∀ i j : Fin 4, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ K * h ^ 2)
    (L' R' E' : Finset (Fin 4)) (hLR : Disjoint L' R') (hLE : Disjoint L' E')
    (hRE : Disjoint R' E') :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    bernProb S.bias {ω | stagePerm S side T ω ∧
        (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
        (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧
        (∀ k ∈ E', S.hitsEnd (weakProbe k) ω)} / P_perm ≤
      (M ^ 4 + K) * h ^ (L'.card + R'.card + E'.card) := by
  intro S P_perm
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hsingle : ∀ k : Fin 4,
      bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe k) ω} / P_perm ≤ M * h := by
    intro k; rw [div_le_iff₀ hP_pos]
    calc bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe k) ω}
        ≤ P_perm * S.hitProb (weakProbe k) :=
          bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias
            (isLowerSet_stagePerm S side T) (S.isUpperSet_hitsEnd _)
      _ ≤ P_perm * (M * h) := mul_le_mul_of_nonneg_left (hHit k) hP_pos.le
      _ = M * h * P_perm := mul_comm _ _
  set U : Finset (Fin 4) := L' ∪ R' ∪ E'
  have hUeq : U.card = L'.card + R'.card + E'.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hLE, hRE⟩),
      card_union_of_disjoint hLR]
  have hsubU : {ω | stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
      (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ (∀ k ∈ E', S.hitsEnd (weakProbe k) ω)} ⊆
      {ω | stagePerm S side T ω ∧ ∀ k ∈ U, S.hitsEnd (weakProbe k) ω} := by
    rintro ω ⟨hp, h1, h2, h3⟩; refine ⟨hp, fun k hk => ?_⟩
    simp only [U, mem_union] at hk
    rcases hk with (hk | hk) | hk
    · exact Or.inl (h1 k hk)
    · exact Or.inr (h2 k hk)
    · exact h3 k hk
  have hMpow : ∀ d ≤ 4, M ^ d ≤ M ^ 4 := fun d hd => pow_le_pow_right₀ hM hd
  by_cases hU0 : U.card = 0
  · rw [← hUeq, hU0, pow_zero, mul_one]
    have hM0' := hMpow 0 (by omega)
    calc bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧
            (∀ k ∈ E', S.hitsEnd (weakProbe k) ω)} / P_perm ≤ P_perm / P_perm :=
          div_le_div_of_nonneg_right (bernProb_mono S.isBias fun _ hω => hω.1) hP_pos.le
      _ = 1 := div_self hP_pos.ne'
      _ ≤ M ^ 4 + K := by simp only [pow_zero] at hM0'; linarith only [hM0', hK]
  · by_cases hU1 : U.card = 1
    · obtain ⟨k, hk⟩ := card_eq_one.1 hU1
      rw [← hUeq, hU1, pow_one]
      have hM1' := hMpow 1 (by omega); simp only [pow_one] at hM1'
      calc bernProb S.bias _ / P_perm
          ≤ bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe k) ω} / P_perm :=
            div_le_div_of_nonneg_right (bernProb_mono S.isBias fun ω hω =>
              ⟨(hsubU hω).1, (hsubU hω).2 k (hk ▸ mem_singleton_self k)⟩) hP_pos.le
        _ ≤ M * h := hsingle k
        _ ≤ (M ^ 4 + K) * h := mul_le_mul_of_nonneg_right (by linarith only [hM1', hK]) hh.le
    · by_cases hU2 : U.card = 2
      · obtain ⟨i, j, hij, hUij⟩ := card_eq_two.1 hU2
        rw [← hUeq, hU2]
        refine (div_le_div_of_nonneg_right (bernProb_mono S.isBias
          (B := {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe i) ω ∧
            S.hitsEnd (weakProbe j) ω}) fun ω hω =>
          ⟨(hsubU hω).1, (hsubU hω).2 i (hUij ▸ mem_insert_self i _),
            (hsubU hω).2 j (hUij ▸ mem_insert_of_mem (mem_singleton_self j))⟩)
          hP_pos.le).trans ?_
        exact stage_perm_weak_moment_card2_le C h hh s hs side T hM hHit hCov hij
      · rw [← hUeq]
        exact (div_le_div_of_nonneg_right (bernProb_mono S.isBias hsubU) hP_pos.le).trans
          ((many_hits_le C s hs side T hM hh U (by omega) hsingle).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (pow_nonneg hh.le _)))

/-- An identically missing probe has zero covariance in every orientation. -/
theorem localOrientCov_eq_zero_of_miss (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    {i : Fin 4} (hn : ∀ ω, ¬(C.stages s).hitsEnd (weakProbe i) ω) (j : Fin 4) (u v : Bool) :
    localOrientCov C h s i j u v = 0 := by
  have hu (ω) : ¬(if u then ω ∈ (C.stages s).hitEvent true (weakProbe i)
      else ω ∈ (C.stages s).hitEvent false (weakProbe i)) := by
    cases u
    · exact fun h => hn ω (Or.inl h)
    · exact fun h => hn ω (Or.inr h)
  simp only [localOrientCov, localOrientRate, hu, false_and, and_false, Set.ofPred_false,
    bernProb_empty, zero_div, zero_mul, sub_zero]

/-- Only the exceptional pair can have nonzero covariance. -/
theorem stage_perm_two_weak_cov_zero (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    {u₀ v₀ : Fin 4}
    (hExc : ∀ k : Fin 6, k ≠ weakProbe u₀ → k ≠ weakProbe v₀ →
      ∀ e, Sum.inr (Sum.inl k) ∉ (C.stages s).net.members e)
    (k l : Fin 4) (u v : Bool) (hne : (k ≠ u₀ ∧ k ≠ v₀) ∨ (l ≠ u₀ ∧ l ≠ v₀)) :
    localOrientCov C h s k l u v = 0 := by
  have hn (m : Fin 4) (hm : m ≠ u₀ ∧ m ≠ v₀) (ω) :
      ¬(C.stages s).hitsEnd (weakProbe m) ω :=
    (stage_not_hitsEnd_of_not_mem _ _
      (hExc _ (weakProbe_injective.ne hm.1) (weakProbe_injective.ne hm.2)) ω).2.2
  rcases hne with hk | hl
  · exact localOrientCov_eq_zero_of_miss C h s (hn k hk) l u v
  · rw [localOrientCov_comm]
    exact localOrientCov_eq_zero_of_miss C h s (hn l hl) k v u

private theorem stage_perm_two_weak_term_diff (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {u₀ v₀ : Fin 4} (huv : u₀ ≠ v₀)
    (hExc : ∀ k : Fin 6, k ≠ weakProbe u₀ → k ≠ weakProbe v₀ →
      ∀ e, Sum.inr (Sum.inl k) ∉ (C.stages s).net.members e)
    {L' R' : Finset (Fin 4)} (hdisj' : Disjoint L' R') :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let μL (i : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / (P_perm * h)
    let μR (j : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / (P_perm * h)
    bernProb S.bias {ω | stagePerm S side T ω ∧
        (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
        (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} / (P_perm * h ^ (L'.card + R'.card)) -
      (∏ i ∈ L', μL i) * (∏ j ∈ R', μR j) =
    if L' ∪ R' = {u₀, v₀} then
      localOrientCov C h s u₀ v₀ (decide (u₀ ∈ R')) (decide (v₀ ∈ R'))
    else 0 := by
  classical
  intro S P_perm μL μR
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hsc_no : ∀ (sc : Fin 2) (ω : Fin S.numEdges → Bool),
      ω ∉ S.hitEvent false (screenProbe sc) ∧ ω ∉ S.hitEvent true (screenProbe sc) ∧
        ¬S.hitsEnd (screenProbe sc) ω := fun sc ω =>
    stage_not_hitsEnd_of_not_mem S _ (hExc _ (weakProbe_ne_screenProbe u₀ sc).symm
      (weakProbe_ne_screenProbe v₀ sc).symm) ω
  have hperm_eq : ∀ ω, stagePerm S side T ω ↔
      (ω ∈ S.breakEvent ∧ ∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) := fun ω => by
    simp only [stagePerm]
    refine and_congr_right fun _ => ⟨fun _ sc => (hsc_no sc ω).2.2, fun _ sc => by
      cases side <;> simp [(hsc_no sc ω).1, (hsc_no sc ω).2.1]⟩
  have hP_eq : P_perm = breakNoScreensProb C s := by
    dsimp only [P_perm, breakNoScreensProb]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq]; exact hperm_eq ω
  have hμL_eq : ∀ k : Fin 4, μL k = localOrientRate C h s k false := fun k => by
    dsimp only [μL, localOrientRate]; rw [hP_eq]; congr 2; ext ω
    simp only [Set.mem_ofPred_eq, hperm_eq, Bool.false_eq_true, ↓reduceIte, and_assoc, S]
  have hμR_eq : ∀ k : Fin 4, μR k = localOrientRate C h s k true := fun k => by
    dsimp only [μR, localOrientRate]; rw [hP_eq]; congr 2; ext ω
    simp only [Set.mem_ofPred_eq, hperm_eq, ↓reduceIte, and_assoc, S]
  have hwk_no : ∀ (k : Fin 4), k ≠ u₀ → k ≠ v₀ → ∀ ω,
      ω ∉ S.hitEvent false (weakProbe k) ∧ ω ∉ S.hitEvent true (weakProbe k) ∧
        ¬S.hitsEnd (weakProbe k) ω := fun k hku hkv ω =>
    stage_not_hitsEnd_of_not_mem S _ (hExc _
      (weakProbe_injective.ne hku) (weakProbe_injective.ne hkv)) ω
  by_cases hsub : L' ∪ R' ⊆ {u₀, v₀}
  · by_cases heq2 : L' ∪ R' = {u₀, v₀}
    · simp only [heq2, ↓reduceIte]
      have hcard2 : L'.card + R'.card = 2 := by
        rw [← card_union_of_disjoint hdisj', heq2, card_pair huv]
      have hset_eq : {ω | stagePerm S side T ω ∧
          (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} =
          {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
          (if decide (u₀ ∈ R') then ω ∈ S.hitEvent true (weakProbe u₀)
            else ω ∈ S.hitEvent false (weakProbe u₀)) ∧
          (if decide (v₀ ∈ R') then ω ∈ S.hitEvent true (weakProbe v₀)
            else ω ∈ S.hitEvent false (weakProbe v₀))} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hperm_eq, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        let hit (k : Fin 4) := if decide (k ∈ R') then ω ∈ S.hitEvent true (weakProbe k)
          else ω ∈ S.hitEvent false (weakProbe k)
        trans ∀ k ∈ L' ∪ R', hit k
        · rw [forall_mem_union]
          exact and_congr (forall_congr' fun k => forall_congr' fun hk => by
              simp [hit, disjoint_left.mp hdisj' hk])
            (forall_congr' fun k => forall_congr' fun hk => by simp [hit, hk])
        · rw [heq2, forall_mem_insert]; simp only [mem_singleton, forall_eq, hit]
      have hprod_eq : (∏ i ∈ L', μL i) * (∏ j ∈ R', μR j) =
          localOrientRate C h s u₀ (decide (u₀ ∈ R')) *
          localOrientRate C h s v₀ (decide (v₀ ∈ R')) := by
        have h1 : (∏ i ∈ L', μL i) * (∏ j ∈ R', μR j) =
            ∏ k ∈ L' ∪ R', if k ∈ R' then μR k else μL k := by
          rw [prod_union hdisj']
          congr 1
          · exact prod_congr rfl fun i hi => by simp [disjoint_left.1 hdisj' hi]
          · exact prod_congr rfl fun j hj => by simp [hj]
        have h2 : (∏ k ∈ L' ∪ R', if k ∈ R' then μR k else μL k) =
            ∏ k ∈ L' ∪ R', localOrientRate C h s k (decide (k ∈ R')) :=
          prod_congr rfl fun k _ => by
            by_cases hkR : k ∈ R' <;> simp [hkR, hμL_eq, hμR_eq]
        rw [h1, h2, heq2, prod_pair huv]
      unfold localOrientCov; dsimp only
      rw [hcard2, hset_eq, hP_eq, hprod_eq]
      dsimp only [S]
      field_simp [hh.ne']
    · simp only [heq2, ↓reduceIte]
      have hle1 : L'.card + R'.card ≤ 1 := by
        rw [← card_union_of_disjoint hdisj']
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq2⟩)
        rw [card_pair huv] at hlt; omega
      by_cases h0 : L'.card + R'.card = 0
      · have hL0 : L' = ∅ := card_eq_zero.1 (by omega)
        have hR0 : R' = ∅ := card_eq_zero.1 (by omega)
        subst hL0; subst hR0
        simp only [notMem_empty, false_imp_iff, implies_true, and_true, card_empty,
          add_zero, pow_zero, mul_one, prod_empty]
        change P_perm / P_perm - 1 = 0
        rw [div_self hP_pos.ne', sub_self]
      · rcases Nat.eq_zero_or_pos L'.card with hL0 | hL1
        · have hL'0 : L' = ∅ := card_eq_zero.1 hL0
          obtain ⟨j, rfl⟩ := card_eq_one.1 (by omega : R'.card = 1)
          subst hL'0; simp [μR]
        · have hR'0 : R' = ∅ := card_eq_zero.1 (by omega)
          obtain ⟨i, rfl⟩ := card_eq_one.1 (by omega : L'.card = 1)
          subst hR'0; simp [μL]
  · have hne2 : L' ∪ R' ≠ {u₀, v₀} := fun h => hsub h.subset
    simp only [hne2, ↓reduceIte]
    obtain ⟨k, hkU, hknot⟩ := not_subset.1 hsub
    simp only [mem_insert, mem_singleton, not_or] at hknot
    have hno := hwk_no k hknot.1 hknot.2
    rcases mem_union.1 hkU with hkL | hkR
    · have hemp : {ω | stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} = ∅ := by
        ext ω; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, _⟩; exact (hno ω).1 (h1 k hkL)
      have hμ0 : μL k = 0 := by
        dsimp only [μL]
        have hemp' : {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe k)} = ∅ := by
          exact Set.eq_empty_of_forall_notMem fun ω hw => (hno ω).1 hw.2
        rw [hemp', bernProb_empty, zero_div]
      rw [hemp, bernProb_empty, zero_div, prod_eq_zero hkL hμ0, zero_mul, sub_self]
    · have hemp : {ω | stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} = ∅ := by
        ext ω; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, h2⟩; exact (hno ω).2.1 (h2 k hkR)
      have hμ0 : μR k = 0 := by
        dsimp only [μR]
        have hemp' : {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe k)} = ∅ := by
          exact Set.eq_empty_of_forall_notMem fun ω hw => (hno ω).2.1 hw.2
        rw [hemp', bernProb_empty, zero_div]
      rw [hemp, bernProb_empty, zero_div, prod_eq_zero hkR hμ0, mul_zero, sub_self]

/-- Only one summand survives in the exceptional moment defect. -/
theorem stage_perm_two_weak_diff_eq (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ}
    {u₀ v₀ : Fin 4} (huv : u₀ ≠ v₀)
    (hExc : ∀ k : Fin 6, k ≠ weakProbe u₀ → k ≠ weakProbe v₀ →
      ∀ e, Sum.inr (Sum.inl k) ∉ (C.stages s).net.members e) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let μL (i : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / (P_perm * h)
    let μR (j : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / (P_perm * h)
    let I_full := ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
      (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
        (bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
          (P_perm * h ^ (L'.card + R'.card)))
    I_full - (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j)) =
      if u₀ ∈ L ∪ R ∧ v₀ ∈ L ∪ R then
        (∏ i ∈ L \ {u₀, v₀}, a i) * (∏ j ∈ R \ {u₀, v₀}, b j) *
          localOrientCov C h s u₀ v₀ (decide (u₀ ∈ R)) (decide (v₀ ∈ R))
      else 0 := by
  classical
  intro S P_perm μL μR I_full
  have hprod_expand : (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j)) =
      ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
        (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
          ((∏ i ∈ L', μL i) * (∏ j ∈ R', μR j)) := by
    have h1 : ∏ i ∈ L, (a i + μL i) = ∏ i ∈ L, (μL i + a i) :=
      prod_congr rfl fun _ _ => add_comm _ _
    have h2 : ∏ j ∈ R, (b j + μR j) = ∏ j ∈ R, (μR j + b j) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, h2, prod_add (f := μL) (g := a),
      prod_add (f := μR) (g := b), sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hprod_expand]; dsimp only [I_full]
  rw [← sum_sub_distrib]
  have hstep : ∑ L' ∈ L.powerset,
        (∑ R' ∈ R.powerset, (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
          (bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
            (P_perm * h ^ (L'.card + R'.card))) -
         ∑ R' ∈ R.powerset, (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
          ((∏ i ∈ L', μL i) * (∏ j ∈ R', μR j))) =
      ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
        if L' ∪ R' = {u₀, v₀} then
          (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
            localOrientCov C h s u₀ v₀ (decide (u₀ ∈ R')) (decide (v₀ ∈ R'))
        else 0 := by
    refine sum_congr rfl fun L' hL' => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun R' hR' => ?_
    have hdisj' : Disjoint L' R' :=
      hLR.mono (mem_powerset.1 hL') (mem_powerset.1 hR')
    rw [← mul_sub, stage_perm_two_weak_term_diff C h hh s hs side T huv hExc hdisj']
    split_ifs <;> simp
  rw [hstep]
  by_cases huv_mem : u₀ ∈ L ∪ R ∧ v₀ ∈ L ∪ R
  · rw [ite_eq_left_iff.2 fun h => absurd huv_mem h]
    set L0 : Finset (Fin 4) := L ∩ {u₀, v₀}
    set R0 : Finset (Fin 4) := R ∩ {u₀, v₀}
    have hL0_mem : L0 ∈ L.powerset := mem_powerset.2 inter_subset_left
    have hR0_mem : R0 ∈ R.powerset := mem_powerset.2 inter_subset_left
    have hU0 : L0 ∪ R0 = {u₀, v₀} := by
      ext k; simp only [L0, R0, mem_union, mem_inter, mem_insert,
        mem_singleton]
      refine ⟨by rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> exact hk, ?_⟩
      rintro (rfl | rfl)
      · rcases mem_union.1 huv_mem.1 with h1 | h1 <;>
          [exact Or.inl ⟨h1, Or.inl rfl⟩; exact Or.inr ⟨h1, Or.inl rfl⟩]
      · rcases mem_union.1 huv_mem.2 with h1 | h1 <;>
          [exact Or.inl ⟨h1, Or.inr rfl⟩; exact Or.inr ⟨h1, Or.inr rfl⟩]
    have huniq : ∀ L' ∈ L.powerset, ∀ R' ∈ R.powerset,
        L' ∪ R' = {u₀, v₀} → L' = L0 ∧ R' = R0 := by
      intro L' hL' R' hR' heq
      have hLsub := mem_powerset.1 hL'
      have hRsub := mem_powerset.1 hR'
      constructor <;> ext k <;> simp only [L0, R0, mem_inter]
      · refine ⟨fun hk => ⟨hLsub hk, heq ▸ mem_union_left R' hk⟩, fun ⟨hkL, hkuv⟩ => ?_⟩
        exact (mem_union.1 (heq.symm ▸ hkuv)).resolve_right
          fun hkR' => disjoint_left.1 hLR hkL (hRsub hkR')
      · refine ⟨fun hk => ⟨hRsub hk, heq ▸ mem_union_right L' hk⟩, fun ⟨hkR, hkuv⟩ => ?_⟩
        exact (mem_union.1 (heq.symm ▸ hkuv)).resolve_left
          fun hkL' => disjoint_right.1 hLR hkR (hLsub hkL')
    rw [sum_eq_single L0, sum_eq_single R0]
    · have hLs : L \ L0 = L \ {u₀, v₀} := by ext k; simp [L0]
      have hRs : R \ R0 = R \ {u₀, v₀} := by ext k; simp [R0]
      have huR : (u₀ ∈ R0) ↔ (u₀ ∈ R) := by simp [R0]
      have hvR : (v₀ ∈ R0) ↔ (v₀ ∈ R) := by simp [R0]
      simp only [hU0, ↓reduceIte, hLs, hRs, huR, hvR]
    · intro R' hR' hne; split_ifs with hU
      · exact absurd (huniq L0 hL0_mem R' hR' hU).2 hne
      · rfl
    · intro h; exact absurd hR0_mem h
    · intro L' hL' hne
      refine sum_eq_zero fun R' hR' => ?_
      split_ifs with hU
      · exact absurd (huniq L' hL' R' hR' hU).1 hne
      · rfl
    · intro h; exact absurd hL0_mem h
  · simp only [huv_mem, ↓reduceIte]
    refine sum_eq_zero fun L' hL' => sum_eq_zero fun R' hR' => ?_
    split_ifs with hU
    · exfalso; apply huv_mem
      have hsub' : {u₀, v₀} ⊆ L ∪ R := hU ▸ union_subset_union
        (mem_powerset.1 hL') (mem_powerset.1 hR')
      exact ⟨hsub' (mem_insert_self u₀ _),
        hsub' (mem_insert_of_mem (mem_singleton_self v₀))⟩
    · rfl

private theorem cov_same_side_le (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (b : Bool) (A : Finset (Fin 4)) {i j : Fin 4} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    |localOrientCov C h s i j b b| ≤
      ∑ k ∈ A, ∑ l ∈ A, if k < l then |localOrientCov C h s k l b b| else 0 := by
  let f (k l : Fin 4) := if k < l then |localOrientCov C h s k l b b| else 0
  have nn (k l) : 0 ≤ f k l := by unfold f; split <;> positivity
  have bound {k l} (hk : k ∈ A) (hl : l ∈ A) (hlt : k < l) :
      |localOrientCov C h s k l b b| ≤ ∑ k ∈ A, ∑ l ∈ A, f k l := by
    rw [← show f k l = _ from ite_eq_left hlt]
    exact (single_le_sum (f := f k) (fun l _ => nn k l) hl).trans
      (single_le_sum (f := fun k => ∑ l ∈ A, f k l) (fun k _ => sum_nonneg fun l _ => nn k l) hk)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact bound hi hj hlt
  · rw [localOrientCov_comm]; exact bound hj hi hgt

/-- The oriented pair term is covered by the total covariance budget. -/
theorem stage_perm_two_weak_cov_le (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    {L R : Finset (Fin 4)} {u₀ v₀ : Fin 4} (huv : u₀ ≠ v₀)
    (huv_mem : u₀ ∈ L ∪ R ∧ v₀ ∈ L ∪ R) :
    |localOrientCov C h s u₀ v₀ (decide (u₀ ∈ R)) (decide (v₀ ∈ R))| ≤
      ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov C h s i j false false| else 0) +
      ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov C h s i j true true| else 0) +
      ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true| := by
  have hnn1 : 0 ≤ ∑ i ∈ L, ∑ j ∈ L,
      (if i < j then |localOrientCov C h s i j false false| else 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn2 : 0 ≤ ∑ i ∈ R, ∑ j ∈ R,
      (if i < j then |localOrientCov C h s i j true true| else 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn3 : 0 ≤ ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have cross {i j} (hi : i ∈ L) (hj : j ∈ R) :
      |localOrientCov C h s i j false true| ≤
        ∑ k ∈ L, ∑ l ∈ R, |localOrientCov C h s k l false true| :=
    (single_le_sum (f := fun l => |localOrientCov C h s i l false true|)
      (fun _ _ => abs_nonneg _) hj).trans (single_le_sum
        (f := fun k => ∑ l ∈ R, |localOrientCov C h s k l false true|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hi)
  by_cases hu : u₀ ∈ R <;> by_cases hv : v₀ ∈ R <;> simp only [hu, hv, decide_true, decide_false]
  · exact (cov_same_side_le C h s true R hu hv huv).trans
      ((le_add_of_nonneg_left hnn1).trans (le_add_of_nonneg_right hnn3))
  · rw [localOrientCov_comm]
    exact (cross ((mem_union.mp huv_mem.2).resolve_right hv) hu).trans
      (le_add_of_nonneg_left (add_nonneg hnn1 hnn2))
  · exact (cross ((mem_union.mp huv_mem.1).resolve_right hu) hv).trans
      (le_add_of_nonneg_left (add_nonneg hnn1 hnn2))
  · exact (cov_same_side_le C h s false L ((mem_union.mp huv_mem.1).resolve_right hu)
      ((mem_union.mp huv_mem.2).resolve_right hv) huv).trans
      ((le_add_of_nonneg_right hnn2).trans (le_add_of_nonneg_right hnn3))

end Percolation.BondChain
