/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.ProbeMoments

/-!
# Signed pair corrections in a permitted product

See `GUIDE.md` §10. Expand the two products separately. A parallel stage factors and an
exceptional stage with fewer than two active weak probes has no correction. Otherwise
only the two active coordinates can contribute to the defect.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

private lemma stage_perm_two_weak_pair_ne_zero (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    {u₀ v₀ i j : Fin 4} (huv : u₀ ≠ v₀) (hij : i ≠ j) (u v : Bool)
    (hset : ({i, j} : Finset (Fin 4)) ≠ {u₀, v₀})
    (hcov_zero_of_ne : ∀ (k l : Fin 4) (u v : Bool),
      (k ≠ u₀ ∧ k ≠ v₀) ∨ (l ≠ u₀ ∧ l ≠ v₀) → localOrientCov C h s k l u v = 0) :
    ¬(u₀ ∈ ({i, j} : Finset (Fin 4)) ∧ v₀ ∈ ({i, j} : Finset (Fin 4))) ∧
      localOrientCov C h s i j u v = 0 := by
  have hnot : ¬(u₀ ∈ ({i, j} : Finset (Fin 4)) ∧ v₀ ∈ ({i, j} : Finset (Fin 4))) := by
    rintro ⟨hu, hv⟩; apply hset
    exact (eq_of_subset_of_card_le
      (insert_subset_iff.2 ⟨hu, singleton_subset_iff.2 hv⟩)
      (by rw [card_pair huv, card_pair hij])).symm
  refine ⟨hnot, hcov_zero_of_ne i j u v ?_⟩
  by_contra hcon; push Not at hcon; apply hnot
  have hi : i = u₀ ∨ i = v₀ := by
    by_cases h1 : i = u₀
    · exact Or.inl h1
    · exact Or.inr (hcon.1 h1)
  have hj : j = u₀ ∨ j = v₀ := by
    by_cases h1 : j = u₀
    · exact Or.inl h1
    · exact Or.inr (hcon.2 h1)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
  · exact ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
  · exact absurd rfl hij

private theorem stage_perm_two_weak_pair_cases (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    {L R : Finset (Fin 4)} {a b μL μR : Fin 4 → ℝ} {I_full : ℝ}
    {u₀ v₀ : Fin 4} (huv : u₀ ≠ v₀)
    (hdiff_eq : I_full - (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j)) =
      if u₀ ∈ L ∪ R ∧ v₀ ∈ L ∪ R then
        (∏ i ∈ L \ {u₀, v₀}, a i) * (∏ j ∈ R \ {u₀, v₀}, b j) *
          localOrientCov C h s u₀ v₀ (decide (u₀ ∈ R)) (decide (v₀ ∈ R))
      else 0)
    (hcov_zero_of_ne : ∀ (k l : Fin 4) (u v : Bool),
      (k ≠ u₀ ∧ k ≠ v₀) ∨ (l ≠ u₀ ∧ l ≠ v₀) → localOrientCov C h s k l u v = 0) :
    (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
      I_full = (a i + μL i) * (a j + μL j) + localOrientCov C h s i j false false) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
      I_full = (a i + μL i) * (b j + μR j) + localOrientCov C h s i j false true) ∧
    (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
      I_full = (b i + μR i) * (b j + μR j) + localOrientCov C h s i j true true) := by
  have hpair_eq : ∀ {i j : Fin 4}, i ≠ j → ({i, j} : Finset (Fin 4)) = {u₀, v₀} →
      (i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀) := fun {i j} hij hset => by
    have hi : i ∈ ({u₀, v₀} : Finset (Fin 4)) := hset ▸ mem_insert_self i _
    have hj : j ∈ ({u₀, v₀} : Finset (Fin 4)) :=
      hset ▸ mem_insert_of_mem (mem_singleton_self j)
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hij
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hL hR
    rw [hL, hR] at hdiff_eq
    simp only [union_empty, prod_pair hij, prod_empty, mul_one,
      notMem_empty, decide_false] at hdiff_eq
    by_cases hset : ({i, j} : Finset (Fin 4)) = {u₀, v₀}
    · have huv_in : u₀ ∈ ({i, j} : Finset (Fin 4)) ∧ v₀ ∈ ({i, j} : Finset (Fin 4)) := by
        rw [hset]; exact ⟨mem_insert_self _ _,
          mem_insert_of_mem (mem_singleton_self _)⟩
      rw [ite_eq_left_iff.2 fun h => absurd huv_in h] at hdiff_eq
      simp only [hset, Finset.sdiff_self, empty_sdiff, prod_empty, one_mul]
        at hdiff_eq
      have hcov_eq : localOrientCov C h s u₀ v₀ false false =
          localOrientCov C h s i j false false := by
        rcases hpair_eq hij hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact localOrientCov_comm C h s _ _ false false
      linarith only [hdiff_eq, hcov_eq]
    · obtain ⟨hnot, hcov0⟩ :=
        stage_perm_two_weak_pair_ne_zero C h s huv hij false false hset hcov_zero_of_ne
      simp only [hnot, ↓reduceIte] at hdiff_eq; linarith only [hdiff_eq, hcov0]
  · intro i j hij hL hR
    rw [hL, hR] at hdiff_eq
    have hun : ({i} ∪ {j} : Finset (Fin 4)) = {i, j} := by ext x; simp
    rw [hun] at hdiff_eq
    simp only [prod_singleton, mem_singleton] at hdiff_eq
    by_cases hset : ({i, j} : Finset (Fin 4)) = {u₀, v₀}
    · have huv_in : u₀ ∈ ({i, j} : Finset (Fin 4)) ∧ v₀ ∈ ({i, j} : Finset (Fin 4)) := by
        rw [hset]; exact ⟨mem_insert_self _ _,
          mem_insert_of_mem (mem_singleton_self _)⟩
      have hLs : ({i} : Finset (Fin 4)) \ {u₀, v₀} = ∅ := by
        rw [sdiff_eq_empty_iff_subset, ← hset]; exact singleton_subset_iff.2
          (mem_insert_self _ _)
      have hRs : ({j} : Finset (Fin 4)) \ {u₀, v₀} = ∅ := by
        rw [sdiff_eq_empty_iff_subset, ← hset]; exact singleton_subset_iff.2
          (mem_insert_of_mem (mem_singleton_self _))
      rw [ite_eq_left_iff.2 fun h => absurd huv_in h] at hdiff_eq
      simp only [hLs, hRs, prod_empty, one_mul] at hdiff_eq
      have hcov_eq : localOrientCov C h s u₀ v₀ (decide (u₀ = j)) (decide (v₀ = j)) =
          localOrientCov C h s i j false true := by
        rcases hpair_eq hij hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [huv]
        · simp [huv.symm, localOrientCov_comm]
      linarith only [hdiff_eq, hcov_eq]
    · obtain ⟨hnot, hcov0⟩ :=
        stage_perm_two_weak_pair_ne_zero C h s huv hij false true hset hcov_zero_of_ne
      simp only [hnot, ↓reduceIte] at hdiff_eq; linarith only [hdiff_eq, hcov0]
  · intro i j hij hL hR
    rw [hL, hR] at hdiff_eq
    simp only [empty_union, prod_pair hij, prod_empty, one_mul] at hdiff_eq
    by_cases hset : ({i, j} : Finset (Fin 4)) = {u₀, v₀}
    · have huv_in : u₀ ∈ ({i, j} : Finset (Fin 4)) ∧ v₀ ∈ ({i, j} : Finset (Fin 4)) := by
        rw [hset]; exact ⟨mem_insert_self _ _,
          mem_insert_of_mem (mem_singleton_self _)⟩
      rw [ite_eq_left_iff.2 fun h => absurd huv_in h] at hdiff_eq
      simp only [hset, Finset.sdiff_self, empty_sdiff, prod_empty, one_mul,
        mem_insert, mem_singleton, true_or, or_true, decide_true] at hdiff_eq
      have hcov_eq : localOrientCov C h s u₀ v₀ true true =
          localOrientCov C h s i j true true := by
        rcases hpair_eq hij hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact localOrientCov_comm C h s _ _ true true
      linarith only [hdiff_eq, hcov_eq]
    · obtain ⟨hnot, hcov0⟩ :=
        stage_perm_two_weak_pair_ne_zero C h s huv hij true true hset hcov_zero_of_ne
      simp only [hnot, ↓reduceIte] at hdiff_eq; linarith only [hdiff_eq, hcov0]

private theorem stage_perm_prod_exp_two_weak (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ} {A_bd : ℝ} (hA1 : 1 ≤ A_bd)
    (ha : ∀ i ∈ L, 0 ≤ a i ∧ a i ≤ A_bd) (hb : ∀ j ∈ R, 0 ≤ b j ∧ b j ≤ A_bd)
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
    let covSum : ℝ :=
      ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov C h s i j false false| else 0) +
      ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov C h s i j true true| else 0) +
      ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true|
    |I_full - (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j))| ≤ A_bd ^ 2 * covSum ∧
    (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
      I_full = (a i + μL i) * (a j + μL j) + localOrientCov C h s i j false false) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
      I_full = (a i + μL i) * (b j + μR j) + localOrientCov C h s i j false true) ∧
    (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
      I_full = (b i + μR i) * (b j + μR j) + localOrientCov C h s i j true true) := by
  intro S P_perm μL μR I_full covSum
  have hcov_nn : 0 ≤ covSum := add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have hdiff_eq := stage_perm_two_weak_diff_eq C h hh s hs side T hLR (a := a) (b := b) huv hExc
  refine ⟨?_, stage_perm_two_weak_pair_cases C h s huv hdiff_eq
    (stage_perm_two_weak_cov_zero C h s hExc)⟩
  rw [hdiff_eq]
  split_ifs with huv_mem
  · rw [abs_mul, abs_mul]
    have hcard_rem : (L \ {u₀, v₀}).card + (R \ {u₀, v₀}).card ≤ 2 := by
      have hdisj_s : Disjoint (L \ {u₀, v₀}) (R \ {u₀, v₀}) :=
        hLR.mono sdiff_subset sdiff_subset
      rw [← card_union_of_disjoint hdisj_s]
      have hsub_c : (L \ {u₀, v₀}) ∪ (R \ {u₀, v₀}) ⊆ univ \ {u₀, v₀} := by
        intro k hk
        simp only [mem_union, mem_sdiff, mem_univ, true_and] at hk ⊢
        rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
      have hc2 : (univ \ ({u₀, v₀} : Finset (Fin 4))).card = 2 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin,
          card_pair huv]
      exact (card_le_card hsub_c).trans_eq hc2
    have hA0 : 0 ≤ A_bd := zero_le_one.trans hA1
    have hprod_le : |∏ i ∈ L \ {u₀, v₀}, a i| * |∏ j ∈ R \ {u₀, v₀}, b j| ≤ A_bd ^ 2 := by
      have h1 : |∏ i ∈ L \ {u₀, v₀}, a i| ≤ A_bd ^ (L \ {u₀, v₀}).card := by
        rw [abs_prod]
        calc ∏ i ∈ L \ {u₀, v₀}, |a i| ≤ ∏ _i ∈ L \ {u₀, v₀}, A_bd :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => by
                have h := ha i (sdiff_subset hi); rw [abs_of_nonneg h.1]; exact h.2
          _ = A_bd ^ (L \ {u₀, v₀}).card := by simp
      have h2 : |∏ j ∈ R \ {u₀, v₀}, b j| ≤ A_bd ^ (R \ {u₀, v₀}).card := by
        rw [abs_prod]
        calc ∏ j ∈ R \ {u₀, v₀}, |b j| ≤ ∏ _j ∈ R \ {u₀, v₀}, A_bd :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => by
                have h := hb j (sdiff_subset hj); rw [abs_of_nonneg h.1]; exact h.2
          _ = A_bd ^ (R \ {u₀, v₀}).card := by simp
      calc _ ≤ A_bd ^ (L \ {u₀, v₀}).card * A_bd ^ (R \ {u₀, v₀}).card :=
            mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hA0 _)
        _ = A_bd ^ ((L \ {u₀, v₀}).card + (R \ {u₀, v₀}).card) := (pow_add _ _ _).symm
        _ ≤ A_bd ^ 2 := pow_le_pow_right₀ hA1 hcard_rem
    exact mul_le_mul hprod_le (stage_perm_two_weak_cov_le C h s huv huv_mem)
      (abs_nonneg _) (sq_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (sq_nonneg _) hcov_nn

open scoped Classical in
/-- Expand the permitted product into joint hit probabilities. -/
theorem stage_perm_I_full_expand (C : SerialChain (Fin 6)) (h : ℝ)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2))
    (L R : Finset (Fin 4)) (a b : Fin 4 → ℝ) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    bernExp S.bias (fun ω =>
      if stagePerm S side T ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω))
      else 0) / P_perm =
    ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
      (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
        (bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
          (P_perm * h ^ (L'.card + R'.card))) := by
  classical
  intro S P_perm ξ η
  have hterm_exp : ∀ (L' R' : Finset (Fin 4)),
      bernExp S.bias (fun ω => if stagePerm S side T ω then
          (∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω) else 0) / P_perm =
        bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
              (P_perm * h ^ (L'.card + R'.card)) := by
    intro L' R'
    have hpt : ∀ ω, (if stagePerm S side T ω then
          (∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω) else 0) =
        (1 / h ^ (L'.card + R'.card)) *
          (if stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) then 1 else 0) := by
      intro ω
      have h1 : ∏ i ∈ L', ξ i ω =
          (if ∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h ^ L'.card := by
        simp only [ξ, prod_div_distrib, prod_const, prod_boole]
        congr 1; exact ite_cond_congr rfl
      have h2 : ∏ j ∈ R', η j ω =
          (if ∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j) then (1 : ℝ) else 0) / h ^ R'.card := by
        simp only [η, prod_div_distrib, prod_const, prod_boole]
        congr 1; exact ite_cond_congr rfl
      rw [h1, h2]
      have hmul : ((if ∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i) then
        (1 : ℝ) else 0) / h ^ L'.card) *
          ((if ∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j) then (1 : ℝ) else 0) / h ^ R'.card) =
          (1 / h ^ (L'.card + R'.card)) *
            (if (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
                (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) then (1 : ℝ) else 0) := by
        rw [div_mul_div_comm, ite_zero_mul_ite_zero, one_mul, pow_add]; ring
      rw [hmul]
      by_cases hp : stagePerm S side T ω
      · simp only [hp, true_and, ↓reduceIte]
      · simp only [hp, false_and, ↓reduceIte, mul_zero]
    rw [bernExp_congr S.bias hpt, bernExp_const_mul, bernExp_ite_one]; ring
  have hpt : ∀ ω, (if stagePerm S side T ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) =
      ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
        ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j)) *
          (if stagePerm S side T ω then (∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω) else 0) := by
    intro ω
    have h1 : ∏ i ∈ L, (a i + ξ i ω) = ∏ i ∈ L, (ξ i ω + a i) :=
      prod_congr rfl fun _ _ => add_comm _ _
    have h2 : ∏ j ∈ R, (b j + η j ω) = ∏ j ∈ R, (η j ω + b j) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, h2, prod_add (f := fun i => ξ i ω) (g := a),
      prod_add (f := fun j => η j ω) (g := b), sum_mul_sum]
    by_cases hp : stagePerm S side T ω
    · simp only [hp, ↓reduceIte]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp [hp]
  rw [bernExp_congr S.bias hpt, bernExp_finset_sum, sum_div]
  refine sum_congr rfl fun L' _ => ?_
  rw [bernExp_finset_sum, sum_div]
  refine sum_congr rfl fun R' _ => ?_
  rw [bernExp_const_mul, mul_div_assoc, hterm_exp L' R']

private theorem stage_perm_atmost1_eq (C : SerialChain (Fin 6)) (h : ℝ)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (hP_pos : 0 < bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω})
    (hatmost1 : ∀ (k l : Fin 4), k ≠ l →
      (∀ ω, ¬(C.stages s).hitsEnd (weakProbe k) ω) ∨
      (∀ ω, ¬(C.stages s).hitsEnd (weakProbe l) ω)) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let μL (i : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / (P_perm * h)
    let μR (j : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / (P_perm * h)
    (∀ L' ∈ L.powerset, ∀ R' ∈ R.powerset,
      bernProb S.bias {ω | stagePerm S side T ω ∧
        (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
        (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} / (P_perm * h ^ (L'.card + R'.card)) =
      (∏ i ∈ L', μL i) * (∏ j ∈ R', μR j)) ∧
    (∀ k l : Fin 4, k ≠ l → ∀ u v : Bool, localOrientCov C h s k l u v = 0) := by
  classical
  intro S P_perm μL μR
  refine ⟨?_, ?_⟩
  · intro L' hL' R' hR'
    have hdisj' : Disjoint L' R' :=
      hLR.mono (mem_powerset.1 hL') (mem_powerset.1 hR')
    by_cases hge2 : 2 ≤ (L' ∪ R').card
    · obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.1 (by omega : 1 < (L' ∪ R').card)
      have hdead : ∀ m ∈ L' ∪ R', (∀ ω, ¬S.hitsEnd (weakProbe m) ω) →
          bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} / (P_perm * h ^ (L'.card + R'.card)) =
          (∏ i ∈ L', μL i) * (∏ j ∈ R', μR j) := by
        intro m hm hno
        rcases mem_union.1 hm with hmL | hmR
        · have hemp : {ω | stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} = ∅ := by
            ext ω; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, h1, _⟩; exact hno ω (Or.inl (h1 m hmL))
          have hμ0 : μL m = 0 := by
            dsimp only [μL]
            have hemp' : {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe m)} = ∅ := by
              ext ω; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, h1⟩; exact hno ω (Or.inl h1)
            rw [hemp', bernProb_empty, zero_div]
          rw [hemp, bernProb_empty, zero_div, prod_eq_zero hmL hμ0, zero_mul]
        · have hemp : {ω | stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} = ∅ := by
            ext ω; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, _, h2⟩; exact hno ω (Or.inr (h2 m hmR))
          have hμ0 : μR m = 0 := by
            dsimp only [μR]
            have hemp' : {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe m)} = ∅ := by
              ext ω; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, h2⟩; exact hno ω (Or.inr h2)
            rw [hemp', bernProb_empty, zero_div]
          rw [hemp, bernProb_empty, zero_div, prod_eq_zero hmR hμ0, mul_zero]
      rcases hatmost1 k l hkl with hno | hno
      · exact hdead k hk hno
      · exact hdead l hl hno
    · have hle1 : L'.card + R'.card ≤ 1 := by
        rw [← card_union_of_disjoint hdisj']; omega
      by_cases h0 : L'.card + R'.card = 0
      · have hL0 : L' = ∅ := card_eq_zero.1 (by omega)
        have hR0 : R' = ∅ := card_eq_zero.1 (by omega)
        subst hL0; subst hR0
        simp only [notMem_empty, false_imp_iff, implies_true, and_true, card_empty,
          add_zero, pow_zero, mul_one, prod_empty]
        change P_perm / P_perm = 1
        exact div_self hP_pos.ne'
      · rcases Nat.eq_zero_or_pos L'.card with hL0 | hL1
        · have hL'0 : L' = ∅ := card_eq_zero.1 hL0
          obtain ⟨j, rfl⟩ := card_eq_one.1 (by omega : R'.card = 1)
          subst hL'0; simp [μR]
        · have hR'0 : R' = ∅ := card_eq_zero.1 (by omega)
          obtain ⟨i, rfl⟩ := card_eq_one.1 (by omega : L'.card = 1)
          subst hR'0; simp [μL]
  · intro k l hkl u v
    rcases hatmost1 k l hkl with hk | hl
    · exact localOrientCov_eq_zero_of_miss C h s hk l u v
    · rw [localOrientCov_comm]; exact localOrientCov_eq_zero_of_miss C h s hl k v u

open scoped Classical in
/-- The product error is bounded by pair covariances; for pairs it is exact. -/
theorem stage_perm_prod_expectation (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ} {A_bd : ℝ} (hA1 : 1 ≤ A_bd)
    (ha : ∀ i ∈ L, 0 ≤ a i ∧ a i ≤ A_bd) (hb : ∀ j ∈ R, 0 ≤ b j ∧ b j ≤ A_bd) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    let μL (i : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / (P_perm * h)
    let μR (j : Fin 4) : ℝ :=
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / (P_perm * h)
    let I_full := bernExp S.bias (fun ω =>
      if stagePerm S side T ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω))
      else 0) / P_perm
    let covSum : ℝ :=
      ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov C h s i j false false| else 0) +
      ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov C h s i j true true| else 0) +
      ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true|
    |I_full - (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j))| ≤ A_bd ^ 2 * covSum ∧
    (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
      I_full = (a i + μL i) * (a j + μL j) + localOrientCov C h s i j false false) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
      I_full = (a i + μL i) * (b j + μR j) + localOrientCov C h s i j false true) ∧
    (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
      I_full = (b i + μR i) * (b j + μR j) + localOrientCov C h s i j true true) := by
  classical
  intro S P_perm ξ η μL μR I_full covSum
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hcov_nn : 0 ≤ covSum := add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have hI_expand : I_full = ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
      (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
        (bernProb S.bias {ω | stagePerm S side T ω ∧
            (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
            (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
          (P_perm * h ^ (L'.card + R'.card))) :=
    stage_perm_I_full_expand C h s side T L R a b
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
  have htriv_case : (I_full = (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j))) →
      (∀ i j : Fin 4, i ≠ j → ∀ u v : Bool, localOrientCov C h s i j u v = 0) →
      |I_full - (∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j))| ≤ A_bd ^ 2 * covSum ∧
      (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
        I_full = (a i + μL i) * (a j + μL j) + localOrientCov C h s i j false false) ∧
      (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
        I_full = (a i + μL i) * (b j + μR j) + localOrientCov C h s i j false true) ∧
      (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
        I_full = (b i + μR i) * (b j + μR j) + localOrientCov C h s i j true true) := by
    intro hEq hCov0
    refine ⟨by rw [hEq, sub_self, abs_zero]; exact mul_nonneg (sq_nonneg _) hcov_nn,
      fun i j hij hL hR => by rw [hEq, hL, hR, hCov0 i j hij]; simp [prod_pair hij],
      fun i j hij hL hR => by rw [hEq, hL, hR, hCov0 i j hij]; simp,
      fun i j hij hL hR => by rw [hEq, hL, hR, hCov0 i j hij]; simp [prod_pair hij]⟩
  rcases C.stage_kind s with hPar | hExc
  · refine htriv_case ?_ (fun i j hij u v =>
      isParallel_localOrientCov_eq_zero C h s hPar hs hij u v)
    rw [hI_expand, hprod_expand]
    refine sum_congr rfl fun L' hL' => sum_congr rfl fun R' hR' => ?_
    congr 1
    have hdisj' : Disjoint L' R' := hLR.mono (mem_powerset.1 hL') (mem_powerset.1 hR')
    have hind := isParallel_stagePerm_weak_indep S hPar hs side T L' R' ∅ hdisj'
      (disjoint_empty_right _) (disjoint_empty_right _)
    simp only [notMem_empty, false_imp_iff, implies_true, and_true, prod_empty,
      mul_one] at hind
    rw [← div_div, hind]
    simp only [μL, μR, div_mul_eq_div_div, prod_div_distrib, prod_const, pow_add]
    ring
  · obtain ⟨i₀, j₀, hi₀j₀, hExc⟩ := hExc
    by_cases hboth : i₀.val < 4 ∧ j₀.val < 4
    · rw [hI_expand]
      let u₀ : Fin 4 := ⟨i₀.val, hboth.1⟩
      let v₀ : Fin 4 := ⟨j₀.val, hboth.2⟩
      have hu₀ : weakProbe u₀ = i₀ := Fin.ext rfl
      have hv₀ : weakProbe v₀ = j₀ := Fin.ext rfl
      have huv : u₀ ≠ v₀ := fun heq => hi₀j₀ (by rw [← hu₀, ← hv₀, heq])
      exact stage_perm_prod_exp_two_weak C h hh s hs side T hLR hA1 ha hb huv
        (fun k h1 h2 => hExc k (hu₀ ▸ h1) (hv₀ ▸ h2))
    · have hatmost1 : ∀ (k l : Fin 4), k ≠ l →
          (∀ ω, ¬S.hitsEnd (weakProbe k) ω) ∨ (∀ ω, ¬S.hitsEnd (weakProbe l) ω) := by
        intro k l hkl; by_contra hcon; push Not at hcon
        have hk : weakProbe k = i₀ ∨ weakProbe k = j₀ := by
          by_contra hne; push Not at hne; obtain ⟨ω, hω⟩ := hcon.1
          exact (stage_not_hitsEnd_of_not_mem S _ (hExc _ hne.1 hne.2) ω).2.2 hω
        have hl : weakProbe l = i₀ ∨ weakProbe l = j₀ := by
          by_contra hne; push Not at hne; obtain ⟨ω, hω⟩ := hcon.2
          exact (stage_not_hitsEnd_of_not_mem S _ (hExc _ hne.1 hne.2) ω).2.2 hω
        have hwk_ne : weakProbe k ≠ weakProbe l := weakProbe_injective.ne hkl
        rcases hk with hk | hk <;> rcases hl with hl | hl
        · exact hwk_ne (hk.trans hl.symm)
        · exact hboth ⟨hk ▸ k.isLt, hl ▸ l.isLt⟩
        · exact hboth ⟨hl ▸ l.isLt, hk ▸ k.isLt⟩
        · exact hwk_ne (hk.trans hl.symm)
      obtain ⟨hterm, hcov0⟩ := stage_perm_atmost1_eq C h s side T hLR hP_pos hatmost1
      refine htriv_case ?_ hcov0
      rw [hI_expand, hprod_expand]
      exact sum_congr rfl fun L' hL' => sum_congr rfl fun R' hR' =>
        congrArg _ (hterm L' hL' R' hR')

end Percolation.BondChain
