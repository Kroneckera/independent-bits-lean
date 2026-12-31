/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Covariance

/-!
# Products of guard misses

The product of the conditional miss probabilities is a submartingale, with jumps controlling
individual changes. Pair covariances bound its initial discrepancy from the joint miss
probability. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteTrigger

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- **Product of `1 - m_i` is a submartingale** on any binary step where all `m_i` move in the
same direction (`m0 i ≤ m1 i` in `[0, 1]`). -/
theorem prod_one_sub_submartingale {ι : Type*} (s : Finset ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m0 m1 : ι → ℝ} (hm0 : ∀ i ∈ s, 0 ≤ m0 i) (hm1 : ∀ i ∈ s, m1 i ≤ 1)
    (hle : ∀ i ∈ s, m0 i ≤ m1 i) :
    ∏ i ∈ s, (1 - (q * m1 i + (1 - q) * m0 i)) ≤
      q * (∏ i ∈ s, (1 - m1 i)) + (1 - q) * (∏ i ∈ s, (1 - m0 i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmem : ∀ i ∈ s, i ∈ insert a s := fun _ hi => mem_insert_of_mem hi
    have hA_le : ∏ i ∈ s, (1 - m1 i) ≤ ∏ i ∈ s, (1 - m0 i) :=
      prod_le_prod₀ (fun i hi => sub_nonneg.2 (hm1 i (hmem i hi)))
        (fun i hi => sub_le_sub_left (hle i (hmem i hi)) 1)
    have hB_le : 1 - m1 a ≤ 1 - m0 a := sub_le_sub_left (hle a (mem_insert_self a s)) 1
    have hB_nn : 0 ≤ 1 - (q * m1 a + (1 - q) * m0 a) := by
      have : q * m1 a + (1 - q) * m0 a ≤ q * 1 + (1 - q) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hm1 a (mem_insert_self a s)) hq0)
          (mul_le_mul_of_nonneg_left ((hle a (mem_insert_self a s)).trans
            (hm1 a (mem_insert_self a s))) (by linarith))
      linarith
    have hih := ih (fun i hi => hm0 i (hmem i hi)) (fun i hi => hm1 i (hmem i hi))
      (fun i hi => hle i (hmem i hi))
    rw [prod_insert ha, prod_insert ha, prod_insert ha]
    set A1 := ∏ i ∈ s, (1 - m1 i)
    set A0 := ∏ i ∈ s, (1 - m0 i)
    set B1 := 1 - m1 a
    set B0 := 1 - m0 a
    have hBy : 1 - (q * m1 a + (1 - q) * m0 a) = q * B1 + (1 - q) * B0 := by
      dsimp [B1, B0]; ring
    have h1 : (q * B1 + (1 - q) * B0) * (∏ i ∈ s, (1 - (q * m1 i + (1 - q) * m0 i))) ≤
        (q * B1 + (1 - q) * B0) * (q * A1 + (1 - q) * A0) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have h2 : (q * B1 + (1 - q) * B0) * (q * A1 + (1 - q) * A0) =
        q * (B1 * A1) + (1 - q) * (B0 * A0) - q * (1 - q) * (B0 - B1) * (A0 - A1) := by ring
    have h3 : 0 ≤ q * (1 - q) * (B0 - B1) * (A0 - A1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hq0 (by linarith)) (sub_nonneg.2 hB_le))
        (sub_nonneg.2 hA_le)
    rw [hBy]; linarith

/-- **Jump lower bound for `Q = ∏ (1 - m_i)`**: if `∑ m0 ≤ 1/4` and `0 ≤ m0 ≤ m1 ≤ 1`,
then `(3 / 4) * (m1 i - m0 i) ≤ ∏ j, (1 - m0 j) - ∏ j, (1 - m1 j)`. -/
theorem prod_one_sub_jump_ge {m : ℕ} {m0 m1 : Fin m → ℝ}
    (hm0 : ∀ j, 0 ≤ m0 j) (hm1 : ∀ j, m1 j ≤ 1) (hle : ∀ j, m0 j ≤ m1 j)
    (hsum : ∑ j, m0 j ≤ 1 / 4) (i : Fin m) :
    (3 / 4 : ℝ) * (m1 i - m0 i) ≤ (∏ j, (1 - m0 j)) - ∏ j, (1 - m1 j) := by
  have hprod_ge : ∀ s : Finset (Fin m), 1 - ∑ j ∈ s, m0 j ≤ ∏ j ∈ s, (1 - m0 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have h1 : 0 ≤ 1 - m0 a := by linarith [hm0 a, hle a, hm1 a]
      have h2 : (1 - m0 a) * (1 - ∑ j ∈ s, m0 j) ≤ (1 - m0 a) * ∏ j ∈ s, (1 - m0 j) :=
        mul_le_mul_of_nonneg_left ih h1
      have h3 : 0 ≤ m0 a * ∑ j ∈ s, m0 j := mul_nonneg (hm0 a) (sum_nonneg fun j _ => hm0 j)
      nlinarith
  have herase_ge : 3 / 4 ≤ ∏ j ∈ univ.erase i, (1 - m0 j) := by
    have h1 := hprod_ge (univ.erase i)
    have h2 : ∑ j ∈ univ.erase i, m0 j ≤ ∑ j, m0 j :=
      sum_le_univ_sum_of_nonneg hm0
    linarith
  have herase_le : ∏ j ∈ univ.erase i, (1 - m1 j) ≤ ∏ j ∈ univ.erase i, (1 - m0 j) :=
    prod_le_prod₀ (fun j _ => sub_nonneg.2 (hm1 j)) (fun j _ => sub_le_sub_left (hle j) 1)
  rw [← mul_prod_erase univ (fun j => 1 - m0 j) (mem_univ i),
      ← mul_prod_erase univ (fun j => 1 - m1 j) (mem_univ i)]
  have hstep1 : (1 - m1 i) * ∏ j ∈ univ.erase i, (1 - m1 j) ≤
      (1 - m1 i) * ∏ j ∈ univ.erase i, (1 - m0 j) :=
    mul_le_mul_of_nonneg_left herase_le (sub_nonneg.2 (hm1 i))
  have hstep2 : (3 / 4 : ℝ) * (m1 i - m0 i) ≤
      (∏ j ∈ univ.erase i, (1 - m0 j)) * (m1 i - m0 i) :=
    mul_le_mul_of_nonneg_right herase_ge (sub_nonneg.2 (hle i))
  linarith

/-- **Harris lower and covariance upper bound for `V₀ = E[∏(1 - g_i)] - ∏(1 - E[g_i])`**
for monotone `[0, 1]`-valued functions `g_i` on a Bernoulli cube,
`0 ≤ E[∏(1 - g_i)] - ∏(1 - E[g_i]) ≤ ∑_{i < j} Cov(g_i, g_j)`. -/
theorem zero_le_prod_one_sub_sub_le_sum_cov {m : ℕ} {p : E → ℝ} (hp : IsBias p)
    (g : Fin m → (E → Bool) → ℝ)
    (hmono : ∀ i, Monotone (g i))
    (hg_mem : ∀ i ω, g i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernExp p (fun ω => ∏ i, (1 - g i ω)) - ∏ i, (1 - bernExp p (g i)) ∧
    bernExp p (fun ω => ∏ i, (1 - g i ω)) - ∏ i, (1 - bernExp p (g i)) ≤
      ∑ i : Fin m, ∑ j : Fin m with i < j, bernCov p (g i) (g j) := by
  have hm_mem : ∀ i, bernExp p (g i) ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨bernExp_nonneg hp fun ω => (hg_mem i ω).1,
     (bernExp_mono hp fun ω => (hg_mem i ω).2).trans_eq (bernExp_const p 1)⟩
  suffices hfin : ∀ n : ℕ, ∀ s : Finset (Fin m), s.card = n →
      0 ≤ bernExp p (fun ω => ∏ i ∈ s, (1 - g i ω)) - ∏ i ∈ s, (1 - bernExp p (g i)) ∧
      bernExp p (fun ω => ∏ i ∈ s, (1 - g i ω)) - ∏ i ∈ s, (1 - bernExp p (g i)) ≤
        ∑ i ∈ s, ∑ j ∈ s with i < j, bernCov p (g i) (g j) from
    hfin _ univ rfl
  intro n
  induction n with
  | zero =>
    intro s hs; rw [card_eq_zero.1 hs]; simp [bernExp_const]
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := card_pos.1 (by omega)
    let a := s.min' hne
    have ha_mem : a ∈ s := min'_mem s hne
    let t := s.erase a
    have ha_not : a ∉ t := notMem_erase a s
    have hs_eq : s = insert a t := (insert_erase ha_mem).symm
    have ha_lt : ∀ b ∈ t, a < b := fun b hb =>
      lt_of_le_of_ne (min'_le s b (mem_of_mem_erase hb)) (Ne.symm (ne_of_mem_erase hb))
    have ht_card : t.card = n := by rw [card_erase_of_mem ha_mem, hs]; omega
    have iht := ih t ht_card
    rw [hs_eq]
    set Pt : (E → Bool) → ℝ := fun ω => ∏ i ∈ t, (1 - g i ω)
    have hPt_anti : Antitone Pt := fun ω₁ ω₂ hω =>
      prod_le_prod₀ (fun i _ => sub_nonneg.2 (hg_mem i ω₂).2)
        (fun i _ => sub_le_sub_left (hmono i hω) 1)
    have hprod_eq : (fun ω => ∏ i ∈ insert a t, (1 - g i ω)) = fun ω => (1 - g a ω) * Pt ω :=
      funext fun ω => prod_insert ha_not
    rw [hprod_eq, prod_insert ha_not]
    have hcov_sw : bernCov p (fun ω => 1 - g a ω) Pt = bernCov p (g a) (fun ω => 1 - Pt ω) := by
      rw [bernCov, bernCov]
      have h1 : bernExp p (fun ω => (1 - g a ω) * Pt ω) =
          bernExp p Pt - bernExp p (fun ω => g a ω * Pt ω) := by
        rw [← bernExp_sub]; exact bernExp_congr p fun ω => by ring
      have h2 : bernExp p (fun ω => g a ω * (1 - Pt ω)) =
          bernExp p (g a) - bernExp p (fun ω => g a ω * Pt ω) := by
        rw [← bernExp_sub]; exact bernExp_congr p fun ω => by ring
      rw [h1, h2, bernExp_sub, bernExp_sub, bernExp_const]
      ring
    have hcov_nn : 0 ≤ bernCov p (fun ω => 1 - g a ω) Pt := by
      rw [hcov_sw]
      exact bernCov_nonneg hp (hmono a) fun ω₁ ω₂ hω => sub_le_sub_left (hPt_anti hω) 1
    have hcov_eq : bernExp p (fun ω => (1 - g a ω) * Pt ω) -
        (1 - bernExp p (g a)) * bernExp p Pt = bernCov p (fun ω => 1 - g a ω) Pt := by
      rw [bernCov, bernExp_sub, bernExp_const]
    have h1ma_mem : 1 - bernExp p (g a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hm_mem a).2, by linarith [(hm_mem a).1]⟩
    have htele : bernExp p (fun ω => (1 - g a ω) * Pt ω) -
        (1 - bernExp p (g a)) * ∏ i ∈ t, (1 - bernExp p (g i)) =
        bernCov p (fun ω => 1 - g a ω) Pt +
          (1 - bernExp p (g a)) * (bernExp p Pt - ∏ i ∈ t, (1 - bernExp p (g i))) := by
      linarith
    have hcov_le : bernCov p (fun ω => 1 - g a ω) Pt ≤ ∑ i ∈ t, bernCov p (g a) (g i) := by
      have hdiff_mono : Monotone fun ω => (∑ i ∈ t, g i ω) - (1 - Pt ω) := by
        intro ω₁ ω₂ hω
        have hstep : Pt ω₁ - Pt ω₂ ≤ ∑ i ∈ t, (g i ω₂ - g i ω₁) := by
          dsimp only [Pt]
          clear hcov_sw hcov_nn hcov_eq htele iht ha_not ha_lt hPt_anti hs_eq ht_card
          induction t using Finset.induction_on with
          | empty => simp
          | insert b r hb ihr =>
            rw [prod_insert hb, prod_insert hb, sum_insert hb]
            have h2 : 1 - g b ω₂ ≤ 1 := by linarith [(hg_mem b ω₂).1]
            have h4 : ∏ i ∈ r, (1 - g i ω₁) ≤ 1 :=
              prod_le_one₀ (fun i _ => sub_nonneg.2 (hg_mem i ω₁).2)
                (fun i _ => by linarith [(hg_mem i ω₁).1])
            have h5 : 0 ≤ g b ω₂ - g b ω₁ := sub_nonneg.2 (hmono b hω)
            have h6 : 0 ≤ (∏ i ∈ r, (1 - g i ω₁)) - ∏ i ∈ r, (1 - g i ω₂) :=
              sub_nonneg.2 (prod_le_prod₀ (fun i _ => sub_nonneg.2 (hg_mem i ω₂).2)
                (fun i _ => sub_le_sub_left (hmono i hω) 1))
            have hid : (1 - g b ω₁) * (∏ i ∈ r, (1 - g i ω₁)) -
                (1 - g b ω₂) * (∏ i ∈ r, (1 - g i ω₂)) =
                (g b ω₂ - g b ω₁) * (∏ i ∈ r, (1 - g i ω₁)) +
                (1 - g b ω₂) * ((∏ i ∈ r, (1 - g i ω₁)) - ∏ i ∈ r, (1 - g i ω₂)) := by ring
            have hm1 := mul_le_of_le_one_right h5 h4
            have hm2 := mul_le_of_le_one_left h6 h2
            linarith
        rw [sum_sub_distrib] at hstep
        linarith
      have hhar := bernCov_nonneg hp (hmono a) hdiff_mono
      have hlin : bernCov p (g a) (fun ω => (∑ i ∈ t, g i ω) - (1 - Pt ω)) =
          (∑ i ∈ t, bernCov p (g a) (g i)) - bernCov p (fun ω => 1 - g a ω) Pt := by
        rw [bernCov_sub_right, hcov_sw]
        congr 1
        rw [bernCov, bernExp_finset_sum]
        have hmul : (fun ω => g a ω * ∑ i ∈ t, g i ω) = fun ω => ∑ i ∈ t, g a ω * g i ω :=
          funext fun ω => mul_sum t _ _
        rw [hmul, bernExp_finset_sum, mul_sum, ← sum_sub_distrib]
        rfl
      linarith
    have hsum_eq : ∑ i ∈ insert a t, ∑ j ∈ insert a t with i < j, bernCov p (g i) (g j) =
        (∑ j ∈ t, bernCov p (g a) (g j)) +
          ∑ i ∈ t, ∑ j ∈ t with i < j, bernCov p (g i) (g j) := by
      rw [sum_insert ha_not]
      congr 1
      · refine sum_congr ?_ fun _ _ => rfl
        ext j; simp only [mem_filter, mem_insert]
        exact ⟨fun ⟨hj, hlt⟩ => hj.elim (fun h => absurd (h ▸ hlt) (lt_irrefl a)) id,
               fun hj => ⟨.inr hj, ha_lt j hj⟩⟩
      · refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
        ext j; simp only [mem_filter, mem_insert]
        exact ⟨fun ⟨hj, hlt⟩ => ⟨hj.elim (fun h => absurd (lt_trans (ha_lt i hi) (h ▸ hlt))
            (lt_irrefl a)) id, hlt⟩,
               fun ⟨hj, hlt⟩ => ⟨.inr hj, hlt⟩⟩
    rw [htele, hsum_eq]
    refine ⟨add_nonneg hcov_nn (mul_nonneg h1ma_mem.1 iht.1), ?_⟩
    have hmul := mul_le_of_le_one_left iht.1 h1ma_mem.2
    linarith

end Percolation.SiteTrigger
