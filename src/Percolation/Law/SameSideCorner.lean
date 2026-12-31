/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.SquareLaw

/-!
# Same-side corners and the diagonal blocks

The corner inequality and the diagonal stability bound hold on the closure of
hyperedge laws.
See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Same-side corner comparison `(3)` -/

/-- **Same-side corner comparison on a finite hyperedge network**: via `Network.rootedWeight_mul_le`
with `U = {t 3}` and `B = {t 1}`,
`(P_{03} - h_0) * (P_{23} - h_2) ≤ (1 - P_{13}) * (P_{02} - h_1)`. -/
theorem sameSide_corner_ineq_termLaw {V E : Type*} [Finite V]
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin 4 → V) {p : E → ℝ} (hp : IsBias p) :
    let μ := G.termLaw t p
    (connProb μ 0 3 - cornerTriple μ 0) * (connProb μ 2 3 - cornerTriple μ 2) ≤
      (1 - connProb μ 1 3) * (connProb μ 0 2 - cornerTriple μ 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro μ
  let f : Finset V → ℝ := fun S => if t 0 ∈ S then 1 else 0
  let g : Finset V → ℝ := fun S => if t 2 ∈ S then 1 else 0
  have hf : Monotone f := fun S T hST => by
    dsimp only [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hST h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hg : Monotone g := fun S T hST => by
    dsimp only [g]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hST h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hmul := G.rootedWeight_mul_le hp {t 3} {t 1} hf hg
  have hdisj (ω : E → Bool) : Disjoint ({t 3} : Finset V) (G.cluster ω {t 1}) ↔
      ¬G.conn ω (t 1) (t 3) := by
    simp only [Finset.disjoint_singleton_left, Network.mem_cluster_singleton]
  have hmem (x : Fin 4) (ω : E → Bool) : t x ∈ G.cluster ω {t 3} ↔ G.conn ω (t 3) (t x) :=
    Network.mem_cluster_singleton
  have havoid : G.avoidProb p {t 3} {t 1} = 1 - connProb μ 1 3 := by
    rw [Network.avoidProb_apply, connProb_def, lawProb_termLaw, bernProb_def]
    have hsub : (1 : ℝ) - bernExp p (({ω : E → Bool | G.termPartition t ω ∈
        {π : Setoid (Fin 4) | π 1 3}}).indicator 1) =
        bernExp p (fun _ => 1) - bernExp p (({ω : E → Bool | G.termPartition t ω ∈
        {π : Setoid (Fin 4) | π 1 3}}).indicator 1) := by
      rw [bernExp_const]
    rw [hsub, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    simp only [hdisj, Set.indicator_apply, Set.mem_ofPred_eq, Network.termPartition_apply,
      Pi.one_apply]
    by_cases h13 : G.conn ω (t 1) (t 3) <;> simp [h13]
  have hrw_sub (x : Fin 4) :
      G.rootedWeight p {t 3} {t 1} (fun S => if t x ∈ S then 1 else 0) =
        connProb μ x 3 - lawProb μ {π | π x 3 ∧ π x 1} := by
    rw [Network.rootedWeight_apply, connProb_def, lawProb_termLaw, lawProb_termLaw,
      bernProb_def, bernProb_def, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    simp only [hdisj, hmem, Set.indicator_apply, Set.mem_ofPred_eq, Network.termPartition_apply,
      Pi.one_apply]
    by_cases h3x : G.conn ω (t 3) (t x) <;> by_cases h13 : G.conn ω (t 1) (t 3)
    · have hx3 : G.conn ω (t x) (t 3) := (G.conn ω).symm' h3x
      have hx1 : G.conn ω (t x) (t 1) := (G.conn ω).trans' hx3 ((G.conn ω).symm' h13)
      simp [h13, hx3, hx1]
    · have hx3 : G.conn ω (t x) (t 3) := (G.conn ω).symm' h3x
      have hnx1 : ¬G.conn ω (t x) (t 1) := fun hx1 =>
        h13 ((G.conn ω).trans' ((G.conn ω).symm' hx1) hx3)
      simp [h3x, h13, hx3, hnx1]
    · have hnx3 : ¬G.conn ω (t x) (t 3) := fun hx3 => h3x ((G.conn ω).symm' hx3)
      simp [h13, hnx3]
    · have hnx3 : ¬G.conn ω (t x) (t 3) := fun hx3 => h3x ((G.conn ω).symm' hx3)
      simp [h3x, h13, hnx3]
  have hf_eq : G.rootedWeight p {t 3} {t 1} f = connProb μ 0 3 - cornerTriple μ 0 := by
    rw [hrw_sub 0, cornerTriple_def]; rfl
  have hg_eq : G.rootedWeight p {t 3} {t 1} g = connProb μ 2 3 - cornerTriple μ 2 := by
    rw [hrw_sub 2, cornerTriple_def]
    congr 1; congr 1; ext π
    simp only [Set.mem_ofPred_eq, show (2 : Fin 4) - 1 = 1 by decide,
      show (2 : Fin 4) + 1 = 3 by decide, and_comm]
  have hfg_le : G.rootedWeight p {t 3} {t 1} (fun S => f S * g S) ≤
      connProb μ 0 2 - cornerTriple μ 1 := by
    rw [Network.rootedWeight_apply, connProb_def, cornerTriple_def, lawProb_termLaw,
      lawProb_termLaw, bernProb_def, bernProb_def, ← bernExp_sub]
    refine bernExp_mono hp fun ω => ?_
    simp only [f, g, hdisj, hmem, Set.indicator_apply, Set.mem_ofPred_eq,
      Network.termPartition_apply, Pi.one_apply, show (1 : Fin 4) - 1 = 0 by decide,
      show (1 : Fin 4) + 1 = 2 by decide]
    have hcase : (0 : ℝ) ≤ (if G.conn ω (t 0) (t 2) then 1 else 0) -
        (if G.conn ω (t 1) (t 0) ∧ G.conn ω (t 1) (t 2) then 1 else 0) := by
      by_cases h02 : G.conn ω (t 0) (t 2) <;> by_cases h10 : G.conn ω (t 1) (t 0) <;>
        by_cases h12 : G.conn ω (t 1) (t 2)
      all_goals first
        | exact absurd ((G.conn ω).trans' ((G.conn ω).symm' h10) h12) h02
        | simp only [h02, h10, h12, and_self, and_true, and_false, ↓reduceIte, sub_self, sub_zero,
            le_refl, zero_le_one]
    by_cases h13 : G.conn ω (t 1) (t 3)
    · simpa only [h13, not_true_eq_false, ↓reduceIte] using hcase
    · by_cases h30 : G.conn ω (t 3) (t 0) <;> by_cases h32 : G.conn ω (t 3) (t 2)
      · have h02 : G.conn ω (t 0) (t 2) := (G.conn ω).trans' ((G.conn ω).symm' h30) h32
        have hnot10 : ¬G.conn ω (t 1) (t 0) := fun h10 =>
          h13 ((G.conn ω).trans' h10 ((G.conn ω).symm' h30))
        simp only [h13, h30, h32, h02, hnot10, not_false_eq_true, false_and, ↓reduceIte, mul_one,
          sub_zero, le_refl]
      · simpa only [h13, h30, h32, not_false_eq_true, ↓reduceIte, mul_zero] using hcase
      · simpa only [h13, h30, h32, not_false_eq_true, ↓reduceIte, zero_mul] using hcase
      · simpa only [h13, h30, h32, not_false_eq_true, ↓reduceIte, mul_zero] using hcase
  rw [hf_eq, hg_eq, havoid] at hmul
  have hav_nn : 0 ≤ 1 - connProb μ 1 3 := by
    rw [← havoid]; exact G.avoidProb_nonneg hp _ _
  exact hmul.trans (mul_le_mul_of_nonneg_left hfg_le hav_nn)

/-- **Same-side corner comparison on `closure (hyperLaws (Fin 4))`** at every corner `i : Fin 4`:
`(P_{i-1,i+2} - h_{i-1}) * (P_{i+1,i+2} - h_{i+1}) ≤ (1 - P_{i,i+2}) * (P_{i-1,i+1} - h_i)`. -/
theorem sameSide_corner_ineq {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ closure (hyperLaws (Fin 4))) (i : Fin 4) :
    (connProb μ (i - 1) (i + 2) - cornerTriple μ (i - 1)) *
      (connProb μ (i + 1) (i + 2) - cornerTriple μ (i + 1)) ≤
      (1 - connProb μ i (i + 2)) * (connProb μ (i - 1) (i + 1) - cornerTriple μ i) := by
  have hclosed : IsClosed {ν : Setoid (Fin 4) → ℝ |
      (connProb ν (i - 1) (i + 2) - cornerTriple ν (i - 1)) *
        (connProb ν (i + 1) (i + 2) - cornerTriple ν (i + 1)) ≤
        (1 - connProb ν i (i + 2)) * (connProb ν (i - 1) (i + 1) - cornerTriple ν i)} := by
    have hcL : Continuous fun ν : Setoid (Fin 4) → ℝ =>
        (connProb ν (i - 1) (i + 2) - cornerTriple ν (i - 1)) *
          (connProb ν (i + 1) (i + 2) - cornerTriple ν (i + 1)) :=
      ((continuous_connProb _ _).sub (continuous_cornerTriple _)).mul
        ((continuous_connProb _ _).sub (continuous_cornerTriple _))
    have hcR : Continuous fun ν : Setoid (Fin 4) → ℝ =>
        (1 - connProb ν i (i + 2)) * (connProb ν (i - 1) (i + 1) - cornerTriple ν i) :=
      (continuous_const.sub (continuous_connProb _ _)).mul
        ((continuous_connProb _ _).sub (continuous_cornerTriple _))
    exact isClosed_le hcL hcR
  refine closure_minimal (fun ν hν => ?_) hclosed hμ
  obtain ⟨h, m, G, p, hp, rfl⟩ := hν
  let t : Fin 4 → Fin 4 ⊕ Fin h := fun j => Sum.inl (j + (i - 1))
  have hineq := sameSide_corner_ineq_termLaw G t hp
  have hcomap (a b : Fin 4) : connProb (G.termLaw t p) a b =
      connProb (G.termLaw Sum.inl p) (a + (i - 1)) (b + (i - 1)) := by
    have ht : t = Sum.inl ∘ (fun j : Fin 4 => j + (i - 1)) := rfl
    rw [ht, ← Network.lawComap_termLaw, connProb_def, connProb_def, lawProb_lawComap]; rfl
  have htrip (a : Fin 4) : cornerTriple (G.termLaw t p) a =
      cornerTriple (G.termLaw Sum.inl p) (a + (i - 1)) := by
    have ht : t = Sum.inl ∘ (fun j : Fin 4 => j + (i - 1)) := rfl
    rw [ht, ← Network.lawComap_termLaw, cornerTriple_def, cornerTriple_def, lawProb_lawComap]
    congr 1; ext π
    simp only [Set.mem_ofPred_eq, Setoid.comap_rel, add_sub_right_comm, add_right_comm]
  dsimp only at hineq
  simp only [hcomap, htrip] at hineq
  have ha0 : (0 : Fin 4) + (i - 1) = i - 1 := by fin_cases i <;> decide
  have ha1 : (1 : Fin 4) + (i - 1) = i := by fin_cases i <;> decide
  have ha2 : (2 : Fin 4) + (i - 1) = i + 1 := by fin_cases i <;> decide
  have ha3 : (3 : Fin 4) + (i - 1) = i + 2 := by fin_cases i <;> decide
  rwa [ha0, ha1, ha2, ha3] at hineq

/-- Upper bound `h_i - h_i^0 ≤ 3 * ε` for all four corners under 6-pair proximity to a small
reference square. -/
private theorem cornerTriple_sub_le_three_mul {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ closure (hyperLaws (Fin 4))) {r : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hclose : ∀ i j : Fin 4, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε) :
    ∀ i : Fin 4, cornerTriple μ i - cornerTriple (bondSquareLaw r) i ≤ 3 * ε := by
  set μ0 := bondSquareLaw r
  have hμ0_hyp : μ0 ∈ closure (hyperLaws (Fin 4)) :=
    subset_closure (bondLaws_subset_hyperLaws _ (bondSquareLaw_mem_bondLaws
      (fun i => ⟨(hr i).1, (hr i).2.trans (by norm_num)⟩)))
  have hnn : ∀ π, 0 ≤ μ π := PosetLaws.Laws.nonneg_of_mem_closure
    (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ)
  have hnn0 : ∀ π, 0 ≤ μ0 π := PosetLaws.Laws.nonneg_of_mem_closure
    (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ0_hyp)
  have hP0_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ0 i j ≤ 1 / 8 := fun {_ _} hij =>
    (connProb_bondSquareLaw_le hr hij).trans (by norm_num)
  have hP_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ i j ≤ 1 / 8 := fun {i j} hij => by
    have h1 := connProb_bondSquareLaw_le hr hij
    have h2 := (abs_le.1 (hclose i j)).2
    linarith
  have hP_nn : ∀ {ν : Setoid (Fin 4) → ℝ}, (∀ π, 0 ≤ ν π) → ∀ i j, 0 ≤ connProb ν i j :=
    fun hν i j => lawProb_nonneg hν _
  have htrip_le : ∀ {ν : Setoid (Fin 4) → ℝ}, (∀ π, 0 ≤ ν π) → ∀ i : Fin 4,
      cornerTriple ν i ≤ connProb ν i (i - 1) ∧ cornerTriple ν i ≤ connProb ν i (i + 1) := by
    intro ν hν i
    exact ⟨lawProb_mono hν fun π h => h.1, lawProb_mono hν fun π h => h.2⟩
  have htrip_le_diag : ∀ {ν : Setoid (Fin 4) → ℝ}, (∀ π, 0 ≤ ν π) → ∀ i : Fin 4,
      cornerTriple ν i ≤ connProb ν (i - 1) (i + 1) := fun hν i =>
    lawProb_mono hν fun π h => π.trans' (π.symm' h.1) h.2
  have hsub_nn : ∀ {ν : Setoid (Fin 4) → ℝ}, (∀ π, 0 ≤ ν π) → ∀ i : Fin 4,
      0 ≤ connProb ν (i - 1) (i + 2) - cornerTriple ν (i - 1) ∧
      0 ≤ connProb ν (i + 1) (i + 2) - cornerTriple ν (i + 1) := by
    intro ν hν i
    have h1 := (htrip_le hν (i - 1)).1
    have h2 := (htrip_le hν (i + 1)).2
    rw [show i - 1 - 1 = i + 2 by fin_cases i <;> decide] at h1
    rw [show i + 1 + 1 = i + 2 by fin_cases i <;> decide] at h2
    exact ⟨sub_nonneg.2 h1, sub_nonneg.2 h2⟩
  let M : ℝ := max (max (max (cornerTriple μ 0 - cornerTriple μ0 0)
    (cornerTriple μ 1 - cornerTriple μ0 1))
    (max (cornerTriple μ 2 - cornerTriple μ0 2)
    (cornerTriple μ 3 - cornerTriple μ0 3))) 0
  have hM_ge : ∀ i : Fin 4, cornerTriple μ i - cornerTriple μ0 i ≤ M := fun i => by
    fin_cases i
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hstep (i : Fin 4) :
      (7 / 8 : ℝ) * max (cornerTriple μ i - cornerTriple μ0 i) 0 ≤ (11 / 8) * ε + (1 / 4) * M := by
    by_cases hpos : cornerTriple μ i - cornerTriple μ0 i ≤ 0
    · rw [max_eq_right hpos, mul_zero]; positivity
    · push Not at hpos
      rw [max_eq_left hpos.le]
      have hineq := sameSide_corner_ineq hμ i
      have heq0 := sameSide_corner_eq_bondSquareLaw r i
      set a := connProb μ (i - 1) (i + 2) - cornerTriple μ (i - 1)
      set b := connProb μ (i + 1) (i + 2) - cornerTriple μ (i + 1)
      set d := 1 - connProb μ i (i + 2)
      set a0 := connProb μ0 (i - 1) (i + 2) - cornerTriple μ0 (i - 1)
      set b0 := connProb μ0 (i + 1) (i + 2) - cornerTriple μ0 (i + 1)
      set d0 := 1 - connProb μ0 i (i + 2)
      have ha_nn : 0 ≤ a := (hsub_nn hnn i).1
      have hb_nn : 0 ≤ b := (hsub_nn hnn i).2
      have ha0_nn : 0 ≤ a0 := (hsub_nn hnn0 i).1
      have hb0_nn : 0 ≤ b0 := (hsub_nn hnn0 i).2
      have hne1 : i - 1 ≠ i + 2 := by fin_cases i <;> decide
      have hne2 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have hne3 : i ≠ i + 2 := by fin_cases i <;> decide
      have hne4 : i - 1 ≠ i + 1 := by fin_cases i <;> decide
      have ha_le : a ≤ 1 / 8 := by
        have h1 := hP_le hne1; have h2 : 0 ≤ cornerTriple μ (i - 1) := lawProb_nonneg hnn _
        linarith only [h1, h2]
      have hb0_le : b0 ≤ 1 / 8 := by
        have h1 := hP0_le hne2; have h2 : 0 ≤ cornerTriple μ0 (i + 1) := lawProb_nonneg hnn0 _
        linarith only [h1, h2]
      have hd_ge : 7 / 8 ≤ d := by have h1 := hP_le hne3; linarith only [h1]
      have hd_le : d ≤ 1 := by have h1 := hP_nn hnn i (i + 2); linarith only [h1]
      have ha_diff : a0 - a ≤ ε + M := by
        have h1 := (abs_le.1 (hclose (i - 1) (i + 2))).1
        have h2 := hM_ge (i - 1)
        linarith only [h1, h2]
      have hb_diff : b0 - b ≤ ε + M := by
        have h1 := (abs_le.1 (hclose (i + 1) (i + 2))).1
        have h2 := hM_ge (i + 1)
        linarith only [h1, h2]
      have hab_diff : a0 * b0 - a * b ≤ (1 / 4) * (ε + M) := by
        have h1 : (a0 - a) * b0 ≤ (ε + M) * (1 / 8) :=
          mul_le_mul ha_diff hb0_le hb0_nn (by linarith only [hε0, hM_nn])
        have h2 : a * (b0 - b) ≤ (1 / 8) * (ε + M) :=
          (mul_le_mul_of_nonneg_left hb_diff ha_nn).trans
            (mul_le_mul_of_nonneg_right ha_le (by linarith only [hε0, hM_nn]))
        linarith only [h1, h2, show a0 * b0 - a * b = (a0 - a) * b0 + a * (b0 - b) by ring]
      have hdiag0_nn : 0 ≤ connProb μ0 (i - 1) (i + 1) - cornerTriple μ0 i :=
        sub_nonneg.2 (htrip_le_diag hnn0 i)
      have hdiag0_le : connProb μ0 (i - 1) (i + 1) - cornerTriple μ0 i ≤ 1 / 8 := by
        have h1 := hP0_le hne4; have h2 : 0 ≤ cornerTriple μ0 i := lawProb_nonneg hnn0 _
        linarith only [h1, h2]
      have hd_diff : d - d0 ≤ ε := by
        have h1 := (abs_le.1 (hclose i (i + 2))).1; linarith only [h1]
      have hp_diff : connProb μ (i - 1) (i + 1) - connProb μ0 (i - 1) (i + 1) ≤ ε :=
        (abs_le.1 (hclose (i - 1) (i + 1))).2
      have hkey : d * (cornerTriple μ i - cornerTriple μ0 i) ≤
          d * (connProb μ (i - 1) (i + 1) - connProb μ0 (i - 1) (i + 1)) +
          (d - d0) * (connProb μ0 (i - 1) (i + 1) - cornerTriple μ0 i) + (a0 * b0 - a * b) := by
        linarith only [hineq, heq0]
      have ht1 : d * (connProb μ (i - 1) (i + 1) - connProb μ0 (i - 1) (i + 1)) ≤ 1 * ε :=
        (mul_le_mul_of_nonneg_left hp_diff (by linarith only [hd_ge])).trans
          (mul_le_mul_of_nonneg_right hd_le hε0)
      have ht2 : (d - d0) * (connProb μ0 (i - 1) (i + 1) - cornerTriple μ0 i) ≤ ε * (1 / 8) :=
        (mul_le_mul_of_nonneg_right hd_diff hdiag0_nn).trans
          (mul_le_mul_of_nonneg_left hdiag0_le hε0)
      have ht3 : (7 / 8 : ℝ) * (cornerTriple μ i - cornerTriple μ0 i) ≤
          d * (cornerTriple μ i - cornerTriple μ0 i) :=
        mul_le_mul_of_nonneg_right hd_ge hpos.le
      linarith only [hkey, ht1, ht2, ht3, hab_diff]
  have hM_bound : (7 / 8 : ℝ) * M ≤ (11 / 8) * ε + (1 / 4) * M := by
    have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
    have hM_eq : M = max (max (max (cornerTriple μ 0 - cornerTriple μ0 0) 0)
        (max (cornerTriple μ 1 - cornerTriple μ0 1) 0))
        (max (max (cornerTriple μ 2 - cornerTriple μ0 2) 0)
        (max (cornerTriple μ 3 - cornerTriple μ0 3) 0)) := by
      dsimp only [M]; grind
    nth_rw 1 [hM_eq]
    simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7 / 8)] at h0 h1 h2 h3 ⊢
    exact max_le (max_le h0 h1) (max_le h2 h3)
  intro i
  have hM_le : M ≤ 3 * ε := by linarith
  exact (hM_ge i).trans hM_le

/-- Pair-polynomial perturbation bound on `(1 - t^2) y - x_0 x_2` under 6-pair proximity to a
small reference square `bondSquareLaw r`. -/
private theorem weakSquare_pair_diff_le {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ closure (hyperLaws (Fin 4))) {r : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hclose : ∀ i j : Fin 4, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε) :
    let μ0 := bondSquareLaw r
    ((1 - connProb μ 1 3 ^ 2) * twoAnchorY μ 3 0 2 -
        twoAnchorX μ 1 3 0 * twoAnchorX μ 1 3 2) -
      ((1 - connProb μ0 1 3 ^ 2) * twoAnchorY μ0 3 0 2 -
        twoAnchorX μ0 1 3 0 * twoAnchorX μ0 1 3 2) ≤ 3 * ε := by
  set μ0 := bondSquareLaw r
  have hμ0_clos : μ0 ∈ closure (hyperLaws (Fin 4)) :=
    subset_closure (bondLaws_subset_hyperLaws _ (bondSquareLaw_mem_bondLaws
      (fun i => ⟨(hr i).1, (hr i).2.trans (by norm_num)⟩)))
  have hnn : ∀ π, 0 ≤ μ π :=
    PosetLaws.Laws.nonneg_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ)
  have hnn0 : ∀ π, 0 ≤ μ0 π :=
    PosetLaws.Laws.nonneg_of_mem_closure
      (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ0_clos)
  have hP0_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ0 i j ≤ 1 / 8 := fun {_ _} hij =>
    (connProb_bondSquareLaw_le hr hij).trans (by norm_num)
  have hP_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ i j ≤ 1 / 8 := fun {i j} hij => by
    have h1 := connProb_bondSquareLaw_le hr hij; have h2 := (abs_le.1 (hclose i j)).2
    linarith only [h1, h2, hε]
  have hdt := abs_le.1 (hclose 1 3)
  have hd02 := abs_le.1 (hclose 0 2)
  have hd01 := abs_le.1 (hclose 0 1)
  have hd03 := abs_le.1 (hclose 0 3)
  have hd21 := abs_le.1 (hclose 2 1)
  have hd23 := abs_le.1 (hclose 2 3)
  have ht_b : 0 ≤ connProb μ 1 3 ∧ connProb μ 1 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn _, hP_le (by decide)⟩
  have ht0_b : 0 ≤ connProb μ0 1 3 ∧ connProb μ0 1 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn0 _, hP0_le (by decide)⟩
  have hp03_b : 0 ≤ connProb μ 0 3 ∧ connProb μ 0 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn _, hP_le (by decide)⟩
  have hp030_b : 0 ≤ connProb μ0 0 3 ∧ connProb μ0 0 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn0 _, hP0_le (by decide)⟩
  have hp23_b : 0 ≤ connProb μ 2 3 ∧ connProb μ 2 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn _, hP_le (by decide)⟩
  have hp230_b : 0 ≤ connProb μ0 2 3 ∧ connProb μ0 2 3 ≤ 1 / 8 :=
    ⟨lawProb_nonneg hnn0 _, hP0_le (by decide)⟩
  have hy0_b : 0 ≤ twoAnchorY μ0 3 0 2 ∧ twoAnchorY μ0 3 0 2 ≤ 1 / 8 := by
    refine ⟨twoAnchorY_nonneg
      (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ0_clos) 3 0 2, ?_⟩
    rw [twoAnchorY_def]
    nlinarith only [hP0_le (i := 0) (j := 2) (by decide), hp030_b.1, hp230_b.1]
  have hx0_b : 0 ≤ twoAnchorX μ 1 3 0 ∧ twoAnchorX μ 1 3 0 ≤ 1 / 8 := by
    refine ⟨twoAnchorX_nonneg (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ) 1 3 0, ?_⟩
    rw [twoAnchorX_def]
    nlinarith only [hP_le (i := 0) (j := 1) (by decide), ht_b.1, hp03_b.1]
  have hx20_b : 0 ≤ twoAnchorX μ0 1 3 2 ∧ twoAnchorX μ0 1 3 2 ≤ 1 / 8 := by
    refine ⟨twoAnchorX_nonneg
      (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ0_clos) 1 3 2, ?_⟩
    rw [twoAnchorX_def]
    nlinarith only [hP0_le (i := 2) (j := 1) (by decide), ht0_b.1, hp230_b.1]
  have hdy : twoAnchorY μ 3 0 2 - twoAnchorY μ0 3 0 2 ≤ (5 / 4) * ε := by
    rw [twoAnchorY_def, twoAnchorY_def]
    have ha : (connProb μ0 0 3 - connProb μ 0 3) * connProb μ0 2 3 ≤ ε * (1 / 8) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hd03.1]) hp230_b.1).trans
        (mul_le_mul_of_nonneg_left hp230_b.2 hε0)
    have hb : connProb μ 0 3 * (connProb μ0 2 3 - connProb μ 2 3) ≤ (1 / 8) * ε :=
      (mul_le_mul_of_nonneg_left (by linarith only [hd23.1]) hp03_b.1).trans
        (mul_le_mul_of_nonneg_right hp03_b.2 hε0)
    have hid : connProb μ0 0 3 * connProb μ0 2 3 - connProb μ 0 3 * connProb μ 2 3 =
        (connProb μ0 0 3 - connProb μ 0 3) * connProb μ0 2 3 +
        connProb μ 0 3 * (connProb μ0 2 3 - connProb μ 2 3) := by ring
    linarith only [hd02.2, ha, hb, hid]
  have hdx0 : -(5 / 4) * ε ≤ twoAnchorX μ 1 3 0 - twoAnchorX μ0 1 3 0 := by
    rw [twoAnchorX_def, twoAnchorX_def]
    have ha : (connProb μ 1 3 - connProb μ0 1 3) * connProb μ 0 3 ≤ ε * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hdt.2 hp03_b.1).trans
        (mul_le_mul_of_nonneg_left hp03_b.2 hε0)
    have hb : connProb μ0 1 3 * (connProb μ 0 3 - connProb μ0 0 3) ≤ (1 / 8) * ε :=
      (mul_le_mul_of_nonneg_left hd03.2 ht0_b.1).trans
        (mul_le_mul_of_nonneg_right ht0_b.2 hε0)
    have hid : connProb μ 1 3 * connProb μ 0 3 - connProb μ0 1 3 * connProb μ0 0 3 =
        (connProb μ 1 3 - connProb μ0 1 3) * connProb μ 0 3 +
        connProb μ0 1 3 * (connProb μ 0 3 - connProb μ0 0 3) := by ring
    linarith only [hd01.1, ha, hb, hid]
  have hdx2 : -(5 / 4) * ε ≤ twoAnchorX μ 1 3 2 - twoAnchorX μ0 1 3 2 := by
    rw [twoAnchorX_def, twoAnchorX_def]
    have ha : (connProb μ 1 3 - connProb μ0 1 3) * connProb μ 2 3 ≤ ε * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hdt.2 hp23_b.1).trans
        (mul_le_mul_of_nonneg_left hp23_b.2 hε0)
    have hb : connProb μ0 1 3 * (connProb μ 2 3 - connProb μ0 2 3) ≤ (1 / 8) * ε :=
      (mul_le_mul_of_nonneg_left hd23.2 ht0_b.1).trans
        (mul_le_mul_of_nonneg_right ht0_b.2 hε0)
    have hid : connProb μ 1 3 * connProb μ 2 3 - connProb μ0 1 3 * connProb μ0 2 3 =
        (connProb μ 1 3 - connProb μ0 1 3) * connProb μ 2 3 +
        connProb μ0 1 3 * (connProb μ 2 3 - connProb μ0 2 3) := by ring
    linarith only [hd21.1, ha, hb, hid]
  have hdt2 : (1 - connProb μ 1 3 ^ 2) - (1 - connProb μ0 1 3 ^ 2) ≤ (1 / 4) * ε := by
    have h1 : (connProb μ0 1 3 - connProb μ 1 3) * (connProb μ0 1 3 + connProb μ 1 3) ≤
        ε * (1 / 4) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hdt.1])
        (add_nonneg ht0_b.1 ht_b.1)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [ht0_b.2, ht_b.2]) hε0)
    linarith only [h1, show (1 - connProb μ 1 3 ^ 2) - (1 - connProb μ0 1 3 ^ 2) =
      (connProb μ0 1 3 - connProb μ 1 3) * (connProb μ0 1 3 + connProb μ 1 3) by ring]
  have h1 : (1 - connProb μ 1 3 ^ 2) * twoAnchorY μ 3 0 2 -
      (1 - connProb μ0 1 3 ^ 2) * twoAnchorY μ0 3 0 2 ≤ (2 : ℝ) * ε := by
    have h1t_nn : 0 ≤ 1 - connProb μ 1 3 ^ 2 := by nlinarith only [ht_b.1, ht_b.2]
    have h1t_le1 : 1 - connProb μ 1 3 ^ 2 ≤ 1 := by nlinarith only [ht_b.1]
    have ha : (1 - connProb μ 1 3 ^ 2) * (twoAnchorY μ 3 0 2 - twoAnchorY μ0 3 0 2) ≤
        1 * ((5 / 4) * ε) :=
      (mul_le_mul_of_nonneg_left hdy h1t_nn).trans
        (mul_le_mul_of_nonneg_right h1t_le1 (by linarith only [hε0]))
    have hb : ((1 - connProb μ 1 3 ^ 2) - (1 - connProb μ0 1 3 ^ 2)) * twoAnchorY μ0 3 0 2 ≤
        ((1 / 4) * ε) * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hdt2 hy0_b.1).trans
        (mul_le_mul_of_nonneg_left hy0_b.2 (by linarith only [hε0]))
    linarith only [ha, hb, hε0]
  have h2 : twoAnchorX μ0 1 3 0 * twoAnchorX μ0 1 3 2 -
      twoAnchorX μ 1 3 0 * twoAnchorX μ 1 3 2 ≤ ε := by
    have ha : (twoAnchorX μ0 1 3 0 - twoAnchorX μ 1 3 0) * twoAnchorX μ0 1 3 2 ≤
        ((5 / 4) * ε) * (1 / 8) := by nlinarith only [hdx0, hx20_b.1, hx20_b.2, hε0]
    have hb : twoAnchorX μ 1 3 0 * (twoAnchorX μ0 1 3 2 - twoAnchorX μ 1 3 2) ≤
        (1 / 8) * ((5 / 4) * ε) := by nlinarith only [hdx2, hx0_b.1, hx0_b.2, hε0]
    linarith only [ha, hb, hε0]
  linarith only [h1, h2]

/-- Single-diagonal bound `F_{02} ≤ 5 * ε` under 6-pair proximity to a small reference square. -/
private theorem weakSquare_diagBlock02_le {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ closure (hyperLaws (Fin 4))) {r : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hclose : ∀ i j : Fin 4, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε) :
    twoAnchorDiagBlock μ 1 3 0 2 ≤ 5 * ε := by
  set μ0 := bondSquareLaw r
  have hhyp : μ ∈ closure (hyperLaws (Fin 4)) := hμ
  have hμ0_clos : μ0 ∈ closure (hyperLaws (Fin 4)) :=
    subset_closure (bondLaws_subset_hyperLaws _ (bondSquareLaw_mem_bondLaws
      (fun i => ⟨(hr i).1, (hr i).2.trans (by norm_num)⟩)))
  have hnn : ∀ π, 0 ≤ μ π :=
    PosetLaws.Laws.nonneg_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ)
  have hnn0 : ∀ π, 0 ≤ μ0 π :=
    PosetLaws.Laws.nonneg_of_mem_closure
      (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ0_clos)
  have hM := cornerTriple_sub_le_three_mul hhyp hr hε0 hε hclose
  have hP0_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ0 i j ≤ 1 / 8 := fun {_ _} hij =>
    (connProb_bondSquareLaw_le hr hij).trans (by norm_num)
  have hP_le : ∀ {i j : Fin 4}, i ≠ j → connProb μ i j ≤ 1 / 8 := fun {i j} hij => by
    have h1 := connProb_bondSquareLaw_le hr hij; have h2 := (abs_le.1 (hclose i j)).2; linarith
  have hU_eq (ν : Setoid (Fin 4) → ℝ) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
      twoAnchorU ν 1 3 i = (1 + connProb ν 1 3) * cornerTriple ν i -
        connProb ν 1 3 * (connProb ν i 1 + connProb ν i 3) := by
    have hdel : twoAnchorDelta ν 1 3 i = connProb ν i 1 - cornerTriple ν i := by
      rw [twoAnchorDelta_def, connProb_def, cornerTriple_def]
      have hset : {π : Setoid (Fin 4) | π i 1 ∧ ¬π 1 3} =
          {π | π i 1} \ {π | π i (i - 1) ∧ π i (i + 1)} := by
        ext π
        rcases hi with rfl | rfl
        · simp only [Set.mem_ofPred_eq, Set.mem_sdiff, show (0 : Fin 4) - 1 = 3 by decide,
            show (0 : Fin 4) + 1 = 1 by decide]
          exact ⟨fun ⟨h01, hn13⟩ => ⟨h01, fun ⟨h03, _⟩ => hn13 (π.trans' (π.symm' h01) h03)⟩,
            fun ⟨h01, hnot⟩ => ⟨h01, fun h13 => hnot ⟨π.trans' h01 h13, h01⟩⟩⟩
        · simp only [Set.mem_ofPred_eq, Set.mem_sdiff, show (2 : Fin 4) - 1 = 1 by decide,
            show (2 : Fin 4) + 1 = 3 by decide]
          exact ⟨fun ⟨h21, hn13⟩ => ⟨h21, fun ⟨_, h23⟩ => hn13 (π.trans' (π.symm' h21) h23)⟩,
            fun ⟨h21, hnot⟩ => ⟨h21, fun h13 => hnot ⟨h21, π.trans' h21 h13⟩⟩⟩
      have hsub : {π : Setoid (Fin 4) | π i (i - 1) ∧ π i (i + 1)} ⊆ {π | π i 1} := by
        intro π h
        rcases hi with rfl | rfl
        · exact h.2
        · exact h.1
      have hu := lawProb_union ν (A := {π : Setoid (Fin 4) | π i 1} \
        {π | π i (i - 1) ∧ π i (i + 1)}) (B := {π | π i (i - 1) ∧ π i (i + 1)})
        Set.disjoint_sdiff_left
      rw [Set.sdiff_union_of_subset hsub] at hu
      rw [hset]; linarith only [hu]
    rw [twoAnchorU_def, twoAnchorX_def, hdel]; ring
  have hU_diff (i : Fin 4) (hi : i = 0 ∨ i = 2) :
      twoAnchorU μ 1 3 i - twoAnchorU μ0 1 3 i ≤ 4 * ε := by
    rw [hU_eq μ i hi, hU_eq μ0 i hi]
    have ht0 : 0 ≤ connProb μ0 1 3 ∧ connProb μ0 1 3 ≤ 1 / 8 :=
      ⟨lawProb_nonneg hnn0 _, hP0_le (by decide)⟩
    have ht : 0 ≤ connProb μ 1 3 ∧ connProb μ 1 3 ≤ 1 / 8 :=
      ⟨lawProb_nonneg hnn _, hP_le (by decide)⟩
    have hhi0 : 0 ≤ cornerTriple μ0 i ∧ cornerTriple μ0 i ≤ 1 / 8 := by
      refine ⟨lawProb_nonneg hnn0 _, ?_⟩
      have h1 : cornerTriple μ0 i ≤ connProb μ0 i (i + 1) := lawProb_mono hnn0 fun π h => h.2
      exact h1.trans (hP0_le (by fin_cases i <;> decide))
    have hp1_0 : 0 ≤ connProb μ0 i 1 ∧ connProb μ0 i 1 ≤ 1 / 8 :=
      ⟨lawProb_nonneg hnn0 _, hP0_le (by rcases hi with rfl | rfl <;> decide)⟩
    have hp3_0 : 0 ≤ connProb μ0 i 3 ∧ connProb μ0 i 3 ≤ 1 / 8 :=
      ⟨lawProb_nonneg hnn0 _, hP0_le (by rcases hi with rfl | rfl <;> decide)⟩
    have hdt := abs_le.1 (hclose 1 3)
    have hdp1 := abs_le.1 (hclose i 1)
    have hdp3 := abs_le.1 (hclose i 3)
    have hdh := hM i
    have h1 : (1 + connProb μ 1 3) * (cornerTriple μ i - cornerTriple μ0 i) ≤
        (9 / 8 : ℝ) * (3 * ε) :=
      (mul_le_mul_of_nonneg_left hdh (by linarith only [ht.1])).trans
        (mul_le_mul_of_nonneg_right (by linarith only [ht.2]) (by linarith only [hε0]))
    have h2 : (connProb μ 1 3 - connProb μ0 1 3) * cornerTriple μ0 i ≤ ε * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hdt.2 hhi0.1).trans
        (mul_le_mul_of_nonneg_left hhi0.2 hε0)
    have h3 : connProb μ 1 3 * ((connProb μ0 i 1 - connProb μ i 1) +
        (connProb μ0 i 3 - connProb μ i 3)) ≤ (1 / 8) * (2 * ε) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hdp1.1, hdp3.1]) ht.1).trans
        (mul_le_mul_of_nonneg_right ht.2 (by linarith only [hε0]))
    have h4 : (connProb μ0 1 3 - connProb μ 1 3) * (connProb μ0 i 1 + connProb μ0 i 3) ≤
        ε * (1 / 4) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hdt.1]) (add_nonneg hp1_0.1 hp3_0.1)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hp1_0.2, hp3_0.2]) hε0)
    have hid : ((1 + connProb μ 1 3) * cornerTriple μ i -
          connProb μ 1 3 * (connProb μ i 1 + connProb μ i 3)) -
        ((1 + connProb μ0 1 3) * cornerTriple μ0 i -
          connProb μ0 1 3 * (connProb μ0 i 1 + connProb μ0 i 3)) =
        (1 + connProb μ 1 3) * (cornerTriple μ i - cornerTriple μ0 i) +
        (connProb μ 1 3 - connProb μ0 1 3) * cornerTriple μ0 i +
        connProb μ 1 3 * ((connProb μ0 i 1 - connProb μ i 1) +
          (connProb μ0 i 3 - connProb μ i 3)) +
        (connProb μ0 1 3 - connProb μ 1 3) * (connProb μ0 i 1 + connProb μ0 i 3) := by ring
    linarith only [hid, h1, h2, h3, h4, hε0]
  have hU_bounds (ν : Setoid (Fin 4) → ℝ) (hν : ν ∈ closure (hyperLaws (Fin 4)))
      (hν_le : ∀ {a b : Fin 4}, a ≠ b → connProb ν a b ≤ 1 / 8)
      (i : Fin 4) (hi : i = 0 ∨ i = 2) :
      0 ≤ twoAnchorU ν 1 3 i ∧ twoAnchorU ν 1 3 i ≤ 1 / 8 := by
    have hfi := closure_mono (hyperLaws_subset_finiteImageLaws _) hν
    have hU0 : 0 ≤ twoAnchorU ν 1 3 i := twoAnchorU_nonneg hfi 1 3 i
    have hnnν := PosetLaws.Laws.nonneg_of_mem_closure hfi
    have hUle : twoAnchorU ν 1 3 i ≤ 1 / 8 := by
      rw [twoAnchorU_def, twoAnchorX_def]
      have hdel_nn : 0 ≤ twoAnchorDelta ν 1 3 i := lawProb_nonneg hnnν _
      have ht_nn : 0 ≤ connProb ν 1 3 := lawProb_nonneg hnnν _
      have hp3_nn : 0 ≤ connProb ν i 3 := lawProb_nonneg hnnν _
      have hp1_le : connProb ν i 1 ≤ 1 / 8 := hν_le (by rcases hi with rfl | rfl <;> decide)
      nlinarith only [hdel_nn, ht_nn, hp3_nn, hp1_le]
    exact ⟨hU0, hUle⟩
  obtain ⟨hU0_nn, hU0_le⟩ := hU_bounds μ hμ (fun hij => hP_le hij) 0 (.inl rfl)
  obtain ⟨hU2_nn, hU2_le⟩ := hU_bounds μ hμ (fun hij => hP_le hij) 2 (.inr rfl)
  obtain ⟨hU00_nn, hU00_le⟩ := hU_bounds μ0 hμ0_clos (fun hij => hP0_le hij) 0 (.inl rfl)
  obtain ⟨hU20_nn, hU20_le⟩ := hU_bounds μ0 hμ0_clos (fun hij => hP0_le hij) 2 (.inr rfl)
  have hUU : twoAnchorU μ 1 3 0 * twoAnchorU μ 1 3 2 -
      twoAnchorU μ0 1 3 0 * twoAnchorU μ0 1 3 2 ≤ ε := by
    have hd0 := hU_diff 0 (.inl rfl)
    have hd2 := hU_diff 2 (.inr rfl)
    have h1 : (twoAnchorU μ 1 3 0 - twoAnchorU μ0 1 3 0) * twoAnchorU μ 1 3 2 ≤
        (4 * ε) * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hd0 hU2_nn).trans
        (mul_le_mul_of_nonneg_left hU2_le (by linarith only [hε0]))
    have h2 : twoAnchorU μ0 1 3 0 * (twoAnchorU μ 1 3 2 - twoAnchorU μ0 1 3 2) ≤
        (1 / 8) * (4 * ε) :=
      (mul_le_mul_of_nonneg_left hd2 hU00_nn).trans
        (mul_le_mul_of_nonneg_right hU00_le (by linarith only [hε0]))
    linarith only [h1, h2, show twoAnchorU μ 1 3 0 * twoAnchorU μ 1 3 2 -
      twoAnchorU μ0 1 3 0 * twoAnchorU μ0 1 3 2 =
      (twoAnchorU μ 1 3 0 - twoAnchorU μ0 1 3 0) * twoAnchorU μ 1 3 2 +
      twoAnchorU μ0 1 3 0 * (twoAnchorU μ 1 3 2 - twoAnchorU μ0 1 3 2) by ring]
  have hpair := weakSquare_pair_diff_le hμ hr hε0 hε hclose
  have hex := twoAnchor_exactBlock_ineq hhyp (b := 1) (c := 3) (i := 0) (j := 2)
  have h0eq := (bondSquareLaw_twoPiece_eq r).2
  have hF_nn : 0 ≤ twoAnchorDiagBlock μ 1 3 0 2 := lawProb_nonneg hnn _
  have ht_le : connProb μ 1 3 ≤ 1 / 8 := hP_le (by decide)
  have ht_nn : 0 ≤ connProb μ 1 3 := lawProb_nonneg hnn _
  have h1t2 : (63 / 64 : ℝ) ≤ 1 - connProb μ 1 3 ^ 2 := by nlinarith only [ht_le, ht_nn]
  nlinarith only [hex, h0eq, hpair, hUU, hF_nn, h1t2, hε0]

/-- **Weak 6-pair square stability**: on `closure (hyperLaws (Fin 4))`, if all six pair
probabilities agree with `bondSquareLaw r` (`r i ∈ [0, 1 / 16]`) up to `ε ≤ 1 / 32`, then
`F_{02} + F_{13} ≤ 10 * ε`. -/
theorem weakSquare_diagBlock_le {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ closure (hyperLaws (Fin 4)))
    {r : Fin 4 → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hclose : ∀ i j : Fin 4, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε) :
    twoAnchorDiagBlock μ 1 3 0 2 + twoAnchorDiagBlock μ 2 0 1 3 ≤ 10 * ε := by
  have h02 := weakSquare_diagBlock02_le hμ hr hε0 hε hclose
  -- Apply the same bound to the cyclic shift `lawComap (· + 1) μ` with `r (· + 1)`
  have hμ' : lawComap (fun k : Fin 4 => k + 1) μ ∈ closure (hyperLaws (Fin 4)) :=
    by
      refine closure_mono ?_ (image_closure_subset_closure_image
        (continuous_lawComap (fun k : Fin 4 => k + 1)) ⟨μ, hμ, rfl⟩)
      rintro _ ⟨ν, hν, rfl⟩
      exact lawComap_mem_hyperLaws _ hν
  have hclose' : ∀ i j : Fin 4,
      |connProb (lawComap (fun k : Fin 4 => k + 1) μ) i j -
        connProb (bondSquareLaw (fun k => r (k + 1))) i j| ≤ ε := fun i j => by
    rw [← lawComap_add_one_bondSquareLaw, connProb_lawComap, connProb_lawComap]
    exact hclose (i + 1) (j + 1)
  have h13 := weakSquare_diagBlock02_le hμ' (fun i => hr (i + 1)) hε0 hε hclose'
  rw [twoAnchorDiagBlock_lawComap_add_one] at h13
  have h13' : twoAnchorDiagBlock μ 2 0 1 3 ≤ 5 * ε := by simpa using h13
  linarith


end Percolation
