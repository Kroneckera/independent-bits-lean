/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.LocalRates
public import Percolation.Undecidability.Chain.WeakRows.TwoBreakFormula

/-!
# Conditional moments on the middle segment

See `GUIDE.md` §10. The first centered moment vanishes and the second gives the local
covariance. The third vanishes by conditional independence or the two-probe support
restriction. The same scaled-indicator estimate applies at both ends of the segment.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Normalized mean number of middle hits `b_i(s, t)` for two breaks `s < t`. -/
noncomputable def midRateB (C : SerialChain (Fin 6)) (h : ℝ) (i : Fin 4)
    (s t : Fin C.len) : ℝ :=
  localRightRate C h s i +
    (∑ z ∈ univ.filter fun z => s < z ∧ z < t, stageRateM C h z i) +
    localLeftRate C h t i

/-- The middle rate equals the left increment less the initial deficit. -/
lemma midRateB_eq_sub_cumX (C : SerialChain (Fin 6)) (h : ℝ) (i : Fin 4)
    {s t : Fin C.len} (hst : s < t) :
    midRateB C h i s t = cumX C h i t - cumX C h i s - deficitE C h i s := by
  have hpart : (univ.filter (· < t)) =
      (univ.filter (· < s)) ∪ ({s} ∪ univ.filter fun z => s < z ∧ z < t) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro hzt
      rcases lt_trichotomy z s with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h3, hzt⟩)
    · rintro (h1 | rfl | ⟨_, h2⟩)
      · exact h1.trans hst
      · exact hst
      · exact h2
  have hd1 : Disjoint (univ.filter (· < s))
      ({s} ∪ univ.filter fun z => s < z ∧ z < t) := disjoint_left.2 fun z h1 h2 => by
    simp only [mem_filter, mem_univ, true_and, mem_union,
      mem_singleton] at h1 h2
    rcases h2 with rfl | ⟨h2, _⟩
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 h2
  have hd2 : Disjoint ({s} : Finset (Fin C.len)) (univ.filter fun z => s < z ∧ z < t) := by
    rw [disjoint_singleton_left, mem_filter]; exact fun h => lt_irrefl _ h.2.1
  have hsum : (∑ z ∈ univ.filter (· < t), stageRateM C h z i) =
      (∑ z ∈ univ.filter (· < s), stageRateM C h z i) + stageRateM C h s i +
      (∑ z ∈ univ.filter fun z => s < z ∧ z < t, stageRateM C h z i) := by
    rw [hpart, sum_union hd1, sum_union hd2, sum_singleton]; ring
  rw [midRateB, cumX, cumX, deficitE, hsum]; ring

open scoped Classical in
/-- Centered weak-hit moments at a single stage `s` given `E0_s`:
`1` for `S = ∅`, `0` for `|S| = 1`, `localOrientCov` for `|S| = 2`, and `0` for `|S| = 3`. -/
lemma stage_centered_prod_exp (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (dir : Bool) :
    let S := C.stages s
    let P0 := breakNoScreensProb C s
    let E0 (ω : Fin S.numEdges → Bool) : Prop :=
      ω ∈ S.breakEvent ∧ ∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω
    let hit (i : Fin 4) (ω : Fin S.numEdges → Bool) : Prop :=
      if dir then ω ∈ S.hitEvent true (weakProbe i) else ω ∈ S.hitEvent false (weakProbe i)
    let Δη (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if hit i ω then (1 : ℝ) else 0) / h - localOrientRate C h s i dir
    let M (A : Finset (Fin 4)) : ℝ :=
      (bernExp S.bias fun ω => if E0 ω then ∏ i ∈ A, Δη i ω else 0) / P0
    M ∅ = 1 ∧
    (∀ i : Fin 4, M {i} = 0) ∧
    (∀ i j : Fin 4, i ≠ j → M {i, j} = localOrientCov C h s i j dir dir) ∧
    (∀ A : Finset (Fin 4), A.card = 3 → M A = 0) := by
  intro S P0 E0 hit Δη M
  have hP0_pos : 0 < P0 := hs.trans_le
    (bernProb_mono S.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hE0_prob : bernExp S.bias (fun ω => if E0 ω then (1 : ℝ) else 0) = P0 :=
    bernExp_ite_one S.bias E0
  have hmean : ∀ i : Fin 4,
      (bernExp S.bias fun ω => if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h else 0) / P0 =
        localOrientRate C h s i dir := fun i => by
    have hpt : (fun ω => if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h else 0) =
        fun ω => (1 / h) * (if E0 ω ∧ hit i ω then (1 : ℝ) else 0) := funext fun ω => by
      by_cases h1 : E0 ω <;> by_cases h2 : hit i ω <;> simp [h1, h2]
    rw [hpt, bernExp_const_mul, bernExp_ite_one]
    have hset : {ω | E0 ω ∧ hit i ω} =
        {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧ hit i ω} := by
      ext ω; simp [E0, and_assoc]
    rw [hset, localOrientRate]
    dsimp only [P0, breakNoScreensProb, S, hit]
    field_simp [hh.ne', hP0_pos.ne']
  have hM0 : M ∅ = 1 := by
    dsimp only [M]; simp only [prod_empty, hE0_prob, div_self hP0_pos.ne']
  have hM1 : ∀ i : Fin 4, M {i} = 0 := fun i => by
    dsimp only [M, Δη]; simp only [prod_singleton]
    have hpt : (fun ω => if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h -
        localOrientRate C h s i dir else 0) =
      fun ω => (if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h else 0) -
        localOrientRate C h s i dir * (if E0 ω then (1 : ℝ) else 0) := funext fun ω => by
      by_cases h1 : E0 ω <;> simp [h1]
    rw [hpt, bernExp_sub, bernExp_const_mul, hE0_prob, sub_div, hmean i,
      mul_div_cancel_right₀ _ hP0_pos.ne', sub_self]
  refine ⟨hM0, hM1, ?_, ?_⟩
  · intro i j hij
    dsimp only [M, Δη]; simp only [prod_pair hij]
    set μi := localOrientRate C h s i dir; set μj := localOrientRate C h s j dir
    have hpt : (fun ω => if E0 ω then
        ((if hit i ω then (1 : ℝ) else 0) / h - μi) *
        ((if hit j ω then (1 : ℝ) else 0) / h - μj) else 0) =
      fun ω => (1 / h ^ 2) * (if E0 ω ∧ hit i ω ∧ hit j ω then (1 : ℝ) else 0) -
        μj * (if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h else 0) -
        μi * (if E0 ω then (if hit j ω then (1 : ℝ) else 0) / h else 0) +
        (μi * μj) * (if E0 ω then (1 : ℝ) else 0) := funext fun ω => by
      by_cases hE : E0 ω
      · by_cases hi : hit i ω <;> by_cases hj : hit j ω <;>
          simp only [hE, hi, hj, and_self, and_true, and_false, ↓reduceIte] <;> ring
      · simp [hE]
    rw [hpt, bernExp_add, bernExp_sub, bernExp_sub, bernExp_const_mul, bernExp_const_mul,
      bernExp_const_mul, bernExp_const_mul, bernExp_ite_one, hE0_prob]
    have hE1 := hmean i; have hE2 := hmean j
    have hm1 : bernExp S.bias (fun ω => if E0 ω then (if hit i ω then (1 : ℝ) else 0) / h else 0) =
        μi * P0 := (div_eq_iff hP0_pos.ne').1 hE1
    have hm2 : bernExp S.bias (fun ω => if E0 ω then (if hit j ω then (1 : ℝ) else 0) / h else 0) =
        μj * P0 := (div_eq_iff hP0_pos.ne').1 hE2
    rw [hm1, hm2]
    have hset : {ω | E0 ω ∧ hit i ω ∧ hit j ω} =
        {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hit i ω ∧ hit j ω} := by ext ω; simp [E0, and_assoc]
    rw [hset, localOrientCov]
    change (1 / h ^ 2 * bernProb S.bias _ - μj * (μi * P0) - μi * (μj * P0) + μi * μj * P0) / P0 =
      (bernProb S.bias _ / P0 - (μi * h) * (μj * h)) / h ^ 2
    field_simp [hh.ne', hP0_pos.ne']; ring
  · intro A hA3
    rcases C.stage_kind s with hPar | ⟨i₀, j₀, _, hExc⟩
    · dsimp only [M, Δη]
      have hexp : ∀ ω, (if E0 ω then ∏ i ∈ A,
          ((if hit i ω then (1 : ℝ) else 0) / h - localOrientRate C h s i dir) else 0) =
        ∑ T ∈ A.powerset, (∏ i ∈ A \ T, (-localOrientRate C h s i dir)) * (1 / h ^ T.card) *
          (if E0 ω ∧ ∀ i ∈ T, hit i ω then (1 : ℝ) else 0) := fun ω => by
        by_cases hE : E0 ω
        · simp only [hE, true_and, ↓reduceIte]
          have hsub : ∏ i ∈ A, ((if hit i ω then (1 : ℝ) else 0) / h -
            localOrientRate C h s i dir) =
              ∏ i ∈ A, ((if hit i ω then (1 : ℝ) else 0) / h + (-localOrientRate C h s i dir)) :=
            prod_congr rfl fun _ _ => sub_eq_add_neg _ _
          rw [hsub, prod_add]
          refine sum_congr rfl fun T _ => ?_
          have hpT : (∏ i ∈ T, (if hit i ω then (1 : ℝ) else 0) / h) =
              (1 / h ^ T.card) * (if ∀ i ∈ T, hit i ω then (1 : ℝ) else 0) := by
            rw [prod_div_distrib, prod_const, prod_boole]
            have hiff : (∀ i ∈ T, hit i ω) ↔ ∀ i ∈ T, hit i ω := Iff.rfl
            by_cases hT : ∀ i ∈ T, hit i ω <;> simp [hT, div_eq_mul_inv]
          rw [hpT]; ring
        · simp [hE]
      rw [bernExp_congr S.bias hexp, bernExp_finset_sum, sum_div]
      have hterm : ∀ T ∈ A.powerset,
          (bernExp S.bias fun ω => (∏ i ∈ A \ T, (-localOrientRate C h s i dir)) *
            (1 / h ^ T.card) * (if E0 ω ∧ ∀ i ∈ T, hit i ω then (1 : ℝ) else 0)) / P0 =
          (∏ i ∈ T, localOrientRate C h s i dir) * (∏ i ∈ A \ T, (-localOrientRate C h s i dir)) :=
            by
        intro T _
        rw [bernExp_const_mul, bernExp_ite_one]
        have hind : bernProb S.bias {ω | E0 ω ∧ ∀ i ∈ T, hit i ω} / P0 =
            ∏ i ∈ T, (localOrientRate C h s i dir * h) := by
          have hi := perm_state_product S hPar hs false ∅ (fun _ o => o = some dir) T
          have he (i : Fin 4) (ω) (hω : E0 ω) :
              S.probeState ω (weakProbe i) = some dir ↔ hit i ω := by
            rw [S.probeState_eq_some hω.1]
            cases dir <;> rfl
          have hset : {ω | E0 ω ∧ ∀ i ∈ T, hit i ω} =
              {ω | stagePerm S false ∅ ω ∧
                ∀ i ∈ T, S.probeState ω (weakProbe i) = some dir} := by
            ext ω
            rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, stagePerm_empty_iff]
            exact and_congr_right fun hw => forall_congr' fun i =>
              forall_congr' fun _ => (he i ω hw).symm
          have hp : P0 = bernProb S.bias {ω | stagePerm S false ∅ ω} :=
            congrArg (bernProb S.bias) (Set.ext fun ω => (stagePerm_empty_iff S false ω).symm)
          rw [hset, hp, hi]
          refine prod_congr rfl fun i _ => ?_
          rw [localOrientRate, div_mul_eq_div_div, div_mul_cancel₀ _ hh.ne', ← hp]
          congr 2
          ext ω
          simp only [Set.mem_ofPred_eq, stagePerm_empty_iff]
          change (E0 ω ∧ S.probeState ω (weakProbe i) = some dir) ↔
            ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧ hit i ω
          rw [← and_assoc]
          exact and_congr_right fun hw => he i ω hw
        rw [mul_div_assoc, hind, prod_mul_distrib, prod_const]
        field_simp [hh.ne']
      rw [sum_congr rfl hterm, ← prod_add]
      obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < A.card)
      exact prod_eq_zero hk (by ring)
    · have hnot_sub : ¬A.image weakProbe ⊆ ({i₀, j₀} : Finset (Fin 6)) := fun hsub => by
        have h1 : 3 ≤ ({i₀, j₀} : Finset (Fin 6)).card := by
          calc 3 = A.card := hA3.symm
            _ = (A.image weakProbe).card :=
                (card_image_of_injective A weakProbe_injective).symm
            _ ≤ ({i₀, j₀} : Finset (Fin 6)).card := card_le_card hsub
        have h2 : ({i₀, j₀} : Finset (Fin 6)).card ≤ 2 := card_le_two
        omega
      obtain ⟨p, hp1, hp2⟩ := not_subset.1 hnot_sub
      obtain ⟨k, hkA, rfl⟩ := mem_image.1 hp1
      simp only [mem_insert, mem_singleton, not_or] at hp2
      have hno : ∀ ω, ¬hit k ω := fun ω hh' => by
        have h0 := stage_not_hitsEnd_of_not_mem S (weakProbe k) (hExc _ hp2.1 hp2.2) ω
        cases dir <;> [exact h0.1 hh'; exact h0.2.1 hh']
      have hμ0 : localOrientRate C h s k dir = 0 := by
        unfold localOrientRate
        have hemp : {ω | ω ∈ S.breakEvent ∧
          (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧ hit k ω} =
            ∅ := by ext ω; simp [hno ω]
        change bernProb S.bias {ω | ω ∈ S.breakEvent ∧
          (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hit k ω} / _ = 0
        rw [hemp, bernProb_empty, zero_div]
      have hzero : ∀ ω, (if E0 ω then ∏ i ∈ A, Δη i ω else 0) = 0 := fun ω => by
        by_cases hE : E0 ω
        · simp only [hE, ↓reduceIte]
          exact prod_eq_zero hkA (by simp [Δη, hno ω, hμ0])
        · simp [hE]
      dsimp only [M]; rw [bernExp_congr S.bias hzero, bernExp_const, zero_div]

namespace NeutralCtx

/-- Expand three choices at each probe by selecting two disjoint subsets. -/
lemma prod_add_add {α : Type*} [DecidableEq α] (B : Finset α) (a b c : α → ℝ) :
    ∏ i ∈ B, (a i + b i + c i) =
      ∑ S ∈ B.powerset, ∑ T ∈ (B \ S).powerset,
        (∏ i ∈ (B \ S) \ T, a i) * (∏ i ∈ S, b i) * (∏ i ∈ T, c i) := by
  have h1 : ∏ i ∈ B, (a i + b i + c i) = ∏ i ∈ B, (b i + (c i + a i)) :=
    prod_congr rfl fun _ _ => by ring
  rw [h1, prod_add (f := b) (g := fun i => c i + a i)]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_add (f := c) (g := a), mul_sum]
  exact sum_congr rfl fun T _ => by ring

/-- Removing the weak all-miss restriction changes the reference by at most `24 h`. -/
lemma breakNoScreensProb_div_breakNoHitsProb_le (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) :
    1 ≤ breakNoScreensProb ctx.C s / (ctx.C.stages s).breakNoHitsProb ∧
    breakNoScreensProb ctx.C s / (ctx.C.stages s).breakNoHitsProb ≤ 1 + 24 * scaleH ctx.μ := by
  have hsmall : scaleH ctx.μ ≤ 1 / 100 := by
    have hρ := ctx.ρ_le_y2.trans (pow_le_pow_left₀ ctx.hW.y_pos.le ctx.bounds.hy16 2)
    exact (pow_le_pow_left₀ ctx.ρ_pos.le hρ 4).trans (by norm_num)
  have hr := (comp_one_break_perm_ratio_le ctx.C _ ctx.h_pos hsmall s hs false ∅
    (ctx.hitProb_le_three_h s)).2.2.1
  have he : bernProb (ctx.C.stages s).bias {ω | stagePerm (ctx.C.stages s) false ∅ ω} =
      breakNoScreensProb ctx.C s := congrArg (bernProb _) (Set.ext fun ω =>
        stagePerm_empty_iff (ctx.C.stages s) false ω)
  rw [empty_permission_noWeak, he] at hr
  refine ⟨(one_le_div hs).mpr (bernProb_mono (ctx.C.stages s).isBias fun _ hw =>
    ⟨hw.1, fun sc => hw.2 (screenProbe sc)⟩), ?_⟩
  linarith only [(abs_le.mp hr).2]

private lemma stage_orient_prod_exp_le (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (L' R' E' : Finset (Fin 4))
    (hLR : Disjoint L' R') (hLE : Disjoint L' E') (hRE : Disjoint R' E') :
    let S := ctx.C.stages s
    let h := scaleH ctx.μ
    let P0 := breakNoScreensProb ctx.C s
    bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
        (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧
        (∀ k ∈ E', S.hitsEnd (weakProbe k) ω)} / P0 ≤
      82 * h ^ (L'.card + R'.card + E'.card) := by
  intro S h P0
  have hm := stage_perm_weak_moment_le ctx.C h ctx.h_pos s hs false ∅ (M := 3) (K := 1)
    (by norm_num) (by norm_num) (ctx.hitProb_le_three_h s)
    (fun a b hab => ctx.hitCov_le_hsq s hab) L' R' E' hLR hLE hRE
  rw [show (82 : ℝ) = 3 ^ 4 + 1 by norm_num]
  simpa only [stagePerm_empty_iff, and_assoc, P0, breakNoScreensProb, S] using hm

/-- Middle-segment odds approximate its sum of rates to first order. -/
lemma two_break_mid_beta_bd (ctx : NeutralCtx) (s t : Fin ctx.C.len) (i : Fin 4) :
    let h := scaleH ctx.μ
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let Q_M : ℝ := ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)
    let β : ℝ := (1 - Q_M) / (Q_M * h)
    0 ≤ β ∧ β ≤ 2 ∧ |β - ∑ z ∈ U_M, stageRateM ctx.C h z i| ≤ 9 * h := by
  intro h U_M Q_M β
  have hh_pos : 0 < h := ctx.h_pos
  set M := ∑ z ∈ U_M, stageRateM ctx.C h z i
  have hM_nn : 0 ≤ M := sum_nonneg fun z _ =>
    div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) hh_pos.le
  have hM_le : M ≤ 3 / 2 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun z _ _ => div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) hh_pos.le).trans
    (ctx.lambda_bounds i).2
  have hρ16 : ratioRho ctx.μ ≤ 1 / 16 :=
    ctx.ρ_le_y2.trans (by nlinarith only [ctx.hW.y_pos, ctx.bounds.hy16])
  have hh16 : h ≤ 1 / 65536 :=
    (pow_le_pow_left₀ ctx.ρ_pos.le hρ16 4).trans (by norm_num)
  have hMh : M * h ≤ 1 / 2 := by nlinarith only [hM_nn, hM_le, hh16, hh_pos]
  have happrox := ratio_one_sub_prod_approx U_M (θ := fun z =>
    (ctx.C.stages z).hitProb (weakProbe i))
    hh_pos (fun z _ => ⟨bernProb_nonneg (ctx.C.stages z).isBias _,
      bernProb_le_one (ctx.C.stages z).isBias _⟩) rfl hMh
  have hQeq : (∏ z ∈ U_M, (1 - (ctx.C.stages z).hitProb (weakProbe i))) = Q_M := rfl
  have h2M : 2 * M ^ 2 ≤ 9 := by nlinarith only [hM_nn, hM_le]
  have hdiff : |β - M| ≤ 9 * h := by
    have h1 : |β - M| ≤ 2 * M ^ 2 * h := by
      have h0 := happrox.2.2.2; rw [hQeq] at h0; exact h0
    exact h1.trans (by nlinarith only [h2M, hh_pos])
  refine ⟨by simpa only [β, ← hQeq] using happrox.2.2.1, ?_, hdiff⟩
  have hup := (abs_le.1 hdiff).2
  nlinarith only [hup, hM_le, hh16]

private lemma scaled_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (P : (ι → Bool) → Prop) [DecidablePred P] (A : Finset (Fin 4))
    (H : Fin 4 → (ι → Bool) → Prop) [∀ i, DecidablePred (H i)]
    (h D : ℝ) (hh : 0 < h) (n : ℕ)
    (hb : bernProb p {ω | P ω ∧ ∀ i ∈ A, H i ω} / D ≤ 82 * h ^ (A.card + n)) :
    (bernExp p fun ω => if P ω then ∏ i ∈ A, (if H i ω then (1 : ℝ) else 0) / h else 0) /
      D ≤ 82 * h ^ n := by
  classical
  have he (ω) : (if P ω then ∏ i ∈ A, (if H i ω then (1 : ℝ) else 0) / h else 0) =
      (1 / h ^ A.card) * (if P ω ∧ ∀ i ∈ A, H i ω then 1 else 0) := by
    rw [prod_div_distrib, prod_const, prod_boole]
    by_cases hp : P ω
    · simp only [hp, ↓reduceIte, true_and]
      split_ifs <;> ring
    · simp only [hp, ↓reduceIte, false_and, mul_zero]
  rw [bernExp_congr p he, bernExp_const_mul, bernExp_ite_one, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / h ^ A.card)).trans_eq ?_
  rw [pow_add]
  field_simp

open scoped Classical in
/-- At the first break right-oriented indicators pay for their own scale. -/
lemma two_break_mid_mom_s (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (L' R' E' : Finset (Fin 4))
    (hLR : Disjoint L' R') (hLE : Disjoint L' E') (hRE : Disjoint R' E') :
    let S_s := ctx.C.stages s; let h := scaleH ctx.μ; let P0_s := breakNoScreensProb ctx.C s
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    (bernExp S_s.bias fun ω_s =>
      if E0_s ω_s ∧ (∀ i ∈ L', ω_s ∈ S_s.hitEvent false (weakProbe i)) ∧
         (∀ k ∈ E', S_s.hitsEnd (weakProbe k) ω_s) then ∏ j ∈ R', η_s j ω_s else 0) / P0_s ≤
      82 * h ^ (L'.card + E'.card) := by
  intro S_s h P0_s E0_s η_s
  refine scaled_moment _ _ R' (fun i ω => ω ∈ S_s.hitEvent true (weakProbe i)) h P0_s
    ctx.h_pos (L'.card + E'.card) ?_
  rw [← add_assoc, add_comm R'.card]
  refine le_trans (le_of_eq ?_) (ctx.stage_orient_prod_exp_le s hs L' R' E' hLR hLE hRE)
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, E0_s, S_s]
  tauto

open scoped Classical in
/-- At the second break left-oriented indicators pay for their own scale. -/
lemma two_break_mid_mom_t (ctx : NeutralCtx) (t : Fin ctx.C.len)
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb) (L' R' E' : Finset (Fin 4))
    (hLR : Disjoint L' R') (hLE : Disjoint L' E') (hRE : Disjoint R' E') :
    let S_t := ctx.C.stages t; let h := scaleH ctx.μ; let P0_t := breakNoScreensProb ctx.C t
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    (bernExp S_t.bias fun ω_t =>
      if E0_t ω_t ∧ (∀ j ∈ R', ω_t ∈ S_t.hitEvent true (weakProbe j)) ∧
         (∀ k ∈ E', S_t.hitsEnd (weakProbe k) ω_t) then ∏ i ∈ L', ξ_t i ω_t else 0) / P0_t ≤
      82 * h ^ (R'.card + E'.card) := by
  intro S_t h P0_t E0_t ξ_t
  refine scaled_moment _ _ L' (fun i ω => ω ∈ S_t.hitEvent false (weakProbe i)) h P0_t
    ctx.h_pos (R'.card + E'.card) ?_
  rw [← add_assoc]
  refine le_trans (le_of_eq ?_) (ctx.stage_orient_prod_exp_le t ht L' R' E' hLR hLE hRE)
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, E0_t, S_t]
  tauto

open scoped Classical in
/-- Separate the two boundary moments in a majorant of the middle weight. -/
lemma two_break_mid_term_bd (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (Q : (Fin (ctx.C.stages s).numEdges → Bool) → (Fin (ctx.C.stages t).numEdges → Bool) → Prop)
    [∀ ω_s ω_t, Decidable (Q ω_s ω_t)]
    (P_s : (Fin (ctx.C.stages s).numEdges → Bool) → Prop)
    (P_t : (Fin (ctx.C.stages t).numEdges → Bool) → Prop)
    (M_s M_t : ℝ) (B' : Finset (Fin 4)) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t
    let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let β (i : Fin 4) : ℝ :=
      (1 - ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    (∀ ω_s ω_t, Q ω_s ω_t ↔ E0_s ω_s ∧ P_s ω_s ∧ E0_t ω_t ∧ P_t ω_t) →
    0 ≤ M_s → 0 ≤ M_t →
    (∀ S_1 ⊆ B', (bernExp S_s.bias fun ω_s =>
        if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) / P0_s ≤ M_s) →
    (∀ S_2 ⊆ B', (bernExp S_t.bias fun ω_t =>
        if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) / P0_t ≤ M_t) →
    (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if Q ω_s ω_t then ∏ i ∈ B', (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) ≤
      256 * 16 * M_s * M_t := by
  intro S_s S_t h P0_s P0_t U_M β E0_s E0_t η_s ξ_t hQ hMs hMt hBs hBt
  have hh_pos : 0 < h := ctx.h_pos
  have hP0s_pos : 0 < P0_s := hs.trans_le
    (bernProb_mono S_s.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0t_pos : 0 < P0_t := ht.trans_le
    (bernProb_mono S_t.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hβ_bd : ∀ i : Fin 4, 0 ≤ β i ∧ β i ≤ 2 := fun i =>
    ⟨(ctx.two_break_mid_beta_bd s t i).1, (ctx.two_break_mid_beta_bd s t i).2.1⟩
  have hprod_β : ∀ S : Finset (Fin 4), ∏ i ∈ S, β i ≤ 16 := fun S => by
    have hS4 : S.card ≤ 4 := (card_le_univ S).trans_eq (Fintype.card_fin 4)
    calc ∏ i ∈ S, β i ≤ ∏ _ ∈ S, (2 : ℝ) :=
          prod_le_prod₀ (fun i _ => (hβ_bd i).1) (fun i _ => (hβ_bd i).2)
      _ = 2 ^ S.card := by simp
      _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hS4
      _ = 16 := by norm_num
  have hpow_card : ∀ S : Finset (Fin 4), S.powerset.card ≤ 16 := fun S => by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by omega) ((card_le_univ S).trans_eq (Fintype.card_fin 4))
  have hpt : ∀ ω_s ω_t, (if Q ω_s ω_t then
      ∏ i ∈ B', (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
    ∑ S_1 ∈ B'.powerset, ∑ S_2 ∈ (B' \ S_1).powerset,
      (∏ i ∈ (B' \ S_1) \ S_2, β i) *
      (if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) *
      (if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) := fun ω_s ω_t => by
    by_cases h1 : E0_s ω_s ∧ P_s ω_s <;> by_cases h2 : E0_t ω_t ∧ P_t ω_t
    · have h12 : Q ω_s ω_t := (hQ ω_s ω_t).2 ⟨h1.1, h1.2, h2.1, h2.2⟩
      rw [ite_eq_left_iff.2 (fun hc => absurd h12 hc), prod_add_add]
      refine sum_congr rfl fun S_1 _ => sum_congr rfl fun S_2 _ => ?_
      rw [ite_eq_left_iff.2 (fun hc => absurd h1 hc), ite_eq_left_iff.2 (fun hc => absurd h2 hc)]
    · have h12 : ¬Q ω_s ω_t := fun h => h2 ⟨((hQ ω_s ω_t).1 h).2.2.1, ((hQ ω_s ω_t).1 h).2.2.2⟩
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h12)]
      symm; refine sum_eq_zero fun S_1 _ => sum_eq_zero fun S_2 _ => ?_
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h2), mul_zero]
    · have h12 : ¬Q ω_s ω_t := fun h => h1 ⟨((hQ ω_s ω_t).1 h).1, ((hQ ω_s ω_t).1 h).2.1⟩
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h12)]
      symm; refine sum_eq_zero fun S_1 _ => sum_eq_zero fun S_2 _ => ?_
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h1), mul_zero, zero_mul]
    · have h12 : ¬Q ω_s ω_t := fun h => h1 ⟨((hQ ω_s ω_t).1 h).1, ((hQ ω_s ω_t).1 h).2.1⟩
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h12)]
      symm; refine sum_eq_zero fun S_1 _ => sum_eq_zero fun S_2 _ => ?_
      rw [ite_eq_right_iff.2 (fun hc => absurd hc h1), mul_zero, zero_mul]
  have hsum_eq : (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if Q ω_s ω_t then ∏ i ∈ B', (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) =
    ∑ S_1 ∈ B'.powerset, ∑ S_2 ∈ (B' \ S_1).powerset,
      (∏ i ∈ (B' \ S_1) \ S_2, β i) *
      ((bernExp S_s.bias fun ω_s =>
          if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) / P0_s) *
      ((bernExp S_t.bias fun ω_t =>
          if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) / P0_t) := by
    have hinner : ∀ ω_s, (bernExp S_t.bias fun ω_t =>
        if Q ω_s ω_t then ∏ i ∈ B', (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
      ∑ S_1 ∈ B'.powerset, ∑ S_2 ∈ (B' \ S_1).powerset,
        ((∏ i ∈ (B' \ S_1) \ S_2, β i) *
          (if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0)) *
        bernExp S_t.bias fun ω_t =>
          if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0 := fun ω_s => by
      rw [bernExp_congr S_t.bias (hpt ω_s), bernExp_finset_sum]
      refine sum_congr rfl fun S_1 _ => ?_
      rw [bernExp_finset_sum]
      exact sum_congr rfl fun S_2 _ => bernExp_const_mul _ _ _
    rw [bernExp_congr S_s.bias hinner, bernExp_finset_sum, sum_div]
    refine sum_congr rfl fun S_1 _ => ?_
    rw [bernExp_finset_sum, sum_div]
    refine sum_congr rfl fun S_2 _ => ?_
    have hpt2 : (fun ω_s => ((∏ i ∈ (B' \ S_1) \ S_2, β i) *
        (if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0)) *
        bernExp S_t.bias fun ω_t => if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) =
      fun ω_s => ((∏ i ∈ (B' \ S_1) \ S_2, β i) *
        bernExp S_t.bias fun ω_t => if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) *
        (if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) := funext fun _ => by ring
    rw [hpt2, bernExp_const_mul]; field_simp [hP0s_pos.ne', hP0t_pos.ne']
  rw [hsum_eq]
  calc _ ≤ ∑ S_1 ∈ B'.powerset, ∑ S_2 ∈ (B' \ S_1).powerset, (16 * M_s * M_t) := by
        refine sum_le_sum fun S_1 hS1 => sum_le_sum fun S_2 hS2 => ?_
        have h1 : 0 ≤ (bernExp S_s.bias fun ω_s =>
            if E0_s ω_s ∧ P_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) / P0_s :=
          div_nonneg (bernExp_nonneg S_s.isBias fun ω_s => by
            split_ifs
            · exact prod_nonneg fun i _ => by
                dsimp only [η_s]; split_ifs <;> positivity
            · exact le_rfl) hP0s_pos.le
        have h2 : 0 ≤ (bernExp S_t.bias fun ω_t =>
            if E0_t ω_t ∧ P_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) / P0_t :=
          div_nonneg (bernExp_nonneg S_t.isBias fun ω_t => by
            split_ifs
            · exact prod_nonneg fun j _ => by
                dsimp only [ξ_t]; split_ifs <;> positivity
            · exact le_rfl) hP0t_pos.le
        have h4 := hBs S_1 (mem_powerset.1 hS1)
        have h5 := hBt S_2 ((mem_powerset.1 hS2).trans sdiff_subset)
        have h6 := hprod_β ((B' \ S_1) \ S_2)
        exact mul_le_mul (mul_le_mul h6 h4 h1 (by norm_num)) h5 h2 (mul_nonneg (by norm_num) hMs)
    _ ≤ ∑ _ ∈ B'.powerset, (16 : ℝ) * (16 * M_s * M_t) := sum_le_sum fun S_1 _ => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_card (B' \ S_1))
          (mul_nonneg (mul_nonneg (by norm_num) hMs) hMt)
    _ ≤ (16 : ℝ) * (16 * (16 * M_s * M_t)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_card B')
          (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hMs) hMt))
    _ = 256 * 16 * M_s * M_t := by ring

end NeutralCtx

end Percolation.BondChain
