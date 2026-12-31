/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.CondExp
public import Percolation.Undecidability.Site.Fields.Tests

/-!
# Exact patterns, association and Newman's inequality under the condition

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

For tests with the tolerance `δ`, where `t ^ 1000 ≤ δ` and `t ≤ 1 / 1000`:

* **Exact patterns** (`IsLipTest.abs_pattern_sub_EH_le`): the mean of a Lipschitz test on `A` over
  the exact pattern `A` is the probability of the pattern times its conditional expectation;
* **Association** (`IsTest.neg_le_covH`): tests on disjoint sets of ports are almost positively
  correlated under the condition;
* **Newman's inequality** (`abs_covH_le`): the conditional covariance of two functions on disjoint
  sets of ports is at most that of the tests that bound their increments.

A test on `A` times the guards of `A` is again a test on `A`, so the other guards split off. Hence
`EH φ` is close to the normalized mean `E[φ G_A] / E[G_A]` (`IsTest.abs_EH_sub_div_le`), and only
one factor `1 / P(all guards) ≤ 2 / t ^ 156` is lost: the errors are multiples of `δ / t ^ 158`. The
first two statements follow for tests, with Harris' inequality for the association, and pass to
Lipschitz tests because these are differences of tests: `M V ± f` is a multiple of a test if `V`
bounds the increments of `f` with the constant `M`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {A A' D : Finset Port} {δ M M' : ℝ} {φ ψ f g V W : (Fin σ.n → Bool) → ℝ}

/-! ### Splitting off the guards of other ports -/

/-- The covariance of a test with an increasing function of the guards of a disjoint set. -/
private theorem IsTest.bernCov_mem_Icc (hδ : 0 ≤ δ) (hφ : σ.IsTest A δ φ) (hD : Disjoint A D)
    (hW : Monotone W) (h : bernCov σ.p W φ ≤ ∑ y ∈ D, bernCov σ.p (σ.ev (guard y)) φ) :
    bernCov σ.p φ W ∈ Set.Icc 0 (156 * δ) := by
  refine ⟨bernCov_nonneg σ.isBias hφ.monotone hW, ?_⟩
  rw [bernCov_comm]
  refine (h.trans (sum_le_card_nsmul _ _ δ fun y hy => ?_)).trans ?_
  · rw [bernCov_comm]
    exact hφ.cov_le y (disjoint_right.1 hD hy)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cast_card_le_port D) hδ

private theorem IsTest.bernCov_guards_mem_Icc (hδ : 0 ≤ δ) (hφ : σ.IsTest A δ φ)
    (hD : Disjoint A D) : bernCov σ.p φ (σ.guards D) ∈ Set.Icc 0 (156 * δ) :=
  hφ.bernCov_mem_Icc hδ hD (σ.monotone_guards D) <|
    bernCov_finset_prod_le σ.isBias (fun y _ => σ.monotone_ev_guard y)
      (fun _ _ => σ.ev_mem_Icc _) hφ.monotone

private theorem IsTest.bernCov_one_sub_prod_mem_Icc (hδ : 0 ≤ δ) (hφ : σ.IsTest A δ φ)
    (hD : Disjoint A D) :
    bernCov σ.p φ (fun ω => 1 - ∏ y ∈ D, (1 - σ.ev (guard y) ω)) ∈ Set.Icc 0 (156 * δ) := by
  refine hφ.bernCov_mem_Icc hδ hD (fun _ _ h => sub_le_sub_left (prod_le_prod₀
    (fun _ _ => sub_nonneg.2 (σ.ev_le_one _ _)) fun y _ =>
      sub_le_sub_left (σ.monotone_ev_guard y h) 1) 1) <|
    bernCov_one_sub_finset_prod_le σ.isBias (fun y _ => σ.monotone_ev_guard y)
      (fun _ _ => σ.ev_mem_Icc _) hφ.monotone

/-- A test times the guards of its set is a test. -/
private theorem IsTest.mul_guards (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ)
    (hφ : σ.IsTest A δ φ) : σ.IsTest A (2 * δ) fun ω => φ ω * σ.guards A ω :=
  (hφ.mul (isTest_guards ht A)).mono subset_rfl (by linarith)

/-- The mean of a test over the guards of its set lies between zero and their probability. -/
private theorem IsTest.bernExp_mul_guards_mem_Icc (hφ : σ.IsTest A δ φ) :
    bernExp σ.p (fun ω => φ ω * σ.guards A ω) ∈ Set.Icc 0 (bernExp σ.p (σ.guards A)) :=
  ⟨bernExp_nonneg σ.isBias fun ω => mul_nonneg (hφ.nonneg ω) (σ.guards_nonneg ω A),
    bernExp_mono σ.isBias fun ω => mul_le_of_le_one_left (σ.guards_nonneg ω A) (hφ.le_one ω)⟩

private theorem bernExp_guards_pos (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    bernExp σ.p (σ.guards univ) ≤ bernExp σ.p (σ.guards A) ∧ 0 < bernExp σ.p (σ.guards A) :=
  have h := bernExp_mono σ.isBias fun ω => σ.guards_anti ω (subset_univ A)
  ⟨h, (bernExp_guards_univ_pos ht).trans_le h⟩

/-- Two factorizations with the same factor `r` and small covariances `c`, `c₀`. -/
private theorem abs_div_sub_div_le {F P a r c c₀ ε : ℝ} (hP : 0 < P) (ha : 0 < a)
    (h : P = c₀ + a * r) (hF : F ∈ Set.Icc 0 a) (hc : c ∈ Set.Icc 0 ε) (hc₀ : c₀ ∈ Set.Icc 0 ε) :
    |(c + F * r) / P - F / a| ≤ ε / P := by
  have hx := (div_le_one ha).2 hF.2
  have hx₀ := div_nonneg hF.1 ha.le
  have key : (c + F * r) / P - F / a = (c - F / a * c₀) / P := by
    rw [eq_div_iff hP.ne', sub_mul, div_mul_cancel₀ _ hP.ne', h]
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hP]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hP.le
  · linarith [mul_le_of_le_one_left hc₀.1 hx, hc.1, hc₀.2]
  · linarith [mul_nonneg hx₀ hc₀.1, hc.2]

/-- **Conditioning on the guards of `A` only**: the conditional expectation of a test on `A` is
close to its normalized mean on the guards of `A`. -/
theorem IsTest.abs_EH_sub_div_le (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ)
    (hφ : σ.IsTest A δ φ) :
    |σ.EH φ - bernExp σ.p (fun ω => φ ω * σ.guards A ω) / bernExp σ.p (σ.guards A)| ≤
      312 * δ / bernExp σ.p (σ.guards univ) := by
  have hδ0 := (pow_nonneg σ.t_pos.le _).trans hδ
  have huniv : ∀ ω, σ.guards univ ω = σ.guards A ω * σ.guards Aᶜ ω := fun ω =>
    (prod_mul_prod_compl A fun x => σ.ev (guard x) ω).symm
  have h₁ : bernExp σ.p (fun ω => σ.guards univ ω * φ ω) =
      bernCov σ.p (fun ω => φ ω * σ.guards A ω) (σ.guards Aᶜ) +
        bernExp σ.p (fun ω => φ ω * σ.guards A ω) * bernExp σ.p (σ.guards Aᶜ) := by
    rw [← bernExp_mul_eq_bernCov_add]
    exact bernExp_congr _ fun ω => by rw [huniv]; ring
  have h₂ : bernExp σ.p (σ.guards univ) = bernCov σ.p (σ.guards A) (σ.guards Aᶜ) +
      bernExp σ.p (σ.guards A) * bernExp σ.p (σ.guards Aᶜ) := by
    rw [← bernExp_mul_eq_bernCov_add]
    exact bernExp_congr _ huniv
  rw [EH, bernCondExp, h₁]
  refine abs_div_sub_div_le (bernExp_guards_univ_pos ht) (bernExp_guards_pos ht A).2 h₂
    hφ.bernExp_mul_guards_mem_Icc ?_ ?_
  · convert (hφ.mul_guards ht hδ).bernCov_guards_mem_Icc (by linarith) disjoint_compl_right using 2
    ring
  · convert ((isTest_guards ht A).mono subset_rfl (by linarith : _ ≤ 2 * δ)).bernCov_guards_mem_Icc
      (by linarith) disjoint_compl_right using 2
    ring

/-- The numerical constants are absorbed by two powers of `t`. -/
private theorem mul_div_guards_le (ht : σ.t ≤ 1 / 1000) (hδ : 0 ≤ δ) {C : ℝ} (hC : C ≤ 500000) :
    C * δ / bernExp σ.p (σ.guards univ) ≤ δ / σ.t ^ 158 := by
  have h := mul_pow_le_pow ht le_rfl (m := 156) (n := 158) le_rfl
  rw [div_le_div_iff₀ (bernExp_guards_univ_pos ht) (pow_pos σ.t_pos 158), mul_comm C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  linarith [le_bernExp_guards_univ ht, mul_le_mul_of_nonneg_right hC (pow_nonneg σ.t_pos.le 158)]

/-! ### Exact patterns -/

/-- For a test on `A` the mean over the exact pattern `A` is the probability of the pattern times
the conditional expectation. -/
private theorem IsTest.abs_pattern_sub_EH_le (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ)
    (hφ : σ.IsTest A δ φ) :
    |bernExp σ.p (fun ω => σ.ev (activePattern A) ω * φ ω) -
      bernExp σ.p (σ.ev (activePattern A)) * σ.EH φ| ≤
        624 * δ / bernExp σ.p (σ.guards univ) := by
  have hδ0 := (pow_nonneg σ.t_pos.le _).trans hδ
  have hP := bernExp_guards_univ_pos ht
  have hP₁ : bernExp σ.p (σ.guards univ) ≤ 1 :=
    (bernExp_mono σ.isBias fun ω => σ.guards_le_one ω univ).trans_eq (bernExp_const _ 1)
  have ha := (bernExp_guards_pos ht A).2
  have hF := hφ.bernExp_mul_guards_mem_Icc
  have hc := (hφ.mul_guards ht hδ).bernCov_one_sub_prod_mem_Icc (by linarith)
    (disjoint_compl_right (a := A))
  have hc₀ := ((isTest_guards ht A).mono subset_rfl
    (by linarith : _ ≤ 2 * δ)).bernCov_one_sub_prod_mem_Icc (by linarith)
      (disjoint_compl_right (a := A))
  have hH := hφ.abs_EH_sub_div_le ht hδ
  have hp := σ.bernExp_ev_mem_Icc (activePattern A)
  have hx := (div_le_one ha).2 hF.2
  have hx₀ := div_nonneg hF.1 ha.le
  have hε : 312 * δ ≤ 312 * δ / bernExp σ.p (σ.guards univ) := le_div_self (by linarith) hP hP₁
  -- the pattern splits into the guards of `A` and the event that the other guards are off
  have e : ∀ h : (Fin σ.n → Bool) → ℝ, bernExp σ.p (fun ω => σ.ev (activePattern A) ω * h ω) =
      bernExp σ.p (fun ω => h ω * σ.guards A ω) *
          bernExp σ.p (fun ω => ∏ y ∈ Aᶜ, (1 - σ.ev (guard y) ω)) -
        bernCov σ.p (fun ω => h ω * σ.guards A ω)
          fun ω => 1 - ∏ y ∈ Aᶜ, (1 - σ.ev (guard y) ω) := fun h => by
    rw [bernCov_sub_right, bernCov_const_right, bernCov, bernExp_congr _ fun ω => show _ =
      h ω * σ.guards A ω * ∏ y ∈ Aᶜ, (1 - σ.ev (guard y) ω) by
        rw [σ.ev_activePattern, PosetLaws.Tools.onOff, guards]; ring]
    ring
  have e₁ := e fun _ => 1
  simp only [mul_one, one_mul] at e₁
  have hpH := mul_le_mul hp.2 hH (abs_nonneg _) zero_le_one
  rw [← abs_of_nonneg hp.1, ← abs_mul, one_mul] at hpH
  have key : bernExp σ.p (fun ω => σ.ev (activePattern A) ω * φ ω) -
      bernExp σ.p (σ.ev (activePattern A)) * σ.EH φ =
      bernExp σ.p (fun ω => φ ω * σ.guards A ω) / bernExp σ.p (σ.guards A) *
          bernCov σ.p (σ.guards A) (fun ω => 1 - ∏ y ∈ Aᶜ, (1 - σ.ev (guard y) ω)) -
        bernCov σ.p (fun ω => φ ω * σ.guards A ω)
          (fun ω => 1 - ∏ y ∈ Aᶜ, (1 - σ.ev (guard y) ω)) -
        bernExp σ.p (σ.ev (activePattern A)) * (σ.EH φ -
          bernExp σ.p (fun ω => φ ω * σ.guards A ω) / bernExp σ.p (σ.guards A)) := by
    rw [e φ, mul_sub, e₁]
    field_simp
    ring
  rw [key, show 624 * δ / bernExp σ.p (σ.guards univ) =
    2 * (312 * δ / bernExp σ.p (σ.guards univ)) by ring, abs_le]
  rw [abs_le] at hpH
  constructor <;> linarith [hpH.1, hpH.2, hc.1, hc.2, mul_nonneg hx₀ hc₀.1,
    mul_le_of_le_one_left hc₀.1 hx, hc₀.2]

/-- **Exact patterns and all guards**: for a Lipschitz test on `A`, the mean over the exact pattern
`A` is the probability of the pattern times the conditional expectation. -/
theorem IsLipTest.abs_pattern_sub_EH_le (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ)
    (hf : σ.IsLipTest A δ M f) :
    |bernExp σ.p (fun ω => σ.ev (activePattern A) ω * f ω) -
      bernExp σ.p (σ.ev (activePattern A)) * σ.EH f| ≤ (1 + M) * (δ / σ.t ^ 158) := by
  have hδ0 := (pow_nonneg σ.t_pos.le _).trans hδ
  have hM := hf.nonneg
  obtain ⟨V, W, hV, hW, e⟩ := hf.exists_eq_mul_sub hδ0
  have h := abs_sub _ _ |>.trans (add_le_add (hV.abs_pattern_sub_EH_le ht hδ)
    (hW.abs_pattern_sub_EH_le ht hδ))
  have h' := mul_div_guards_le ht hδ0 (C := 2496) (by norm_num)
  have e₁ : bernExp σ.p (fun ω => σ.ev (activePattern A) ω * f ω) = 2 * (M + 1) *
      (bernExp σ.p (fun ω => σ.ev (activePattern A) ω * V ω) -
        bernExp σ.p fun ω => σ.ev (activePattern A) ω * W ω) := by
    rw [← bernExp_sub, ← bernExp_const_mul]
    exact bernExp_congr _ fun ω => by rw [e]; ring
  have e₂ : σ.EH f = 2 * (M + 1) * (σ.EH V - σ.EH W) := by
    rw [← EH_sub, ← EH_const_mul]
    exact congrArg _ (funext e)
  rw [e₁, e₂, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  calc _ ≤ 2 * (M + 1) * (624 * δ / bernExp σ.p (σ.guards univ) +
        624 * δ / bernExp σ.p (σ.guards univ)) := mul_le_mul_of_nonneg_left
          (by convert h using 2; ring) (by linarith)
    _ = (1 + M) * (2496 * δ / bernExp σ.p (σ.guards univ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by linarith)

/-! ### Association and Newman's inequality -/

/-- The product of the normalized means against that of the product, for increasing functions. -/
private theorem mul_div_le_div_add {F F' N a a' b c₀ ε : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b)
    (h : b = c₀ + a * a') (hF : F ∈ Set.Icc 0 a) (hF' : F' ∈ Set.Icc 0 a') (hc₀ : c₀ ∈ Set.Icc 0 ε)
    (hN : F * F' ≤ N) : F / a * (F' / a') ≤ N / b + ε / b := by
  rw [← add_div, le_div_iff₀ hb, h, mul_add, div_mul_div_comm, div_mul_cancel₀ _ (by positivity)]
  have h₁ : F * F' / (a * a') ≤ 1 := (div_le_one (by positivity)).2
    (mul_le_mul hF.2 hF'.2 hF'.1 ha.le)
  linarith [mul_le_of_le_one_left hc₀.1 h₁, hc₀.2]

private theorem IsTest.neg_le_covH_aux (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ)
    (hA : Disjoint A A') (hφ : σ.IsTest A δ φ) (hψ : σ.IsTest A' δ ψ) :
    -(1560 * δ / bernExp σ.p (σ.guards univ)) ≤ σ.covH φ ψ := by
  have hδ0 := (pow_nonneg σ.t_pos.le _).trans hδ
  have hP := bernExp_guards_univ_pos ht
  obtain ⟨hbP, hb⟩ := bernExp_guards_pos ht (A ∪ A')
  have hU : ∀ ω, σ.guards (A ∪ A') ω = σ.guards A ω * σ.guards A' ω := fun ω => prod_union hA
  have hφψ := (abs_le.1 (((hφ.mono (subset_union_left (s₂ := A')) le_rfl).mul
    (hψ.mono (subset_union_right (s₁ := A)) le_rfl)).abs_EH_sub_div_le ht
      (by linarith : _ ≤ δ + δ))).1
  have hx := (abs_le.1 (hφ.abs_EH_sub_div_le ht hδ)).2
  have hy := (abs_le.1 (hψ.abs_EH_sub_div_le ht hδ)).2
  have hF := hφ.bernExp_mul_guards_mem_Icc
  have hF' := hψ.bernExp_mul_guards_mem_Icc
  have h₁ : bernExp σ.p (σ.guards (A ∪ A')) = bernCov σ.p (σ.guards A) (σ.guards A') +
      bernExp σ.p (σ.guards A) * bernExp σ.p (σ.guards A') := by
    rw [← bernExp_mul_eq_bernCov_add]
    exact bernExp_congr _ hU
  have h₂ : _ ≤ bernExp σ.p fun ω => φ ω * σ.guards A ω * (ψ ω * σ.guards A' ω) :=
    bernExp_mul_bernExp_le_bernExp_mul σ.isBias (hφ.mul_guards ht hδ).monotone
      (hψ.mul_guards ht hδ).monotone
  have h₃ := mul_div_le_div_add (bernExp_guards_pos ht A).2 (bernExp_guards_pos ht A').2 hb h₁ hF
    hF' (((isTest_guards ht A).mono subset_rfl hδ).bernCov_guards_mem_Icc hδ0 hA) h₂
  have h₄ : 156 * δ / bernExp σ.p (σ.guards (A ∪ A')) ≤ 156 * δ / bernExp σ.p (σ.guards univ) :=
    div_le_div_of_nonneg_left (by linarith) hP hbP
  rw [bernExp_congr σ.p fun ω => show φ ω * ψ ω * σ.guards (A ∪ A') ω =
    φ ω * σ.guards A ω * (ψ ω * σ.guards A' ω) by rw [hU]; ring] at hφψ
  have hH := EH_mem_Icc ht hψ.mem_Icc
  have hx₁ := (div_le_one (bernExp_guards_pos ht A).2).2 hF.2
  have hx₀ := div_nonneg hF.1 (bernExp_guards_pos ht A).2.le
  have hε : 0 ≤ 156 * δ / bernExp σ.p (σ.guards univ) := div_nonneg (by linarith) hP.le
  rw [covH]
  simp only [show ∀ c d : ℝ, c * d / bernExp σ.p (σ.guards univ) =
    c * (d / bernExp σ.p (σ.guards univ)) from fun _ _ => mul_div_assoc _ _ _] at *
  generalize bernExp σ.p (fun ω => φ ω * σ.guards A ω) / bernExp σ.p (σ.guards A) = x at *
  generalize bernExp σ.p (fun ω => ψ ω * σ.guards A' ω) / bernExp σ.p (σ.guards A') = y at *
  have h₅ : σ.EH φ * σ.EH ψ - x * y = (σ.EH φ - x) * σ.EH ψ + x * (σ.EH ψ - y) := by ring
  have h₆ := mul_le_mul_of_nonneg_right hx hH.1
  have h₇ := mul_le_mul_of_nonneg_left hy hx₀
  rw [add_div] at hφψ
  linarith [mul_le_mul_of_nonneg_left hH.2 hε, mul_le_mul_of_nonneg_right hx₁ hε]

/-- **Association**: tests on disjoint sets of ports are almost positively correlated. -/
theorem IsTest.neg_le_covH (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ) (hA : Disjoint A A')
    (hφ : σ.IsTest A δ φ) (hψ : σ.IsTest A' δ ψ) : -(δ / σ.t ^ 158) ≤ σ.covH φ ψ :=
  (neg_le_neg (mul_div_guards_le ht ((pow_nonneg σ.t_pos.le _).trans hδ) (by norm_num))).trans
    (hφ.neg_le_covH_aux ht hδ hA hψ)

/-- **Newman's inequality** on disjoint sets of ports: if the increments of `f` and `g` are bounded
by multiples of tests, the covariance of `f` and `g` is at most that of the bounds. -/
theorem abs_covH_le (ht : σ.t ≤ 1 / 1000) (hδ : σ.t ^ 1000 ≤ δ) (hA : Disjoint A A')
    (hV : σ.IsTest A δ V) (hW : σ.IsTest A' δ W) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hf1 : ∀ ω, |f ω| ≤ 1) (hg1 : ∀ ω, |g ω| ≤ 1) (hf : IncrementLE f fun ω => M * V ω)
    (hg : IncrementLE g fun ω => M' * W ω) :
    |σ.covH f g| ≤ M * M' * σ.covH V W + (1 + M) * (1 + M') * (δ / σ.t ^ 158) := by
  have hδ0 := (pow_nonneg σ.t_pos.le _).trans hδ
  have hC : 0 < 2 * (M + 1) := by linarith
  have hC' : 0 < 2 * (M' + 1) := by linarith
  -- `M V + f` and `M' W + g` are multiples of tests
  have key : ∀ {f g : (Fin σ.n → Bool) → ℝ}, (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) →
      IncrementLE f (fun ω => M * V ω) → IncrementLE g (fun ω => M' * W ω) →
      -((1 + M) * (1 + M') * (δ / σ.t ^ 158)) ≤
        M' * (M * σ.covH V W + σ.covH f W) + (M * σ.covH V g + σ.covH f g) := by
    intro f g hf1 hg1 hf hg
    have h := (IsTest.of_incrementLE hδ0 hM hV hf1 hf).neg_le_covH_aux ht hδ hA
      (IsTest.of_incrementLE hδ0 hM' hW hg1 hg)
    simp only [covH_const_mul_left, covH_const_add_left ht, covH_add_left, covH_const_mul_right,
      covH_const_add_right ht, covH_add_right] at h
    rw [le_inv_mul_iff₀ hC', mul_left_comm M', ← mul_add, le_inv_mul_iff₀ hC] at h
    refine le_trans ?_ h
    rw [mul_neg, mul_neg, neg_le_neg_iff]
    have h' := mul_le_mul_of_nonneg_left (mul_div_guards_le ht hδ0 (C := 6240) (by norm_num))
      (by positivity : 0 ≤ (1 + M) * (1 + M'))
    refine le_trans (le_of_eq (by ring)) h'
  have h₁ := key hf1 hg1 hf hg
  have h₂ := key (fun ω => (abs_neg _).trans_le (hf1 ω)) (fun ω => (abs_neg _).trans_le (hg1 ω))
    hf.neg hg.neg
  have h₃ := key hf1 (fun ω => (abs_neg _).trans_le (hg1 ω)) hf hg.neg
  have h₄ := key (fun ω => (abs_neg _).trans_le (hf1 ω)) hg1 hf.neg hg
  simp only [covH_neg_left, covH_neg_right] at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith

end Percolation.SiteRegister.Setup
