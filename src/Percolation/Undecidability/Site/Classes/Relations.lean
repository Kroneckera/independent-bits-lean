/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Classes.Extension

/-!
# The mass of a class of tied groups

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Let `f` and `f'` be functions with values in `[0, 1]` of the fields of two groups `P` and `Q`, such
that `f f'` is carried by the tie of `P` and `Q`, and that `f` and `f'` agree on the clique
(`Fields.IsClass`). Then the mass `c` of `f f'` on the clique of the four groups `P, Q, R, S`
satisfies five relations with `a = E f`, `a' = E f'`, the mass `n` of `f` on the tie of `P, R` and
the mass `n'` of `f'` on the tie of `Q, S`: with `h = s ^ 39`,

`a c = h c`, `a' c = h c`, `h a' n = c`, `h a n' = c`, `n n' = c`,

up to small errors. They force `c (c - h ^ 4) = 0` (`IsClass.mass_mul_abs_sub_le`): a class of tied
groups has the mass `s ^ 156` or no mass. Every relation is the independence of the fields of two
disjoint sets of groups, combined with the extension to the clique; the ties that are missing are
supplied by transitivity.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister

/-- A factor in `[0, 1]` does not enlarge an error. -/
private theorem abs_mul_le_of_mem {k x ε : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) (h : |x| ≤ ε) :
    |k * x| ≤ ε := by
  rw [abs_mul, abs_of_nonneg hk.1]
  exact (mul_le_of_le_one_left (abs_nonneg x) hk.2).trans h

/-- **The relations determine the mass**: `c ^ 2 = h a' n h a n' = h ^ 2 a a' c = h ^ 4 c`. -/
private theorem mul_abs_sub_pow_le {a a' n n' c h ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hn' : n' ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (h₁ : |a * c - h * c| ≤ ε) (h₂ : |a' * c - h * c| ≤ ε)
    (h₃ : |h * (a' * n) - c| ≤ ε) (h₄ : |h * (a * n') - c| ≤ ε) (h₅ : |n * n' - c| ≤ ε) :
    c * |c - h ^ 4| ≤ 5 * ε := by
  have hh2 := unitInterval.mul_mem hh hh
  have k₁ := abs_mul_le_of_mem hc h₄
  have k₂ := abs_mul_le_of_mem (unitInterval.mul_mem hh (unitInterval.mul_mem ha hn')) h₃
  have k₃ := abs_mul_le_of_mem (unitInterval.mul_mem hh2 (unitInterval.mul_mem ha ha')) h₅
  have k₄ := abs_mul_le_of_mem (unitInterval.mul_mem hh2 ha) h₂
  have k₅ := abs_mul_le_of_mem (unitInterval.mul_mem hh2 hh) h₁
  rw [← abs_of_nonneg hc.1, ← abs_mul, abs_of_nonneg hc.1]
  rw [abs_le] at k₁ k₂ k₃ k₄ k₅ ⊢
  constructor <;> linarith

/-! ### Four groups -/

/-- One group and the three others. -/
private theorem nodup_one : ∀ {P Q R S : Fin 4}, [P, Q, R, S].Nodup →
    P ≠ Q ∧ Q ∈ ({P}ᶜ : Finset (Fin 4)) ∧ insert P ({P}ᶜ : Finset (Fin 4)) = univ := by
  decide

/-- Three groups and the last one. -/
private theorem nodup_three : ∀ {P Q R S : Fin 4}, [P, Q, R, S].Nodup →
    P ≠ Q ∧ P ≠ R ∧ Q ∉ ({P, R} : Finset (Fin 4)) ∧ P ∈ ({P, Q} : Finset (Fin 4)) ∧
      R ∉ ({P, Q} : Finset (Fin 4)) ∧ P ∈ ({S}ᶜ : Finset (Fin 4)) ∧
      Q ∈ ({S}ᶜ : Finset (Fin 4)) ∧ insert R ({P, Q} : Finset (Fin 4)) = {S}ᶜ := by
  decide

/-- Two pairs of groups. -/
private theorem nodup_two_two : ∀ {P Q R S : Fin 4}, [P, Q, R, S].Nodup →
    P ≠ Q ∧ P ≠ R ∧ Q ≠ S ∧ Disjoint ({P, R} : Finset (Fin 4)) {Q, S} ∧
      P ∈ ({P, Q} : Finset (Fin 4)) ∧ Q ∈ insert R ({P, Q} : Finset (Fin 4)) ∧
      R ∉ ({P, Q} : Finset (Fin 4)) ∧ S ∉ insert R ({P, Q} : Finset (Fin 4)) ∧
      insert S (insert R ({P, Q} : Finset (Fin 4))) = univ := by
  decide

/-- Both pairs of groups are exchanged. -/
private theorem nodup_swap : ∀ {P Q R S : Fin 4}, [P, Q, R, S].Nodup →
    P ≠ Q ∧ Q ≠ S ∧ [Q, P, S, R].Nodup := by
  decide

namespace Setup.Fields

variable {σ : Setup} {F : σ.Fields} {P Q R S : Fin 4} {e L Λ ν : ℝ}
  {f f' : (Fin σ.n → Bool) → ℝ}

/-- **Two labels of one class**: functions `f` and `f'` of the fields of the groups `P` and `Q` with
the Lipschitz constant `L`. Their product is carried by the tie of `P` and `Q` up to the mass `Λ`,
and on the clique they agree up to the mass `ν`. -/
structure IsClass (F : σ.Fields) (P Q : Fin 4) (e L Λ ν : ℝ) (f f' : (Fin σ.n → Bool) → ℝ) :
    Prop where
  left : F.IsTameLip {P} e L f
  right : F.IsTameLip {Q} e L f'
  left_mem_Icc : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1
  right_mem_Icc : ∀ ω, f' ω ∈ Set.Icc (0 : ℝ) 1
  tied : σ.EH (fun ω => f ω * f' ω * (1 - F.m P Q 1 ω)) ≤ Λ
  left_le : σ.EH (fun ω => F.ties univ ω * (f ω * (1 - f' ω))) ≤ ν
  right_le : σ.EH (fun ω => F.ties univ ω * (f' ω * (1 - f ω))) ≤ ν

namespace IsClass

/-- The two groups may be exchanged. -/
theorem symm (hc : F.IsClass P Q e L Λ ν f f') (hPQ : P ≠ Q) : F.IsClass Q P e L Λ ν f' f where
  left := hc.right
  right := hc.left
  left_mem_Icc := hc.right_mem_Icc
  right_mem_Icc := hc.left_mem_Icc
  tied := by simpa only [F.tie_comm hPQ, mul_comm (f' _)] using hc.tied
  left_le := hc.right_le
  right_le := hc.left_le

variable (hc : F.IsClass P Q e L Λ ν f f')
include hc

/-- The product of the two labels has values in `[0, 1]`. -/
theorem mul_mem_Icc (ω : Fin σ.n → Bool) : f ω * f' ω ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (hc.left_mem_Icc ω) (hc.right_mem_Icc ω)

/-- The mass on the clique at which the labels disagree is nonnegative. -/
theorem left_nonneg : 0 ≤ σ.EH fun ω => F.ties univ ω * (f ω * (1 - f' ω)) :=
  σ.EH_nonneg fun ω => mul_nonneg (F.ties_mem_Icc univ ω).1
    (mul_nonneg (hc.left_mem_Icc ω).1 (sub_nonneg.2 (hc.right_mem_Icc ω).2))

/-- Against the product of the labels, the tie of `P` and `Q` may be added. -/
theorem abs_EH_sub_le (hPQ : P ≠ Q) {Y : (Fin σ.n → Bool) → ℝ}
    (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    |σ.EH (fun ω => f ω * f' ω * Y ω) - σ.EH (fun ω => f ω * f' ω * (F.m P Q 1 ω * Y ω))| ≤ Λ := by
  have key : ∀ ω, f ω * f' ω * Y ω - f ω * f' ω * (F.m P Q 1 ω * Y ω) ∈
      Set.Icc 0 (f ω * f' ω * (1 - F.m P Q 1 ω)) := fun ω => by
    have h₁ := mul_nonneg (hc.mul_mem_Icc ω).1 (sub_nonneg.2 (F.m_mem_Icc hPQ 1 ω).2)
    rw [show f ω * f' ω * Y ω - f ω * f' ω * (F.m P Q 1 ω * Y ω) =
      f ω * f' ω * (1 - F.m P Q 1 ω) * Y ω by ring]
    exact ⟨mul_nonneg h₁ (hY ω).1, mul_le_of_le_one_right h₁ (hY ω).2⟩
  rw [← EH_sub, abs_of_nonneg (σ.EH_nonneg fun ω => (key ω).1)]
  exact (σ.EH_mono fun ω => (key ω).2).trans hc.tied

variable (h : F.TieFacts e) (hd : [P, Q, R, S].Nodup)
include h hd

/-- The first relation: `a c = h c`. The label `f` is independent of the ties of the three other
groups times `f'`. -/
private theorem abs_mean_mul_mass_sub_le :
    |σ.EH f * σ.EH (fun ω => f ω * f' ω * F.ties univ ω) -
      σ.s ^ 39 * σ.EH (fun ω => f ω * f' ω * F.ties univ ω)| ≤
        67 * ((13 + L) ^ 2 * e) + Λ + 3 * e + 3600 * ((1 + L) * e) + ν := by
  obtain ⟨hPQ, hQ, hU⟩ := nodup_one hd
  have hf' := hc.right.mono (singleton_subset_iff.2 hQ) le_rfl
  have h₁ := h.abs_covH_le disjoint_compl_right hc.left ((h.isTameLip_ties {P}ᶜ).mul hf')
  have h₂ := hc.abs_EH_sub_le hPQ (F.ties_mem_Icc {P}ᶜ)
  have h₃ := h.abs_EH_mul_tie_mul_ties_sub_le (g := P) hQ (by simp) hc.mul_mem_Icc
  have h₄ := h.abs_EH_clique_mul_sub_le hf'.isLipTest hc.right_mem_Icc
  have h₅ := hc.right_le
  have h₆ := (hc.symm hPQ).left_nonneg
  have e₁ : σ.EH (fun ω => F.ties univ ω * (f' ω * (1 - f ω))) =
      σ.EH (fun ω => F.ties univ ω * f' ω) - σ.EH fun ω => f ω * f' ω * F.ties univ ω := by
    rw [← EH_sub]
    exact σ.EH_congr fun ω => by ring
  have e₂ : σ.EH (fun ω => f ω * (F.ties {P}ᶜ ω * f' ω)) =
      σ.EH fun ω => f ω * f' ω * F.ties {P}ᶜ ω := σ.EH_congr fun ω => by ring
  rw [covH, e₂] at h₁
  rw [hU] at h₃
  rw [e₁] at h₅ h₆
  have ha := EH_mem_Icc h.t_le hc.left_mem_Icc
  have hh := σ.s_pow_mem_Icc 39
  have k₁ := abs_mul_le_of_mem ha (abs_le.2 ⟨(neg_nonpos.2 (h₆.trans h₅)).trans h₆, h₅⟩)
  have k₂ := abs_mul_le_of_mem ha h₄
  have k₃ := abs_mul_le_of_mem hh h₁
  have k₄ := abs_mul_le_of_mem hh h₂
  have k₅ := abs_mul_le_of_mem hh h₃
  have k₆ : 0 ≤ (156 + 12 * L) * e :=
    mul_nonneg (by linarith [hc.left.nonneg]) h.nonneg
  rw [abs_le] at k₁ k₂ k₃ k₄ k₅ ⊢
  constructor <;> linarith

/-- The third relation: `h a' n = c`. The label `f'` is independent of the tie of `P` and `R` times
`f`. -/
private theorem abs_mean_mul_tie_sub_le :
    |σ.s ^ 39 * (σ.EH f' * σ.EH (fun ω => f ω * F.m P R 1 ω)) -
      σ.EH (fun ω => f ω * f' ω * F.ties univ ω)| ≤
        67 * ((13 + L) ^ 2 * e) + Λ + 3 * e + 3600 * ((1 + 2 * L) * e) := by
  obtain ⟨hPQ, hPR, hQR, hP, hR, hPS, hQS, hU⟩ := nodup_three hd
  have h₁ := h.abs_covH_le (disjoint_singleton_left.2 hQR) hc.right
    ((hc.left.mono (singleton_subset_iff.2 (mem_insert_self P {R})) le_rfl).mul
      (h.isTameLip_m hPR 1))
  have h₂ := hc.abs_EH_sub_le hPQ (F.m_mem_Icc hPR 1)
  have h₃ := h.abs_EH_mul_tie_mul_ties_sub_le hP hR hc.mul_mem_Icc
  have h₄ := h.abs_EH_clique_mul_sub_le ((hc.left.mono (singleton_subset_iff.2 hPS) le_rfl).mul
    (hc.right.mono (singleton_subset_iff.2 hQS) le_rfl)).isLipTest hc.mul_mem_Icc
  have e₁ : σ.EH (fun ω => f' ω * (f ω * F.m P R 1 ω)) = σ.EH fun ω => f ω * f' ω * F.m P R 1 ω :=
    σ.EH_congr fun ω => by ring
  rw [covH, e₁] at h₁
  simp only [hU, F.ties_pair hPQ, F.tie_comm hPR.symm, mul_comm (F.m P R 1 _)] at h₃
  simp only [mul_comm (F.ties _ _)] at h₄
  have hh := σ.s_pow_mem_Icc 39
  have k₁ := abs_mul_le_of_mem hh h₁
  have k₂ := abs_mul_le_of_mem hh h₂
  have k₃ := abs_mul_le_of_mem hh h₃
  have k₄ : 0 ≤ (166 + 22 * L) * e :=
    mul_nonneg (by linarith [hc.left.nonneg]) h.nonneg
  rw [abs_le] at k₁ k₂ k₃ h₄ ⊢
  constructor <;> linarith

/-- The fifth relation: `n n' = c`. The two pairs `P, R` and `Q, S` are independent. -/
private theorem abs_tie_mul_tie_sub_le :
    |σ.EH (fun ω => f ω * F.m P R 1 ω) * σ.EH (fun ω => f' ω * F.m Q S 1 ω) -
      σ.EH (fun ω => f ω * f' ω * F.ties univ ω)| ≤ 67 * ((13 + L) ^ 2 * e) + Λ + 6 * e := by
  obtain ⟨hPQ, hPR, hQS, hdisj, hP, hQ, hR, hS, hU⟩ := nodup_two_two hd
  have hmR := F.m_mem_Icc hPR 1
  have hmS := F.m_mem_Icc hQS 1
  have h₁ := h.abs_covH_le hdisj
    ((hc.left.mono (singleton_subset_iff.2 (mem_insert_self P {R})) le_rfl).mul
      (h.isTameLip_m hPR 1))
    ((hc.right.mono (singleton_subset_iff.2 (mem_insert_self Q {S})) le_rfl).mul
      (h.isTameLip_m hQS 1))
  have h₂ := hc.abs_EH_sub_le hPQ fun ω => unitInterval.mul_mem (hmR ω) (hmS ω)
  have h₃ := h.abs_EH_mul_tie_mul_ties_sub_le hP hR fun ω =>
    unitInterval.mul_mem (hc.mul_mem_Icc ω) (hmS ω)
  have h₄ := h.abs_EH_mul_tie_mul_ties_sub_le hQ hS hc.mul_mem_Icc
  have e₁ : σ.EH (fun ω => f ω * F.m P R 1 ω * (f' ω * F.m Q S 1 ω)) =
      σ.EH fun ω => f ω * f' ω * (F.m P R 1 ω * F.m Q S 1 ω) := σ.EH_congr fun ω => by ring
  have e₂ : σ.EH (fun ω => f ω * f' ω * (F.m P Q 1 ω * (F.m P R 1 ω * F.m Q S 1 ω))) =
      σ.EH fun ω => f ω * f' ω * F.m Q S 1 ω * (F.m R P 1 ω * F.ties {P, Q} ω) :=
    σ.EH_congr fun ω => by rw [F.ties_pair hPQ, F.tie_comm hPR.symm]; ring
  have e₃ : σ.EH (fun ω => f ω * f' ω * F.m Q S 1 ω * F.ties (insert R {P, Q}) ω) =
      σ.EH fun ω => f ω * f' ω * (F.m S Q 1 ω * F.ties (insert R {P, Q}) ω) :=
    σ.EH_congr fun ω => by rw [F.tie_comm hQS.symm]; ring
  rw [covH, e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [hU] at h₄
  have k₁ : 0 ≤ (160 + 20 * L) * e :=
    mul_nonneg (by linarith [hc.left.nonneg]) h.nonneg
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

/-- **A class of tied groups has the mass `s ^ 156` or no mass.** -/
theorem mass_mul_abs_sub_le {ε : ℝ}
    (hε : 67 * ((13 + L) ^ 2 * e) + Λ + 6 * e + 3600 * ((1 + 2 * L) * e) + ν ≤ ε) :
    σ.EH (fun ω => f ω * f' ω * F.ties univ ω) *
      |σ.EH (fun ω => f ω * f' ω * F.ties univ ω) - σ.s ^ 156| ≤ 5 * ε := by
  obtain ⟨hPQ, hQS, hd'⟩ := nodup_swap hd
  have hc' := hc.symm hPQ
  have he := h.nonneg
  have hL := mul_nonneg hc.left.nonneg he
  have hν := hc.left_nonneg.trans hc.left_le
  have h₂ := hc'.abs_mean_mul_mass_sub_le h hd'
  have h₄ := hc'.abs_mean_mul_tie_sub_le h hd'
  simp only [mul_comm (f' _) (f _)] at h₂ h₄
  have key := mul_abs_sub_pow_le (ε := ε) (EH_mem_Icc h.t_le hc.left_mem_Icc)
    (EH_mem_Icc h.t_le hc.right_mem_Icc)
    (EH_mem_Icc h.t_le fun ω => unitInterval.mul_mem (hc.right_mem_Icc ω) (F.m_mem_Icc hQS 1 ω))
    (EH_mem_Icc h.t_le fun ω => unitInterval.mul_mem (hc.mul_mem_Icc ω) (F.ties_mem_Icc univ ω))
    (σ.s_pow_mem_Icc 39) ((hc.abs_mean_mul_mass_sub_le h hd).trans (by linarith))
    (h₂.trans (by linarith)) ((hc.abs_mean_mul_tie_sub_le h hd).trans (by linarith))
    (h₄.trans (by linarith)) ((hc.abs_tie_mul_tie_sub_le h hd).trans (by linarith))
  rwa [← pow_mul] at key

end IsClass

end Setup.Fields

end Percolation.SiteRegister
