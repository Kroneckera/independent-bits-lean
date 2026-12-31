/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Classes.Bins
public import Percolation.Undecidability.Site.Classes.Relations

/-!
# Labels of the groups of a register

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Fix a port `x` with the opponents `g` and `g'`. `F.label x g δ θ k` is the soft bin `k` of the group
`g`, read on the averaged reports `<` and `=` of `x` against it. Two groups whose labels lie in one
bin are tied (`TieFacts.EH_label_mul_label_mul_one_sub_tie_le`): ordered groups have different
ranks, and a collapsed group has no chance of a tie, so it lies in no bin. Conversely, tied groups
have the same label (`TieFacts.EH_tie_mul_abs_label_sub_le`), and at the clique the bins are sharp
up to the fuzziness of the walls. So the labels of `g` and `g'` form a class in the sense of
`Fields.IsClass` (`TieFacts.isClass_label`). At the clique the bins add up to one
(`TieFacts.EH_clique_mul_one_sub_sum_label_mem`).
-/

@[expose] public section

open PosetLaws.Tools (revSign)
open BernoulliCube Finset
open PosetLaws.Tools.SoftBins (ramp ramp_le_one)

namespace Percolation.SiteRegister

/-- A pair of labels of weight `p` that is not tied is ordered or collapsed: `m₀`, `m₁`, `m₂` are
the matching bits, `Φ` the collapse of one of the two groups and `φ`, `φ'` those of the groups. -/
private theorem mul_one_sub_tie_le {ψ ψ' m₀ m₁ m₂ Φ φ φ' : ℝ} (hψ : ψ ∈ Set.Icc (0 : ℝ) 1)
    (hψ' : ψ' ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hφ' : φ' ∈ Set.Icc (0 : ℝ) 1) :
    ψ * ψ' * (1 - m₁) ≤ m₀ * (ψ * ψ') + m₂ * (ψ' * ψ) + φ * ψ + φ' * ψ' +
      |Φ - (1 - (1 - φ) * (1 - φ'))| + |m₀ + m₁ + m₂ - (1 - Φ)| := by
  have hp := unitInterval.mul_mem hψ hψ'
  have h₁ : ∀ a : ℝ, ψ * ψ' * a ≤ |a| := fun a =>
    (mul_le_mul_of_nonneg_left (le_abs_self a) hp.1).trans
      (mul_le_of_le_one_left (abs_nonneg a) hp.2)
  have h₂ := h₁ (-(m₀ + m₁ + m₂ - (1 - Φ)))
  rw [abs_neg] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hψ.1 hψ'.2) hφ.1
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hψ'.1 hψ.2) hφ'.1
  have h₅ := mul_nonneg (mul_nonneg hφ.1 hφ'.1) hp.1
  linarith [h₁ (Φ - (1 - (1 - φ) * (1 - φ')))]

namespace Setup.Fields

variable {σ : Setup}

/-- The soft bin `k` of the group `g`, read on its averages against the port `x`. -/
noncomputable def label (F : σ.Fields) (x : Port) (g : Fin 4) (δ θ : ℝ) (k : ℕ)
    (ω : Fin σ.n → Bool) : ℝ :=
  softBin σ.s δ θ k (F.w x g 0 ω) (F.w x g 1 ω)

variable {F : σ.Fields} {e δ θ : ℝ} {M : ℕ} {x : Port} {g g' : Fin 4}

/-- A label has values in `[0, 1]`. -/
theorem label_mem_Icc (hG : IsGrid σ.s δ θ M) (x : Port) (g : Fin 4) (k : ℕ) (ω : Fin σ.n → Bool) :
    F.label x g δ θ k ω ∈ Set.Icc (0 : ℝ) 1 :=
  hG.softBin_mem_Icc k _ _

namespace TieFacts

variable (h : F.TieFacts e) (hG : IsGrid σ.s δ θ M)
include h hG

/-- The label of a group is a Lipschitz function of tame tests. -/
theorem isTameLip_label (hx : Opponent x g) (k : ℕ) :
    F.IsTameLip {g} e (8 / δ) (F.label x g δ θ k) := by
  have hw : ∀ i : Fin 2, F.IsTameLip {g} e 2 (![F.w x g 0, F.w x g 1] i) := by
    simp only [Fin.forall_fin_two]
    exact ⟨h.isTameLip_w hx 0, h.isTameLip_w hx 1⟩
  have h₁ := LipschitzOver.comp (F.convex_setOf_isTame {g} e) h.nonempty_setOf_isTame hw
    (D := Set.univ) (fun _ _ => trivial) (c := fun _ => 2 / δ)
    (fun _ => div_nonneg zero_le_two hG.δ_pos.le) (Φ := fun u => softBin σ.s δ θ k (u 0) (u 1))
    (fun u v _ _ => (hG.abs_softBin_sub_le k _ _ _ _).trans_eq (by
      rw [Fin.sum_univ_two, mul_add]))
    fun u _ => abs_le.2 ⟨by linarith [(hG.softBin_mem_Icc k (u 0) (u 1)).1],
      (hG.softBin_mem_Icc k (u 0) (u 1)).2⟩
  rw [Fin.sum_univ_two, show 2 / δ * 2 + 2 / δ * 2 = 8 / δ by ring] at h₁
  exact h₁

/-! ### Two groups in one bin -/

/-- A collapsed group lies in no bin. -/
private theorem EH_collapse_mul_label_le (hx : Opponent x g) (k : ℕ) :
    σ.EH (fun ω => F.loc (.collapse₁ g) ω * F.label x g δ θ k ω) ≤ 10 * (e / σ.s) := by
  have hs := hG.s_pos
  refine (σ.EH_mono (ψ := fun ω => 2 / σ.s * (F.loc (.collapse₁ g) ω *
    (1 - F.loc (.collapse₁ g) ω) + |∑ a, F.w x g a ω - (1 - F.loc (.collapse₁ g) ω)|))
      fun ω => ?_).trans ?_
  · have hφ := F.loc_mem_Icc (J := .collapse₁ g) trivial ω
    have hw := fun a => (F.w_mem_Icc hx a ω).1
    have h₁ := mul_le_mul_of_nonneg_left (hG.softBin_le_mul k (F.w x g 0 ω) (hw 1)) hφ.1
    refine h₁.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₂ : F.w x g 1 ω ≤ ∑ a, F.w x g a ω := single_le_sum (fun a _ => hw a) (mem_univ 1)
    have h₃ := mul_le_mul_of_nonneg_left (h₂.trans (sub_le_iff_le_add'.1
      (le_abs_self (∑ a, F.w x g a ω - (1 - F.loc (.collapse₁ g) ω))))) hφ.1
    linarith [mul_le_of_le_one_left
      (abs_nonneg (∑ a, F.w x g a ω - (1 - F.loc (.collapse₁ g) ω))) hφ.2]
  · rw [EH_const_mul, EH_add]
    calc _ ≤ 2 / σ.s * (e + 4 * e) :=
          mul_le_mul_of_nonneg_left (add_le_add (h.collapse_idem g) (h.sum_w hx)) (by positivity)
      _ = 10 * (e / σ.s) := by ring

/-- Ordered groups do not lie in one bin. -/
private theorem EH_lt_mul_label_mul_label_le (hg : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') (k : ℕ) :
    σ.EH (fun ω => F.m g g' 0 ω * (F.label x g δ θ k ω * F.label x g' δ θ k ω)) ≤
      3 * (e / σ.s) := by
  have hs := hG.s_pos
  refine (σ.EH_mono fun ω => (mul_le_mul_of_nonneg_left (hG.softBin_mul_softBin_le k _ _ _ _)
    (F.m_mem_Icc hg 0 ω).1).trans_eq (mul_left_comm _ _ _)).trans ?_
  rw [EH_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.order x g g' hg hx hx') (by positivity)).trans_eq (by ring)

/-- **Two groups in one bin are tied.** -/
theorem EH_label_mul_label_mul_one_sub_tie_le (hg : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') (k : ℕ) :
    σ.EH (fun ω => F.label x g δ θ k ω * F.label x g' δ θ k ω * (1 - F.m g g' 1 ω)) ≤
      28 * (e / σ.s) := by
  have h₁ := σ.EH_mono fun ω => mul_one_sub_tie_le (m₀ := F.m g g' 0 ω) (m₁ := F.m g g' 1 ω)
    (m₂ := F.m g g' 2 ω) (Φ := F.loc (.collapse₂ g g') ω) (label_mem_Icc (F := F) hG x g k ω)
    (label_mem_Icc (F := F) hG x g' k ω) (F.loc_mem_Icc (J := .collapse₁ g) trivial ω)
    (F.loc_mem_Icc (J := .collapse₁ g') trivial ω)
  have h₂ := h.sum_m g g' hg
  have h₃ := h.EH_lt_mul_label_mul_label_le hG hg.symm hx' hx k
  rw [F.m_comm hg.symm, show revSign 0 = 2 from rfl] at h₃
  simp only [Fin.sum_univ_three] at h₂
  simp only [EH_add] at h₁
  have h₄ : e ≤ e / σ.s := le_div_self h.nonneg hG.s_pos hG.s_le
  linarith [h.EH_lt_mul_label_mul_label_le hG hg hx hx' k, h.EH_collapse_mul_label_le hG hx k,
    h.EH_collapse_mul_label_le hG hx' k, h.collapse_pair g g' hg]

/-! ### Labels at the clique -/

/-- **Tied groups have the same label.** -/
theorem EH_tie_mul_abs_label_sub_le (hg : g ≠ g') (hx : Opponent x g) (hx' : Opponent x g')
    (k : ℕ) :
    σ.EH (fun ω => F.m g g' 1 ω * |F.label x g δ θ k ω - F.label x g' δ θ k ω|) ≤
      4 * (e / δ) := by
  have hδ := hG.δ_pos
  refine (σ.EH_mono (ψ := fun ω => 2 / δ * (F.m g g' 1 ω * |F.w x g 0 ω - F.w x g' 0 ω| +
    F.m g g' 1 ω * |F.w x g 1 ω - F.w x g' 1 ω|)) fun ω => ?_).trans ?_
  · rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hG.abs_softBin_sub_le k _ _ _ _) (F.m_mem_Icc hg 1 ω).1
  · rw [EH_const_mul, EH_add]
    calc _ ≤ 2 / δ * (e + e) := mul_le_mul_of_nonneg_left (add_le_add
          (h.tie_sub x g g' 0 hg hx hx') (h.tie_sub x g g' 1 hg hx hx')) (by positivity)
      _ = 4 * (e / δ) := by ring

/-- At the clique the averaged chance of a tie is `s`. -/
private theorem EH_clique_mul_abs_le (hg : g ≠ g') (hx : Opponent x g) (hx' : Opponent x g') :
    σ.EH (fun ω => F.ties univ ω * (4 / σ.s * |F.w x g 1 ω - σ.s|)) ≤ 4 * (e / σ.s) := by
  have hs := hG.s_pos
  refine (σ.EH_mono (ψ := fun ω => 4 / σ.s * (F.m g g' 1 ω * |F.w x g 1 ω - σ.s|))
    fun ω => ?_).trans ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (F.ties_le_tie hg (mem_univ _) (mem_univ _) ω) (abs_nonneg _)) (by positivity)
  · rw [EH_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.tie_chance x g g' hg hx hx') (by positivity)).trans_eq
      (by ring)

/-- **The labels of the two opponents of a port form a class.** The error of their agreement on the
clique contains the fuzziness of the walls, read on one of the groups. -/
theorem isClass_label (hg : g ≠ g') (hx : Opponent x g) (hx' : Opponent x g') {k : ℕ} (hk : k < M) :
    F.IsClass g g' e (8 / δ) (28 * (e / σ.s))
      (σ.EH (fun ω => F.ties univ ω * rankFuzz σ.s δ θ M (F.w x g 0 ω) (F.w x g 1 ω)) +
        4 * (e / σ.s) + 4 * (e / δ)) (F.label x g δ θ k) (F.label x g' δ θ k) := by
  have hψ := label_mem_Icc (F := F) hG x g k
  -- a label against its own complement and the distance of the labels
  have key : ∀ {W : (Fin σ.n → Bool) → ℝ}, (∀ ω, W ω ≤ F.label x g δ θ k ω *
      (1 - F.label x g δ θ k ω) + |F.label x g δ θ k ω - F.label x g' δ θ k ω|) →
      σ.EH (fun ω => F.ties univ ω * W ω) ≤
        σ.EH (fun ω => F.ties univ ω * rankFuzz σ.s δ θ M (F.w x g 0 ω) (F.w x g 1 ω)) +
          4 * (e / σ.s) + 4 * (e / δ) := fun {W} hW => by
    refine (σ.EH_mono (ψ := fun ω => F.ties univ ω *
      rankFuzz σ.s δ θ M (F.w x g 0 ω) (F.w x g 1 ω) +
        F.ties univ ω * (4 / σ.s * |F.w x g 1 ω - σ.s|) +
          F.m g g' 1 ω * |F.label x g δ θ k ω - F.label x g' δ θ k ω|) fun ω => ?_).trans ?_
    · have hK := (F.ties_mem_Icc univ ω).1
      rw [← mul_add]
      refine (mul_le_mul_of_nonneg_left (hW ω) hK).trans ((mul_add ..).trans_le (add_le_add
        (mul_le_mul_of_nonneg_left (hG.softBin_mul_one_sub_le hk _ _) hK)
        (mul_le_mul_of_nonneg_right (F.ties_le_tie hg (mem_univ _) (mem_univ _) ω)
          (abs_nonneg _))))
    · rw [EH_add, EH_add]
      exact add_le_add (add_le_add le_rfl (h.EH_clique_mul_abs_le hG hg hx hx'))
        (h.EH_tie_mul_abs_label_sub_le hG hg hx hx' k)
  exact
    { left := h.isTameLip_label hG hx k
      right := h.isTameLip_label hG hx' k
      left_mem_Icc := hψ
      right_mem_Icc := label_mem_Icc hG x g' k
      tied := h.EH_label_mul_label_mul_one_sub_tie_le hG hg hx hx' k
      left_le := key fun ω => by
        linarith [mul_le_mul_of_nonneg_left
            (le_abs_self (F.label x g δ θ k ω - F.label x g' δ θ k ω)) (hψ ω).1,
          mul_le_of_le_one_left (abs_nonneg (F.label x g δ θ k ω - F.label x g' δ θ k ω)) (hψ ω).2]
      right_le := key fun ω => by
        have h₁ := sub_nonneg.2 (hψ ω).2
        linarith [mul_le_mul_of_nonneg_right
            (neg_abs_le (F.label x g δ θ k ω - F.label x g' δ θ k ω)) h₁,
          mul_le_of_le_one_right (abs_nonneg (F.label x g δ θ k ω - F.label x g' δ θ k ω))
            (sub_le_self 1 (hψ ω).1)] }

/-- **At the clique the bins add up to one.** -/
theorem EH_clique_mul_one_sub_sum_label_mem (hg : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') :
    σ.EH (fun ω => F.ties univ ω * (1 - ∑ k ∈ range M, F.label x g δ θ k ω)) ∈
      Set.Icc 0 (4 * (e / σ.s)) := by
  have hK := fun ω => (F.ties_mem_Icc univ ω).1
  have h₁ : ∀ ω, ∑ k ∈ range M, F.label x g δ θ k ω = ramp (σ.s / 4) (σ.s / 2) (F.w x g 1 ω) :=
    fun ω => hG.sum_softBin (F.w_mem_Icc hx 0 ω) (F.w_mem_Icc hx 1 ω)
  simp only [h₁]
  exact ⟨σ.EH_nonneg fun ω => mul_nonneg (hK ω) (sub_nonneg.2 (ramp_le_one _ _ _)),
    (σ.EH_mono fun ω => mul_le_mul_of_nonneg_left (one_sub_ramp_le hG.s_pos _) (hK ω)).trans
      (h.EH_clique_mul_abs_le hG hg hx hx')⟩

end TieFacts

end Setup.Fields

end Percolation.SiteRegister
