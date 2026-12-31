/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.Sums
public import Percolation.Law.Separation
public import Percolation.Undecidability.Site.Classes.Labels
public import Percolation.Undecidability.Site.Classes.Rounding
public import Percolation.Undecidability.Site.Fields.Average

/-!
# Soundness of the register of 156 ports

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`exists_nat_of_isRegisterLaw`: a law in the closure of the laws of increasing readings that
satisfies the conditions `IsRegisterLaw` with the parameters `s` and `t < 1 / 2 ^ 156` has `1 / s`
within `8 * 10 ^ 7 t ^ (1 / 1024) s ^ (-4096)` of a positive integer.

The law is approximated by the law of an increasing reading of independent bits of full support
(`exists_setup`). On its fields the clique of the four groups has the mass `s ^ 155`, up to a small
error; it is split into classes by the bins of the labels, and the relations of
`Percolation.Undecidability.Site.Classes.Relations` show that every class has the mass `s ^ 156` or
no mass (`TieFacts.exists_class_masses`). So the number of classes with mass is close to `1 / s`
(`TieFacts.exists_nat_abs_inv_sub_le`). All errors are explicit: `Fields.tieFacts` gives the
estimates on the fields up to `370 t ^ (1 / 16)`, and the distance to the integer is at most
`8 * 10 ^ 7 t ^ (1 / 48) s ^ (-314)`.
-/

@[expose] public section

open PosetLaws.Tools (doubleReports)
open BernoulliCube Finset
open PosetLaws.Laws (readingLaw exists_reading_near tvDist)
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation.SiteRegister

/-! ### The classes -/

namespace Setup.Fields

variable {σ : Setup} {F : σ.Fields} {e q : ℝ}

namespace TieFacts

variable (h : F.TieFacts e) (hq : 0 < q) (he : e ≤ q ^ 3) (hqs : q ≤ σ.s / 24)
include h hq he hqs

/-- **The classes of the clique**: at most `32 / s` numbers, each of them close to `0` or to
`s ^ 156`, that add up to `s ^ 155`. -/
theorem exists_class_masses :
    ∃ (M : ℕ) (c : ℕ → ℝ), (M : ℝ) ≤ 32 / σ.s ∧ (∀ k < M, 0 ≤ c k) ∧
      (∀ k < M, c k * |c k - σ.s ^ 156| ≤ 5 * (25000 * (q / σ.s))) ∧
      |∑ k ∈ range M, c k - σ.s ^ 155| ≤ 900 * (q / σ.s ^ 2) := by
  have hs := σ.s_pos
  have hs1 := σ.s_le
  have hK := F.ties_mem_Icc univ
  obtain ⟨δ, N, M, hδ, hN, hN', hM, hG, hfuzz⟩ := exists_isGrid hs hs1 hq hqs
  -- the port `(0, 0, 0)` with the opponents `1` and `3`
  obtain ⟨x, hx, hx'⟩ : ∃ x : Port, Opponent x 1 ∧ Opponent x 3 := ⟨(0, 0, 0), by decide, by decide⟩
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  -- a shift of the bins at which the walls carry little mass of the clique
  obtain ⟨j, hj, hζ⟩ : ∃ j ∈ range N, σ.EH (fun ω => F.ties univ ω *
      rankFuzz σ.s δ (j * δ) M (F.w x 1 0 ω) (F.w x 1 1 ω)) ≤ (N : ℝ)⁻¹ := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hN.ne') ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'),
      ← σ.EH_finset_sum]
    refine EH_le_of_le h.t_le fun ω => ?_
    rw [← mul_sum]
    exact (mul_le_of_le_one_right (hK ω).1 (hfuzz _ _)).trans (hK ω).2
  have hGr := hG j (mem_range.1 hj)
  have hζ' := hζ.trans hN'
  have hc := fun k (hk : k < M) => h.isClass_label hGr h13 hx hx' hk
  refine ⟨M, fun k => σ.EH fun ω => F.label x 1 δ (j * δ) k ω * F.label x 3 δ (j * δ) k ω *
    F.ties univ ω, hM, fun k hk => σ.EH_nonneg fun ω => mul_nonneg ((hc k hk).mul_mem_Icc ω).1
      (hK ω).1, fun k hk => (hc k hk).mass_mul_abs_sub_le (R := 0) (S := 2) h (by decide)
        (relation_error_le hs hs1 hq hqs he hδ hζ'), ?_⟩
  -- the bins of the group `1` exhaust the clique, where the two labels agree
  have h₁ := h.EH_clique_mul_one_sub_sum_label_mem hGr h13 hx hx'
  have h₂ := sum_nonneg fun k (hk : k ∈ range M) => (hc k (mem_range.1 hk)).left_nonneg
  have h₃ := sum_le_card_nsmul _ _ _ fun k hk => (hc k (mem_range.1 hk)).left_le
  have hν := (hc 0 hGr.pos).left_nonneg.trans (hc 0 hGr.pos).left_le
  have h₄ := mul_le_mul_of_nonneg_right hM hν
  have h₅ := sum_error_le hs hs1 hq hqs he hδ hζ'
  have h₆ := abs_le.1 h.abs_EH_clique_sub_le
  have e₁ : σ.EH (F.ties univ) - ∑ k ∈ range M, σ.EH (fun ω => F.label x 1 δ (j * δ) k ω *
      F.label x 3 δ (j * δ) k ω * F.ties univ ω) =
      σ.EH (fun ω => F.ties univ ω * (1 - ∑ k ∈ range M, F.label x 1 δ (j * δ) k ω)) +
        ∑ k ∈ range M, σ.EH (fun ω => F.ties univ ω *
          (F.label x 1 δ (j * δ) k ω * (1 - F.label x 3 δ (j * δ) k ω))) := by
    rw [← σ.EH_finset_sum, ← σ.EH_finset_sum, ← σ.EH_sub, ← σ.EH_add]
    refine σ.EH_congr fun ω => ?_
    rw [← mul_sum, ← sum_mul]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    ring
  rw [card_range, nsmul_eq_mul] at h₃
  have h₇ := div_nonneg h.nonneg hs.le
  beta_reduce
  exact abs_le.2 ⟨by linarith [h₁.2], by linarith [h₁.1]⟩

/-- The parameter of a setup is close to the reciprocal of a natural number. -/
theorem exists_nat_abs_inv_sub_le : ∃ N : ℕ, |σ.s⁻¹ - N| ≤ 10 ^ 7 * (q * σ.s⁻¹ ^ 314) := by
  obtain ⟨M, c, hM, hc, hη, hsum⟩ := h.exists_class_masses hq he hqs
  rw [show σ.s ^ 155 = σ.s ^ 156 / σ.s by rw [eq_div_iff σ.s_pos.ne', ← pow_succ]] at hsum
  obtain ⟨N, hN⟩ := SiteRegister.exists_nat_abs_inv_sub_le (pow_pos σ.s_pos 156) hc hη hsum
  exact ⟨N, hN.trans (rounding_error_le σ.s_pos σ.s_le hq.le hM)⟩

end TieFacts

/-- **The estimates on the fields** for small `t`, with an explicit error. -/
theorem tieFacts (F : σ.Fields) (ht : σ.t ≤ 1 / 10 ^ 16) :
    F.TieFacts (370 * σ.t ^ ((1 : ℝ) / 16)) := by
  have ht0 := σ.t_pos
  set r := σ.t ^ ((1 : ℝ) / 16) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg ht0.le _
  have hrt : r ^ 16 = σ.t := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hr1 : r ≤ 1 / 10 := le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (by norm_num)
    (hrt.trans_le (ht.trans_eq (by norm_num)))
  have hsqrt : √σ.t = r ^ 8 := by
    rw [← hrt, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hr0 8)]
  have h₁ := F.facts (ht.trans (by norm_num))
  have h200 : σ.t ^ 200 ≤ r ^ 8 := by
    rw [← hrt, ← pow_mul]
    exact pow_le_pow_of_le_one hr0 (by linarith) (by norm_num)
  have h8 := pow_nonneg hr0 8
  have h4 : r ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
  rw [hsqrt] at h₁
  have h₂ := Facts.averageFacts (r := (10 * r) ^ 4 / 60) (ht.trans (by norm_num)) (by positivity)
    (by linarith) (h₁.mono (by linarith)) (by linarith)
  rw [mul_div_cancel₀ _ (by norm_num)] at h₂
  exact (show 37 * (10 * r) = 370 * r by ring) ▸ h₂.tieFacts (by positivity) (by linarith)

end Setup.Fields

/-! ### From the closure to a setup -/

/-- The conditions of the register pass to a law that is close on all events, with larger
errors. -/
theorem IsRegisterLaw.of_abs_lawProb_sub_le {μ μ' : Setoid RegTerminal → ℝ}
    {s t τ τ' η η' κ : ℝ} (h : IsRegisterLaw μ s t τ η) (ht : 0 < t) (ht1 : t ≤ 1)
    (hκ : ∀ E, |lawProb μ E - lawProb μ' E| ≤ κ) (hτ : τ + κ ≤ τ')
    (hη : 10 * κ ≤ (η' - η) * t ^ 156) : IsRegisterLaw μ' s t τ' η' := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ ∅)
  have hκ' : ∀ E, |lawProb μ' E - lawProb μ E| ≤ κ := fun E => by
    rw [abs_sub_comm]
    exact hκ E
  have hηη' : 0 ≤ η' - η := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num) hκ0).trans hη) (pow_pos ht 156)
  have hpow : ∀ k ≤ 156, 10 * κ + η * t ^ k ≤ η' * t ^ k := fun k hk => by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hk) hηη']
  have habs : ∀ {E : Set (Setoid RegTerminal)} {c b : ℝ}, |lawProb μ E - c| ≤ b →
      |lawProb μ' E - c| ≤ κ + b := fun {E c b} hE =>
    (abs_sub_le _ (lawProb μ E) _).trans (add_le_add (hκ' E) hE)
  have hrel : ∀ {E : Set (Setoid RegTerminal)} {c : ℝ} {k : ℕ}, k ≤ 156 →
      |lawProb μ E - c| ≤ η * t ^ k → |lawProb μ' E - c| ≤ η' * t ^ k :=
    fun {E c k} hk hE => (habs hE).trans (by linarith [hpow k hk])
  exact
    { guard_one := fun x => (habs (h.guard_one x)).trans (by linarith)
      guard_two := fun x y hxy => (habs (h.guard_two x y hxy)).trans (by linarith)
      insensitive := fun J hJ y hy => by
        have h₁ := abs_le.1 (h.insensitive J hJ y hy)
        have h₂ := abs_le.1 (hκ' (activePattern J.active ∩ J.event))
        have h₃ := abs_le.1 (hκ' (activePattern (insert y J.active) ∩ J.event))
        have h₄ := sub_nonneg.2 ht1
        refine abs_le.2 ⟨?_, ?_⟩
        · linarith [mul_le_mul_of_nonneg_left h₂.1 ht.le, mul_le_mul_of_nonneg_left h₃.2 h₄]
        · linarith [mul_le_mul_of_nonneg_left h₂.2 ht.le, mul_le_mul_of_nonneg_left h₃.1 h₄]
      one_group := fun g => hrel (by norm_num) (h.one_group g)
      one_of_two := fun g g' hg => hrel (by norm_num) (h.one_of_two g g' hg)
      two_display := fun g g' hg => hrel (by norm_num) (h.two_display g g' hg)
      two_groups := fun g g' hg a => hrel (by norm_num) (h.two_groups g g' hg a)
      three_groups := fun g hg o ho => hrel (by norm_num) (h.three_groups g hg o ho)
      four_groups := hrel le_rfl h.four_groups
      port_one := fun x g hx a => hrel (by norm_num) (h.port_one x g hx a)
      port_two := fun x g g' hg hx hx' o ho => hrel (by norm_num) (h.port_two x g g' hg hx hx' o ho)
      double := fun x g g' hg hx hx' => by
        refine ((abs_sub_le _ _ _).trans (add_le_add (PosetLaws.Tools.abs_list_sum_map_sub_le
          doubleReports _ _ (fun _ => κ) fun q _ => hκ' _) (h.double x g g' hg hx hx'))).trans ?_
        refine le_trans (le_of_eq ?_) (hpow 80 (by norm_num))
        simp [doubleReports]
        ring }

/-- A law in the closure of the laws of increasing readings that satisfies the conditions of the
register gives a setup with the same parameters. -/
theorem exists_setup {ν : Setoid RegTerminal → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Setoid RegTerminal))) {s t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (h : IsRegisterLaw ν s t (t ^ precision) √t) :
    ∃ σ : Setup, σ.s = s ∧ σ.t = t := by
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ t ^ precision ∧ κ ≤ √t * t ^ 156 / 10 :=
    ⟨min (t ^ precision) (√t * t ^ 156 / 10), lt_min (pow_pos ht _) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  have hcard : (0 : ℝ) < Fintype.card (Setoid RegTerminal) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨n, p, f, hp, hf, hnear⟩ := exists_reading_near hν (div_pos hκ hcard)
  have hprob : ∀ E, |lawProb ν E - lawProb (readingLaw p f) E| ≤ κ := fun E => by
    refine (abs_lawProb_sub_le_two_mul_tvDist _ _ E).trans ?_
    rw [tvDist, mul_div_cancel₀ _ two_ne_zero]
    refine (sum_le_card_nsmul _ _ _ fun π _ => (hnear π).le).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, mul_div_cancel₀ _ hcard.ne']
  exact ⟨⟨s, t, n, p, f, hs, hs1, ht, hp, hf, h.of_abs_lawProb_sub_le ht ht1 hprob
    (by linarith) (by linarith)⟩, rfl, rfl⟩

/-- **Soundness of the register**, with explicit constants: for `t < 1 / 2 ^ 156` the distance of
`1 / s` to a positive integer is at most `8 * 10 ^ 7 t ^ (1 / 1024) s ^ (-4096)`. -/
theorem exists_nat_of_isRegisterLaw {ν : Setoid RegTerminal → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Setoid RegTerminal))) {s t : ℝ} (ht : 0 < t)
    (htt : t < 1 / 2 ^ 156) (hs : 0 < s) (hs1 : s ≤ 1)
    (h : IsRegisterLaw ν s t (t ^ precision) (√t)) :
    ∃ k : ℕ, 0 < k ∧ |s⁻¹ - k| ≤ 8 * 10 ^ 7 * t ^ ((1 : ℝ) / 1024) * s⁻¹ ^ 4096 := by
  have ht1 : t ≤ 1 := htt.le.trans (by norm_num)
  obtain ⟨σ, rfl, rfl⟩ := exists_setup hν ht ht1 hs hs1 h
  obtain ⟨F⟩ := σ.exists_fields ((le_div_iff₀' (by positivity)).1 htt.le)
  have hq : 0 < 8 * σ.t ^ ((1 : ℝ) / 48) := by positivity
  have hq3 : (σ.t ^ ((1 : ℝ) / 48)) ^ 3 = σ.t ^ ((1 : ℝ) / 16) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  obtain ⟨k, hk, hkb⟩ := exists_pos_nat_of_exists_nat hs hs1 hq
    ((F.tieFacts (htt.le.trans (by norm_num))).exists_nat_abs_inv_sub_le hq (by
      rw [mul_pow, hq3]
      gcongr
      norm_num))
  refine ⟨k, hk, hkb.trans ?_⟩
  have h₁ : σ.t ^ ((1 : ℝ) / 48) ≤ σ.t ^ ((1 : ℝ) / 1024) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h₂ : σ.s⁻¹ ^ 314 ≤ σ.s⁻¹ ^ 4096 := pow_le_pow_right₀ ((one_le_inv₀ hs).2 hs1) (by norm_num)
  calc 10 ^ 7 * (8 * σ.t ^ ((1 : ℝ) / 48) * σ.s⁻¹ ^ 314)
      = 8 * 10 ^ 7 * σ.t ^ ((1 : ℝ) / 48) * σ.s⁻¹ ^ 314 := by ring
    _ ≤ 8 * 10 ^ 7 * σ.t ^ ((1 : ℝ) / 1024) * σ.s⁻¹ ^ 4096 := by gcongr

end Percolation.SiteRegister
