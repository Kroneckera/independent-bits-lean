/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanCalibration
public import Percolation.Undecidability.Pair.SiteStars.CleanReading

/-!
# Sharp realization on a base network

We compare three biased versions of the clean network. The resulting bounds control the tests,
the simultaneous readings and every event on the old vertices. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- `IsBias` and `L¹` distance bounds for `cleanStarBias`, `cleanStarBiasNoMon`,
`cleanStarBiasClean`, and `cleanStarBiasBase`. -/
private lemma cleanStar_bias_bounds [Fintype E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    {p₀ : E₀ → ℝ} (hp₀ : IsBias p₀) :
    let p' := cleanStarBias sd p₀ ε
    let pN := cleanStarBiasNoMon sd p₀ ε
    let pC := cleanStarBiasClean sd p₀
    let pB := cleanStarBiasBase (h := h) (lL := lL) (lR := lR) p₀
    IsBias p' ∧ IsBias pN ∧ IsBias pC ∧ IsBias pB ∧
    (∑ e, |p' e - pN e| ≤ (N : ℝ) * ε ^ 60) ∧
    (∑ e, |p' e - pC e| ≤ ε ^ 10 + (N : ℝ) * ε ^ 60) ∧
    (∑ e, |p' e - pB e| ≤ 4 * (N : ℝ) ^ 2 * r) := by
  classical
  dsimp only
  set p' := cleanStarBias sd p₀ ε
  set pN := cleanStarBiasNoMon sd p₀ ε
  set pC := cleanStarBiasClean sd p₀
  set pB := cleanStarBiasBase (h := h) (lL := lL) (lR := lR) p₀
  have hx : ∀ j, (sd.arm j).rateX ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨(sq_nonneg r).trans (hp.rates_mem j).1.1,
      ((hp.rates_mem j).1.2.trans hp.N_mul_r_le_eighth).trans (by norm_num)⟩
  have hy : ∀ j, (sd.arm j).rateY ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨(sq_nonneg r).trans (hp.rates_mem j).2.1,
      ((hp.rates_mem j).2.2.trans hp.N_mul_r_le_eighth).trans (by norm_num)⟩
  have he10 : ε ^ 10 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp.eps_pos.le _, pow_le_one₀ hp.eps_pos.le hp.eps_le_one⟩
  have he60 : ε ^ 60 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp.eps_pos.le _, pow_le_one₀ hp.eps_pos.le hp.eps_le_one⟩
  have hp' : IsBias p' := fun e => by
    rcases e with e₀ | s
    · exact hp₀ e₀
    · cases s <;> simp only [p', cleanStarBias] <;>
        first | exact hx _ | exact hy _ | exact he10 | exact he60
  have hpN : IsBias pN := fun e => by
    rcases e with e₀ | s
    · exact hp₀ e₀
    · cases s <;> simp only [pN, cleanStarBiasNoMon] <;>
        first | exact hx _ | exact hy _ | exact he10 | exact ⟨le_rfl, zero_le_one⟩
  have hpC : IsBias pC := fun e => by
    rcases e with e₀ | s
    · exact hp₀ e₀
    · cases s <;> simp only [pC, cleanStarBiasClean] <;>
        first | exact hx _ | exact hy _ | exact ⟨le_rfl, zero_le_one⟩
  have hpB : IsBias pB := fun e => by
    rcases e with e₀ | s
    · exact hp₀ e₀
    · exact ⟨le_rfl, zero_le_one⟩
  have hsum_sites : ∀ f : CleanStarSite h lL lR → ℝ,
      ∑ s : CleanStarSite h lL lR, f s =
        (∑ j : Fin h, f (.armM j)) + (∑ j : Fin h, f (.armH j)) +
        f .switch + f .monSwitch +
        (∑ j : Fin h, f (.monM j)) + (∑ j : Fin h, f (.monH j)) +
        (∑ a : Fin lL, f (.monL a)) + (∑ b : Fin lR, f (.monR b)) := fun f => by
    rw [← Equiv.sum_comp (cleanStarSiteEquiv h lL lR).symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, cleanStarSiteEquiv, Equiv.coe_fn_symm_mk]
    ring
  have hmon_cnt := hp.mon_count_le_N
  have hdiffN : ∑ e, |p' e - pN e| ≤ (N : ℝ) * ε ^ 60 := by
    rw [Fintype.sum_sum_type]
    have h0 : ∑ e₀ : E₀, |p' (.inl e₀) - pN (.inl e₀)| = 0 :=
      sum_eq_zero fun _ _ => by simp [p', pN, cleanStarBias, cleanStarBiasNoMon]
    rw [h0, zero_add, hsum_sites]
    simp only [p', pN, cleanStarBias, cleanStarBiasNoMon, sub_self, abs_zero, sum_const_zero,
      sub_zero, abs_of_nonneg he60.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : (0 : ℝ) + 0 + 0 + ε ^ 60 + (h : ℝ) * ε ^ 60 + (h : ℝ) * ε ^ 60 +
        (lL : ℝ) * ε ^ 60 + (lR : ℝ) * ε ^ 60 =
        ((2 * h + 1 + lL + lR : ℕ) : ℝ) * ε ^ 60 := by push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hmon_cnt he60.1
  have hdiffC : ∑ e, |p' e - pC e| ≤ ε ^ 10 + (N : ℝ) * ε ^ 60 := by
    rw [Fintype.sum_sum_type]
    have h0 : ∑ e₀ : E₀, |p' (.inl e₀) - pC (.inl e₀)| = 0 :=
      sum_eq_zero fun _ _ => by simp [p', pC, cleanStarBias, cleanStarBiasClean]
    rw [h0, zero_add, hsum_sites]
    simp only [p', pC, cleanStarBias, cleanStarBiasClean, sub_self, abs_zero, sum_const_zero,
      sub_zero, abs_of_nonneg he10.1, abs_of_nonneg he60.1, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have heq : (0 : ℝ) + 0 + ε ^ 10 + ε ^ 60 + (h : ℝ) * ε ^ 60 + (h : ℝ) * ε ^ 60 +
        (lL : ℝ) * ε ^ 60 + (lR : ℝ) * ε ^ 60 =
        ε ^ 10 + ((2 * h + 1 + lL + lR : ℕ) : ℝ) * ε ^ 60 := by push_cast; ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hmon_cnt he60.1]
  have hdiffB : ∑ e, |p' e - pB e| ≤ 4 * (N : ℝ) ^ 2 * r := by
    rw [Fintype.sum_sum_type]
    have h0 : ∑ e₀ : E₀, |p' (.inl e₀) - pB (.inl e₀)| = 0 :=
      sum_eq_zero fun _ _ => by simp [p', pB, cleanStarBias, cleanStarBiasBase]
    rw [h0, zero_add, hsum_sites]
    simp only [p', pB, cleanStarBias, cleanStarBiasBase, sub_zero,
      abs_of_nonneg (hx _).1, abs_of_nonneg (hy _).1, abs_of_nonneg he10.1,
      abs_of_nonneg he60.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hxS : ∑ j : Fin h, (sd.arm j).rateX ≤ (h : ℝ) * ((N : ℝ) * r) := by
      calc ∑ j : Fin h, (sd.arm j).rateX ≤ ∑ _j : Fin h, ((N : ℝ) * r) :=
            sum_le_sum fun j _ => (hp.rates_mem j).1.2
        _ = (h : ℝ) * ((N : ℝ) * r) := by simp
    have hyS : ∑ j : Fin h, (sd.arm j).rateY ≤ (h : ℝ) * ((N : ℝ) * r) := by
      calc ∑ j : Fin h, (sd.arm j).rateY ≤ ∑ _j : Fin h, ((N : ℝ) * r) :=
            sum_le_sum fun j _ => (hp.rates_mem j).2.2
        _ = (h : ℝ) * ((N : ℝ) * r) := by simp
    have h2h : 2 * (h : ℝ) ≤ N := by linarith only [hp.nine_h_le_N]
    have hNr : 0 ≤ (N : ℝ) * r := mul_nonneg (Nat.cast_nonneg N) hp.r_pos.le
    have hxy : 2 * (h : ℝ) * ((N : ℝ) * r) ≤ (N : ℝ) ^ 2 * r := by
      have := mul_le_mul_of_nonneg_right h2h hNr; linarith only [this]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
    have he10_le : ε ^ 10 ≤ (N : ℝ) ^ 2 * r := by
      have h1 : ε ^ 10 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 10 by norm_num)
      have h2 : ε ≤ r := hp.eps_le_r
      have h3 : r ≤ (N : ℝ) ^ 2 * r := le_mul_of_one_le_left hp.r_pos.le (one_le_pow₀ hN1)
      linarith only [h1, h2, h3]
    have hmon_le : ((2 * h + 1 + lL + lR : ℕ) : ℝ) * ε ^ 60 ≤ (N : ℝ) ^ 2 * r := by
      have h1 : ε ^ 60 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 60 by norm_num)
      have h2 : ε ≤ r := hp.eps_le_r
      have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
      calc ((2 * h + 1 + lL + lR : ℕ) : ℝ) * ε ^ 60
          ≤ (N : ℝ) * ε ^ 60 := mul_le_mul_of_nonneg_right hmon_cnt he60.1
        _ ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right hNsq hp.r_pos.le
    have hmon_eq : ε ^ 60 + (h : ℝ) * ε ^ 60 + (h : ℝ) * ε ^ 60 +
        (lL : ℝ) * ε ^ 60 + (lR : ℝ) * ε ^ 60 =
        ((2 * h + 1 + lL + lR : ℕ) : ℝ) * ε ^ 60 := by push_cast; ring
    have hN2r : 0 ≤ (N : ℝ) ^ 2 * r := by positivity [hp.r_pos]
    linarith only [hxS, hyS, hxy, he10_le, hmon_le, hmon_eq, hN2r]
  exact ⟨hp', hpN, hpC, hpB, hdiffN, hdiffC, hdiffB⟩

/-- Under `cleanStarBiasBase`, the base event law matches `(G₀, p₀)` exactly. -/
private lemma cleanStar_base_evt_eq [DecidableEq V₀] [Fintype E₀] [DecidableEq E₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ)
    (E_evt : Set (Setoid V₀)) :
    bernProb (cleanStarBiasBase (h := h) (lL := lL) (lR := lR) p₀)
      {ω | ((cleanStarNet hh sd G₀ f₀).conn ω).comap Sum.inl ∈ E_evt} =
    bernProb p₀ {ω₀ | G₀.conn ω₀ ∈ E_evt} := by
  classical
  set G' := cleanStarNet hh sd G₀ f₀
  set pB := cleanStarBiasBase (h := h) (lL := lL) (lR := lR) p₀
  rw [bernProb_def, bernProb_def]
  have hpB_eq : pB = Sum.elim p₀ (fun _ : CleanStarSite h lL lR => (0 : ℝ)) :=
    funext fun e => by cases e <;> rfl
  rw [bernExp_congr_of_pinned (p := pB)
    (f := {ω | (G'.conn ω).comap Sum.inl ∈ E_evt}.indicator 1)
    (g := fun ω => ({ω₀ | G₀.conn ω₀ ∈ E_evt}.indicator 1) (ω ∘ Sum.inl)) fun ω h0 _ => by
    have hconn : (G'.conn ω).comap Sum.inl = G₀.conn (ω ∘ Sum.inl) := by
      ext u v
      change G'.conn ω (.inl u) (.inl v) ↔ G₀.conn (ω ∘ Sum.inl) u v
      constructor
      · intro hc
        let R : Setoid (V₀ ⊕ StarSlot h lL lR) :=
          { r := fun a b => match a, b with
              | .inl x, .inl y => G₀.conn (ω ∘ Sum.inl) x y
              | .inr x, .inr y => x = y
              | _, _ => False
            iseqv := ⟨fun x => by cases x <;> simp,
              fun {x y} h => by
                cases x <;> cases y <;>
                  first | exact (G₀.conn _).symm' h | exact h.symm | exact h.elim,
              fun {x y z} h1 h2 => by
                cases x <;> cases y <;> cases z <;>
                  first | exact (G₀.conn _).trans' h1 h2 | exact h1.trans h2 |
                    exact h1.elim | exact h2.elim⟩ }
        have hle : G'.conn ω ≤ R := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
          rcases e with e₀ | s
          · simp only [G', cleanStarNet, mem_image] at ha hb
            obtain ⟨ua, hua, rfl⟩ := ha; obtain ⟨ub, hub, rfl⟩ := hb
            exact Network.conn_of_mem_members he hua hub
          · rw [h0 (.inr s) rfl] at he; exact absurd he Bool.false_ne_true
        exact hle hc
      · intro hc
        have hlift : G₀.conn (ω ∘ Sum.inl) ≤ (G'.conn ω).comap Sum.inl :=
          Setoid.eqvGen_le fun a b ⟨e₀, he₀, ha, hb⟩ =>
            Network.conn_of_mem_members (G := G') (ω := ω) (e := .inl e₀) he₀
              (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
        exact hlift hc
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hconn]]
  rw [hpB_eq]
  exact bernExp_comp_inl _ _ _

/-- Perturbation of the directional arm identity in a clean realization. -/
private lemma cleanStar_arm_eq1_perturb {x y u u0 H H0 a a0 M M0 δ t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (heq : (1 - x) * (u0 - H0) = x * (1 - y) * (a0 - M0))
    (du : |u - u0| ≤ δ) (dH : |H - H0| ≤ δ) (da : |a - a0| ≤ δ) (dM : |M - M0| ≤ δ)
    (h4 : 4 * δ ≤ t) (hδ : 0 ≤ δ) :
    |(1 - x) * (u - H) - x * (1 - y) * (a - M)| ≤ t := by
  have hxy0 : 0 ≤ x * (1 - y) := mul_nonneg hx0 (by linarith only [hy1])
  have hxy1 : x * (1 - y) ≤ 1 := by nlinarith only [hx0, hx1, hy0, hy1]
  have hu := abs_le.1 du; have hH := abs_le.1 dH
  have ha := abs_le.1 da; have hM := abs_le.1 dM
  exact abs_le.2
    ⟨by nlinarith only [heq, hu.1, hH.2, ha.2, hM.1, hx0, hx1, hxy0, hxy1, h4, hδ],
     by nlinarith only [heq, hu.2, hH.1, ha.1, hM.2, hx0, hx1, hxy0, hxy1, h4, hδ]⟩

/-- If `S : Set V₀` is a union of connected components of `G₀` disjoint from all star arm
endpoints `f₀ (sd.arm j).endpt`, then for any two non-star terminals `u, v : T` with
`f₀ u ∈ S` and `f₀ v ∈ S`, attaching `cleanStarNet` preserves `connProb` identically. -/
theorem cleanStarNet_connProb_eq_of_disjoint [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ)
    (ε : ℝ) (S : Set V₀)
    (hS_closed : ∀ e₀ : E₀, ∀ a ∈ G₀.members e₀, ∀ b ∈ G₀.members e₀, a ∈ S ↔ b ∈ S)
    (hS_disj : ∀ j : Fin h, f₀ (sd.arm j).endpt ∉ S)
    {u v : T} (hu_not : ∀ s, sd.loc s ≠ u) (hv_not : ∀ s, sd.loc s ≠ v)
    (huS : f₀ u ∈ S) (_hvS : f₀ v ∈ S) :
    connProb ((cleanStarNet hh sd G₀ f₀).termLaw (cleanStarEmb sd f₀) (cleanStarBias sd p₀ ε)) u v =
      connProb (G₀.termLaw f₀ p₀) u v := by
  classical
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set p' := cleanStarBias sd p₀ ε
  rw [connProb_termLaw, connProb_termLaw]
  dsimp only [f']
  rw [cleanStarEmb_of_notMem_range sd f₀ hu_not, cleanStarEmb_of_notMem_range sd f₀ hv_not,
    bernProb_def, bernProb_def]
  have hconn : ∀ ω : E₀ ⊕ CleanStarSite h lL lR → Bool,
      G'.conn ω (.inl (f₀ u)) (.inl (f₀ v)) ↔ G₀.conn (ω ∘ Sum.inl) (f₀ u) (f₀ v) := fun ω => by
    constructor
    · intro hc
      let R : Setoid (V₀ ⊕ StarSlot h lL lR) :=
        { r := fun a b => match a, b with
            | .inl x, .inl y => (x ∈ S ∧ y ∈ S ∧ G₀.conn (ω ∘ Sum.inl) x y) ∨ (x ∉ S ∧ y ∉ S)
            | .inl x, .inr _ => x ∉ S
            | .inr _, .inl y => y ∉ S
            | .inr _, .inr _ => True
          iseqv :=
            { refl := fun a => by
                cases a with
                | inl x =>
                  by_cases hx : x ∈ S
                  · exact .inl ⟨hx, hx, Setoid.refl' _ _⟩
                  · exact .inr ⟨hx, hx⟩
                | inr _ => trivial
              symm := fun {a b} h => by
                cases a <;> cases b
                · rcases h with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩
                  · exact .inl ⟨hy, hx, Setoid.symm' _ hxy⟩
                  · exact .inr ⟨hy, hx⟩
                · exact h
                · exact h
                · exact h
              trans := fun {a b c} h1 h2 => by
                cases a <;> cases b <;> cases c
                · rcases h1 with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩ <;>
                  rcases h2 with ⟨hy', hz, hyz⟩ | ⟨hy', hz⟩
                  · exact .inl ⟨hx, hz, Setoid.trans' _ hxy hyz⟩
                  · exact absurd hy hy'
                  · exact absurd hy' hy
                  · exact .inr ⟨hx, hz⟩
                · rcases h1 with ⟨_, hy, _⟩ | ⟨hx, _⟩
                  · exact absurd hy h2
                  · exact hx
                · exact .inr ⟨h1, h2⟩
                · exact h1
                · rcases h2 with ⟨hy, _, _⟩ | ⟨_, hz⟩
                  · exact absurd hy h1
                  · exact hz
                · trivial
                · exact h2
                · trivial } }
      have hle : G'.conn ω ≤ R := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
        rcases e with e₀ | s
        · simp only [G', cleanStarNet, mem_image] at ha hb
          obtain ⟨xa, hxa, rfl⟩ := ha; obtain ⟨xb, hxb, rfl⟩ := hb
          by_cases hxaS : xa ∈ S
          · exact .inl ⟨hxaS, (hS_closed e₀ xa hxa xb hxb).1 hxaS,
              Network.conn_of_mem_members he hxa hxb⟩
          · exact .inr ⟨hxaS, mt (hS_closed e₀ xa hxa xb hxb).2 hxaS⟩
        · have hnotS : ∀ x : V₀, (Sum.inl x : V₀ ⊕ StarSlot h lL lR) ∈ G'.members (.inr s) →
              x ∉ S := fun x hx => by
            change Sum.inl x ∈ cleanStarMembers hh sd f₀ s at hx
            rw [inl_mem_cleanStarMembers_iff] at hx
            cases s with
            | armH j => rw [hx]; exact hS_disj j
            | _ => exact hx.elim
          cases a <;> cases b
          · exact .inr ⟨hnotS _ ha, hnotS _ hb⟩
          · exact hnotS _ ha
          · exact hnotS _ hb
          · trivial
      have hR := hle hc
      rcases hR with ⟨_, _, hxy⟩ | ⟨hnu, _⟩
      · exact hxy
      · exact absurd huS hnu
    · intro hc
      have hlift : G₀.conn (ω ∘ Sum.inl) ≤ (G'.conn ω).comap Sum.inl :=
        Setoid.eqvGen_le fun a b ⟨e₀, he₀, ha, hb⟩ =>
          Network.conn_of_mem_members (G := G') (ω := ω) (e := .inl e₀) he₀
            (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
      exact hlift hc
  have hfun : {ω : E₀ ⊕ CleanStarSite h lL lR → Bool |
    G'.conn ω (.inl (f₀ u)) (.inl (f₀ v))}.indicator
        (1 : (E₀ ⊕ CleanStarSite h lL lR → Bool) → ℝ) =
      fun ω => ({ω₀ : E₀ → Bool | G₀.conn ω₀ (f₀ u) (f₀ v)}.indicator
        (1 : (E₀ → Bool) → ℝ)) (ω ∘ Sum.inl) :=
    funext fun ω => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hconn ω]
  rw [hfun]
  have hp'_eq : p' = Sum.elim p₀ (fun s : CleanStarSite h lL lR => p' (.inr s)) :=
    funext fun e => by cases e <;> rfl
  rw [hp'_eq]
  exact bernExp_comp_inl _ _ _

private lemma alternating_shift_le {a b c d a' b' c' d' δ : ℝ} (ha : |a - a'| ≤ δ)
    (hb : |b - b'| ≤ δ) (hc : |c - c'| ≤ δ) (hd : |d - d'| ≤ δ) :
    |(a - b - c + d) - (a' - b' - c' + d')| ≤ 4 * δ := by
  rw [abs_le] at *
  exact ⟨by linear_combination ha.1 + hb.2 + hc.2 + hd.1,
    by linear_combination ha.2 + hb.1 + hc.1 + hd.2⟩

private lemma reading_shift_le [Finite T] (sd : StarData h lL lR T)
    {r ε : ℝ} (hp : sd.StarParams N r ε) {μ ν : Setoid T → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hshift : ∀ u v, |connProb μ u v - connProb ν u v| ≤ δ) (a : Fin lL) (b : Fin lR) :
    |sd.starReading μ a b - sd.starReading ν a b| ≤ 8 * δ := by
  have hd := hp.denom_ge_half a b
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hd
  unfold StarData.starReading
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos]
  refine (alternating_shift_le (hshift _ _) (hshift _ _) (hshift _ _) (hshift _ _)).trans ?_
  exact (show 4 * δ = 8 * δ * (1 / 2) by ring).le.trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Clean realization with sharp errors: exact `0` monitor residuals, `4 N ε^60` calibration
residuals, `4 (ε^10 + N ε^60)` arm/tag residuals, and `8 (ε^10 + N ε^60)` reading error. -/
theorem cleanStars_realize_sharp [Finite T] [DecidableEq T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) {p₀ : E₀ → ℝ} (hp₀ : IsBias p₀) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let p' := cleanStarBias sd p₀ ε
    IsBias p' ∧
    sd.StarPairTestsAt hp.h_pos (G'.termLaw f' p') ε 0
      (4 * ((N : ℝ) * ε ^ 60)) (4 * (ε ^ 10 + (N : ℝ) * ε ^ 60)) ∧
    (∀ a : Fin lL, ∀ b : Fin lR,
      |sd.starReading (G'.termLaw f' p') a b -
        bernExp p₀ (fun ω₀ => sd.starNoConnProb
          ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b)| ≤
        8 * (ε ^ 10 + (N : ℝ) * ε ^ 60)) ∧
    (∀ E_evt : Set (Setoid V₀),
      |bernProb p' {ω | (G'.conn ω).comap Sum.inl ∈ E_evt} -
        bernProb p₀ {ω₀ | G₀.conn ω₀ ∈ E_evt}| ≤ 4 * (N : ℝ) ^ 2 * r) := by
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set p' := cleanStarBias sd p₀ ε
  set pN := cleanStarBiasNoMon sd p₀ ε
  set pC := cleanStarBiasClean sd p₀
  set pB := cleanStarBiasBase (h := h) (lL := lL) (lR := lR) p₀
  obtain ⟨hp', hpN, hpC, hpB, hdiffN, hdiffC, hdiffB⟩ := cleanStar_bias_bounds sd hp hp₀
  have hP_noMon : ∀ x y : T,
      |connProb (G'.termLaw f' p') x y - connProb (G'.termLaw f' pN) x y| ≤ (N : ℝ) * ε ^ 60 :=
    fun x y => by
      rw [connProb_termLaw, connProb_termLaw]
      exact (abs_bernProb_sub_bernProb_le hp' hpN _).trans hdiffN
  have hP_clean : ∀ x y : T,
      |connProb (G'.termLaw f' p') x y - connProb (G'.termLaw f' pC) x y| ≤
        ε ^ 10 + (N : ℝ) * ε ^ 60 := fun x y => by
    rw [connProb_termLaw, connProb_termLaw]
    exact (abs_bernProb_sub_bernProb_le hp' hpC _).trans hdiffC
  have hClean_nn : 0 ≤ ε ^ 10 + (N : ℝ) * ε ^ 60 := by positivity [hp.eps_pos]
  have hNoMon_nn : 0 ≤ (N : ℝ) * ε ^ 60 := by positivity [hp.eps_pos]
  obtain ⟨hmon_h, hmon_sw, hmon_L, hmon_R⟩ := cleanStar_monitors_zero sd hp G₀ f₀ p₀
  have hnoMon_cal := cleanStar_noMon_cal sd hp G₀ f₀ p₀
  have hnoMon_alt := cleanStar_noMon_alt sd hp G₀ f₀ p₀
  obtain ⟨htagL, htagR⟩ := cleanStar_clean_tag_hits sd hp G₀ f₀ p₀
  obtain ⟨hfullL, hfullR⟩ := cleanStar_clean_full_tags sd hp G₀ f₀ p₀
  refine ⟨hp', ⟨hmon_h, hmon_sw, hmon_L, hmon_R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨e1, e2, e3, e4, e5⟩ := hnoMon_cal i
    exact ⟨by rw [← e1]; exact (hP_noMon _ _).trans (by linarith only [hNoMon_nn]),
      by rw [← e2]; exact (hP_noMon _ _).trans (by linarith only [hNoMon_nn]),
      by rw [← e3]; exact (hP_noMon _ _).trans (by linarith only [hNoMon_nn]),
      by rw [← e4]; exact (hP_noMon _ _).trans (by linarith only [hNoMon_nn]),
      by rw [← e5]; exact (hP_noMon _ _).trans (by linarith only [hNoMon_nn])⟩
  · intro i j hij
    rw [← hnoMon_alt i j hij]
    exact alternating_shift_le (hP_noMon _ _) (hP_noMon _ _) (hP_noMon _ _) (hP_noMon _ _)
  · intro j
    obtain ⟨e1, e2, e3, e4⟩ := cleanStar_clean_arm_rates sd hp G₀ f₀ p₀ j
    refine ⟨by rw [← e1]; exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      by rw [← e2]; exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      by rw [← e3]; exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      by rw [← e4]; exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      fun v hv => ?_⟩
    obtain ⟨hL1, hR1⟩ := cleanStar_clean_arm_eq1 sd hp G₀ f₀ p₀ j hv
    have hx := (hp.rates_mem j).1; have hy := (hp.rates_mem j).2
    have hx0 : 0 ≤ (sd.arm j).rateX := (sq_nonneg r).trans hx.1
    have hx1 : (sd.arm j).rateX ≤ 1 := (hx.2.trans hp.N_mul_r_le_eighth).trans (by norm_num)
    have hy0 : 0 ≤ (sd.arm j).rateY := (sq_nonneg r).trans hy.1
    have hy1 : (sd.arm j).rateY ≤ 1 := (hy.2.trans hp.N_mul_r_le_eighth).trans (by norm_num)
    exact ⟨cleanStar_arm_eq1_perturb hx0 hx1 hy0 hy1 hL1
        (hP_clean (sd.u j) v) (hP_clean (sd.BH j) v) (hP_clean (sd.armRoot j) v)
        (hP_clean (sd.BM j) v) le_rfl hClean_nn,
      cleanStar_arm_eq1_perturb hy0 hy1 hx0 hx1 hR1
        (hP_clean (sd.u j) v) (hP_clean (sd.BM j) v) (hP_clean (sd.arm j).endpt v)
        (hP_clean (sd.BH j) v) le_rfl hClean_nn⟩
  · intro a
    exact ⟨by
        rw [← (htagL a).1]
        exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      fun j hj => by
        rw [← (htagL a).2 j hj]
        exact (hP_clean _ _).trans (by linarith only [hClean_nn])⟩
  · intro b
    exact ⟨by
        rw [← (htagR b).1]
        exact (hP_clean _ _).trans (by linarith only [hClean_nn]),
      fun j hj => by
        rw [← (htagR b).2 j hj]
        exact (hP_clean _ _).trans (by linarith only [hClean_nn])⟩
  · intro v hv hvc
    have d1 := abs_le.1 (hP_clean sd.c v)
    have d2 := abs_le.1 (hP_clean (sd.tagL sd.fullL) v)
    have he := hfullL v hv hvc
    exact abs_le.2 ⟨by linarith only [d1.1, d2.2, he, hClean_nn],
      by linarith only [d1.2, d2.1, he, hClean_nn]⟩
  · intro v hv hvd
    have d1 := abs_le.1 (hP_clean sd.d v)
    have d2 := abs_le.1 (hP_clean (sd.tagR sd.fullR) v)
    have he := hfullR v hv hvd
    exact abs_le.2 ⟨by linarith only [d1.1, d2.2, he, hClean_nn],
      by linarith only [d1.2, d2.1, he, hClean_nn]⟩
  · intro a b
    rw [← cleanStar_clean_reading sd hp G₀ f₀ p₀ a b]
    exact reading_shift_le sd hp hClean_nn hP_clean a b
  · intro E_evt
    rw [← cleanStar_base_evt_eq hp.h_pos sd G₀ f₀ p₀ E_evt]
    exact (abs_bernProb_sub_bernProb_le hp' hpB _).trans hdiffB

end Percolation.SiteStars
