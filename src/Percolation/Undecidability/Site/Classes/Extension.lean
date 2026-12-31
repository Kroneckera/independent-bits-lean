/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Classes.Cliques
public import Percolation.Undecidability.Site.Ties.Variance

/-!
# Extending a function of three groups to the clique

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

For a function `f` with values in `[0, 1]` that is read on the groups other than `i`, the mean of
`f` on the clique of all four groups is `s ^ 39` times its mean on the ties of the three other
groups (`TieFacts.abs_EH_clique_mul_sub_le`): the `39` ports of `i` join the clique independently,
each with the chance `s`.

One port `x` reports equality to an opponent `g` with the chance `s` against every function `V` that
does not feel the guard of `x` and is carried by the tie of the two opponents
(`TieFacts.abs_EH_mul_b_sub_le`): the report is replaced by its average, which is close to `s` where
the opponents are tied. The ports of `i` are added one at a time. At the clique all of them report
equality, which gives the upper bound; since the total masses of the clique and of three tied groups
agree, the upper bound for `1 - f` is the lower bound for `f`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister

/-- Every port has an opponent different from any given group. -/
theorem exists_opponent_ne (x : Port) (g : Fin 4) : ∃ g', g ≠ g' ∧ Opponent x g' := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_opponents x
  by_cases h : g = a
  · exact ⟨b, h ▸ hab, hb⟩
  · exact ⟨a, h, ha⟩

namespace Setup.Fields.TieFacts

variable {σ : Setup} {F : σ.Fields} {e M : ℝ} (h : F.TieFacts e) {f V : (Fin σ.n → Bool) → ℝ}
include h

/-- **One port**: against a function that is carried by the tie of the two opponents of `x`, the
port `x` reports equality with the chance `s`. -/
theorem abs_EH_mul_b_sub_le {x : Port} {g g' : Fin 4} (hg : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') (hV : σ.IsLipTest (univ.erase x) (σ.t ^ 380) M V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVm : ∀ ω, V ω ≤ F.m g g' 1 ω) :
    |σ.EH (fun ω => V ω * F.b x g 1 ω) - σ.s * σ.EH V| ≤ (M + 2) * e := by
  have h₁ := h.b_sub_w x g 1 hx M V hV
  have h₂ : |σ.EH fun ω => V ω * (F.w x g 1 ω - σ.s)| ≤ e := by
    refine ((abs_EH_le _).trans (σ.EH_mono fun ω => ?_)).trans (h.tie_chance x g g' hg hx hx')
    rw [abs_mul, abs_of_nonneg (hV0 ω)]
    exact mul_le_mul_of_nonneg_right (hVm ω) (abs_nonneg _)
  have e₁ : σ.EH (fun ω => V ω * F.b x g 1 ω) - σ.s * σ.EH V =
      σ.EH (fun ω => (F.b x g 1 ω - F.w x g 1 ω) * V ω) +
        σ.EH (fun ω => V ω * (F.w x g 1 ω - σ.s)) := by
    rw [← EH_const_mul, ← EH_sub, ← EH_add]
    exact σ.EH_congr fun ω => by ring
  rw [e₁]
  linarith [abs_add_le (σ.EH fun ω => (F.b x g 1 ω - F.w x g 1 ω) * V ω)
    (σ.EH fun ω => V ω * (F.w x g 1 ω - σ.s))]

/-- **The ports of a group report equality independently**, against functions that are read on the
other groups and carried by their ties. -/
theorem abs_EH_mul_prod_b_sub_le {i : Fin 4} {P : Port → Fin 4} (hP : ∀ x, Opponent x (P x))
    (hV : σ.IsLipTest (groupPorts {i}ᶜ) (σ.t ^ 380) M V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVt : ∀ ω, V ω ≤ F.ties {i}ᶜ ω) {S : Finset Port} (hS : S ⊆ groupPorts {i}) :
    |σ.EH (fun ω => V ω * ∏ x ∈ S, F.b x (P x) 1 ω) - σ.s ^ S.card * σ.EH V| ≤
      S.card * ((M + 78) * e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hxS ih =>
    obtain ⟨hxi, hS⟩ := insert_subset_iff.1 hS
    have hi : ∀ {y}, y ∈ groupPorts {i} → y.1 = i := fun hy => by simpa using hy
    have hPi : ∀ {y}, y ∈ groupPorts {i} → ∀ {g}, Opponent y g → i ≠ g := fun hy _ hg =>
      hi hy ▸ hg.1.symm
    obtain ⟨g', hg', hx'⟩ := exists_opponent_ne x (P x)
    have hb : ∀ y ∈ S, σ.IsLipTest (univ.erase x) (σ.t ^ 380) 2 (F.b y (P y) 1) := fun y hy =>
      (F.isLipTest_b (hP y) (insert_subset (mem_erase.2 ⟨ne_of_mem_of_not_mem hy hxS, mem_univ _⟩)
        (groupPorts_subset_erase (by simpa [hi hxi] using hPi (hS hy) (hP y)))) 1).mono Subset.rfl
          (t_pow_anti h.t_le (by norm_num)) le_rfl
    have hprod := LipschitzOver.finset_prod (σ.convex_setOf_isTest (univ.erase x) (σ.t ^ 380))
      (σ.nonempty_setOf_isTest _ (pow_nonneg σ.t_pos.le _)) (M := fun _ => 2) hb
    have hV' := (hV.mono (groupPorts_subset_erase (by simp [hi hxi])) le_rfl le_rfl).mul hprod
    have hp : ∀ ω, ∏ y ∈ S, F.b y (P y) 1 ω ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
      ⟨prod_nonneg fun y _ => (F.b_mem_Icc (hP y) 1 ω).1,
        prod_le_one₀ (fun y _ => (F.b_mem_Icc (hP y) 1 ω).1) fun y _ => (F.b_mem_Icc (hP y) 1 ω).2⟩
    have h₁ := h.abs_EH_mul_b_sub_le hg' (hP x) hx' hV' (fun ω => mul_nonneg (hV0 ω) (hp ω).1)
      fun ω => (mul_le_of_le_one_right (hV0 ω) (hp ω).2).trans ((hVt ω).trans
        (F.ties_le_tie hg' (by simpa using (hPi hxi (hP x)).symm)
          (by simpa using (hPi hxi hx').symm) ω))
    have hcard : (S.card : ℝ) ≤ 38 := by
      have h₂ := card_le_card (insert_subset hxi hS)
      rw [card_insert_of_notMem hxS, card_groupPorts, card_singleton] at h₂
      exact_mod_cast (by omega : S.card ≤ 38)
    have h₂ := mul_le_mul_of_nonneg_left (ih hS) σ.s_pos.le
    have h₃ := mul_le_of_le_one_left ((abs_nonneg _).trans (ih hS)) σ.s_le
    rw [← abs_of_pos σ.s_pos, ← abs_mul, abs_of_pos σ.s_pos] at h₂
    have h₄ := mul_le_mul_of_nonneg_right hcard h.nonneg
    have e₁ : (fun ω => V ω * ∏ y ∈ insert x S, F.b y (P y) 1 ω) =
        fun ω => V ω * (∏ y ∈ S, F.b y (P y) 1 ω) * F.b x (P x) 1 ω := funext fun ω => by
      rw [prod_insert hxS]
      ring
    rw [sum_const, nsmul_eq_mul] at h₁
    rw [e₁, card_insert_of_notMem hxS, pow_succ']
    push_cast
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

/-- The upper bound for the mean on the clique. -/
private theorem EH_clique_mul_le {i : Fin 4} (hf : σ.IsLipTest (groupPorts {i}ᶜ) (σ.t ^ 380) M f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    σ.EH (fun ω => F.ties univ ω * f ω) ≤
      σ.s ^ 39 * σ.EH (fun ω => F.ties {i}ᶜ ω * f ω) + 39 * ((M + 91) * e) := by
  choose P P' hPP hP hP' using exists_opponents
  have hT := fun ω => F.ties_mem_Icc {i}ᶜ ω
  have hc39 : (groupPorts {i}).card = 39 := by rw [card_groupPorts, card_singleton]
  have h₁ := (abs_le.1 (h.abs_EH_mul_prod_b_sub_le hP
    (((h.isTameLip_ties {i}ᶜ).isLipTest).mul hf) (fun ω => mul_nonneg (hT ω).1 (hf01 ω).1)
    (fun ω => mul_le_of_le_one_right (hT ω).1 (hf01 ω).2) Subset.rfl)).2
  -- at the clique all ports of the group report equality
  have h₂ : ∀ ω, F.ties univ ω * f ω ≤
      F.ties {i}ᶜ ω * f ω * ∏ x ∈ groupPorts {i}, F.b x (P x) 1 ω +
        ∑ x ∈ groupPorts {i}, F.m x.1 (P x) 1 ω * F.m x.1 (P' x) 1 ω * F.m (P x) (P' x) 1 ω *
          (1 - F.b x (P x) 1 ω) := fun ω => by
    have hb := fun x => F.b_mem_Icc (hP x) 1 ω
    have hK := F.ties_mem_Icc univ ω
    have k₁ := (le_abs_self _).trans (Finset.abs_prod_sub_prod_le_of_mem_Icc (groupPorts {i})
      (f := fun _ => (1 : ℝ)) (g := fun x => F.b x (P x) 1 ω) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
      fun x _ => hb x)
    have k₂ : F.ties univ ω * ∑ x ∈ groupPorts {i}, |1 - F.b x (P x) 1 ω| ≤
        ∑ x ∈ groupPorts {i}, F.m x.1 (P x) 1 ω * F.m x.1 (P' x) 1 ω * F.m (P x) (P' x) 1 ω *
          (1 - F.b x (P x) 1 ω) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [abs_of_nonneg (sub_nonneg.2 (hb x).2)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hb x).2)
      rw [← prod_pair (f := fun g => F.m x.1 g 1 ω) (hPP x), ← F.ties_pair (hPP x),
        ← F.ties_insert (by simp [(hP x).1.symm, (hP' x).1.symm])]
      exact F.ties_anti (subset_univ _) ω
    have hp : 0 ≤ ∏ x ∈ groupPorts {i}, F.b x (P x) 1 ω := prod_nonneg fun x _ => (hb x).1
    rw [prod_const_one] at k₁
    have k₃ := mul_le_mul_of_nonneg_left k₁ hK.1
    have k₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (F.ties_anti (subset_univ {i}ᶜ) ω) (hf01 ω).1) hp
    have k₅ : F.ties univ ω * f ω * (1 - ∏ x ∈ groupPorts {i}, F.b x (P x) 1 ω) ≤
        F.ties univ ω * (1 - ∏ x ∈ groupPorts {i}, F.b x (P x) 1 ω) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.1 (hf01 ω).2)
        (sub_nonneg.2 (prod_le_one₀ (fun x _ => (hb x).1) fun x _ => (hb x).2))
    linarith
  have h₃ := σ.EH_mono h₂
  rw [EH_add, EH_finset_sum] at h₃
  have h₄ := sum_le_card_nsmul (groupPorts {i}) _ _ fun x _ =>
    h.tie_port x (P x) (P' x) (hPP x) (hP x) (hP' x)
  rw [hc39, nsmul_eq_mul] at h₄
  rw [hc39] at h₁
  push_cast at h₁ h₄
  linarith

/-- **Extension to the clique.** For a function `f` with values in `[0, 1]` that is read on the
groups other than `i`, the mean of `f` on the clique is `s ^ 39` times its mean on the ties of the
three other groups. -/
theorem abs_EH_clique_mul_sub_le {i : Fin 4}
    (hf : σ.IsLipTest (groupPorts {i}ᶜ) (σ.t ^ 380) M f) (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    |σ.EH (fun ω => F.ties univ ω * f ω) - σ.s ^ 39 * σ.EH (fun ω => F.ties {i}ᶜ ω * f ω)| ≤
      3600 * ((1 + M) * e) := by
  have h₁ := h.EH_clique_mul_le hf hf01
  have h₂ := h.EH_clique_mul_le (LipschitzOver.one_sub hf fun ω => (hf01 ω).1) fun ω =>
    ⟨sub_nonneg.2 (hf01 ω).2, sub_le_self _ (hf01 ω).1⟩
  simp only [mul_sub, mul_one, EH_sub] at h₂
  have h₃ := (abs_le.1 (h.abs_EH_ties_sub_le (T := {i}ᶜ) (by
    rw [card_compl, card_singleton, Fintype.card_fin]))).2
  have hs := (σ.s_pow_mem_Icc 39).1
  have h₄ := mul_le_mul_of_nonneg_left h₃ hs
  have h₅ := mul_le_of_le_one_left h.nonneg (σ.s_pow_mem_Icc 39).2
  have h₆ := mul_nonneg hf.nonneg h.nonneg
  exact abs_le.2 ⟨by linarith [h.clique_le, h.nonneg], by linarith [h.nonneg]⟩

/-- The mass of the clique. -/
theorem abs_EH_clique_sub_le : |σ.EH (F.ties univ) - σ.s ^ 155| ≤ 3601 * e := by
  have h₁ := h.abs_EH_clique_mul_sub_le (i := 0) (LipschitzOver.const (c := 1)
    (σ.nonempty_setOf_isTest _ (pow_nonneg σ.t_pos.le _)) (by norm_num))
    fun _ => ⟨zero_le_one, le_rfl⟩
  have h₂ := h.abs_EH_ties_sub_le (T := {0}ᶜ) (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (σ.s_pow_mem_Icc 39).1
  have h₄ := mul_le_of_le_one_left h.nonneg (σ.s_pow_mem_Icc 39).2
  rw [← abs_of_nonneg (σ.s_pow_mem_Icc 39).1, ← abs_mul,
    abs_of_nonneg (σ.s_pow_mem_Icc 39).1] at h₃
  simp only [mul_one, add_zero, one_mul] at h₁
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith

end Setup.Fields.TieFacts

end Percolation.SiteRegister
