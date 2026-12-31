/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Site.Ties.Independence

/-!
# Ties of several groups

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`F.ties T` is the product of the ties of all pairs of groups in `T`; for the set of all four groups
it is the *clique*. A group `g` that is added to `T` contributes its ties to the groups in `T`
(`ties_insert`). Since ties are transitive up to the error of the tables, one tie of `g` with a
group in `T` is enough (`Facts.abs_EH_mul_tie_mul_ties_sub_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister

namespace Setup.Fields

variable {σ : Setup} (F : σ.Fields) {T T' : Finset (Fin 4)} {g g' u : Fin 4} {e : ℝ}

/-- Ties are symmetric. -/
theorem tie_comm (hg : g ≠ g') : F.m g g' 1 = F.m g' g 1 := F.m_comm hg 1

/-- The product of ties has values in `[0, 1]`. -/
theorem ties_mem_Icc (T : Finset (Fin 4)) (ω : Fin σ.n → Bool) :
    F.ties T ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ hq => (F.m_mem_Icc (mem_filter.1 hq).2.ne 1 ω).1,
    prod_le_one₀ (fun _ hq => (F.m_mem_Icc (mem_filter.1 hq).2.ne 1 ω).1)
      fun _ hq => (F.m_mem_Icc (mem_filter.1 hq).2.ne 1 ω).2⟩

/-- More groups have fewer ties. -/
theorem ties_anti (h : T ⊆ T') (ω : Fin σ.n → Bool) : F.ties T' ω ≤ F.ties T ω :=
  prod_le_prod_of_subset_of_le_one₀ (filter_subset_filter _ (product_subset_product h h))
    (fun _ hq => (F.m_mem_Icc (mem_filter.1 hq).2.ne 1 ω).1)
    fun _ hq _ => (F.m_mem_Icc (mem_filter.1 hq).2.ne 1 ω).2

/-- A new group contributes its ties to the groups in `T`. -/
theorem ties_insert (hg : g ∉ T) (ω : Fin σ.n → Bool) :
    F.ties (insert g T) ω = (∏ g' ∈ T, F.m g g' 1 ω) * F.ties T ω :=
  prod_filter_lt_insert (f := fun g g' => F.m g g' 1 ω) hg fun _ hg' => by
    rw [F.tie_comm (ne_of_mem_of_not_mem hg' hg).symm]

/-- The tie of two groups. -/
theorem ties_pair (hg : g ≠ g') (ω : Fin σ.n → Bool) : F.ties {g, g'} ω = F.m g g' 1 ω := by
  rw [F.ties_insert (by simpa using hg), prod_singleton]
  simp [ties, filter_singleton]

/-- The product of the ties of `T` lies below each of them. -/
theorem ties_le_tie (hne : g ≠ g') (hg : g ∈ T) (hg' : g' ∈ T) (ω : Fin σ.n → Bool) :
    F.ties T ω ≤ F.m g g' 1 ω := by
  rw [← F.ties_pair hne]
  exact F.ties_anti (insert_subset hg (singleton_subset_iff.2 hg')) ω

variable {F}

/-- The product of ties is a Lipschitz function of tame tests. -/
theorem AverageFacts.isTameLip_ties (h : F.AverageFacts e) (T : Finset (Fin 4)) :
    F.IsTameLip T e 12 (F.ties T) := by
  have h₁ := LipschitzOver.finset_prod (F.convex_setOf_isTame T e) h.nonempty_setOf_isTame
    (s := (T ×ˢ T).filter fun q => q.1 < q.2) (f := fun q => F.m q.1 q.2 1) (M := fun _ => 2)
    fun q hq => by
      obtain ⟨hq, hlt⟩ := mem_filter.1 hq
      obtain ⟨hq₁, hq₂⟩ := mem_product.1 hq
      exact (h.isTameLip_m hlt.ne 1).mono_set fun _ hV =>
        hV.mono (insert_subset hq₁ (singleton_subset_iff.2 hq₂))
  refine h₁.mono (fun _ hV => hV.isTest.monotone) ?_
  have h₂ : ∀ T : Finset (Fin 4), ((T ×ˢ T).filter fun q => q.1 < q.2).card ≤ 6 := by decide
  have h₃ : (((T ×ˢ T).filter fun q => q.1 < q.2).card : ℝ) ≤ 6 := by exact_mod_cast h₂ T
  rw [sum_const, nsmul_eq_mul]
  linarith

namespace Facts

variable (h : F.Facts e)
include h

/-- The mass of three tied groups. -/
theorem abs_EH_ties_sub_le (hT : T.card = 3) : |σ.EH (F.ties T) - σ.s ^ 116| ≤ e := by
  obtain ⟨g, g', g'', h₁, h₂, h₃, rfl⟩ := card_eq_three.1 hT
  have h₄ : F.ties {g, g', g''} = fun ω => F.m g g' 1 ω * F.m g' g'' 1 ω * F.m g g'' 1 ω := by
    funext ω
    rw [F.ties_insert (by simp [h₁, h₂]), F.ties_pair h₃, prod_pair h₃]
    ring
  rw [h₄]
  exact h.tie_three g g' g'' h₁ h₃ h₂

/-- **Transitivity**: a group that is tied to one group in `T` is tied to all of them, where the
groups in `T` are tied. -/
theorem abs_EH_mul_tie_mul_ties_sub_le (hu : u ∈ T) (hg : g ∉ T) {X : (Fin σ.n → Bool) → ℝ}
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    |σ.EH (fun ω => X ω * (F.m g u 1 ω * F.ties T ω)) - σ.EH (fun ω => X ω * F.ties (insert g T) ω)|
      ≤ 3 * e := by
  have hne : ∀ {v}, v ∈ T → g ≠ v := fun hv => (ne_of_mem_of_not_mem hv hg).symm
  have hm := fun {v} (hv : v ∈ T) ω => F.m_mem_Icc (hne hv) 1 ω
  have key : ∀ ω, X ω * (F.m g u 1 ω * F.ties T ω) - X ω * F.ties (insert g T) ω ∈
      Set.Icc 0 (∑ v ∈ T.erase u, F.m g u 1 ω * F.m u v 1 ω * (1 - F.m g v 1 ω)) := fun ω => by
    have hp := Finset.abs_prod_sub_prod_le_of_mem_Icc (T.erase u) (f := fun _ => (1 : ℝ))
      (g := fun v => F.m g v 1 ω) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
      fun v hv => hm (mem_of_mem_erase hv) ω
    have hp1 : ∏ v ∈ T.erase u, F.m g v 1 ω ≤ 1 :=
      prod_le_one₀ (fun v hv => (hm (mem_of_mem_erase hv) ω).1)
        fun v hv => (hm (mem_of_mem_erase hv) ω).2
    rw [prod_const_one] at hp
    have hT := F.ties_mem_Icc T ω
    rw [F.ties_insert hg, ← mul_prod_erase _ _ hu, ← mul_sub,
      show F.m g u 1 ω * F.ties T ω - F.m g u 1 ω * (∏ v ∈ T.erase u, F.m g v 1 ω) * F.ties T ω =
        F.m g u 1 ω * F.ties T ω * (1 - ∏ v ∈ T.erase u, F.m g v 1 ω) by ring]
    have h0 := mul_nonneg (mul_nonneg (hm hu ω).1 hT.1) (sub_nonneg.2 hp1)
    refine ⟨mul_nonneg (hX ω).1 h0, (mul_le_of_le_one_left h0 (hX ω).2).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp)
      (mul_nonneg (hm hu ω).1 hT.1)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hvu, hv⟩ := mem_erase.1 hv
    have h₁ := sub_nonneg.2 (hm hv ω).2
    rw [abs_of_nonneg h₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (F.ties_le_tie hvu.symm hu hv ω)
      (hm hu ω).1) h₁
  rw [← EH_sub, abs_of_nonneg (σ.EH_nonneg fun ω => (key ω).1)]
  refine (σ.EH_mono fun ω => (key ω).2).trans ?_
  rw [EH_finset_sum]
  refine (sum_le_card_nsmul _ _ e fun v hv => ?_).trans ?_
  · obtain ⟨hvu, hv⟩ := mem_erase.1 hv
    exact h.tie_trans g u v (hne hu) hvu.symm (hne hv)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    have h₂ := card_erase_add_one hu
    have h₃ := card_le_univ T
    rw [Fintype.card_fin] at h₃
    exact_mod_cast (by omega : (T.erase u).card ≤ 3)

end Facts

end Setup.Fields

end Percolation.SiteRegister
