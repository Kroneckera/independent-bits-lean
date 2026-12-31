/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Defs

/-!
# Isolation and exact readings of the scalar star

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact scalar star component & preservation -/

/-- Set of vertices belonging to the disjoint scalar star `{scalarRoot, scalarLeaf k}`. -/
def scalarStarSet (n K : ℕ) : Set (BaseV n K) :=
  {v | ∃ m : Fin n, v = .inl m ∧ scalarRoot ≤ m.val ∧ m.val < scalarLeaf siteMainUsedScalars}

/-- Possible terminal labels in each kind of base edge. -/
lemma inl_mem_baseMembers_val {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (e : BaseE K) (m : Fin n)
    (hm : (Sum.inl m : BaseV n K) ∈ (baseNet hn thresh).members e) :
    match e with
    | .site u =>
        let p := port18Equiv.symm u.1
        m.val = coreB p ∨ m.val = coreA p ∨ m.val = coreC p ∨
        ∃ l : Fin b, (rulerGraph K outPortX0 outPortY0 thresh).Adj (.inl l) (.inr u) ∧
          m.val = outLabel l.val
    | .switch => m.val = coreU ∨ ∃ p : Port18, m.val = coreA p
    | .monPort p => m.val = coreZ p ∨ m.val = coreB p ∨ m.val = coreA p
    | .monSwitch => m.val = coreW ∨ m.val = coreU ∨ m.val = coreA (port18Equiv.symm 0)
    | .scalar k => m.val = scalarRoot ∨ m.val = scalarLeaf k.val := by
  cases e with
  | site u =>
    simp only [baseNet, baseMembers, mem_union, mem_insert, mem_singleton, mem_image, mem_filter,
      mem_univ, true_and, Sum.inl.injEq, reduceCtorEq] at hm
    rcases hm with (((h | h | h) | ⟨l, hl, h⟩) | ⟨_, _, h⟩)
    · exact .inl (congrArg Fin.val h)
    · exact .inr (.inl (congrArg Fin.val h))
    · exact .inr (.inr (.inl (congrArg Fin.val h)))
    · exact .inr (.inr (.inr ⟨l, hl, congrArg Fin.val h.symm⟩))
    · cases h
  | switch =>
    simp only [baseNet, baseMembers, mem_union, mem_singleton, mem_image, mem_univ, true_and,
      Sum.inl.injEq] at hm
    rcases hm with rfl | ⟨p, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨p, rfl⟩
  | monPort p =>
    simp only [baseNet, baseMembers, mem_insert, mem_singleton, Sum.inl.injEq] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  | monSwitch =>
    simp only [baseNet, baseMembers, mem_insert, mem_singleton, Sum.inl.injEq] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  | scalar k =>
    simp only [baseNet, baseMembers, mem_insert, mem_singleton, Sum.inl.injEq] at hm
    rcases hm with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

private lemma scalarLeaf_lt_outLabel {k i : ℕ} (hk : k < siteMainUsedScalars) :
    scalarLeaf k < outLabel i := by
  have h1 := scalarLeaf_lt_overhead_of_lt_used hk
  unfold outLabel; omega

/-- The labels of `core` precede the scalar root. -/
lemma core_lt_scalarRoot (v : ℕ) (hv : v < siteMainCoreCount) : v < scalarRoot := by
  unfold scalarRoot scalarBase; omega

/-- The labels of `coreB` precede the scalar root. -/
lemma coreB_lt_scalarRoot (p : Port18) : coreB p < scalarRoot :=
  core_lt_scalarRoot _ ((coreB_lt p).trans (by unfold siteMainCoreCount; omega))

/-- The labels of `coreA` precede the scalar root. -/
lemma coreA_lt_scalarRoot (p : Port18) : coreA p < scalarRoot :=
  core_lt_scalarRoot _ ((coreA_lt p).trans (by unfold siteMainCoreCount; omega))

/-- The labels of `coreC` precede the scalar root. -/
lemma coreC_lt_scalarRoot (p : Port18) : coreC p < scalarRoot :=
  core_lt_scalarRoot _ ((coreC_lt p).trans (by unfold siteMainCoreCount; omega))

/-- The labels of `coreZ` precede the scalar root. -/
lemma coreZ_lt_scalarRoot (p : Port18) : coreZ p < scalarRoot :=
  core_lt_scalarRoot _ ((coreZ_lt p).trans (by unfold siteMainCoreCount; omega))

/-- The labels of `coreU` precede the scalar root. -/
lemma coreU_lt_scalarRoot : coreU < scalarRoot :=
  core_lt_scalarRoot _ (by unfold coreU siteMainCoreCount; omega)

/-- The labels of `coreW` precede the scalar root. -/
lemma coreW_lt_scalarRoot : coreW < scalarRoot :=
  core_lt_scalarRoot _ (by unfold coreW siteMainCoreCount; omega)

/-- An edge meeting the scalar component lies entirely in that component. -/
theorem scalarStarSet_closed {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (e : BaseE K)
    (a : BaseV n K) (ha : a ∈ (baseNet hn thresh).members e)
    (c : BaseV n K) (hc : c ∈ (baseNet hn thresh).members e) :
    a ∈ scalarStarSet n K ↔ c ∈ scalarStarSet n K := by
  have hnot : ∀ (v : BaseV n K),
      (∀ k : Fin siteMainUsedScalars, e ≠ .scalar k) →
      v ∈ (baseNet hn thresh).members e → v ∉ scalarStarSet n K := by
    intro v hne hv ⟨m, hmEq, h1, h2⟩
    subst hmEq
    have hm := inl_mem_baseMembers_val hn thresh e m hv
    cases e with
    | scalar k => exact hne k rfl
    | site u =>
      rcases hm with h | h | h | ⟨l, _, h⟩
      · have := coreB_lt_scalarRoot (port18Equiv.symm u.1); omega
      · have := coreA_lt_scalarRoot (port18Equiv.symm u.1); omega
      · have := coreC_lt_scalarRoot (port18Equiv.symm u.1); omega
      · have := scalarLeaf_lt_overhead_of_lt_used (k := siteMainUsedScalars - 1)
          (by unfold siteMainUsedScalars; omega)
        unfold scalarLeaf outLabel siteMainUsedScalars at *; omega
    | switch =>
      rcases hm with h | ⟨p, h⟩
      · have := coreU_lt_scalarRoot; omega
      · have := coreA_lt_scalarRoot p; omega
    | monPort p =>
      rcases hm with h | h | h
      · have := coreZ_lt_scalarRoot p; omega
      · have := coreB_lt_scalarRoot p; omega
      · have := coreA_lt_scalarRoot p; omega
    | monSwitch =>
      rcases hm with h | h | h
      · have := coreW_lt_scalarRoot; omega
      · have := coreU_lt_scalarRoot; omega
      · have := coreA_lt_scalarRoot (port18Equiv.symm 0); omega
  cases e with
  | scalar k =>
    have hmem : ∀ v ∈ (baseNet hn thresh).members (.scalar k), v ∈ scalarStarSet n K :=
      fun v hv => by
      simp only [baseNet, baseMembers, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨⟨scalarRoot, scalarRoot_lt_n hn⟩, rfl, le_rfl,
          by dsimp only; unfold scalarRoot scalarLeaf siteMainUsedScalars; omega⟩
      · exact ⟨⟨scalarLeaf k.val, scalarLeaf_lt_n hn k⟩, rfl,
          by dsimp only; unfold scalarRoot scalarLeaf; omega,
          by dsimp only; have := k.isLt; unfold scalarLeaf; omega⟩
    exact ⟨fun _ => hmem c hc, fun _ => hmem a ha⟩
  | _ => exact ⟨fun h => absurd h (hnot a (fun _ hc => by cases hc) ha),
    fun h => absurd h (hnot c (fun _ hc => by cases hc) hc)⟩

/-- No star arm ends in the scalar component. -/
theorem scalarStarSet_disjoint_starArm {n K : ℕ} (hn_ov : siteMainOverhead ≤ n) (r : ℝ)
    (j : Fin siteMainArms) :
    baseEmb ((siteMainStarData n hn_ov r).arm j).endpt ∉ scalarStarSet n K := by
  rintro ⟨m, hm, h1, _⟩
  have heq : ((siteMainStarData n hn_ov r).arm j).endpt = m := Sum.inl.inj hm
  have hlt : m.val < 36 := by
    rw [← heq]; exact armEndptIdx_lt_36 _ _
  have := core_lt_scalarRoot m.val (by unfold siteMainCoreCount; omega)
  omega

/-- The root-to-leaf connection probability equals the scalar bias. -/
theorem baseNet_scalar_connProb_eq {n b g K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (H : ℤ) (x : ℝ) (k : Fin siteMainUsedScalars) :
    connProb ((baseNet hn thresh).termLaw baseEmb (baseBias g H K x))
      ⟨scalarRoot, scalarRoot_lt_n hn⟩
      ⟨scalarLeaf k.val, scalarLeaf_lt_n hn k⟩ =
      exactScalarVal g H ((K : ℝ)⁻¹) x k.val := by
  classical
  set G₀ := baseNet hn thresh
  set rV : BaseV n K := .inl ⟨scalarRoot, scalarRoot_lt_n hn⟩
  set lV : BaseV n K := .inl ⟨scalarLeaf k.val, scalarLeaf_lt_n hn k⟩
  have hl_only : ∀ e : BaseE K, e ≠ .scalar k → lV ∉ G₀.members e := fun e hne hm => by
    have hval := inl_mem_baseMembers_val hn thresh e ⟨scalarLeaf k.val, scalarLeaf_lt_n hn k⟩ hm
    dsimp only at hval
    have hk_lt := k.isLt
    cases e with
    | scalar k' =>
      rcases hval with h | h
      · unfold scalarLeaf scalarRoot at h; omega
      · exact hne (congrArg BaseE.scalar (Fin.ext (by unfold scalarLeaf at h; omega)))
    | site u =>
      rcases hval with h | h | h | ⟨l, _, h⟩
      · have := coreB_lt_scalarRoot (port18Equiv.symm u.1); unfold scalarLeaf scalarRoot at *; omega
      · have := coreA_lt_scalarRoot (port18Equiv.symm u.1); unfold scalarLeaf scalarRoot at *; omega
      · have := coreC_lt_scalarRoot (port18Equiv.symm u.1); unfold scalarLeaf scalarRoot at *; omega
      · have := scalarLeaf_lt_outLabel (i := l.val) hk_lt; omega
    | switch =>
      rcases hval with h | ⟨p, h⟩
      · have := coreU_lt_scalarRoot; unfold scalarLeaf scalarRoot at *; omega
      · have := coreA_lt_scalarRoot p; unfold scalarLeaf scalarRoot at *; omega
    | monPort p =>
      rcases hval with h | h | h
      · have := coreZ_lt_scalarRoot p; unfold scalarLeaf scalarRoot at *; omega
      · have := coreB_lt_scalarRoot p; unfold scalarLeaf scalarRoot at *; omega
      · have := coreA_lt_scalarRoot p; unfold scalarLeaf scalarRoot at *; omega
    | monSwitch =>
      rcases hval with h | h | h
      · have := coreW_lt_scalarRoot; unfold scalarLeaf scalarRoot at *; omega
      · have := coreU_lt_scalarRoot; unfold scalarLeaf scalarRoot at *; omega
      · have := coreA_lt_scalarRoot (port18Equiv.symm 0); unfold scalarLeaf scalarRoot at *; omega
  have hiff : ∀ ω : BaseE K → Bool, G₀.conn ω rV lV ↔ ω (.scalar k) = true := fun ω => by
    constructor
    · intro hc
      by_contra h0
      have hf : ω (.scalar k) = false := Bool.eq_false_iff.2 h0
      let R : Setoid (BaseV n K) := Setoid.ker fun v => decide (v = lV)
      have hle : G₀.conn ω ≤ R := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
        have hne : e ≠ .scalar k := fun h => by rw [h, hf] at he; exact Bool.false_ne_true he
        have hna : a ≠ lV := fun h => hl_only e hne (h ▸ ha)
        have hnb : b ≠ lV := fun h => hl_only e hne (h ▸ hb)
        change decide (a = lV) = decide (b = lV); simp [hna, hnb]
      have hR := hle hc
      change decide (rV = lV) = decide (lV = lV) at hR
      have hne_rl : rV ≠ lV := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); dsimp only [rV, lV] at this
        unfold scalarRoot scalarLeaf at this; omega
      simp [hne_rl] at hR
    · intro h1
      exact Network.conn_of_mem_members (e := .scalar k) h1 (by simp [G₀, baseNet, baseMembers, rV])
        (by simp [G₀, baseNet, baseMembers, lV])
  rw [connProb_termLaw, bernProb_def]
  have hfun : {ω : BaseE K → Bool | G₀.conn ω rV lV}.indicator (1 : (BaseE K → Bool) → ℝ) =
      fun ω => bitInd (ω (.scalar k)) :=
    funext fun ω => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff ω, bitInd]
  change bernExp (baseBias g H K x)
    ({ω : BaseE K → Bool | G₀.conn ω rV lV}.indicator (1 : (BaseE K → Bool) → ℝ)) = _
  rw [hfun, bernExp_bit]
  rfl

end Percolation.SiteMain
