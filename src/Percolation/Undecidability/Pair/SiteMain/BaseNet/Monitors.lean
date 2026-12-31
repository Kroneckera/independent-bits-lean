/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Scalars

/-!
# Exact monitor readings and the effect of muting monitors

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact core monitor identities in `baseNet` -/

/-- Exact readings of the core monitors before attaching the two stars. -/
theorem baseNet_core_monitors_exact {n b g K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (H : ℤ) (x : ℝ) :
    let μ₀ := (baseNet hn thresh).termLaw baseEmb (baseBias g H K x)
    let σ := (exactA g H ((K : ℝ)⁻¹) x) ^ 640
    (∀ p : Port18,
      let zP : Fin n := ⟨coreZ p, (coreZ_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      let bP : Fin n := ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      let aP : Fin n := ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      connProb μ₀ zP bP = σ ∧ connProb μ₀ zP aP = σ ∧
      ∀ v : Fin n, v ≠ zP → v ≠ bP → connProb μ₀ zP v = σ * connProb μ₀ aP v) ∧
    (let wV : Fin n := ⟨coreW, by unfold coreW siteMainOverhead at *; omega⟩
     let uV : Fin n := ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
     let a0 : Fin n := ⟨coreA (port18Equiv.symm 0),
       (coreA_lt _).trans (by unfold siteMainOverhead at hn; omega)⟩
     connProb μ₀ wV uV = σ ∧ connProb μ₀ wV a0 = σ ∧
     ∀ v : Fin n, v ≠ wV → v ≠ uV → connProb μ₀ wV v = σ * connProb μ₀ a0 v) := by
  dsimp only
  set G₀ := baseNet hn thresh
  set p₀ := baseBias g H K x
  constructor
  · intro p
    set zP : Fin n := ⟨coreZ p, (coreZ_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    set bP : Fin n := ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    set aP : Fin n := ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    have h := monitorEdge_exact G₀ p₀ (.monPort p) (.inl zP) (.inl bP) (.inl aP)
      (by simp [G₀, baseNet, baseMembers, zP, bP, aP])
      (fun e hne hm => by
        have hv := inl_mem_baseMembers_val hn thresh e zP hm
        have hltp := (port18Equiv p).isLt
        cases e with
        | monPort p' =>
          rcases hv with h1 | h1 | h1
          · exact hne (congrArg BaseE.monPort (port18Equiv.injective (Fin.ext (by
              dsimp [zP, coreZ] at h1; omega))))
          · have := coreB_lt p'; dsimp [zP, coreZ] at h1; omega
          · have := coreA_lt p'; dsimp [zP, coreZ] at h1; omega
        | site u =>
          rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
          · have := coreB_lt (port18Equiv.symm u.1); dsimp [zP, coreZ] at h1; omega
          · have := coreA_lt (port18Equiv.symm u.1); dsimp [zP, coreZ] at h1; omega
          · have := coreC_lt (port18Equiv.symm u.1); dsimp [zP, coreZ] at h1; omega
          · dsimp [zP, coreZ, outLabel, siteMainOverhead] at h1; omega
        | switch =>
          rcases hv with h1 | ⟨p', h1⟩
          · dsimp [zP, coreZ, coreU] at h1; omega
          · have := coreA_lt p'; dsimp [zP, coreZ] at h1; omega
        | monSwitch =>
          rcases hv with h1 | h1 | h1
          · dsimp [zP, coreZ, coreW] at h1; omega
          · dsimp [zP, coreZ, coreU] at h1; omega
          · have := coreA_lt (port18Equiv.symm 0); dsimp [zP, coreZ] at h1; omega
        | scalar k =>
          rcases hv with h1 | h1
          · have := coreZ_lt_scalarRoot p; dsimp [zP] at h1; omega
          · have := coreZ_lt_scalarRoot p; dsimp [zP] at h1; unfold scalarLeaf
              scalarRoot at *; omega)
      (fun e hne hm => by
        have hv := inl_mem_baseMembers_val hn thresh e bP hm
        have hltp := (port18Equiv p).isLt
        cases e with
        | site u =>
          rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
          · have hpu : port18Equiv.symm u.1 = p :=
              port18Equiv.injective (Fin.ext (by dsimp [bP, coreB] at h1; exact h1.symm))
            simp only [G₀, baseNet, baseMembers, mem_union, mem_insert, mem_singleton]
            left; left; right; left; congr 1; apply Fin.ext; simp [aP, hpu]
          · have := (port18Equiv (port18Equiv.symm u.1)).isLt
            dsimp [bP, coreB, coreA] at h1; omega
          · have := (port18Equiv (port18Equiv.symm u.1)).isLt
            dsimp [bP, coreB, coreC] at h1; omega
          · dsimp [bP, coreB, outLabel, siteMainOverhead] at h1; omega
        | monPort p' =>
          rcases hv with h1 | h1 | h1
          · dsimp [bP, coreB, coreZ] at h1; omega
          · exact absurd (congrArg BaseE.monPort (port18Equiv.injective (Fin.ext
              (by dsimp [bP, coreB] at h1; exact h1.symm)))) hne
          · dsimp [bP, coreB, coreA] at h1; omega
        | switch =>
          rcases hv with h1 | ⟨p', h1⟩
          · dsimp [bP, coreB, coreU] at h1; omega
          · dsimp [bP, coreB, coreA] at h1; omega
        | monSwitch =>
          rcases hv with h1 | h1 | h1
          · dsimp [bP, coreB, coreW] at h1; omega
          · dsimp [bP, coreB, coreU] at h1; omega
          · dsimp [bP, coreB, coreA] at h1; omega
        | scalar k =>
          rcases hv with h1 | h1
          · have := coreB_lt_scalarRoot p; dsimp [bP] at h1; omega
          · have := coreB_lt_scalarRoot p; dsimp [bP] at h1; unfold scalarLeaf
              scalarRoot at *; omega)
      (fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp [zP, bP, coreZ,
        coreB] at this; omega)
      (fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp [zP, aP, coreZ,
        coreA] at this; omega)
    exact ⟨by rw [connProb_termLaw]; exact h.1, by rw [connProb_termLaw]; exact h.2.1,
      fun v hv1 hv2 => by
        rw [connProb_termLaw, connProb_termLaw]
        exact h.2.2 (.inl v) (fun he => hv1 (Sum.inl.inj he)) (fun he => hv2 (Sum.inl.inj he))⟩
  · set wV : Fin n := ⟨coreW, by unfold coreW siteMainOverhead at *; omega⟩
    set uV : Fin n := ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
    set a0 : Fin n := ⟨coreA (port18Equiv.symm 0),
      (coreA_lt _).trans (by unfold siteMainOverhead at hn; omega)⟩
    have h := monitorEdge_exact G₀ p₀ .monSwitch (.inl wV) (.inl uV) (.inl a0)
      (by simp [G₀, baseNet, baseMembers, wV, uV, a0])
      (fun e hne hm => by
        have hv := inl_mem_baseMembers_val hn thresh e wV hm
        cases e with
        | monSwitch => exact hne rfl
        | site u =>
          rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
          · have := coreB_lt (port18Equiv.symm u.1); dsimp [wV, coreW] at h1; omega
          · have := coreA_lt (port18Equiv.symm u.1); dsimp [wV, coreW] at h1; omega
          · have := coreC_lt (port18Equiv.symm u.1); dsimp [wV, coreW] at h1; omega
          · dsimp [wV, coreW, outLabel, siteMainOverhead] at h1; omega
        | switch =>
          rcases hv with h1 | ⟨p', h1⟩
          · dsimp [wV, coreW, coreU] at h1; omega
          · have := coreA_lt p'; dsimp [wV, coreW] at h1; omega
        | monPort p' =>
          rcases hv with h1 | h1 | h1
          · have := coreZ_lt p'; dsimp [wV, coreW] at h1; omega
          · have := coreB_lt p'; dsimp [wV, coreW] at h1; omega
          · have := coreA_lt p'; dsimp [wV, coreW] at h1; omega
        | scalar k =>
          rcases hv with h1 | h1
          · have := coreW_lt_scalarRoot; dsimp [wV] at h1; omega
          · have := coreW_lt_scalarRoot; dsimp [wV] at h1; unfold scalarLeaf scalarRoot at *; omega)
      (fun e hne hm => by
        have hv := inl_mem_baseMembers_val hn thresh e uV hm
        cases e with
        | switch =>
          simp only [G₀, baseNet, baseMembers, mem_union, mem_image, mem_univ, true_and]
          right; exact ⟨port18Equiv.symm 0, rfl⟩
        | monSwitch => exact absurd rfl hne
        | site u =>
          rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
          · have := coreB_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
          · have := coreA_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
          · have := coreC_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
          · dsimp [uV, coreU, outLabel, siteMainOverhead] at h1; omega
        | monPort p' =>
          rcases hv with h1 | h1 | h1
          · have := coreZ_lt p'; dsimp [uV, coreU] at h1; omega
          · have := coreB_lt p'; dsimp [uV, coreU] at h1; omega
          · have := coreA_lt p'; dsimp [uV, coreU] at h1; omega
        | scalar k =>
          rcases hv with h1 | h1
          · have := coreU_lt_scalarRoot; dsimp [uV] at h1; omega
          · have := coreU_lt_scalarRoot; dsimp [uV] at h1; unfold scalarLeaf scalarRoot at *; omega)
      (fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp [wV, uV, coreW,
        coreU] at this; omega)
      (fun h => by
        have hval := congrArg Fin.val (Sum.inl.inj h)
        have hlt := coreA_lt (port18Equiv.symm 0)
        change coreW = coreA (port18Equiv.symm 0) at hval; unfold coreW at hval; omega)
    exact ⟨by rw [connProb_termLaw]; exact h.1, by rw [connProb_termLaw]; exact h.2.1,
      fun v hv1 hv2 => by
        rw [connProb_termLaw, connProb_termLaw]
        exact h.2.2 (.inl v) (fun he => hv1 (Sum.inl.inj he)) (fun he => hv2 (Sum.inl.inj he))⟩

/-! ### Exact monitor-free core calibration & alternating-sum identities -/

/-- With monitors muted, a port is active precisely when one of its sites opens. -/
lemma port_active_of_noMon {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) {ω : BaseE K → Bool}
    (hmon : (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false) (p : Port18) :
    let G₀ := baseNet hn thresh
    let bP : BaseV n K := .inl ⟨coreB p, (coreB_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    let aP : BaseV n K := .inl ⟨coreA p, (coreA_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    let cP : BaseV n K := .inl ⟨coreC p, (coreC_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    (G₀.conn ω bP aP ↔ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true) ∧
    (G₀.conn ω bP cP ↔ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true) ∧
    (G₀.conn ω aP cP ↔ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true) ∧
    ((∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false) →
      ∀ v : BaseV n K, G₀.conn ω bP v → v = bP) := by
  dsimp only
  set G₀ := baseNet hn thresh
  set bP : BaseV n K := .inl ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
  set aP : BaseV n K := .inl ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
  set cP : BaseV n K := .inl ⟨coreC p, (coreC_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
  have hmem_of_open : ∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true →
      G₀.conn ω bP aP ∧ G₀.conn ω bP cP ∧ G₀.conn ω aP cP := fun c hc => by
    have hb : bP ∈ G₀.members (.site ⟨port18Equiv p, c⟩) := by
      simp [G₀, baseNet, baseMembers, bP]
    have ha : aP ∈ G₀.members (.site ⟨port18Equiv p, c⟩) := by
      simp [G₀, baseNet, baseMembers, aP]
    have hcm : cP ∈ G₀.members (.site ⟨port18Equiv p, c⟩) := by
      simp [G₀, baseNet, baseMembers, cP]
    exact ⟨Network.conn_of_mem_members hc hb ha,
      Network.conn_of_mem_members hc hb hcm,
      Network.conn_of_mem_members hc ha hcm⟩
  have hiso : ∀ (v₀ : BaseV n K),
      (∀ e : BaseE K, ω e = true → v₀ ∈ G₀.members e → False) →
      ∀ v : BaseV n K, G₀.conn ω v₀ v → v = v₀ := fun v₀ hno v hcv => by
    let R : Setoid (BaseV n K) := Setoid.ker fun z => decide (z = v₀)
    have hle : G₀.conn ω ≤ R := Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => by
      have hnx : x ≠ v₀ := fun h => hno e he (h ▸ hx)
      have hny : y ≠ v₀ := fun h => hno e he (h ▸ hy)
      change decide (x = v₀) = decide (y = v₀); simp [hnx, hny]
    have hR := hle hcv
    change decide (v₀ = v₀) = decide (v = v₀) at hR
    simpa using hR.symm
  have hb_only : (∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false) →
      ∀ e : BaseE K, ω e = true → bP ∈ G₀.members e → False := fun hall e he hm => by
    have hv := inl_mem_baseMembers_val hn thresh e _ hm
    have hltp := (port18Equiv p).isLt
    cases e with
    | site u =>
      rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
      · have hu1 : u.1 = port18Equiv p := Fin.ext (by
          dsimp [bP, coreB] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1.symm)
        have hfalse : ω (.site u) = false := by
          rcases u with ⟨i, c⟩; dsimp at hu1; subst hu1; exact hall c
        rw [hfalse] at he; exact Bool.false_ne_true he
      · dsimp [bP, coreB, coreA] at h1; omega
      · dsimp [bP, coreB, coreC] at h1; omega
      · dsimp [bP, coreB, outLabel, siteMainOverhead] at h1; omega
    | monPort p' => rw [hmon.1 p'] at he; exact Bool.false_ne_true he
    | monSwitch => rw [hmon.2] at he; exact Bool.false_ne_true he
    | switch =>
      rcases hv with h1 | ⟨p', h1⟩
      · dsimp [bP, coreB, coreU] at h1; omega
      · dsimp [bP, coreB, coreA] at h1; omega
    | scalar k =>
      rcases hv with h1 | h1
      · have := coreB_lt_scalarRoot p; dsimp [bP] at h1; omega
      · have := coreB_lt_scalarRoot p; dsimp [bP] at h1; unfold scalarLeaf scalarRoot at *; omega
  have hc_only : (∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false) →
      ∀ e : BaseE K, ω e = true → cP ∈ G₀.members e → False := fun hall e he hm => by
    have hv := inl_mem_baseMembers_val hn thresh e _ hm
    have hltp := (port18Equiv p).isLt
    cases e with
    | site u =>
      rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
      · have := coreB_lt (port18Equiv.symm u.1); dsimp [cP, coreC] at h1; omega
      · have := coreA_lt (port18Equiv.symm u.1); dsimp [cP, coreC] at h1; omega
      · have hu1 : u.1 = port18Equiv p := Fin.ext (by
          dsimp [cP, coreC] at h1; rw [Equiv.apply_symm_apply] at h1; omega)
        have hfalse : ω (.site u) = false := by
          rcases u with ⟨i, c⟩; dsimp at hu1; subst hu1; exact hall c
        rw [hfalse] at he; exact Bool.false_ne_true he
      · dsimp [cP, coreC, outLabel, siteMainOverhead] at h1; omega
    | monPort p' => rw [hmon.1 p'] at he; exact Bool.false_ne_true he
    | monSwitch => rw [hmon.2] at he; exact Bool.false_ne_true he
    | switch =>
      rcases hv with h1 | ⟨p', h1⟩
      · dsimp [cP, coreC, coreU] at h1; omega
      · have := coreA_lt p'; dsimp [cP, coreC] at h1; omega
    | scalar k =>
      rcases hv with h1 | h1
      · have := coreC_lt_scalarRoot p; dsimp [cP] at h1; omega
      · have := coreC_lt_scalarRoot p; dsimp [cP] at h1; unfold scalarLeaf scalarRoot at *; omega
  have hba_ne : aP ≠ bP := fun h => by
    have := congrArg Fin.val (Sum.inl.inj h); dsimp [aP, bP, coreA, coreB] at this; omega
  have hbc_ne : cP ≠ bP := fun h => by
    have := congrArg Fin.val (Sum.inl.inj h); dsimp [cP, bP, coreC, coreB] at this; omega
  have hac_ne : aP ≠ cP := fun h => by
    have := congrArg Fin.val (Sum.inl.inj h); dsimp [aP, cP, coreA, coreC] at this; omega
  refine ⟨⟨fun hc => ?_, fun ⟨c, hc⟩ => (hmem_of_open c hc).1⟩,
    ⟨fun hc => ?_, fun ⟨c, hc⟩ => (hmem_of_open c hc).2.1⟩,
    ⟨fun hc => ?_, fun ⟨c, hc⟩ => (hmem_of_open c hc).2.2⟩,
    fun hall => hiso bP (hb_only hall)⟩
  · by_contra hn'; push Not at hn'
    exact hba_ne (hiso bP (hb_only fun c => Bool.eq_false_iff.2 (hn' c)) aP hc)
  · by_contra hn'; push Not at hn'
    exact hbc_ne (hiso bP (hb_only fun c => Bool.eq_false_iff.2 (hn' c)) cP hc)
  · by_contra hn'; push Not at hn'
    exact hac_ne (hiso cP (hc_only fun c => Bool.eq_false_iff.2 (hn' c)) aP ((G₀.conn ω).symm' hc))

open scoped Classical in
/-- Alternating connection identity with the core monitors muted. -/
lemma switch_noMon_exact {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) {ω : BaseE K → Bool}
    (hmon : (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false) :
    let G₀ := baseNet hn thresh
    let uV : BaseV n K := .inl ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
    (∀ p : Port18,
      let aP : BaseV n K := .inl ⟨coreA p, (coreA_lt p).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      let bP : BaseV n K := .inl ⟨coreB p, (coreB_lt p).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      (G₀.conn ω uV aP ↔ ω .switch = true) ∧
      (G₀.conn ω uV bP ↔ ω .switch = true ∧ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true)) ∧
    (∀ p₁ p₂ : Port18, p₁ ≠ p₂ →
      let a₁ : BaseV n K := .inl ⟨coreA p₁, (coreA_lt p₁).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      let b₁ : BaseV n K := .inl ⟨coreB p₁, (coreB_lt p₁).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      let a₂ : BaseV n K := .inl ⟨coreA p₂, (coreA_lt p₂).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      let b₂ : BaseV n K := .inl ⟨coreB p₂, (coreB_lt p₂).trans
          (by unfold siteMainOverhead at hn; omega)⟩
      ((if G₀.conn ω a₁ a₂ then (1 : ℝ) else 0) - (if G₀.conn ω a₁ b₂ then 1 else 0) -
       (if G₀.conn ω b₁ a₂ then 1 else 0) + (if G₀.conn ω b₁ b₂ then 1 else 0)) =
      if ω .switch = true ∧ (∀ c : Fin K, ω (.site ⟨port18Equiv p₁, c⟩) = false) ∧
          (∀ c : Fin K, ω (.site ⟨port18Equiv p₂, c⟩) = false) then 1 else 0) := by
  dsimp only
  set G₀ := baseNet hn thresh
  set uV : BaseV n K := .inl ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
  have hu_only : ω .switch = false → ∀ e : BaseE K, ω e = true → uV ∈ G₀.members e → False := by
    intro hsw e he hm
    have hv := inl_mem_baseMembers_val hn thresh e _ hm
    cases e with
    | switch => rw [hsw] at he; exact Bool.false_ne_true he
    | monPort p' => rw [hmon.1 p'] at he; exact Bool.false_ne_true he
    | monSwitch => rw [hmon.2] at he; exact Bool.false_ne_true he
    | site u =>
      rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
      · have := coreB_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
      · have := coreA_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
      · have := coreC_lt (port18Equiv.symm u.1); dsimp [uV, coreU] at h1; omega
      · dsimp [uV, coreU, outLabel, siteMainOverhead] at h1; omega
    | scalar k =>
      rcases hv with h1 | h1
      · have := coreU_lt_scalarRoot; dsimp [uV] at h1; omega
      · have := coreU_lt_scalarRoot; dsimp [uV] at h1; unfold scalarLeaf scalarRoot at *; omega
  have hiso : ∀ (v₀ : BaseV n K),
      (∀ e : BaseE K, ω e = true → v₀ ∈ G₀.members e → False) →
      ∀ v : BaseV n K, G₀.conn ω v₀ v → v = v₀ := fun v₀ hno v hcv => by
    let R : Setoid (BaseV n K) := Setoid.ker fun z => decide (z = v₀)
    have hle : G₀.conn ω ≤ R := Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => by
      have hnx : x ≠ v₀ := fun h => hno e he (h ▸ hx)
      have hny : y ≠ v₀ := fun h => hno e he (h ▸ hy)
      change decide (x = v₀) = decide (y = v₀); simp [hnx, hny]
    have hR := hle hcv
    change decide (v₀ = v₀) = decide (v = v₀) at hR
    simpa using hR.symm
  have ha_only : ∀ p : Port18, ω .switch = false →
      (∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false) →
      ∀ e : BaseE K, ω e = true →
        (Sum.inl ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
          : BaseV n K) ∈
          G₀.members e → False := fun p hsw hall e he hm => by
    have hv := inl_mem_baseMembers_val hn thresh e _ hm
    have hltp := (port18Equiv p).isLt
    cases e with
    | switch => rw [hsw] at he; exact Bool.false_ne_true he
    | monPort p' => rw [hmon.1 p'] at he; exact Bool.false_ne_true he
    | monSwitch => rw [hmon.2] at he; exact Bool.false_ne_true he
    | site u =>
      rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
      · have := coreB_lt (port18Equiv.symm u.1); dsimp [coreA] at h1; omega
      · have hu1 : u.1 = port18Equiv p := Fin.ext (by
          dsimp [coreA] at h1; rw [Equiv.apply_symm_apply] at h1; omega)
        have hfalse : ω (.site u) = false := by
          rcases u with ⟨i, c⟩; dsimp at hu1; subst hu1; exact hall c
        rw [hfalse] at he; exact Bool.false_ne_true he
      · have := (port18Equiv (port18Equiv.symm u.1)).isLt; dsimp [coreA, coreC] at h1; omega
      · dsimp [coreA, outLabel, siteMainOverhead] at h1; omega
    | scalar k =>
      rcases hv with h1 | h1
      · have := coreA_lt_scalarRoot p; dsimp only at h1; omega
      · have := coreA_lt_scalarRoot p; dsimp only at h1; unfold scalarLeaf scalarRoot at *; omega
  constructor
  · intro p
    set aP : BaseV n K := .inl ⟨coreA p, (coreA_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    set bP : BaseV n K := .inl ⟨coreB p, (coreB_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    have hua : ω .switch = true → G₀.conn ω uV aP := fun hsw =>
      Network.conn_of_mem_members (e := .switch) hsw (by simp [G₀, baseNet, baseMembers, uV])
        (by simp [G₀, baseNet, baseMembers, aP])
    have hu_ne_a : aP ≠ uV := fun h => by
      have hval := congrArg Fin.val (Sum.inl.inj h); have hlt := coreA_lt p
      change coreA p = coreU at hval; unfold coreU at hval; omega
    have hu_ne_b : bP ≠ uV := fun h => by
      have hval := congrArg Fin.val (Sum.inl.inj h); have hlt := coreB_lt p
      change coreB p = coreU at hval; unfold coreU at hval; omega
    have hact := port_active_of_noMon hn thresh hmon p
    refine ⟨⟨fun hc => by
        by_contra h0
        exact hu_ne_a (hiso uV (hu_only (Bool.eq_false_iff.2 h0)) aP hc), hua⟩,
      ⟨fun hc => ⟨by
        by_contra h0
        exact hu_ne_b (hiso uV (hu_only (Bool.eq_false_iff.2 h0)) bP hc), by
        by_contra hn'; push Not at hn'
        exact hu_ne_b.symm (hact.2.2.2 (fun c => Bool.eq_false_iff.2 (hn' c)) uV
          ((G₀.conn ω).symm' hc))⟩,
        fun ⟨hsw, hex⟩ => (G₀.conn ω).trans' (hua hsw) ((G₀.conn ω).symm' (hact.1.2 hex))⟩⟩
  · intro p₁ p₂ hne
    set a₁ : BaseV n K := .inl ⟨coreA p₁, (coreA_lt p₁).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    set b₁ : BaseV n K := .inl ⟨coreB p₁, (coreB_lt p₁).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    set a₂ : BaseV n K := .inl ⟨coreA p₂, (coreA_lt p₂).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    set b₂ : BaseV n K := .inl ⟨coreB p₂, (coreB_lt p₂).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    have h1 := port_active_of_noMon hn thresh hmon p₁
    have h2 := port_active_of_noMon hn thresh hmon p₂
    by_cases hact1 : ∃ c : Fin K, ω (.site ⟨port18Equiv p₁, c⟩) = true
    · have hab1 : G₀.conn ω b₁ a₁ := h1.1.2 hact1
      have haa : G₀.conn ω a₁ a₂ ↔ G₀.conn ω b₁ a₂ :=
        ⟨fun h => (G₀.conn ω).trans' hab1 h, fun h => (G₀.conn ω).trans' ((G₀.conn ω).symm' hab1) h⟩
      have hab : G₀.conn ω a₁ b₂ ↔ G₀.conn ω b₁ b₂ :=
        ⟨fun h => (G₀.conn ω).trans' hab1 h, fun h => (G₀.conn ω).trans' ((G₀.conn ω).symm' hab1) h⟩
      have hnot : ¬(ω .switch = true ∧ (∀ c : Fin K, ω (.site ⟨port18Equiv p₁, c⟩) = false) ∧
          (∀ c : Fin K, ω (.site ⟨port18Equiv p₂, c⟩) = false)) := fun h => by
        obtain ⟨c, hc⟩ := hact1; rw [h.2.1 c] at hc; exact Bool.false_ne_true hc
      rw [ite_eq_right hnot]
      by_cases hca : G₀.conn ω b₁ a₂ <;> by_cases hcb : G₀.conn ω b₁ b₂ <;>
        simp [haa, hab, hca, hcb]
    · by_cases hact2 : ∃ c : Fin K, ω (.site ⟨port18Equiv p₂, c⟩) = true
      · have hab2 : G₀.conn ω b₂ a₂ := h2.1.2 hact2
        have haa : G₀.conn ω a₁ a₂ ↔ G₀.conn ω a₁ b₂ :=
          ⟨fun h => (G₀.conn ω).trans' h ((G₀.conn ω).symm' hab2),
           fun h => (G₀.conn ω).trans' h hab2⟩
        have hba : G₀.conn ω b₁ a₂ ↔ G₀.conn ω b₁ b₂ :=
          ⟨fun h => (G₀.conn ω).trans' h ((G₀.conn ω).symm' hab2),
           fun h => (G₀.conn ω).trans' h hab2⟩
        have hnot : ¬(ω .switch = true ∧ (∀ c : Fin K, ω (.site ⟨port18Equiv p₁, c⟩) = false) ∧
            (∀ c : Fin K, ω (.site ⟨port18Equiv p₂, c⟩) = false)) := fun h => by
          obtain ⟨c, hc⟩ := hact2; rw [h.2.2 c] at hc; exact Bool.false_ne_true hc
        rw [ite_eq_right hnot]
        by_cases hca : G₀.conn ω a₁ b₂ <;> by_cases hcb : G₀.conn ω b₁ b₂ <;>
          simp [haa, hba, hca, hcb]
      · push Not at hact1 hact2
        have hall1 : ∀ c : Fin K, ω (.site ⟨port18Equiv p₁, c⟩) = false :=
          fun c => Bool.eq_false_iff.2 (hact1 c)
        have hall2 : ∀ c : Fin K, ω (.site ⟨port18Equiv p₂, c⟩) = false :=
          fun c => Bool.eq_false_iff.2 (hact2 c)
        have hnb1a2 : ¬G₀.conn ω b₁ a₂ := fun hc => by
          have := h1.2.2.2 hall1 a₂ hc
          have hval := congrArg Fin.val (Sum.inl.inj this)
          dsimp [b₁, a₂, coreB, coreA] at hval; have := (port18Equiv p₁).isLt; omega
        have hnb1b2 : ¬G₀.conn ω b₁ b₂ := fun hc => by
          have := h1.2.2.2 hall1 b₂ hc
          have hval := congrArg Fin.val (Sum.inl.inj this)
          dsimp [b₁, b₂, coreB] at hval
          exact hne (port18Equiv.injective (Fin.ext hval.symm))
        have hna1b2 : ¬G₀.conn ω a₁ b₂ := fun hc => by
          have := h2.2.2.2 hall2 a₁ ((G₀.conn ω).symm' hc)
          have hval := congrArg Fin.val (Sum.inl.inj this)
          dsimp [a₁, b₂, coreA, coreB] at hval; have := (port18Equiv p₂).isLt; omega
        have haa_iff : G₀.conn ω a₁ a₂ ↔ ω .switch = true := by
          constructor
          · intro hc
            by_contra h0
            have hne12 : a₂ ≠ a₁ := fun h => by
              have hval := congrArg Fin.val (Sum.inl.inj h)
              dsimp [a₁, a₂, coreA] at hval
              exact hne (port18Equiv.injective (Fin.ext (by omega))).symm
            exact hne12 (hiso a₁ (ha_only p₁ (Bool.eq_false_iff.2 h0) hall1) a₂ hc)
          · intro hsw
            exact Network.conn_of_mem_members (e := .switch) hsw
              (by simp [G₀, baseNet, baseMembers, a₁]) (by simp [G₀, baseNet, baseMembers, a₂])
        cases hsw : ω .switch <;> simp [hnb1a2, hnb1b2, hna1b2, haa_iff, hall1, hall2, hsw]

end Percolation.SiteMain
