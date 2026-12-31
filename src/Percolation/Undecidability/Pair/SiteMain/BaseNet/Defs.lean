/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Rows
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Bounds
public import Percolation.Undecidability.Pair.SiteTrigger.MonitorEdge
public import Percolation.Undecidability.Ruler.Realize.Network

/-!
# The ruler network with scalar leaves and monitors

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Base network definitions -/

/-- Vertices of the completeness base network: `Fin n` terminals plus edge midpoints for
inter-site edges of `rulerGraph`. -/
abbrev BaseV (n K : ℕ) : Type :=
  Fin n ⊕ Sym2 (Σ _i : Fin 18, Fin K)

/-- Hyperedges of the completeness base network. -/
inductive BaseE (K : ℕ) : Type
  | site (u : Σ _i : Fin 18, Fin K)
  | switch
  | monPort (p : Port18)
  | monSwitch
  | scalar (k : Fin siteMainUsedScalars)
deriving DecidableEq

/-- Enumerate the sites, switch, monitors and scalar edges of the base network. -/
instance instFintypeBaseE (K : ℕ) : Fintype (BaseE K) :=
  Fintype.ofEquiv
    ((((Σ _i : Fin 18, Fin K) ⊕ Unit) ⊕ (Port18 ⊕ Unit)) ⊕ Fin siteMainUsedScalars)
    { toFun
        | .inl (.inl (.inl u)) => .site u
        | .inl (.inl (.inr ())) => .switch
        | .inl (.inr (.inl p)) => .monPort p
        | .inl (.inr (.inr ())) => .monSwitch
        | .inr k => .scalar k
      invFun
        | .site u => .inl (.inl (.inl u))
        | .switch => .inl (.inl (.inr ()))
        | .monPort p => .inl (.inr (.inl p))
        | .monSwitch => .inl (.inr (.inr ()))
        | .scalar k => .inr k
      left_inv := fun x => by rcases x with ((u | ⟨⟩) | (p | ⟨⟩)) | k <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Vertex membership of each hyperedge in `baseNet`. -/
noncomputable def baseMembers {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (e : BaseE K) : Finset (BaseV n K) :=
  let RG := rulerGraph K outPortX0 outPortY0 thresh
  match e with
  | .site u =>
      letI := Classical.dec
      let p := port18Equiv.symm u.1
      let core3 : Finset (BaseV n K) :=
        { .inl ⟨coreB p, coreB_lt_n hn p⟩,
          .inl ⟨coreA p, coreA_lt_n hn p⟩,
          .inl ⟨coreC p, coreC_lt_n hn p⟩ }
      let outs : Finset (BaseV n K) :=
        (univ.filter fun l : Fin b => RG.Adj (.inl l) (.inr u)).image fun l =>
          .inl ⟨outLabel l.val, outLabel_lt l.isLt hn⟩
      let mids : Finset (BaseV n K) :=
        (univ.filter fun v : Σ _i : Fin 18, Fin K => RG.Adj (.inr u) (.inr v)).image fun v =>
          .inr s(u, v)
      core3 ∪ outs ∪ mids
  | .switch =>
      {.inl ⟨coreU, coreU_lt_n hn⟩} ∪
      univ.image fun p : Port18 => .inl ⟨coreA p, coreA_lt_n hn p⟩
  | .monPort p =>
      { .inl ⟨coreZ p, coreZ_lt_n hn p⟩,
        .inl ⟨coreB p, coreB_lt_n hn p⟩,
        .inl ⟨coreA p, coreA_lt_n hn p⟩ }
  | .monSwitch =>
      let a0 := port18Equiv.symm 0
      { .inl ⟨coreW, coreW_lt_n hn⟩,
        .inl ⟨coreU, coreU_lt_n hn⟩,
        .inl ⟨coreA a0, coreA_lt_n hn a0⟩ }
  | .scalar k =>
      { .inl ⟨scalarRoot, scalarRoot_lt_n hn⟩,
        .inl ⟨scalarLeaf k.val, scalarLeaf_lt_n hn k⟩ }

/-- Base finite hyperedge network for completeness. -/
noncomputable def baseNet {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) : Network (BaseV n K) (BaseE K) where
  members := baseMembers hn thresh

/-- Terminal embedding `Fin n → BaseV n K`. -/
def baseEmb {n K : ℕ} : Fin n → BaseV n K := Sum.inl

/-- Full bias vector of `baseNet`. -/
noncomputable def baseBias (g : ℕ) (H : ℤ) (K : ℕ) (x : ℝ) : BaseE K → ℝ
  | .site _ => SiteRegister.siteProb K ((exactA g H ((K : ℝ)⁻¹) x) ^ 2)
  | .switch => (exactA g H ((K : ℝ)⁻¹) x) ^ 128
  | .monPort _ => (exactA g H ((K : ℝ)⁻¹) x) ^ 640
  | .monSwitch => (exactA g H ((K : ℝ)⁻¹) x) ^ 640
  | .scalar k => exactScalarVal g H ((K : ℝ)⁻¹) x k.val

/-- Monitor-free bias vector (setting `.monPort` and `.monSwitch` to `0`). -/
noncomputable def baseBiasNoMon (g : ℕ) (H : ℤ) (K : ℕ) (x : ℝ) : BaseE K → ℝ
  | .site _ => SiteRegister.siteProb K ((exactA g H ((K : ℝ)⁻¹) x) ^ 2)
  | .switch => (exactA g H ((K : ℝ)⁻¹) x) ^ 128
  | .monPort _ => 0
  | .monSwitch => 0
  | .scalar k => exactScalarVal g H ((K : ℝ)⁻¹) x k.val

/-- Switch- and monitor-free bias vector (only `.site` and `.scalar` active). -/
noncomputable def baseBiasClean (g : ℕ) (H : ℤ) (K : ℕ) (x : ℝ) : BaseE K → ℝ
  | .site _ => SiteRegister.siteProb K ((exactA g H ((K : ℝ)⁻¹) x) ^ 2)
  | .switch => 0
  | .monPort _ => 0
  | .monSwitch => 0
  | .scalar k => exactScalarVal g H ((K : ℝ)⁻¹) x k.val

/-! ### Bias validity and total-variation shifts between bias variants -/

/-- Every bias of the base network lies in the unit interval. -/
theorem isBias_baseBias {g K : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IsBias (baseBias g H K x) := by
  set s : ℝ := (K : ℝ)⁻¹
  have hs0 : 0 < s := inv_pos.2 (Nat.cast_pos.2 hK)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have ha0 : 0 < exactA g H s x := by
    unfold exactA
    have hH' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    positivity
  have ha1 : exactA g H s x < 1 :=
    (exactA_le_small hg hH ⟨hs0.le, hs1⟩ ⟨hx0.le, hx1⟩).trans_lt (by norm_num)
  have ht0 : 0 < (exactA g H s x) ^ 2 := sq_pos_of_pos ha0
  have ht1 : (exactA g H s x) ^ 2 < 1 := by nlinarith
  intro e
  cases e with
  | site _ =>
    exact ⟨SiteRegister.siteProb_nonneg ht0.le ht1.le, SiteRegister.siteProb_le_one ht1.le⟩
  | switch => exact ⟨pow_nonneg ha0.le _, pow_le_one₀ ha0.le ha1.le⟩
  | monPort _ => exact ⟨pow_nonneg ha0.le _, pow_le_one₀ ha0.le ha1.le⟩
  | monSwitch => exact ⟨pow_nonneg ha0.le _, pow_le_one₀ ha0.le ha1.le⟩
  | scalar k => exact exactScalarVal_mem_Icc hg hH ⟨hs0.le, hs1⟩ ⟨hx0.le, hx1⟩ k.val

/-- Muting the monitors preserves admissibility of the biases. -/
theorem isBias_baseBiasNoMon {g K : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IsBias (baseBiasNoMon g H K x) := by
  have hb := isBias_baseBias hg hH hK hx0 hx1
  intro e; cases e with
  | monPort _ | monSwitch => exact ⟨le_rfl, zero_le_one⟩
  | site u => exact hb (.site u)
  | switch => exact hb .switch
  | scalar k => exact hb (.scalar k)

/-- The base biases remain admissible with all monitors and the switch muted. -/
theorem isBias_baseBiasClean {g K : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IsBias (baseBiasClean g H K x) := by
  have hb := isBias_baseBias hg hH hK hx0 hx1
  intro e; cases e with
  | switch | monPort _ | monSwitch => exact ⟨le_rfl, zero_le_one⟩
  | site u => exact hb (.site u)
  | scalar k => exact hb (.scalar k)

private lemma sum_abs_baseBias_sub_noMon (g : ℕ) (H : ℤ) (K : ℕ) {x : ℝ}
    (hH : 1 ≤ H) (hx0 : 0 ≤ x) :
    ∑ e : BaseE K, |baseBias g H K x e - baseBiasNoMon g H K x e| =
      19 * (exactA g H ((K : ℝ)⁻¹) x) ^ 640 := by
  have ha0 : 0 ≤ exactA g H ((K : ℝ)⁻¹) x := exactA_nonneg hH (inv_nonneg.2 (Nat.cast_nonneg K)) hx0
  have heq : (∑ e : BaseE K, |baseBias g H K x e - baseBiasNoMon g H K x e|) =
      (∑ p : Port18, (exactA g H ((K : ℝ)⁻¹) x) ^ 640) + (exactA g H ((K : ℝ)⁻¹) x) ^ 640 := by
    let S : Finset (BaseE K) := insert BaseE.monSwitch (univ.image BaseE.monPort)
    have hzero : ∀ e ∈ (univ : Finset (BaseE K)), e ∉ S →
        |baseBias g H K x e - baseBiasNoMon g H K x e| = 0 := fun e _ he => by
      cases e with
      | monPort p => exact absurd (mem_insert_of_mem (mem_image_of_mem _ (mem_univ p))) he
      | monSwitch => exact absurd (mem_insert_self _ _) he
      | _ => simp [baseBias, baseBiasNoMon]
    rw [← sum_subset (subset_univ S) hzero]
    have hns : BaseE.monSwitch ∉ univ.image (BaseE.monPort (K := K)) := by simp
    rw [sum_insert hns, add_comm, sum_image (fun _ _ _ _ h => by injection h)]
    simp [baseBias, baseBiasNoMon, abs_of_nonneg (pow_nonneg ha0 640)]
  rw [heq, sum_const, card_univ, card_port18]; norm_num; ring

private lemma sum_abs_baseBias_sub_clean (g : ℕ) (H : ℤ) (K : ℕ) {x : ℝ}
    (hH : 1 ≤ H) (hx0 : 0 ≤ x) :
    ∑ e : BaseE K, |baseBias g H K x e - baseBiasClean g H K x e| =
      (exactA g H ((K : ℝ)⁻¹) x) ^ 128 + 19 * (exactA g H ((K : ℝ)⁻¹) x) ^ 640 := by
  have ha0 : 0 ≤ exactA g H ((K : ℝ)⁻¹) x := exactA_nonneg hH (inv_nonneg.2 (Nat.cast_nonneg K)) hx0
  let S : Finset (BaseE K) := insert BaseE.switch (insert BaseE.monSwitch (univ.image
      BaseE.monPort))
  have hzero : ∀ e ∈ (univ : Finset (BaseE K)), e ∉ S →
      |baseBias g H K x e - baseBiasClean g H K x e| = 0 := fun e _ he => by
    cases e with
    | switch => exact absurd (mem_insert_self _ _) he
    | monSwitch => exact absurd (mem_insert_of_mem (mem_insert_self _ _)) he
    | monPort p =>
      exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ p)))) he
    | _ => simp [baseBias, baseBiasClean]
  rw [← sum_subset (subset_univ S) hzero]
  have h1 : BaseE.switch ∉ insert BaseE.monSwitch (univ.image (BaseE.monPort (K := K))) := by simp
  have h2 : BaseE.monSwitch ∉ univ.image (BaseE.monPort (K := K)) := by simp
  rw [sum_insert h1, sum_insert h2, sum_image (fun _ _ _ _ h => by injection h)]
  simp only [baseBias, baseBiasClean, sub_zero, abs_of_nonneg (pow_nonneg ha0 128),
    abs_of_nonneg (pow_nonneg ha0 640), sum_const, card_univ, card_port18, nsmul_eq_mul]
  norm_num; ring

/-- Cost of muting the monitors for an arbitrary event. -/
theorem abs_baseBias_bernProb_sub_noMon {g K : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (A : Set (BaseE K → Bool)) :
    |bernProb (baseBias g H K x) A - bernProb (baseBiasNoMon g H K x) A| ≤
      19 * (exactA g H ((K : ℝ)⁻¹) x) ^ 640 := by
  rw [← sum_abs_baseBias_sub_noMon g H K hH hx0.le]
  exact abs_bernProb_sub_bernProb_le (isBias_baseBias hg hH hK hx0 hx1)
    (isBias_baseBiasNoMon hg hH hK hx0 hx1) A

/-- Cost of muting the monitors and switch for an arbitrary event. -/
theorem abs_baseBias_bernProb_sub_clean {g K : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (A : Set (BaseE K → Bool)) :
    |bernProb (baseBias g H K x) A - bernProb (baseBiasClean g H K x) A| ≤
      (exactA g H ((K : ℝ)⁻¹) x) ^ 128 + 19 * (exactA g H ((K : ℝ)⁻¹) x) ^ 640 := by
  rw [← sum_abs_baseBias_sub_clean g H K hH hx0.le]
  exact abs_bernProb_sub_bernProb_le (isBias_baseBias hg hH hK hx0 hx1)
    (isBias_baseBiasClean hg hH hK hx0 hx1) A

end Percolation.SiteMain
