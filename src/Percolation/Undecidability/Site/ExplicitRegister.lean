/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Classes.Sound
public import Percolation.Undecidability.Site.Network.Law
public import Percolation.Undecidability.Site.Rows

/-!
# The register of 312 terminals for site percolation, with explicit constants

`siteRegister` is the register of `156` ports for the laws of site percolation, that is, for the
laws of all networks with roads and ferries, as data for an algorithm: the numbers of the terminals
(`SiteRows.number`), the rows of `SiteRows.high` and `SiteRows.low` with `t = T ^ 1024`, and the
constants. `siteRegister_isFor` says that these data describe a register for the class `siteLaws`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

namespace SiteRows

open SiteRegister

/-- The number of a terminal of the register. -/
def number (x : RegTerminal) : ℕ :=
  2 * (39 * x.1.1 + 13 * x.1.2.1 + x.1.2.2.val) + if x.2 then 1 else 0

/-- The numbers are less than `312`. -/
theorem number_lt (x : RegTerminal) : number x < 312 := by
  have h₁ := x.1.1.isLt
  have h₂ := x.1.2.1.isLt
  have h₃ := x.1.2.2.val_lt
  unfold number
  split_ifs <;> omega

/-- Different terminals have different numbers. -/
theorem number_injective : Function.Injective number := by
  rintro ⟨⟨g, c, r⟩, b⟩ ⟨⟨g', c', r'⟩, b'⟩ h
  have h₁ := c.isLt
  have h₂ := c'.isLt
  have h₃ := r.val_lt
  have h₄ := r'.val_lt
  simp only [number] at h
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
      first | rfl | omega
  subst hb
  have h₅ : 39 * (g : ℕ) + 13 * c + r.val = 39 * g' + 13 * c' + r'.val := by omega
  obtain rfl : g = g' := Fin.ext (by omega)
  obtain rfl : c = c' := Fin.ext (by omega)
  obtain rfl : r = r' := ZMod.val_injective 13 (by omega)
  rfl

end SiteRows

open SiteRegister SiteRows

/-- **The register for site percolation**, as data: `312` terminals, and the scale `t = T ^ 1024`.
The precise rows have the order `2 ^ 30`, and a row with the target `t ^ e` has the order
`1024 e + 512`. -/
def siteRegister : RegisterData where
  size := 312
  rows := high.map (fun r => (r.toRow number 1024, 2 ^ 30)) ++
    low.map fun q => (q.1.toRow number 1024, 1024 * q.2 + 512)
  order := 2 ^ 30
  degree := 160
  loss := 4096
  const := 8 * 10 ^ 7
  threshold := 2

/-- A statement about all rows of `siteRegister` is a statement about the two lists. -/
private theorem forall_mem_rows {Q : RegisterRow × ℕ → Prop} : (∀ q ∈ siteRegister.rows, Q q) ↔
    (∀ r ∈ high, Q (r.toRow number 1024, 2 ^ 30)) ∧
      ∀ q ∈ low, Q (q.1.toRow number 1024, 1024 * q.2 + 512) := by
  simp only [siteRegister, List.forall_mem_append, List.forall_mem_map]

/-- `√(T ^ 1024) = T ^ 512`. -/
private theorem sqrt_pow_eq {T : ℝ} (hT : 0 ≤ T) : √(T ^ 1024) = T ^ 512 := by
  rw [show T ^ 1024 = (T ^ 512) ^ 2 by rw [← pow_mul], Real.sqrt_sq (pow_nonneg hT _)]

/-- **Soundness**: small rows of the numbered register force `1 / s` to be near an integer. -/
private theorem siteRegister_sound {n : ℕ} {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (siteLaws (Fin n))) {o : ℕ} (ho : o + 312 ≤ n) {s T : ℝ} (hT : 0 < T)
    (hT₂ : 2 * T ≤ 1) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hhigh : ∀ r ∈ high, |(r.toRow number 1024).value s T fun l => connReading μ (shiftPairs o l)| ≤
      T ^ 2 ^ 30)
    (hlow : ∀ q ∈ low, |(q.1.toRow number 1024).value s T fun l =>
      connReading μ (shiftPairs o l)| ≤ T ^ (1024 * q.2 + 512)) :
    ∃ k : ℕ, |s⁻¹ - k| ≤ 8 * 10 ^ 7 * T * s⁻¹ ^ 4096 := by
  set ν := lawComap (fun a => (⟨o + number a, by have := number_lt a; omega⟩ : Fin n)) μ
  have hν : ν ∈ closure (finiteImageLaws (Setoid RegTerminal)) :=
    closure_siteLaws_subset_closure_finiteImageLaws _ (lawComap_mem_closure_siteLaws _ hμ)
  have hT' : T ≤ 1 / 2 := by linarith
  have ht : T ^ 1024 < 1 / 2 ^ 156 := by
    calc T ^ 1024 ≤ (1 / 2) ^ 1024 := pow_le_pow_left₀ hT.le hT' _
      _ < (1 / 2) ^ 156 := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 156 := one_div_pow _ _
  have hreg : IsRegisterLaw ν s (T ^ 1024) ((T ^ 1024) ^ precision) (√(T ^ 1024)) := by
    refine (isRegisterLaw_iff_rows (PosetLaws.Laws.sum_eq_one_of_mem_closure hν)).2
      ⟨fun r hr => ?_, fun q hq => ?_⟩
    · rw [← FormulaRow.value_toRow number_lt ho, ← pow_mul]
      refine (hhigh r hr).trans_eq (congrArg (T ^ ·) ?_)
      norm_num [precision]
    · rw [← FormulaRow.value_toRow number_lt ho, sqrt_pow_eq hT.le]
      refine (hlow q hq).trans ?_
      rw [pow_add, pow_mul, mul_comm]
      have : 0 ≤ T ^ 512 * (T ^ 1024) ^ q.2 := by positivity
      linarith
  obtain ⟨k, -, hk⟩ := exists_nat_of_isRegisterLaw hν (pow_pos hT _) ht hs hs₁ hreg
  refine ⟨k, hk.trans_eq ?_⟩
  have h₁ : (T ^ 1024) ^ ((1 : ℝ) / 1024) = T := by
    have h₂ := Real.pow_rpow_inv_natCast hT.le (n := 1024) (by norm_num)
    rwa [Nat.cast_ofNat, ← one_div] at h₂
  rw [h₁]

/-- **Witnesses**: the register can store every positive integer. -/
private theorem siteRegister_witness {k : ℕ} (hk : 0 < k) : ∃ K T₁ : ℝ, 0 < T₁ ∧
    ∀ T : ℝ, 0 < T → T < T₁ → ∃ ρ ∈ siteLaws (Fin 312),
      (∀ r ∈ high, |(r.toRow number 1024).value (k : ℝ)⁻¹ T (connReading ρ)| ≤
        K * T ^ (2 ^ 30 + 1)) ∧
      ∀ q ∈ low, |(q.1.toRow number 1024).value (k : ℝ)⁻¹ T (connReading ρ)| ≤
        K * T ^ (1024 * q.2 + 512 + 1) := by
  obtain ⟨C, t₁, ht₁, hC⟩ := exists_mem_siteLaws_isRegisterLaw hk
  refine ⟨6 * max C 0, min t₁ 1, lt_min ht₁ one_pos, fun T hT hTT => ?_⟩
  obtain ⟨hT₁, hT1⟩ := lt_min_iff.1 hTT
  obtain ⟨ν, hν, hreg⟩ := hC (T ^ 1024) (pow_pos hT _)
    ((pow_le_of_le_one hT.le hT1.le (by norm_num)).trans_lt hT₁)
  obtain ⟨hh, hl⟩ := (isRegisterLaw_iff_rows (sum_eq_one_of_mem_siteLaws hν)).1 hreg
  -- the law on the numbered terminals
  let f : RegTerminal → Fin 312 := fun a => ⟨number a, number_lt a⟩
  have hf : Function.Injective f := fun a b h => number_injective (congrArg Fin.val h)
  let e : Fin 312 → RegTerminal := Function.invFun f
  have hρ : lawComap (fun a => (⟨0 + number a, by have := number_lt a; omega⟩ : Fin 312))
      (lawComap e ν) = ν := by
    have h₁ : (fun a => (⟨0 + number a, by have := number_lt a; omega⟩ : Fin 312)) = f :=
      funext fun a => Fin.ext (Nat.zero_add _)
    rw [h₁, ← lawComap_comp, Function.invFun_comp hf, lawComap_id]
  have hval (r : FormulaRow RegTerminal) :
      (r.toRow number 1024).value (k : ℝ)⁻¹ T (connReading (lawComap e ν)) =
        r.eval (k : ℝ)⁻¹ (T ^ 1024) ν := by
    have h₁ := FormulaRow.value_toRow (o := 0) (w := 1024) number_lt le_rfl r (k : ℝ)⁻¹ T
      (lawComap e ν)
    simpa only [shiftPairs_zero, hρ] using h₁
  refine ⟨lawComap e ν, lawComap_mem_siteLaws _ hν, fun r hr => ?_, fun q hq => ?_⟩
  · rw [hval, abs_nonpos_iff.1 (hh r hr), abs_zero]
    positivity
  · rw [hval]
    refine (hl q hq).trans ?_
    calc 6 * (C * T ^ 1024 * (T ^ 1024) ^ q.2)
        ≤ 6 * (max C 0 * T ^ 1024 * (T ^ 1024) ^ q.2) := by
          gcongr
          exact le_max_left _ _
      _ = 6 * max C 0 * T ^ (1024 * q.2 + 1024) := by
          rw [pow_add, pow_mul]
          ring
      _ ≤ 6 * max C 0 * T ^ (1024 * q.2 + 512 + 1) := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one hT.le hT1.le (by omega)

/-- **The data `siteRegister` describe a register** for the laws of site percolation. -/
theorem siteRegister_isFor : siteRegister.IsFor (fun n => siteLaws (Fin n)) fun _ => 0 where
  labels := forall_mem_rows.2 ⟨fun _ _ => FormulaRow.lt_of_mem_toRow number_lt,
    fun _ _ => FormulaRow.lt_of_mem_toRow number_lt⟩
  degree_le := forall_mem_rows.2
    ⟨fun r hr m hm => (FormulaRow.degree_of_mem_toRow (degree_le_of_mem_high r hr) m hm).1,
      fun q hq m hm => (FormulaRow.degree_of_mem_toRow (degree_le_of_mem_low q hq).2 m hm).1⟩
  scale_le := forall_mem_rows.2
    ⟨fun r hr m hm => (FormulaRow.degree_of_mem_toRow (degree_le_of_mem_high r hr) m hm).2.trans
        (by norm_num),
      fun q hq m hm => (FormulaRow.degree_of_mem_toRow (degree_le_of_mem_low q hq).2 m hm).2.trans
        (Nat.le_add_right _ _)⟩
  order_le := forall_mem_rows.2 ⟨fun _ _ => le_rfl, fun q hq => by
    have := (degree_le_of_mem_low q hq).1
    change 1024 * q.2 + 512 ≤ 2 ^ 30
    omega⟩
  order_pos := by norm_num [siteRegister]
  const_pos := by norm_num [siteRegister]
  outer_le _ := Nat.zero_le _
  subset _ := subset_closure.trans (closure_siteLaws_subset_closure_finiteImageLaws _)
  sound hμ o ho s T hT hT₂ hs hs₁ _ hrows := by
    obtain ⟨h₁, h₂⟩ := forall_mem_rows.1 hrows
    obtain ⟨k, hk⟩ := siteRegister_sound hμ ho hT (by simpa [siteRegister] using hT₂) hs hs₁ h₁ h₂
    exact ⟨k, hk.trans_eq (by
      simp only [siteRegister, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat])⟩
  witness k hk := by
    obtain ⟨K, T₁, hT₁, h⟩ := siteRegister_witness hk
    refine ⟨K, T₁, hT₁, fun T hT hTT => ?_⟩
    obtain ⟨ρ, hρ, h₁, h₂⟩ := h T hT hTT
    exact ⟨ρ, hρ, forall_mem_rows.2 ⟨h₁, h₂⟩⟩
  joint ι _ hq _ hρ := witnessLaw_mem_siteLaws ι hq hρ

end Percolation
