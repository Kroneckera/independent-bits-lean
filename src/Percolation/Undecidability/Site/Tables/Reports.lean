/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Tables.Basic
public import Percolation.Undecidability.Site.Tables.Exhaustion

/-!
# Localized reports

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A *triple* (`IsTriple`) is a centre `J₀` with three local tests `J a` on the same ports, whose
events are those of `J₀` together with a bit `S a`. The two instances are the matching bits of two
groups over their collapse and the sign bits of a port over the collapse of its opponent. The
localized bits are `loc (J a) - loc J₀`.

On the ports of the centre the exact reports exhaust the display `1 - loc J₀`. This gives the means
of the localized bits and shows that the three bits add up to the display
(`IsTriple.abs_EH_bit_sub_le`, `IsTriple.EH_defect_le`). On a larger pattern the event of a test is
only an upper bound of the localized test. But on an event where the centre fails and exactly the
bit `a` is present, the two other localized bits vanish by persistence, and the sum forces the
localized bit `a` to be one. So the localized bits read the exact reports on every pattern
(`IsTriple.reads`, `Fields.reads_m`, `Fields.reads_b`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister

/-- The centre `J₀` fails and among the three bits `S` exactly the bit `a` is present. -/
def exactReport (J₀ : LocalTest) (S : Fin 3 → Set (Setoid RegTerminal)) (a : Fin 3) :
    Set (Setoid RegTerminal) :=
  {π | π ∉ J₀.event ∧ ∀ b, π ∈ S b ↔ b = a}

/-- A centre `J₀` with three reports `J a` that are read on the same ports: the event of `J a` is
the event of `J₀` together with the bit `S a`. -/
structure IsTriple (J₀ : LocalTest) (J : Fin 3 → LocalTest)
    (S : Fin 3 → Set (Setoid RegTerminal)) : Prop where
  admissible₀ : J₀.Admissible
  admissible : ∀ a, (J a).Admissible
  active_eq : ∀ a, (J a).active = J₀.active
  event_eq : ∀ a, (J a).event = J₀.event ∪ S a

/-- The matching bits of two groups over the collapse of one of them. -/
theorem isTriple_matched {g g' : Fin 4} (h : g ≠ g') :
    IsTriple (.collapse₂ g g') (.matched g g') (matching g g') :=
  ⟨h, fun _ => h, fun _ => rfl, fun _ => rfl⟩

/-- The sign bits of a port over the collapse of its opponent. -/
theorem isTriple_signed {x : Port} {g : Fin 4} (h : Opponent x g) :
    IsTriple (.centered x g) (.signed x g) (signBit x g) :=
  ⟨h, fun _ => h, fun _ => rfl, fun _ => rfl⟩

namespace IsTriple

open Setup

variable {σ : Setup} {F : σ.Fields} {J₀ : LocalTest} {J : Fin 3 → LocalTest}
  {S R : Fin 3 → Set (Setoid RegTerminal)} {A : Finset Port} {c : ℝ} {w : Fin 3 → ℝ}

/-- The localized centre lies below the three localized tests. -/
theorem loc_le (h : IsTriple J₀ J S) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.loc J₀ ω ≤ F.loc (J a) ω :=
  F.loc_mono J₀ (J a) (h.active_eq a).symm (h.event_eq a ▸ Set.subset_union_left) ω

/-- The localized bits have values in `[0, 1]`. -/
theorem bit_mem_Icc (h : IsTriple J₀ J S) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.loc (J a) ω - F.loc J₀ ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (h.loc_le a ω), (sub_le_self _ (F.loc_mem_Icc h.admissible₀ ω).1).trans
    (F.loc_mem_Icc (h.admissible a) ω).2⟩

/-- The localized bits are Lipschitz tests on every pattern that contains their ports. -/
theorem isLipTest_bit (h : IsTriple J₀ J S) (hA : J₀.active ⊆ A) (a : Fin 3) :
    σ.IsLipTest A (σ.t ^ 900) 2 fun ω => F.loc (J a) ω - F.loc J₀ ω :=
  (F.isTest_loc (h.admissible a) ((h.active_eq a).trans_subset hA)).sub
    (F.isTest_loc h.admissible₀ hA)

/-- Exact reports exclude the centre and the other bits. -/
theorem disjoint_event (h : IsTriple J₀ J S) {Q : Set (Setoid RegTerminal)} {a b : Fin 3}
    (hQ : Q ⊆ exactReport J₀ S a) (hb : b ≠ a) : Disjoint Q (J b).event := by
  rw [Set.disjoint_left, h.event_eq b]
  exact fun π hπ hπ' => hπ'.elim (hQ hπ).1 fun hS => hb (((hQ hπ).2 b).1 hS)

/-! ### The defect -/

variable (F J₀ J) in
/-- The three localized bits add up to the display of the centre, up to this defect. -/
def defect (ω : Fin σ.n → Bool) : ℝ :=
  |∑ a, (F.loc (J a) ω - F.loc J₀ ω) - (1 - F.loc J₀ ω)|

/-- Transfer for the defect. -/
theorem abs_EP_defect_sub_EH_le (h : IsTriple J₀ J S) (ht : σ.t ≤ 1 / 1000)
    (hA : J₀.active ⊆ A) :
    |σ.EP A (defect F J₀ J) - σ.EH (defect F J₀ J)| ≤ 12 * σ.t ^ 500 := by
  have hc := σ.convex_setOf_isTest A (σ.t ^ 900)
  obtain ⟨φ, hφ, eφ⟩ : ∃ φ, σ.IsTest A (σ.t ^ 900) φ ∧ ∀ ω, 3 * φ ω = ∑ a, F.loc (J a) ω :=
    ⟨_, hc.sum_mem (t := univ) (w := fun _ => (1 / 3 : ℝ)) (z := fun a => F.loc (J a))
      (fun _ _ => by norm_num) (by simp) fun a _ =>
        F.isTest_loc (h.admissible a) ((h.active_eq a).trans_subset hA),
      fun ω => by rw [Finset.sum_apply, mul_sum]; exact sum_congr rfl fun a _ => by simp⟩
  obtain ⟨ψ, hψ, eψ⟩ : ∃ ψ, σ.IsTest A (σ.t ^ 900) ψ ∧ ∀ ω, 3 * ψ ω = 1 + 2 * F.loc J₀ ω :=
    ⟨_, hc (IsTest.const ⟨zero_le_one, le_rfl⟩ (pow_nonneg σ.t_pos.le _) :
      σ.IsTest A (σ.t ^ 900) fun _ => 1) (F.isTest_loc h.admissible₀ hA)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num),
      fun ω => by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring⟩
  have h₁ := (hφ.isLipTest.abs_sub_div_two hψ.isLipTest).abs_EP_sub_EH_le ht
  have e : defect F J₀ J = fun ω => 6 * (|φ ω - ψ ω| / 2) := funext fun ω => by
    have e' : ∑ a, (F.loc (J a) ω - F.loc J₀ ω) - (1 - F.loc J₀ ω) = 3 * (φ ω - ψ ω) := by
      rw [mul_sub, eφ, eψ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
      ring
    rw [defect, e', abs_mul, abs_of_pos three_pos]
    ring
  rw [e, EP_const_mul, EH_const_mul, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
  linarith

/-! ### The exact reports on the ports of the centre -/

/-- On the ports of the centre the localized bits are read from the exact reports up to a tiny
error. -/
private theorem EP_ev_mul_abs_bit_sub_le (h : IsTriple J₀ J S) (ht : σ.t ≤ 1 / 1000)
    {Q : Set (Setoid RegTerminal)} {a : Fin 3} (hQ : Q ⊆ exactReport J₀ S a) (b : Fin 3) :
    σ.EP J₀.active (fun ω => σ.ev Q ω * |F.loc (J b) ω - F.loc J₀ ω - if a = b then 1 else 0|) ≤
      2 * σ.t ^ 500 := by
  have h₁ := F.EP_abs_loc_sub_ev_le ht (h.admissible b)
  rw [h.active_eq b] at h₁
  rw [two_mul]
  refine ((EP_mono fun ω => ?_).trans_eq (EP_add _ _)).trans
    (add_le_add h₁ (F.EP_abs_loc_sub_ev_le ht h.admissible₀))
  by_cases hω : σ.f ω ∈ Q
  · obtain ⟨h₂, h₃⟩ := hQ hω
    have e : σ.ev (J b).event ω = if a = b then 1 else 0 := by
      split_ifs with hab
      · exact ev_of_mem (h.event_eq b ▸ Or.inr ((h₃ b).2 hab.symm))
      · exact ev_of_notMem (Set.disjoint_left.1 (h.disjoint_event hQ (Ne.symm hab)) hω)
    rw [ev_of_mem hω, one_mul, e, ev_of_notMem h₂, sub_zero, sub_right_comm]
    exact abs_sub _ _
  · rw [ev_of_notMem hω, zero_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

section Own

variable (h : IsTriple J₀ J S) (ht : σ.t ≤ 1 / 1000000) (hR : ∀ a, R a ⊆ exactReport J₀ S a)
  (hw : ∑ a, w a = 1) (hm : ∀ a, |σ.EP J₀.active (σ.ev (R a)) - c * w a| ≤ 5 * √σ.t)
  (hd : σ.EP J₀.active (σ.ev J₀.eventᶜ) ≤ c + 6 * √σ.t)

include h ht hR hw hm hd

/-- The exact reports exhaust the display of the centre. -/
private theorem exhausts :
    σ.Exhausts J₀.active univ R (fun a => c * w a) (7 * √σ.t) fun ω => 1 - F.loc J₀ ω where
  disjoint a _ b _ hab := Set.disjoint_left.2 fun _ h₁ h₂ =>
    hab (((hR b h₂).2 a).1 (((hR a h₁).2 a).2 rfl))
  abs_sub_le a _ := hm a
  le_sum := by
    have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
    have h₁ := (abs_le.1 ((abs_EP_sub_le (F.loc J₀) (σ.ev J₀.event)).trans
      (F.EP_abs_loc_sub_ev_le ht' h.admissible₀))).1
    rw [EP_ev_compl ht'] at hd
    rw [EP_one_sub ht', ← mul_sum, hw, mul_one]
    linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]
  one_sub_le a _ := by
    simp only [sub_sub_cancel]
    linarith [F.EP_ev_mul_loc_le (ht.trans (by norm_num)) h.admissible₀ J₀.active
      (Set.disjoint_left.2 fun _ hπ => (hR a hπ).1), pow_pos σ.t_pos 500]

/-- **The means of the localized bits.** -/
theorem abs_EH_bit_sub_le (b : Fin 3) :
    |σ.EH (fun ω => F.loc (J b) ω - F.loc J₀ ω) - c * w b| ≤ 45 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₁ := (h.exhausts (F := F) ht hR hw hm hd).abs_EH_sub_le ht
    (ε := fun a => if a = b then 1 else 0) (n := 1) (κ' := 2 * σ.t ^ 500)
    ⟨by simpa using h.isLipTest_bit subset_rfl b, h.bit_mem_Icc b,
      fun a => by split_ifs <;> simp, fun a _ => by
        simpa using h.EP_ev_mul_abs_bit_sub_le ht' (hR a) b⟩
    fun ω => sub_le_sub_right (F.loc_mem_Icc (h.admissible b) ω).2 _
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, card_univ,
    Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] at h₁
  linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]

/-- **The localized bits add up to the display of the centre.** -/
theorem EH_defect_le : σ.EH (defect F J₀ J) ≤ 81 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₀ : ∀ ω, 0 ≤ defect F J₀ J ω := fun ω => abs_nonneg _
  have h₁ := (h.exhausts (F := F) ht hR hw hm hd).abs_EP_sub_le ht (ε := fun _ => 0)
    (f := fun ω => 2⁻¹ * defect F J₀ J ω) (κ' := 7 * σ.t ^ 500)
    (fun ω => mul_nonneg (by norm_num) (h₀ ω)) (fun ω => ?_) (by simp) fun a _ => ?_
  · simp only [zero_mul, sum_const_zero, sub_zero, EP_const_mul, card_univ, Fintype.card_fin,
      Nat.cast_ofNat] at h₁
    linarith [(abs_le.1 h₁).2, (abs_le.1 (h.abs_EP_defect_sub_EH_le (F := F) ht' subset_rfl)).1,
      pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]
  · -- the defect is at most twice the display
    have h₂ := fun a => h.bit_mem_Icc (F := F) a ω
    have h₃ := fun a => (F.loc_mem_Icc (h.admissible a) ω).2
    have h₄ := (F.loc_mem_Icc h.admissible₀ ω).2
    have h₅ : defect F J₀ J ω ≤ 2 * (1 - F.loc J₀ ω) := by
      rw [defect, Fin.sum_univ_three, abs_le]
      constructor <;> linarith [(h₂ 0).1, (h₂ 1).1, (h₂ 2).1, h₃ 0, h₃ 1, h₃ 2]
    linarith
  · -- on the report `a` all localized bits and the display have their values
    have h₂ := sum_le_card_nsmul univ _ _ fun b _ =>
      h.EP_ev_mul_abs_bit_sub_le (F := F) ht' (hR a) b
    have h₃ := F.EP_ev_mul_loc_le ht' h.admissible₀ J₀.active
      (Set.disjoint_left.2 fun _ hπ => (hR a hπ).1)
    rw [← EP_finset_sum, card_univ, Fintype.card_fin] at h₂
    refine (EP_mono fun ω => ?_).trans ((EP_add _ _).trans_le ((add_le_add h₂ h₃).trans_eq
      (by ring)))
    rw [sub_zero, ← mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (σ.ev_nonneg _ ω)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (h₀ ω))]
    have h₄ := (F.loc_mem_Icc h.admissible₀ ω).1
    have h₅ : defect F J₀ J ω ≤
        ∑ b, |F.loc (J b) ω - F.loc J₀ ω - if a = b then 1 else 0| + F.loc J₀ ω := by
      have e : ∑ b, (F.loc (J b) ω - F.loc J₀ ω) - (1 - F.loc J₀ ω) =
          ∑ b, (F.loc (J b) ω - F.loc J₀ ω - if a = b then 1 else 0) + F.loc J₀ ω := by
        rw [sum_sub_distrib _ fun b => if a = b then (1 : ℝ) else 0, sum_ite_eq,
          ite_eq_left (mem_univ a)]
        ring
      rw [defect, e]
      refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_of_nonneg h₄).le)
    linarith [h₀ ω]

end Own

/-! ### The exact reports on larger patterns -/

/-- The bit `b` against the defect, on an exact report `a`. -/
private theorem abs_bit_sub_le {x : Fin 3 → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hx : ∀ b, x b - y ∈ Set.Icc 0 1) (a b : Fin 3) : |x b - y - if a = b then 1 else 0| ≤
      |∑ b, (x b - y) - (1 - y)| + y + ∑ b ∈ univ.erase a, x b := by
  have h₀ := add_sum_erase univ (fun b => x b - y) (mem_univ a)
  have h₁ := neg_abs_le (∑ b, (x b - y) - (1 - y))
  have h₂ : ∑ b ∈ univ.erase a, (x b - y) ≤ ∑ b ∈ univ.erase a, x b :=
    sum_le_sum fun b _ => sub_le_self _ hy
  split_ifs with hab
  · subst hab
    rw [abs_of_nonpos (sub_nonpos.2 (hx a).2)]
    linarith
  · have h₃ := single_le_sum (fun b _ => (hx b).1) (mem_erase.2 ⟨Ne.symm hab, mem_univ b⟩)
    rw [sub_zero, abs_of_nonneg (hx b).1]
    linarith [abs_nonneg (∑ b, (x b - y) - (1 - y))]

/-- **The localized bits read the exact reports** on every pattern that contains the ports of the
centre. -/
theorem reads (h : IsTriple J₀ J S) (ht : σ.t ≤ 1 / 1000000)
    (hd : σ.EH (defect F J₀ J) ≤ 81 * √σ.t) (hA : J₀.active ⊆ A) {I : Type*} {s : Finset I}
    {Q : I → Set (Setoid RegTerminal)} {a : I → Fin 3} (hQ : ∀ i ∈ s, Q i ⊆ exactReport J₀ S (a i))
    (b : Fin 3) :
    σ.Reads A s Q (82 * √σ.t) 1 (fun ω => F.loc (J b) ω - F.loc J₀ ω)
      fun i => if a i = b then 1 else 0 where
  isLipTest := by simpa using h.isLipTest_bit hA b
  mem_Icc := h.bit_mem_Icc b
  value_mem_Icc i := by split_ifs <;> simp
  close i hi := by
    have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
    have h₁ := (abs_le.1 (h.abs_EP_defect_sub_EH_le (F := F) ht' hA)).2
    have h₂ := F.EP_ev_mul_loc_le ht' h.admissible₀ A
      (Set.disjoint_left.2 fun _ hπ => (hQ i hi hπ).1)
    have h₃ := (sum_le_card_nsmul (univ.erase (a i)) _ _ fun b hb =>
      F.EP_ev_mul_loc_le ht' (h.admissible b) A (h.disjoint_event (hQ i hi)
        (ne_of_mem_erase hb))).trans_eq (show _ = 2 * σ.t ^ 500 by
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num)
    have h₄ : σ.EP A (fun ω => defect F J₀ J ω + σ.ev (Q i) ω * F.loc J₀ ω +
        ∑ b ∈ univ.erase (a i), σ.ev (Q i) ω * F.loc (J b) ω) ≤ 1 * (82 * √σ.t) := by
      rw [EP_add, EP_add, EP_finset_sum]
      linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]
    refine (EP_mono fun ω => ?_).trans (h₄.trans_eq (by rw [Nat.cast_one]))
    have h₅ := abs_bit_sub_le (F.loc_mem_Icc h.admissible₀ ω).1 (fun b => h.bit_mem_Icc b ω) (a i) b
    have h₆ := mul_le_of_le_one_left (abs_nonneg (∑ b, (F.loc (J b) ω - F.loc J₀ ω) -
      (1 - F.loc J₀ ω))) (σ.ev_le_one (Q i) ω)
    rw [← mul_sum, defect]
    linarith [mul_le_mul_of_nonneg_left h₅ (σ.ev_nonneg (Q i) ω)]

end IsTriple

end Percolation.SiteRegister
