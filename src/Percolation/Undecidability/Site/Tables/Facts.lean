/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Tables.Collapses
public import Percolation.Undecidability.Site.Tables.Reports

/-!
# From the tables to the localized fields

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`Setup.Fields.facts`: for `t ≤ 10 ^ (-6)` the tables of the register hold on the localized fields,
with the error `10000 √t`.

* One pair (`EH_defect_matched_le`, `EH_defect_signed_le`): the matching bits of two groups and the
  sign bits of a port against an opponent add up to the display. So they read every exact report
  (`reads_m`, `reads_b`).
* A port and two opponents, and three groups: the `13` weak orders of three names exhaust the
  display (`exhausts_portOrder`, `exhausts_groupOrder`). So a product of localized bits below the
  display has the mean of its values on the weak orders (`Exhausts.abs_EH_sub_orders_le`). All
  joint tables and the transitivity of ties are instances.
* The ten double reports (`sum_EH_double_le`) have the smaller order `t`, so there only tiny errors
  are allowed; they are compared with their events directly (`EH_double_le`), by persistence and by
  the agreement of the collapse beside one further port.
-/

@[expose] public section

open PosetLaws.Tools (rankSign pairWeight IsRanking orderWeight₃ doubleReports doubleWeight
  sum_pairWeight rankSign_eq_one_iff sum_orderWeight₃ sum_orderWeight₃_tie sum_filter_rankSign
  card_isRanking)
open BernoulliCube Finset

namespace Percolation.SiteRegister

/-! ### Exact reports and weak orders -/

/-- The port reports one sign. -/
private theorem reports_unique {x : Port} {g : Fin 4} {a a' : Fin 3} {π : Setoid RegTerminal}
    (h : π ∈ reports x g a) (h' : π ∈ reports x g a') : a = a' :=
  (h' a).1 ((h a).2 rfl)

/-- The matching bits report one sign. -/
private theorem matchingReports_unique {g g' : Fin 4} {a a' : Fin 3} {π : Setoid RegTerminal}
    (h : π ∈ matchingReports g g' a) (h' : π ∈ matchingReports g g' a') : a = a' :=
  (h' a).1 ((h a).2 rfl)

/-- Different weak orders of a port and two opponents are disjoint events. -/
theorem pairwiseDisjoint_portOrder (x : Port) (g g' : Fin 4) :
    (↑(univ.filter IsRanking) : Set (Fin 3 → Fin 3)).PairwiseDisjoint (portOrder x g g') :=
  fun _ ho _ ho' hne => Set.disjoint_left.2 fun _ hπ hπ' => hne <|
    IsRanking.ext (mem_filter.1 ho).2 (mem_filter.1 ho').2 (reports_unique hπ.1.1.2 hπ'.1.1.2)
      (reports_unique hπ.1.2 hπ'.1.2) (matchingReports_unique hπ.2 hπ'.2)

section Groups

variable {G : Fin 3 → Fin 4} (hG : G.Injective) {i j : Fin 3}

/-- The pair of two of three groups. -/
theorem pair_subset_image (G : Fin 3 → Fin 4) (i j : Fin 3) : {G i, G j} ⊆ univ.image G := by
  simp [insert_subset_iff]

include hG

/-- The matching bits of two groups on the weak order `o` of three groups. -/
theorem groupOrder_subset (o : Fin 3 → Fin 3) (h : i ≠ j) : groupOrder G o ⊆
    display {G i, G j} ∩ matchingReports (G i) (G j) (rankSign (o i) (o j)) :=
  fun _ hπ => ⟨display_anti (pair_subset_image G i j) hπ.1,
    groupReports_subset_matchingReports (hG.ne h) _ (hπ.2 i j h)⟩

/-- Different weak orders of three groups are disjoint events. -/
theorem pairwiseDisjoint_groupOrder :
    (↑(univ.filter IsRanking) : Set (Fin 3 → Fin 3)).PairwiseDisjoint (groupOrder G) :=
  fun o ho o' ho' hne => Set.disjoint_left.2 fun _ hπ hπ' => hne <| by
    have h := fun i j (hij : i ≠ j) => matchingReports_unique (groupOrder_subset hG o hij hπ).2
      (groupOrder_subset hG o' hij hπ').2
    exact IsRanking.ext (mem_filter.1 ho).2 (mem_filter.1 ho').2 (h 0 1 (by decide))
      (h 0 2 (by decide)) (h 1 2 (by decide))

end Groups

namespace Setup

variable {σ : Setup} {A : Finset Port}

/-- **Sums over the weak orders**: if the weak orders of three names exhaust a display `U`, a
product of at most four localized bits below `U` has the mean of its values on the weak orders. -/
theorem Exhausts.abs_EH_sub_orders_le {Q : (Fin 3 → Fin 3) → Set (Setoid RegTerminal)}
    {c κ : ℝ} {U f : (Fin σ.n → Bool) → ℝ} {ε : (Fin 3 → Fin 3) → ℝ} {n : ℕ}
    (h : σ.Exhausts A (univ.filter IsRanking) Q (fun o => c * orderWeight₃ σ.s o) κ U)
    (ht : σ.t ≤ 1 / 1000000) (hκ : κ ≤ 200 * √σ.t)
    (hf : σ.Reads A (univ.filter IsRanking) Q (82 * √σ.t) n f ε) (hn : n ≤ 4)
    (hfU : ∀ ω, f ω ≤ U ω) :
    |σ.EH f - c * ∑ o ∈ univ.filter IsRanking, ε o * orderWeight₃ σ.s o| ≤ 5000 * √σ.t := by
  have h₁ := h.abs_EH_sub_le ht hf hfU
  simp only [card_isRanking, mul_left_comm _ c, ← mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ 4)
    (Real.sqrt_nonneg σ.t)
  push_cast at h₁
  linarith [Real.sqrt_nonneg σ.t]

/-- The mean is small if the product vanishes on all weak orders. -/
theorem Exhausts.EH_orders_le {Q : (Fin 3 → Fin 3) → Set (Setoid RegTerminal)}
    {c κ : ℝ} {U f : (Fin σ.n → Bool) → ℝ} {ε : (Fin 3 → Fin 3) → ℝ} {n : ℕ}
    (h : σ.Exhausts A (univ.filter IsRanking) Q (fun o => c * orderWeight₃ σ.s o) κ U)
    (ht : σ.t ≤ 1 / 1000000) (hκ : κ ≤ 200 * √σ.t)
    (hf : σ.Reads A (univ.filter IsRanking) Q (82 * √σ.t) n f ε) (hn : n ≤ 4)
    (hfU : ∀ ω, f ω ≤ U ω) (hε : ∀ o, IsRanking o → ε o = 0) : σ.EH f ≤ 5000 * √σ.t := by
  have h₁ := h.abs_EH_sub_orders_le ht hκ hf hn hfU
  rw [sum_eq_zero fun o ho => by rw [hε o (mem_filter.1 ho).2, zero_mul], mul_zero, sub_zero] at h₁
  exact (le_abs_self _).trans h₁

namespace Fields

variable (F : σ.Fields) {x : Port} {g g' : Fin 4}

/-! ### One pair -/

/-- **The matching bits of two groups** add up to their display. -/
theorem EH_defect_matched_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    σ.EH (IsTriple.defect F (.collapse₂ g g') (.matched g g')) ≤ 81 * √σ.t :=
  (isTriple_matched h).EH_defect_le ht
    (fun a π (hπ : π ∈ display {g, g'} ∩ groupReports g g' a) =>
      ⟨(display_pair g g').le hπ.1, groupReports_subset_matchingReports h a hπ.2⟩)
    (sum_pairWeight σ.s) (abs_EP_groupReports_sub_le ht h) (by
      linarith [(abs_le.1 (abs_EP_pair_display_sub_le ht h)).2, Real.sqrt_nonneg σ.t,
        show σ.EP (LocalTest.collapse₂ g g').active (σ.ev (LocalTest.collapse₂ g g').eventᶜ) =
          σ.EP (groupPorts {g, g'}) (σ.ev (collapse g ∪ collapse g')ᶜ) from rfl])

/-- A further port does not change the frequency of the display of its opponent. -/
private theorem EP_insert_display_le (ht : σ.t ≤ 1 / 1000000) (h : Opponent x g) :
    σ.EP (insert x (groupPorts {g})) (σ.ev (collapse g)ᶜ) ≤ σ.s ^ 38 + 6 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₁ : |σ.EP (insert x (groupPorts {g})) (σ.ev (collapse g)) -
      σ.EP (groupPorts {g}) (σ.ev (collapse g))| ≤ σ.t ^ 500 :=
    abs_EP_insert_event_sub_le ht' (J := .collapse₁ g) trivial h.notMem_groupPorts
  have h₂ := abs_EP_display_sub_le ht g
  rw [EP_ev_compl ht'] at h₂ ⊢
  linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2, pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]

/-- **The sign bits of a port against an opponent** add up to the display of the opponent, and have
the means of the comparison of two names. -/
theorem EH_defect_signed_le (ht : σ.t ≤ 1 / 1000000) (h : Opponent x g) :
    σ.EH (IsTriple.defect F (.centered x g) (.signed x g)) ≤ 81 * √σ.t ∧
      ∀ a, |σ.EH (F.b x g a) - σ.s ^ 38 * pairWeight σ.s a| ≤ 45 * √σ.t :=
  have hR : ∀ a, display {g} ∩ reports x g a ⊆ exactReport (.centered x g) (signBit x g) a :=
    fun _ _ hπ => ⟨(display_singleton g).le hπ.1, hπ.2⟩
  ⟨(isTriple_signed h).EH_defect_le ht hR (sum_pairWeight σ.s) (abs_EP_reports_sub_le ht h)
      (EP_insert_display_le ht h),
    (isTriple_signed h).abs_EH_bit_sub_le ht hR (sum_pairWeight σ.s) (abs_EP_reports_sub_le ht h)
      (EP_insert_display_le ht h)⟩

/-- The centered test of a port is the collapse of its opponent. -/
theorem EH_abs_centered_sub_le (ht : σ.t ≤ 1 / 1000000) (h : Opponent x g) :
    σ.EH (fun ω => |F.loc (.centered x g) ω - F.loc (.collapse₁ g) ω|) ≤ √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₁ := (F.isTest_loc (J := .centered x g) h subset_rfl).isLipTest.EH_abs_sub_le ht'
    (F.isTest_loc (J := .collapse₁ g) trivial (subset_insert x _)).isLipTest
  have h₂ := F.EP_abs_loc_sub_ev_le ht' (J := .centered x g) h
  have h₃ := F.EP_insert_abs_loc_sub_ev_le ht' (J := .collapse₁ g) trivial h.notMem_groupPorts
  have h₄ := EP_mono (A := insert x (groupPorts {g})) fun ω => abs_sub_le (F.loc (.centered x g) ω)
    (σ.ev (collapse g) ω) (F.loc (.collapse₁ g) ω)
  simp only [abs_sub_comm (σ.ev (collapse g) _), EP_add] at h₄
  refine h₁.trans ((add_le_add_left (h₄.trans (add_le_add h₂ h₃)) _).trans ?_)
  linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]

/-- The sign bits of a port add up to the display of its opponent. -/
theorem EH_abs_sum_b_sub_le (ht : σ.t ≤ 1 / 1000000) (h : Opponent x g) :
    σ.EH (fun ω => |∑ a, F.b x g a ω - (1 - F.loc (.collapse₁ g) ω)|) ≤ 82 * √σ.t := by
  have h₁ := σ.EH_mono fun ω => abs_sub_le (∑ a, F.b x g a ω) (1 - F.loc (.centered x g) ω)
    (1 - F.loc (.collapse₁ g) ω)
  simp only [sub_sub_sub_cancel_left, abs_sub_comm (F.loc (.collapse₁ g) _), EH_add] at h₁
  linarith [show σ.EH (fun ω => |∑ a, F.b x g a ω - (1 - F.loc (.centered x g) ω)|) ≤ _ from
    (F.EH_defect_signed_le ht h).1, F.EH_abs_centered_sub_le ht h]

section Reads

variable {I : Type*} {s : Finset I} {Q : I → Set (Setoid RegTerminal)} {a : I → Fin 3}

/-- **The matching bits read every event** on which both groups are displayed and exactly the bit
`a i` of `g` against `g'` is present. -/
theorem reads_m (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') (hA : groupPorts {g, g'} ⊆ A)
    (hQ : ∀ i, Q i ⊆ display {g, g'} ∩ matchingReports g g' (a i)) (b : Fin 3) :
    σ.Reads A s Q (82 * √σ.t) 1 (F.m g g' b) fun i => if a i = b then 1 else 0 :=
  (isTriple_matched h).reads ht (F.EH_defect_matched_le ht h) hA
    (fun i _ _ hπ => ⟨(display_pair g g').le (hQ i hπ).1, (hQ i hπ).2⟩) b

/-- **The sign bits read every event** on which the opponent is displayed and `x` reports exactly
`a i`. -/
theorem reads_b (ht : σ.t ≤ 1 / 1000000) (h : Opponent x g)
    (hA : insert x (groupPorts {g}) ⊆ A) (hQ : ∀ i, Q i ⊆ display {g} ∩ reports x g (a i))
    (b : Fin 3) : σ.Reads A s Q (82 * √σ.t) 1 (F.b x g b) fun i => if a i = b then 1 else 0 :=
  (isTriple_signed h).reads ht (F.EH_defect_signed_le ht h).1 hA
    (fun i _ _ hπ => ⟨(display_singleton g).le (hQ i hπ).1, (hQ i hπ).2⟩) b

end Reads

/-- The matching bits lie below the display of the two groups. -/
theorem m_le_one_sub (h : g ≠ g') (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.m g g' a ω ≤ 1 - F.loc (.collapse₂ g g') ω :=
  sub_le_sub_right (F.loc_mem_Icc (J := .matched g g' a) h ω).2 _

/-! ### A port and two opponents -/

section Port

variable (ht : σ.t ≤ 1 / 1000000) (hg : g ≠ g') (h : Opponent x g) (h' : Opponent x g')

include ht hg h h'

/-- The weak orders of a port and two opponents exhaust the display of the opponents. -/
theorem exhausts_portOrder : σ.Exhausts (insert x (groupPorts {g, g'})) (univ.filter IsRanking)
    (portOrder x g g') (fun o => σ.s ^ 76 * orderWeight₃ σ.s o) (7 * √σ.t)
      fun ω => 1 - F.loc (.collapse₂ g g') ω where
  disjoint := pairwiseDisjoint_portOrder x g g'
  abs_sub_le _ ho := abs_EP_portOrder_sub_le ht hg h h' (mem_filter.1 ho).2
  le_sum := by
    have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
    have h₁ : |σ.EP (insert x (groupPorts {g, g'})) (F.loc (.collapse₂ g g')) - _| ≤ _ :=
      F.abs_EP_loc_sub_EH_le ht' (J := .collapse₂ g g') hg (subset_insert x _)
    have h₂ := F.abs_EH_display_pair_sub_le ht hg
    rw [σ.EH_one_sub ht'] at h₂
    rw [← mul_sum, sum_orderWeight₃, mul_one, EP_one_sub ht']
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2, pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]
  one_sub_le o _ := by
    simp only [sub_sub_cancel]
    linarith [F.EP_ev_mul_loc_le (ht.trans (by norm_num)) (J := .collapse₂ g g') hg
      (insert x (groupPorts {g, g'})) (E := portOrder x g g' o) (Set.disjoint_left.2 fun _ hπ =>
        (display_pair g g').le hπ.1.1.1), pow_pos σ.t_pos 500]

omit h h' in
private theorem reads_m_port (a : Fin 3) :
    σ.Reads (insert x (groupPorts {g, g'})) (univ.filter IsRanking) (portOrder x g g')
      (82 * √σ.t) 1 (F.m g g' a) fun o => if rankSign (o 1) (o 2) = a then 1 else 0 :=
  F.reads_m ht hg (subset_insert x _)
    (fun o π (hπ : π ∈ portOrder x g g' o) => ⟨hπ.1.1.1, hπ.2⟩) a

omit hg h' in
private theorem reads_b_port (u : Fin 3) :
    σ.Reads (insert x (groupPorts {g, g'})) (univ.filter IsRanking) (portOrder x g g')
      (82 * √σ.t) 1 (F.b x g u) fun o => if rankSign (o 0) (o 1) = u then 1 else 0 :=
  F.reads_b ht h (insert_subset_insert _ (groupPorts_subset (by simp)))
    (fun o π (hπ : π ∈ portOrder x g g' o) => ⟨display_anti (by simp) hπ.1.1.1, hπ.1.1.2⟩) u

omit hg h in
private theorem reads_b_port' (v : Fin 3) :
    σ.Reads (insert x (groupPorts {g, g'})) (univ.filter IsRanking) (portOrder x g g')
      (82 * √σ.t) 1 (F.b x g' v) fun o => if rankSign (o 0) (o 2) = v then 1 else 0 :=
  F.reads_b ht h' (insert_subset_insert _ (groupPorts_subset (by simp)))
    (fun o π (hπ : π ∈ portOrder x g g' o) => ⟨display_anti (by simp) hπ.1.1.1, hπ.1.2⟩) v

/-- **The joint table** of the sign between the opponents and a sign bit against the first one. -/
theorem abs_EH_m_mul_b_sub_le (a u : Fin 3) :
    |σ.EH (fun ω => F.m g g' a ω * F.b x g u ω) - σ.s ^ 76 * ∑ o ∈ univ.filter (fun o =>
      IsRanking o ∧ rankSign (o 1) (o 2) = a ∧ rankSign (o 0) (o 1) = u),
        orderWeight₃ σ.s o| ≤ 5000 * √σ.t := by
  rw [sum_filter_rankSign]
  exact (F.exhausts_portOrder ht hg h h').abs_EH_sub_orders_le ht
    (by linarith [Real.sqrt_nonneg σ.t]) ((F.reads_m_port ht hg a).mul (F.reads_b_port ht h u))
    (by norm_num) fun ω => (mul_le_of_le_one_right (F.m_mem_Icc hg a ω).1
      (F.b_mem_Icc h u ω).2).trans (F.m_le_one_sub hg a ω)

/-- Signs that belong to no weak order are not reported together. -/
theorem EH_m_mul_b_mul_b_le {a u v : Fin 3} (H : ∀ o, IsRanking o → ¬(rankSign (o 1) (o 2) = a ∧
      rankSign (o 0) (o 1) = u ∧ rankSign (o 0) (o 2) = v)) :
    σ.EH (fun ω => F.m g g' a ω * F.b x g u ω * F.b x g' v ω) ≤ 5000 * √σ.t := by
  have hm := F.m_mem_Icc hg a
  have hb := F.b_mem_Icc h u
  refine (F.exhausts_portOrder ht hg h h').EH_orders_le ht (by linarith [Real.sqrt_nonneg σ.t])
    (((F.reads_m_port ht hg a).mul (F.reads_b_port ht h u)).mul (F.reads_b_port' ht h' v))
    (by norm_num) (fun ω => ?_) fun o ho => ?_
  · exact ((mul_le_of_le_one_right (mul_nonneg (hm ω).1 (hb ω).1) (F.b_mem_Icc h' v ω).2).trans
      (mul_le_of_le_one_right (hm ω).1 (hb ω).2)).trans (F.m_le_one_sub hg a ω)
  · split_ifs with h₁ h₂ h₃ <;> first | exact (H o ho ⟨h₁, h₂, h₃⟩).elim | simp

omit ht in
/-- A double report on the fields lies below its event, up to the disagreement of the collapse and
the parts of the three localized tests outside their events. -/
private theorem double_le (a u v : Fin 3) (ω : Fin σ.n → Bool) :
    F.m g g' a ω * F.loc (.signed x g u) ω * F.loc (.signed x g' v) ω ≤
      σ.ev (display {g, g'} ∩ matching g g' a ∩ signBit x g u ∩ signBit x g' v) ω +
      |F.loc (.collapse₂ g g') ω - σ.ev (LocalTest.collapse₂ g g').event ω| +
      F.loc (.matched g g' a) ω * (1 - σ.ev (LocalTest.matched g g' a).event ω) +
      F.loc (.signed x g u) ω * (1 - σ.ev (LocalTest.signed x g u).event ω) +
      F.loc (.signed x g' v) ω * (1 - σ.ev (LocalTest.signed x g' v).event ω) := by
  have hm := F.m_mem_Icc hg a ω
  have hΦ := F.loc_mem_Icc (J := .collapse₂ g g') hg ω
  have hM := F.loc_mem_Icc (J := .matched g g' a) hg ω
  have hu := F.loc_mem_Icc (J := .signed x g u) h ω
  have hv := F.loc_mem_Icc (J := .signed x g' v) h' ω
  have n₁ := σ.ev_nonneg (display {g, g'} ∩ matching g g' a ∩ signBit x g u ∩ signBit x g' v) ω
  have n₂ := abs_nonneg (F.loc (.collapse₂ g g') ω - σ.ev (LocalTest.collapse₂ g g').event ω)
  have n₃ := mul_nonneg hM.1 (sub_nonneg.2 (σ.ev_le_one (LocalTest.matched g g' a).event ω))
  have n₄ := mul_nonneg hu.1 (sub_nonneg.2 (σ.ev_le_one (LocalTest.signed x g u).event ω))
  have n₅ := mul_nonneg hv.1 (sub_nonneg.2 (σ.ev_le_one (LocalTest.signed x g' v).event ω))
  -- the product lies below each of its factors
  have hXv := mul_le_of_le_one_left hv.1 (unitInterval.mul_mem hm hu).2
  have hXmu := mul_le_of_le_one_right (unitInterval.mul_mem hm hu).1 hv.2
  have hXm := hXmu.trans (mul_le_of_le_one_right hm.1 hu.2)
  have hXu := hXmu.trans (mul_le_of_le_one_left hu.1 hm.2)
  by_cases c₂ : σ.f ω ∈ (LocalTest.collapse₂ g g').event
  · have := neg_abs_le (F.loc (.collapse₂ g g') ω - σ.ev (LocalTest.collapse₂ g g').event ω)
    rw [ev_of_mem c₂] at this n₂ ⊢
    linarith [F.m_le_one_sub hg a ω]
  by_cases c₃ : σ.f ω ∈ (LocalTest.matched g g' a).event
  swap
  · rw [ev_of_notMem c₃] at n₃ ⊢
    linarith [show F.m g g' a ω ≤ F.loc (.matched g g' a) ω from sub_le_self _ hΦ.1]
  by_cases c₄ : σ.f ω ∈ (LocalTest.signed x g u).event
  swap
  · rw [ev_of_notMem c₄] at n₄ ⊢
    linarith
  by_cases c₅ : σ.f ω ∈ (LocalTest.signed x g' v).event
  swap
  · rw [ev_of_notMem c₅] at n₅ ⊢
    linarith
  rw [ev_of_mem (E := display {g, g'} ∩ matching g g' a ∩ signBit x g u ∩ signBit x g' v)
    ⟨⟨⟨(display_pair g g').ge c₂, c₃.resolve_left c₂⟩, c₄.resolve_left fun hc => c₂ (.inl hc)⟩,
      c₅.resolve_left fun hc => c₂ (.inr hc)⟩]
  linarith [hv.2]

omit ht in
/-- A double report on the fields has at most the probability of its event, up to a tiny error. -/
theorem EH_double_le (ht : σ.t ≤ 1 / 1000) (a u v : Fin 3) :
    σ.EH (fun ω => F.m g g' a ω * F.loc (.signed x g u) ω * F.loc (.signed x g' v) ω) ≤
      σ.EP (insert x (groupPorts {g, g'})) (σ.ev (display {g, g'} ∩ matching g g' a ∩
        signBit x g u ∩ signBit x g' v)) + 16 * σ.t ^ 500 := by
  have hT := (abs_le.1 ((((F.isLipTest_m hg (subset_insert x _) a).mul (F.isTest_loc
    (J := .signed x g u) h (insert_subset_insert x (groupPorts_subset (by simp)))).isLipTest).mul
    (F.isTest_loc (J := .signed x g' v) h' (insert_subset_insert x
      (groupPorts_subset (by simp)))).isLipTest).abs_EP_sub_EH_le ht)).1
  have hE := EP_mono (A := insert x (groupPorts {g, g'})) (F.double_le hg h h' a u v)
  simp only [EP_add] at hE
  have h₁ : σ.EP (insert x (groupPorts {g, g'})) _ ≤ _ := F.EP_insert_abs_loc_sub_ev_le ht
    (J := .collapse₂ g g') hg (h.notMem_groupPorts_pair h')
  linarith [F.EP_loc_mul_one_sub_ev_le ht (J := .matched g g' a) hg (insert x (groupPorts {g, g'})),
    F.EP_loc_mul_one_sub_ev_le ht (J := .signed x g u) h (insert x (groupPorts {g, g'})),
    F.EP_loc_mul_one_sub_ev_le ht (J := .signed x g' v) h' (insert x (groupPorts {g, g'}))]

/-- **The ten double reports**, with an error that is small against `t`. -/
theorem sum_EH_double_le :
    (doubleReports.map fun q => σ.EH fun ω => F.m g g' q.1 ω *
      F.loc (.signed x g q.2.1) ω * F.loc (.signed x g' q.2.2) ω).sum ≤
        σ.t * (σ.s ^ 76 * doubleWeight σ.s + 6 * √σ.t) := by
  refine (List.sum_le_sum fun q _ =>
    F.EH_double_le hg h h' (ht.trans (by norm_num)) q.1 q.2.1 q.2.2).trans ?_
  rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul,
    show doubleReports.length = 10 from rfl]
  push_cast
  linarith [sum_EP_double_le ht hg h h', pow_500_le ht,
    mul_nonneg σ.t_pos.le (Real.sqrt_nonneg σ.t)]

end Port

/-! ### Three and four groups -/

section Groups

variable {G : Fin 3 → Fin 4} (ht : σ.t ≤ 1 / 1000000) (hG : G.Injective)

include ht hG

/-- The weak orders of three groups exhaust their display. -/
theorem exhausts_groupOrder : σ.Exhausts (groupPorts (univ.image G)) (univ.filter IsRanking)
    (groupOrder G) (fun o => σ.s ^ 114 * orderWeight₃ σ.s o) (171 * √σ.t) fun ω =>
      (1 - F.loc (.collapse₂ (G 0) (G 1)) ω) * (1 - F.loc (.collapse₂ (G 1) (G 2)) ω) where
  disjoint := pairwiseDisjoint_groupOrder hG
  abs_sub_le _ ho := abs_EP_groupOrder_sub_le ht hG (mem_filter.1 ho).2
  le_sum := by
    have h₁ := F.EH_display_pair_mul_le ht (hG.ne (by decide : (0 : Fin 3) ≠ 1))
      (hG.ne (by decide : (1 : Fin 3) ≠ 2)) (hG.ne (by decide : (0 : Fin 3) ≠ 2))
    have h₂ := (abs_le.1 (((F.isTest_loc (J := .collapse₂ (G 0) (G 1)) (hG.ne (by decide))
      (groupPorts_subset (pair_subset_image G 0 1))).one_sub.mul (F.isTest_loc
        (J := .collapse₂ (G 1) (G 2)) (hG.ne (by decide)) (groupPorts_subset
          (pair_subset_image G 1 2))).one_sub).abs_EP_sub_EH_le (ht.trans (by norm_num)))).2
    rw [← mul_sum, sum_orderWeight₃, mul_one]
    linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]
  one_sub_le o _ := by
    have hd : ∀ i j, Disjoint (groupOrder G o) (LocalTest.collapse₂ (G i) (G j)).event := fun i j =>
      Set.disjoint_left.2 fun _ hπ =>
        (display_pair (G i) (G j)).le (display_anti (pair_subset_image G i j) hπ.1)
    have hJ : ∀ i j, i ≠ j → (LocalTest.collapse₂ (G i) (G j)).Admissible := fun _ _ h => hG.ne h
    rw [two_mul]
    refine (EP_mono fun ω => ?_).trans ((EP_add _ _).trans_le (add_le_add
      (F.EP_ev_mul_loc_le (ht.trans (by norm_num)) (hJ 0 1 (by decide)) _ (hd 0 1))
      (F.EP_ev_mul_loc_le (ht.trans (by norm_num)) (hJ 1 2 (by decide)) _ (hd 1 2))))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (σ.ev_nonneg _ ω)
    linarith [mul_nonneg (F.loc_mem_Icc (hJ 0 1 (by decide)) ω).1
      (F.loc_mem_Icc (hJ 1 2 (by decide)) ω).1]

/-- The ties of three groups are read from their weak orders. -/
private theorem reads_m_groups {i j : Fin 3} (h : i ≠ j) :
    σ.Reads (groupPorts (univ.image G)) (univ.filter IsRanking) (groupOrder G) (82 * √σ.t) 1
      (F.m (G i) (G j) 1) fun o => if rankSign (o i) (o j) = 1 then 1 else 0 :=
  F.reads_m ht (hG.ne h) (groupPorts_subset (pair_subset_image G i j))
    (fun o => groupOrder_subset hG o h) 1

omit ht in
/-- A product with the ties of the first two pairs lies below the display of the three groups. -/
private theorem m_mul_m_le (ω : Fin σ.n → Bool) : F.m (G 0) (G 1) 1 ω * F.m (G 1) (G 2) 1 ω ≤
    (1 - F.loc (.collapse₂ (G 0) (G 1)) ω) * (1 - F.loc (.collapse₂ (G 1) (G 2)) ω) :=
  have h₁ := hG.ne (by decide : (0 : Fin 3) ≠ 1)
  have h₂ := hG.ne (by decide : (1 : Fin 3) ≠ 2)
  mul_le_mul (F.m_le_one_sub h₁ 1 ω) (F.m_le_one_sub h₂ 1 ω) (F.m_mem_Icc h₂ 1 ω).1
    (sub_nonneg.2 (F.loc_mem_Icc (J := .collapse₂ _ _) h₁ ω).2)

/-- **Ties are transitive** on the fields. -/
theorem EH_tie_trans_le :
    σ.EH (fun ω => F.m (G 0) (G 1) 1 ω * F.m (G 1) (G 2) 1 ω * (1 - F.m (G 0) (G 2) 1 ω)) ≤
      5000 * √σ.t := by
  have h := ((F.reads_m_groups ht hG (i := 0) (j := 1) (by decide)).mul
    (F.reads_m_groups ht hG (i := 1) (j := 2) (by decide)))
  have h' := (F.reads_m_groups ht hG (i := 0) (j := 2) (by decide)).one_sub
  refine (F.exhausts_groupOrder ht hG).EH_orders_le ht (by linarith [Real.sqrt_nonneg σ.t])
    (h.mul h') (by norm_num) (fun ω => (mul_le_of_le_one_right (h.mem_Icc ω).1
      (h'.mem_Icc ω).2).trans (F.m_mul_m_le hG ω)) fun o _ => ?_
  simp only [rankSign_eq_one_iff]
  split_ifs with h₁ h₂ h₃ <;> first | exact absurd (h₁.trans h₂) h₃ | simp

/-- **The chance that three groups are displayed and tied.** -/
theorem abs_EH_tie_three_sub_le :
    |σ.EH (fun ω => F.m (G 0) (G 1) 1 ω * F.m (G 1) (G 2) 1 ω * F.m (G 0) (G 2) 1 ω) -
      σ.s ^ 116| ≤ 10000 * √σ.t := by
  have h₁ := (F.exhausts_groupOrder ht hG).abs_EH_sub_orders_le ht
    (by linarith [Real.sqrt_nonneg σ.t]) ((F.reads_m_groups ht hG (i := 0) (j := 1) (by decide)).mul
      (F.reads_m_groups ht hG (i := 1) (j := 2) (by decide))) (by norm_num) (F.m_mul_m_le hG)
  have h₂ := F.EH_tie_trans_le ht hG
  have h₃ : 0 ≤ σ.EH fun ω =>
      F.m (G 0) (G 1) 1 ω * F.m (G 1) (G 2) 1 ω * (1 - F.m (G 0) (G 2) 1 ω) :=
    σ.EH_nonneg fun ω => mul_nonneg (mul_nonneg (F.m_mem_Icc (hG.ne (by decide)) 1 ω).1
      (F.m_mem_Icc (hG.ne (by decide)) 1 ω).1)
        (sub_nonneg.2 (F.m_mem_Icc (hG.ne (by decide)) 1 ω).2)
  rw [sum_orderWeight₃_tie, show σ.s ^ 114 * σ.s ^ 2 = σ.s ^ 116 by ring] at h₁
  simp only [mul_sub, mul_one, EH_sub] at h₂ h₃
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [h₁.1, h₁.2]

/-- **A port of the first of three tied groups** is tied to the second. -/
theorem EH_tie_port_le {x : Port} (hx : x.1 = G 0) (h : Opponent x (G 1)) :
    σ.EH (fun ω => F.m (G 0) (G 1) 1 ω * F.m (G 0) (G 2) 1 ω * F.m (G 1) (G 2) 1 ω *
      (1 - F.b x (G 1) 1 ω)) ≤ 5000 * √σ.t := by
  have h₁ := F.reads_m_groups ht hG (i := 0) (j := 1) (by decide)
  have h₂ := F.reads_m_groups ht hG (i := 0) (j := 2) (by decide)
  have h₃ := F.reads_m_groups ht hG (i := 1) (j := 2) (by decide)
  have h₄ := (F.reads_b (s := univ.filter IsRanking) (Q := groupOrder G)
    (a := fun o => rankSign (o 0) (o 1)) ht h (insert_subset
      (mem_groupPorts.2 (hx ▸ mem_image_of_mem G (mem_univ 0))) (groupPorts_subset (by simp)))
      (fun _ _ hπ => ⟨display_anti (by simp) hπ.1, hπ.2 0 1 (by decide) x hx h⟩) 1).one_sub
  refine (F.exhausts_groupOrder ht hG).EH_orders_le ht (by linarith [Real.sqrt_nonneg σ.t])
    (((h₁.mul h₂).mul h₃).mul h₄) (by norm_num) (fun ω => ?_) fun o _ => ?_
  · exact ((mul_le_of_le_one_right (((h₁.mul h₂).mul h₃).mem_Icc ω).1 (h₄.mem_Icc ω).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h₁.mem_Icc ω).1 (h₂.mem_Icc ω).2)
        (h₃.mem_Icc ω).1)).trans (F.m_mul_m_le hG ω)
  · split_ifs <;> simp

end Groups

/-- **Four groups** are displayed and tied with a mean of at least `s ^ 155`. -/
theorem le_EH_ties (ht : σ.t ≤ 1 / 1000000) :
    σ.s ^ 155 - 500 * √σ.t ≤ σ.EH (F.ties univ) := by
  set Q := display univ ∩ {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1}
  set P := ((univ : Finset (Fin 4)) ×ˢ univ).filter fun q => q.1 < q.2
  have hP : ∀ q ∈ P, q.1 ≠ q.2 := fun q hq => (mem_filter.1 hq).2.ne
  have hm : ∀ q ∈ P, σ.EP univ (fun ω => σ.ev Q ω * |F.m q.1 q.2 1 ω - 1|) ≤ 82 * √σ.t :=
    fun q hq => by
      simpa using (F.reads_m (s := {()}) (Q := fun _ => Q) (a := fun _ => 1) ht (hP q hq)
        (subset_univ _) (fun _ _ hπ => ⟨display_anti (subset_univ _) hπ.1,
          groupReports_subset_matchingReports (hP q hq) 1 (hπ.2 _ _ (hP q hq))⟩) 1).close ()
            (by simp)
  have hle : ∀ ω, σ.ev Q ω - ∑ q ∈ P, σ.ev Q ω * |F.m q.1 q.2 1 ω - 1| ≤ F.ties univ ω := by
    intro ω
    have hq := fun q hq => F.m_mem_Icc (hP q hq) 1 ω
    rcases σ.ev_eq_zero_or_one Q ω with h | h
    · simp only [h, zero_mul, sum_const_zero, sub_zero]
      exact prod_nonneg fun q hq' => (hq q hq').1
    · have h₁ := (abs_le.1 (Finset.abs_prod_sub_prod_le_of_mem_Icc P hq (g := fun _ => 1)
        fun _ _ => ⟨zero_le_one, le_rfl⟩)).1
      simp only [prod_const_one, one_mul, h] at h₁ ⊢
      linarith [show F.ties univ ω = ∏ q ∈ P, F.m q.1 q.2 1 ω from rfl]
  have h₁ := EP_mono (A := univ) hle
  rw [EP_sub, EP_finset_sum, EP_univ (F.ties univ)] at h₁
  have h₂ := sum_le_card_nsmul P _ _ hm
  rw [show P.card = 6 by decide, nsmul_eq_mul] at h₂
  push_cast at h₂
  linarith [(abs_le.1 (abs_EP_four_groups_sub_le ht)).1, Real.sqrt_nonneg σ.t]

/-- Three different groups. -/
private theorem injective_vec {g g' g'' : Fin 4} (h : g ≠ g') (h' : g' ≠ g'') (h'' : g ≠ g'') :
    (![g, g', g''] : Fin 3 → Fin 4).Injective := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h', h'', h.symm, h'.symm, h''.symm]

/-- **From the rows to the fields**: the tables of the register hold on the localized fields. -/
theorem facts (ht : σ.t ≤ 1 / 1000000) : F.Facts (10000 * √σ.t) := by
  have hr := Real.sqrt_nonneg σ.t
  exact
  { cov_collapse := fun g g' h => (F.abs_covH_collapse₁_le ht h).trans (by linarith)
    collapse_pair := fun g g' h => (F.EH_abs_collapse₂_sub_le ht h).trans (by linarith)
    sum_m := fun g g' h => (F.EH_defect_matched_le ht h).trans (by linarith)
    centered_eq := fun x g h => (F.EH_abs_centered_sub_le ht h).trans (by linarith)
    sum_b := fun x g h => (F.EH_abs_sum_b_sub_le ht h).trans (by linarith)
    b_mean := fun x g a h => ((F.EH_defect_signed_le ht h).2 a).trans (by linarith)
    m_b_left := fun x g g' a u hg h h' => (F.abs_EH_m_mul_b_sub_le ht hg h h' a u).trans
      (by linarith)
    inconsistent := fun x g g' a u v hg h h' H => (F.EH_m_mul_b_mul_b_le ht hg h h' H).trans
      (by linarith)
    double := fun x g g' hg h h' => (F.sum_EH_double_le ht hg h h').trans
      (mul_le_mul_of_nonneg_left (by linarith) σ.t_pos.le)
    tie_trans := fun g g' g'' h h' h'' =>
      (F.EH_tie_trans_le (G := ![g, g', g'']) ht (injective_vec h h' h'')).trans (by linarith)
    tie_three := fun g g' g'' h h' h'' =>
      F.abs_EH_tie_three_sub_le (G := ![g, g', g'']) ht (injective_vec h h' h'')
    clique_le := (sub_le_sub_left (by linarith) _).trans (F.le_EH_ties ht)
    tie_port := fun x g g' hg h h' => (F.EH_tie_port_le (G := ![x.1, g, g']) ht
      (injective_vec h.ne hg h'.ne) rfl h).trans (by linarith) }

end Fields

end Setup

end Percolation.SiteRegister
