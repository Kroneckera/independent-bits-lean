/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Tables.Patterns

/-!
# The tables of a register, conditional on patterns

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The rows of `IsRegisterLaw`, read on a setup and divided by the probability of their pattern: one
theorem `abs_EP_…_sub_le` for every row. The tables have the error `5 √t`; the ten double reports
(`sum_EP_double_le`) have it relative to `t`. One further port changes the probability of a local
test by a tiny amount (`abs_EP_insert_event_sub_le`), so a localized test agrees with its event also
on this pattern (`Fields.EP_insert_abs_loc_sub_ev_le`).
-/

@[expose] public section

open PosetLaws.Tools (rankSign pairWeight IsRanking orderWeight₃ doubleReports doubleWeight
  abs_pairWeight_le abs_orderWeight₃_le abs_doubleWeight_le)
open BernoulliCube Finset
open PosetLaws.Laws (readingLaw)
open scoped Percolation.Partitions

namespace Percolation.SiteRegister

/-! ### The events of the weak orders -/

/-- The exact reports of a port and its two opponents that form the weak order `o` of the names of
the port, the first and the second opponent. -/
def portOrder (x : Port) (g g' : Fin 4) (o : Fin 3 → Fin 3) : Set (Setoid RegTerminal) :=
  display {g, g'} ∩ reports x g (rankSign (o 0) (o 1)) ∩ reports x g' (rankSign (o 0) (o 2)) ∩
    matchingReports g g' (rankSign (o 1) (o 2))

/-- The groups `G 0`, `G 1`, `G 2` are displayed and report the weak order `o` of their names on
every designated link. -/
def groupOrder (G : Fin 3 → Fin 4) (o : Fin 3 → Fin 3) : Set (Setoid RegTerminal) :=
  display (univ.image G) ∩
    {π | ∀ i j, i ≠ j → π ∈ groupReports (G i) (G j) (rankSign (o i) (o j))}

namespace Setup

variable {σ : Setup} {A : Finset Port} {E : Set (Setoid RegTerminal)}

/-! ### The rows -/

/-- The conditional expectation of an indicator times the probability of the pattern. -/
private theorem EP_ev_mul (ht : σ.t ≤ 1 / 1000) (A : Finset Port) (E : Set (Setoid RegTerminal)) :
    σ.EP A (σ.ev E) * bernExp σ.p (σ.ev (activePattern A)) =
      lawProb (readingLaw σ.p σ.f) (activePattern A ∩ E) := by
  rw [EP, bernCondExp, div_mul_cancel₀ _ (bernExp_activePattern_pos ht A).ne', ← bernExp_ev]
  exact bernExp_congr _ fun ω => (σ.ev_inter _ _ ω).symm

/-- A row relative to the probability `t ^ k` of its pattern bounds a conditional mean. -/
private theorem abs_sub_le_of_row (ht : σ.t ≤ 1 / 1000000) {k : ℕ} (hk : A.card = k) {c x : ℝ}
    (hc : |c| ≤ 1) (h : |x * bernExp σ.p (σ.ev (activePattern A)) - σ.t ^ k * c| ≤
      2 * √σ.t * σ.t ^ k) : |x - c| ≤ 5 * √σ.t := by
  subst hk
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have hπ := bernExp_activePattern_pos ht' A
  have hq := le_bernExp_activePattern ht' A
  have h₁ := mul_le_mul hc (abs_bernExp_activePattern_sub_pow_le ht' A) (abs_nonneg _) zero_le_one
  rw [← abs_mul, pow_succ] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (le_sqrt_div ht) (pow_nonneg σ.t_pos.le A.card)
  refine le_of_mul_le_mul_right ?_ hπ
  rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
  rw [abs_le] at h h₁ ⊢
  constructor <;> linarith [h.1, h.2, h₁.1, h₁.2,
    mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg σ.t)]

/-- A row at a pattern with `k` ports, read as a conditional probability. -/
private theorem abs_EP_row (ht : σ.t ≤ 1 / 1000000) {k : ℕ} (hk : A.card = k) {c : ℝ}
    (hc : |c| ≤ 1) (h : |lawProb (readingLaw σ.p σ.f) (activePattern A ∩ E) - σ.t ^ k * c| ≤
      2 * √σ.t * σ.t ^ k) : |σ.EP A (σ.ev E) - c| ≤ 5 * √σ.t :=
  abs_sub_le_of_row ht hk hc (by rwa [EP_ev_mul (ht.trans (by norm_num))])

private theorem s_mem_Icc : σ.s ∈ Set.Icc (0 : ℝ) 1 := ⟨σ.s_pos.le, σ.s_le⟩

/-- A power of `s` times a number of absolute value at most one. -/
private theorem abs_s_pow_mul_le_one (k : ℕ) {w : ℝ} (hw : |w| ≤ 1) : |σ.s ^ k * w| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (σ.s_pow_mem_Icc k).1]
  exact (mul_le_of_le_one_right (σ.s_pow_mem_Icc k).1 hw).trans (σ.s_pow_mem_Icc k).2

private theorem abs_s_pow_le_one (k : ℕ) : |σ.s ^ k| ≤ 1 := by
  simpa using abs_s_pow_mul_le_one (σ := σ) k (w := 1) (by simp)

private theorem card_pairPorts {g g' : Fin 4} (h : g ≠ g') : (groupPorts {g, g'}).card = 78 := by
  rw [card_groupPorts, card_pair h]

/-- Row `one_group`: a full group is displayed with probability `s ^ 38`. -/
theorem abs_EP_display_sub_le (ht : σ.t ≤ 1 / 1000000) (g : Fin 4) :
    |σ.EP (groupPorts {g}) (σ.ev (collapse g)ᶜ) - σ.s ^ 38| ≤ 5 * √σ.t := by
  rw [← display_singleton g]
  exact abs_EP_row ht (by rw [card_groupPorts, card_singleton]) (abs_s_pow_le_one 38)
    (σ.near.one_group g)

/-- Row `one_of_two`: the same beside a second full group. -/
theorem abs_EP_pair_display_one_sub_le (ht : σ.t ≤ 1 / 1000000) {g g' : Fin 4} (h : g ≠ g') :
    |σ.EP (groupPorts {g, g'}) (σ.ev (collapse g)ᶜ) - σ.s ^ 38| ≤ 5 * √σ.t := by
  rw [← display_singleton g]
  exact abs_EP_row ht (card_pairPorts h) (abs_s_pow_le_one 38) (σ.near.one_of_two g g' h)

/-- Row `two_display`: two full groups are displayed with probability `s ^ 76`. -/
theorem abs_EP_pair_display_sub_le (ht : σ.t ≤ 1 / 1000000) {g g' : Fin 4} (h : g ≠ g') :
    |σ.EP (groupPorts {g, g'}) (σ.ev (collapse g ∪ collapse g')ᶜ) - σ.s ^ 76| ≤ 5 * √σ.t := by
  rw [← display_pair g g']
  exact abs_EP_row ht (card_pairPorts h) (abs_s_pow_le_one 76) (σ.near.two_display g g' h)

/-- Row `two_groups`: the exact reports of two displayed groups. -/
theorem abs_EP_groupReports_sub_le (ht : σ.t ≤ 1 / 1000000) {g g' : Fin 4} (h : g ≠ g')
    (a : Fin 3) : |σ.EP (groupPorts {g, g'}) (σ.ev (display {g, g'} ∩ groupReports g g' a)) -
      σ.s ^ 76 * pairWeight σ.s a| ≤ 5 * √σ.t := by
  have h₁ := σ.near.two_groups g g' h a
  rw [Set.inter_assoc, mul_assoc (σ.t ^ 78)] at h₁
  exact abs_EP_row ht (card_pairPorts h)
    (abs_s_pow_mul_le_one 76 (abs_pairWeight_le s_mem_Icc a)) h₁

/-- Row `three_groups`: the weak orders of three displayed groups. -/
theorem abs_EP_groupOrder_sub_le (ht : σ.t ≤ 1 / 1000000) {G : Fin 3 → Fin 4} (hG : G.Injective)
    {o : Fin 3 → Fin 3} (ho : IsRanking o) :
    |σ.EP (groupPorts (univ.image G)) (σ.ev (groupOrder G o)) -
      σ.s ^ 114 * orderWeight₃ σ.s o| ≤ 5 * √σ.t := by
  have h₁ := σ.near.three_groups G hG o ho
  rw [Set.inter_assoc, mul_assoc (σ.t ^ 117)] at h₁
  exact abs_EP_row ht (by rw [card_groupPorts, card_image_of_injective _ hG, card_univ,
    Fintype.card_fin]) (abs_s_pow_mul_le_one 114 (abs_orderWeight₃_le s_mem_Icc o)) h₁

/-- Row `four_groups`: four displayed groups with equal names. -/
theorem abs_EP_four_groups_sub_le (ht : σ.t ≤ 1 / 1000000) :
    |σ.EP univ (σ.ev (display univ ∩ {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1})) -
      σ.s ^ 155| ≤ 5 * √σ.t := by
  have h₁ := σ.near.four_groups
  rw [Set.inter_assoc] at h₁
  exact abs_EP_row ht (by rw [card_univ, card_port]) (abs_s_pow_le_one 155) h₁

/-- Row `port_one`: the exact reports of a port against a displayed opponent. -/
theorem abs_EP_reports_sub_le (ht : σ.t ≤ 1 / 1000000) {x : Port} {g : Fin 4}
    (h : Opponent x g) (a : Fin 3) :
    |σ.EP (insert x (groupPorts {g})) (σ.ev (display {g} ∩ reports x g a)) -
      σ.s ^ 38 * pairWeight σ.s a| ≤ 5 * √σ.t := by
  have h₁ := σ.near.port_one x g h a
  rw [Set.inter_assoc, mul_assoc (σ.t ^ 40)] at h₁
  exact abs_EP_row ht (by rw [card_insert_of_notMem h.notMem_groupPorts, card_groupPorts,
    card_singleton]) (abs_s_pow_mul_le_one 38 (abs_pairWeight_le s_mem_Icc a)) h₁

section Port

variable {x : Port} {g g' : Fin 4}

private theorem card_insert_pairPorts (hg : g ≠ g') (h : Opponent x g) (h' : Opponent x g') :
    (insert x (groupPorts {g, g'})).card = 79 := by
  rw [card_insert_of_notMem (h.notMem_groupPorts_pair h'), card_pairPorts hg]

/-- Row `port_two`: the weak orders of a port and two displayed opponents. -/
theorem abs_EP_portOrder_sub_le (ht : σ.t ≤ 1 / 1000000) (hg : g ≠ g') (h : Opponent x g)
    (h' : Opponent x g') {o : Fin 3 → Fin 3} (ho : IsRanking o) :
    |σ.EP (insert x (groupPorts {g, g'})) (σ.ev (portOrder x g g' o)) -
      σ.s ^ 76 * orderWeight₃ σ.s o| ≤ 5 * √σ.t := by
  have h₁ := σ.near.port_two x g g' hg h h' o ho
  simp only [Set.inter_assoc] at h₁
  rw [mul_assoc (σ.t ^ 79)] at h₁
  simp only [portOrder, Set.inter_assoc]
  exact abs_EP_row ht (card_insert_pairPorts hg h h')
    (abs_s_pow_mul_le_one 76 (abs_orderWeight₃_le s_mem_Icc o)) h₁

/-- Row `double`: the ten double reports, with an error that is small against `t`. -/
theorem sum_EP_double_le (ht : σ.t ≤ 1 / 1000000) (hg : g ≠ g') (h : Opponent x g)
    (h' : Opponent x g') :
    (doubleReports.map fun q => σ.EP (insert x (groupPorts {g, g'}))
      (σ.ev (display {g, g'} ∩ matching g g' q.1 ∩ signBit x g q.2.1 ∩ signBit x g' q.2.2))).sum ≤
        σ.t * (σ.s ^ 76 * doubleWeight σ.s + 5 * √σ.t) := by
  have h₁ := σ.near.double x g g' hg h h'
  simp only [Set.inter_assoc, ← EP_ev_mul (ht.trans (by norm_num : _ ≤ (1 : ℝ) / 1000)),
    List.sum_map_mul_right] at h₁ ⊢
  generalize (List.map _ doubleReports : List ℝ).sum = X at h₁ ⊢
  rw [← div_le_iff₀' σ.t_pos, ← sub_le_iff_le_add']
  refine (le_abs_self _).trans (abs_sub_le_of_row ht (card_insert_pairPorts hg h h')
    (abs_s_pow_mul_le_one 76 (abs_doubleWeight_le s_mem_Icc)) ?_)
  refine le_of_mul_le_mul_left ?_ σ.t_pos
  rw [← abs_of_pos σ.t_pos, ← abs_mul, abs_of_pos σ.t_pos, mul_sub, ← mul_assoc, ← mul_assoc,
    mul_div_cancel₀ _ σ.t_pos.ne']
  convert h₁ using 1 <;> ring_nf

end Port

/-! ### One further port -/

/-- The probabilities of the patterns `J.active` and `insert y J.active` have the ratio
`(1 - t) / t`, up to a high power of `t`. -/
private theorem abs_pattern_sub_pattern_insert_le (ht : σ.t ≤ 1 / 1000) {y : Port} (hy : y ∉ A) :
    |σ.t * bernExp σ.p (σ.ev (activePattern A)) -
      (1 - σ.t) * bernExp σ.p (σ.ev (activePattern (insert y A)))| ≤ σ.t ^ 998 := by
  have h₁ := abs_bernExp_activePattern_sub_le ht A
  have h₂ := abs_bernExp_activePattern_sub_le ht (insert y A)
  have hk := card_le_port (insert y A)
  rw [card_insert_of_notMem hy] at h₂ hk
  rw [show 156 - A.card = 156 - (A.card + 1) + 1 by lia, pow_succ (1 - σ.t)] at h₁
  rw [pow_succ σ.t] at h₂
  have h0 := σ.t_pos.le
  have h0' : 0 ≤ 1 - σ.t := by linarith
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁.1 h0, mul_le_mul_of_nonneg_left h₁.2 h0,
    mul_le_mul_of_nonneg_left h₂.1 h0', mul_le_mul_of_nonneg_left h₂.2 h0']

/-- One further port changes the conditional probability of a local test by a tiny amount. -/
theorem abs_EP_insert_event_sub_le (ht : σ.t ≤ 1 / 1000) {J : LocalTest} (hJ : J.Admissible)
    {y : Port} (hy : y ∉ J.active) :
    |σ.EP (insert y J.active) (σ.ev J.event) - σ.EP J.active (σ.ev J.event)| ≤ σ.t ^ 500 := by
  have h₁ := σ.near.insensitive J hJ y hy
  have h₂ := abs_pattern_sub_pattern_insert_le ht hy
  have hπ := pow_div_two_le_bernExp_activePattern ht J.active
  have hx : σ.EP (insert y J.active) (σ.ev J.event) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨EP_nonneg (σ.ev_nonneg _), by
      linarith [EP_nonneg (A := insert y J.active) (σ.ev_nonneg J.eventᶜ), EP_ev_compl
        (A := insert y J.active) ht J.event]⟩
  rw [← EP_ev_mul ht, ← EP_ev_mul ht] at h₁
  have h₃ := (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans h₂
  nth_rw 1 [← abs_of_nonneg hx.1] at h₃
  rw [← abs_mul] at h₃
  have h₄ : 2 * σ.t ^ precision ≤ σ.t ^ 998 :=
    mul_pow_le_pow ht (by norm_num) (by norm_num [precision])
  have h₅ := mul_pow_le_pow ht (C := 4) (m := 657) (n := 998) (by norm_num) (by norm_num)
  have h₆ := mul_le_mul_of_nonneg_left hπ (pow_nonneg σ.t_pos.le 501)
  have h₇ : 0 < σ.t * bernExp σ.p (σ.ev (activePattern J.active)) :=
    mul_pos σ.t_pos (bernExp_activePattern_pos ht _)
  rw [abs_sub_comm]
  refine le_of_mul_le_mul_right ?_ h₇
  rw [← abs_of_pos h₇, ← abs_mul, abs_of_pos h₇]
  rw [show σ.t ^ 657 = σ.t ^ 501 * σ.t ^ 156 by ring] at h₅
  rw [show σ.t ^ 501 = σ.t ^ 500 * σ.t by ring] at h₅ h₆
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]

/-- **One further port**: a localized test agrees with its event also beside one further active
port. -/
theorem Fields.EP_insert_abs_loc_sub_ev_le (ht : σ.t ≤ 1 / 1000) (F : σ.Fields) {J : LocalTest}
    (hJ : J.Admissible) {y : Port} (hy : y ∉ J.active) :
    σ.EP (insert y J.active) (fun ω => |F.loc J ω - σ.ev J.event ω|) ≤ 8 * σ.t ^ 500 := by
  have h := (abs_le.1 (abs_EP_insert_event_sub_le ht hJ hy)).2
  linarith [F.EP_abs_loc_sub_ev_le_of_le ht hJ (subset_insert y _) (κ := σ.t ^ 500) (by linarith)]

end Setup

end Percolation.SiteRegister
