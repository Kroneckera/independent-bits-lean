/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Defs
public import Percolation.Undecidability.Site.Network.NameTables
public import Percolation.Undecidability.Site.Network.Names
public import Percolation.Undecidability.Site.Network.Patterns
import PosetLaws.Tools.Algebra.Sums

/-!
# The site networks pass the register tests

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

For every `k ≥ 1` and `0 < t < 1` the law `networkLaw k t` of the site network with `k` names
satisfies `IsRegisterLaw` at `s = 1 / k` with the absolute error `0` for the guards and the
insensitivity of the local tests, and with the relative error `tableConst k * t` for the tables
(`isRegisterLaw_networkLaw`, `exists_mem_siteLaws_isRegisterLaw`). There is one theorem for each
condition.

The tables follow from one estimate: an event has to first order the probability `(t / k) ^ M` times
the number of its families of open names with the least number `M` of names in total
(`abs_lawProb_networkLaw_sub_le`). On the pattern of `m` full groups that are all displayed, the
groups are synchronized (`mem_pattern_display_iff`), so `M = 39 m`, and the families of an event
that depends on the names are counted by families of names (`abs_lawProb_names_sub_le`). One further
port adds one name in the tables `port_one` and `port_two`, and two names in the table `double`
(`abs_lawProb_port_sub_le`).
-/

@[expose] public section

open PosetLaws.Tools (rankSign pairWeight orderWeight₃ doubleReports doubleWeight)
open Finset
open scoped Percolation.Partitions

namespace Percolation

namespace SiteRegister

variable {k : ℕ} {t : ℝ}

/-! ### Exact conditions -/

/-- The guards of the network have probability `t`. -/
theorem lawProb_networkLaw_guard (hk : 0 < k) (h₁ : t ≤ 1) (x : Port) :
    lawProb (networkLaw k t) (guard x) = t := by
  simpa [lawProb_networkLaw, hitPartition_mem_guard_iff] using hitProb_forall_nonempty hk h₁ {x}

/-- The guards of the network are independent. -/
theorem lawProb_networkLaw_guard_inter (hk : 0 < k) (h₁ : t ≤ 1) {x y : Port} (hxy : x ≠ y) :
    lawProb (networkLaw k t) (guard x ∩ guard y) = t ^ 2 := by
  simpa [lawProb_networkLaw, hitPartition_mem_guard_iff, card_pair hxy] using
    hitProb_forall_nonempty hk h₁ {x, y}

/-- The local tests do not feel the activation of one further port. -/
theorem lawProb_networkLaw_insensitive (hk : 0 < k) (h₁ : t ≤ 1) {J : LocalTest}
    (hJ : J.Admissible) {y : Port} (hy : y ∉ J.active) :
    t * lawProb (networkLaw k t) (activePattern J.active ∩ J.event) =
      (1 - t) * lawProb (networkLaw k t) (activePattern (insert y J.active) ∩ J.event) := by
  have h (A : Finset Port) : {N : Port → Finset (Fin k) | hitPartition N ∈
      activePattern A ∩ J.event} = {N | (∀ x, (N x).Nonempty ↔ x ∈ A) ∧
        N ∈ {N | hitPartition N ∈ J.event}} := by
    ext N
    exact and_congr_left fun _ => mem_activePattern_iff
  rw [lawProb_networkLaw, lawProb_networkLaw, h, h]
  exact hitProb_insert hk h₁ hy fun N hN B _ => mem_event_update_iff hJ hy hN B

/-! ### Events that are read off the names -/

/-- A constant for the errors of all tables of the network law with `k` names; the factor `10` is
for the ten double reports. -/
noncomputable def tableConst (k : ℕ) : ℝ :=
  10 * (156 * 2 ^ (156 * k))

/-- **Tables to first order.** Let all families of open names in the event `E` have at least `M`
names in total, and let `c = k ^ M s ^ i W`, `s = 1 / k`, of them have exactly `M` names. Then `E`
has the probability `t ^ M s ^ i W` up to `O(t ^ (M + 1))`. -/
theorem abs_lawProb_networkLaw_sub_le (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1)
    {E : Set (Setoid RegTerminal)} {M i c : ℕ} {W : ℝ} (hM : M ≤ 156)
    (hE : ∀ N ∈ {N : Port → Finset (Fin k) | hitPartition N ∈ E}, M ≤ ∑ x, #(N x))
    (hc : Nat.card {N : Port → Finset (Fin k) // N ∈ {N | hitPartition N ∈ E} ∧
      ∑ x, #(N x) = M} = c) (hW : (c : ℝ) = k ^ M * ((k : ℝ)⁻¹ ^ i * W)) :
    |lawProb (networkLaw k t) E - t ^ M * (k : ℝ)⁻¹ ^ i * W| ≤ tableConst k / 10 * t * t ^ M := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h := abs_hitProb_sub_le hk h₀ h₁ hM hE hc
  rw [← lawProb_networkLaw, hW, mul_pow, inv_pow (k : ℝ) M] at h
  convert h using 3
  · field_simp
  · rw [tableConst, mul_div_cancel_left₀ _ (by norm_num)]

/-- The constant of a single table is at most `tableConst`. -/
private theorem tableConst_div_le (h₀ : 0 < t) (M : ℕ) :
    tableConst k / 10 * t * t ^ M ≤ tableConst k * t * t ^ M := by
  have : 0 ≤ tableConst k := by unfold tableConst; positivity
  gcongr
  linarith

section Tables

variable {m : ℕ} {g : Fin m → Fin 4}

/-- **Tables on full groups.** Let the event `E` be read off the names `n` of the groups by the
condition `P n`, which holds for `k ^ m W` families of names. Up to `O(t)` relative to `t ^ (39 m)`,
the probability of `E` on the displayed pattern of the groups is `t ^ (39 m) s ^ (38 m) W`. -/
theorem abs_lawProb_names_sub_le (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1) (hg : g.Injective)
    {E : Set (Setoid RegTerminal)} (P : (Fin m → Fin k) → Prop) [DecidablePred P]
    (hE : ∀ (N : Port → Finset (Fin k)) (n : Fin m → Fin k),
      (∀ x : Port, (∀ i, x.1 ≠ g i) → N x = ∅) → (∀ i, Synchronized N (g i) (n i)) →
        (hitPartition N ∈ E ↔ P n)) {W : ℝ} (hW : (#{n | P n} : ℝ) = k ^ m * W) :
    |lawProb (networkLaw k t) (activePattern (groupPorts (univ.image g)) ∩
        display (univ.image g) ∩ E) - t ^ (39 * m) * (k : ℝ)⁻¹ ^ (38 * m) * W| ≤
      tableConst k * t * t ^ (39 * m) := by
  have hm : m ≤ 4 := by simpa using Fintype.card_le_of_injective g hg
  have h := card_synchronized hg (E := {N | hitPartition N ∈
    activePattern (groupPorts (univ.image g)) ∩ display (univ.image g) ∩ E}) P fun N => by
      rw [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_pattern_display_iff hk hg, and_assoc]
      exact and_congr_right fun hN => ⟨fun ⟨⟨n, hn⟩, h⟩ => ⟨n, (hE N n hN hn).1 h, hn⟩,
        fun ⟨n, h, hn⟩ => ⟨⟨n, hn⟩, (hE N n hN hn).2 h⟩⟩
  refine (abs_lawProb_networkLaw_sub_le hk h₀ h₁ (by omega) (fun N hN => (h.1 N hN).ge) h.2
    ?_).trans (tableConst_div_le h₀ _)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [hW, show 39 * m = 38 * m + m by ring, pow_add, inv_pow]
  field_simp

/-- **Tables with one further port.** Let the event `E` be read off the names `n` of the groups and
the names `A` of the port `x` by the condition `P n A`, which needs at least `j` names, and holds
for `k ^ (m + j) W` pairs `(n, A)` with `j` names. Up to `O(t)` relative to `t ^ (39 m + j)`, the
probability of `E` on the displayed pattern of the groups and `x` is `t ^ (39 m + j) s ^ (38 m) W`.
-/
theorem abs_lawProb_port_sub_le (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1) (hm : m ≤ 2)
    (hg : g.Injective) {x : Port} (hx : ∀ i, x.1 ≠ g i) {E : Set (Setoid RegTerminal)}
    (P : (Fin m → Fin k) → Finset (Fin k) → Prop) [∀ n, DecidablePred (P n)]
    (hE : ∀ (N : Port → Finset (Fin k)) (n : Fin m → Fin k),
      (∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅) → (∀ i, Synchronized N (g i) (n i)) →
        (hitPartition N ∈ E ↔ P n (N x))) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hP : ∀ n A, P n A → j ≤ #A) {W : ℝ} (hW : (#{p : (Fin m → Fin k) × Finset (Fin k) |
      #p.2 = j ∧ P p.1 p.2} : ℝ) = k ^ (m + j) * W) :
    |lawProb (networkLaw k t) (activePattern (insert x (groupPorts (univ.image g))) ∩
        display (univ.image g) ∩ E) - t ^ (39 * m + j) * (k : ℝ)⁻¹ ^ (38 * m) * W| ≤
      tableConst k / 10 * t * t ^ (39 * m + j) := by
  have h := card_synchronized_port hg hx (E := {N | hitPartition N ∈
    activePattern (insert x (groupPorts (univ.image g))) ∩ display (univ.image g) ∩ E}) P
      (fun N => ?_) j
  · refine abs_lawProb_networkLaw_sub_le hk h₀ h₁ (by omega) (fun N hN => ?_) h.2 ?_
    · rw [h.1 N hN]
      obtain ⟨⟨-, hN', n, hn⟩, hNE⟩ := (Set.mem_inter_iff _ _ _).1 hN |>.imp_left
        (mem_pattern_display_port_iff hk hg).1
      exact Nat.add_le_add_left (hP _ _ ((hE N n hN' hn).1 hNE)) _
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [hW, show 39 * m + j = 38 * m + (m + j) by ring, pow_add (k : ℝ) (38 * m), inv_pow]
      field_simp
  · rw [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_pattern_display_port_iff hk hg]
    constructor
    · rintro ⟨⟨-, hN, n, hn⟩, h⟩
      exact ⟨hN, n, (hE N n hN hn).1 h, hn⟩
    · rintro ⟨hN, n, h, hn⟩
      exact ⟨⟨card_pos.1 (hj.trans (hP _ _ h)), hN, n, hn⟩, (hE N n hN hn).2 h⟩

/-- One name at the further port: the pairs of names of the groups and of the port, as families of
`m + 1` names. -/
theorem card_filter_singleton (Q : (Fin m → Fin k) → Finset (Fin k) → Prop)
    [∀ n, DecidablePred (Q n)] :
    #{p : (Fin m → Fin k) × Finset (Fin k) | #p.2 = 1 ∧ Q p.1 p.2} =
      #{c : Fin (m + 1) → Fin k | Q (Fin.tail c) {c 0}} := by
  symm
  refine card_bij (fun c _ => (Fin.tail c, {c 0})) (fun c hc => by simpa using hc)
    (fun c _ c' _ h => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail c', h₁, singleton_inj.1 h₂]
  · rintro ⟨n, A⟩ hp
    obtain ⟨hA, hQ⟩ := (mem_filter.1 hp).2
    obtain ⟨a, rfl⟩ := card_eq_one.1 hA
    exact ⟨Fin.cons a n, by simpa using hQ, by simp⟩

/-- **Tables with one further port that needs one name**: `abs_lawProb_port_sub_le` for `j = 1`,
with the names of the port and of the groups as one family of `m + 1` names. -/
theorem abs_lawProb_port_one_sub_le (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1) (hm : m ≤ 2)
    (hg : g.Injective) {x : Port} (hx : ∀ i, x.1 ≠ g i) {E : Set (Setoid RegTerminal)}
    (P : (Fin m → Fin k) → Finset (Fin k) → Prop) [∀ n, DecidablePred (P n)]
    (hE : ∀ (N : Port → Finset (Fin k)) (n : Fin m → Fin k),
      (∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅) → (∀ i, Synchronized N (g i) (n i)) →
        (hitPartition N ∈ E ↔ P n (N x))) (hP : ∀ n A, P n A → A.Nonempty) {W : ℝ}
    (hW : (#{c : Fin (m + 1) → Fin k | P (Fin.tail c) {c 0}} : ℝ) = k ^ (m + 1) * W) :
    |lawProb (networkLaw k t) (activePattern (insert x (groupPorts (univ.image g))) ∩
        display (univ.image g) ∩ E) - t ^ (39 * m + 1) * (k : ℝ)⁻¹ ^ (38 * m) * W| ≤
      tableConst k * t * t ^ (39 * m + 1) :=
  (abs_lawProb_port_sub_le hk h₀ h₁ hm hg hx P hE le_rfl one_le_two
    (fun n A h => (hP n A h).card_pos)
      (by rw [card_filter_singleton P, hW])).trans (tableConst_div_le h₀ _)

end Tables

/-- Two groups as the values of a family. -/
private theorem pair_eq_image (g g' : Fin 4) :
    ({g, g'} : Finset (Fin 4)) = univ.image ![g, g'] := by
  ext h
  simp [Fin.exists_fin_two, eq_comm]

/-- Two different groups form an injective family. -/
private theorem pair_injective {g g' : Fin 4} (hgg' : g ≠ g') : Function.Injective ![g, g'] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### The tables -/

section Conditions

variable (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1)

include hk h₀ h₁

/-- The condition `one_group` for the network law. -/
theorem networkLaw_one_group (g : Fin 4) :
    |lawProb (networkLaw k t) (activePattern (groupPorts {g}) ∩ display {g}) -
      t ^ 39 * (k : ℝ)⁻¹ ^ 38| ≤ tableConst k * t * t ^ 39 := by
  have h := abs_lawProb_names_sub_le hk h₀ h₁ (g := ![g]) (Function.injective_of_subsingleton _)
    (E := Set.univ) (fun _ => True) (fun _ _ _ _ => by simp) (W := 1) (by simp)
  simpa using h

/-- The condition `one_of_two` for the network law. -/
theorem networkLaw_one_of_two {g g' : Fin 4} (hgg' : g ≠ g') :
    |lawProb (networkLaw k t) (activePattern (groupPorts {g, g'}) ∩ display {g}) -
      t ^ 78 * (k : ℝ)⁻¹ ^ 38| ≤ tableConst k * t * t ^ 78 := by
  have h := card_two (k := k) hgg' (E := {N | hitPartition N ∈
    activePattern (groupPorts {g, g'}) ∩ display {g}}) fun _ =>
      mem_pattern_display_singleton_iff hgg'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simpa using (abs_lawProb_networkLaw_sub_le hk h₀ h₁ (by norm_num) h.1 h.2 (i := 38) (W := 1) (by
    push_cast
    field_simp)).trans (tableConst_div_le h₀ _)

/-- The condition `two_display` for the network law. -/
theorem networkLaw_two_display {g g' : Fin 4} (hgg' : g ≠ g') :
    |lawProb (networkLaw k t) (activePattern (groupPorts {g, g'}) ∩ display {g, g'}) -
      t ^ 78 * (k : ℝ)⁻¹ ^ 76| ≤ tableConst k * t * t ^ 78 := by
  have h := abs_lawProb_names_sub_le hk h₀ h₁ (pair_injective hgg')
    (E := Set.univ) (fun _ => True) (fun _ _ _ _ => by simp) (W := 1) (by simp)
  rwa [Set.inter_univ, mul_one, ← pair_eq_image] at h

/-- The condition `two_groups` for the network law. -/
theorem networkLaw_two_groups {g g' : Fin 4} (hgg' : g ≠ g') (a : Fin 3) :
    |lawProb (networkLaw k t) (activePattern (groupPorts {g, g'}) ∩ display {g, g'} ∩
        groupReports g g' a) - t ^ 78 * (k : ℝ)⁻¹ ^ 76 * pairWeight (k : ℝ)⁻¹ a| ≤
      tableConst k * t * t ^ 78 := by
  rw [pair_eq_image]
  exact abs_lawProb_names_sub_le hk h₀ h₁ (pair_injective hgg')
    (fun n => rankSign (n 0) (n 1) = a) (fun _ _ hN hn => mem_groupReports_iff_rankSign hk
      (pair_injective hgg') (by norm_num) hN hn (i := 0) (j := 1) zero_ne_one a)
    (card_filter_rankSign hk a)

/-- The condition `three_groups` for the network law. -/
theorem networkLaw_three_groups {g : Fin 3 → Fin 4} (hg : g.Injective) (o : Fin 3 → Fin 3) :
    |lawProb (networkLaw k t) (activePattern (groupPorts (univ.image g)) ∩
        display (univ.image g) ∩
          {π | ∀ i j, i ≠ j → π ∈ groupReports (g i) (g j) (rankSign (o i) (o j))}) -
      t ^ 117 * (k : ℝ)⁻¹ ^ 114 * orderWeight₃ (k : ℝ)⁻¹ o| ≤ tableConst k * t * t ^ 117 := by
  refine abs_lawProb_names_sub_le hk h₀ h₁ hg
    (fun n => ∀ i j, rankSign (n i) (n j) = rankSign (o i) (o j)) (fun N n hN hn => ?_)
    (card_filter_order₃ hk o)
  refine forall₂_congr fun i j => ?_
  by_cases hij : i = j
  · simp [hij, rankSign]
  · simpa [hij] using mem_groupReports_iff_rankSign hk hg le_rfl hN hn hij _

/-- The condition `four_groups` for the network law. -/
theorem networkLaw_four_groups :
    |lawProb (networkLaw k t) (activePattern univ ∩ display univ ∩
        {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1}) - t ^ 156 * (k : ℝ)⁻¹ ^ 155| ≤
      tableConst k * t * t ^ 156 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h := abs_lawProb_names_sub_le hk h₀ h₁ (g := id) Function.injective_id
    (E := {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1}) (fun n => ∀ i j, n i = n j)
    (fun _ _ _ hn => forall_mem_groupReports_one_iff hn) (W := (k : ℝ)⁻¹ ^ 3) (by
      rw [card_filter_forall_eq]
      field_simp)
  have hports : groupPorts (univ : Finset (Fin 4)) = univ := by
    ext x
    simp
  rwa [image_id, hports, mul_assoc, ← pow_add] at h

/-- The condition `port_one` for the network law. -/
theorem networkLaw_port_one {x : Port} {g : Fin 4} (hx : Opponent x g) (a : Fin 3) :
    |lawProb (networkLaw k t) (activePattern (insert x (groupPorts {g})) ∩ display {g} ∩
        reports x g a) - t ^ 40 * (k : ℝ)⁻¹ ^ 38 * pairWeight (k : ℝ)⁻¹ a| ≤
      tableConst k * t * t ^ 40 := by
  have hg : Function.Injective ![g] := Function.injective_of_subsingleton _
  have hx' : ∀ i : Fin 1, Opponent x (![g] i) := Fin.forall_fin_one.2 hx
  have h := abs_lawProb_port_one_sub_le hk h₀ h₁ (by norm_num) hg (fun i => (hx' i).ne)
    (E := reports x g a) (fun n A => ∀ b, (∃ d ∈ A, rankSign d (n 0) = b) ↔ b = a)
    (fun N n hN hn => mem_reports_iff_rankSign hk hg hx' hN hn 0 a)
    (fun n A h => let ⟨d, hd, _⟩ := (h a).2 rfl; ⟨d, hd⟩) (W := pairWeight (k : ℝ)⁻¹ a) (by
      simp only [forall_exists_mem_singleton_iff]
      exact card_filter_rankSign hk a)
  simpa using h

/-- The condition `port_two` for the network law. -/
theorem networkLaw_port_two {x : Port} {g g' : Fin 4} (hgg' : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') (o : Fin 3 → Fin 3) :
    |lawProb (networkLaw k t) (activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩
        reports x g (rankSign (o 0) (o 1)) ∩ reports x g' (rankSign (o 0) (o 2)) ∩
          matchingReports g g' (rankSign (o 1) (o 2))) -
      t ^ 79 * (k : ℝ)⁻¹ ^ 76 * orderWeight₃ (k : ℝ)⁻¹ o| ≤ tableConst k * t * t ^ 79 := by
  have hg := pair_injective hgg'
  have hxs : ∀ i : Fin 2, Opponent x (![g, g'] i) := Fin.forall_fin_two.2 ⟨hx, hx'⟩
  rw [Set.inter_assoc, Set.inter_assoc, pair_eq_image]
  refine abs_lawProb_port_one_sub_le hk h₀ h₁ le_rfl hg (fun i => (hxs i).ne)
    (fun n A => (∀ b, (∃ d ∈ A, rankSign d (n 0) = b) ↔ b = rankSign (o 0) (o 1)) ∧
      (∀ b, (∃ d ∈ A, rankSign d (n 1) = b) ↔ b = rankSign (o 0) (o 2)) ∧
        rankSign (n 0) (n 1) = rankSign (o 1) (o 2))
    (fun N n hN hn => and_congr (mem_reports_iff_rankSign hk hg hxs hN hn 0 _)
      (and_congr (mem_reports_iff_rankSign hk hg hxs hN hn 1 _)
        (mem_matchingReports_iff_rankSign hg hN hn _)))
    (fun n A h => let ⟨d, hd, _⟩ := (h.1 _).2 rfl; ⟨d, hd⟩) ?_
  simp only [forall_exists_mem_singleton_iff]
  refine Eq.trans ?_ (card_filter_order₃ hk o)
  simp only [forall_rankSign_eq_iff]
  rfl

/-- The condition `double` for the network law: the port has two names. -/
theorem networkLaw_double {x : Port} {g g' : Fin 4} (hgg' : g ≠ g') (hx : Opponent x g)
    (hx' : Opponent x g') :
    |(doubleReports.map fun q => lawProb (networkLaw k t)
        (activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩ matching g g' q.1 ∩
          signBit x g q.2.1 ∩ signBit x g' q.2.2)).sum -
      t ^ 80 * (k : ℝ)⁻¹ ^ 76 * doubleWeight (k : ℝ)⁻¹| ≤ tableConst k * t * t ^ 80 := by
  have hg := pair_injective hgg'
  have hxs : ∀ i : Fin 2, Opponent x (![g, g'] i) := Fin.forall_fin_two.2 ⟨hx, hx'⟩
  have hk' : (k : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.2 hk.ne')
  have h := PosetLaws.Tools.abs_list_sum_map_sub_le doubleReports _ _ _ fun q hq =>
    abs_lawProb_port_sub_le hk h₀ h₁ le_rfl hg (fun i => (hxs i).ne)
      (E := matching g g' q.1 ∩ (signBit x g q.2.1 ∩ signBit x g' q.2.2))
      (fun n A => rankSign (n 0) (n 1) = q.1 ∧ (∃ d ∈ A, rankSign d (n 0) = q.2.1) ∧
        ∃ d ∈ A, rankSign d (n 1) = q.2.2)
      (fun N n hN hn => and_congr (mem_matching_iff_rankSign hg hN hn _)
        (and_congr (mem_signBit_iff_rankSign hk hg hxs hN hn 0 _)
          (mem_signBit_iff_rankSign hk hg hxs hN hn 1 _)))
      one_le_two le_rfl (fun n A ⟨h, ⟨d, hd, hd'⟩, e, he, he'⟩ => by
        by_contra hA
        obtain rfl : d = e := card_le_one.1 (by omega) d hd e he
        exact not_doubleReport hq (n 0) (n 1) d ⟨h, hd', he'⟩) (mul_inv_cancel_left₀ hk' _).symm
  rw [List.sum_map_mul_left, List.sum_map_mul_left, sum_card_doubleReports hk,
    inv_mul_cancel_left₀ hk'] at h
  simp only [Set.inter_assoc, pair_eq_image g g'] at h ⊢
  refine h.trans_eq ?_
  simp only [doubleReports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The network law passes the register tests** at `s = 1 / k`. -/
theorem isRegisterLaw_networkLaw :
    IsRegisterLaw (networkLaw k t) (k : ℝ)⁻¹ t 0 (tableConst k * t) where
  guard_one x := by rw [lawProb_networkLaw_guard hk h₁.le, sub_self, abs_zero]
  guard_two x y hxy := by rw [lawProb_networkLaw_guard_inter hk h₁.le hxy, sub_self, abs_zero]
  insensitive J hJ y hy := by
    rw [lawProb_networkLaw_insensitive hk h₁.le hJ hy, sub_self, abs_zero]
  one_group := networkLaw_one_group hk h₀ h₁
  one_of_two _ _ := networkLaw_one_of_two hk h₀ h₁
  two_display _ _ := networkLaw_two_display hk h₀ h₁
  two_groups _ _ := networkLaw_two_groups hk h₀ h₁
  three_groups _ hg o _ := networkLaw_three_groups hk h₀ h₁ hg o
  four_groups := networkLaw_four_groups hk h₀ h₁
  port_one _ _ := networkLaw_port_one hk h₀ h₁
  port_two _ _ _ hgg' hx hx' o _ := networkLaw_port_two hk h₀ h₁ hgg' hx hx' o
  double _ _ _ := networkLaw_double hk h₀ h₁

end Conditions

/-- **Witnesses**: at `s = 1 / k` a site network satisfies the precise conditions exactly and the
tables up to `O(t)`; the constant depends on `k`. -/
theorem exists_mem_siteLaws_isRegisterLaw {k : ℕ} (hk : 0 < k) : ∃ C t₁ : ℝ, 0 < t₁ ∧
    ∀ t : ℝ, 0 < t → t < t₁ → ∃ μ ∈ siteLaws RegTerminal, IsRegisterLaw μ (k : ℝ)⁻¹ t 0 (C * t) :=
  ⟨tableConst k, 1, one_pos, fun t h₀ h₁ => ⟨networkLaw k t, networkLaw_mem_siteLaws k h₀.le h₁.le,
    isRegisterLaw_networkLaw hk h₀ h₁⟩⟩

end SiteRegister

end Percolation
