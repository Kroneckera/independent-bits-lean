/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

/-!
# Limits of monotone functions of time

Mathlib-only tool. Outline: `GUIDE.md` §1.9. These facts turn the convergence of mean curves at
countably many times into statements about crossings of a level.

* `exists_strictMono_tendsto_of_bounded`: **diagonal extraction**, a bounded sequence of real
  functions on a countable type has a subsequence that converges at every point.
* `exists_crossing_window`, `exists_window`: if a nondecreasing function on a dense set of times
  takes a value `s` at most once and exceeds it, then it crosses `s` in arbitrarily short windows,
  and so do functions that converge to it.
* `abs_sub_le_two_mul_of_grid`: the **grid lemma**; a nondecreasing function that is within `δ` of
  a continuous nondecreasing curve at the times at which the curve reaches the levels `i δ` is
  within `2 δ` of it at all times.
-/

@[expose] public section

open Filter Topology

/-- **Diagonal extraction**: a bounded sequence of real functions on a countable type has a
subsequence that converges at every point. -/
theorem exists_strictMono_tendsto_of_bounded {ι : Type*} [Countable ι] {x : ℕ → ι → ℝ} {C : ℝ}
    (hC : ∀ n i, |x n i| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a : ι → ℝ, ∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (a i)) := by
  obtain ⟨a, -, φ, hφ, h⟩ := (isCompact_univ_pi fun _ : ι =>
    isCompact_Icc (a := -C) (b := C)).tendsto_subseq (x := x)
      fun n => Set.mem_univ_pi.2 fun i => abs_le.1 (hC n i)
  exact ⟨φ, hφ, a, fun i => tendsto_pi_nhds.1 h i⟩

/-- **A single crossing gives short windows.** Let `μ` be nondecreasing on a set `Q ⊆ [0, ∞)` of
times that is dense in `[0, ∞)`, let `μ` take the value `s` at most once on `Q`, and let it exceed
`s` somewhere on `Q`. Then for every `η > 0` there are times `t₁ ≤ t₂ ≤ t₁ + η` with `t₂ ∈ Q`,
`μ t₂ > s`, and either `t₁ = 0` or `t₁ ∈ Q` and `μ t₁ < s`. -/
theorem exists_crossing_window {Q : Set ℝ} (hQ0 : ∀ q ∈ Q, 0 ≤ q)
    (hQ : ∀ a b, 0 ≤ a → a < b → ∃ q ∈ Q, a < q ∧ q < b) {μ : ℝ → ℝ} (hμ : MonotoneOn μ Q)
    {s : ℝ} (hsub : {t ∈ Q | μ t = s}.Subsingleton) (hup : ∃ t ∈ Q, s < μ t) {η : ℝ}
    (hη : 0 < η) :
    ∃ t₁ t₂, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ - t₁ ≤ η ∧ t₂ ∈ Q ∧ s < μ t₂ ∧
      (t₁ = 0 ∨ t₁ ∈ Q ∧ μ t₁ < s) := by
  set B := {t ∈ Q | s < μ t}
  have hB : B.Nonempty := hup
  have hBb : BddBelow B := ⟨0, fun t ht => hQ0 t ht.1⟩
  obtain ⟨t₂, ht₂B, ht₂lt⟩ := Real.lt_sInf_add_pos hB hη
  have ht₂ge : sInf B ≤ t₂ := csInf_le hBb ht₂B
  have hle (q : ℝ) (hq : q ∈ Q) (hqlt : q < sInf B) : μ q ≤ s :=
    not_lt.1 fun h => (csInf_le hBb ⟨hq, h⟩).not_gt hqlt
  have hlow (q : ℝ) (hq : q ∈ Q) (hqlt : q < sInf B) : μ q < s := by
    refine (hle q hq hqlt).lt_of_ne fun heq => ?_
    obtain ⟨q', hq'Q, hqq', hq'lt⟩ := hQ q (sInf B) (hQ0 q hq) hqlt
    have hge' : s ≤ μ q' := by
      rw [← heq]
      exact hμ hq hq'Q hqq'.le
    exact hqq'.ne (hsub ⟨hq, heq⟩ ⟨hq'Q, le_antisymm (hle q' hq'Q hq'lt) hge'⟩)
  by_cases hsmall : t₂ ≤ η
  · exact ⟨0, t₂, le_rfl, hQ0 t₂ ht₂B.1, by linarith, ht₂B.1, ht₂B.2, Or.inl rfl⟩
  · push Not at hsmall
    obtain ⟨q, hqQ, hq₁, hq₂⟩ := hQ (t₂ - η) (sInf B) (by linarith) (by linarith)
    exact ⟨q, t₂, hQ0 q hqQ, (hq₂.trans_le ht₂ge).le, by linarith, ht₂B.1, ht₂B.2,
      Or.inr ⟨hqQ, hlow q hqQ hq₂⟩⟩

/-- **Windows from a single crossing of the limit.** If functions `m n` converge on a dense set
`Q ⊆ [0, ∞)` of times to a function `μ` that is nondecreasing on `Q`, takes the value `s` at most
once on `Q` and exceeds `s` somewhere on `Q`, then for every `η > 0` there are fixed times
`t₁ ≤ t₂ ≤ t₁ + η` and `δ > 0` such that eventually `m n t₂ ≥ s + δ`, and `t₁ = 0` or
`m n t₁ ≤ s - δ`. -/
theorem exists_window {m : ℕ → ℝ → ℝ} {Q : Set ℝ} (hQ0 : ∀ q ∈ Q, 0 ≤ q)
    (hQ : ∀ a b, 0 ≤ a → a < b → ∃ q ∈ Q, a < q ∧ q < b) {μ : ℝ → ℝ}
    (hconv : ∀ t ∈ Q, Tendsto (fun n => m n t) atTop (𝓝 (μ t))) (hμ : MonotoneOn μ Q) {s : ℝ}
    (hsub : {t ∈ Q | μ t = s}.Subsingleton) (hup : ∃ t ∈ Q, s < μ t) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ t₂ δ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ - t₁ ≤ η ∧ 0 < δ ∧
      ∀ᶠ n in atTop, (t₁ = 0 ∨ m n t₁ + δ ≤ s) ∧ s + δ ≤ m n t₂ := by
  obtain ⟨t₁, t₂, ht₁, h₁₂, hη', ht₂Q, hμ₂, h₁⟩ := exists_crossing_window hQ0 hQ hμ hsub hup hη
  rcases h₁ with rfl | ⟨ht₁Q, hμ₁⟩
  · refine ⟨0, t₂, (μ t₂ - s) / 2, le_rfl, h₁₂, hη', by linarith, ?_⟩
    filter_upwards [(hconv t₂ ht₂Q).eventually
      (lt_mem_nhds (show s + (μ t₂ - s) / 2 < μ t₂ by linarith))] with n hn
    exact ⟨Or.inl rfl, hn.le⟩
  · set d := min (μ t₂ - s) (s - μ t₁)
    have hd₁ : d ≤ s - μ t₁ := min_le_right _ _
    have hd₂ : d ≤ μ t₂ - s := min_le_left _ _
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    refine ⟨t₁, t₂, d / 2, ht₁, h₁₂, hη', half_pos hd, ?_⟩
    filter_upwards [(hconv t₂ ht₂Q).eventually (lt_mem_nhds (show s + d / 2 < μ t₂ by linarith)),
      (hconv t₁ ht₁Q).eventually (gt_mem_nhds (show μ t₁ < s - d / 2 by linarith))] with n h₂ h₁
    exact ⟨Or.inr (by linarith), h₂.le⟩

/-- **Grid lemma.** Let `m` be continuous and nondecreasing on `[0, ∞)` with `0 ≤ m ≤ c ≤ 1` and
limit `c`, and let `X ≤ c` be nondecreasing on `[0, ∞)`. If `X` is within `δ` of `m` at the first
times at which `m` reaches the levels `i δ`, `i ≤ ⌊1 / δ⌋`, then `X` is within `2 δ` of `m` at
every time `t ≥ 0`. -/
theorem abs_sub_le_two_mul_of_grid {m X : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hmc : ContinuousOn m (Set.Ici 0)) (hmm : MonotoneOn m (Set.Ici 0)) (hm0 : 0 ≤ m 0)
    (hmle : ∀ t, 0 ≤ t → m t ≤ c) (hc : c ≤ 1) (hlim : Tendsto m atTop (𝓝 c))
    (hXm : MonotoneOn X (Set.Ici 0)) (hXle : ∀ t, 0 ≤ t → X t ≤ c)
    (hgrid : ∀ i ≤ ⌊1 / δ⌋₊, |X (sInf {t | 0 ≤ t ∧ i * δ ≤ m t}) -
      m (sInf {t | 0 ≤ t ∧ i * δ ≤ m t})| ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) : |X t - m t| ≤ 2 * δ := by
  set K := ⌊1 / δ⌋₊
  have hτ (i : ℕ) (u : ℝ) (hu : 0 ≤ u) (hmu : (i : ℝ) * δ ≤ m u) :
      0 ≤ sInf {t | 0 ≤ t ∧ i * δ ≤ m t} ∧ sInf {t | 0 ≤ t ∧ i * δ ≤ m t} ≤ u ∧
        (i : ℝ) * δ ≤ m (sInf {t | 0 ≤ t ∧ i * δ ≤ m t}) := by
    have hbdd : BddBelow {t | 0 ≤ t ∧ (i : ℝ) * δ ≤ m t} := ⟨0, fun t ht => ht.1⟩
    have hcl : IsClosed {t | 0 ≤ t ∧ (i : ℝ) * δ ≤ m t} :=
      hmc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hmem := hcl.csInf_mem ⟨u, hu, hmu⟩ hbdd
    exact ⟨hmem.1, csInf_le hbdd ⟨hu, hmu⟩, hmem.2⟩
  have hmt0 : 0 ≤ m t := hm0.trans (hmm (Set.mem_Ici.2 le_rfl) ht ht)
  set i := min ⌊m t / δ⌋₊ K with hi
  have hile : (i : ℝ) * δ ≤ m t := by
    calc (i : ℝ) * δ ≤ ⌊m t / δ⌋₊ * δ := by gcongr; exact_mod_cast min_le_left _ _
      _ ≤ m t / δ * δ := by gcongr; exact Nat.floor_le (div_nonneg hmt0 hδ.le)
      _ = m t := div_mul_cancel₀ _ hδ.ne'
  have hK : 1 < ((K : ℝ) + 1) * δ := by
    have := Nat.lt_floor_add_one (1 / δ)
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hlt : m t < ((i : ℝ) + 1) * δ := by
    rcases min_choice ⌊m t / δ⌋₊ K with h | h
    · rw [hi, h]
      have := Nat.lt_floor_add_one (m t / δ)
      rw [div_lt_iff₀ hδ] at this
      linarith
    · rw [hi, h]
      linarith [hmle t ht]
  obtain ⟨ha0, hat, ham⟩ := hτ i t ht hile
  have hgi := abs_le.1 (hgrid i (min_le_right _ _))
  have hXa := hXm ha0 ht hat
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  by_cases hup : i + 1 ≤ K ∧ ∃ u, 0 ≤ u ∧ ((i + 1 : ℕ) : ℝ) * δ ≤ m u
  · obtain ⟨hiK, u, hu, hmu⟩ := hup
    obtain ⟨hb0, -, hbm⟩ := hτ (i + 1) u hu hmu
    set b := sInf {t | 0 ≤ t ∧ ((i + 1 : ℕ) : ℝ) * δ ≤ m t}
    push_cast at hbm
    have htb : t ≤ b := by
      by_contra h
      linarith [hmm hb0 ht (not_le.1 h).le]
    obtain ⟨c', hc', hmc'⟩ := intermediate_value_Icc htb
      (hmc.mono fun x hx => Set.mem_Ici.2 (ht.trans hx.1)) ⟨hlt.le, hbm⟩
    have hbc : b ≤ c' := csInf_le ⟨0, fun t ht => ht.1⟩
      ⟨ht.trans hc'.1, by rw [hmc']; push_cast; exact le_rfl⟩
    have hmb : m b ≤ ((i : ℝ) + 1) * δ := (hmm hb0 (ht.trans hc'.1) hbc).trans hmc'.le
    have hgb := abs_le.1 (hgrid (i + 1) hiK)
    have hXb := hXm ht hb0 htb
    linarith
  · have hci : c ≤ ((i : ℝ) + 1) * δ := by
      rcases not_and_or.1 hup with h | h
      · have : i = K := le_antisymm (min_le_right _ _) (by omega)
        rw [this]
        linarith
      · push Not at h
        exact le_of_tendsto hlim
          ((eventually_ge_atTop 0).mono fun u hu => by exact_mod_cast (h u hu).le)
    linarith [hXle t ht]
