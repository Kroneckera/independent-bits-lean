/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Topology.Order.Monotone
public import Percolation.Tools.Analysis.MonotoneLimits

/-!
# Helly's selection theorem

Mathlib-only tool.

A sequence of nondecreasing real functions on a set of real numbers, for instance on an interval,
with values in one bounded interval has a subsequence that converges at every point of the set, and
the limit is nondecreasing (`exists_strictMono_tendsto_of_monotoneOn`;
`exists_strictMono_tendsto_of_monotone` for functions on the whole line). This sharpens
`exists_strictMono_tendsto_of_bounded`, which needs a countable domain.

A first subsequence converges at the rational points. Any limit `G` of it along an ultrafilter is
nondecreasing, and the subsequence converges at every point at which `G` is continuous. The other
points form a countable set, on which a second subsequence converges.
-/

@[expose] public section

open Filter Set Topology

/-- **Helly's selection theorem** on the line: a sequence of nondecreasing functions with values in
one bounded interval has a subsequence that converges at every point. The limit is
nondecreasing. -/
theorem exists_strictMono_tendsto_of_monotone {f : ℕ → ℝ → ℝ} {C : ℝ} (hf : ∀ n, Monotone (f n))
    (hC : ∀ n t, |f n t| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : ℝ → ℝ, Monotone g ∧ ∀ t, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) := by
  -- a subsequence that converges at the rational points
  obtain ⟨φ, hφ, a, ha⟩ := exists_strictMono_tendsto_of_bounded (x := fun n (q : ℚ) => f n q)
    fun n q => hC n q
  -- a limit `G` along an ultrafilter
  have hU (t : ℝ) : ∃ y, Tendsto (fun n => f (φ n) t) (hyperfilter ℕ) (𝓝 y) := by
    obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => f (φ n) t)
      (tendsto_principal.2 (Eventually.of_forall fun n => abs_le.1 (hC (φ n) t)))
    exact ⟨y, hy⟩
  choose G hG using hU
  have hGmono : Monotone G := fun s t hst =>
    le_of_tendsto_of_tendsto' (hG s) (hG t) fun n => hf (φ n) hst
  have hGa (q : ℚ) : a q = G q :=
    tendsto_nhds_unique ((ha q).mono_left Nat.hyperfilter_le_atTop) (hG q)
  -- the subsequence converges where `G` is continuous
  have hcont {t : ℝ} (ht : ContinuousAt G t) : Tendsto (fun n => f (φ n) t) atTop (𝓝 (G t)) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨l, hl, hlt⟩ := (mem_nhdsLE_iff_exists_Ioc_subset.1
        (mem_nhdsWithin_of_mem_nhds (ht.eventually (lt_mem_nhds hy))))
      obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn (show l < t from hl)
      filter_upwards [(ha q).eventually (lt_mem_nhds ((hlt ⟨hlq, hqt.le⟩).trans_eq (hGa q).symm))]
        with n hn
      exact hn.trans_le (hf (φ n) hqt.le)
    · obtain ⟨u, hu, hut⟩ := (mem_nhdsGE_iff_exists_Ico_subset.1
        (mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds hy))))
      obtain ⟨q, htq, hqu⟩ := exists_rat_btwn (show t < u from hu)
      filter_upwards [(ha q).eventually (gt_mem_nhds ((hGa q).trans_lt (hut ⟨htq.le, hqu⟩)))]
        with n hn
      exact (hf (φ n) htq.le).trans_lt hn
  -- a second subsequence for the countably many jumps
  have := hGmono.countable_not_continuousAt.to_subtype
  obtain ⟨ψ, hψ, b, hb⟩ := exists_strictMono_tendsto_of_bounded
    (x := fun n (t : {t | ¬ContinuousAt G t}) => f (φ n) t) fun n t => hC (φ n) t
  have hlim (t : ℝ) : ∃ y, Tendsto (fun n => f (φ (ψ n)) t) atTop (𝓝 y) := by
    by_cases ht : ContinuousAt G t
    · exact ⟨G t, (hcont ht).comp hψ.tendsto_atTop⟩
    · exact ⟨b ⟨t, ht⟩, hb ⟨t, ht⟩⟩
  choose g hg using hlim
  exact ⟨φ ∘ ψ, hφ.comp hψ, g, fun s t hst =>
    le_of_tendsto_of_tendsto' (hg s) (hg t) fun n => hf (φ (ψ n)) hst, hg⟩

/-- **Helly's selection theorem**: a sequence of functions that are nondecreasing on a set `s` of
real numbers, with values in one bounded interval, has a subsequence that converges at every point
of `s`. The limit is nondecreasing on `s`. -/
theorem exists_strictMono_tendsto_of_monotoneOn {s : Set ℝ} {f : ℕ → ℝ → ℝ} {C : ℝ}
    (hf : ∀ n, MonotoneOn (f n) s) (hC : ∀ n, ∀ t ∈ s, |f n t| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : ℝ → ℝ, MonotoneOn g s ∧ ∀ t ∈ s, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) := by
  -- extend the functions to the line and cut the extensions at `-|C|` and `|C|`
  have hex (n : ℕ) : ∃ F : ℝ → ℝ, Monotone F ∧ EqOn (f n) F s :=
    (hf n).exists_monotone_extension
      ⟨-C, forall_mem_image.2 fun t ht => (abs_le.1 (hC n t ht)).1⟩
      ⟨C, forall_mem_image.2 fun t ht => (abs_le.1 (hC n t ht)).2⟩
  choose F hF hfF using hex
  obtain ⟨φ, hφ, g, hg, hlim⟩ := exists_strictMono_tendsto_of_monotone (C := |C|)
    (f := fun n t => max (-|C|) (min |C| (F n t)))
    (fun n s t hst => max_le_max le_rfl (min_le_min le_rfl (hF n hst)))
    fun n t => abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg C)) (min_le_left _ _)⟩
  refine ⟨φ, hφ, g, hg.monotoneOn s, fun t ht => (hlim t).congr fun n => ?_⟩
  have h := abs_le.1 ((hC (φ n) t ht).trans (le_abs_self C))
  rw [← hfF (φ n) ht, min_eq_right h.2, max_eq_right h.1]
