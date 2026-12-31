/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import BernoulliCube.LowerBias
public import BernoulliCube.Pinned
public import Percolation.Network.Basic

/-!
# Comparison of an exploration with independent site percolation

Outline: `GUIDE.md` §12.15.

An exploration of a finite graph examines the sites one after another, always a site next to the
sites found good so far, and every site is good with a conditional probability at least `s v`, given
the past. Then the exploration finds a site `y` good at least as often as independent site
percolation with the densities `s` joins the starting point to `y`.

`bernProb_openPath_le_of_exploration` states this without a process and without a coupling. A state
of the exploration is a pair `(S, B)` of disjoint sets of sites, those found good and those found
bad, and `P S B` is the set of the possible values of the conditional probability of the target in
this state.

* `openPath A x y`: the event of site percolation that `x` and `y` are joined by a path of open
  sites.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {I : Type*} (A : SimpleGraph I)

/-- The event of site percolation on `A` that `x` and `y` are joined by a path of open sites. -/
def openPath (x y : I) : Set (I → Bool) :=
  {ω | ω x = true ∧ siteConn A ω x y}

variable {A}

/-- Unfolding of `openPath`. -/
@[simp]
theorem mem_openPath {x y : I} {ω : I → Bool} :
    ω ∈ openPath A x y ↔ ω x = true ∧ siteConn A ω x y :=
  Iff.rfl

/-- To be joined by a path of open sites is an increasing event. -/
theorem isUpperSet_openPath (x y : I) : IsUpperSet (openPath A x y) := fun _ _ h hω =>
  ⟨Bool.le_iff_imp.1 (h x) hω.1, siteConn_mono A h hω.2⟩

/-- A walk through open sites is a path of open sites. -/
theorem mem_openPath_of_walk {x y : I} {ω : I → Bool} (w : A.Walk x y)
    (hw : ∀ v ∈ w.support, ω v = true) : ω ∈ openPath A x y := by
  induction w with
  | nil => exact ⟨hw _ (by simp), (siteConn A ω).refl' _⟩
  | cons h w ih =>
    have hx := hw _ (SimpleGraph.Walk.start_mem_support _)
    have hz := ih fun v hv => hw v (by simp [hv])
    exact ⟨hx, (siteConn A ω).trans' (.rel _ _ ⟨h, hx, hz.1⟩) hz.2⟩

/-- A set of sites that contains every open neighbour of its points contains the end of every path
of open sites that starts in it. -/
theorem mem_of_mem_openPath {x y : I} {ω : I → Bool} {S : Set I} (hx : x ∈ S)
    (hS : ∀ u ∈ S, ∀ v, A.Adj u v → ω v = true → v ∈ S) (h : ω ∈ openPath A x y) : y ∈ S := by
  have hle : siteConn A ω ≤ Setoid.ker (· ∈ S) := Setoid.eqvGen_le fun u v ⟨huv, hu, hv⟩ =>
    propext ⟨fun h => hS u h v huv hv, fun h => hS v h u huv.symm hu⟩
  exact (hle h.2).mp hx

variable [Fintype I] [DecidableEq I]

/-- The densities of a state of the exploration: `1` on `S`, `0` on `B`, and `s` elsewhere. -/
private def stateBias (s : I → ℝ) (S B : Finset I) : I → ℝ :=
  S.piecewise 1 (B.piecewise 0 s)

omit [Fintype I] in
private theorem isBias_stateBias {s : I → ℝ} (hs : IsBias s) (S B : Finset I) :
    IsBias (stateBias s S B) := fun i => by
  by_cases hS : i ∈ S <;> by_cases hB : i ∈ B <;> simp [stateBias, hS, hB, hs i]

/-- If no site outside `S ∪ B` is adjacent to `S`, then a point `y ∉ S` is not joined to `r ∈ S` by
sites that are open on `S` and closed on `B`. -/
private theorem bernProb_openPath_eq_zero {s : I → ℝ} {r y : I} {S B : Finset I} (hr : r ∈ S)
    (hy : y ∉ S) (h : ∀ v, v ∉ S → v ∉ B → ¬∃ u ∈ S, A.Adj u v) :
    bernProb (stateBias s S B) (openPath A r y) = 0 := by
  rw [← bernProb_empty (stateBias s S B)]
  refine bernProb_congr_of_pinned fun ω h0 _ => iff_of_false (fun hω => hy ?_) id
  refine mem_coe.1 (mem_of_mem_openPath (mem_coe.2 hr) (fun u hu v huv hv => ?_) hω)
  by_contra hvS
  rw [mem_coe] at hu hvS
  by_cases hvB : v ∈ B
  · simp [h0 v (by simp [stateBias, hvS, hvB])] at hv
  · exact h v hvS hvB ⟨u, hu, huv⟩

/-- **Comparison of an exploration with independent site percolation.** Let `P S B`, for disjoint
sets `S`, `B` of sites, be sets of nonnegative numbers such that

* the numbers in `P S B` are at least `1` if `y ∈ S`;
* if a site `v ∉ S ∪ B` is adjacent to `S`, if `a ≥ b`, and if `a` and `b` are lower bounds of
  `P (insert v S) B` and of `P S (insert v B)`, then `s v * a + (1 - s v) * b` is a lower bound of
  `P S B`.

Then the numbers in `P {r} ∅` are at least the probability that `r` and `y` are joined by a path of
open sites, when the sites are open independently with the probabilities `s`. -/
theorem bernProb_openPath_le_of_exploration {s : I → ℝ} (hs : IsBias s) (r y : I)
    {P : Finset I → Finset I → Set ℝ} (h0 : ∀ S B, ∀ t ∈ P S B, 0 ≤ t)
    (h1 : ∀ S B, Disjoint S B → y ∈ S → ∀ t ∈ P S B, 1 ≤ t)
    (hstep : ∀ S B, r ∈ S → Disjoint S B → ∀ v, v ∉ S → v ∉ B → (∃ u ∈ S, A.Adj u v) →
      ∀ a b, b ≤ a → (∀ t ∈ P (insert v S) B, a ≤ t) → (∀ t ∈ P S (insert v B), b ≤ t) →
        ∀ t ∈ P S B, s v * a + (1 - s v) * b ≤ t) {t : ℝ} (ht : t ∈ P {r} ∅) :
    bernProb s (openPath A r y) ≤ t := by
  -- the claim for every state, by induction on the number of sites that were not examined
  suffices key : ∀ n (S B : Finset I), #(S ∪ B)ᶜ = n → r ∈ S → Disjoint S B →
      ∀ t ∈ P S B, bernProb (stateBias s S B) (openPath A r y) ≤ t by
    refine (bernProb_mono_bias hs (isBias_stateBias hs {r} ∅) (fun i => ?_)
      (isUpperSet_openPath r y)).trans (key _ {r} ∅ rfl (mem_singleton_self r) (by simp) t ht)
    by_cases hi : i = r <;> simp [stateBias, hi, (hs _).2]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S B hn hr hSB t ht
  by_cases hy : y ∈ S
  · exact (bernProb_le_one (isBias_stateBias hs S B) _).trans (h1 S B hSB hy t ht)
  by_cases hex : ∃ v, v ∉ S ∧ v ∉ B ∧ ∃ u ∈ S, A.Adj u v
  · obtain ⟨v, hvS, hvB, hu⟩ := hex
    have hlt : #(insert v (S ∪ B))ᶜ < n := by
      rw [compl_insert, ← hn]
      exact card_erase_lt_of_mem (by simp [hvS, hvB])
    -- the densities after `v` was found open or closed
    have hopen : Function.update (stateBias s S B) v 1 = stateBias s (insert v S) B := by
      rw [stateBias, stateBias, piecewise_insert, Pi.one_apply]
    have hclosed : Function.update (stateBias s S B) v 0 = stateBias s S (insert v B) := by
      rw [stateBias, stateBias, piecewise_insert, Pi.zero_apply,
        update_piecewise_of_notMem _ _ _ hvS]
    have hv : stateBias s S B v = s v := by simp [stateBias, hvS, hvB]
    have hsplit := bernExp_update_bias_eq_endpoints (stateBias s S B) ((openPath A r y).indicator 1)
      v (s v)
    rw [hopen, hclosed, ← hv, Function.update_eq_self, hv, add_comm] at hsplit
    refine hsplit.trans_le (hstep S B hr hSB v hvS hvB hu _ _ ?_
      (ih _ hlt _ _ (by rw [insert_union]) (mem_insert_of_mem hr)
        (disjoint_insert_left.2 ⟨hvB, hSB⟩))
      (ih _ hlt _ _ (by rw [union_insert]) hr (disjoint_insert_right.2 ⟨hvS, hSB⟩)) t ht)
    refine bernProb_mono_bias (isBias_stateBias hs _ _) (isBias_stateBias hs _ _) (fun i => ?_)
      (isUpperSet_openPath r y)
    rw [← hopen, ← hclosed]
    by_cases hi : i = v <;> simp [hi]
  · refine (bernProb_openPath_eq_zero hr hy fun v hvS hvB hu => hex ⟨v, hvS, hvB, hu⟩).trans_le ?_
    exact h0 S B t ht

end Percolation
