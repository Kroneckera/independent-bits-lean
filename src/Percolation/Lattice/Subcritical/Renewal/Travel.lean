/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.List.Dedup
public import Mathlib.Logic.Equiv.Fin.Basic
public import Percolation.Lattice.Basic
public import Percolation.Lattice.ExponentialSum

/-!
# Marks in an open cluster, and a union bound over their positions

Outline: `GUIDE.md` §12.12.

Many estimates bound the probability that the open cluster of `0` contains `m` marked sites with
disjoint events attached to them. The union bound must sum over all positions of the marks. The sum
is small, because a connected set of `n` sites can be visited by a walk of length `2 (n - 1)`: the
marks, in the order of the visit, form a list of small *travel*.

* `Lattice.travel x l`: the `ℓ¹` length of the polygon from `x` through the sites of the list `l`;
  `travel_le_of_sublist`.
* `Lattice.exists_list_covering`: a cluster with at least `n` sites contains a list with exactly `n`
  different sites and travel at most `2 (n - 1)`; `Lattice.exists_list_marks`: every subset of these
  sites can be ordered with at most this travel.
* `Lattice.law_iUnion_boxAll_le`: the probability that marks `k₁, …, k_m` with travel at most `N`
  exist whose events occur disjointly is at most `exp (s N) (ε stepSum d s) ^ m`, when the events of
  the marks at one site have total probability at most `ε`. It combines the union bound, the van den
  Berg–Kesten inequality, and the factor `exp (s (N - travel)) ≥ 1`.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Travel -/

/-- The `ℓ¹` length of the polygon that starts at `x` and visits the sites of a list in order. -/
def travel : Site d → List (Site d) → ℕ
  | _, [] => 0
  | x, y :: l => oneNorm (y - x) + travel y l

/-- An empty list has no travel. -/
@[simp]
theorem travel_nil (x : Site d) : travel x [] = 0 := rfl

/-- The travel to the first site of a list and from there on. -/
@[simp]
theorem travel_cons (x y : Site d) (l : List (Site d)) :
    travel x (y :: l) = oneNorm (y - x) + travel y l := rfl

/-- The triangle inequality for the starting point. -/
theorem travel_le_add (x y : Site d) (l : List (Site d)) :
    travel x l ≤ oneNorm (y - x) + travel y l := by
  cases l with
  | nil => simp
  | cons z l =>
    have h := oneNorm_add_le (y - x) (z - y)
    rw [sub_add_sub_cancel'] at h
    simp only [travel_cons]
    omega

/-- Leaving out sites does not increase the travel. -/
theorem travel_le_of_sublist {l l' : List (Site d)} (h : l'.Sublist l) (x : Site d) :
    travel x l' ≤ travel x l := by
  induction h generalizing x with
  | slnil => rfl
  | cons y _ ih => exact (ih x).trans (travel_le_add x y _)
  | cons_cons y _ ih => exact Nat.add_le_add_left (ih y) _

/-- A detour from `x` to `y` and back adds twice the distance to the travel. -/
theorem travel_append_detour (o x y : Site d) (l₁ l₂ : List (Site d)) :
    travel o (l₁ ++ x :: y :: x :: l₂) = travel o (l₁ ++ x :: l₂) + 2 * oneNorm (y - x) := by
  induction l₁ generalizing o with
  | nil =>
    have h : oneNorm (x - y) = oneNorm (y - x) := by rw [← oneNorm_neg, neg_sub]
    simp only [List.nil_append, travel_cons, h]
    ring
  | cons z l ih => simp only [List.cons_append, travel_cons, ih]; ring

/-- **A covering walk.** An open cluster with at least `n + 1` sites contains a list with exactly
`n + 1` different sites, starting at `0`, whose travel is at most `2 n`. -/
theorem exists_list_covering {ω : Bond d → Bool} {n : ℕ}
    (hn : (n + 1 : ℕ∞) ≤ (cluster ω (0 : Site d)).encard) :
    ∃ l : List (Site d), 0 ∈ l ∧ l.toFinset.card = n + 1 ∧ (∀ x ∈ l, x ∈ cluster ω (0 : Site d)) ∧
      travel 0 l ≤ 2 * n := by
  induction n with
  | zero =>
    refine ⟨[0], by simp, by simp, fun x hx => ?_, by simp⟩
    rw [List.mem_singleton.1 hx]
    exact ((network d).conn ω).refl' 0
  | succ n ih =>
    obtain ⟨l, h0, hcard, hl, htr⟩ := ih (le_trans (by norm_cast; omega) hn)
    -- some open bond leaves the set of the visited sites
    obtain ⟨x, hx, y, hy, e, he, hxe, hye⟩ : ∃ x ∈ l, ∃ y ∉ l, ∃ e, ω e = true ∧
        x ∈ (network d).members e ∧ y ∈ (network d).members e := by
      by_contra! hno
      have hsub : cluster ω (0 : Site d) ⊆ (l.toFinset : Set (Site d)) := fun z hz => by
        have hz' : Relation.ReflTransGen ((network d).Joins ω) 0 z :=
          (network d).conn_iff_reflTransGen.1 hz
        rw [Finset.mem_coe, List.mem_toFinset]
        clear hz
        induction hz' with
        | refl => exact h0
        | tail _ hab ih =>
          obtain ⟨e, he, ha, hb⟩ := hab
          by_contra hb'
          exact hno _ ih _ hb' e he ha hb
      have h := hn.trans (Set.encard_le_encard hsub)
      rw [Set.encard_coe_eq_coe_finsetCard, hcard] at h
      norm_cast at h
      omega
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hyx := oneNorm_sub_le_one_of_mem hxe hye
    have hmem : ∀ z, z ∈ l₁ ++ x :: y :: x :: l₂ ↔ z = y ∨ z ∈ l₁ ++ x :: l₂ := fun z => by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | rfl | rfl | rfl | h) <;> simp [*]
      · rintro (rfl | h | rfl | h) <;> simp [*]
    refine ⟨l₁ ++ x :: y :: x :: l₂, (hmem 0).2 (.inr h0), ?_, fun z hz => ?_, ?_⟩
    · have h : (l₁ ++ x :: y :: x :: l₂).toFinset = insert y (l₁ ++ x :: l₂).toFinset := by
        ext z
        rw [Finset.mem_insert, List.mem_toFinset, List.mem_toFinset, hmem]
      rw [h, Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]), hcard]
    · rcases (hmem z).1 hz with rfl | hz'
      · exact (network d).conn ω |>.trans' (hl x hx) (Network.conn_of_mem_members he hxe hye)
      · exact hl z hz'
    · rw [travel_append_detour]
      omega

/-- **Marks in the order of a visit.** Every set of sites of a list can be listed without
repetitions, with at most the travel of the list. -/
theorem exists_list_marks (l : List (Site d)) {M : Finset (Site d)} (hM : M ⊆ l.toFinset) :
    ∃ z : Fin M.card → Site d, Function.Injective z ∧ (∀ i, z i ∈ M) ∧
      travel 0 (List.ofFn z) ≤ travel 0 l := by
  obtain ⟨l', hl', hnodup, hsub⟩ : ∃ l' : List (Site d), l'.toFinset = M ∧ l'.Nodup ∧
      l'.Sublist l := by
    refine ⟨(l.filter (· ∈ M)).dedup, ?_, List.nodup_dedup _,
      (List.dedup_sublist _).trans List.filter_sublist⟩
    ext x
    simp only [List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.1 (hM h), h⟩⟩
  subst hl'
  have hlen : l'.toFinset.card = l'.length := List.toFinset_card_of_nodup hnodup
  refine ⟨fun i => l'.get (i.cast hlen), fun i j hij => ?_, fun i => ?_, ?_⟩
  · simpa using hnodup.injective_get hij
  · exact List.mem_toFinset.2 (List.get_mem _ _)
  · have h : List.ofFn (fun i : Fin l'.toFinset.card => l'.get (i.cast hlen)) = l' :=
      List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
    rw [h]
    exact travel_le_of_sublist hsub 0

/-! ### The union bound -/

variable {κ : Type*} {pos : κ → Site d} {U : κ → Set (Bond d → Bool)} {p : unitInterval}
  {ε : ℝ≥0∞}

/-- The sum over all lists of `m` marks of the product of their probabilities, with an exponential
weight in the travel. -/
theorem tsum_exp_travel_mul_prod_le (hε : ∀ x, ∑' k : {k // pos k = x}, law d p (U k) ≤ ε) (s : ℝ)
    (m : ℕ) (x : Site d) :
    ∑' k : Fin m → κ, ENNReal.ofReal (Real.exp (-(s * travel x (List.ofFn (pos ∘ k))))) *
      ∏ i, law d p (U (k i)) ≤ (stepSum d s * ε) ^ m := by
  induction m generalizing x with
  | zero => simp [tsum_fintype]
  | succ m ih =>
    have hexp : ∀ a b : ℕ, ENNReal.ofReal (Real.exp (-(s * (a + b : ℕ)))) =
        ENNReal.ofReal (Real.exp (-(s * a))) * ENNReal.ofReal (Real.exp (-(s * b))) := fun a b => by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      push_cast
      ring
    calc ∑' k : Fin (m + 1) → κ,
          ENNReal.ofReal (Real.exp (-(s * travel x (List.ofFn (pos ∘ k))))) *
            ∏ i, law d p (U (k i))
        = ∑' a : κ, ∑' k : Fin m → κ,
            ENNReal.ofReal (Real.exp (-(s * oneNorm (pos a - x)))) * law d p (U a) *
              (ENNReal.ofReal (Real.exp (-(s * travel (pos a) (List.ofFn (pos ∘ k))))) *
                ∏ i, law d p (U (k i))) := by
          rw [← (Fin.consEquiv fun _ => κ).tsum_eq, tsum_prod']
          refine tsum_congr fun a => tsum_congr fun k => ?_
          simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ, Function.comp_apply,
            Fin.cons_zero, Fin.cons_succ, travel_cons, hexp]
          simp only [Function.comp_def]
          ring
      _ ≤ ∑' a : κ, ENNReal.ofReal (Real.exp (-(s * oneNorm (pos a - x)))) * law d p (U a) *
            (stepSum d s * ε) ^ m := by
          refine tsum_le_tsum fun a => ?_
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact ih (pos a)
      _ ≤ stepSum d s * ε * (stepSum d s * ε) ^ m := by
          rw [ENNReal.tsum_mul_right]
          gcongr
          rw [← tsum_fiberwise _ pos]
          calc ∑' y : Site d, ∑' a : pos ⁻¹' {y},
                ENNReal.ofReal (Real.exp (-(s * oneNorm (pos a - x)))) * law d p (U a)
              = ∑' y : Site d, ENNReal.ofReal (Real.exp (-(s * oneNorm (y - x)))) *
                  ∑' a : pos ⁻¹' {y}, law d p (U a) := by
                refine tsum_congr fun y => ?_
                rw [← ENNReal.tsum_mul_left]
                exact tsum_congr fun a => by rw [show pos a = y from a.property]
            _ ≤ ∑' y : Site d, ENNReal.ofReal (Real.exp (-(s * oneNorm (y - x)))) * ε := by
                gcongr with y
                exact hε y
            _ = stepSum d s * ε := by
                rw [ENNReal.tsum_mul_right, stepSum]
                congr 1
                exact (Equiv.subRight x).tsum_eq fun δ =>
                  ENNReal.ofReal (Real.exp (-(s * oneNorm δ)))
      _ = (stepSum d s * ε) ^ (m + 1) := (pow_succ' _ _).symm

/-- **Union bound over lists of marks.** Suppose that the events of the marks at one site have total
probability at most `ε`. The probability that there are `m` marks with travel at most `N` whose
events occur disjointly is at most `exp (s N) (ε ∑ exp (-s ‖δ‖₁)) ^ m`, for every `s ≥ 0`. -/
theorem law_iUnion_boxAll_le [Countable κ]
    (hε : ∀ x, ∑' k : {k // pos k = x}, law d p (U k) ≤ ε) {s : ℝ} (hs : 0 ≤ s) (m N : ℕ) :
    law d p {ω | ∃ k : Fin m → κ, travel 0 (List.ofFn (pos ∘ k)) ≤ N ∧
      ω ∈ boxAll fun i => U (k i)} ≤
      ENNReal.ofReal (Real.exp (s * N)) * (stepSum d s * ε) ^ m := by
  have hBK : ∀ k : Fin m → κ, law d p (boxAll fun i => U (k i)) ≤ ∏ i, law d p (U (k i)) :=
    fun k => infinitePi_boxAll_le_prod _ _
  have hset : {ω | ∃ k : Fin m → κ, travel 0 (List.ofFn (pos ∘ k)) ≤ N ∧
      ω ∈ boxAll fun i => U (k i)} = ⋃ k : Fin m → κ,
        {ω | travel 0 (List.ofFn (pos ∘ k)) ≤ N ∧ ω ∈ boxAll fun i => U (k i)} := by
    ext ω
    simp
  rw [hset]
  refine (measure_iUnion_le _).trans (le_trans (tsum_le_tsum fun k => ?_)
    (le_of_eq_of_le ENNReal.tsum_mul_left
      (mul_le_mul_right (tsum_exp_travel_mul_prod_le hε s m 0) _)))
  by_cases hk : travel 0 (List.ofFn (pos ∘ k)) ≤ N
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hsub : {ω | travel 0 (List.ofFn (pos ∘ k)) ≤ N ∧ ω ∈ boxAll fun i => U (k i)} ⊆
        boxAll fun i => U (k i) := fun ω hω => hω.2
    refine (measure_mono hsub).trans ((hBK k).trans (le_mul_of_one_le_left' ?_))
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff, ← sub_eq_add_neg, ← mul_sub]
    exact mul_nonneg hs (sub_nonneg.2 (by exact_mod_cast hk))
  · simp [hk]

end Percolation.Lattice
