/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.Rectangular.Samples
public import Percolation.Undecidability.Pair.Bond.Stars.Response

/-!
# Separating the fibres that meet the overlap

See `GUIDE.md` §10. A linear form on the second sample tests the block of the extra
point, with an arbitrary weight depending on the trace partition. Requiring that block
to contain a given overlap point forces a unique insertion for each first-star partition.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.Rectangular

section Trace

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def traceBlock (e : B → A) (L : Finset A) : Finset B := univ.filter fun b => e b ∈ L

omit [DecidableEq B] [Fintype A] in
private theorem mem_traceBlock (e : B → A) (L : Finset A) (b : B) :
    b ∈ traceBlock e L ↔ e b ∈ L := by simp [traceBlock]

private theorem traceBlock_mem {e : B → A} {π : Setoid A} {L : Finset A}
    (hL : L ∈ blockSet π) (hne : (traceBlock e L).Nonempty) :
    traceBlock e L ∈ blockSet (π.comap e) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha⟩ := (mem_blockSet_iff _ _).mp hL
  have hax := (ha _).mp ((mem_traceBlock _ _ _).mp hx)
  refine (mem_blockSet_iff _ _).mpr ⟨x, fun b => ?_⟩
  rw [mem_traceBlock, ha, Setoid.comap_rel]
  exact ⟨π.trans' (π.symm' hax), π.trans' hax⟩

private theorem sum_traceBlock (e : B → A) (π : Setoid A) (f : Finset B → ℝ) (hf : f ∅ = 0) :
    ∑ L ∈ blockSet π, f (traceBlock e L) = ∑ K ∈ blockSet (π.comap e), f K := by
  classical
  let S := (blockSet π).filter fun L => (traceBlock e L).Nonempty
  have hs : ∑ L ∈ S, f (traceBlock e L) = ∑ L ∈ blockSet π, f (traceBlock e L) := by
    refine sum_subset (filter_subset _ _) fun L hL hn => ?_
    rw [not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hL, h⟩)), hf]
  rw [← hs]
  refine sum_bij (fun L _ => traceBlock e L)
    (fun L hL => traceBlock_mem (mem_filter.mp hL).1 (mem_filter.mp hL).2) ?_ ?_ (fun _ _ => rfl)
  · intro L hL K hK heq
    obtain ⟨b, hb⟩ := (mem_filter.mp hL).2
    exact eq_of_mem_blockSet_of_mem (mem_filter.mp hL).1 (mem_filter.mp hK).1
      ((mem_traceBlock _ _ _).mp hb) ((mem_traceBlock _ _ _).mp (heq ▸ hb))
  · intro K hK
    obtain ⟨b, hb⟩ := nonempty_of_mem_blockSet hK
    obtain ⟨L, ⟨hL, he⟩, _⟩ := existsUnique_mem_blockSet π (e b)
    have ht := (mem_traceBlock _ _ _).mpr he
    exact ⟨L, mem_filter.mpr ⟨hL, b, ht⟩,
      eq_of_mem_blockSet_of_mem (traceBlock_mem hL ⟨b, ht⟩) hK ht hb⟩

private theorem pointed_trace {e : B → A} (he : Function.Injective e)
    {u : B → ℝ} {v : A → ℝ} (hon : ∀ b, v (e b) = u b)
    (hoff : ∀ a, a ∉ Set.range e → v a = 0) (π : Setoid A) (L : Finset A) :
    starPointedVal π L v = starPointedVal (π.comap e) (traceBlock e L) u := by
  have prod_eq (K : Finset A) : (∏ a ∈ K, (1 - v a)⁻¹) =
      ∏ b ∈ traceBlock e K, (1 - u b)⁻¹ := by
    symm
    refine prod_of_injOn e he.injOn (fun b hb => (mem_traceBlock _ _ _).mp hb) ?_
      (fun b _ => by rw [hon])
    intro a ha hn
    have h : a ∉ Set.range e := by
      rintro ⟨b, rfl⟩
      exact hn ⟨b, (mem_traceBlock _ _ _).mpr ha, rfl⟩
    rw [hoff a h, sub_zero, inv_one]
  simp only [starPointedVal, prod_eq]
  rw [sum_traceBlock e π (fun K => (∏ b ∈ K, (1 - u b)⁻¹) - 1) (by simp)]

end Trace

section Forms

variable {I J : Type*}

private theorem form_sum (φ : (I → ℝ) →ₗ[ℝ] ℝ) (s : Finset J) (f : I → J → ℝ) :
    φ (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, φ (fun i => f i j) := by
  rw [← map_sum]
  exact congrArg φ (funext fun i => (Finset.sum_apply i s (fun j i => f i j)).symm)

private theorem form_mul (φ : (I → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (f : I → ℝ) :
    φ (fun i => a * f i) = a * φ f := map_smul φ a f

end Forms

variable {B I J : Type*} [Fintype B] [DecidableEq B] {C : Finset B}
  {t : I → B → ℝ} {s : J → Option C → ℝ} {μ : Setoid (Option B) → ℝ}

/-- Lower-sum coordinate weighted by the separation coefficient. -/
noncomputable def weight (μ : Setoid (Option B) → ℝ) (π : Setoid (Option B)) : ℝ :=
  sepCoeff (blockSet π).card * lowerSum π μ

/-- Weighted coordinates detect precisely the same zeros. -/
@[simp] theorem weight_eq_zero (π : Setoid (Option B)) : weight μ π = 0 ↔ lowerSum π μ = 0 := by
  rw [weight, mul_eq_zero, or_iff_right (sepCoeff_ne_zero _)]

private theorem exists_trace_test (hs : SeparatesPoints s) (g : Setoid (Option C) → ℝ) :
    ∃ ψ : (J → ℝ) →ₗ[ℝ] ℝ, ∀ π : Setoid (Option B), ∀ K ∈ blockSet π,
      ψ (fun j => starPointedVal π K (extT C (s j))) =
        if none ∈ K then g (π.comap (embT C)) else 0 := by
  obtain ⟨ψ, hψ⟩ := exists_form hs fun p => if none ∈ p.val.2 then g p.val.1 else 0
  refine ⟨ψ, fun π K hK => ?_⟩
  have off (j : J) (a : Option B) (ha : a ∉ Set.range (embT C)) : extT C (s j) a = 0 := by
    cases a with
    | none => exact (ha ⟨none, rfl⟩).elim
    | some b => exact extT_of_notMem _ _ fun h => ha ⟨some ⟨b, h⟩, rfl⟩
  have he (j : J) := pointed_trace (embT_injective C) (extT_embT C (s j)) (off j) π K
  rw [funext he]
  by_cases h : (traceBlock (embT C) K).Nonempty
  · have hval := hψ ⟨(_, _), traceBlock_mem hK h⟩
    refine hval.trans ?_
    change (if none ∈ traceBlock (embT C) K then g (π.comap (embT C)) else 0) = _
    simp only [mem_traceBlock, embT_none]
  · have hn : none ∉ K := fun hk => h ⟨none, (mem_traceBlock _ _ _).mpr hk⟩
    simp only [not_nonempty_iff_eq_empty.mp h, starPointedVal_empty, ite_eq_right hn]
    exact map_zero ψ

private theorem marked_pair_test (π : Setoid (Option B)) (u : Finset (Option B) → ℝ)
    (v : J → Finset (Option B) → ℝ) (ψ : (J → ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hψ : ∀ K ∈ blockSet π, ψ (fun j => v j K) = if none ∈ K then a else 0) :
    ψ (fun j => ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L, u L * v j K) =
      a * ((∑ L ∈ blockSet π, u L) - u (classBlock π (Quotient.mk π none))) := by
  let N := classBlock π (Quotient.mk π none)
  have hN : N ∈ blockSet π := classBlock_mem _ _
  have hn : none ∈ N := (mem_classBlock _ _ _).mpr rfl
  have inner (L : Finset (Option B)) :
      ψ (fun j => ∑ K ∈ (blockSet π).erase L, u L * v j K) =
        if N ∈ (blockSet π).erase L then a * u L else 0 := by
    rw [form_sum]
    trans ∑ K ∈ (blockSet π).erase L, if K = N then a * u L else 0
    · refine sum_congr rfl fun K hK => ?_
      have hk := mem_of_mem_erase hK
      have h : none ∈ K ↔ K = N := ⟨fun h => eq_of_mem_blockSet_of_mem hk hN h hn,
        fun e => e.symm ▸ hn⟩
      rw [form_mul, hψ K hk, mul_ite, mul_zero, mul_comm]
      simp only [h]
    · rw [sum_ite_eq']
  rw [form_sum, ← sum_erase_eq_sub hN, mul_sum]
  simp_rw [inner]
  rw [← sum_filter]
  have he : (blockSet π).filter (fun L => N ∈ (blockSet π).erase L) = (blockSet π).erase N := by
    ext L; simp only [mem_filter, mem_erase, hN, true_and, ne_comm, and_comm]
  rw [he]

/-- The first-star reading summed over blocks other than the insertion block. -/
noncomputable def away (σ : Setoid B) (q : Option (Quotient σ)) (t : B → ℝ) : ℝ :=
  (∑ L ∈ blockSet σ, starPointedVal σ L t) -
    q.elim 0 (fun r => starPointedVal σ (classBlock σ r) t)

private theorem away_eq (σ : Setoid B) (q : Option (Quotient σ)) (u : B → ℝ) :
    let π := σ.insertPoint q
    (∑ L ∈ blockSet π, starPointedVal π L (extB u)) -
      starPointedVal π (classBlock π (Quotient.mk π none)) (extB u) = away σ q u := by
  intro π
  have h (L) := pointed_trace (Option.some_injective B) (extB_some u)
    (fun a ha => by cases a with
      | none => exact extB_none u
      | some b => exact (ha ⟨b, rfl⟩).elim) π L
  simp only [h, π, Setoid.comap_some_insertPoint, away]
  rw [sum_traceBlock some _ (fun K => starPointedVal σ K u) (starPointedVal_empty σ u),
    Setoid.comap_some_insertPoint]
  congr 1
  have hmem (b : B) : b ∈ traceBlock some (classBlock π (Quotient.mk π none)) ↔
      q = some (Quotient.mk σ b) := by
    rw [mem_traceBlock, mem_classBlock, Quotient.eq, π.comm', Setoid.insertPoint_none_some]
  cases q with
  | none =>
    have he : traceBlock some (classBlock π (Quotient.mk π none)) = ∅ := by
      ext b; simp only [hmem, notMem_empty, reduceCtorEq]
    rw [he, starPointedVal_empty, Option.elim_none]
  | some r =>
    have he : traceBlock some (classBlock π (Quotient.mk π none)) = classBlock σ r := by
      ext b; rw [hmem, Option.some.injEq, mem_classBlock, eq_comm]
    rw [he, Option.elim_some]

private theorem weighted_test (hs : SeparatesPoints s) (u : B → ℝ)
    (h0 : lowerSum ⊤ μ = 0) (hr : ∀ j, pairedResponse (extB u) (extT C (s j)) μ = 0)
    (g : Setoid (Option C) → ℝ) :
    ∑ π : Setoid (Option B), weight μ π * (g (π.comap (embT C)) *
      ((∑ L ∈ blockSet π, starPointedVal π L (extB u)) -
        starPointedVal π (classBlock π (Quotient.mk π none)) (extB u))) = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_trace_test hs g
  have h := congrArg ψ (show (fun j => pairedResponse (extB u) (extT C (s j)) μ) = 0 from
    funext hr)
  simp only [pairedResponse_eq, h0, zero_mul, zero_add, form_sum, form_mul, map_zero] at h
  rw [← add_sum_erase _ _ (mem_univ ⊤), (weight_eq_zero _).mpr h0, zero_mul, zero_add]
  refine Eq.trans (sum_congr rfl fun π _ => ?_) h
  simpa only [form_sum, form_mul, weight] using congrArg (weight μ π * ·) (marked_pair_test π
    (fun L => starPointedVal π L (extB u)) (fun j K => starPointedVal π K (extT C (s j)))
    ψ _ (hψ π)).symm

open scoped Classical in
private theorem insertion_test (hs : SeparatesPoints s) (u : B → ℝ)
    (h0 : lowerSum ⊤ μ = 0) (hr : ∀ j, pairedResponse (extB u) (extT C (s j)) μ = 0)
    (α : Setoid C) (g : Setoid (Option C) → ℝ) :
    ∑ σ : Setoid B with σ.comap Subtype.val = α, ∑ q : Option (Quotient σ),
      weight μ (σ.insertPoint q) * (g ((σ.insertPoint q).comap (embT C)) * away σ q u) = 0 := by
  have h := weighted_test hs u h0 hr (fun β => if β.comap some = α then g β else 0)
  rw [← Setoid.insertPoint_bijective.sum_comp, Fintype.sum_sigma] at h
  have trace (σ : Setoid B) (q : Option (Quotient σ)) :
      ((σ.insertPoint q).comap (embT C)).comap some = σ.comap (Subtype.val : C → B) :=
    Setoid.ext fun x y => σ.insertPoint_some_some q x.val y.val
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) h
  by_cases he : σ.comap Subtype.val = α
  · rw [ite_eq_left he]
    refine sum_congr rfl fun q _ => ?_
    rw [trace, ite_eq_left he, away_eq]
  · simp only [trace, ite_eq_right he, zero_mul, mul_zero, sum_const_zero]

open scoped Classical in
/-- A vanishing rectangular sample vanishes against every test on the trace of an insertion. -/
theorem fibre_test (hs : SeparatesPoints s) (h0 : lowerSum ⊤ μ = 0)
    (hr : ∀ i j, pairedResponse (extB (t i)) (extT C (s j)) μ = 0)
    (α : Setoid C) (g : Setoid (Option C) → ℝ) (φ : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∑ σ : Setoid B with σ.comap Subtype.val = α, ∑ q : Option (Quotient σ),
      weight μ (σ.insertPoint q) * (g ((σ.insertPoint q).comap (embT C)) *
        φ (fun i => away σ q (t i))) = 0 := by
  have h := congrArg φ (funext fun i => insertion_test hs (t i) h0 (hr i) α g)
  simp only [form_sum, form_mul] at h
  exact h.trans (map_zero φ)

/-- With the extra point attached, its block is the unique omitted column. -/
theorem away_mk (σ : Setoid B) (b : B) (u : B → ℝ) :
    away σ (some (Quotient.mk σ b)) u =
      ∑ L ∈ otherBlocks σ b, starPointedVal σ L u := by
  rw [away, Option.elim_some, otherBlocks, sum_erase_eq_sub (classBlock_mem _ _)]

omit [Fintype B] [DecidableEq B] in
/-- Insertion into an existing block of the one-block partition gives the top partition. -/
theorem top_insertPoint_some (q : Quotient (⊤ : Setoid B)) :
    (⊤ : Setoid B).insertPoint (some q) = ⊤ := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  refine Setoid.ext fun x y => iff_of_true ?_ trivial
  have h (x : B) : (⊤ : Setoid B).insertPoint (some (Quotient.mk ⊤ b)) none (some x) :=
    (Setoid.insertPoint_none_some _ _ _).mpr (congrArg some (Quotient.sound trivial))
  cases x <;> cases y
  · exact (Setoid.insertPoint _ _).refl' _
  · exact h _
  · exact (Setoid.insertPoint _ _).symm' (h _)
  · exact (Setoid.insertPoint_some_some _ _ _ _).mpr trivial

/-- Vanishing of the coordinates in which the new point joins a block meeting `C`. -/
theorem lowerSum_meet (ht : SeparatesFibres C t) (hs : SeparatesPoints s)
    (h0 : lowerSum ⊤ μ = 0) (hr : ∀ i j, pairedResponse (extB (t i)) (extT C (s j)) μ = 0)
    (σ : Setoid B) (c : C) : lowerSum (σ.insertPoint (some (Quotient.mk σ c.val))) μ = 0 := by
  classical
  by_cases hσ : σ = ⊤
  · subst σ; rw [top_insertPoint_some, h0]
  let α : Setoid C := σ.comap Subtype.val
  obtain ⟨φ, hφ⟩ := exists_form (ht.meet α c) fun x => if x.val = σ then 1 else 0
  let g (β : Setoid (Option C)) : ℝ := if β none (some c) then 1 else 0
  have h := fibre_test hs h0 hr α g φ
  have he (τ : Setoid B) (q : Option (Quotient τ)) :
      g ((τ.insertPoint q).comap (embT C)) =
        if q = some (Quotient.mk τ c.val) then 1 else 0 := by
    simp only [g, Setoid.comap_rel, embT_none, embT_some, Setoid.insertPoint_none_some]
  simp only [he, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, away_mk] at h
  rw [sum_eq_single σ] at h
  · have hex := hφ ⟨σ, rfl, hσ⟩
    rw [ite_eq_left (show (⟨σ, rfl, hσ⟩ : MeetColumn C α).val = σ from rfl)] at hex
    exact (weight_eq_zero _).mp ((mul_eq_zero.mp h).resolve_right (hex.trans_ne one_ne_zero))
  · intro τ hτ hne
    by_cases ht : τ = ⊤
    · subst τ; rw [top_insertPoint_some, (weight_eq_zero _).mpr h0, zero_mul]
    · have hex := hφ ⟨τ, (mem_filter.mp hτ).2, ht⟩
      dsimp only at hex
      rw [ite_eq_right hne] at hex
      exact mul_eq_zero_of_right _ hex
  · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim

end Percolation.BondPair.Rectangular
