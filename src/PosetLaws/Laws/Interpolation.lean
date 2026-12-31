/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Association
public import PosetLaws.Laws.Covariance
public import PosetLaws.Tools.Probability.SeparatingEvent

/-!
# The interpolation theorem: a new event between two events, in the limit

Let `ν` be a limit of laws of increasing maps of independent bits into a finite poset `P`. Let `F`
and `L` be up-sets with `ν(F \ L) = 0`, and let `Wᵢ` be finitely many up-sets, each of them
independent of `F` or of `L` under `ν`. Then one more random bit `Z` can be added: there is a law
on `P × {0, 1}`, again a limit of laws of increasing maps of independent bits, with the marginal
`ν` on `P`, whose last coordinate `Z` satisfies `1_F ≤ Z ≤ 1_L` almost surely and is independent of
every `Wᵢ` (`exists_interpolation`).

For independent bits there is an event `Z` that does this exactly (`exists_isUpperSet_between`).
Along a sequence of laws with limit `ν` the independences hold only in the limit, so the proof uses
the separating event of `exists_separatingEvent`, with its explicit errors, and compactness.

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube PosetLaws.Tools Filter Topology

variable {P : Type*} [DecidableEq P]

/-! ### The interpolation theorem -/

variable [Fintype P] [PartialOrder P] [MeasurableSpace P] {ν : P → ℝ}

/-- **Interpolation.** Let `ν` be a limit of laws of increasing maps of independent bits, let `F`
and `L` be up-sets with `ν(F \ L) = 0`, and let each of the up-sets `Wᵢ` be independent of `F` or
of `L` under `ν`. Then `ν` is the marginal of a law on `P × {0, 1}`, again a limit of laws of
increasing maps of independent bits, whose last coordinate `Z` satisfies `1_F ≤ Z ≤ 1_L` almost
surely and is independent of every `Wᵢ`. -/
theorem exists_interpolation (hν : ν ∈ closure (finiteImageLaws P)) {F L : Finset P}
    (hF : IsUpperSet (F : Set P)) (hL : IsUpperSet (L : Set P)) (hFL : ∑ v ∈ F \ L, ν v = 0)
    {κ : Type*} [Finite κ] {W : κ → Finset P} (hW : ∀ i, IsUpperSet (W i : Set P))
    (hind : ∀ i, setCov ν F (W i) = 0 ∨ setCov ν L (W i) = 0) :
    ∃ ν' ∈ closure (finiteImageLaws (P × Bool)), pushMass Prod.fst ν' = ν ∧
      (∀ v ∈ F, ν' (v, false) = 0) ∧ (∀ v ∉ L, ν' (v, true) = 0) ∧
      ∀ i, setCov ν' (univ ×ˢ {true}) (W i ×ˢ univ) = 0 := by
  classical
  cases nonempty_fintype κ
  -- the total error of a law on `P × {0, 1}`
  let E : (P × Bool → ℝ) → ℝ := fun μ => ∑ v, |pushMass Prod.fst μ v - ν v| +
    ∑ z ∈ F ×ˢ {false}, μ z + ∑ z ∈ Lᶜ ×ˢ {true}, μ z +
      ∑ i, setCov μ (univ ×ˢ {true}) (W i ×ˢ univ)
  have hEc : Continuous E := by
    have h1 := continuous_pushMass (Prod.fst : P × Bool → P)
    have h2 := fun i => continuous_setCov (univ ×ˢ {true}) (W i ×ˢ (univ : Finset Bool))
    fun_prop
  have hZ : IsUpperSet (((univ : Finset P) ×ˢ {true} : Finset (P × Bool)) : Set (P × Bool)) :=
    fun a b hab ha => by
      simp only [coe_product, Set.mem_prod, coe_singleton, Set.mem_singleton_iff, mem_coe,
        mem_univ, true_and] at ha ⊢
      exact Bool.eq_true_of_true_le (ha ▸ hab.2)
  have hW' : ∀ i, IsUpperSet ((W i ×ˢ (univ : Finset Bool) : Finset (P × Bool)) : Set (P × Bool)) :=
    fun i a b hab ha => by
      simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, and_true] at ha ⊢
      exact hW i hab.1 ha
  -- it is enough to make the error small
  suffices hsmall : ∀ ε > 0, ∃ μ ∈ finiteImageLaws (P × Bool), E μ < ε by
    obtain ⟨μ₀, hμ₀, -⟩ := hsmall 1 one_pos
    obtain ⟨μ, hμ, hmin⟩ := (isCompact_closure_finiteImageLaws (P × Bool)).exists_isMinOn
      ⟨μ₀, subset_closure hμ₀⟩ hEc.continuousOn
    have h0 : E μ ≤ 0 := le_of_forall_pos_lt_add fun ε hε => by
      obtain ⟨μ', hμ', hE⟩ := hsmall ε hε
      rw [zero_add]
      exact (hmin (subset_closure hμ')).trans_lt hE
    have h1 : 0 ≤ ∑ v, |pushMass Prod.fst μ v - ν v| := sum_nonneg fun v _ => abs_nonneg _
    have h2 := sum_nonneg_of_mem_closure hμ (F ×ˢ {false})
    have h3 := sum_nonneg_of_mem_closure hμ (Lᶜ ×ˢ {true})
    have hc := fun i => isAssociated_of_mem_closure hμ hZ (hW' i)
    have h4 := sum_nonneg fun i (_ : i ∈ univ) => hc i
    have e1 := (sum_eq_zero_iff_of_nonneg fun v _ => abs_nonneg _).1
      (le_antisymm (by dsimp only [E] at h0; linarith) h1)
    have e2 := (sum_eq_zero_iff_of_nonneg fun z _ => nonneg_of_mem_closure hμ z).1
      (le_antisymm (by dsimp only [E] at h0; linarith) h2)
    have e3 := (sum_eq_zero_iff_of_nonneg fun z _ => nonneg_of_mem_closure hμ z).1
      (le_antisymm (by dsimp only [E] at h0; linarith) h3)
    have e4 := (sum_eq_zero_iff_of_nonneg fun i _ => hc i).1
      (le_antisymm (by dsimp only [E] at h0; linarith) h4)
    exact ⟨μ, hμ, funext fun v => sub_eq_zero.1 (abs_eq_zero.1 (e1 v (mem_univ v))),
      fun v hv => e2 _ (by simpa using hv), fun v hv => e3 _ (by simpa using hv),
      fun i => e4 i (mem_univ i)⟩
  intro ε hε
  -- the two classes of the `Wᵢ`
  let a : Finset κ := univ.filter fun i => setCov ν F (W i) = 0
  let b : Finset κ := univ.filter fun i => ¬setCov ν F (W i) = 0
  -- first the height, then the penalty, then a law near `ν`
  let s := ε / 8
  let t := 1 / (4 * (s * (ε / 4)))
  have hs : 0 < s := by positivity
  have ht : 0 < t := by positivity
  have hts : 1 / (4 * t) / s = ε / 4 := by
    simp only [t]
    field_simp
  let D : (P → ℝ) → ℝ := fun μ => ∑ v, |μ v - ν v| +
    (∑ v ∈ F \ L, μ v + t * ∑ i ∈ b, setCov μ L (W i)) / s + (∑ i ∈ a, setCov μ F (W i)) / s
  have hDc : Continuous D := by
    have h1 := fun i => continuous_setCov L (W i)
    have h2 := fun i => continuous_setCov F (W i)
    fun_prop
  have hD0 : D ν = 0 := by
    have h1 : ∑ i ∈ b, setCov ν L (W i) = 0 :=
      sum_eq_zero fun i hi => (hind i).resolve_left (mem_filter.1 hi).2
    have h2 : ∑ i ∈ a, setCov ν F (W i) = 0 := sum_eq_zero fun i hi => (mem_filter.1 hi).2
    simp only [D, sub_self, abs_zero, sum_const_zero, hFL, h1, h2, mul_zero, add_zero, zero_div]
  obtain ⟨μ, hDμ, hμ⟩ := mem_closure_iff.1 hν {μ | D μ < ε / 4} (isOpen_lt hDc continuous_const)
    (by rw [Set.mem_ofPred_eq, hD0]; positivity)
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hμ
  obtain ⟨Z, hZu, h1, h2, h3⟩ := exists_separatingEvent hp (hF.preimage hf) (hL.preimage hf)
    (W := fun i => f ⁻¹' W i) (fun i => (hW i).preimage hf) a b ht hs
  -- the enlarged map
  let g : (Fin n → Bool) → P × Bool := fun x => (f x, decide (x ∈ Z))
  have hg : Monotone g := fun x y hxy => ⟨hf hxy, by
    simp only [g, Bool.le_iff_imp, decide_eq_true_eq]
    exact fun hx => hZu hxy hx⟩
  refine ⟨readingLaw p g, readingLaw_mem_finiteImageLaws hp.isBias hg, ?_⟩
  have e1 : pushMass Prod.fst (readingLaw p g) = readingLaw p f := pushMass_readingLaw p g Prod.fst
  have e2 : g ⁻¹' ((F ×ˢ {false} : Finset (P × Bool)) : Set (P × Bool)) = f ⁻¹' F \ Z := by
    ext x; simp [g]
  have e3 : g ⁻¹' ((Lᶜ ×ˢ {true} : Finset (P × Bool)) : Set (P × Bool)) = Z \ f ⁻¹' L := by
    ext x; simp [g, and_comm]
  have e4 : g ⁻¹' (((univ : Finset P) ×ˢ {true} : Finset (P × Bool)) : Set (P × Bool)) = Z := by
    ext x; simp [g]
  have e5 : ∀ i, g ⁻¹' ((W i ×ˢ (univ : Finset Bool) : Finset (P × Bool)) : Set (P × Bool)) =
      f ⁻¹' W i := fun i => by ext x; simp [g, em]
  have e6 : f ⁻¹' F \ f ⁻¹' L = f ⁻¹' ((F \ L : Finset P) : Set P) := by
    rw [coe_sdiff, Set.preimage_sdiff]
  have hab : ∑ i, bernCov p (Z.indicator 1) ((f ⁻¹' W i).indicator 1) =
      ∑ i ∈ a, bernCov p (Z.indicator 1) ((f ⁻¹' W i).indicator 1) +
        ∑ i ∈ b, bernCov p (Z.indicator 1) ((f ⁻¹' W i).indicator 1) :=
    (sum_filter_add_sum_filter_not univ _ _).symm
  simp only [e6, ← sum_readingLaw_mem, ← setCov_readingLaw] at h2 h3
  dsimp only [E]
  simp only [e1, sum_readingLaw_mem, e2, e3, setCov_readingLaw, e4, e5, hab]
  have hD : D (readingLaw p f) < ε / 4 := hDμ
  dsimp only [D] at hD
  rw [add_div, hts] at h3
  have hs' : 2 * s = ε / 4 := by simp only [s]; ring
  simp only [setCov_readingLaw] at h2 h3 hD
  linarith

end PosetLaws.Laws
