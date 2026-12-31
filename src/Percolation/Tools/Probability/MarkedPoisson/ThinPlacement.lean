/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.ThinCube

/-!
# Splitting the coordinates of a placement

Grouping the threshold patterns by cardinality turns the conditional integrals
into integrals over two independent cubes.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

omit [Fintype E] in
/-- A summand of a finite decomposition of a measure is absolutely continuous with respect to it,
when its scalar is nonzero. -/
private theorem absCont_of_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι] (ν : Measure α)
    (c : ι → ENNReal) (μ : ι → Measure α) (hdec : ν = ∑ i, c i • μ i) (i : ι) (hc : c i ≠ 0) :
    μ i ≪ ν := by
  have hle : c i • μ i ≤ ν := by
    rw [hdec, ← Measure.sum_fintype]
    exact Measure.le_sum (fun j => c j • μ j) i
  exact (Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hle)

omit [Fintype E] in
/-- **Integral form of the cube thinning** for bounded functionals. -/
private theorem thin_integral (N : ℕ) (t : Fin N → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 1)
    (G : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (C : ℝ) (hG0 : ∀ p, 0 ≤ G p) (hGC : ∀ p, G p ≤ C)
    (hG : AEStronglyMeasurable G ((unitCubeMeas N).prod (unitCubeMeas N))) :
    ∫ p, G p ∂((unitCubeMeas N).prod (unitCubeMeas N)) =
      ∑ b : Fin N → Bool, (∏ k, thinW (b k) (t k)) *
        ∫ p, G (thinMap t b p) ∂((unitCubeMeas N).prod (unitCubeMeas N)) := by
  have hdec := thin_cube N t ht
  have hw : ∀ b : Fin N → Bool, 0 ≤ ∏ k, thinW (b k) (t k) := fun b =>
    Finset.prod_nonneg fun k _ => thinW_nonneg _ (ht k).1 (ht k).2
  have hac : ∀ b : Fin N → Bool, ENNReal.ofReal (∏ k, thinW (b k) (t k)) ≠ 0 →
      Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N)) ≪
        (unitCubeMeas N).prod (unitCubeMeas N) := fun b hb =>
    absCont_of_sum _ _ _ hdec b hb
  have hint : ∀ b : Fin N → Bool,
      Integrable G (ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
        Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N))) := by
    intro b
    by_cases hc0 : ENNReal.ofReal (∏ k, thinW (b k) (t k)) = 0
    · rw [hc0, zero_smul]
      exact integrable_zero_measure
    · rw [integrable_smul_measure hc0 ENNReal.ofReal_ne_top]
      exact integrable_of_bdd (hG.mono_ac (hac b hc0)) hG0 hGC
  have hterm : ∀ b : Fin N → Bool,
      ∫ p, G p ∂(ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
          Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N))) =
        (∏ k, thinW (b k) (t k)) *
          ∫ p, G (thinMap t b p) ∂((unitCubeMeas N).prod (unitCubeMeas N)) := by
    intro b
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw b), smul_eq_mul]
    rcases (hw b).eq_or_lt with h0 | hpos
    · simp only [← h0, zero_mul]
    · have hb : ENNReal.ofReal (∏ k, thinW (b k) (t k)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hpos
      rw [integral_map (thinMap_measurable t b).aemeasurable (hG.mono_ac (hac b hb))]
  calc ∫ p, G p ∂((unitCubeMeas N).prod (unitCubeMeas N))
      = ∫ p, G p ∂(∑ b : Fin N → Bool, ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
          Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N))) := by
        conv_lhs => rw [hdec]
    _ = ∑ b : Fin N → Bool, ∫ p, G p ∂(ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
          Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N))) :=
        integral_finsetSum_measure fun b _ => hint b
    _ = _ := Finset.sum_congr rfl fun b _ => hterm b

omit [Fintype E] in
/-- Permuting the coordinates of both cube factors preserves the integral (no measurability
needed, since the permutation is a measurable equivalence). -/
private theorem integral_perm_pair_eq (n : ℕ) (σ : Equiv.Perm (Fin n))
    (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) :
    ∫ p, H (p.1 ∘ σ, p.2 ∘ σ) ∂((unitCubeMeas n).prod (unitCubeMeas n)) =
      ∫ p, H p ∂((unitCubeMeas n).prod (unitCubeMeas n)) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he : ⇑e = fun g : Fin n → ℝ => g ∘ σ := by
    funext g i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hfun : ⇑(e.prodCongr e) = fun q : (Fin n → ℝ) × (Fin n → ℝ) => (q.1 ∘ σ, q.2 ∘ σ) := by
    funext q
    exact Prod.ext (congrFun he q.1) (congrFun he q.2)
  have hpm : MeasurePreserving ⇑(e.prodCongr e) ((unitCubeMeas n).prod (unitCubeMeas n))
      ((unitCubeMeas n).prod (unitCubeMeas n)) := by
    rw [hfun]
    exact measurePreserving_perm_pair n σ
  have key := hpm.integral_comp' H
  rw [hfun] at key
  exact key

/-- **Placement-level thinning**: the placement sum with the atoms' weights is the sum over sign
patterns of the thinned integrals. -/
private theorem placement_thin (r t : E → ℝ) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (n : ℕ)
    (G : (Fin n → E) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (K : ℝ)
    (hG0 : ∀ π p, 0 ≤ G π p) (hGK : ∀ π p, G π p ≤ K)
    (hmeas : ∀ π, AEStronglyMeasurable (G π) ((unitCubeMeas n).prod (unitCubeMeas n))) :
    ∑ π : Fin n → E, (∏ k, r (π k)) * ∫ p, G π p ∂((unitCubeMeas n).prod (unitCubeMeas n)) =
      ∑ b : Fin n → Bool, ∑ π : Fin n → E, (∏ k, r (π k) * thinW (b k) (t (π k))) *
        ∫ p, G π (thinMap (fun k => t (π k)) b p) ∂((unitCubeMeas n).prod (unitCubeMeas n)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [thin_integral n (fun k => t (π k)) (fun k => ht (π k)) (G π) K (hG0 π) (hGK π) (hmeas π),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **Symmetry of a pattern term**: permuting the atoms of the sign pattern leaves the
placement-sum of thinned integrals unchanged. -/
private theorem pattern_perm (r t : E → ℝ) (n : ℕ)
    (G : (Fin n → E) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hGsym : ∀ (σ : Equiv.Perm (Fin n)) (π : Fin n → E) (q : (Fin n → ℝ) × (Fin n → ℝ)),
      G (π ∘ σ) (q.1 ∘ σ, q.2 ∘ σ) = G π q)
    (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    ∑ π : Fin n → E, (∏ k, r (π k) * thinW (b k) (t (π k))) *
        ∫ p, G π (thinMap (fun k => t (π k)) b p) ∂((unitCubeMeas n).prod (unitCubeMeas n)) =
      ∑ π : Fin n → E, (∏ k, r (π k) * thinW (b (σ.symm k)) (t (π k))) *
        ∫ p, G π (thinMap (fun k => t (π k)) (fun k => b (σ.symm k)) p)
          ∂((unitCubeMeas n).prod (unitCubeMeas n)) := by
  rw [← sum_comp_perm σ (fun π => (∏ k, r (π k) * thinW (b k) (t (π k))) *
        ∫ p, G π (thinMap (fun k => t (π k)) b p) ∂((unitCubeMeas n).prod (unitCubeMeas n)))]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  · -- weights: reindex the product by σ
    rw [← Equiv.prod_comp σ (fun j => r (π j) * thinW (b (σ.symm j)) (t (π j)))]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  · -- integrals: permute the coordinates
    have hp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        G (π ∘ σ) (thinMap (fun k => t ((π ∘ σ) k)) b p) =
          G π (thinMap (fun k => t (π k)) (fun k => b (σ.symm k))
            (p.1 ∘ σ.symm, p.2 ∘ σ.symm)) := by
      intro p
      rw [← hGsym σ π (thinMap (fun k => t (π k)) (fun k => b (σ.symm k))
            (p.1 ∘ σ.symm, p.2 ∘ σ.symm))]
      congr 1
      refine Prod.ext ?_ ?_
      · funext k
        simp [thinMap]
      · funext k
        simp [thinMap, thinV, Function.comp]
    simp only [hp]
    exact integral_perm_pair_eq n σ.symm
      (fun q => G π (thinMap (fun k => t (π k)) (fun k => b (σ.symm k)) q))

omit [Fintype E] in
/-- The initial segment `{k < m}` of `Fin N` has `m` elements when `m ≤ N`. -/
private theorem card_filter_val_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun k : Fin N => (k : ℕ) < m)).card = m := by
  have h : (Finset.univ.filter (fun k : Fin N => (k : ℕ) < m)).map Fin.valEmbedding =
      Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hx
      exact ⟨⟨x, lt_of_lt_of_le hx hm⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Finset.card_range]

omit [Fintype E] in
/-- Any sign pattern is a permutation of the canonical pattern with the same number of `true`s. -/
private theorem pattern_perm_exists (N : ℕ) (b : Fin N → Bool) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k : Fin N,
      b (σ k) = decide ((k : ℕ) < (Finset.univ.filter (fun j => b j = true)).card) := by
  classical
  have hmN : (Finset.univ.filter (fun j => b j = true)).card ≤ N := by
    have := Finset.card_le_univ (Finset.univ.filter (fun j => b j = true))
    simpa using this
  have hBc : (Finset.univ.filter (fun k : Fin N => (k : ℕ) <
      (Finset.univ.filter (fun j => b j = true)).card)).card =
      (Finset.univ.filter (fun j => b j = true)).card :=
    card_filter_val_lt N _ hmN
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hBc
  refine ⟨σ, fun k => ?_⟩
  have hmem0 : σ k ∈ (Finset.univ.filter (fun k : Fin N => (k : ℕ) <
        (Finset.univ.filter (fun j => b j = true)).card)).map σ.toEmbedding ↔
      k ∈ Finset.univ.filter (fun k : Fin N => (k : ℕ) <
        (Finset.univ.filter (fun j => b j = true)).card) := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rw [hσ] at hmem0
  have hmem := hmem0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact hmem

omit [Fintype E] in
/-- **Grouping of sign patterns**: a sum over sign patterns of a function invariant under
permutations of the atoms collapses to a binomial sum over the number of disclosed atoms. -/
private theorem sum_pattern_group (N : ℕ) (Tf : (Fin N → Bool) → ℝ)
    (hTs : ∀ (σ : Equiv.Perm (Fin N)) (b : Fin N → Bool), Tf (fun k => b (σ.symm k)) = Tf b) :
    ∑ b : Fin N → Bool, Tf b =
      ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * Tf (fun k => decide ((k : ℕ) < m)) := by
  classical
  have hcan : ∀ b : Fin N → Bool, Tf b =
      Tf (fun k => decide ((k : ℕ) < (Finset.univ.filter (fun j => b j = true)).card)) := by
    intro b
    obtain ⟨σ, hσ⟩ := pattern_perm_exists N b
    have h := hTs σ.symm b
    rw [Equiv.symm_symm] at h
    rw [← h]
    congr 1
    funext k
    exact hσ k
  rw [Finset.sum_congr rfl fun b _ => hcan b]
  have hbij : ∑ b : Fin N → Bool,
      Tf (fun k => decide ((k : ℕ) < (Finset.univ.filter (fun j => b j = true)).card)) =
      ∑ A : Finset (Fin N), Tf (fun k => decide ((k : ℕ) < A.card)) := by
    refine Fintype.sum_bijective (fun b => Finset.univ.filter (fun j => b j = true)) ?_ _ _
      (fun b => rfl)
    constructor
    · intro b1 b2 h
      funext j
      have hj := congrArg (fun s : Finset (Fin N) => j ∈ s) h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Bool.eq_iff_iff.2 hj.to_iff
    · intro A
      exact ⟨fun j => decide (j ∈ A), by ext j; simp⟩
  have hpow := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin N)))
    (fun m : ℕ => Tf (fun k : Fin N => decide ((k : ℕ) < m)))
  beta_reduce at hpow
  rw [hbij, ← Finset.powerset_univ, hpow]
  simp [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-! ### Splitting a cube into two blocks -/

/-- Two cube-pairs: the block of the first `a` atoms and the block of the last `b` atoms. -/
abbrev splitSpace (a b : ℕ) : Type :=
  ((Fin a → ℝ) × (Fin a → ℝ)) × ((Fin b → ℝ) × (Fin b → ℝ))

/-- The uniform measure on `splitSpace a b`: the product of the two block measures. -/
noncomputable abbrev splitMeas (a b : ℕ) : Measure (splitSpace a b) :=
  ((unitCubeMeas a).prod (unitCubeMeas a)).prod ((unitCubeMeas b).prod (unitCubeMeas b))

/-- The cube of `a + b` coordinates is the product of its first `a` and last `b` coordinates. -/
noncomputable def splitE (a b : ℕ) : (Fin (a + b) → ℝ) ≃ᵐ ((Fin a → ℝ) × (Fin b → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))

private theorem measurePreserving_splitE (a b : ℕ) :
    MeasurePreserving (splitE a b) (unitCubeMeas (a + b))
      ((unitCubeMeas a).prod (unitCubeMeas b)) := by
  have h1 := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ)
    finSumFinEquiv) (measurePreserving_piCongrLeft
      (fun _ : Fin (a + b) => volume.restrict (Set.Ioo (0 : ℝ) 1)) finSumFinEquiv)
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin a ⊕ Fin b => volume.restrict (Set.Ioo (0 : ℝ) 1))).comp h1

private theorem splitE_symm_apply (a b : ℕ) (y : (Fin a → ℝ) × (Fin b → ℝ)) :
    (splitE a b).symm y = Fin.append y.1 y.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (a + b) => ℝ)
      finSumFinEquiv ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm y)
      (Sum.inl j)
    rw [finSumFinEquiv_apply_left] at h
    exact h.trans rfl
  · rw [Fin.append_right]
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (a + b) => ℝ)
      finSumFinEquiv ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm y)
      (Sum.inr j)
    rw [finSumFinEquiv_apply_right] at h
    exact h.trans rfl

/-- Shuffle of the two middle factors of a product of four factors. -/
noncomputable def shuffleE (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun q : (A × B) × (C × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : (A × C) × (B × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    fun_prop

/-- The block split of two cubes of `a + b` coordinates each. -/
noncomputable def blockE (a b : ℕ) :
    ((Fin (a + b) → ℝ) × (Fin (a + b) → ℝ)) ≃ᵐ splitSpace a b :=
  (MeasurableEquiv.prodCongr (splitE a b) (splitE a b)).trans (shuffleE _ _ _ _)

private theorem measurePreserving_blockE (a b : ℕ) :
    MeasurePreserving (blockE a b) ((unitCubeMeas (a + b)).prod (unitCubeMeas (a + b)))
      (splitMeas a b) :=
  (measurePreserving_shuffle (unitCubeMeas a) (unitCubeMeas b) (unitCubeMeas a)
    (unitCubeMeas b)).comp ((measurePreserving_splitE a b).prod (measurePreserving_splitE a b))

private theorem integral_blockE (a b : ℕ) (H : (Fin (a + b) → ℝ) × (Fin (a + b) → ℝ) → ℝ) :
    ∫ p, H p ∂((unitCubeMeas (a + b)).prod (unitCubeMeas (a + b))) =
      ∫ q, H ((blockE a b).symm q) ∂(splitMeas a b) :=
  ((MeasurePreserving.symm (blockE a b) (measurePreserving_blockE a b)).integral_comp' H).symm

private theorem blockE_symm_apply (a b : ℕ) (q : splitSpace a b) :
    (blockE a b).symm q = (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2) := by
  change ((splitE a b).symm (q.1.1, q.2.1), (splitE a b).symm (q.1.2, q.2.2)) = _
  rw [splitE_symm_apply, splitE_symm_apply]

/-- The rescaled integrand of one block: the first `a` atoms have marks `t + (1 - t) u`, the last
`b` atoms have marks `t u`. -/
def splitF (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : E → ℝ) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E) (q : splitSpace a b) : ℝ :=
  F (a + b) (Fin.append π₁ π₂) (Fin.append q.1.1 q.2.1)
    (Fin.append (fun k => t (π₁ k) + (1 - t (π₁ k)) * q.1.2 k) (fun k => t (π₂ k) * q.2.2 k))

omit [Fintype E] in
/-- The thinning of the block split is the block split of the rescaled marks. -/
private theorem thinMap_blockE (t : E → ℝ) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E)
    (q : splitSpace a b) :
    thinMap (fun k => t (Fin.append π₁ π₂ k)) (fun k => decide ((k : ℕ) < a))
        ((blockE a b).symm q) =
      (Fin.append q.1.1 q.2.1,
        Fin.append (fun k => t (π₁ k) + (1 - t (π₁ k)) * q.1.2 k)
          (fun k => t (π₂ k) * q.2.2 k)) := by
  rw [blockE_symm_apply]
  refine Prod.ext rfl (funext fun k => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [thinMap, thinV, Fin.append_left, j.isLt]
  · simp [thinMap, thinV, Fin.append_right]

omit [Fintype E] in
/-- The product weight of a block placement splits into the two blocks. -/
private theorem prod_append_weight (r t : E → ℝ) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E) :
    ∏ k : Fin (a + b), r (Fin.append π₁ π₂ k) *
        thinW (decide ((k : ℕ) < a)) (t (Fin.append π₁ π₂ k)) =
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) * ∏ k, t (π₂ k) * r (π₂ k) := by
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp [thinW, Fin.append_left, mul_comm]
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp [thinW, Fin.append_right, mul_comm]

omit [Fintype E] in
/-- The rescaled integrand of a block is integrable when the thinning weight of its pattern is
nonzero: the thinning is then absolutely continuous with respect to the cube. -/
theorem integrable_splitF {C : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (t : E → ℝ) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E)
    (hw : ∏ k : Fin (a + b), thinW (decide ((k : ℕ) < a)) (t (Fin.append π₁ π₂ k)) ≠ 0) :
    Integrable (splitF F t a b π₁ π₂) (splitMeas a b) := by
  have ht' : ∀ k : Fin (a + b), 0 ≤ t (Fin.append π₁ π₂ k) ∧ t (Fin.append π₁ π₂ k) ≤ 1 :=
    fun k => ht _
  have hpos : ENNReal.ofReal
      (∏ k : Fin (a + b), thinW (decide ((k : ℕ) < a)) (t (Fin.append π₁ π₂ k))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_le_of_ne
      (Finset.prod_nonneg fun k _ => thinW_nonneg _ (ht' k).1 (ht' k).2) (Ne.symm hw)
  have hac := absCont_of_sum _ _ _
    (thin_cube (a + b) (fun k => t (Fin.append π₁ π₂ k)) ht')
    (fun k => decide ((k : ℕ) < a)) hpos
  have hqmp : QuasiMeasurePreserving
      (thinMap (fun k => t (Fin.append π₁ π₂ k)) (fun k => decide ((k : ℕ) < a)))
      ((unitCubeMeas (a + b)).prod (unitCubeMeas (a + b)))
      ((unitCubeMeas (a + b)).prod (unitCubeMeas (a + b))) :=
    ⟨(thinMap_measurable _ _).aemeasurable, hac⟩
  have hG := (hmeas (a + b) (Fin.append π₁ π₂)).comp_quasiMeasurePreserving hqmp
  have hint : Integrable
      ((fun p : (Fin (a + b) → ℝ) × (Fin (a + b) → ℝ) => F (a + b) (Fin.append π₁ π₂) p.1 p.2) ∘
        thinMap (fun k => t (Fin.append π₁ π₂ k)) (fun k => decide ((k : ℕ) < a)))
      ((unitCubeMeas (a + b)).prod (unitCubeMeas (a + b))) :=
    integrable_of_bdd hG (fun p => (hFbd _ _ _ _).1) (fun p => (hFbd _ _ _ _).2)
  have hfun : splitF F t a b π₁ π₂ =
      ((fun p : (Fin (a + b) → ℝ) × (Fin (a + b) → ℝ) => F (a + b) (Fin.append π₁ π₂) p.1 p.2) ∘
        thinMap (fun k => t (Fin.append π₁ π₂ k)) (fun k => decide ((k : ℕ) < a))) ∘
        (blockE a b).symm := by
    funext q
    simp only [Function.comp_apply, thinMap_blockE]
    rfl
  rw [hfun]
  exact ((MeasurePreserving.symm (blockE a b) (measurePreserving_blockE a b)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr hint

/-- The placement sum of the thinned integrals for a sign pattern `b` of `N` atoms. -/
noncomputable def placeTf (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (N : ℕ) (b : Fin N → Bool) : ℝ :=
  ∑ π : Fin N → E, (∏ k, r (π k) * thinW (b k) (t (π k))) *
    ∫ p, F N π (thinMap (fun k => t (π k)) b p).1 (thinMap (fun k => t (π k)) b p).2
      ∂((unitCubeMeas N).prod (unitCubeMeas N))

/-- Reindexing a sum over placements of `a + b` atoms by the first `a` and the last `b` atoms. -/
private theorem sum_fin_append {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (f : (Fin (a + b) → E) → M) :
    ∑ π : Fin (a + b) → E, f π = ∑ π₁ : Fin a → E, ∑ π₂ : Fin b → E, f (Fin.append π₁ π₂) := by
  have hbij : Function.Bijective (fun x : (Fin a → E) × (Fin b → E) => Fin.append x.1 x.2) := by
    constructor
    · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have hu : u₁ = u₂ := funext fun i => by simpa using congrFun h (Fin.castAdd b i)
      have hv : v₁ = v₂ := funext fun j => by simpa using congrFun h (Fin.natAdd a j)
      rw [hu, hv]
    · intro w
      exact ⟨(fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j)),
        Fin.append_castAdd_natAdd⟩
  calc ∑ π : Fin (a + b) → E, f π
      = ∑ x : (Fin a → E) × (Fin b → E), f (Fin.append x.1 x.2) :=
        (Fintype.sum_bijective _ hbij (fun x => f (Fin.append x.1 x.2)) f (fun x => rfl)).symm
    _ = ∑ π₁ : Fin a → E, ∑ π₂ : Fin b → E, f (Fin.append π₁ π₂) :=
        Fintype.sum_prod_type' (fun π₁ π₂ => f (Fin.append π₁ π₂))

/-- The canonical placement sum (the first `a` atoms disclosed), in block form. -/
theorem placeTf_block (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (a b N : ℕ) (h : a + b = N) :
    placeTf r t F N (fun k => decide ((k : ℕ) < a)) =
      ∑ π₁ : Fin a → E, ∑ π₂ : Fin b → E,
        ((∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (∏ k, t (π₂ k) * r (π₂ k))) *
          ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b) := by
  subst h
  unfold placeTf
  refine (sum_fin_append a b _).trans (Finset.sum_congr rfl fun π₁ _ =>
    Finset.sum_congr rfl fun π₂ _ => ?_)
  dsimp only
  rw [prod_append_weight r t a b π₁ π₂, integral_blockE a b]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [thinMap_blockE, splitF]

/-- The `N`-atom Poisson term, expanded over the number `m` of disclosed atoms. -/
theorem poissonTerm_placeTf (r t : E → ℝ)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u, F n (π ∘ σ) (s ∘ σ) (u ∘ σ) = F n π s u)
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) (N : ℕ) :
    poissonTerm r F N = Real.exp (-∑ e, r e) / (N.factorial : ℝ) *
      ∑ m ∈ Finset.range (N + 1),
        (N.choose m : ℝ) * placeTf r t F N (fun k => decide ((k : ℕ) < m)) := by
  have hsum : ∑ π : Fin N → E, (∏ k, r (π k)) *
      ∫ p, F N π p.1 p.2 ∂((unitCubeMeas N).prod (unitCubeMeas N)) =
      ∑ b : Fin N → Bool, placeTf r t F N b :=
    placement_thin r t ht N (fun π q => F N π q.1 q.2) (C * ((N : ℝ) + 1))
      (fun π p => (hFbd N π p.1 p.2).1) (fun π p => (hFbd N π p.1 p.2).2) (fun π => hmeas N π)
  have hTs : ∀ (σ : Equiv.Perm (Fin N)) (b : Fin N → Bool),
      placeTf r t F N (fun k => b (σ.symm k)) = placeTf r t F N b := fun σ b =>
    (pattern_perm r t N (fun π q => F N π q.1 q.2) (fun σ π q => hsym N σ π q.1 q.2) σ b).symm
  have hint : ∀ π : Fin N → E,
      Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => F N π p.1 p.2)
        ((unitCubeMeas N).prod (unitCubeMeas N)) := fun π =>
    integrable_of_bdd (hmeas N π) (fun p => (hFbd N π p.1 p.2).1) (fun p => (hFbd N π p.1 p.2).2)
  unfold poissonTerm
  rw [← sum_pattern_group N (placeTf r t F N) hTs, ← hsum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_iter_prod (fun s u => F N π s u) (hint π)]

end ProbabilityTheory
