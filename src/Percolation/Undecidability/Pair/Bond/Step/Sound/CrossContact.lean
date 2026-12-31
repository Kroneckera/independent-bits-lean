/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.Precontact

/-!
# Isolating a pair of centres

Removing one star preserves at least half of every distinguished old pair's common lower
bound. Harris' inequality extends the calibration estimate to every old label and, via an
overlap arm, to the other centre. Deleting both stars can only reduce those probabilities.
See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate.RecoveredStep

section Join

variable {X : Type*} [Finite X] {α β γ : Setoid X → ℝ}

private theorem join_average (α β : Setoid X → ℝ) (x y : X) :
    connProb (lawJoin α β) x y = ∑ τ, β τ * lawProb α {σ | (τ ⊔ σ) x y} := by
  rw [lawJoin_comm, connProb_def, lawProb_eq_sum_mul, sum_lawJoin_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [lawProb_eq_sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun σ _ => mul_assoc _ _ _

private theorem join_mono (ha : ∀ σ, 0 ≤ α σ) (hb : ∀ τ, 0 ≤ β τ) (hs : ∑ τ, β τ = 1)
    (x y : X) : connProb α x y ≤ connProb (lawJoin α β) x y := by
  rw [join_average]
  calc connProb α x y = ∑ τ, β τ * connProb α x y := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
      (lawProb_mono ha fun σ h => (show σ ≤ τ ⊔ σ from le_sup_right) h) (hb τ)

private theorem join_gain (ha : ∀ σ, 0 ≤ α σ) (hsa : ∑ σ, α σ = 1)
    (hb : ∀ τ, 0 ≤ β τ) (hsb : ∑ τ, β τ = 1) (x y : X) :
    connProb (lawJoin α β) x y ≤ connProb α x y + (1 - β ⊥) := by
  classical
  rw [join_average, ← add_sum_erase _ _ (mem_univ ⊥)]
  have hbot : {σ : Setoid X | (⊥ ⊔ σ) x y} = {σ | σ x y} := by
    ext σ; change (⊥ ⊔ σ) x y ↔ σ x y; rw [bot_sup_eq]
  rw [hbot]
  refine add_le_add (mul_le_of_le_one_left (lawProb_nonneg ha _)
    ((single_le_sum (fun τ _ => hb τ) (mem_univ ⊥)).trans_eq hsb)) ?_
  rw [← hsb, ← sum_erase_eq_sub (mem_univ ⊥)]
  exact sum_le_sum fun τ _ => mul_le_of_le_one_right (hb τ) (lawProb_le_one ha hsa _)

private theorem cancel_join (hγ : ∀ π, 0 ≤ γ π) (hbot : 0 < γ ⊥)
    (he : lawJoin α γ = lawJoin β γ) : α = β := by
  apply lowerSum_injective
  funext π
  have hpos : 0 < lawProb γ (Set.Iic π) := by
    rw [← lawProb_singleton γ ⊥] at hbot
    exact hbot.trans_le (lawProb_mono hγ (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr bot_le)))
  have h := congrArg (fun ν => lawProb ν (Set.Iic π)) he
  simp only [lawProb_Iic_lawJoin] at h
  exact mul_right_cancel₀ hpos.ne' h

end Join

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw} {d : ℝ}
variable (R : RecoveredStep T ε μ d)

private noncomputable def placed (w : G.Center) :=
  lawMap (G.place w) (starCenterLaw (G.armRate R.q w))

private theorem placed_nonneg (w : G.Center) (π) : 0 ≤ R.placed w π :=
  lawMap_nonneg _ (starCenterLaw_nonneg (R.arm_isBias w)) _

private theorem placed_sum (w : G.Center) : ∑ π, R.placed w π = 1 := by
  rw [placed, sum_lawMap, sum_starCenterLaw]

private theorem placed_bot (w : G.Center) : 1 - ∑ i, G.armRate R.q w i ≤ R.placed w ⊥ := by
  refine (one_sub_sum_le_starCenterLaw_bot (R.arm_isBias w)).trans ?_
  rw [placed, ← lawProb_singleton (starCenterLaw _) ⊥,
    ← lawProb_singleton (lawMap _ _) ⊥, lawProb_lawMap]
  exact lawProb_mono (starCenterLaw_nonneg (R.arm_isBias w))
    (Set.singleton_subset_iff.mpr (Setoid.map_bot _))

private theorem placed_pos (w : G.Center) : 0 < R.placed w ⊥ :=
  lt_of_lt_of_le (sub_pos.mpr ((R.sum_arm_le_quarter w).trans_lt (by norm_num))) (R.placed_bot w)

private theorem restore_other (i : Fin G.h) (j : Fin G.l) :
    R.omitStars {.inl i} = lawJoin (R.omitStars {.inl i, .inr j}) (R.placed (.inr j)) ∧
    R.omitStars {.inr j} = lawJoin (R.omitStars {.inl i, .inr j}) (R.placed (.inl i)) := by
  have h (w : G.Center) : lawJoin (R.omitStars {w}) (R.placed w) = R.omitStars ∅ :=
    (G.without_singleton _ _ _).symm
  have hpair : R.omitStars ∅ = lawJoin (R.omitStars {.inl i, .inr j})
      (lawJoin (R.placed (.inl i)) (R.placed (.inr j))) := G.without_pair _ _ _ _
  constructor
  · apply cancel_join (R.placed_nonneg (.inl i)) (R.placed_pos _)
    rw [h, hpair, lawJoin_assoc, lawJoin_comm (R.placed (.inr j))]
  · apply cancel_join (R.placed_nonneg (.inr j)) (R.placed_pos _)
    rw [h, hpair, lawJoin_assoc]

private theorem placed_arm (w : G.Center) (i : G.Arm w) :
    connProb (R.placed w) (.inr w) (.inl (G.armEmb w i)) = G.armRate R.q w i := by
  change connProb (lawMap (G.place w) _) (G.place w none) (G.place w (some i)) = _
  rw [← connProb_lawComap, lawComap_lawMap (G.place w).injective, connProb_starCenterLaw_none]

private theorem p0_le_pair (h : T.Checks ε μ) (i j : Fin (G.m + 1)) (hij : i < j) :
    G.p0Val μ ≤ connProb μ (G.oldEmb (G.fA i)) (G.oldEmb (G.fA j)) := by
  let s := univ.filter fun p : Fin (G.m + 1) × Fin (G.m + 1) => p.1 < p.2
  let f (p : Fin (G.m + 1) × Fin (G.m + 1)) :=
    connProb μ (G.oldEmb (G.fA p.1)) (G.oldEmb (G.fA p.2))
  have hm : (i, j) ∈ s := mem_filter.mpr ⟨mem_univ _, hij⟩
  have hp (p) : f p ∈ Set.Icc (0 : ℝ) 1 :=
    connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond) _ _
  change ∏ p ∈ s, f p ≤ f (i, j)
  rw [← prod_erase_mul _ _ hm]
  exact mul_le_of_le_one_left (hp _).1 (prod_le_one₀ (fun p _ => (hp p).1) fun p _ => (hp p).2)

private theorem p0_le_full (u v : G.A) :
    G.p0Val μ ≤ connProb (R.omitStars ∅) (.inl (G.embA u)) (.inl (G.embA v)) := by
  rw [omitStars, ← R.trace, connProb_lawComap]
  let e := (finSuccEquiv G.m).symm
  change G.p0Val μ ≤ connProb μ (G.oldEmb (G.fA (e u))) (G.oldEmb (G.fA (e v)))
  rcases lt_trichotomy (e u) (e v) with h | h | h
  · exact p0_le_pair R.checks _ _ h
  · rw [h, connProb_def, show {π : Setoid (Fin G.n₀) |
        π (G.oldEmb (G.fA (e v))) (G.oldEmb (G.fA (e v)))} = Set.univ from
        Set.eq_univ_of_forall fun π => π.refl' _, lawProb_univ,
        sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ R.checks.bond)]
    exact R.checks.prod_le_one
  · rw [connProb_comm]; exact p0_le_pair R.checks _ _ h

private theorem old_pair (w : G.Center) (u v : G.A) :
    G.p0Val μ / 2 ≤ connProb (R.omitStars {w}) (.inl (G.embA u)) (.inl (G.embA v)) := by
  have hg := join_gain (R.omit_nonneg {w}) (R.sum_omit _) (R.placed_nonneg w) (R.placed_sum w)
    (.inl (G.embA u)) (.inl (G.embA v))
  have he : R.omitStars ∅ = lawJoin (R.omitStars {w}) (R.placed w) := G.without_singleton _ _ _
  rw [← he] at hg
  linarith only [hg, R.p0_le_full u v, R.placed_bot w, R.sum_arm_le_half w]

private theorem old_contact (w : G.Center) (u : G.A) :
    connProb (R.omitStars {w}) (.inr w) (.inl (G.embA u)) ≤
      2 * contactCost G * Checks.loss T ε μ := by
  let i : G.Arm w := Classical.choice (G.armNonempty w)
  have hb := R.old_pair w u (G.family.arm w i)
  have hc := chain_le (R.omit_bond {w}) (.inr w) (.inl (G.embA u)) (.inl (G.armEmb w i))
  have h₁ := (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ connProb (R.omitStars {w}) (.inr w) (.inl (G.embA u)) from
      lawProb_nonneg (R.omit_nonneg _) _)).trans (hc.trans (R.precontact w i))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left R.checks.tol_le_loss_prod (contactCost_pos G).le)
  apply le_of_mul_le_mul_right _ R.checks.prod_pos
  linarith only [h₂]

/-- Trace on the pair of centres and the old alphabet before restoring either star. -/
noncomputable def pairBase (i : Fin G.h) (j : Fin G.l) :=
  lawComap (G.pairPlace i j) (R.omitStars {.inl i, .inr j})

/-- Nonnegativity of the background on the pair. -/
theorem pairBase_nonneg (i : Fin G.h) (j : Fin G.l) (π) : 0 ≤ R.pairBase i j π :=
  lawComap_nonneg _ (R.omit_nonneg _) _

/-- The pair background is normalized. -/
theorem sum_pairBase (i : Fin G.h) (j : Fin G.l) : ∑ π, R.pairBase i j π = 1 := by
  rw [pairBase, sum_lawComap, R.sum_omit]

private theorem pair_old (i : Fin G.h) (j : Fin G.l) (k : Fin 2) (u : G.A) :
    connProb (R.pairBase i j) (.inl k) (.inr u) ≤ 2 * contactCost G * Checks.loss T ε μ := by
  rw [pairBase, connProb_lawComap]
  obtain ⟨h₀, h₁⟩ := R.restore_other i j
  fin_cases k
  · refine le_trans ?_ (R.old_contact (.inl i) u)
    rw [h₀]; exact join_mono (R.omit_nonneg _) (R.placed_nonneg _) (R.placed_sum _) _ _
  · refine le_trans ?_ (R.old_contact (.inr j) u)
    rw [h₁]; exact join_mono (R.omit_nonneg _) (R.placed_nonneg _) (R.placed_sum _) _ _

private theorem overlap_rate (i : Fin G.h) (j : Fin G.l) (b : G.C) :
    d * G.tau μ ^ 3 ≤
      connProb (R.omitStars {.inl i}) (.inr (.inr j)) (.inl (G.armEmb (.inl i) b.val)) := by
  rw [(R.restore_other i j).1, lawJoin_comm]
  refine le_trans ?_ (join_mono (R.placed_nonneg _) (R.omit_nonneg _) (R.sum_omit _) _ _)
  exact (R.lower ⟨.inr j, some b⟩).trans_eq (R.placed_arm (.inr j) (some b)).symm

private theorem pair_centres (i : Fin G.h) (j : Fin G.l) :
    connProb (R.pairBase i j) (.inl 0) (.inl 1) ≤ contactCost G / d * Checks.loss T ε μ := by
  obtain ⟨b, hb⟩ := card_pos.mp G.card_C_pos
  have hh := chain_le (R.omit_bond {.inl i}) (.inr (.inl i)) (.inr (.inr j))
    (.inl (G.armEmb (.inl i) b))
  have hn : 0 ≤ connProb (R.omitStars {.inl i}) (.inr (.inl i)) (.inr (.inr j)) :=
    lawProb_nonneg (R.omit_nonneg _) _
  have hle := (mul_le_mul_of_nonneg_left (R.overlap_rate i j ⟨b, hb⟩) hn).trans
    (hh.trans ((R.precontact (.inl i) b).trans (mul_le_mul_of_nonneg_left
      R.checks.tol_le_loss_cube (contactCost_pos G).le)))
  rw [pairBase, connProb_lawComap]
  have hm := join_mono (R.omit_nonneg {.inl i, .inr j}) (R.placed_nonneg (.inr j))
    (R.placed_sum _) (.inr (.inl i)) (.inr (.inr j))
  rw [← (R.restore_other i j).1] at hm
  refine hm.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ R.pos]
  exact le_of_mul_le_mul_right (by rwa [mul_assoc, mul_assoc]) (pow_pos R.checks.tau_pos 3)

section Isolation

variable {A : Type*}

private def touches : Set (Setoid (Fin 2 ⊕ A)) :=
  {π | π (.inl 0) (.inl 1)} ∪ ⋃ k : Fin 2, ⋃ u : A, {π | π (.inl k) (.inr u)}

private theorem erase_eq {π : Setoid (Fin 2 ⊕ A)} (h : π ∉ touches) :
    (π.comap Sum.inr).map Sum.inr = π := by
  have h₀ : ¬π (.inl 0) (.inl 1) := fun he => h (.inl he)
  have h₁ (k : Fin 2) (u : A) : ¬π (.inl k) (.inr u) :=
    fun he => h (.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨u, he⟩⟩))
  refine le_antisymm (Setoid.gc_map_comap.l_le le_rfl) ?_
  rintro (i | x) (j | y) hij
  · suffices i = j by subst j; exact Setoid.refl' _ _
    fin_cases i <;> fin_cases j
    exacts [rfl, (h₀ hij).elim, (h₀ (π.symm' hij)).elim, rfl]
  · exact (h₁ i y hij).elim
  · exact (h₁ j x (π.symm' hij)).elim
  · exact Setoid.le_comap_map (f := Sum.inr) (r := π.comap Sum.inr) hij

private theorem erase_bound [Finite A] {ν : Setoid (Fin 2 ⊕ A) → ℝ} (hn : ∀ π, 0 ≤ ν π) :
    l1Norm (ν - lawMap Sum.inr (lawComap Sum.inr ν)) ≤ 2 * lawProb ν touches := by
  refine l1Norm_le_iff_forall_sum_mul_le.mpr fun f hf => ?_
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  rw [sum_lawMap_mul, sum_lawComap_mul, ← sum_sub_distrib, lawProb_def, Finset.mul_sum]
  refine sum_le_sum fun π _ => ?_
  by_cases h : π ∈ touches
  · rw [Set.indicator_of_mem h, ← mul_sub, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (hn _)
    exact (le_abs_self _).trans ((abs_sub _ _).trans
      ((add_le_add (hf _) (hf _)).trans_eq one_add_one_eq_two))
  · rw [erase_eq h, sub_self, Set.indicator_of_notMem h, mul_zero]

end Isolation

/-- Cost of erasing all contacts with the two marked centres. -/
noncomputable def isolationCost (G : StepGeom) (d : ℝ) : ℝ :=
  2 * (contactCost G / d + 2 * (Fintype.card G.A * (2 * contactCost G)))

/-- Isolating both centres changes the pair background by a controlled absolute mass. -/
theorem isolate (i : Fin G.h) (j : Fin G.l) :
    l1Norm (R.pairBase i j - lawMap Sum.inr (lawComap Sum.inr (R.pairBase i j))) ≤
      isolationCost G d * Checks.loss T ε μ := by
  have hn := R.pairBase_nonneg i j
  refine (erase_bound hn).trans ?_
  rw [isolationCost, mul_assoc, add_mul, mul_assoc (2 : ℝ) (Fintype.card G.A * _),
    mul_assoc (Fintype.card G.A : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  unfold touches
  refine (lawProb_union_le hn _ _).trans (add_le_add (R.pair_centres i j) ?_)
  refine (lawProb_iUnion_le hn _).trans ((sum_le_sum fun k _ =>
    (lawProb_iUnion_le hn _).trans (sum_le_sum fun u _ => R.pair_old i j k u)).trans_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]

end Percolation.BondPair.StepTemplate.RecoveredStep
