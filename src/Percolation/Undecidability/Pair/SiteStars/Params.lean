/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Defs
public import Percolation.Tools.Analysis.LogConvex
public import BernoulliCube.Product

/-!
# Size and rate bounds for tagged stars

The parameter constraints control the costs of switching and monitoring and keep the normalizing
denominator of the reading at least one half. Disjoint pairs of half-ports give independent
arm selections. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T : Type*}

/-- The size parameter is at least one hundred. -/
lemma StarData.StarParams.N_ge_100 {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (100 : ℝ) ≤ N := by
  exact_mod_cast (show 100 ≤ N by have := hp.N_ge; omega)

/-- The arm contribution to the size parameter is at least nine per arm. -/
lemma StarData.StarParams.nine_h_le_N {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (9 : ℝ) * h ≤ N := by
  exact_mod_cast (show 9 * h ≤ N by have := hp.N_ge; omega)

/-- The size parameter bounds the total number of monitors. -/
lemma StarData.StarParams.mon_count_le_N {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : ((2 * h + 1 + lL + lR : ℕ) : ℝ) ≤ N := by
  exact_mod_cast (show 2 * h + 1 + lL + lR ≤ N by have := hp.N_ge; omega)

/-- The exterior, including both roots, has size at most `N`. -/
lemma StarData.StarParams.extSet_card_le_N [DecidableEq T] {sd : StarData h lL lR T}
    {r ε : ℝ} (hp : sd.StarParams N r ε) : (sd.extSet.card : ℝ) ≤ N := by
  have h1 : sd.extSet.card ≤ sd.V.card + 2 := by
    unfold StarData.extSet
    calc (sd.V ∪ {sd.c, sd.d}).card ≤ sd.V.card + ({sd.c, sd.d} : Finset T).card :=
          card_union_le _ _
      _ ≤ sd.V.card + 2 := by
          have : ({sd.c, sd.d} : Finset T).card ≤ 2 :=
            (card_insert_le _ _).trans (by simp)
          omega
  exact_mod_cast (show sd.extSet.card ≤ N by have := hp.N_ge; omega)

/-- The full port-test count, including the exterior, is at most `N`. -/
lemma StarData.StarParams.probeL_total_le_N [DecidableEq T] {sd : StarData h lL lR T}
    {r ε : ℝ} (hp : sd.StarParams N r ε) : ((4 * (2 * h) + 2 + sd.probeL.card : ℕ) : ℝ) ≤ N := by
  have h1 : sd.extSet.card ≤ sd.V.card + 2 := by
    unfold StarData.extSet
    calc (sd.V ∪ {sd.c, sd.d}).card ≤ sd.V.card + ({sd.c, sd.d} : Finset T).card :=
          card_union_le _ _
      _ ≤ sd.V.card + 2 := by
          have : ({sd.c, sd.d} : Finset T).card ≤ 2 :=
            (card_insert_le _ _).trans (by simp)
          omega
  have h2 : sd.probeL.card ≤ sd.extSet.card + h := by
    unfold StarData.probeL
    calc (sd.extSet ∪ univ.image sd.u).card
        ≤ sd.extSet.card + (univ.image sd.u).card := card_union_le _ _
      _ ≤ sd.extSet.card + h := by
          have : (univ.image sd.u).card ≤ h := (card_image_le).trans (by simp)
          omega
  exact_mod_cast (show 4 * (2 * h) + 2 + sd.probeL.card ≤ N by have := hp.N_ge; omega)

/-- The small-rate hypothesis with the denominator cleared. -/
lemma StarData.StarParams.mul_N4_r_le {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (1000000 : ℝ) * (N : ℝ) ^ 4 * r ≤ 1 := by
  have hN : (100 : ℝ) ≤ N := hp.N_ge_100
  have hpos : (0 : ℝ) < (1000000 : ℝ) * (N : ℝ) ^ 4 := by positivity
  have h := mul_le_mul_of_nonneg_left hp.r_le hpos.le
  rwa [mul_inv_cancel₀ hpos.ne'] at h

/-- The common scale is at most one millionth. -/
lemma StarData.StarParams.r_le_inv_million {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : r ≤ (1000000 : ℝ)⁻¹ := by
  have hN : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
  have h1 := hp.mul_N4_r_le
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN
  have h2 : (1000000 : ℝ) * r ≤ 1 := by nlinarith only [h1, hN4, hp.r_pos]
  rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
  linarith only [h2]

private lemma StarData.StarParams.r_le_one {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : r ≤ 1 := by
  have := hp.r_le_inv_million; linarith only [this]

/-- The reading tolerance is at most the common rate scale. -/
lemma StarData.StarParams.eps_le_r {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : ε ≤ r := by
  have h1 : r ^ 10 ≤ r ^ 1 := pow_le_pow_of_le_one hp.r_pos.le hp.r_le_one (by norm_num)
  rw [pow_one] at h1
  exact hp.eps_le.trans h1

/-- The reading tolerance lies below one. -/
lemma StarData.StarParams.eps_le_one {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : ε ≤ 1 :=
  hp.eps_le_r.trans hp.r_le_one

/-- The tolerance obeys the same scaled bound as the common rate. -/
lemma StarData.StarParams.mul_N4_eps_le {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (1000000 : ℝ) * (N : ℝ) ^ 4 * ε ≤ 1 := by
  have hN : (0 : ℝ) ≤ (1000000 : ℝ) * (N : ℝ) ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hp.eps_le_r hN).trans hp.mul_N4_r_le

/-- The scaled tolerance does not exceed the minimum half-rate. -/
lemma StarData.StarParams.mul_N4_eps_le_r_sq {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (1000000 : ℝ) * (N : ℝ) ^ 4 * ε ≤ r ^ 2 := by
  have h1 : r ^ 10 = r ^ 2 * r ^ 8 := by ring
  have h2 : r ^ 8 ≤ r ^ 1 := pow_le_pow_of_le_one hp.r_pos.le hp.r_le_one (by norm_num)
  rw [pow_one] at h2
  have h3 : ε ≤ r ^ 2 * r := hp.eps_le.trans (h1 ▸ mul_le_mul_of_nonneg_left h2 (sq_nonneg r))
  have h4 := hp.mul_N4_r_le
  have hN : (0 : ℝ) ≤ (1000000 : ℝ) * (N : ℝ) ^ 4 := by positivity
  calc (1000000 : ℝ) * (N : ℝ) ^ 4 * ε
      ≤ (1000000 : ℝ) * (N : ℝ) ^ 4 * (r ^ 2 * r) := mul_le_mul_of_nonneg_left h3 hN
    _ = r ^ 2 * ((1000000 : ℝ) * (N : ℝ) ^ 4 * r) := by ring
    _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg r)
    _ = r ^ 2 := mul_one _

/-- Increasing the exponent can only decrease a power of the tolerance. -/
lemma StarData.StarParams.eps_pow_le {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) {a b : ℕ} (hab : b ≤ a) : ε ^ a ≤ ε ^ b :=
  pow_le_pow_of_le_one hp.eps_pos.le hp.eps_le_one hab

/-- Even the largest admissible half-rate is at most one eighth. -/
lemma StarData.StarParams.N_mul_r_le_eighth {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (N : ℝ) * r ≤ 1 / 8 := by
  have hN : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
  have h1 := hp.mul_N4_r_le
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN
  have h2 : (1000000 : ℝ) * ((N : ℝ) * r) ≤ (1000000 : ℝ) * (N : ℝ) ^ 4 * r := by
    have : (N : ℝ) * r ≤ (N : ℝ) ^ 3 * ((N : ℝ) * r) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith only [hN]) hp.r_pos.le) hN3
    nlinarith only [this]
  linarith only [h1, h2]

private lemma StarData.StarParams.N_sq_mul_r_le_quarter {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : (N : ℝ) ^ 2 * r ≤ 1 / 4 := by
  have hN := hp.N_ge_100
  have h1 := hp.mul_N4_r_le
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN]
  have h2 : (1000000 : ℝ) * ((N : ℝ) ^ 2 * r) ≤ (1000000 : ℝ) * (N : ℝ) ^ 4 * r := by
    have : (N : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * r) :=
      le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) hp.r_pos.le) hN2
    nlinarith only [this]
  linarith only [h1, h2]

/-- Both kinds of half-port satisfy the prescribed rate bounds. -/
lemma StarData.StarParams.halfRate_mem {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) (i : Fin (2 * h)) :
    sd.halfRate i ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) := by
  unfold StarData.halfRate
  split_ifs with hi
  · exact (hp.rates_mem ⟨i.val, hi⟩).1
  · exact (hp.rates_mem ⟨i.val - h, by omega⟩).2

/-- Every half-rate is at most one eighth. -/
lemma StarData.StarParams.halfRate_le_eighth {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) (i : Fin (2 * h)) : sd.halfRate i ≤ 1 / 8 :=
  (hp.halfRate_mem i).2.trans hp.N_mul_r_le_eighth

/-- The vector of nominal half-rates is a Bernoulli bias vector. -/
lemma StarData.StarParams.isBias_halfRate {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) : IsBias sd.halfRate := fun i =>
  ⟨(sq_nonneg r).trans (hp.halfRate_mem i).1,
    (hp.halfRate_le_eighth i).trans (by norm_num)⟩

/-- Any set of half-ports misses jointly with probability at least one half. -/
lemma StarData.StarParams.prod_one_sub_halfRate_ge_half {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) (S : Finset (Fin (2 * h))) :
    1 / 2 ≤ ∏ i ∈ S, (1 - sd.halfRate i) := by
  have h1 := prod_one_sub_ge_one_sub_sum S sd.halfRate
      (fun i _ => (hp.isBias_halfRate i).1) (fun i _ => (hp.isBias_halfRate i).2)
  have h2 : ∑ i ∈ S, sd.halfRate i ≤ (S.card : ℝ) * ((N : ℝ) * r) := by
    calc ∑ i ∈ S, sd.halfRate i ≤ ∑ _i ∈ S, ((N : ℝ) * r) :=
          sum_le_sum fun i _ => (hp.halfRate_mem i).2
      _ = (S.card : ℝ) * ((N : ℝ) * r) := by simp
  have hcard : (S.card : ℝ) ≤ N := by
    have hsc : S.card ≤ 2 * h := (card_le_univ S).trans (by simp)
    exact_mod_cast (show S.card ≤ N by have := hp.N_ge; omega)
  have h3 : (S.card : ℝ) * ((N : ℝ) * r) ≤ (N : ℝ) ^ 2 * r := by
    have hNr : 0 ≤ (N : ℝ) * r := mul_nonneg (Nat.cast_nonneg N) hp.r_pos.le
    calc (S.card : ℝ) * ((N : ℝ) * r) ≤ (N : ℝ) * ((N : ℝ) * r) :=
          mul_le_mul_of_nonneg_right hcard hNr
      _ = (N : ℝ) ^ 2 * r := by ring
  have h4 := hp.N_sq_mul_r_le_quarter
  linarith only [h1, h2, h3, h4]

/-- Lower bound on the probability that no selected root half opens. -/
private lemma StarData.StarParams.prod_one_sub_rateX_ge_half {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) (S : Finset (Fin h)) :
    1 / 2 ≤ ∏ j ∈ S, (1 - (sd.arm j).rateX) := by
  have hinj : Function.Injective sd.idxM := fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin (2 * h) => i.val) he)
  have hbound := hp.prod_one_sub_halfRate_ge_half (S.image sd.idxM)
  simpa only [Finset.prod_image hinj.injOn, StarData.halfRate_idxM] using hbound

/-- The tag-reading denominator is at least one half. -/
lemma StarData.StarParams.denom_ge_half {sd : StarData h lL lR T} {r ε : ℝ}
    (hp : sd.StarParams N r ε) (a : Fin lL) (b : Fin lR) :
    1 / 2 ≤ (∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
      (∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)) := by
  have hdisj : Disjoint (sd.setL a) (sd.setR b) :=
    Finset.disjoint_left.2 fun j hjL hjR => by
      have h1 := sd.setL_side a j hjL
      have h2 := sd.setR_side b j hjR
      rw [h1] at h2; exact Bool.false_ne_true h2
  rw [← prod_union hdisj]
  exact hp.prod_one_sub_rateX_ge_half (sd.setL a ∪ sd.setR b)

/-- Probability of a hit in the selected set of root halves. -/
lemma bernExp_exists_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (S : Finset ι) :
    bernExp p (fun ω => if ∃ e ∈ S, ω e = true then (1 : ℝ) else 0) =
      1 - ∏ e ∈ S, (1 - p e) := by
  rw [bernExp_ite_one, ← bernProb_forall_mem_false, ← bernProb_compl]
  congr 1
  ext ω
  simp

/-- Independent arm-selection factorization: muting left half-ports in `S` and evaluating any
function `F` of the pairwise products `(ωM j && ωH j)` that ignores coordinates in `S`. -/
lemma bernExp_armSel_eq {m : ℕ} (x y : Fin m → ℝ) (S : Finset (Fin m))
    (F : (Fin m → Bool) → ℝ)
    (hF : ∀ sel₁ sel₂ : Fin m → Bool, (∀ j ∉ S, sel₁ j = sel₂ j) → F sel₁ = F sel₂) :
    bernExp (Sum.elim x y) (fun ω =>
        if ∀ j ∈ S, ω (.inl j) = false then F (fun j => ω (.inl j) && ω (.inr j)) else 0) =
      (∏ j ∈ S, (1 - x j)) * bernExp (fun j => x j * y j) F := by
  classical
  let p := Sum.elim x y
  let active := fun ω : Fin m ⊕ Fin m → Bool => fun j => ω (.inl j) && ω (.inr j)
  let muted : Set (Fin m ⊕ Fin m → Bool) := {ω | ∀ j ∈ S, ω (.inl j) = false}
  let D : Set (Fin m ⊕ Fin m) := Sum.inl '' (S : Set (Fin m))
  have hm : DependsOn (muted.indicator (1 : (Fin m ⊕ Fin m → Bool) → ℝ)) D := by
    intro u v h
    have he : u ∈ muted ↔ v ∈ muted :=
      forall_congr' fun j => forall_congr' fun hj => by rw [h _ ⟨j, hj, rfl⟩]
    simp only [Set.indicator_apply, he, Pi.one_apply]
  have ha : DependsOn (fun ω => F (active ω)) Dᶜ := by
    intro u v h
    apply hF
    intro j hj
    have hl := h (.inl j) (by simp [D, hj])
    have hr := h (.inr j) (by simp [D])
    simp only [active, hl, hr]
  have hprob : bernProb p muted = ∏ j ∈ S, (1 - x j) := by
    let e : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
    exact (bernProb_comp_embedding e p {ω | ∀ j ∈ S, ω j = false}).trans
      (bernProb_forall_mem_false x S)
  let block := fun j : Fin m => ({Sum.inl j, Sum.inr j} : Set (Fin m ⊕ Fin m))
  have hd : Pairwise (Function.onFun Disjoint block) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun u => by cases u <;> simp [block] <;> grind
  have hblock : ∀ j, DependsOn (fun ω => active ω j) (block j) := by
    intro j u v h
    simp only [active, h (.inl j) (by simp [block]), h (.inr j) (by simp [block])]
  have rate (j : Fin m) : bernProb p {ω | active ω j = true} = x j * y j := by
    have hne : (Sum.inl j : Fin m ⊕ Fin m) ≠ Sum.inr j := by simp
    simpa [active, Finset.prod_pair hne, p] using
      bernProb_forall_mem p ({Sum.inl j, Sum.inr j} : Finset (Fin m ⊕ Fin m))
  refine Eq.trans ?_ ((bernExp_mul_of_dependsOn p disjoint_compl_right hm ha).trans ?_)
  · exact bernExp_congr p fun ω => by simp [active, muted, Set.indicator_apply, ite_mul]
  · rw [← bernProb_def, hprob, bernExp_comp_of_dependsOn p active hd hblock F,
      funext rate]

end Percolation.SiteStars
