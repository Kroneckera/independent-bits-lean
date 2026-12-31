/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenBits
public import PosetLaws.ManyBits.LimitTable
public import PosetLaws.ManyBits.Ties

/-!
# No bound for the number of bits

* `exists_forall_nameLaw_mem_iff`: for small `p > 0` the law of `n` names with the bias `p`
  (`nameLaw n p`, a law on the cube with twelve coordinates) is the law of an increasing map of `N`
  independent bits if and only if `N ≥ 3 n`.
* `finiteImageLawsDim_cube_ne`: hence for every `N` some law of an increasing map of independent
  bits into the cube with twelve coordinates is not the law of an increasing map of `N` independent
  bits (`exists_mem_finiteImageLaws_notMem_dim`).

The proof: suppose that `N` bits are enough for arbitrarily small `p`. Then there is a production
(`Production`), and in the limit it contains a comparison table (`Production.table`). Ties are rigid
(`ComparisonTable.card_quotient`), so every type has `n` symbols of which no two are equivalent.
Each symbol has a one at a *rare* bit, a bit of the block whose bias tends to zero
(`Production.exists_rare_bit`), since the ones of the symbol alone make the type present. Two
symbols that share a rare one are equivalent (`Production.equiv_of_rare_bit`): otherwise both
symbols together would be too probable for a report with two signs. So the block of every type has
at least `n` bits (`Production.le_card_block`), and the three blocks are disjoint.

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open BernoulliCube Filter Finset Function PosetLaws.Laws PosetLaws.Undecidability Topology

namespace PosetLaws.ManyBits

/-! ### Rare bits -/

namespace Production

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Production n ι)

/-- **Every symbol has a one at a rare bit** of its block: a bit whose bias tends to zero. Otherwise
the ones of the symbol, which make the type present, would have a probability that does not tend to
zero. -/
theorem exists_rare_bit {i : Fin 3} (a : X.Symbol i) :
    ∃ e ∈ X.block i, a.val e = true ∧ Tendsto (fun p => X.bias p e) X.small (𝓝 0) := by
  have hr (e : ι) : ∃ r ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun p => X.bias p e) X.small (𝓝 r) :=
    X.exists_tendsto (X.fullSupport.mono fun p hq => hq.isBias e)
  choose r hr01 hr using hr
  by_contra! h
  have hpos : 0 < ∏ e with a.val e = true, r e := by
    refine prod_pos fun e he => (hr01 e).1.lt_of_ne' fun h0 => ?_
    have he : a.val e = true := (mem_filter.1 he).2
    refine h e ?_ he (h0 ▸ hr e)
    by_contra hb
    have := congrFun a.part_eq e
    simp [part, hb, he] at this
  have hlim : Tendsto (fun p => bernProb (X.bias p) (X.presentSet i)) X.small (𝓝 0) := by
    have h₀ : Tendsto (fun p : ℝ => p) X.small (𝓝 0) := X.small_le.trans nhdsWithin_le_nhds
    refine Tendsto.congr' ?_ (by simpa using (X.tendsto_presentSet i).mul h₀)
    filter_upwards [X.eventually_mem_Ioo] with p hp
    exact div_mul_cancel₀ _ hp.1.ne'
  refine hpos.not_ge (le_of_tendsto_of_tendsto (tendsto_finsetProd _ fun e _ => hr e) hlim ?_)
  filter_upwards [X.fullSupport] with p hq
  rw [← bernProb_Ici]
  exact bernProb_mono hq.isBias fun y hy => X.isUpperSet_presentSet i hy a.mem_presentSet

variable [NeZero n]

/-- **Two symbols that share a rare one are equivalent.** -/
theorem equiv_of_rare_bit {i : Fin 3} {a b : X.Symbol i} {e : ι} (ha : a.val e = true)
    (hb : b.val e = true) (he : Tendsto (fun p => X.bias p e) X.small (𝓝 0)) :
    X.table.symbolSetoid i a b := by
  intro j hj c
  by_contra hσ
  -- the two symbols and `c` together show two signs
  have hlim := ((X.tendsto_mass i a).mul (X.tendsto_mass i b)).mul (X.tendsto_mass j c)
  have hlim' := he.mul_const ((3 * n).choose 3 : ℝ)
  rw [zero_mul] at hlim'
  refine (mul_pos (mul_pos a.property b.property) c.property).not_ge
    (le_of_tendsto_of_tendsto hlim hlim' ?_)
  filter_upwards [X.eventually_bernProb_shows_le (i := i) (j := j) hσ, X.fullSupport,
    X.eventually_mem_Ioo] with p hp hq h0
  have hnn (E : Set (ι → Bool)) : 0 ≤ bernProb (X.bias p) E := bernProb_nonneg hq.isBias E
  rw [div_mul_div_comm, div_mul_div_comm, div_le_iff₀ (by have := h0.1; positivity)]
  calc bernProb (X.bias p) (X.atom i a) * bernProb (X.bias p) (X.atom i b) *
        bernProb (X.bias p) (X.atom j c)
      ≤ bernProb (X.bias p) (Set.Ici ↑a) * bernProb (X.bias p) (Set.Ici ↑b) *
          bernProb (X.bias p) (Set.Ici ↑c) := by
        have h {i : Fin 3} (z : ι → Bool) := bernProb_mono hq.isBias (X.atom_subset_Ici i z)
        exact mul_le_mul (mul_le_mul (h _) (h _) (hnn _) (hnn _)) (h _) (hnn _)
          (mul_nonneg (hnn _) (hnn _))
    _ ≤ X.bias p e * bernProb (X.bias p) (Set.Ici (a.val ⊔ b.val)) *
          bernProb (X.bias p) (Set.Ici ↑c) :=
        mul_le_mul_of_nonneg_right (bernProb_Ici_mul_bernProb_Ici_le hq.isBias ha hb) (hnn _)
    _ ≤ X.bias p e * bernProb (X.bias p) (Set.Ici (a.val ⊔ b.val) ∩ Set.Ici ↑c) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bernProb_mul_le_bernProb_inter hq.isBias
          (IsUpperSet.Ici _) (IsUpperSet.Ici _)) (hq e).1.le
    _ ≤ X.bias p e * bernProb (X.bias p) {y | Shows (X.map y) i j (X.table.sign i j a c) ∧
          Shows (X.map y) i j (X.table.sign i j b c)} := by
        refine mul_le_mul_of_nonneg_left (bernProb_mono hq.isBias fun y hy => ?_) (hq e).1.le
        exact ⟨X.shows_sign_of_le (le_sup_left.trans hy.1) hy.2,
          X.shows_sign_of_le (le_sup_right.trans hy.1) hy.2⟩
    _ ≤ X.bias p e * ((3 * n).choose 3 * p ^ 3) := mul_le_mul_of_nonneg_left hp (hq e).1.le
    _ = X.bias p e * (3 * n).choose 3 * (p * p * p) := by ring

/-- The block of every type has at least `n` bits. -/
theorem le_card_block (i : Fin 3) : n ≤ #(X.block i) := by
  have hcard := ComparisonTable.card_quotient X.patternProb_table
    (fun _ _ _ h => X.twoChoiceProb_table_le h) i
  choose e he hae hrare using fun a : X.Symbol i => X.exists_rare_bit a
  have hinj : Injective fun q : Quotient (X.table.symbolSetoid i) =>
      (⟨e q.out, he q.out⟩ : X.block i) := fun q q' h => by
    have h : e q.out = e q'.out := congrArg Subtype.val h
    rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound (X.equiv_of_rare_bit (hae _) (h ▸ hae _) (hrare _))
  calc n = Nat.card (Quotient (X.table.symbolSetoid i)) := hcard.symm
    _ ≤ Nat.card (X.block i) := Nat.card_le_card_of_injective _ hinj
    _ = #(X.block i) := Nat.card_eq_finsetCard _

include X in
/-- A production of the laws of `n` names needs at least `3 n` bits. -/
theorem three_mul_le_card : 3 * n ≤ Fintype.card ι := by
  calc 3 * n = ∑ _i : Fin 3, n := by simp
    _ ≤ ∑ i, #(X.block i) := sum_le_sum fun i _ => X.le_card_block i
    _ = #(univ.biUnion X.block) := (card_biUnion fun i _ j _ hij => X.disjoint_block hij).symm
    _ ≤ Fintype.card ι := card_le_univ _

end Production

/-! ### The number of bits -/

/-- **The number of bits is `3 n`.** For all small `p > 0` the law of `n` names with the bias `p` is
the law of an increasing map of `N` independent bits if and only if `N ≥ 3 n`. -/
theorem exists_forall_nameLaw_mem_iff (n : ℕ) : ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ → ∀ N,
    nameLaw n p ∈ finiteImageLawsDim (Cube 12) N ↔ 3 * n ≤ N := by
  have h : ∀ᶠ p in 𝓝[>] (0 : ℝ), nameLaw n p ∈ finiteImageLawsDim (Cube 12) (3 * n) ∧
      ∀ N < 3 * n, nameLaw n p ∉ finiteImageLawsDim (Cube 12) N := by
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
      exact nameLaw_mem_finiteImageLawsDim n ⟨hp.1.le, hp.2.le⟩
    · refine (Set.finite_lt_nat (3 * n)).eventually_all.2 fun N hN => ?_
      by_contra h
      have : NeZero n := ⟨by rintro rfl; simp at hN⟩
      obtain ⟨X⟩ := exists_production (not_eventually.1 h |>.mono fun p hp => not_not.1 hp)
      exact (X.three_mul_le_card.trans_eq (Fintype.card_fin N)).not_gt hN
  obtain ⟨p₀, hp₀, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  refine ⟨p₀, hp₀, fun p hp hpp N => ⟨fun hN => ?_, fun hN => ?_⟩⟩
  · by_contra! hlt
    exact (h ⟨hp, hpp⟩).2 N hlt hN
  · exact finiteImageLawsDim_mono _ hN (h ⟨hp, hpp⟩).1

/-- **No bound for the number of bits**: for every `N` there is an increasing map of independent
bits into the cube with twelve coordinates whose law is not the law of an increasing map of `N`
independent bits. -/
theorem exists_mem_finiteImageLaws_notMem_dim (N : ℕ) :
    ∃ ν ∈ finiteImageLaws (Cube 12), ν ∉ finiteImageLawsDim (Cube 12) N := by
  obtain ⟨p₀, hp₀, h⟩ := exists_forall_nameLaw_mem_iff (N + 1)
  refine ⟨nameLaw (N + 1) p₀, ?_, fun hN => ?_⟩
  · rw [finiteImageLaws_eq_iUnion]
    exact Set.mem_iUnion.2 ⟨_, (h p₀ hp₀ le_rfl _).2 le_rfl⟩
  have := (h p₀ hp₀ le_rfl N).1 hN
  omega

/-- For no `N` do `N` bits give all laws of increasing maps of independent bits into the cube with
twelve coordinates. -/
theorem finiteImageLawsDim_cube_ne (N : ℕ) :
    finiteImageLawsDim (Cube 12) N ≠ finiteImageLaws (Cube 12) := fun h => by
  obtain ⟨ν, hν, hν'⟩ := exists_mem_finiteImageLaws_notMem_dim N
  exact hν' (h ▸ hν)

end PosetLaws.ManyBits
