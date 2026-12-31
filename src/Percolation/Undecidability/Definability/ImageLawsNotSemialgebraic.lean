/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.BitCount
public import PosetLaws.Undecidability.CombLaw.Coefficients
public import PosetLaws.Undecidability.CombLaw.Realization
public import PosetLaws.Undecidability.CubeLaws
public import PosetLaws.Undecidability.IntegerTest
public import Tarski.RealAlgebraicGeometry.Semialgebraic.FiniteType

/-!
# Image laws without a polynomial description

Let `F(P)` be the set of the laws of increasing maps of independent bits into a finite poset `P`,
and `F_m(P)` the set of the laws of maps of `m` bits.

* `isSemialgebraicSet_finiteImageLawsDim`: every `F_m(P)` is semialgebraic. So if `F(P)` is not
  semialgebraic, then no number of bits is enough for all laws in `F(P)`
  (`finiteImageLawsDim_ne_of_not_isSemialgebraicSet`).
* `not_isSemialgebraicSet_finiteImageLaws`, `not_isSemialgebraicSet_closure_finiteImageLaws`: for
  `m ≥ 12` neither `F({0,1}^m)` nor its closure is semialgebraic, even with real parameters. More
  generally, no set between the two is (`not_isSemialgebraicSet_of_finiteImageLaws_subset`).

The proof uses the family `w₁₂(s, t)` of laws on `{0,1}¹²` (`PosetLaws.Undecidability.w12`). For
`s = 1/n` with `n ≥ 7` they are image laws, and if `w₁₂(s, t)` is a limit of image laws for
arbitrarily small `t > 0`, then `1/s` is an integer (`PosetLaws.Undecidability.integer_test`).
So the numbers `s ∈ (0, 1/6)` for which this happens are `1/7, 1/8, 1/9, …`
(`frequently_w12_mem_iff`). This set would be semialgebraic by Tarski–Seidenberg, but it is infinite
and countable. A larger cube is reduced to the cube with `12` coordinates by the increasing maps
that add zeros and that forget coordinates.

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open BernoulliCube Filter PosetLaws.Laws PosetLaws.Undecidability MvPolynomial Set Topology
open PosetLaws

namespace Percolation

/-! ### A given number of bits -/

section Dim

variable {P : Type*} [PartialOrder P] [MeasurableSpace P] [Finite P]

/-- The laws of one map of `m` independent bits form a semialgebraic set. -/
theorem isSemialgebraicSet_image_readingLaw {R : Type*} [CommRing R] [Algebra R ℝ]
    {P : Type*} [Finite P] [DecidableEq P] {m : ℕ} (f : (Fin m → Bool) → P) :
    IsSemialgebraicSet R ((fun p => readingLaw p f) '' {p : Fin m → ℝ | IsBias p}) := by
  -- the cube of the biases
  have hB : IsSemialgebraicSet R {p : Fin m → ℝ | IsBias p} := by
    have h (i : Fin m) : IsSemialgebraicSet R {p : Fin m → ℝ | 0 ≤ p i ∧ p i ≤ 1} := by
      have h := (isSemialgebraicSet_setOf_aeval_le (0 : MvPolynomial (Fin m) R) (X i)).inter
        (isSemialgebraicSet_setOf_aeval_le (X i : MvPolynomial (Fin m) R) 1)
      simp only [map_zero, map_one, aeval_X] at h
      exact h
    simpa only [IsBias, Set.ofPred_forall] using IsSemialgebraicSet.iInter h
  -- the masses are polynomials in the biases
  let Q (v : P) : MvPolynomial (Fin m) R :=
    ∑ x : Fin m → Bool with f x = v, ∏ i, if x i then X i else 1 - X i
  have hQ (p : Fin m → ℝ) : readingLaw p f = fun v => aeval p (Q v) := funext fun v => by
    rw [readingLaw, bernExp_ite, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bernWeight, map_prod]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  simp only [hQ]
  exact hB.image_aeval Q

/-- **Tame laws**: the laws of increasing maps of `m` independent bits into a finite poset form a
semialgebraic set. -/
theorem isSemialgebraicSet_finiteImageLawsDim {R : Type*} [CommRing R] [Algebra R ℝ] (m : ℕ) :
    IsSemialgebraicSet R (finiteImageLawsDim P m) := by
  classical
  have h : finiteImageLawsDim P m = ⋃ f : {f : (Fin m → Bool) → P // Monotone f},
      (fun p => readingLaw p f.val) '' {p : Fin m → ℝ | IsBias p} := by
    ext ν
    simp only [mem_finiteImageLawsDim_iff_readingLaw, mem_iUnion, Subtype.exists, mem_image,
      mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨p, f, hp, hf, hν⟩ => ⟨f, hf, p, hp, hν.symm⟩,
      fun ⟨f, hf, p, hp, hν⟩ => ⟨p, f, hp, hf, hν.symm⟩⟩
  rw [h]
  exact IsSemialgebraicSet.iUnion fun f => isSemialgebraicSet_image_readingLaw f.val

/-- If the set of all image laws on a finite poset is not semialgebraic, then no number of bits is
enough for all of them. -/
theorem finiteImageLawsDim_ne_of_not_isSemialgebraicSet {R : Type*} [CommRing R] [Algebra R ℝ]
    (h : ¬IsSemialgebraicSet R (finiteImageLaws P)) (m : ℕ) :
    finiteImageLawsDim P m ≠ finiteImageLaws P := fun he =>
  h (he ▸ isSemialgebraicSet_finiteImageLawsDim m)

end Dim

/-! ### Twelve bits -/

section Twelve

variable {V : Set (Cube 12 → ℝ)}

/-- **The whole numbers hidden in the image laws**: for a set `V` between the image laws on the cube
with twelve coordinates and their limits, the numbers `s ∈ (0, 1/6)` with `w₁₂(s, t) ∈ V` for
arbitrarily small `t > 0` are `1/7, 1/8, 1/9, …`. -/
theorem frequently_w12_mem_iff (h₁ : finiteImageLaws (Cube 12) ⊆ V)
    (h₂ : V ⊆ closure (finiteImageLaws (Cube 12))) (s : ℝ) :
    (0 < s ∧ s < 1 / 6 ∧ ∃ᶠ t in 𝓝[>] (0 : ℝ), w12 s t ∈ V) ↔ ∃ n : ℕ, 7 ≤ n ∧ s = 1 / n := by
  constructor
  · rintro ⟨hs, hs6, h⟩
    obtain ⟨t₀, ht₀, C, hC⟩ := integer_test
    -- the distance of `1 / s` to the integers is at most a bound that tends to `0`
    have hlim : Tendsto (fun t : ℝ => C * t ^ ((1 : ℝ) / 16) / s ^ 7) (𝓝[>] 0) (𝓝 0) := by
      have h₀ := ((Real.continuousAt_rpow_const 0 ((1 : ℝ) / 16)
        (.inr (by norm_num))).tendsto.const_mul C).div_const (s ^ 7)
      rw [Real.zero_rpow (by norm_num), mul_zero, zero_div] at h₀
      exact h₀.mono_left nhdsWithin_le_nhds
    have hmem : 1 / s ∈ (range ((↑) : ℤ → ℝ)) := by
      rw [← Int.isClosedEmbedding_coe_real.isClosed_range.closure_eq]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have ht₀' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 t₀ := Ioo_mem_nhdsGT ht₀
      obtain ⟨t, hV, ht, hlt⟩ :=
        (h.and_eventually (ht₀'.and (hlim.eventually_lt_const hε))).exists
      obtain ⟨N, hN⟩ := hC s t hs hs6 ht.1 ht.2.le _ (h₂ hV) (by simp [ht.1.le])
      exact ⟨N, ⟨N, rfl⟩, hN.trans_lt hlt⟩
    obtain ⟨N, hN⟩ := hmem
    have h6 : (6 : ℝ) < N := by rwa [hN, lt_one_div (by norm_num) hs]
    have h6' : 6 < N := by exact_mod_cast h6
    lift N to ℕ using by omega
    refine ⟨N, by omega, ?_⟩
    rw [Int.cast_natCast] at hN
    rw [hN, one_div_one_div]
  · rintro ⟨n, hn, rfl⟩
    have hn0 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith), ?_⟩
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact h₁ (w12_mem_finiteImageLaws hn ht.1 ht.2.le)

/-- If `V` is semialgebraic, then so is the set of the pairs `(s, t)` with `0 < s < 1/6`, `0 < t`
and `w₁₂(s, t) ∈ V`. -/
theorem isSemialgebraicSet_setOf_w12_mem (hV : IsSemialgebraicSet ℝ V) :
    IsSemialgebraicSet ℝ {w : Fin 1 ⊕ Unit → ℝ | 0 < w (.inl 0) ∧ w (.inl 0) < 1 / 6 ∧
      0 < w (.inr ()) ∧ w12 (w (.inl 0)) (w (.inr ())) ∈ V} := by
  -- the vectors `(s, t, ν)` with `ν ∈ V` and `720 D₀(s, t)³ ν = 720 D₀(s, t)³ w₁₂(s, t)`
  let S : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Cube 12) ℝ := X (.inl (.inl 0))
  let T : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Cube 12) ℝ := X (.inl (.inr ()))
  let L (y : Cube 12) : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Cube 12) ℝ :=
    C 720 * (1 + T + C (1 / 2) * (1 - S) * T ^ 2 + T ^ 3) ^ 3 * X (.inr y)
  let R (y : Cube 12) : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Cube 12) ℝ :=
    ∑ a ∈ Finset.range 6, ∑ j ∈ Finset.range 10, C (combCoeff y a j : ℝ) * S ^ a * T ^ j
  have hrow (y : Cube 12) := isSemialgebraicSet_setOf_aeval_eq (L y) (R y)
  have hV' := hV.preimage_aeval fun y =>
    (X (Sum.inr y) : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Cube 12) ℝ)
  have h₁ := isSemialgebraicSet_setOf_aeval_lt (R := ℝ) (0 : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
    (X (.inl 0))
  have h₂ := isSemialgebraicSet_setOf_aeval_lt (R := ℝ) (X (.inl 0) : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
    (C (1 / 6))
  have h₃ := isSemialgebraicSet_setOf_aeval_lt (R := ℝ) (0 : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
    (X (.inr ()))
  convert h₁.inter (h₂.inter (h₃.inter
    (hV'.inter (IsSemialgebraicSet.iInter hrow)).setOf_exists_sumElim)) using 1
  ext w
  simp only [mem_inter_iff, mem_ofPred_eq, map_zero, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine and_congr_right fun hs => and_congr_right fun hs6 => and_congr_right fun ht => ?_
  have hD := countNorm_pos (by linarith : w (.inl 0) ≤ 1) ht.le
  have key (ν : Cube 12 → ℝ) (y : Cube 12) :
      720 * countNorm (w (.inl 0)) (w (.inr ())) ^ 3 * ν y = ∑ a ∈ Finset.range 6,
        ∑ j ∈ Finset.range 10, (combCoeff y a j : ℝ) * w (.inl 0) ^ a * w (.inr ()) ^ j ↔
      ν y = w12 (w (.inl 0)) (w (.inr ())) y := by
    rw [← w12_eq_combCoeff (by linarith) hD.ne']
    exact mul_right_inj' (by positivity)
  simp only [mem_iInter, mem_preimage, mem_ofPred_eq, map_mul, map_add, map_sub, map_pow, map_sum,
    aeval_C, aeval_X, map_one, Algebra.algebraMap_self, RingHom.id_apply, L, R, S, T, Sum.elim_inl,
    Sum.elim_inr]
  have hN : 1 + w (.inr ()) + 1 / 2 * (1 - w (.inl 0)) * w (.inr ()) ^ 2 + w (.inr ()) ^ 3 =
      countNorm (w (.inl 0)) (w (.inr ())) := by rw [countNorm]; ring
  simp only [hN, key, ← funext_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, h⟩ => h ▸ hy⟩

/-- No set between the image laws on the cube with twelve coordinates and their limits is
semialgebraic. -/
theorem not_isSemialgebraicSet_twelve (h₁ : finiteImageLaws (Cube 12) ⊆ V)
    (h₂ : V ⊆ closure (finiteImageLaws (Cube 12))) : ¬IsSemialgebraicSet ℝ V := by
  intro hV
  -- the numbers `1/7, 1/8, 1/9, …` would form a semialgebraic set
  have hS : IsSemialgebraicSet ℝ {x : Fin 1 → ℝ | ∃ n : ℕ, 7 ≤ n ∧ x 0 = 1 / n} := by
    convert (isSemialgebraicSet_setOf_w12_mem hV).setOf_frequently_nhdsGT_zero using 1
    ext x
    rw [mem_ofPred_eq, ← frequently_w12_mem_iff h₁ h₂]
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, frequently_and_distrib_left]
    refine and_congr_right fun _ => and_congr_right fun _ => frequently_congr ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (and_iff_right ht).symm
  have hc : {x : Fin 1 → ℝ | ∃ n : ℕ, 7 ≤ n ∧ x 0 = 1 / n}.Countable :=
    (countable_range fun (n : ℕ) (_ : Fin 1) => 1 / (n : ℝ)).mono (by
      rintro x ⟨n, -, hn⟩
      exact ⟨n, funext (Fin.forall_fin_one.2 hn.symm)⟩)
  have hinf : {x : Fin 1 → ℝ | ∃ n : ℕ, 7 ≤ n ∧ x 0 = 1 / n}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun (n : ℕ) (_ : Fin 1) => 1 / ((n + 7 : ℕ) : ℝ))
      (fun a b h => by simpa using congrFun h 0) fun n => ⟨n + 7, by omega, rfl⟩
  exact hinf (hS.finite_of_countable hc)

end Twelve

/-! ### Larger cubes -/

/-- **Regions that are not semialgebraic**: for `m ≥ 12` no set between the laws of increasing maps
of independent bits into the cube `{0,1}^m` and their limits is semialgebraic, even with real
parameters. -/
theorem not_isSemialgebraicSet_of_finiteImageLaws_subset {m : ℕ} (hm : 12 ≤ m)
    {V : Set (Cube m → ℝ)} (h₁ : finiteImageLaws (Cube m) ⊆ V)
    (h₂ : V ⊆ closure (finiteImageLaws (Cube m))) : ¬IsSemialgebraicSet ℝ V := by
  intro hV
  -- the laws on the cube with twelve coordinates that lie in `V` after adding zeros
  refine not_isSemialgebraicSet_twelve (V := pushMass Cube.pad ⁻¹' V)
    (fun ν hν => h₁ (pushMass_mem_finiteImageLaws Cube.monotone_pad hν)) (fun ν hν => ?_) ?_
  · have h := pushMass_mem_closure (Cube.monotone_proj hm) (h₂ hν)
    rwa [pushMass_pushMass, Cube.proj_comp_pad, pushMass_id] at h
  · convert hV.preimage_aeval fun y : Cube m =>
      (∑ v : Cube 12 with Cube.pad v = y, X v : MvPolynomial (Cube 12) ℝ) using 2
    funext ν y
    simp [pushMass]

/-- For `m ≥ 12` the set of the laws of increasing maps of independent bits into `{0,1}^m` is not
semialgebraic. -/
theorem not_isSemialgebraicSet_finiteImageLaws {m : ℕ} (hm : 12 ≤ m) :
    ¬IsSemialgebraicSet ℝ (finiteImageLaws (Cube m)) :=
  not_isSemialgebraicSet_of_finiteImageLaws_subset hm subset_rfl subset_closure

/-- For `m ≥ 12` the set of the limits of laws of increasing maps of independent bits into
`{0,1}^m` is not semialgebraic. -/
theorem not_isSemialgebraicSet_closure_finiteImageLaws {m : ℕ} (hm : 12 ≤ m) :
    ¬IsSemialgebraicSet ℝ (closure (finiteImageLaws (Cube m))) :=
  not_isSemialgebraicSet_of_finiteImageLaws_subset hm subset_closure subset_rfl

end Percolation
