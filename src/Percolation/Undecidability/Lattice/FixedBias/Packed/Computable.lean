/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Defs

/-!
# Complexity of the station polynomial

Bound the number of labels and the degree independently of the input coefficients.
The polynomial and the degree bound are primitive recursive in the finite data.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.Packed

/-- **Degree bound of `packedPoly`**: independent of the coefficients of `P`. -/
theorem degree_packedPoly_le (param : PackedParam) (d r b g : ℕ) {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) :
    (packedPoly param d r b g P).degree ≤ packedDegree param d r b g := by
  have hscale : (scaleTest param d r b P).degree ≤
      (sForm r).degree + 2 * (markProdA d r b).degree := by
    unfold scaleTest
    refine (RatForm.degree_div_le _ _).trans ?_
    have hmul := RatForm.degree_mul_le
      (.const ((param.prec * (1 + P.coeffSum) ^ 16 : ℕ) : ℚ)) (sForm r)
    simp only [RatForm.degree_const, zero_add] at hmul
    omega
  have harith : (arithTest d r b g P).degree ≤
      (g + 1) * ((List.range b).map fun s => (slotVal d r s).degree).sum := by
    unfold arithTest
    refine (RatForm.degree_mul_le (.const 2) _).trans ?_
    simpa only [RatForm.degree_const, zero_add] using
      PolyList.degree_comp_le (q := slotVal d r) hP hg
  refine (degree_testPoly_le _).trans (Nat.mul_le_mul_left 2 ?_)
  simp only [packedTests, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  omega

/-- **Label bound of `packedPoly`**: uses only pairs `i < j < labelCount d r b`. -/
theorem usesLabels_packedPoly (param : PackedParam) {d r b g : ℕ} (hr : 2 ≤ r)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) :
    UsesLabels (labelCount d r b) (packedPoly param d r b g P) := by
  set N := labelCount d r b
  have h0 : 0 < N := by unfold N labelCount markStart; omega
  have hy : ∀ i < r, yLabel i < N := fun i hi => by
    unfold N labelCount markStart yLabel; omega
  have hz : ∀ i < r, zLabel r i < N := fun i hi => by
    unfold N labelCount markStart zLabel; omega
  have hzStar : r = 3 → zStarLabel r < N := fun h3 => by
    unfold N labelCount markStart zStarLabel; subst h3; simp only [↓reduceIte]; omega
  have hj : jLabel r < N := by
    unfold jLabel; split_ifs with h3
    · exact hzStar h3
    · exact hz 1 (by omega)
  have hbp : r < d → bPosLabel r < N := fun hrd => by
    unfold N labelCount markStart bPosLabel; split_ifs <;> omega
  have hbm : r < d → bNegLabel r < N := fun hrd => by
    unfold N labelCount markStart bNegLabel bPosLabel; split_ifs <;> omega
  have hmk : ∀ k < numMarks r b, markLabel d r k < N := fun k hk => by
    unfold N labelCount markLabel; omega
  have hdiv_lt := div_lt_numMarks (b := b) (by omega : 0 < r)
  have ha : ∀ i < r, (aForm i).UsesOnly (labelPairs N) := fun i hi =>
    usesOnly_pairVar h0 (hy i hi)
  have hq : ∀ i < r, ∀ X < N, (qForm r i X).UsesOnly (labelPairs N) := fun i hi X hX =>
    RatForm.usesOnly_one.sub ((usesOnly_pairVar hX (hz i hi)).div
      (usesOnly_pairVar hX (hy (basePerm r i) (basePerm_lt hr hi))))
  have hqStar : r = 3 → ∀ X < N, (qStarForm r X).UsesOnly (labelPairs N) := fun h3 X hX =>
    RatForm.usesOnly_one.sub ((usesOnly_pairVar hX (hzStar h3)).div
      (usesOnly_pairVar hX (hy 0 (by omega))))
  have hzf : ∀ i < r, ∀ X < N, (zForm r i X).UsesOnly (labelPairs N) := fun i hi X hX =>
    (RatForm.usesOnly_const _).mul (RatForm.usesOnly_one.sub ((hq i hi X hX).div (hq i hi 0 h0)))
  have hs : (sForm r).UsesOnly (labelPairs N) :=
    (((usesOnly_pairVar (hy 0 (by omega)) (hy 1 (by omega))).mul
      (usesOnly_pairVar hj (hz 0 (by omega)))).div
      ((usesOnly_pairVar (hy 0 (by omega)) (hz 0 (by omega))).mul
        (usesOnly_pairVar hj (hy 1 (by omega))))).sub RatForm.usesOnly_one
  have hw : ∀ i < r, ∀ j < r, (wForm r i j).UsesOnly (labelPairs N) := fun i hi j hj' =>
    (usesOnly_pairVar (hz i hi) (hy j hj')).div
      (usesOnly_pairVar (hy (basePerm r i) (basePerm_lt hr hi)) (hy j hj'))
  have hwStar : r = 3 → ∀ j < r, (wStarForm r j).UsesOnly (labelPairs N) := fun h3 j hj' =>
    (usesOnly_pairVar (hzStar h3) (hy j hj')).div (usesOnly_pairVar (hy 0 (by omega)) (hy j hj'))
  refine usesLabels_testPoly ?_
  intro u hu
  simp only [packedTests, staticTests, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with (((hu1 | hu2) | hu3) | hu4) | (rfl | rfl)
  · -- Unit and scale tests
    simp only [group1Tests, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hu1
    rcases hu1 with ⟨i, hi, rfl | rfl | rfl⟩ | hextra
    · exact (RatForm.usesOnly_const _).mul
        ((usesOnly_pairVar (hy (basePerm r i) (basePerm_lt hr hi)) (hz i hi)).sub
          (RatForm.usesOnly_const _))
    · exact (RatForm.usesOnly_const _).mul (hq i hi 0 h0)
    · exact (RatForm.usesOnly_const _).mul (((hq i hi 0 h0).div hs).sub (RatForm.usesOnly_const _))
    · split_ifs at hextra with h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hextra
        rcases hextra with rfl | rfl | rfl
        · exact (RatForm.usesOnly_const _).mul
            ((usesOnly_pairVar (hy 0 (by omega)) (hzStar h3)).sub (RatForm.usesOnly_const _))
        · exact (RatForm.usesOnly_const _).mul (hqStar h3 0 h0)
        · exact (RatForm.usesOnly_const _).mul
            (((hqStar h3 0 h0).div hs).sub (RatForm.usesOnly_const _))
      · simp at hextra
  · -- Cross responses
    simp only [group2Tests, List.mem_append, List.mem_flatMap, List.mem_range] at hu2
    rcases hu2 with ((⟨i, hi, hmem⟩ | ⟨i, hi, j, hj', hmem⟩) | ⟨i, hi, j, hj', hmem⟩) | hextra
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact (RatForm.usesOnly_const _).mul (ha i hi)
      · exact (RatForm.usesOnly_const _).mul (((ha i hi).div (ha 0 (by omega))).sub
          RatForm.usesOnly_one)
    · split_ifs at hmem with hij
      · simp at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact (RatForm.usesOnly_const _).mul
          ((usesOnly_pairVar (hy i hi) (hy j hj')).div (ha 0 (by omega)))
    · split_ifs at hmem with h1 h2
      · simp at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact (RatForm.usesOnly_const _).mul ((hw i hi j hj').sub (RatForm.usesOnly_const _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact (RatForm.usesOnly_const _).mul ((hw i hi j hj').sub RatForm.usesOnly_one)
        · exact ((hw i hi j hj').sub RatForm.usesOnly_one).div ((RatForm.usesOnly_const _).mul hs)
    · split_ifs at hextra with h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hextra
        rcases hextra with rfl | rfl | rfl
        · exact (RatForm.usesOnly_const _).mul
            ((hwStar h3 1 (by omega)).sub (RatForm.usesOnly_const _))
        · exact (RatForm.usesOnly_const _).mul ((hwStar h3 2 (by omega)).sub RatForm.usesOnly_one)
        · exact ((hwStar h3 2 (by omega)).sub RatForm.usesOnly_one).div
            ((RatForm.usesOnly_const _).mul hs)
      · simp at hextra
  · -- Box tests
    unfold group3Tests boxTests at hu3
    split_ifs at hu3 with hrd
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hu3
      have hbp' := hbp hrd; have hbm' := hbm hrd
      rcases hu3 with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨i, hi, rfl⟩
      · exact ((usesOnly_pairVar (hy 0 (by omega)) (hy 1 (by omega))).pow _).div
          ((ha 0 (by omega)).pow _)
      · exact ((ha 0 (by omega)).pow _).div
          ((usesOnly_pairVar (hy 0 (by omega)) (hy 1 (by omega))).pow _)
      · exact (RatForm.usesOnly_const _).mul
          ((usesOnly_pairVar h0 hbp').sub (RatForm.usesOnly_const _))
      · exact (RatForm.usesOnly_const _).mul
          ((usesOnly_pairVar h0 hbm').sub (RatForm.usesOnly_const _))
      · exact (RatForm.usesOnly_const _).mul
          ((hzf 0 (by omega) _ hbp').sub (RatForm.usesOnly_const _))
      · exact (RatForm.usesOnly_const _).mul
          ((hzf 1 (by omega) _ hbp').sub (RatForm.usesOnly_const _))
      · exact (RatForm.usesOnly_const _).mul
          ((hzf 0 (by omega) _ hbm').sub (RatForm.usesOnly_const _))
      · exact (RatForm.usesOnly_const _).mul
          ((hzf 1 (by omega) _ hbm').sub (RatForm.usesOnly_const _))
      · have hi' : i < r := by omega
        exact (((((usesOnly_pairVar (hy i hi') hbp').mul
            (usesOnly_pairVar (hy i hi') hbm')).div ((ha i hi').pow 2)).sub
          ((RatForm.usesOnly_one.sub (hq i hi' 0 h0)).pow _)).pow 2).div (hs.pow 3)
    · simp at hu3
  · -- signTests
    simp only [signTests, List.mem_map, List.mem_range] at hu4
    obtain ⟨s, hs', rfl⟩ := hu4
    have hmod : s % r < r := Nat.mod_lt s (by omega)
    exact (RatForm.usesOnly_const 2).mul
      (((ha (s % r) hmod).div
        (usesOnly_pairVar (hmk (s / r) (hdiv_lt s hs')) (hy (s % r) hmod))).pow _)
  · -- scaleTest
    unfold scaleTest markProdA
    refine ((RatForm.usesOnly_const _).mul hs).div (RatForm.usesOnly_list_prod fun t ht => ?_)
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    exact usesOnly_pairVar h0 (hmk k hk)
  · -- arithTest
    unfold arithTest
    refine (RatForm.usesOnly_const 2).mul (PolyList.usesOnly_comp hP fun s hs' => ?_)
    exact hzf (s % r) (Nat.mod_lt s (by omega)) _ (hmk (s / r) (hdiv_lt s hs'))

section Primrec

variable {α : Type*} [Primcodable α]
variable {param : α → PackedParam} {d r b g i j k X s : α → ℕ} {P : α → PolyList ℕ}

/-- `stationRank` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_stationRank (hd : Primrec d) : Primrec fun x => stationRank (d x) := by
  unfold stationRank
  exact Primrec.ite (Primrec.eq.comp hd (Primrec.const 3)) (Primrec.const 3) (Primrec.const 2)

/-- `basePerm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_basePerm (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => basePerm (r x) (i x) := by
  unfold basePerm
  exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (by primrec)
    (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const 1)
      (Primrec.ite (Primrec.eq.comp hi (Primrec.const 1)) (Primrec.const 0)
        (Primrec.ite (Primrec.nat_lt.comp (by primrec) hr) (by primrec) (Primrec.const 2))))

/-- `yLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_yLabel (hi : Primrec i) : Primrec fun x => yLabel (i x) := by
  unfold yLabel; primrec

/-- `zLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_zLabel (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => zLabel (r x) (i x) := by
  unfold zLabel; primrec

/-- `zStarLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_zStarLabel (hr : Primrec r) : Primrec fun x => zStarLabel (r x) := by
  unfold zStarLabel; primrec

/-- `jLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_jLabel (hr : Primrec r) : Primrec fun x => jLabel (r x) := by
  unfold jLabel; primrec

/-- `bPosLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_bPosLabel (hr : Primrec r) : Primrec fun x => bPosLabel (r x) := by
  unfold bPosLabel; primrec

/-- `bNegLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_bNegLabel (hr : Primrec r) : Primrec fun x => bNegLabel (r x) := by
  unfold bNegLabel; primrec

/-- `markStart` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_markStart (hd : Primrec d) (hr : Primrec r) :
    Primrec fun x => markStart (d x) (r x) := by
  have h1 : Primrec fun x => if r x < d x then 2 else 0 :=
    Primrec.ite (Primrec.nat_lt.comp hr hd) (Primrec.const 2) (Primrec.const 0)
  unfold markStart; primrec

/-- `numMarks` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_numMarks (hr : Primrec r) (hb : Primrec b) :
    Primrec fun x => numMarks (r x) (b x) := by
  unfold numMarks; primrec

/-- `markLabel` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_markLabel (hd : Primrec d) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun x => markLabel (d x) (r x) (k x) := by
  unfold markLabel; primrec

/-- `labelCount` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_labelCount (hd : Primrec d) (hr : Primrec r) (hb : Primrec b) :
    Primrec fun x => labelCount (d x) (r x) (b x) := by
  unfold labelCount; primrec

/-- `aForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_aForm (hi : Primrec i) : Primrec fun x => aForm (i x) := by
  unfold aForm; primrec

/-- `qForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_qForm (hr : Primrec r) (hi : Primrec i) (hX : Primrec X) :
    Primrec fun x => qForm (r x) (i x) (X x) := by
  unfold qForm; primrec

/-- `qStarForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_qStarForm (hr : Primrec r) (hX : Primrec X) :
    Primrec fun x => qStarForm (r x) (X x) := by
  unfold qStarForm; primrec

/-- `zForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_zForm (hr : Primrec r) (hi : Primrec i) (hX : Primrec X) :
    Primrec fun x => zForm (r x) (i x) (X x) := by
  unfold zForm; primrec

/-- `sForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_sForm (hr : Primrec r) : Primrec fun x => sForm (r x) := by
  unfold sForm; primrec

/-- `wForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_wForm (hr : Primrec r) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => wForm (r x) (i x) (j x) := by
  unfold wForm; primrec

/-- `wStarForm` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_wStarForm (hr : Primrec r) (hj : Primrec j) :
    Primrec fun x => wStarForm (r x) (j x) := by
  unfold wStarForm; primrec

/-- `group1Tests` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_group1Tests (hp : Primrec param) (hr : Primrec r) :
    Primrec fun x => group1Tests (param x) (r x) := by
  unfold group1Tests; primrec

/-- `group2Tests` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_group2Tests (hp : Primrec param) (hr : Primrec r) :
    Primrec fun x => group2Tests (param x) (r x) := by
  unfold group2Tests; primrec

/-- Constructing the six box residuals is primitive recursive. -/
@[fun_prop] theorem primrec_boxTests (hp : Primrec param) (hr : Primrec r) :
    Primrec fun x => boxTests (param x) (r x) := by
  unfold boxTests; primrec

/-- `group3Tests` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_group3Tests (hp : Primrec param) (hd : Primrec d) (hr : Primrec r) :
    Primrec fun x => group3Tests (param x) (d x) (r x) := by
  unfold group3Tests
  exact Primrec.ite (Primrec.nat_lt.comp hr hd) (by primrec) (Primrec.const [])

/-- `markProdA` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_markProdA (hd : Primrec d) (hr : Primrec r) (hb : Primrec b) :
    Primrec fun x => markProdA (d x) (r x) (b x) := by
  unfold markProdA; primrec

/-- `slotVal` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_slotVal (hd : Primrec d) (hr : Primrec r) (hs : Primrec s) :
    Primrec fun x => slotVal (d x) (r x) (s x) := by
  unfold slotVal; primrec

/-- `signTests` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_signTests (hp : Primrec param) (hd : Primrec d) (hr : Primrec r)
    (hb : Primrec b) : Primrec fun x => signTests (param x) (d x) (r x) (b x) := by
  unfold signTests; primrec

/-- `staticTests` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_staticTests (hp : Primrec param) (hd : Primrec d) (hr : Primrec r)
    (hb : Primrec b) : Primrec fun x => staticTests (param x) (d x) (r x) (b x) := by
  unfold staticTests; primrec

/-- `scaleTest` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_scaleTest (hp : Primrec param) (hd : Primrec d) (hr : Primrec r)
    (hb : Primrec b) (hP : Primrec P) :
    Primrec fun x => scaleTest (param x) (d x) (r x) (b x) (P x) := by
  unfold scaleTest; primrec

/-- `arithTest` preserves primitive recursiveness. -/
@[fun_prop] theorem primrec_arithTest (hd : Primrec d) (hr : Primrec r) (hb : Primrec b)
    (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => arithTest (d x) (r x) (b x) (g x) (P x) := by
  unfold arithTest; primrec

/-- **The packed-station compiler is primitive recursive** in `(param, d, r, b, g, P)`. -/
@[fun_prop] theorem primrec_packedPoly (hp : Primrec param) (hd : Primrec d) (hr : Primrec r)
    (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => packedPoly (param x) (d x) (r x) (b x) (g x) (P x) := by
  unfold packedPoly packedTests; primrec

/-- `packedDegree` is primitive recursive. -/
@[fun_prop] theorem primrec_packedDegree (hp : Primrec param) (hd : Primrec d) (hr : Primrec r)
    (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => packedDegree (param x) (d x) (r x) (b x) (g x) := by
  unfold packedDegree; primrec

end Primrec

end Percolation.Lattice.Packed
