/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.FieldTheory.IsRealClosed.IVT
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Analysis.Polynomial.CauchyIndex

/-!
# Sturm's theorem and the Sturm–Tarski theorem over a real closed field

Mathlib proves the Sturm–Tarski theorem over `ℝ` (`Mathlib/Analysis/Polynomial/Sturm.lean`), from
the computation of Cauchy indices at the endpoints of an interval
(`Mathlib/Analysis/Polynomial/CauchyIndex.lean`, section `Real`). The only property of `ℝ` used
there is the intermediate value property of polynomials, which holds over every real closed
field (`Tarski.FieldTheory.IsRealClosed.IVT`). This file gives the same statements over a real
closed ordered field `K`, with the names of Mathlib's lemmas in the namespace `IsRealClosed`.

## Main statements

* `IsRealClosed.two_mul_cauchyIndex_inv_toRatFunc`: the Cauchy index of `1 / p` on `(a, b)` is
  half the change of sign of `p`.
* `IsRealClosed.tarskiQueryOn_Ioo_eq_sturmSignVariations_sub`: the Sturm–Tarski theorem on a
  bounded interval; `IsRealClosed.tarskiQueryOn_univ_eq_sturmSignVariations_sub` on the line.
* `IsRealClosed.card_roots_Ioo_eq_sturmSignVariations_sub`,
  `IsRealClosed.card_roots_univ_eq_sturmSignVariations_sub`: Sturm's theorem.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.2.2,
  Theorem 2.58 (Sturm–Tarski), over a real closed field.
* [W. Li, *The Sturm–Tarski Theorem*, Archive of Formal Proofs][li2014].
-/

@[expose] public section

open Polynomial RatFunc Set SignType
open scoped Finset RatFunc

namespace IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-! ### Cauchy indices from signs at the endpoints -/

/-- The Cauchy index of `1 / p` on `(a, b)` is half the change of sign of `p` between `a` and
`b`. -/
theorem two_mul_cauchyIndex_inv_toRatFunc {p : K[X]} {a b : K} (hab : a ≤ b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    2 * cauchyIndex p.toRatFunc⁻¹ a b = sign (p.eval b) - sign (p.eval a) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p a b with
  | _ n ih =>
  have hp0 : p ≠ 0 := by rintro rfl; simp at ha
  by_cases hroot : ∀ x ∈ Ioo a b, p.eval x ≠ 0
  · -- no root in `(a, b)`: no jump, and `p` keeps its sign
    have hIcc : ∀ x ∈ uIcc a b, ¬p.IsRoot x := by
      grind [mem_uIcc, IsRoot.def]
    rw [sign_eval_eq_of_forall_ne_zero hIcc, sub_self,
      cauchyIndex_eq_zero_of_forall_eval_denom_ne_zero fun x hx h0 ↦
        hroot x hx (eval_eq_zero_of_dvd_of_eval_eq_zero (denom_inv_algebraMap_dvd p) h0),
      mul_zero]
  -- otherwise split `(a, b)` at a root `r` and factor it out: `p = (X - C r) ^ m * g`
  push Not at hroot
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := hroot
  obtain ⟨g, hpg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 r
  have hm : 0 < rootMultiplicity r p := (rootMultiplicity_pos hp0).mpr hr
  generalize rootMultiplicity r p = m at hpg hm
  subst hpg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hp0
  have hgr : g.eval r ≠ 0 := fun h ↦ hg <| dvd_iff_isRoot.mpr h
  have hga : g.eval a ≠ 0 := fun h ↦ ha <| by simp [h]
  have hgb : g.eval b ≠ 0 := fun h ↦ hb <| by simp [h]
  have hdeg : g.natDegree < n := by
    rw [← hn, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hg0, natDegree_pow,
      natDegree_X_sub_C]
    lia
  -- the sign of `(x - r) ^ m` on each side of `r`
  have hlt {x : K} (hx : x < r) :
      sign (((X - C r) ^ m).eval x) = if Odd m then -1 else 1 := by
    simp [sign_pow, sign_neg (sub_neg.mpr hx), neg_one_pow_eq_ite, ← Nat.not_even_iff_odd]
  have hgt {x : K} (hx : r < x) : sign (((X - C r) ^ m).eval x) = 1 := by
    simp [sign_pow, sign_pos (sub_pos.mpr hx)]
  -- `1 / p = (1 / g) / (X - C r) ^ m`, so on each side of `r` the Cauchy index of `1 / p` is
  -- that of `1 / g` up to this sign
  have hfg : ((X - C r) ^ m * g).toRatFunc⁻¹ =
      g.toRatFunc⁻¹ / ((X - C r) ^ m).toRatFunc := by
    simp [div_eq_mul_inv, mul_comm]
  have hleft := cauchyIndex_div_toRatFunc (a := a) (b := r) g.toRatFunc⁻¹ fun x hx ↦ hlt hx.2
  have hright := cauchyIndex_div_toRatFunc (a := r) (b := b) g.toRatFunc⁻¹ fun x hx ↦ hgt hx.1
  -- at `r`, the jump is `sign (g.eval r)` if `m` is odd and `0` otherwise
  have hjump : jump ((X - C r) ^ m * g).toRatFunc⁻¹ r =
      if Odd m then (sign (g.eval r) : ℤ) else 0 := by
    rw [jump_inv_toRatFunc, rootMultiplicity_mul hp0, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hgr, add_zero, signRight_mul, signRight_X_sub_C_pow,
      signRight_of_eval_ne_zero hgr, one_mul]
  have ihl := ih _ hdeg har.le hga hgr rfl
  have ihr := ih _ hdeg hrb.le hgr hgb rfl
  rw [← cauchyIndex_add_jump_add_cauchyIndex _ ⟨har, hrb⟩, hjump, hfg, hleft, hright, eval_mul,
    eval_mul, sign_mul, sign_mul, hlt har, hgt hrb]
  split_ifs <;> simp only [coe_neg, coe_one, neg_mul, one_mul] <;> linarith

/-- The Cauchy indices of `f` and `1 / f` on `(a, b)` add up to half the change of sign of
`f.num * f.denom` between `a` and `b`. -/
theorem two_mul_cauchyIndex_add_cauchyIndex_inv {f : K⟮X⟯} {a b : K} (hab : a ≤ b)
    (hna : f.num.eval a ≠ 0) (hda : f.denom.eval a ≠ 0)
    (hnb : f.num.eval b ≠ 0) (hdb : f.denom.eval b ≠ 0) :
    2 * (cauchyIndex f a b + cauchyIndex f⁻¹ a b) =
      sign ((f.num * f.denom).eval b) - sign ((f.num * f.denom).eval a) := by
  rw [← Pi.add_apply, ← Pi.add_apply, cauchyIndex_add_cauchyIndex_inv]
  exact two_mul_cauchyIndex_inv_toRatFunc hab (by simp [hna, hda]) (by simp [hnb, hdb])

/-- The Cauchy indices of `q / p` and `p / q` on `(a, b)` add up to half the change of sign of
`p * q` between `a` and `b`. -/
theorem two_mul_cauchyIndex_div_add_cauchyIndex_div {p q : K[X]} {a b : K} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hqa : q.eval a ≠ 0)
    (hpb : p.eval b ≠ 0) (hqb : q.eval b ≠ 0) :
    2 * (cauchyIndex (q.toRatFunc / p.toRatFunc) a b +
      cauchyIndex (p.toRatFunc / q.toRatFunc) a b) =
      sign ((p * q).eval b) - sign ((p * q).eval a) := by
  rw [← Pi.add_apply, ← Pi.add_apply, cauchyIndex_div_add_cauchyIndex_div]
  exact two_mul_cauchyIndex_inv_toRatFunc hab (by simp [hpa, hqa]) (by simp [hpb, hqb])

/-! ### Sturm–Tarski on a bounded interval -/

/-- If no entry of the Sturm sequence of `p` and `q` vanishes at `a` or `b`, the difference of
its numbers of sign variations at `a` and `b` is the Cauchy index of `q / p` on `(a, b)`. -/
private theorem signVariations_sturmSeq_sub_eq_cauchyIndex_of_forall_ne_zero {a b : K}
    {p q : K[X]} (hab : a ≤ b) (h : ∀ s ∈ sturmSeq p q, s.eval a ≠ 0 ∧ s.eval b ≠ 0) :
    sturmSignVariations p q (sign ∘ eval a) - sturmSignVariations p q (sign ∘ eval b) =
      cauchyIndex (q.toRatFunc / p.toRatFunc) a b := by
  -- the sign variations of the signs of a list are those of the list
  have hmap (p q : K[X]) (z : K) : sturmSignVariations p q (sign ∘ eval z) =
      (List.signVariations ((sturmSeq p q).map (eval z)) : ℤ) := by
    rw [sturmSignVariations, ← List.map_map, List.signVariations_map_sign]
  rw [hmap, hmap]
  induction p, q using sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at h ⊢
    obtain ⟨hpa, hpb⟩ := h p List.mem_cons_self
    have ih' := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    rw [sturmSeq_cons hq] at h ih' ⊢
    obtain ⟨hqa, hqb⟩ := h q (List.mem_cons_of_mem _ List.mem_cons_self)
    -- the Cauchy index of `(-p % q) / q` is minus that of `p / q`
    have hmod : cauchyIndex ((-p % q).toRatFunc / q.toRatFunc) a b =
        -cauchyIndex (p.toRatFunc / q.toRatFunc) a b := by
      rw [← cauchyIndex_div_mod, toRatFunc, map_neg, neg_div, cauchyIndex_neg]
      rfl
    have hinv := two_mul_cauchyIndex_div_add_cauchyIndex_div hab hpa hqa hpb hqb
    have hsign {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
        2 * (if sign x = sign y then 0 else 1 : ℤ) = 1 - sign (x * y) := by
      rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
        simp [sign_mul, sign_neg, sign_pos, hx, hy]
    have ha := hsign hpa hqa
    have hb := hsign hpb hqb
    simp only [List.map_cons, eval_mul] at ih' hinv ⊢
    rw [List.signVariations_cons_cons_of_ne_zero _ hpa hqa,
      List.signVariations_cons_cons_of_ne_zero _ hpb hqb]
    push_cast
    linarith

/-- Between `a < m` there is a point `a'` below every element of a finite set `S` above `a`. -/
private theorem exists_lt_forall_lt {α : Type*} [LinearOrder α] [DenselyOrdered α] {a m : α}
    (hm : a < m) (S : Finset α) : ∃ a', a < a' ∧ a' < m ∧ ∀ x ∈ S, a < x → a' < x := by
  classical
  set T := insert m (S.filter (a < ·))
  have hT : T.Nonempty := ⟨m, Finset.mem_insert_self _ _⟩
  have haT : a < T.min' hT := by
    rcases Finset.mem_insert.mp (T.min'_mem hT) with h | h
    exacts [h ▸ hm, (Finset.mem_filter.mp h).2]
  obtain ⟨a', h1, h2⟩ := exists_between haT
  exact ⟨a', h1, h2.trans_le (T.min'_le _ (Finset.mem_insert_self _ _)), fun x hx hax =>
    h2.trans_le (T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hax⟩)))⟩

/-- The number of sign variations of the Sturm sequence of `p` and `q` at `a` minus the number at
`b` is the Cauchy index of `q / p` on `(a, b)`, provided `p` does not vanish at `a` and `b`. -/
theorem signVariations_sturmSeq_sub_eq_cauchyIndex {a b : K} {p : K[X]} (q : K[X])
    (hab : a < b) (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    sturmSignVariations p q (sign ∘ eval a) - sturmSignVariations p q (sign ∘ eval b) =
      cauchyIndex (q.toRatFunc / p.toRatFunc) a b := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpa
  -- the product of the sequence has no root near `a` and `b`, hence neither does any entry
  have hprod : (sturmSeq p q).prod ≠ 0 := List.prod_ne_zero (zero_notMem_sturmSeq p q)
  have hroot {s : K[X]} (hs : s ∈ sturmSeq p q) {x : K}
      (hx : (sturmSeq p q).prod.eval x ≠ 0) : s.eval x ≠ 0 := fun h =>
    hx (eval_eq_zero_of_dvd_of_eval_eq_zero (List.dvd_prod hs) h)
  -- the finitely many roots of the product
  set S := (sturmSeq p q).prod.roots.toFinset with hS
  have hmemS {x : K} (hx : (sturmSeq p q).prod.eval x = 0) : x ∈ S :=
    Multiset.mem_toFinset.mpr ((mem_roots hprod).mpr hx)
  -- shrink `(a, b)` to `(a', b')`, with no root of the product in `(a, a']` and `[b', b)`
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨a', haa', ham', hA⟩ := exists_lt_forall_lt ham S
  -- and `b'` in `(m, b)`, by the same lemma in the order dual
  obtain ⟨b', hb'b, hmb', hB⟩ := exists_lt_forall_lt (α := Kᵒᵈ)
    (OrderDual.toDual_lt_toDual.mpr hmb) (S.map OrderDual.toDual.toEmbedding)
  replace hb'b : OrderDual.ofDual b' < b := hb'b
  replace hmb' : m < OrderDual.ofDual b' := hmb'
  replace hB (x) (hx : x ∈ S) (hxb : x < b) : x < OrderDual.ofDual b' :=
    hB _ (Finset.mem_map_of_mem _ hx) hxb
  generalize OrderDual.ofDual b' = b' at hb'b hmb' hB
  have hIoc {x : K} (hx : x ∈ Ioc a a') : (sturmSeq p q).prod.eval x ≠ 0 := fun h =>
    (hA x (hmemS h) hx.1).not_ge hx.2
  have hIco {x : K} (hx : x ∈ Ico b' b) : (sturmSeq p q).prod.eval x ≠ 0 := fun h =>
    (hB x (hmemS h) hx.2).not_ge hx.1
  have hab' : a' < b' := ham'.trans hmb'
  have ha' (s) (hs : s ∈ sturmSeq p q) : s.eval a' ≠ 0 := hroot hs (hIoc ⟨haa', le_rfl⟩)
  have hb' (s) (hs : s ∈ sturmSeq p q) : s.eval b' ≠ 0 := hroot hs (hIco ⟨le_rfl, hb'b⟩)
  -- the sign variations at `a` and `a'` agree, and so do those at `b` and `b'`
  have hVa := signVariations_sturmSeq_congr hpa (fun s hs => ha' s hs) fun s hs hsa =>
    sign_eval_eq_of_forall_ne_zero fun x hx => by
      rw [uIcc_of_le haa'.le] at hx
      rcases hx.1.eq_or_lt with rfl | hax
      exacts [hsa, hroot hs (hIoc ⟨hax, hx.2⟩)]
  have hVb := signVariations_sturmSeq_congr hpb (fun s hs => hb' s hs) fun s hs hsb =>
    sign_eval_eq_of_forall_ne_zero fun x hx => by
      rw [uIcc_of_ge hb'b.le] at hx
      rcases hx.2.eq_or_lt with rfl | hxb
      exacts [hsb, hroot hs (hIco ⟨hx.1, hxb⟩)]
  -- and so do the Cauchy indices, since the poles of `q / p` are roots of `p`
  have hden {x : K} (hx : p.eval x ≠ 0) :
      (q.toRatFunc / p.toRatFunc).denom.eval x ≠ 0 := fun h =>
    hx (eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd q p) h)
  have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
  rw [hVa, hVb, cauchyIndex_congr_of_eval_denom_ne_zero (Ioo_subset_Ioo haa'.le hb'b.le)
    (fun x hx => hden (hroot hp_mem (hIoc hx))) fun x hx => hden (hroot hp_mem (hIco hx))]
  exact signVariations_sturmSeq_sub_eq_cauchyIndex_of_forall_ne_zero hab'.le fun s hs =>
    ⟨ha' s hs, hb' s hs⟩

/-- **Sturm–Tarski theorem** on a bounded interval. -/
theorem tarskiQueryOn_Ioo_eq_sturmSignVariations_sub {a b : K} {p : K[X]} (q : K[X])
    (hab : a < b) (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    tarskiQueryOn p q (Ioo a b) =
      sturmSignVariations p (derivative p * q) (sign ∘ eval a) -
        sturmSignVariations p (derivative p * q) (sign ∘ eval b) :=
  (sum_sign_eval_eq_cauchyIndex p q a b).trans
    (signVariations_sturmSeq_sub_eq_cauchyIndex _ hab hpa hpb).symm

/-- **Sturm's theorem** on a bounded interval. -/
theorem card_roots_Ioo_eq_sturmSignVariations_sub {a b : K} {p : K[X]} (hab : a < b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    #{x ∈ p.roots.toFinset | x ∈ Ioo a b} =
      sturmSignVariations p (derivative p) (sign ∘ eval a) -
        sturmSignVariations p (derivative p) (sign ∘ eval b) := by
  simpa [tarskiQueryOn] using tarskiQueryOn_Ioo_eq_sturmSignVariations_sub 1 hab hpa hpb

/-! ### Infinite intervals -/

/-- **Sturm–Tarski theorem** on `(a, ∞)`: the sign at `+∞` is the sign of the leading
coefficient. -/
theorem tarskiQueryOn_Ioi_eq_sturmSignVariations_sub {a : K} {p : K[X]} (q : K[X])
    (ha : p.eval a ≠ 0) :
    tarskiQueryOn p q (Ioi a) =
      sturmSignVariations p (derivative p * q) (sign ∘ eval a) -
        sturmSignVariations p (derivative p * q) (sign ∘ leadingCoeff) := by
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  have hp_mem : p ∈ sturmSeq p (derivative p * q) := mem_sturmSeq_self hp
  have hprod : (sturmSeq p (derivative p * q)).prod ≠ 0 :=
    List.prod_ne_zero (zero_notMem_sturmSeq _ _)
  -- `b` lies to the right of `a` and of all roots of the sequence
  obtain ⟨c, hc⟩ := (insert a (sturmSeq p (derivative p * q)).prod.roots.toFinset).bddAbove
  set b := c + 1
  have hab : a < b := (hc (by simp)).trans_lt (lt_add_one c)
  have hroot {s : K[X]} (hs : s ∈ sturmSeq p (derivative p * q)) (x : K) (hx : s.IsRoot x) :
      x < b := by
    refine (hc ?_).trans_lt (lt_add_one c)
    exact Finset.mem_coe.mpr <| Finset.mem_insert_of_mem <| Multiset.mem_toFinset.mpr <|
      (mem_roots hprod).mpr (eval_eq_zero_of_dvd_of_eval_eq_zero (List.dvd_prod hs) hx)
  have hpb : p.eval b ≠ 0 := fun h => (hroot hp_mem b h).false
  -- so the signs of the sequence at `b` are those of its leading coefficients
  have hsign {s : K[X]} (hs : s ∈ sturmSeq p (derivative p * q)) :
      sign (s.eval b) = sign s.leadingCoeff := by
    rcases (leadingCoeff_ne_zero.mpr (ne_zero_of_mem_sturmSeq hs)).lt_or_gt with h | h
    · rw [sign_neg h, sign_neg (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (hroot hs) h.le)]
    · rw [sign_pos h, sign_pos (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (hroot hs) h.le)]
  have hV : sturmSignVariations p (derivative p * q) (sign ∘ eval b) =
      sturmSignVariations p (derivative p * q) (sign ∘ leadingCoeff) :=
    congrArg (fun l => (List.signVariations l : ℤ)) (List.map_congr_left fun s hs => hsign hs)
  -- and `p` has no root in `[b, ∞)`
  have hT : tarskiQueryOn p q (Ioi a) = tarskiQueryOn p q (Ioo a b) := by
    refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun _ _ => rfl
    simp [hroot hp_mem x (mem_roots'.mp (Multiset.mem_toFinset.mp hx)).2]
  rw [hT, tarskiQueryOn_Ioo_eq_sturmSignVariations_sub q hab ha hpb, hV]

/-- **Sturm's theorem** on `(a, ∞)`. -/
theorem card_roots_Ioi_eq_sturmSignVariations_sub {a : K} {p : K[X]} (hpa : p.eval a ≠ 0) :
    #{x ∈ p.roots.toFinset | x ∈ Ioi a} =
      sturmSignVariations p (derivative p) (sign ∘ eval a) -
        sturmSignVariations p (derivative p) (sign ∘ leadingCoeff) := by
  simpa [tarskiQueryOn] using tarskiQueryOn_Ioi_eq_sturmSignVariations_sub 1 hpa

/-- **Sturm–Tarski theorem** on `(-∞, b)`: the sign at `-∞` is the sign of
`(-1) ^ natDegree * leadingCoeff`. -/
theorem tarskiQueryOn_Iio_eq_sturmSignVariations_sub {b : K} {p : K[X]} (q : K[X])
    (hb : p.eval b ≠ 0) :
    tarskiQueryOn p q (Iio b) =
      sturmSignVariations p (derivative p * q)
        (fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)) -
        sturmSignVariations p (derivative p * q) (sign ∘ eval b) := by
  have h := tarskiQueryOn_Ioi_eq_sturmSignVariations_sub (p := p.comp (-X)) (q := (-q).comp (-X))
    (a := -b) (by simpa using hb)
  have hd : derivative (p.comp (-X)) * (-q).comp (-X) = (derivative p * q).comp (-X) := by
    simp [derivative_comp, mul_comp]
  have hT : tarskiQueryOn p (-q) (Iio b) = -tarskiQueryOn p q (Iio b) := by
    simp [tarskiQueryOn, Left.sign_neg]
  rw [hd, tarskiQueryOn_comp_neg_X_Ioi, hT, neg_eq_iff_eq_neg, neg_sub, sturmSignVariations,
    sturmSignVariations, sturmSeq_comp_neg_X, List.map_map, List.map_map] at h
  simpa [Function.comp_def] using h

/-- **Sturm's theorem** on `(-∞, b)`. -/
theorem card_roots_Iio_eq_sturmSignVariations_sub {b : K} {p : K[X]} (hpb : p.eval b ≠ 0) :
    #{x ∈ p.roots.toFinset | x ∈ Iio b} =
      sturmSignVariations p (derivative p) (fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)) -
        sturmSignVariations p (derivative p) (sign ∘ eval b) := by
  simpa [tarskiQueryOn] using tarskiQueryOn_Iio_eq_sturmSignVariations_sub 1 hpb

/-- **Sturm–Tarski theorem** on the line: the sum of the signs of `q` at the roots of `p` is the
number of sign variations of the Sturm sequence of `p` and `p' * q` at `-∞` minus the number at
`+∞`. -/
theorem tarskiQueryOn_univ_eq_sturmSignVariations_sub (p q : K[X]) :
    tarskiQueryOn p q univ =
      sturmSignVariations p (derivative p * q)
        (fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)) -
        sturmSignVariations p (derivative p * q) (sign ∘ leadingCoeff) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [tarskiQueryOn, sturmSignVariations]
  -- split the line at a point `a` which is not a root of `p`
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  have hpa : p.eval a ≠ 0 := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
  have hsplit :
      tarskiQueryOn p q univ = tarskiQueryOn p q (Iio a) + tarskiQueryOn p q (Ioi a) := by
    simp only [tarskiQueryOn, mem_univ, Finset.filter_true, mem_Iio, mem_Ioi]
    rw [← Finset.sum_filter_add_sum_filter_not _ (· < a)]
    congr 2
    exact Finset.filter_congr fun x hx => by grind
  rw [hsplit, tarskiQueryOn_Iio_eq_sturmSignVariations_sub q hpa,
    tarskiQueryOn_Ioi_eq_sturmSignVariations_sub q hpa]
  ring

/-- **Sturm's theorem** on the line. -/
theorem card_roots_univ_eq_sturmSignVariations_sub (p : K[X]) :
    #p.roots.toFinset =
      sturmSignVariations p (derivative p) (fun s => sign ((-1) ^ s.natDegree * s.leadingCoeff)) -
        sturmSignVariations p (derivative p) (sign ∘ leadingCoeff) := by
  simpa [tarskiQueryOn] using tarskiQueryOn_univ_eq_sturmSignVariations_sub p 1

end IsRealClosed
