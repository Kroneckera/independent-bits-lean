/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Complete.CoreRows
public import Percolation.Undecidability.Pair.SiteMain.Complete.CutRows
public import Percolation.Undecidability.Pair.SiteMain.Complete.OutputRows
public import Percolation.Undecidability.Pair.SiteMain.Complete.StarRows
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Arithmetic
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.OfRuler
public import Percolation.Undecidability.Ruler.Realize.SecondHit

/-!
# Constructing a strictly violating site law from a positive root

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Main completeness theorem for `sitePairEquationPoly` -/

private lemma abs_scaled_output_sub_root_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    {c : ℝ} (h100a : 100 * exactA g H ((K : ℝ)⁻¹) x ≤ c)
    (hce_x : ∀ l : Fin b,
      |outputHit (rulerContactExp K hK outPortX0 outPortY0 thresh
          ((exactA g H ((K : ℝ)⁻¹) x) ^ 2) (sq_pos_of_pos hp.a_pos) hp.t_lt_one) l outPortX0 -
        ((thresh l).val : ℝ) / (K : ℝ)| ≤ c * exactA g H ((K : ℝ)⁻¹) x)
    (i : ℕ) (hi : i < b) (k : ℕ) (hki : k = 1 + (thresh ⟨i, hi⟩).val) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    |1 + pairConn μ' (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * (K : ℝ)⁻¹) - (k : ℝ)| ≤
      2 * (K : ℝ) * c * a := by
  intro hn_ov a sd hpS G' f' p' μ'
  let iF : Fin b := ⟨i, hi⟩
  let s := (K : ℝ)⁻¹
  have ha0 : 0 < a := hp.a_pos
  have hs0 : 0 < s := hp.s_pos
  let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2) (sq_pos_of_pos ha0) hp.t_lt_one
  let u := connProb μ' ⟨coreB outPortX0, coreB_lt_n hn outPortX0⟩ ⟨outLabel i, outLabel_lt hi hn⟩
  have hu := abs_output_connection_sub_hit_le hn thresh hg hH hK hx0 hx1 hp iF outPortX0
  have htot_p : |u - a ^ 2 * (((thresh iF).val : ℝ) / (K : ℝ))| ≤
      a ^ 2 * (c * a) + 34 * a ^ 4 + a ^ 128 + 19 * a ^ 640 + a ^ 1990 := by
    have hhit : |a ^ 2 * outputHit ce iF outPortX0 - a ^ 2 * (((thresh iF).val : ℝ) / (K : ℝ))| ≤
        a ^ 2 * (c * a) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left (hce_x iF) (sq_nonneg a)
    refine (abs_sub_le _ _ _).trans ((add_le_add hu hhit).trans_eq ?_)
    ring
  rw [pairConn_pairVar μ' (coreB_lt_n hn outPortX0) (outLabel_lt hi hn)]
  have hki_eq : (k : ℝ) = 1 + ((thresh iF).val : ℝ) := by exact_mod_cast hki
  have hrew : 1 + u / (a ^ 2 * s) -
        (k : ℝ) =
      (u -
        a ^ 2 * (((thresh iF).val : ℝ) / (K : ℝ))) / (a ^ 2 * s) := by
    rw [hki_eq]
    have ha2s : a ^ 2 * s ≠ 0 := (mul_pos (sq_pos_of_pos ha0) hs0).ne'
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp [s] at ha2s ⊢
    field_simp [ha2s, hK_ne]
    ring
  change |1 + u / (a ^ 2 * s) - (k : ℝ)| ≤ _
  rw [hrew, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos ha0) hs0),
    div_le_iff₀ (mul_pos (sq_pos_of_pos ha0) hs0)]
  have hrhs : 2 * (K : ℝ) * c * a * (a ^ 2 * s) = 2 * a ^ 2 * (c * a) := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp [s]; field_simp [hK_ne]
  rw [hrhs]
  have hsmall : 34 * a ^ 4 + a ^ 128 + 19 * a ^ 640 + a ^ 1990 ≤ a ^ 2 * (c * a) := by
    have h128 : a ^ 128 ≤ a ^ 4 := pow_le_pow_of_le_one ha0.le hp.a_lt_one.le (by omega)
    have h640 : a ^ 640 ≤ a ^ 4 := pow_le_pow_of_le_one ha0.le hp.a_lt_one.le (by omega)
    have h1990 : a ^ 1990 ≤ a ^ 4 := pow_le_pow_of_le_one ha0.le hp.a_lt_one.le (by omega)
    have h100 : 100 * a ^ 4 ≤ a ^ 2 * (c * a) := by
      calc 100 * a ^ 4 = (100 * a) * a ^ 3 := by ring
        _ ≤ c * a ^ 3 := mul_le_mul_of_nonneg_right h100a (pow_nonneg ha0.le 3)
        _ = a ^ 2 * (c * a) := by ring
    linarith only [h128, h640, h1990, h100, pow_nonneg ha0.le 4]
  linarith only [htot_p, hsmall]

private lemma negative_of_row_bounds {b g : ℕ} {P : PolyList ℕ} {x : ℕ × ℕ → ℝ} (hg : 1 ≤ g)
    {D : ℝ} (hD : D = 1 / ((2 : ℝ) ^ 12 * (((allRows b g P).length + 1 : ℕ) : ℝ)))
    (hW_pos : 0 < x (scalarVar idxW))
    (hgates0 : ∀ k, (gatePoly g (1 + (P.coeffSum : ℤ)) k).eval x = 0)
    (hall_rows : ∀ R ∈ allRows b g P, |R.eval x| ≤ D * x (scalarVar idxW)) :
    (sitePairEquationPoly (b, g, P)).eval x < 0 := by
  let H : ℤ := 1 + (P.coeffSum : ℤ)
  let L := (allRows b g P).length
  rw [eval_sitePairEquationPoly hg P x]
  have hsum_gates : ∑ k : Fin siteMainNumGates, ((gatePoly g H k).eval x) ^ 2 = 0 :=
    sum_eq_zero fun k _ => by rw [hgates0 k]; norm_num
  rw [hsum_gates, mul_zero, zero_add]
  have hsum_rows : ((allRows b g P).map fun r => (r.eval x) ^ 2).sum ≤
      (L : ℝ) * (D * x (scalarVar idxW)) ^ 2 := by
    have hle : ∀ l : List (PolyList (ℕ × ℕ)),
        (∀ r ∈ l, |r.eval x| ≤ D * x (scalarVar idxW)) →
        (l.map fun r => (r.eval x) ^ 2).sum ≤
          (l.length : ℝ) * (D * x (scalarVar idxW)) ^ 2 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hr
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul, add_comm ((rs.length : ℝ) * _)]
        have hr1 : (r.eval x) ^ 2 ≤ (D * x (scalarVar idxW)) ^ 2 := by
          have := hr r (.head _)
          rw [← sq_abs (r.eval x)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        exact add_le_add hr1 (ih fun r' hr' => hr r' (.tail _ hr'))
    exact hle (allRows b g P) hall_rows
  have hcoeff : (2 : ℝ) ^ 20 * (L : ℝ) * (D) ^ 2 ≤ 1 / 16 := by
    rw [hD, one_div, inv_pow, mul_pow]
    have hL_le : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ L
      have h2 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
      nlinarith
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ 12) ^ 2 * ((L + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have h20 : (2 : ℝ) ^ 20 * 16 = ((2 : ℝ) ^ 12) ^ 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hL_le (show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity)
    nlinarith only [hmul, h20]
  have hrow_tot : (2 : ℝ) ^ 20 * ((allRows b g P).map fun r => (r.eval x) ^ 2).sum ≤
      (1 / 16) * (x (scalarVar idxW)) ^ 2 := by
    calc (2 : ℝ) ^ 20 * ((allRows b g P).map fun r => (r.eval x) ^ 2).sum
        ≤ (2 : ℝ) ^ 20 * ((L : ℝ) * (D * x (scalarVar idxW)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_rows (by positivity)
      _ = ((2 : ℝ) ^ 20 * (L : ℝ) * (D) ^ 2) * (x (scalarVar idxW)) ^ 2 := by ring
      _ ≤ (1 / 16) * (x (scalarVar idxW)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hW2_pos : 0 < (x (scalarVar idxW)) ^ 2 := sq_pos_of_pos hW_pos
  linarith only [hrow_tot, hW2_pos]

private lemma complete_sitePairEquationPoly_zero {n b : ℕ} {P : PolyList ℕ}
    (hdeg : P.degree ≤ 0) (hroot : P.HasPosRoot) :
    ∃ μ ∈ siteLaws (Fin n), (sitePairEquationPoly (b, 0, P)).eval (pairConn μ) < 0 := by
  obtain ⟨z, _, hz0⟩ := hroot
  have hP1 : P.eval (fun _ => (1 : ℝ)) = 0 := by
    have heq : P.eval (fun _ => (1 : ℤ)) = P.eval (fun i => (z i : ℤ)) := by
      unfold PolyList.eval
      congr 1; refine List.map_congr_left fun t ht => ?_
      have hlen : t.2.length = 0 := Nat.eq_zero_of_le_zero (PolyList.degree_le_iff.1 hdeg t ht)
      simp [List.length_eq_zero_iff.1 hlen]
    have hcast : ((P.eval (fun _ => (1 : ℤ)) : ℤ) : ℝ) = P.eval (fun _ => (1 : ℝ)) := by
      rw [← PolyList.eval_intCast]; simp [Int.cast_one]
    rw [← hcast, heq, hz0, Int.cast_zero]
  let G₀ : Network (Fin n) Empty := ⟨fun e => e.elim⟩
  have hmem : G₀.termLaw id (fun e => e.elim) ∈ siteLaws (Fin n) := by
    rw [siteLaws_eq_hyperLaws]
    exact G₀.termLaw_mem_hyperLaws id (fun e => e.elim)
  refine ⟨_, hmem, ?_⟩
  rw [eval_sitePairEquationPoly_zero, hP1]; norm_num

-- The same tolerance must absorb the output, cut and arithmetic errors.
private lemma exists_row_tolerance (L g K : ℕ) (P : PolyList ℕ) :
    ∃ D c : ℝ, D = 1 / ((2 : ℝ) ^ 12 * ((L + 1 : ℕ) : ℝ)) ∧ 0 < c ∧
      3 * c ≤ D ∧ 200 * (lagrangeFact54 : ℝ) * c ≤ D ∧
      (P.coeffSum : ℝ) * g * (2 * K : ℝ) ^ (g + 1) * c ≤ D ∧ 2 * (K : ℝ) * c ≤ 1 := by
  let D := 1 / ((2 : ℝ) ^ 12 * ((L + 1 : ℕ) : ℝ))
  let A := 200 * (lagrangeFact54 : ℝ)
  let B := (P.coeffSum : ℝ) * g * (2 * K : ℝ) ^ (g + 1)
  let M := max (max 3 (2 * K : ℝ)) (max A B)
  have hD : D ≤ 1 := by
    unfold D
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by exact_mod_cast Nat.succ_pos L))
  have h3 : 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) h3
  have hc : 0 < D / M := div_pos (by unfold D; positivity) hM
  have hbound {z : ℝ} (hz : z ≤ M) : z * (D / M) ≤ D :=
    (mul_le_mul_of_nonneg_right hz hc.le).trans_eq (mul_div_cancel₀ D hM.ne')
  exact ⟨D, D / M, rfl, hc, hbound h3, hbound ((le_max_left A B).trans (le_max_right _ _)),
    hbound ((le_max_right A B).trans (le_max_right _ _)),
    (hbound ((le_max_right 3 _).trans (le_max_left _ _))).trans hD⟩

private lemma exists_small_ruler_input {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s c a₀ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hc : 0 < c) (ha₀ : 0 < a₀) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ RulerParams (exactA g H s x) s ∧
      exactA g H s x ≤ a₀ ∧ 100 * exactA g H s x ≤ c := by
  let x := min 1 (min a₀ (min (c / 100) (s ^ rulerScaleExp)))
  have hx0 : 0 < x := lt_min one_pos (lt_min ha₀ (lt_min (by positivity) (pow_pos hs0 _)))
  have hx1 : x ≤ 1 := min_le_left _ _
  let a := exactA g H s x
  have ha0 : 0 < a := exactA_pos hH hs0 hx0
  have ha_le_x : a ≤ x := exactA_le_x hg hH hs0.le hs1 hx0.le hx1
  obtain ⟨ha_le_a₀, ha_small⟩ := le_min_iff.mp (ha_le_x.trans (min_le_right _ _))
  obtain ⟨ha_c, ha_s⟩ := le_min_iff.mp ha_small
  have ha_le_ruler : a * (2 : ℝ) ^ rulerScaleExp ≤ 1 := by
    have hexp : rulerScaleExp ≤ 2 ^ 22 := by
      unfold rulerScaleExp
      exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hexp) ha0.le).trans
      (exactA_mul_pow_le_one hg hH ⟨hs0.le, hs1⟩ ⟨hx0.le, hx1⟩)
  exact ⟨x, hx0, hx1, ⟨ha0, ha_le_ruler, hs0, hs1, ha_s⟩, ha_le_a₀,
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 100)).mp ha_c⟩

private lemma cut_error_le_of_tolerance {a s c D : ℝ} (hp : RulerParams a s) (hac : a ≤ c)
    (hcut : 200 * (lagrangeFact54 : ℝ) * c ≤ D) :
    100 * (lagrangeFact54 : ℝ) * (c + a ^ 7) ≤ D := by
  have ha7 : a ^ 7 ≤ c := (pow_le_of_le_one hp.a_pos.le hp.a_lt_one.le (by decide)).trans hac
  calc
    _ ≤ 100 * (lagrangeFact54 : ℝ) * (c + c) :=
      mul_le_mul_of_nonneg_left (add_le_add_right ha7 _) (by positivity)
    _ = 200 * (lagrangeFact54 : ℝ) * c := by rw [mul_add, ← add_mul, ← add_mul]; norm_num
    _ ≤ D := hcut

private lemma abs_arithRow_le_of_scaled_output {n b g K : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {P : PolyList ℕ} (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1) {a s c D : ℝ}
    (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) (hc : 0 < c) (h2Kc : 2 * (K : ℝ) * c ≤ 1)
    (harith : (P.coeffSum : ℝ) * g * (2 * K : ℝ) ^ (g + 1) * c ≤ D)
    (hW : 0 ≤ exactScalarEnv g H (pairConn μ) (scalarVar idxW)) (hK : 1 ≤ K)
    {k : ℕ → ℕ} (hk_root : P.eval (fun i => (k i : ℤ)) = 0) (hk_le : ∀ i < b, k i ≤ K)
    (hk_close : ∀ i < b,
      |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s) - (k i : ℝ)| ≤
        2 * (K : ℝ) * c * a) :
    |(arithRow g P).eval (exactScalarEnv g H (pairConn μ))| ≤
      D * exactScalarEnv g H (pairConn μ) (scalarVar idxW) := by
  have hη0 : 0 ≤ 2 * (K : ℝ) * c * a := mul_nonneg (by positivity) hp.a_pos.le
  have hη1 : 2 * (K : ℝ) * c * a ≤ 1 :=
    (mul_le_mul h2Kc hp.a_lt_one.le hp.a_pos.le zero_le_one).trans_eq (one_mul _)
  have hrow := abs_arithRow_le_of_root_approx hn huse hdeg hsum hs ha hp.a_pos hp.s_pos
    hp.s_le_one hη0 hη1 hK hk_root hk_le hk_close
  refine hrow.trans (mul_le_mul_of_nonneg_right ?_ hW)
  rw [mul_div_cancel_right₀ _ hp.a_pos.ne', ← mul_assoc, mul_assoc _ ((2 * K : ℝ) ^ g),
    ← pow_succ]
  exact harith

private lemma abs_allRows_le {b g : ℕ} {P : PolyList ℕ} {y : ℕ × ℕ → ℝ} {c D : ℝ}
    (hc : 0 ≤ c) (h3c : 3 * c ≤ D) (hW : 0 ≤ y (scalarVar idxW))
    (hcore : ∀ R ∈ fixedCoreRows, |R.eval y| ≤ c * y (scalarVar idxW))
    (hstar : ∀ R ∈ fixedStarRows, |R.eval y| ≤ c * y (scalarVar idxW))
    (hcut : ∀ R ∈ fixedCutRows, |R.eval y| ≤ D * y (scalarVar idxW))
    (hout : ∀ R ∈ dynOutRows b, |R.eval y| ≤ 3 * c * y (scalarVar idxW))
    (harith : |(arithRow g P).eval y| ≤ D * y (scalarVar idxW)) :
    ∀ R ∈ allRows b g P, |R.eval y| ≤ D * y (scalarVar idxW) := by
  have hcD : c ≤ D := (le_mul_of_one_le_left hc (by norm_num : (1 : ℝ) ≤ 3)).trans h3c
  have hsmall := mul_le_mul_of_nonneg_right hcD hW
  intro R hR
  unfold allRows fixedRows at hR
  simp only [List.mem_append, List.mem_singleton] at hR
  rcases hR with (((h | h) | h) | h) | rfl
  · exact (hcore R h).trans hsmall
  · exact (hstar R h).trans hsmall
  · exact hcut R h
  · exact (hout R h).trans (mul_le_mul_of_nonneg_right h3c hW)
  · exact harith

private lemma complete_of_bounded_root {n b g K : ℕ} (hg : 1 ≤ g)
    (hn : b + siteMainOverhead ≤ n) {P : PolyList ℕ}
    (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g) (hK : 1 ≤ K)
    {k : ℕ → ℕ} (hk_root : P.eval (fun i => (k i : ℤ)) = 0) (hk_le : ∀ i < b, k i ≤ K)
    (thresh : Fin b → Fin (K + 1)) (hthresh : ∀ i : Fin b, k i = 1 + (thresh i).val) :
    ∃ μ ∈ siteLaws (Fin n), (sitePairEquationPoly (b, g, P)).eval (pairConn μ) < 0 := by
  have hn_ov : siteMainOverhead ≤ n := (Nat.le_add_left _ _).trans hn
  let H : ℤ := 1 + (P.coeffSum : ℤ)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Int.natCast_nonneg _)
  let s := (K : ℝ)⁻¹
  have hs0 : 0 < s := inv_pos.2 (Nat.cast_pos.2 hK)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  obtain ⟨D, c, hD, hc_pos, h3c, hcut, harith, h2Kc⟩ :=
    exists_row_tolerance (allRows b g P).length g K P
  have hxy : outPortX0 ≠ outPortY0 := by decide
  obtain ⟨a₀, ha₀, hreal_ruler⟩ := exists_ruler_realization K hK hxy rfl thresh hc_pos
  obtain ⟨x, hx0, hx1, hp, ha_le_a₀, h100a⟩ := exists_small_ruler_input hg hH hs0 hs1 hc_pos ha₀
  let a := exactA g H s x
  have ha0 : 0 < a := hp.a_pos
  have hac : a ≤ c := (le_mul_of_one_le_left ha0.le (by norm_num : (1 : ℝ) ≤ 100)).trans h100a
  obtain ⟨_, hrcb, _, hce_x, hce_y⟩ := hreal_ruler ha0 ha_le_a₀
  -- Construct `G'`, `f'`, `p'`, `μ'`
  let sd := siteMainStarData n hn_ov (a ^ 2000)
  have hpS := starParams_siteMainStarData hn_ov hp
  let G₀ := baseNet hn thresh
  let G' := cleanStarNet hpS.h_pos sd G₀ baseEmb
  let f' := cleanStarEmb sd (baseEmb (K := K))
  let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
  let μ' := G'.termLaw f' p'
  have hreal_star := cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)
  have hμ'_mem : μ' ∈ siteLaws (Fin n) := by
    rw [siteLaws_eq_hyperLaws]
    exact G'.termLaw_mem_hyperLaws f' hreal_star.1
  obtain ⟨henv, hs_val, hx_val, hgates0⟩ :=
    scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  let y := exactScalarEnv g H (pairConn μ')
  have ha : a = exactA g H (pairConn μ' (scalarVar idxS)) (pairConn μ' (scalarVar idxX)) := by
    rw [hs_val, hx_val]
  have hW_pos : 0 < y (scalarVar idxW) := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ') (by unfold idxW siteMainUsedScalars; omega),
      exactScalarVal_idxW, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos ha0) g) (pow_pos ha0 siteMainM)
  have hsum := G'.sum_termLaw_eq_one f' p'
  have hcut_bd : ∀ R ∈ fixedCutRows, |R.eval y| ≤ D * y (scalarVar idxW) := by
    have happrox := cutInterpApprox_cleanStar hn thresh hg hH hK hx0 hx1 hp
    have hfac := cut_error_le_of_tolerance hp hac hcut
    intro R hR
    have hrow := fixedCutRows_le_of_rulerCutBounds hn_ov hg hH (G'.termLaw_nonneg f' hreal_star.1)
      hsum hs_val.symm ha hp hc_pos.le hrcb happrox hR
    exact hrow.trans (mul_le_mul_of_nonneg_right hfac hW_pos.le)
  have harith_bd := abs_arithRow_le_of_scaled_output hn huse hdeg hsum hs_val.symm ha hp hc_pos
    h2Kc harith hW_pos.le hK hk_root hk_le fun i hi =>
      abs_scaled_output_sub_root_le hn thresh hg hH hK hx0 hx1 hp h100a hce_x i hi (k i)
        (hthresh ⟨i, hi⟩)
  have hall_rows := abs_allRows_le hc_pos.le h3c hW_pos.le
    (abs_core_rows_le hn thresh hg hH hK hx0 hx1 hp hac)
    (abs_star_rows_le hn thresh hg hH hK hx0 hx1 hp hac) hcut_bd
    (abs_dynOut_rows_le hn thresh hg hH hK hx0 hx1 hp h100a hce_x hce_y) harith_bd
  refine ⟨μ', hμ'_mem, ?_⟩
  rw [← henv]
  exact negative_of_row_bounds hg hD hW_pos (by rw [henv]; exact hgates0) hall_rows

/-- **Completeness of `sitePairEquationPoly`**:
for `1 ≤ b`, `b + 276000 ≤ n`, `P : PolyList ℕ` with `P.UsesOnly {i | i < b}` and `P.degree ≤ g`,
if `P.HasPosRoot` then there exists `μ ∈ siteLaws (Fin n)` strictly violating
`sitePairEquationPoly (b, g, P)`. -/
theorem complete_sitePairEquationPoly {n b g : ℕ} (hb : 1 ≤ b)
    (hn : b + siteMainOverhead ≤ n) {P : PolyList ℕ}
    (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    (hroot : P.HasPosRoot) :
    ∃ μ ∈ siteLaws (Fin n), (sitePairEquationPoly (b, g, P)).eval (pairConn μ) < 0 := by
  by_cases hg0 : g = 0
  · subst g
    exact complete_sitePairEquationPoly_zero hdeg hroot
  obtain ⟨k, hk_pos, hk_root⟩ := hroot
  let K := (range b).sup k
  have hk_le : ∀ i < b, k i ≤ K := fun i hi => le_sup (f := k) (mem_range.2 hi)
  have hK : 1 ≤ K := (hk_pos 0).trans_le (hk_le 0 hb)
  let thresh : Fin b → Fin (K + 1) := fun i =>
    ⟨k i - 1, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hk_le i i.isLt))⟩
  exact complete_of_bounded_root (Nat.pos_of_ne_zero hg0) hn huse hdeg hK hk_root hk_le thresh
    fun i => (Nat.add_sub_of_le (hk_pos i)).symm

end Percolation.SiteMain
