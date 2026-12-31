/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.List
public import ComputableAnalysis.Computability.Real.Bounds
public import ComputableAnalysis.Computability.Real.Comparison
public import PosetLaws.Syntax.PolyList
public import PosetLaws.Undecidability.Wildness.Compute
public import Percolation.Undecidability.Codes

/-!
# Consequences of computable compactness

Outline: `GUIDE.md` §10.2. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3.

Let `K` be a computably compact set of vectors on a finite type `P` (`IsComputablyCompact`): it
is compact and a computable net lists, for each `j`, rational vectors of `K` within total
variation `1 / (j + 1)` of every vector of `K`. Then:

* the rational vectors outside `K` form a computably enumerable set
  (`IsComputablyCompact.rePred_notMem`): a vector outside the closed set `K` is, at some
  accuracy, farther than the accuracy from every vector of the net, an exact test in `ℚ`
  (`RatVec.tvDistRat`);
* the minimum of an integer polynomial on `K` is a computable real, uniformly in the polynomial
  (`IsComputablyCompact.computableRealOn_sInf`): the entries of `K` are bounded by
  `B = 2 + max` of the entries of the net at accuracy `1`, a polynomial is Lipschitz with the
  constant `PolyList.lipBound Q B` in the sup norm on such vectors
  (`PolyList.abs_eval_sub_eval_le`), and the sup norm is at most twice the total variation, so
  the minimum over the `j`-th net is within `2 · lipBound / (j + 1)` of the minimum on `K`
  (`sInf_eval_mem_Icc_listMin`, `computableRealOn_of_mem_Icc_listMin`);
* the polynomials positive on `K`, and those negative somewhere on `K`, form computably
  enumerable sets (`IsComputablyCompact.rePred_forall_pos`,
  `IsComputablyCompact.rePred_exists_neg`);
* one partial computable function decides `0 ≤ Q` on `K` whenever the minimum is not `0`
  (`IsComputablyCompact.exists_partrec_decide_nonneg`), by the same statement for computable reals.

Source: the computability of the law spaces, `decision` (1 ⇒ 4, 1 ⇒ 5) and `alternative`.
-/

@[expose] public section

open Finset Set
open PosetLaws.Laws (tvDist)
open PosetLaws.Undecidability (RatVec)
open PosetLaws

namespace Percolation

/-! ### Polynomials are Lipschitz on bounded vectors -/

section Lipschitz

variable {P : Type*}

/-- A Lipschitz constant in the sup norm of a polynomial `Q` on the vectors with entries bounded by
`B ≥ 1`: `‖Q‖₁ d B ^ (d - 1)`, where `d` is the degree of `Q`. -/
def _root_.PosetLaws.PolyList.lipBound (Q : PolyList P) (B : ℚ) : ℚ :=
  Q.coeffSum * Q.degree * B ^ (Q.degree - 1)

/-- The Lipschitz constant is nonnegative for `B ≥ 0`. -/
theorem _root_.PosetLaws.PolyList.lipBound_nonneg (Q : PolyList P) {B : ℚ} (hB : 0 ≤ B) :
    0 ≤ Q.lipBound B := by
  unfold PolyList.lipBound
  positivity

/-- **A polynomial is Lipschitz on bounded vectors**: if the entries of `x` and `y` are bounded
by `B ≥ 1` and differ by at most `δ`, the values differ by at most `lipBound Q B * δ`. -/
theorem _root_.PosetLaws.PolyList.abs_eval_sub_eval_le (Q : PolyList P) {B : ℚ} (hB : 1 ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) {x y : P → ℝ} (hx : ∀ a, |x a| ≤ B) (hy : ∀ a, |y a| ≤ B)
    (hxy : ∀ a, |x a - y a| ≤ δ) :
    |Q.eval x - Q.eval y| ≤ Q.lipBound B * δ := by
  simpa [PolyList.lipBound] using PolyList.UsesOnly.abs_eval_sub_le (S := Set.univ) (Q := Q)
    (fun _ _ _ _ => Set.mem_univ _) le_rfl (by exact_mod_cast hB) hδ (fun a _ => hx a)
    (fun a _ => hy a) fun a _ => hxy a

end Lipschitz

/-! ### Bounds of the entries near a list of rational vectors -/

section RatVec

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A bound on the entries of the vectors near the vectors of a list: `2` plus the largest
`supAbs`. -/
noncomputable def entryBound (l : List (RatVec P)) : ℚ :=
  2 + (l.map RatVec.supAbs).foldr max 0

/-- The bound is at least `2`. -/
theorem two_le_entryBound (l : List (RatVec P)) : 2 ≤ entryBound l :=
  le_add_of_nonneg_right <| by induction l <;> simp_all [le_max_iff]

/-- A vector within total variation `1` of a vector of the list has entries bounded by
`entryBound`. -/
theorem abs_le_entryBound {l : List (RatVec P)} {x : P → ℝ} {r : RatVec P} (hr : r ∈ l)
    (hx : tvDist x r.toFun ≤ 1) (a : P) : |x a| ≤ entryBound l := by
  have h1 := PosetLaws.Laws.abs_sub_le_two_mul_tvDist x r.toFun a
  have h2 := r.abs_toFun_le_supAbs a
  have h3 : ((r.supAbs : ℚ) : ℝ) ≤ (((l.map RatVec.supAbs).foldr max 0 : ℚ) : ℝ) :=
    Rat.cast_le.2 (List.le_max_of_le' 0 (List.mem_map.2 ⟨r, hr, rfl⟩) le_rfl)
  have h4 := abs_sub_abs_le_abs_sub (x a) (r.toFun a)
  simp only [entryBound, Rat.cast_add, Rat.cast_ofNat]
  linarith

end RatVec

/-! ### The minimum from a net -/

section Net

variable {P : Type*} [Fintype P] {K : Set (P → ℝ)} {Q : PolyList P} {β : Type*} {l : List β}
  {v : β → P → ℝ} {w : β → ℚ} {ε : ℝ} {B : ℚ}

/-- **The minimum from a net.** Let the vectors `v r`, `r ∈ l`, lie in the nonempty compact set `K`
and come within total variation `ε` of every vector of `K`, and let the entries of the vectors of
`K` be bounded by `B ≥ 1`. Then the minimum of `Q` on `K` is at most the least of the values `w r`
of `Q` at the vectors `v r`, and it is less by at most `2 ε lipBound Q B`. -/
theorem sInf_eval_mem_Icc_listMin (hK : IsCompact K) (hne : K.Nonempty)
    (hw : ∀ r ∈ l, (w r : ℝ) = Q.eval (v r)) (hl : ∀ r ∈ l, v r ∈ K)
    (hd : ∀ μ ∈ K, ∃ r ∈ l, tvDist μ (v r) ≤ ε) (hB₁ : 1 ≤ B) (hB : ∀ μ ∈ K, ∀ a, |μ a| ≤ B) :
    sInf (Q.eval '' K) ∈
      Set.Icc ((Rat.listMin (l.map w) : ℝ) - 2 * Q.lipBound B * ε) (Rat.listMin (l.map w)) := by
  constructor
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨r, hr, hr'⟩ := hd μ hμ
    have h₀ : 0 ≤ tvDist μ (v r) :=
      div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) zero_le_two
    have h₁ := (abs_le.1 (Q.abs_eval_sub_eval_le hB₁ (mul_nonneg zero_le_two h₀) (hB μ hμ)
      (hB _ (hl r hr)) (PosetLaws.Laws.abs_sub_le_two_mul_tvDist μ (v r)))).1
    have h₂ : (Rat.listMin (l.map w) : ℝ) ≤ Q.eval (v r) := by
      rw [← hw r hr]
      exact Rat.cast_le.2 (Rat.listMin_le (List.mem_map_of_mem hr))
    have h₃ : (0 : ℝ) ≤ Q.lipBound B :=
      Rat.cast_nonneg.2 (Q.lipBound_nonneg (zero_le_one.trans hB₁))
    linarith [mul_le_mul_of_nonneg_left hr' h₃]
  · obtain ⟨μ, hμ⟩ := hne
    obtain ⟨r₀, hr₀, -⟩ := hd μ hμ
    obtain ⟨r, hr, h⟩ :=
      List.mem_map.1 (Rat.listMin_mem (List.ne_nil_of_mem (List.mem_map_of_mem hr₀)))
    rw [← h, hw r hr]
    exact csInf_le (hK.image Q.continuous_eval).bddBelow (mem_image_of_mem _ (hl r hr))

/-- **Minima from nets are computable.** Let one algorithm list for every instance `a` and every
accuracy `j` finitely many rational vectors, and let the number `m a` differ from the least value of
the polynomial `Q a` at these vectors by at most `2 lipBound (Q a) B / (j + 1)`. Then the numbers
`m a` are uniformly computable. -/
theorem computableRealOn_of_mem_Icc_listMin {α N : Type*} [Primcodable α] [Primcodable N]
    [DecidableEq N] {s : Set α} {m : α → ℝ} {net : α → ℕ → List (RatVec N)} (hnet : Computable₂ net)
    {Q : α → PolyList N} (hQ : Computable Q)
    (h : ∀ a ∈ s, ∀ j : ℕ, m a ∈ Set.Icc
      ((Rat.listMin ((net a j).map fun q => (Q a).eval q.toRatFun) : ℝ) -
        2 * (Q a).lipBound B * (1 / (j + 1)))
      (Rat.listMin ((net a j).map fun q => (Q a).eval q.toRatFun))) :
    ComputableRealOn m s := by
  let u : α → ℕ → ℚ := fun a j => Rat.listMin ((net a j).map fun q => (Q a).eval q.toRatFun)
  have hu : Computable₂ u := Primrec.rat_listMin.to_comp.comp (Computable.list_map hnet
    (PolyList.primrec₂_eval_toRatFun.to_comp.comp (hQ.comp (Computable.fst.comp Computable.fst))
      Computable.snd).to₂)
  have hL : Computable fun a => 2 * (Q a).lipBound B := by
    have h₁ : Primrec fun Q : PolyList N => 2 * Q.lipBound B := by
      unfold PolyList.lipBound
      primrec
    exact h₁.to_comp.comp hQ
  have hD : Computable fun x : α × ℕ => (x.2 : ℚ) + 1 :=
    (Primrec.rat_add.comp (Primrec.rat_natCast.comp Primrec.snd) (Primrec.const 1)).to_comp
  refine ComputableRealOn.of_bounds (l := fun a j => u a j - 2 * (Q a).lipBound B / (j + 1))
    (Primrec.rat_sub.to_comp.comp hu (Primrec.rat_div.to_comp.comp (hL.comp Computable.fst) hD)) hu
    (fun a ha j => le_trans (le_of_eq ?_) (h a ha j).1) (fun a ha j => (h a ha j).2) fun a k => ?_
  · push_cast
    ring
  · obtain ⟨j, hj⟩ := exists_nat_gt (2 * (Q a).lipBound B * 2 ^ k)
    refine ⟨j, ?_⟩
    rw [sub_sub_cancel, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

end Net

/-! ### Consequences of computable compactness -/

namespace IsComputablyCompact

variable {P : Type*} [Fintype P] [DecidableEq P] [Primcodable P] {K : Set (P → ℝ)}

omit [Primcodable P] in
/-- For a set approximated by the vectors of a net, a vector lies outside the closed set iff, at
some accuracy, it is farther than the accuracy from every vector of the net. -/
theorem notMem_iff_exists_forall_lt {net : ℕ → List (RatVec P)} (hK : IsClosed K)
    (hnet : ∀ j, (∀ r ∈ net j, r.toFun ∈ K) ∧
      ∀ μ ∈ K, ∃ r ∈ net j, tvDist μ r.toFun ≤ 1 / (j + 1)) (x : P → ℝ) :
    x ∉ K ↔ ∃ j : ℕ, ∀ r ∈ net j, 1 / ((j : ℝ) + 1) < tvDist x r.toFun := by
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨j, fun r hr => ?_⟩
    have hrU : r.toFun ∉ Metric.ball x ε := fun hb => hball hb ((hnet j).1 r hr)
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hrU
    push Not at hrU
    obtain ⟨a, ha⟩ := hrU
    rw [Real.dist_eq, abs_sub_comm] at ha
    have h2 := PosetLaws.Laws.abs_sub_le_two_mul_tvDist x r.toFun a
    linarith
  · rintro ⟨j, hj⟩ hx
    obtain ⟨r, hr, hd⟩ := (hnet j).2 x hx
    exact absurd hd (not_le.2 (hj r hr))

/-- **Rational nonmembership in a computably compact set is computably enumerable.** -/
theorem rePred_notMem (hK : IsComputablyCompact K) : REPred fun q : RatVec P => q.toFun ∉ K := by
  obtain ⟨hKc, net, hc, hnet⟩ := hK
  have hf : Primrec fun y : (RatVec P × ℕ) × RatVec P => 1 / (((y.1.2 : ℕ) : ℚ) + 1) :=
    Primrec.rat_div.comp (Primrec.const 1)
      (Primrec.rat_add.comp (Primrec.rat_natCast.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const 1))
  have hg : Primrec fun y : (RatVec P × ℕ) × RatVec P => y.1.1.tvDistRat y.2 :=
    RatVec.primrec₂_tvDistRat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hin : REPred fun y : (RatVec P × ℕ) × RatVec P =>
      1 / (((y.1.2 : ℕ) : ℚ) + 1) < y.1.1.tvDistRat y.2 :=
    (PrimrecRel.comp Primrec.rat_lt hf hg).computablePred.to_re
  have hall : REPred fun a : RatVec P × ℕ =>
      ∀ r ∈ net a.2, 1 / ((a.2 : ℚ) + 1) < a.1.tvDistRat r :=
    REPred.forall_mem_list (L := fun a : RatVec P × ℕ => net a.2) (hc.comp Computable.snd)
      (p := fun a b => 1 / ((a.2 : ℚ) + 1) < a.1.tvDistRat b) hin
  have key : ∀ q : RatVec P, q.toFun ∉ K ↔
      ∃ j : ℕ, ∀ r ∈ net j, 1 / ((j : ℚ) + 1) < q.tvDistRat r := by
    intro q
    rw [notMem_iff_exists_forall_lt hKc.isClosed hnet q.toFun]
    refine exists_congr fun j => forall₂_congr fun r _ => ?_
    rw [← RatVec.cast_tvDistRat]
    have hc : ((1 / ((j : ℚ) + 1) : ℚ) : ℝ) = 1 / ((j : ℝ) + 1) := by push_cast; ring
    rw [← hc, Rat.cast_lt]
  exact REPred.of_eq (REPred.exists (p := fun (q : RatVec P) (j : ℕ) =>
    ∀ r ∈ net j, 1 / ((j : ℚ) + 1) < q.tvDistRat r) hall) fun q => (key q).symm

omit [Primcodable P] in
/-- The vectors of a computably compact set have entries bounded by the `entryBound` of the
first net. -/
theorem abs_le_entryBound_net {net : ℕ → List (RatVec P)}
    (hnet : ∀ j, (∀ r ∈ net j, r.toFun ∈ K) ∧
      ∀ μ ∈ K, ∃ r ∈ net j, tvDist μ r.toFun ≤ 1 / (j + 1)) {μ : P → ℝ} (hμ : μ ∈ K) (a : P) :
    |μ a| ≤ entryBound (net 0) := by
  obtain ⟨r, hr, hd⟩ := (hnet 0).2 μ hμ
  exact abs_le_entryBound hr (by simpa using hd) a

/-- **The minimum of a polynomial on a computably compact set is computable**, uniformly in the
polynomial. -/
theorem computableRealOn_sInf (hK : IsComputablyCompact K) :
    ComputableRealOn (fun Q : PolyList P => sInf (Q.eval '' K)) Set.univ := by
  obtain ⟨hKc, net, hc, hnet⟩ := hK
  refine computableRealOn_of_mem_Icc_listMin (B := entryBound (net 0)) (net := fun _ => net)
    (hc.comp Computable.snd).to₂ Computable.id fun Q _ j => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have h₀ : net j = [] := List.eq_nil_iff_forall_not_mem.2 (hnet j).1
    have h₁ := Rat.cast_nonneg (K := ℝ).2 (Q.lipBound_nonneg
      (zero_le_two.trans (two_le_entryBound (net 0))))
    simpa [h₀] using mul_nonneg (mul_nonneg zero_le_two h₁) (by positivity : 0 ≤ ((j : ℝ) + 1)⁻¹)
  · exact sInf_eval_mem_Icc_listMin hKc hne (fun r _ => Q.cast_eval_toRatFun r) (hnet j).1
      (hnet j).2 (one_le_two.trans (two_le_entryBound _)) fun _ => abs_le_entryBound_net hnet

/-- **Violation on a computably compact set is computably enumerable.** -/
theorem rePred_exists_neg (hK : IsComputablyCompact K) :
    REPred fun Q : PolyList P => ∃ μ ∈ K, Q.eval μ < 0 := by
  obtain ⟨p, hp, hpf⟩ := hK.computableRealOn_sInf.rePred_lt_ratCast
  refine (hp.preimage (Computable.id.pair (Computable.const (0 : ℚ)))).of_eq fun Q => ?_
  refine (hpf Q (Set.mem_univ _) 0).trans ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Rat.cast_zero, csInf_lt_iff (hK.1.bddBelow_image (PolyList.continuous_eval Q).continuousOn)
      (hne.image _), exists_mem_image]

/-- **Positivity on a computably compact set is computably enumerable.** -/
theorem rePred_forall_pos (hK : IsComputablyCompact K) :
    REPred fun Q : PolyList P => ∀ μ ∈ K, 0 < Q.eval μ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have hc : ComputablePred fun _ : PolyList P => True :=
      ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const true, by funext; simp⟩
    exact REPred.of_eq hc.to_re fun Q => by simp
  · obtain ⟨p, hp, hpf⟩ := hK.computableRealOn_sInf.rePred_pos
    refine hp.of_eq fun Q => ?_
    exact (hpf Q (Set.mem_univ _)).trans
      (hK.1.lt_sInf_iff_of_continuous hne (PolyList.continuous_eval Q).continuousOn 0)

/-- **Nonnegativity on a computably compact set is decidable on the promise** that the minimum is
not `0`: one partial computable function answers correctly for every such polynomial. -/
theorem exists_partrec_decide_nonneg (hK : IsComputablyCompact K) :
    ∃ d : PolyList P →. Bool, Partrec d ∧ ∀ Q : PolyList P, sInf (Q.eval '' K) ≠ 0 →
      ∃ b ∈ d Q, (b = true ↔ ∀ μ ∈ K, 0 ≤ Q.eval μ) := by
  obtain ⟨d, hd, h⟩ := hK.computableRealOn_sInf.exists_partrec_decide_nonneg
  refine ⟨d, hd, fun Q hQ => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h Q (Set.mem_univ _) hQ
  have hne : K.Nonempty := Set.ne_empty_iff_nonempty.1 fun h => hQ (by simp [h])
  rw [le_csInf_iff (hK.1.bddBelow_image Q.continuous_eval.continuousOn) (hne.image _),
    Set.forall_mem_image] at hb'
  exact ⟨b, hb, hb'⟩

end IsComputablyCompact

end Percolation
