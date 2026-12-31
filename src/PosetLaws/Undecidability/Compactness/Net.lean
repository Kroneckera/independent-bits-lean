/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.CodedPosets
public import PosetLaws.Undecidability.Compactness.RationalTest
public import ComputableAnalysis.Computability.RE

/-!
# The closure of the finite image laws is computably compact

The closure of the finite image laws is computably compact, and rational nonmembership is
computably enumerable (GUIDE.md §7).

Statement in words: given the fair budget in total variation (`FairBudgetTV`), a primitive
recursive function of a poset code `c` of size `m` and of `k` lists the rational laws of the
monotone maps on the fair cube of dimension `N = (2 (k+1) (m+1)²)^(m+1)` (`compactNet`); they
are finite image laws, and every law of `U(P)` is within total variation
`m √(2(m+1)) N^(-1/(m+1)) ≤ 1/(k+1)` of one of them
(`closureComputablyCompactUniform_of_fairBudgetTV`). Given any such net, a rational vector lies
outside the closed set `U(P)` iff, at some accuracy, it is farther than the accuracy from every
vector of the net (`not_mem_closure_iff_exists_tvGap`), an integer test; so the nonmembers form
a computably enumerable set (`rationalNonmemberREUniform_of_closureComputablyCompactUniform`).
A fixed finite poset is order isomorphic to the poset of its code (`posetCodeIso`); laws,
closures and total variation transfer along the isomorphism (`comp_orderIso_mem_closure_iff`,
`tvDist_comp_equiv`), and rational vectors are renumbered by primitive recursive maps
(`RatVec.ofNat`, `RatVec.toNat`), so the uniform statements give the fixed ones
(`closureComputablyCompact_of_closureComputablyCompactUniform`,
`rationalNonmemberRE_of_rationalNonmemberREUniform`).
-/

@[expose] public section

open Primrec PosetLaws.Laws

namespace PosetLaws.Undecidability

/-! ### The net -/

/-- The dimension of the fair cube used for accuracy `1/(k+1)` on a poset of size `m`. -/
def netDim (m k : ℕ) : ℕ :=
  (2 * (k + 1) * (m + 1) ^ 2) ^ (m + 1)

/-- The dimension of the net is primitive recursive. -/
theorem primrec_netDim : Primrec₂ netDim :=
  Primrec.nat_pow.comp (nat_mul.comp (nat_mul.comp (const 2) (succ.comp snd))
    (Primrec.nat_pow.comp (succ.comp fst) (const 2))) (succ.comp fst)

/-- The dimension of the net is large enough for `FairBudgetTV`. -/
theorem two_pow_le_netDim (m k : ℕ) : 2 ^ (m + 1) ≤ netDim m k := by
  unfold netDim
  rw [mul_assoc]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 2 (by positivity)) _

/-- At dimension `netDim m k` the radius of `FairBudgetTV` is at most `1/(k+1)`. -/
theorem netDim_bound (m k : ℕ) :
    (m : ℝ) * √(2 * ((m : ℝ) + 1)) * (netDim m k : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) + 1)) ≤
      1 / ((k : ℝ) + 1) := by
  set β : ℝ := 2 * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 with hβ
  have hβpos : 0 < β := by positivity
  have hN : (netDim m k : ℝ) = β ^ (m + 1) := by
    rw [hβ, netDim, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_succ, Nat.cast_succ]
  have hpow : (netDim m k : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) + 1)) = β⁻¹ := by
    have h1 : ((m + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m : ℝ) + 1)) = -1 := by
      push_cast
      field_simp
    rw [hN, ← Real.rpow_natCast_mul hβpos.le, h1, Real.rpow_neg_one]
  have hs : √(2 * ((m : ℝ) + 1)) ≤ 2 * ((m : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ hβpos (by positivity)]
  calc (m : ℝ) * √(2 * ((m : ℝ) + 1)) * ((k : ℝ) + 1)
      ≤ ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1)) * ((k : ℝ) + 1) := by
        gcongr
        linarith
    _ = 1 * β := by
        rw [hβ]
        ring

/-- The net for a poset code and an accuracy `1/(k+1)`: the rational laws of the monotone tables
on the cube of dimension `netDim m k`. -/
def compactNet (x : PosetCode × ℕ) : List (RatVec ℕ) :=
  (((List.range x.1.1).listsOver (2 ^ netDim x.1.1 x.2)).filter
    fun t => decide (TableMono (fun a b => (a, b) ∈ x.1.2) (netDim x.1.1 x.2) t)).map
      (tableVec (netDim x.1.1 x.2))

/-- The net is primitive recursive in the code and the accuracy. -/
theorem primrec_compactNet : Primrec compactNet := by
  have hN : Primrec fun x : PosetCode × ℕ => netDim x.1.1 x.2 :=
    primrec_netDim.comp (fst.comp fst) snd
  -- the digit test of a table `t` at `x`, in the context `(t, x)`
  have hR : PrimrecRel fun (t : List ℕ) (x : PosetCode × ℕ) =>
      TableMono (fun a b => (a, b) ∈ x.1.2) (netDim x.1.1 x.2) t :=
    (primrecPred_tableMono (r := fun (c : PosetCode) (a b : ℕ) => (a, b) ∈ c.2)
      (PrimrecRel.list_mem.comp snd (snd.comp fst))).comp
      (((fst.comp snd).pair (hN.comp snd)).pair fst)
  exact list_map ((PrimrecRel.listFilter hR).comp (list_listsOver.comp
      (list_range.comp (fst.comp fst)) (Primrec.nat_pow.comp (const 2) hN)) Primrec.id)
    (primrec_tableVec.comp (hN.comp fst) snd)

/-- The net lists the vectors of the tables that pass the digit test. -/
theorem mem_compactNet {c : PosetCode} {k : ℕ} {q : RatVec ℕ} :
    q ∈ compactNet (c, k) ↔ ∃ t ∈ (List.range c.1).listsOver (2 ^ netDim c.1 k),
      TableMono (fun a b => (a, b) ∈ c.2) (netDim c.1 k) t ∧ tableVec (netDim c.1 k) t = q := by
  simp only [compactNet, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

/-- For a valid code the vectors of the net are finite image laws. -/
theorem onPoset_mem_finiteImageLaws_of_mem_compactNet {c : PosetCode} (h : c.IsPartialOrder)
    {k : ℕ} {q : RatVec ℕ} (hq : q ∈ compactNet (c, k)) :
    q.onPoset c h ∈ finiteImageLaws (c.Poset h) := by
  obtain ⟨t, ht, hm, rfl⟩ := mem_compactNet.1 hq
  obtain ⟨f, hf, rfl⟩ := exists_codedTableOf_eq (h := h) ht hm
  rw [onPoset_tableVec_codedTableOf]
  exact fairImageLaw_mem_finiteImageLaws hf

/-- Every law of `U(P)` is within total variation `1/(k+1)` of a vector of the net. -/
theorem exists_mem_compactNet_tvDist_le (hTV : FairBudgetTV) {c : PosetCode}
    (h : c.IsPartialOrder) (k : ℕ) {v : c.Poset h → ℝ}
    (hv : v ∈ closure (finiteImageLaws (c.Poset h))) :
    ∃ q ∈ compactNet (c, k), tvDist v (q.onPoset c h) ≤ 1 / (k + 1) := by
  obtain ⟨f, hf, -, hd⟩ :=
    hTV (c.Poset h) v hv (netDim c.1 k) (c.card_poset h ▸ two_pow_le_netDim c.1 k)
  refine ⟨tableVec (netDim c.1 k) (codedTableOf f),
    mem_compactNet.2 ⟨_, codedTableOf_mem_listsOver f, tableMono_codedTableOf hf, rfl⟩, ?_⟩
  rw [onPoset_tableVec_codedTableOf, tvDist_comm]
  rw [c.card_poset] at hd
  exact hd.trans (netDim_bound c.1 k)

/-- **The closure is computably compact, uniformly in the poset**, given the fair budget in total
variation. -/
theorem closureComputablyCompactUniform_of_fairBudgetTV (h : FairBudgetTV) :
    ClosureComputablyCompactUniform :=
  ⟨compactNet, primrec_compactNet.to_comp, fun _ hc k =>
    ⟨fun _ hq => onPoset_mem_finiteImageLaws_of_mem_compactNet hc hq,
      fun _ hv => exists_mem_compactNet_tvDist_le h hc k hv⟩⟩

/-! ### Nonmembership is computably enumerable -/

/-- A rational vector lies outside `U(P)` iff, at some accuracy, it is farther than the accuracy
from every vector of the net (the integer test). -/
theorem not_mem_closure_iff_exists_tvGap {net : PosetCode × ℕ → List (RatVec ℕ)}
    (hnet : ∀ (c : PosetCode) (h : c.IsPartialOrder) (k : ℕ),
      (∀ q ∈ net (c, k), q.onPoset c h ∈ finiteImageLaws (c.Poset h)) ∧
        ∀ v ∈ closure (finiteImageLaws (c.Poset h)), ∃ q ∈ net (c, k),
          tvDist v (q.onPoset c h) ≤ 1 / (k + 1))
    (c : PosetCode) (h : c.IsPartialOrder) (q : RatVec ℕ) :
    q.onPoset c h ∉ closure (finiteImageLaws (c.Poset h)) ↔
      ∃ k, ∀ r ∈ net (c, k), TVGap c.1 q r k := by
  constructor
  · intro hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hq
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun r hr => (tvGap_iff c h q r k).2 ?_⟩
    have hrU : r.onPoset c h ∉ Metric.ball (q.onPoset c h) ε := fun hb =>
      hball hb (subset_closure ((hnet c h k).1 r hr))
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hrU
    push Not at hrU
    obtain ⟨a, ha⟩ := hrU
    rw [Real.dist_eq, abs_sub_comm] at ha
    have := abs_sub_le_two_mul_tvDist (q.onPoset c h) (r.onPoset c h) a
    linarith
  · rintro ⟨k, hk⟩ hq
    obtain ⟨r, hr, hd⟩ := (hnet c h k).2 _ hq
    exact absurd hd (not_le.2 ((tvGap_iff c h q r k).1 (hk r hr)))

/-- **Rational nonmembership is computably enumerable, uniformly in the poset**, given the
computable net. -/
theorem rationalNonmemberREUniform_of_closureComputablyCompactUniform
    (h : ClosureComputablyCompactUniform) : RationalNonmemberREUniform := by
  obtain ⟨net, hc, hnet⟩ := h
  -- the test on `((x, k), l)`, `l` the net at `(x.1, k)`
  have hT : Primrec₂ fun (w : ((PosetCode × RatVec ℕ) × ℕ) × List (RatVec ℕ)) (r : RatVec ℕ) =>
      decide (TVGap w.1.1.1.1 w.1.1.2 r w.1.2) := by
    have hz : Primrec fun p : (((PosetCode × RatVec ℕ) × ℕ) × List (RatVec ℕ)) × RatVec ℕ =>
        (((p.1.1.1.1.1, p.1.1.1.2), p.2), p.1.1.2) :=
      (((fst.comp (fst.comp (fst.comp (fst.comp fst)))).pair
        (snd.comp (fst.comp (fst.comp fst)))).pair snd).pair (snd.comp (fst.comp fst))
    exact (primrecPred_tvGap.decide.comp hz :)
  have hG : Primrec fun w : ((PosetCode × RatVec ℕ) × ℕ) × List (RatVec ℕ) =>
      decide w.1.1.1.IsPartialOrder &&
        w.2.all fun r => decide (TVGap w.1.1.1.1 w.1.1.2 r w.1.2) :=
    (Primrec.and.comp (primrecPred_isPartialOrder.decide.comp (fst.comp (fst.comp fst)))
      (list_all snd hT) :)
  refine (ComputablePred.exists_re (p := fun (x : PosetCode × RatVec ℕ) (k : ℕ) =>
      x.1.IsPartialOrder ∧ ∀ r ∈ net (x.1, k), TVGap x.1.1 x.2 r k)
    (ComputablePred.computable_iff.2 ⟨_, hG.to_comp.comp (Computable.id.pair
      (hc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))),
      funext fun z => by simp⟩)).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨k, hx, hk⟩
    exact ⟨hx, (not_mem_closure_iff_exists_tvGap hnet x.1 hx x.2).2 ⟨k, hk⟩⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨k, hk⟩ := (not_mem_closure_iff_exists_tvGap hnet x.1 hx x.2).1 hn
    exact ⟨k, hx, hk⟩

/-! ### A fixed finite poset -/

/-- **The closure is computably compact for a fixed poset**, from the uniform version. -/
theorem closureComputablyCompact_of_closureComputablyCompactUniform
    (h : ClosureComputablyCompactUniform) : ClosureComputablyCompact := by
  obtain ⟨net, hc, hnet⟩ := h
  intro P _ _ _ _ _
  have hP := isPartialOrder_posetCodeOf P
  refine ⟨fun k => (net (posetCodeOf P, k)).map (RatVec.ofNat P), ?_, fun k => ⟨?_, ?_⟩⟩
  · exact (Primrec.list_map Primrec.id (primrec_ratVec_ofNat.comp snd).to₂).to_comp.comp
      (hc.comp ((Computable.const _).pair Computable.id))
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    rw [← onPoset_comp_posetCodeIso]
    exact comp_orderIso_mem_finiteImageLaws _ ((hnet _ hP k).1 q hq)
  · intro v hv
    have hv' : v ∘ (posetCodeIso P).symm ∈ closure (finiteImageLaws ((posetCodeOf P).Poset hP)) :=
      (comp_orderIso_mem_closure_iff (posetCodeIso P)).1 (by
        convert hv using 1
        funext a
        simp)
    obtain ⟨q, hq, hd⟩ := (hnet _ hP k).2 _ hv'
    refine ⟨_, List.mem_map_of_mem hq, ?_⟩
    rw [← tvDist_comp_equiv (posetCodeIso P).toEquiv] at hd
    rw [← onPoset_comp_posetCodeIso]
    convert hd using 2
    funext a
    simp

/-- **Rational nonmembership is computably enumerable for a fixed poset**, from the uniform
version. -/
theorem rationalNonmemberRE_of_rationalNonmemberREUniform
    (h : RationalNonmemberREUniform) : RationalNonmemberRE := by
  intro P _ _ _ _ _
  refine (REPred.preimage (f := fun q => (posetCodeOf P, RatVec.toNat q)) h
    ((Computable.const _).pair primrec_ratVec_toNat.to_comp)).of_eq fun q => Iff.symm ?_
  have key := comp_orderIso_mem_closure_iff (posetCodeIso P)
    (ν := (RatVec.toNat q).onPoset (posetCodeOf P) (isPartialOrder_posetCodeOf P))
  rw [onPoset_toNat_comp_posetCodeIso] at key
  dsimp only
  rw [key]
  exact ⟨fun hn => ⟨isPartialOrder_posetCodeOf P, hn⟩, fun ⟨_, hn⟩ => hn⟩

end PosetLaws.Undecidability
