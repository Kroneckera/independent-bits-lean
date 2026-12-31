/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Comparison
public import PosetLaws.Undecidability.Compactness.Main
public import Percolation.Law.ImageLaws
public import Percolation.Undecidability.Compactness.Consequences
public import Percolation.Undecidability.Compactness.ExplicitLaws
public import Percolation.Undecidability.Decidable.TableValidity

/-!
# Only zero is hard: one algorithm for all ordered sets and all numbers of terminals

Let `K a` be compact sets of laws, for instances `a`, and let one algorithm list for every `a` and
every accuracy finitely many rational laws of `K a` that come close to every law of `K a`
(`IsUniformlyComputablyCompact`). Then one algorithm receives `a` and an integer polynomial `Q` in
the masses and

* computes the minimum of `Q` on `K a`
  (`IsUniformlyComputablyCompact.exists_computableRealOn_sInf`);
* confirms that `Q` is positive on `K a`, and that `Q` is negative somewhere on `K a`
  (`rePred_forall_pos`, `rePred_exists_neg`);
* decides whether `Q` is nonnegative on `K a`, whenever the minimum is not zero
  (`exists_partrec_decide_nonneg`).

This applies to the closure of the laws of increasing functions of independent bits with values in
a finite ordered set `P`, with a code of `P` as input (`isUniformlyComputablyCompact_imageLaws`),
and to the closures of the laws of `n` terminals in networks with hyperedges of at most `k` members
and in all networks, with `n` and `k` as input (`isUniformlyComputablyCompact_rankLaws`,
`isUniformlyComputablyCompact_hyperLaws`; bond networks are the case `k = 2`).

The laws of different instances live on different finite types `P a`. An injective map
`code a : P a → ℕ` numbers the elements, and the algorithms receive `Q` with these numbers in the
place of its variables, `Q.relabel (code a)`. For a fixed set `K` see
`Percolation.Undecidability.Compactness.Consequences`.
-/

@[expose] public section

open Finset Set
open PosetLaws.Laws (tvDist)
open PosetLaws.Undecidability (RatVec PosetCode)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

variable {α : Type*} [Primcodable α] {P : α → Type*} [∀ a, Fintype (P a)]

/-- The sets `K a` of vectors on the finite types `P a` are **uniformly computably compact** for the
instances `a ∈ s`: they are compact, nonempty and consist of vectors with entries in `[-1, 1]`, and
one computable function of `a` and `j` lists finitely many rational vectors on `ℕ` that, read
through the numbering `code a` of `P a`, lie in `K a` and come within total variation `1 / (j + 1)`
of every vector of `K a`. -/
def IsUniformlyComputablyCompact (s : Set α) (code : ∀ a, P a → ℕ) (K : ∀ a, Set (P a → ℝ)) :
    Prop :=
  (∀ a ∈ s, IsCompact (K a) ∧ (K a).Nonempty ∧ ∀ μ ∈ K a, ∀ i, |μ i| ≤ 1) ∧
    ∃ net : α × ℕ → List (RatVec ℕ), Computable net ∧ ∀ a ∈ s, ∀ j : ℕ,
      (∀ q ∈ net (a, j), q.toFun ∘ code a ∈ K a) ∧
        ∀ μ ∈ K a, ∃ q ∈ net (a, j), tvDist μ (q.toFun ∘ code a) ≤ 1 / (j + 1)

namespace IsUniformlyComputablyCompact

variable {s : Set α} {code : ∀ a, P a → ℕ} {K : ∀ a, Set (P a → ℝ)}

omit [Primcodable α] [∀ a, Fintype (P a)] in
/-- Renaming the variables keeps the Lipschitz constant. -/
private theorem lipBound_relabel {P P' : Type*} (f : P → P') (Q : PolyList P) (B : ℚ) :
    (Q.relabel f).lipBound B = Q.lipBound B := by
  have h : (Q.relabel f).coeffSum = Q.coeffSum := by
    simp [PolyList.coeffSum, PolyList.relabel, Function.comp_def]
  rw [PolyList.lipBound, PolyList.lipBound, h, PolyList.degree_relabel]

/-- **The minimum is computable**: one algorithm receives `a` and `Q` and computes the minimum of
`Q` on `K a`. -/
theorem exists_computableRealOn_sInf (hK : IsUniformlyComputablyCompact s code K) :
    ∃ m : α × PolyList ℕ → ℝ,
      ComputableRealOn m {x | ∃ a ∈ s, ∃ Q : PolyList (P a), x = (a, Q.relabel (code a))} ∧
        ∀ a ∈ s, ∀ Q : PolyList (P a), m (a, Q.relabel (code a)) = sInf (Q.eval '' K a) := by
  obtain ⟨hKc, net, hnet, happ⟩ := hK
  -- the least value on the net, and its infimum over all accuracies
  let u : α × PolyList ℕ → ℕ → ℚ := fun x j =>
    Rat.listMin ((net (x.1, j)).map fun q => x.2.eval q.toRatFun)
  have key (a : α) (ha : a ∈ s) (Q : PolyList (P a)) (j : ℕ) : sInf (Q.eval '' K a) ∈
      Set.Icc ((u (a, Q.relabel (code a)) j : ℝ) -
        2 * (Q.relabel (code a)).lipBound 1 * (1 / (j + 1))) (u (a, Q.relabel (code a)) j) := by
    obtain ⟨hc, hne, hbdd⟩ := hKc a ha
    rw [lipBound_relabel]
    exact sInf_eval_mem_Icc_listMin hc hne (fun q _ => by
      rw [PolyList.cast_eval_toRatFun, PolyList.eval_relabel]) (happ a ha j).1 (happ a ha j).2
        le_rfl (by simpa using hbdd)
  have hm (a : α) (ha : a ∈ s) (Q : PolyList (P a)) :
      ⨅ j, (u (a, Q.relabel (code a)) j : ℝ) = sInf (Q.eval '' K a) := by
    have hbdd : BddBelow (range fun j => (u (a, Q.relabel (code a)) j : ℝ)) :=
      ⟨_, forall_mem_range.2 fun j => (key a ha Q j).2⟩
    have hlim : Filter.Tendsto (fun j : ℕ => sInf (Q.eval '' K a) +
        2 * ((Q.relabel (code a)).lipBound 1 : ℝ) * (1 / ((j : ℝ) + 1))) Filter.atTop
          (nhds (sInf (Q.eval '' K a))) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * ((Q.relabel (code a)).lipBound 1 : ℝ)) |>.const_add (sInf (Q.eval '' K a))
    exact le_antisymm (ge_of_tendsto' hlim fun j => (ciInf_le hbdd j).trans
      (sub_le_iff_le_add.1 (key a ha Q j).1)) (le_ciInf fun j => (key a ha Q j).2)
  refine ⟨fun x => ⨅ j, (u x j : ℝ), computableRealOn_of_mem_Icc_listMin
    (B := 1) (net := fun x j => net (x.1, j)) (hnet.comp ((Computable.fst.comp Computable.fst).pair
      Computable.snd)).to₂ Computable.snd ?_, hm⟩
  rintro _ ⟨a, ha, Q, rfl⟩ j
  rw [hm a ha Q]
  exact key a ha Q j

/-- **Violations are confirmed**: one algorithm receives `a` and `Q` and stops if and only if `Q` is
negative at some vector of `K a`. -/
theorem rePred_exists_neg (hK : IsUniformlyComputablyCompact s code K) :
    ∃ p : α × PolyList ℕ → Prop, REPred p ∧ ∀ a ∈ s, ∀ Q : PolyList (P a),
      p (a, Q.relabel (code a)) ↔ ∃ μ ∈ K a, Q.eval μ < 0 := by
  obtain ⟨m, hm, hmQ⟩ := hK.exists_computableRealOn_sInf
  obtain ⟨p, hp, hpm⟩ := hm.rePred_lt_ratCast
  refine ⟨fun x => p (x, 0), hp.preimage (Computable.id.pair (Computable.const 0)),
    fun a ha Q => ?_⟩
  obtain ⟨hc, hne, -⟩ := hK.1 a ha
  refine (hpm _ ⟨a, ha, Q, rfl⟩ 0).trans ?_
  rw [hmQ a ha Q, Rat.cast_zero, csInf_lt_iff (hc.image Q.continuous_eval).bddBelow
    (hne.image _), exists_mem_image]

/-- **Positivity is confirmed**: one algorithm receives `a` and `Q` and stops if and only if `Q` is
positive on `K a`. -/
theorem rePred_forall_pos (hK : IsUniformlyComputablyCompact s code K) :
    ∃ p : α × PolyList ℕ → Prop, REPred p ∧ ∀ a ∈ s, ∀ Q : PolyList (P a),
      p (a, Q.relabel (code a)) ↔ ∀ μ ∈ K a, 0 < Q.eval μ := by
  obtain ⟨m, hm, hmQ⟩ := hK.exists_computableRealOn_sInf
  obtain ⟨p, hp, hpm⟩ := hm.rePred_pos
  refine ⟨p, hp, fun a ha Q => ?_⟩
  obtain ⟨hc, hne, -⟩ := hK.1 a ha
  rw [hpm _ ⟨a, ha, Q, rfl⟩, hmQ a ha Q]
  exact hc.lt_sInf_iff_of_continuous hne Q.continuous_eval.continuousOn 0

/-- **Only zero is hard**: one algorithm receives `a` and `Q` and gives the right answer to the
question whether `Q` is nonnegative on `K a`, whenever the minimum of `Q` on `K a` is not zero. -/
theorem exists_partrec_decide_nonneg (hK : IsUniformlyComputablyCompact s code K) :
    ∃ d : α × PolyList ℕ →. Bool, Partrec d ∧ ∀ a ∈ s, ∀ Q : PolyList (P a),
      sInf (Q.eval '' K a) ≠ 0 →
        ∃ b ∈ d (a, Q.relabel (code a)), (b = true ↔ ∀ μ ∈ K a, 0 ≤ Q.eval μ) := by
  obtain ⟨m, hm, hmQ⟩ := hK.exists_computableRealOn_sInf
  obtain ⟨d, hd, hdm⟩ := hm.exists_partrec_decide_nonneg
  refine ⟨d, hd, fun a ha Q h0 => ?_⟩
  obtain ⟨hc, hne, -⟩ := hK.1 a ha
  obtain ⟨b, hb, hbm⟩ := hdm _ ⟨a, ha, Q, rfl⟩ (by rwa [hmQ a ha Q])
  refine ⟨b, hb, hbm.trans ?_⟩
  rw [hmQ a ha Q, le_csInf_iff (hc.image Q.continuous_eval).bddBelow (hne.image _),
    forall_mem_image]

end IsUniformlyComputablyCompact

/-! ### Laws -/

/-- Vectors in the closure of the image laws have entries of absolute value at most one. -/
private theorem abs_le_one_of_mem_closure {P : Type*} [PartialOrder P] [Finite P]
    [MeasurableSpace P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P)) (a : P) : |ν a| ≤ 1 := by
  classical
  have := Fintype.ofFinite P
  have h0 := PosetLaws.Laws.nonneg_of_mem_closure hν
  rw [abs_of_nonneg (h0 a), ← PosetLaws.Laws.sum_eq_one_of_mem_closure hν]
  exact Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a)

/-- Laws of networks with hyperedges of at most `k` members exist. -/
private theorem rankLaws_nonempty (n k : ℕ) : (rankLaws (Fin n) k).Nonempty :=
  (randomRankLaws_nonempty _ k 0).mono (randomRankLaws_subset_rankLaws _ k 0)

/-- **Networks with hyperedges of bounded size**: the closures of the laws of `n` terminals in
networks with hyperedges of at most `k` members are uniformly computably compact, with `(n, k)` as
input. For `k = 2` these are the bond networks. -/
theorem isUniformlyComputablyCompact_rankLaws :
    IsUniformlyComputablyCompact (P := fun x : ℕ × ℕ => Setoid (Fin x.1)) Set.univ
      (fun _ => partitionCode) fun x => closure (rankLaws (Fin x.1) x.2) := by
  obtain ⟨⟨net, hnet, happ⟩, -⟩ := lawSpacesComputablyCompact
  refine ⟨fun x _ => ⟨isCompact_closure_of_subset_hyperLaws (rankLaws_subset_hyperLaws _ _),
    (rankLaws_nonempty _ _).closure, fun μ hμ => abs_le_one_of_mem_closure
      (closure_mono ((rankLaws_subset_hyperLaws _ _).trans
        (hyperLaws_subset_finiteImageLaws _)) hμ)⟩, fun y => net (y.1.1, y.1.2, y.2),
    hnet.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp
      Computable.fst).pair Computable.snd)), fun x _ j => ?_⟩
  exact ⟨fun q hq => subset_closure ((happ x.1 x.2 j).1 q hq), (happ x.1 x.2 j).2⟩

/-- **All networks**: the closures of the laws of `n` terminals in networks are uniformly computably
compact, with `n` as input. -/
theorem isUniformlyComputablyCompact_hyperLaws :
    IsUniformlyComputablyCompact (P := fun n : ℕ => Setoid (Fin n)) Set.univ
      (fun _ => partitionCode) fun n => closure (hyperLaws (Fin n)) := by
  obtain ⟨-, net, hnet, happ⟩ := lawSpacesComputablyCompact
  refine ⟨fun n _ => ⟨isCompact_closure_of_subset_hyperLaws subset_rfl,
    ((rankLaws_nonempty n 0).mono (rankLaws_subset_hyperLaws _ _)).closure,
    fun μ hμ => abs_le_one_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws _) hμ)⟩,
    net, hnet, fun n _ j => ?_⟩
  exact ⟨fun q hq => subset_closure ((happ n j).1 q hq), (happ n j).2⟩

/-- **Image laws**: the closures of the laws of increasing functions of finitely many independent
bits with values in a nonempty finite ordered set are uniformly computably compact, with a code of
the ordered set as input. -/
theorem isUniformlyComputablyCompact_imageLaws :
    IsUniformlyComputablyCompact (P := fun c : PosetCode => Fin c.1)
      {c | c.IsPartialOrder ∧ c.1 ≠ 0} (fun _ => Fin.val)
        fun c => {ν | ∃ h : c.IsPartialOrder, ν ∈ closure (finiteImageLaws (c.Poset h))} := by
  obtain ⟨net, hnet, happ⟩ := PosetLaws.Undecidability.closureComputablyCompactUniform
  refine ⟨fun c ⟨h, h0⟩ => ?_, net, hnet, fun c ⟨h, _⟩ j => ?_⟩
  · -- the validity of the code is a proposition, so the set is the closure for the given proof
    have hset : {ν : Fin c.1 → ℝ | ∃ h : c.IsPartialOrder,
        ν ∈ closure (finiteImageLaws (c.Poset h))} = closure (finiteImageLaws (c.Poset h)) :=
      Set.ext fun ν => ⟨fun ⟨_, hν⟩ => hν, fun hν => ⟨h, hν⟩⟩
    have hne : (finiteImageLaws (c.Poset h)).Nonempty :=
      ⟨_, PosetLaws.Laws.pi_single_mem_finiteImageLaws (P := c.Poset h)
        (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin c.1)⟩
    refine ⟨?_, ?_, fun μ ⟨h', hμ⟩ => abs_le_one_of_mem_closure (P := c.Poset h') hμ⟩
    · beta_reduce
      rw [hset]
      exact PosetLaws.Laws.isCompact_closure_finiteImageLaws (c.Poset h)
    · beta_reduce
      rw [hset]
      exact hne.closure
  · exact ⟨fun q hq => ⟨h, subset_closure ((happ c h j).1 q hq)⟩,
      fun μ ⟨_, hμ⟩ => (happ c h j).2 μ hμ⟩

end Percolation
