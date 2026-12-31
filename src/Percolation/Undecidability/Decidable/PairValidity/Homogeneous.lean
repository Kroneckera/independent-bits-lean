/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Decision.Main
public import Percolation.Law.SmallPairVector
public import Percolation.Undecidability.Decidable.TableValidity

/-!
# Homogeneous pair inequalities on the nonnegative orthant

See `GUIDE.md` §10, pair inequalities. The readings use increasing pairs of natural
labels, padded by zero outside the terminal set.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

/-- The padded reading of any probability vector has values in the unit interval. -/
theorem pairConn_mem_Icc {n : ℕ} {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ simplex (Setoid (Fin n))) (e : ℕ × ℕ) : pairConn μ e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pairConn
  split_ifs
  · exact ⟨lawProb_nonneg hμ.1 _, lawProb_le_one hμ.1 hμ.2 _⟩
  · exact ⟨le_rfl, zero_le_one⟩

section Homogeneous

/-- Scaling all inputs of a `d`-homogeneous polynomial multiplies its value by `ε ^ d`. -/
theorem _root_.PosetLaws.PolyList.IsHomogeneous.eval_smul {σ : Type*} {Q : PolyList σ}
    {d : ℕ} (hQ : Q.IsHomogeneous d)
    (ε : ℝ) (x : σ → ℝ) : Q.eval (fun e => ε * x e) = ε ^ d * Q.eval x := by
  induction Q with
  | nil => simp
  | cons t Q ih =>
    have hcons : t.2.length = d ∧ PolyList.IsHomogeneous d Q :=
      ⟨hQ t List.mem_cons_self, fun s hs => hQ s (List.mem_cons_of_mem _ hs)⟩
    rw [PolyList.eval_cons, PolyList.eval_cons, ih hcons.2, mul_add]
    congr 1
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, hcons.1]
    ring

/-- **Homogeneous pair validity equals orthant nonnegativity.** For any class `K` between
`bondLaws (Fin n)` and `simplex (Setoid (Fin n))`, a homogeneous polynomial in
the off-diagonal pair probabilities of `Fin n` is nonnegative on `K` iff it is nonnegative on the
entire nonnegative orthant. -/
theorem forall_nonneg_pairConn_iff_orthant_of_isHomogeneous {n d : ℕ}
    {K : Set (Setoid (Fin n) → ℝ)} (h₁ : bondLaws (Fin n) ⊆ K)
    (h₂ : K ⊆ simplex (Setoid (Fin n))) {Q : PolyList (ℕ × ℕ)}
    (hL : UsesLabels n Q) (hH : Q.IsHomogeneous d) :
    (∀ μ ∈ K, 0 ≤ Q.eval (pairConn μ)) ↔
      ∀ x : ℕ × ℕ → ℝ, (∀ i j, i < j → j < n → 0 ≤ x (i, j)) → 0 ≤ Q.eval x := by
  constructor
  · intro hvalid x hx
    -- Approximate `x` by strictly positive vectors `x + δ` and pass to `δ → 0⁺`.
    have hpos : ∀ δ : ℝ, 0 < δ → 0 ≤ Q.eval (fun e => x e + δ) := fun δ hδ => by
      obtain ⟨ε, hε, μ, hμ, hμeq⟩ := exists_mem_bondLaws_pairConn_eq_smul n
        (x := fun e => x e + δ) fun i j hij hjn => add_pos_of_nonneg_of_pos (hx i j hij hjn) hδ
      have hval : 0 ≤ Q.eval (pairConn μ) := hvalid μ (h₁ hμ)
      have hcongr : Q.eval (pairConn μ) = Q.eval (fun e => ε * (x e + δ)) :=
        PolyList.UsesOnly.eval_congr hL fun e he => hμeq e.1 e.2 he.1 he.2
      rw [hcongr, hH.eval_smul] at hval
      exact nonneg_of_mul_nonneg_right hval (pow_pos hε d)
    have hcont : Continuous fun δ : ℝ => Q.eval (fun e => x e + δ) :=
      (PolyList.continuous_eval Q).comp (continuous_pi fun e => continuous_const.add continuous_id)
    have htend : Filter.Tendsto (fun δ : ℝ => Q.eval (fun e => x e + δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q.eval x)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ => hpos δ hδ)
  · intro horth μ hμ
    exact horth (pairConn μ) fun i j _ _ => (pairConn_mem_Icc (h₂ hμ) (i, j)).1

/-- The polynomial system asserting `∃ x ≥ 0, Q(x) < 0` on the off-diagonal pairs of `Fin n`, using
Cantor pairing `Nat.pair` to assign a variable index to each pair `(i, j)`. -/
def orthantNegSystem (n : ℕ) (Q : PolyList (ℕ × ℕ)) : PosetLaws.Tools.PolySystem :=
  ([],
    (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j =>
        if i < j then [.var (Nat.pair i j)] else [],
    [.mul (.const (-1)) (Q.toExpr fun e => .var (Nat.pair e.1 e.2))])

/-- The unknown `Nat.pair i j` of an off-diagonal pair `i < j < n` is one of the nonnegativity
conditions of `orthantNegSystem`. -/
private theorem var_pair_mem_orthantNeg {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    Mrdp.PolyExpr.var (Nat.pair i j) ∈ (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j => if i < j then [Mrdp.PolyExpr.var (Nat.pair i j)] else [] := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega),
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hjn, ?_⟩⟩
  simp [hij]

/-- `orthantNegSystem n Q` is feasible over `ℝ` iff `Q` is negative somewhere on the nonnegative
orthant for off-diagonal pairs of `Fin n`. -/
theorem realFeasible_orthantNegSystem_iff {n : ℕ} {Q : PolyList (ℕ × ℕ)}
    : (orthantNegSystem n Q).RealFeasible ↔
      ∃ x : ℕ × ℕ → ℝ, (∀ i j, i < j → j < n → 0 ≤ x (i, j)) ∧ Q.eval x < 0 := by
  constructor
  · rintro ⟨x, -, hw, hx⟩
    refine ⟨fun e => x (Nat.pair e.1 e.2), fun i j hij hjn => ?_, ?_⟩
    · simpa using hw _ (var_pair_mem_orthantNeg hij hjn)
    · have h := hx _ (List.mem_singleton_self _)
      simp only [Mrdp.PolyExpr.eval_mul, Mrdp.PolyExpr.eval_const,
        PosetLaws.PolyList.eval_toExpr, Mrdp.PolyExpr.eval_var] at h
      push_cast at h
      linarith
  · rintro ⟨y, hy, hQ⟩
    have hfun : (fun e : ℕ × ℕ => y (Nat.unpair (Nat.pair e.1 e.2))) = y :=
      funext fun e => by simp [Nat.unpair_pair]
    refine ⟨fun k => y (Nat.unpair k), fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · exact absurd hp (List.not_mem_nil)
    · obtain ⟨i, -, hp'⟩ := List.mem_flatMap.1 hp
      obtain ⟨j, hj, hp''⟩ := List.mem_flatMap.1 hp'
      split_ifs at hp'' with hij
      · obtain rfl := List.mem_singleton.1 hp''
        simpa [Nat.unpair_pair] using hy i j hij (List.mem_range.1 hj)
      · simp at hp''
    · obtain rfl := List.mem_singleton.1 hp
      simp only [Mrdp.PolyExpr.eval_mul, Mrdp.PolyExpr.eval_const,
        PosetLaws.PolyList.eval_toExpr, Mrdp.PolyExpr.eval_var]
      rw [hfun]
      push_cast
      linarith

/-- `orthantNegSystem` is primitive recursive in `(n, Q)`. -/
theorem primrec_orthantNegSystem :
    Primrec fun x : ℕ × PolyList (ℕ × ℕ) => orthantNegSystem x.1 x.2 := by
  -- one cell of the double loop: the unknown `Nat.pair i j` when `i < j`
  have hcell : Primrec fun q : ((ℕ × PolyList (ℕ × ℕ)) × ℕ) × ℕ =>
      if q.1.2 < q.2 then [Mrdp.PolyExpr.var (Nat.pair q.1.2 q.2)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.list_singleton (Mrdp.PolyExpr.primrec_var.comp
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
      (Primrec.const _)
  -- the inner loop over `j`, for fixed `(x, i)`
  have hinner : Primrec fun p : (ℕ × PolyList (ℕ × ℕ)) × ℕ =>
      (List.range p.1.1).flatMap fun j => if p.2 < j then [Mrdp.PolyExpr.var (Nat.pair p.2 j)]
        else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hcell.to₂
  -- the unknowns of the pairs `i < j < n`
  have hvars : Primrec fun x : ℕ × PolyList (ℕ × ℕ) =>
      (List.range x.1).flatMap fun i => (List.range x.1).flatMap fun j =>
        if i < j then [Mrdp.PolyExpr.var (Nat.pair i j)] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hinner.to₂
  -- the single monomial `-1 * Q`, with the unknowns `Nat.pair e.1 e.2`
  have hexpr : Primrec fun x : ℕ × PolyList (ℕ × ℕ) =>
      x.2.toExpr fun e : ℕ × ℕ => Mrdp.PolyExpr.var (Nat.pair e.1 e.2) := by
    have hf : Primrec₂ fun (_ : ℕ) (e : ℕ × ℕ) => Mrdp.PolyExpr.var (Nat.pair e.1 e.2) :=
      Mrdp.PolyExpr.primrec_var.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    exact (PosetLaws.PolyList.primrec₂_toExpr hf).comp Primrec.fst Primrec.snd
  have hneg : Primrec fun x : ℕ × PolyList (ℕ × ℕ) =>
      [Mrdp.PolyExpr.mul (Mrdp.PolyExpr.const (-1))
        (x.2.toExpr fun e : ℕ × ℕ => Mrdp.PolyExpr.var (Nat.pair e.1 e.2))] :=
    Primrec.list_singleton (Mrdp.PolyExpr.primrec₂_mul.comp
      (Primrec.const (Mrdp.PolyExpr.const (-1))) hexpr)
  exact Primrec.pair (Primrec.const []) (Primrec.pair hvars hneg)

/-- **Uniform decidability of homogeneous pair validity (any degree).** For any family `K` between
`bondLaws` and the probability simplex, validity of homogeneous pair polynomials is uniformly
decidable in `(n, d, Q)`. -/
theorem computablePred_homogeneous_pairValidity {K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)}
    (h₁ : ∀ n, bondLaws (Fin n) ⊆ K n)
    (h₂ : ∀ n, K n ⊆ simplex (Setoid (Fin n))) :
    ComputablePred fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) =>
      UsesLabels x.1.1 x.2 ∧ x.2.IsHomogeneous x.1.2 ∧
        ∀ μ ∈ K x.1.1, 0 ≤ x.2.eval (pairConn μ) := by
  have hL : ComputablePred fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) => UsesLabels x.1.1 x.2 :=
    (primrecPred_usesLabels.comp
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).computablePred
  have hH : ComputablePred fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) => x.2.IsHomogeneous x.1.2 := by
    have hrel : PrimrecRel fun (t : ℤ × List (ℕ × ℕ)) (d : ℕ) => t.2.length = d :=
      Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    exact (hrel.forall_mem_list.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).computablePred
  have hsys : ComputablePred fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) =>
      ¬(orthantNegSystem x.1.1 x.2).RealFeasible :=
    (ComputablePred.comp PosetLaws.Undecidability.realFeasibilityDecidable
      (primrec_orthantNegSystem.comp
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to_comp).not
  refine ((hL.and hH).and hsys).of_eq fun x => ?_
  rw [and_assoc]
  refine and_congr_right fun hLx => and_congr_right fun hHx => ?_
  rw [realFeasible_orthantNegSystem_iff,
    forall_nonneg_pairConn_iff_orthant_of_isHomogeneous (h₁ x.1.1) (h₂ x.1.1) hLx hHx]
  push Not
  rfl

/-- **Uniform decidability of homogeneous quadratic pair validity.** -/
theorem computablePred_homogeneous_quadratic_pairValidity {K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)}
    (h₁ : ∀ n, bondLaws (Fin n) ⊆ K n)
    (h₂ : ∀ n, K n ⊆ simplex (Setoid (Fin n))) :
    ComputablePred fun x : ℕ × PolyList (ℕ × ℕ) =>
      UsesLabels x.1 x.2 ∧ x.2.IsHomogeneous 2 ∧
        ∀ μ ∈ K x.1, 0 ≤ x.2.eval (pairConn μ) :=
  (computablePred_homogeneous_pairValidity h₁ h₂).comp
    ((Primrec.fst.pair (Primrec.const 2)).pair Primrec.snd).to_comp

end Homogeneous

end Percolation
