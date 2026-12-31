/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.MargPoly
public import Percolation.Undecidability.Pair.Bond.Stars.Operator
public import Percolation.Law.AttachLeaves

/-!
# Perturbing a strict witness by a star

Damping the old bonds makes the discrete partition possible. One independent star then
puts positive mass on every single-block partition, without losing a strict inequality.
See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open BernoulliCube PosetLaws Filter Topology Finset
open scoped Percolation.Partitions

namespace Percolation

/-- A positive atom gives positive mass to its image. -/
theorem pushMass_pos_of_apply_pos {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B)
    {μ : A → ℝ} (hμ : ∀ a, 0 ≤ μ a) {a : A} (ha : 0 < μ a) : 0 < pushMass f μ (f a) :=
  ha.trans_le (single_le_sum (f := μ) (fun b _ => hμ b) (mem_filter.mpr ⟨mem_univ a, rfl⟩))

/-- Independent positive atoms give positive mass to their join. -/
theorem lawJoin_pos_of_pos {A : Type*} [Finite A] {μ ν : Setoid A → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hν : ∀ σ, 0 ≤ ν σ) {π ρ : Setoid A}
    (hπ : 0 < μ π) (hρ : 0 < ν ρ) : 0 < lawJoin μ ν (π ⊔ ρ) := by
  rw [lawJoin_eq_pushMass]
  exact pushMass_pos_of_apply_pos (fun x : Setoid A × Setoid A => x.1 ⊔ x.2)
    (μ := fun x => μ x.1 * ν x.2) (fun x => mul_nonneg (hμ x.1) (hν x.2))
    (a := (π, ρ)) (mul_pos hπ hρ)

/-- When no bond is forced, injective terminals can all be separated. -/
theorem Network.termLaw_bot_pos {V E A : Type*} [Fintype E] [DecidableEq E]
    (N : Network V E) {t : A → V} (ht : Function.Injective t) {p : E → ℝ}
    (hp : IsBias p) (hp' : ∀ e, p e < 1) : 0 < N.termLaw t p ⊥ := by
  rw [Network.termLaw_apply]
  apply bernProb_pos_of_closed_mem hp hp'
  change (N.conn (fun _ => false)).comap t = ⊥
  rw [Network.conn_false]
  exact Setoid.ext fun _ _ => ht.eq_iff

/-- With interior biases every possible set of open arms has positive probability. -/
theorem starLaw_block_pos {A : Type*} [Fintype A] [DecidableEq A] {p : A → ℝ}
    (hp : FullSupport p) (S : Set A) : 0 < starLaw p (Setoid.block S) := by
  classical
  rw [starLaw_apply]
  refine sum_pos' (fun U _ => ?_) ⟨S.toFinset, mem_univ _, ?_⟩
  · split_ifs
    · exact mul_nonneg (prod_nonneg fun i _ => (hp i).1.le)
        (prod_nonneg fun i _ => (sub_pos.mpr (hp i).2).le)
    · exact le_rfl
  · rw [Set.coe_toFinset, ite_eq_left rfl]
    exact mul_pos (prod_pos fun i _ => (hp i).1) (prod_pos fun i _ => sub_pos.mpr (hp i).2)

namespace BondPair

private theorem continuous_star_vector {A : Type*} [Fintype A] [DecidableEq A] :
    Continuous (starLaw (T := A)) := by
  change Continuous fun q : A → ℝ => starLaw q
  simp_rw [← lawComap_some_starCenterLaw, ← termLaw_starNetwork_eq_starCenterLaw]
  exact (continuous_lawComap some).comp (Network.continuous_termLaw _ _)

/-- Strict positivity can be witnessed with positive mass on all single-block partitions. -/
theorem IsPosSomewhere.exists_block_pos {n : ℕ} {ms : MargSpec n} {P : PolyList (MargVar ms)}
    (hp : IsPosSomewhere ms P) :
    ∃ μ ∈ bondLaws (Fin n), (∀ S, 0 < μ (Setoid.block S)) ∧ 0 < P.eval (evalMarg ms μ) := by
  obtain ⟨_, ⟨h, m, N, p, hN, hb, rfl⟩, hP⟩ := hp
  let q (u : ℝ) (e : Fin m) := (1 - u) * p e
  let r (u : ℝ) (_ : Fin n) := u
  let ν (u : ℝ) := N.termLaw Sum.inl (q u)
  let μ (u : ℝ) := starOp (r u) (ν u)
  have he : μ 0 = N.termLaw Sum.inl p := by
    have hq : q 0 = p := by funext e; simp only [q, sub_zero, one_mul]
    change starOp 0 (N.termLaw Sum.inl (q 0)) = _
    rw [starOp_zero, hq]
  have hqcont : Continuous q := continuous_pi fun _ =>
    (continuous_const.sub continuous_id).mul continuous_const
  have hrcont : Continuous r := continuous_pi fun _ => continuous_id
  have hνcont : Continuous ν := (N.continuous_termLaw Sum.inl).comp hqcont
  have hc : Continuous μ := by
    have hc₀ := continuous_lawJoin.comp (hνcont.prodMk (continuous_star_vector.comp hrcont))
    exact hc₀
  have ht : Tendsto (fun u => P.eval (evalMarg ms (μ u))) (𝓝[>] 0)
      (𝓝 (P.eval (evalMarg ms (μ 0)))) :=
    ((P.continuous_eval (R := ℝ)).comp ((continuous_evalMarg ms).comp hc)).continuousWithinAt
  rw [he] at ht
  have hi : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨u, ⟨hu0, hu1⟩, hpos⟩ := (hi.and (ht.eventually_const_lt hP)).exists
  have hq (e) : q u e < 1 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hu1.le) (hb e).2).trans_lt (sub_lt_self _ hu0)
  have hqb : IsBias (q u) := fun e =>
    ⟨mul_nonneg (sub_nonneg.mpr hu1.le) (hb e).1, (hq e).le⟩
  have hν : ν u ∈ bondLaws (Fin n) := N.termLaw_mem_bondLaws hN Sum.inl hqb
  have hν₀ : 0 < ν u ⊥ := N.termLaw_bot_pos Sum.inl_injective hqb hq
  have hr : FullSupport (r u) := fun _ => ⟨hu0, hu1⟩
  refine ⟨μ u, lawJoin_mem_bondLaws (ν := starLaw (r u)) hν ?_, fun S => ?_, hpos⟩
  · rw [← lawComap_some_starCenterLaw]
    exact lawComap_mem_bondLaws _ (starCenterLaw_mem_bondLaws hr.isBias)
  · have hh := lawJoin_pos_of_pos (nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν))
      (starLaw_nonneg hr.isBias) hν₀ (starLaw_block_pos hr S)
    rw [bot_sup_eq] at hh
    exact hh

end BondPair

end Percolation
