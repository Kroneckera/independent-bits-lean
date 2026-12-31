/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Defs
public import Percolation.Influence.BondExponent.Freeze.Reach

/-!
# Joint measurability of the bond freeze

A strict lower cut of a freeze time uses a single ordinary configuration, even when the
age and all marks vary together. A fixed prefix may be present. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} {m : ℕ} {A : Type*} [MeasurableSpace A]

private theorem measurable_search (w : List (E × ℝ)) (π : Fin m → E) (v : ℝ) :
    Measurable fun u : Fin m → ℝ => wbOpen (w ++ List.ofFn fun k => (π k, u k)) v := by
  refine measurable_pi_iff.mpr fun e => measurable_to_bool ?_
  simp only [Set.preimage, Set.mem_singleton_iff, wbOpen_append, Pi.sup_apply, Bool.sup_eq_bor,
    Bool.or_eq_true, wbOpen_ofFn, measurableSet_setOfPred]
  exact measurable_const.or (Measurable.exists fun k => measurable_const.and
    (measurable_lt.comp (measurable_const.prodMk (measurable_pi_apply k))))

private theorem measurable_disclosure (w : List (E × ℝ)) (π : Fin m → E) (e : E)
    {u : A → Fin m → ℝ} (hu : Measurable u) {t : A → ℝ} (ht : Measurable t) :
    Measurable fun x => wbLeft (w ++ List.ofFn fun k => (π k, u x k)) (t x) e := by
  apply measurable_to_bool
  simp only [Set.preimage, Set.mem_singleton_iff, wbLeft_eq_true, measurableSet_setOfPred]
  induction w with
  | nil =>
    simp only [List.nil_append, List.mem_ofFn, exists_exists_eq_and]
    exact Measurable.exists fun k => measurable_const.and
      (measurable_le.comp (ht.prodMk ((measurable_pi_apply k).comp hu)))
  | cons p w ih =>
    simp only [List.cons_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact (measurable_const.and (measurable_le.comp (ht.prodMk measurable_const))).or ih

variable [Fintype V] (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ}

section FiniteEdges

variable [Finite E]

private theorem measurable_edge {O : A → E → Bool} (hO : Measurable O)
    {s : A → ℝ} (hs : Measurable s) (e : E) :
    Measurable fun x => wbEdge G eqv a b (O x) (s x) e := by
  refine Measurable.forall fun v => measurable_const.imp ?_
  have ht (z : V) : Measurable fun x => (eqv ⊔ G.conn (O x)) v z :=
    (measurable_of_countable fun ω => (eqv ⊔ G.conn ω) v z).comp hO
  have hr : Measurable fun x => (wbRank G eqv (O x) v : ℝ) - 1 :=
    (measurable_of_countable fun ω => (wbRank G eqv ω v : ℝ) - 1).comp hO
  exact (ht a).or ((ht b).or (measurable_le.comp (hs.prodMk hr)))

/-- Freeze time is jointly measurable in the age and all marks following a fixed prefix. -/
theorem measurable_wbFreezeTime_append_joint (w : List (E × ℝ)) (π : Fin m → E) (e : E) :
    Measurable fun p : ℝ × (Fin m → ℝ) =>
      wbFreezeTime G eqv a b p.1 (w ++ List.ofFn fun k => (π k, p.2 k)) e := by
  refine measurable_of_Ioi fun v => ?_
  simp only [Set.preimage, Set.mem_Ioi, measurableSet_setOfPred]
  rcases lt_or_ge v 0 with hv | hv
  · simp only [hv.trans_le (wbFreezeTime_nonneg G eqv a b _ _ e)]
    exact measurable_const
  simp only [lt_wbFreezeTime_iff G eqv a b _ _ _ hv]
  refine (measurable_lt.comp (measurable_const.prodMk measurable_fst.neg.exp)).and ?_
  exact measurable_edge G eqv a b ((measurable_search w π v).comp measurable_snd)
    (measurable_const.mul (measurable_const.mul measurable_fst).exp) e

/-- The whole exposed configuration is jointly measurable with a fixed prefix. -/
theorem measurable_wbExposed_append_joint (w : List (E × ℝ)) (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) =>
      wbExposed G eqv a b p.1 (w ++ List.ofFn fun k => (π k, p.2 k)) :=
  measurable_pi_iff.mpr fun e => measurable_disclosure w π e measurable_snd
    (measurable_wbFreezeTime_append_joint G eqv a b w π e)

/-- The exposed configuration at a fixed age is measurable in the appended marks. -/
theorem measurable_wbExposed_append (L : ℝ) (w : List (E × ℝ)) (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ => wbExposed G eqv a b L (w ++ List.ofFn fun k => (π k, u k)) :=
  (measurable_wbExposed_append_joint G eqv a b w π).comp (measurable_const.prodMk measurable_id)

/-- Placement version of joint measurability. -/
theorem measurable_bondFreezeTime (π : Fin m → E) (e : E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => bondFreezeTime G eqv a b p.1 π p.2 e :=
  measurable_wbFreezeTime_append_joint G eqv a b [] π e

/-- Joint measurability of the retained fraction. -/
theorem measurable_bondFreezeFrac (π : Fin m → E) (e : E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => bondFreezeFrac G eqv a b p.1 π p.2 e :=
  (measurable_bondFreezeTime G eqv a b π e).mul measurable_fst.exp

private theorem measurable_child_test (π : Fin m → E) (F : Setoid V → (E → ℝ) → ℝ)
    (hF : ∀ σ, Measurable (F σ)) :
    Measurable fun p : ℝ × (Fin m → ℝ) =>
      F (bondNextState G eqv r a b p.1 π p.2).1 (bondNextState G eqv r a b p.1 π p.2).2 := by
  have h : Measurable fun q : (E → ℝ) × (E → Bool) => F (eqv ⊔ G.conn q.2) q.1 :=
    measurable_from_prod_countable_left fun ω => hF (eqv ⊔ G.conn ω)
  exact h.comp ((measurable_pi_iff.mpr fun e =>
    (measurable_bondFreezeTime G eqv a b π e).mul (measurable_const (a := r e))).prodMk
      (measurable_wbExposed_append_joint G eqv a b [] π))

end FiniteEdges

variable [Fintype E] [DecidableEq E]

omit [Fintype V] in
private theorem measurable_mean (f : (E → Bool) → ℝ) :
    Measurable fun ρ => bernExp (rateBias ρ) f :=
  (continuous_bernExp f).measurable.comp (measurable_pi_iff.mpr fun e =>
    measurable_const.sub (measurable_pi_apply e).neg.exp)

/-- Joint measurability of the child intensity derivative. -/
theorem measurable_bondChildDeriv (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => bondChildDeriv G eqv r a b p.1 π p.2 := by
  refine measurable_child_test G eqv a b (r := r) π
    (fun σ ρ => rateDeriv ρ ({ω | (σ ⊔ G.conn ω) a b}.indicator 1)) fun σ => ?_
  exact Finset.measurable_fun_sum _ fun e _ => (measurable_pi_apply e).mul (measurable_mean _)

/-- Joint measurability of both branches of the outgoing volume. -/
theorem measurable_bondOutVol (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => bondOutVol G eqv r a b p.1 π p.2 := by
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_
    ((measurable_bondChildDeriv G eqv a b π).pow_const 2)
  exact measurable_child_test G eqv a b π (fun σ => expOpenRank G σ) fun _ =>
    measurable_mean _

end Percolation.Influence.BondExponent
