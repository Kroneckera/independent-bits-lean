/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Probability.PushForward
public import Mathlib.Basic.Finite.Sum
public import Percolation.Law.Classes

/-!
# The algebra of terminal-partition laws

Outline: `GUIDE.md` §3.3.

Two operations act on functions `μ : Setoid T → ℝ` for finite `T`: the join `lawJoin μ ν`, which is
the law of `σ ⊔ τ` for independent partitions with laws `μ` and `ν`, and the trace `lawComap f μ`,
which is the law of `σ.comap f` for a map `f : T' → T`. Both are push-forwards of mass vectors
(`lawJoin_eq_pushMass`, `lawComap_eq_pushMass`).

* `sum_lawJoin_mul` and `sum_lawComap_mul` compute means under the two laws. The join is
  commutative and associative (`lawJoin_comm`, `lawJoin_assoc`), the trace is functorial
  (`lawComap_id`, `lawComap_comp`), both are linear in the law (`lawJoin_add_right`,
  `lawComap_add` and their `smul` forms), and both are continuous (`continuous_lawJoin`,
  `continuous_lawComap`).
* On laws of networks the join is gluing along the terminals (`Network.termLaw_glue`), and the
  trace is the change of the terminal map (`Network.lawComap_termLaw`).
* Hence `hyperLaws` and `bondLaws` are closed under both operations. By continuity the same holds
  for the closed law space (`lawJoin_mem_bondClosure`, `lawComap_mem_bondClosure`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T T' T'' : Type*} [Finite T]

/-! ### Join -/

/-- The join of two laws is the push-forward of their product under `(σ, τ) ↦ σ ⊔ τ`. -/
theorem lawJoin_eq_pushMass (μ ν : Setoid T → ℝ) :
    lawJoin μ ν = pushMass (fun x : Setoid T × Setoid T => x.1 ⊔ x.2) fun x => μ x.1 * ν x.2 :=
  funext fun π => by rw [pushMass_eq_sum_ite, Fintype.sum_prod_type, lawJoin_apply]

/-- The mean of `φ` under the law of a join. -/
theorem sum_lawJoin_mul (μ ν φ : Setoid T → ℝ) :
    ∑ π, lawJoin μ ν π * φ π = ∑ σ, ∑ τ, μ σ * ν τ * φ (σ ⊔ τ) := by
  rw [lawJoin_eq_pushMass, sum_pushMass_mul, Fintype.sum_prod_type]

/-- The join of laws is commutative. -/
theorem lawJoin_comm (μ ν : Setoid T → ℝ) : lawJoin μ ν = lawJoin ν μ := by
  funext π
  rw [lawJoin_apply, lawJoin_apply, sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [sup_comm, mul_comm]

/-- The join of laws is associative. -/
theorem lawJoin_assoc (μ ν ρ : Setoid T → ℝ) :
    lawJoin (lawJoin μ ν) ρ = lawJoin μ (lawJoin ν ρ) := by
  funext π
  -- the mass of `π` is the mean of its indicator
  have h (L : Setoid T → ℝ) : L π = ∑ κ, L κ * if κ = π then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [h (lawJoin _ ρ), h (lawJoin μ _), sum_lawJoin_mul, sum_lawJoin_mul]
  simp only [mul_assoc, ← mul_sum, sum_lawJoin_mul]
  simp only [mul_sum, sup_assoc]

/-- The join is additive in its second law. -/
theorem lawJoin_add_right (ρ μ ν : Setoid T → ℝ) :
    lawJoin ρ (μ + ν) = lawJoin ρ μ + lawJoin ρ ν := by
  funext π
  simp only [lawJoin_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by split_ifs <;> ring

/-- The join is homogeneous in its second law. -/
theorem lawJoin_smul_right (ρ : Setoid T → ℝ) (c : ℝ) (μ : Setoid T → ℝ) :
    lawJoin ρ (c • μ) = c • lawJoin ρ μ := by
  funext π
  simp only [lawJoin_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by split_ifs <;> ring

/-- The join of laws is continuous in both laws. -/
theorem continuous_lawJoin :
    Continuous fun x : (Setoid T → ℝ) × (Setoid T → ℝ) => lawJoin x.1 x.2 := by
  simp only [lawJoin_eq_pushMass]
  exact (continuous_pushMass _).comp (by fun_prop)

/-! ### Trace -/

/-- The trace of a law along `f` is its push-forward under `σ ↦ σ.comap f`. -/
theorem lawComap_eq_pushMass (f : T' → T) : lawComap f = pushMass (Setoid.comap f) :=
  funext fun μ => funext fun π => (pushMass_eq_sum_ite _ μ π).symm

/-- The mean of `φ` under the law of a trace. -/
theorem sum_lawComap_mul [Finite T'] (f : T' → T) (μ : Setoid T → ℝ) (φ : Setoid T' → ℝ) :
    ∑ π, lawComap f μ π * φ π = ∑ σ, μ σ * φ (σ.comap f) := by
  rw [lawComap_eq_pushMass, sum_pushMass_mul]

/-- The trace along the identity is the identity. -/
@[simp]
theorem lawComap_id (μ : Setoid T → ℝ) : lawComap id μ = μ := by
  rw [lawComap_eq_pushMass, show Setoid.comap (id : T → T) = id from funext Setoid.comap_id,
    pushMass_id]

/-- Traces compose. -/
theorem lawComap_comp [Finite T'] (f : T' → T) (g : T'' → T') (μ : Setoid T → ℝ) :
    lawComap (f ∘ g) μ = lawComap g (lawComap f μ) := by
  simp only [lawComap_eq_pushMass, pushMass_pushMass]
  rfl

/-- A trace has the total mass of the law. -/
theorem sum_lawComap [Finite T'] (f : T' → T) (μ : Setoid T → ℝ) :
    ∑ π, lawComap f μ π = ∑ σ, μ σ := by
  simpa using sum_lawComap_mul f μ fun _ => 1

/-- The trace along an equivalence undoes the trace along its inverse. -/
@[simp]
theorem lawComap_lawComap_symm [Finite T'] (e : T ≃ T') (μ : Setoid T → ℝ) :
    lawComap e (lawComap e.symm μ) = μ := by
  rw [← lawComap_comp, Equiv.symm_comp_self, lawComap_id]

/-- The trace is additive in the law. -/
theorem lawComap_add (f : T' → T) (μ ν : Setoid T → ℝ) :
    lawComap f (μ + ν) = lawComap f μ + lawComap f ν := by
  funext π
  simp only [lawComap_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by split_ifs <;> simp

/-- The trace is homogeneous in the law. -/
theorem lawComap_smul (f : T' → T) (c : ℝ) (μ : Setoid T → ℝ) :
    lawComap f (c • μ) = c • lawComap f μ := by
  funext π
  simp only [lawComap_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun σ _ => by split_ifs <;> ring

/-- The trace is continuous in the law. -/
theorem continuous_lawComap (f : T' → T) :
    Continuous (lawComap f : (Setoid T → ℝ) → Setoid T' → ℝ) := by
  rw [lawComap_eq_pushMass]
  exact continuous_pushMass _

/-! ### Laws of networks -/

namespace Network

variable {V E E' A B : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- The mean of `φ` under the law of the terminal partition is the mean of `φ` at the terminal
partition. -/
theorem sum_termLaw_mul (G : Network V E) (t : T → V) (p : E → ℝ) (φ : Setoid T → ℝ) :
    ∑ π, G.termLaw t p π * φ π = bernExp p fun ω => φ (G.termPartition t ω) := by
  simpa only [termLaw_apply, ← bernExp_ite_one, one_mul] using
    sum_bernExp_ite_mul p (G.termPartition t) (fun _ => 1) φ

/-- **The trace of a terminal law** along `f : T' → T` is the law of the terminals `t ∘ f`. -/
theorem lawComap_termLaw (G : Network V E) (f : T' → T) (t : T → V) (p : E → ℝ) :
    lawComap f (G.termLaw t p) = G.termLaw (t ∘ f) p := by
  funext π
  have h := G.sum_termLaw_mul t p fun σ => if σ.comap f = π then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [lawComap_apply, h, termLaw_apply, bernProb_def]
  exact bernExp_congr p fun ω => by simp [Set.indicator_apply, termPartition, Setoid.comap_comp]

/-- **Gluing along the terminals.** The law of a glued network, whose two parts are independent, is
the join of the laws of its parts. -/
theorem termLaw_glue [DecidableEq T] [DecidableEq A] [DecidableEq B] (G : Network (T ⊕ A) E)
    (H : Network (T ⊕ B) E') (p : E → ℝ) (q : E' → ℝ) :
    (G.glue H).termLaw Sum.inl (Sum.elim p q) =
      lawJoin (G.termLaw Sum.inl p) (H.termLaw Sum.inl q) := by
  funext π
  have hglue (ω : E → Bool) (η : E' → Bool) : (G.glue H).termPartition Sum.inl (Sum.elim ω η) =
      G.termPartition Sum.inl ω ⊔ H.termPartition Sum.inl η :=
    termPartition_glue G H _
  have h (σ : Setoid T) := H.sum_termLaw_mul Sum.inl q fun τ => if σ ⊔ τ = π then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  simp only [lawJoin_apply, ← mul_ite_zero, ← mul_sum, h, sum_termLaw_mul]
  rw [termLaw_apply, bernProb_def, bernExp_sumElim]
  exact bernExp_congr p fun ω => bernExp_congr q fun η => by simp [Set.indicator_apply, hglue]

end Network

/-! ### Closure of the classes under join and trace -/

/-- The join of two laws of hyperedge networks is the law of a hyperedge network. -/
theorem lawJoin_mem_hyperLaws {μ ν : Setoid T → ℝ} (hμ : μ ∈ hyperLaws T)
    (hν : ν ∈ hyperLaws T) : lawJoin μ ν ∈ hyperLaws T := by
  classical
  obtain ⟨h, m, G, p, hp, rfl⟩ := hμ
  obtain ⟨h', m', H, q, hq, rfl⟩ := hν
  rw [← Network.termLaw_glue]
  exact (G.glue H).termLaw_mem_hyperLaws _ (Sum.forall.2 ⟨hp, hq⟩)

/-- The join of two laws of bond networks is the law of a bond network. -/
theorem lawJoin_mem_bondLaws {μ ν : Setoid T → ℝ} (hμ : μ ∈ bondLaws T) (hν : ν ∈ bondLaws T) :
    lawJoin μ ν ∈ bondLaws T := by
  classical
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  obtain ⟨h', m', H, q, hH, hq, rfl⟩ := hν
  rw [← Network.termLaw_glue]
  exact (G.glue H).termLaw_mem_bondLaws (Network.isBond_glue hG hH) _ (Sum.forall.2 ⟨hp, hq⟩)

/-- **The closed law space is closed under joins.** -/
theorem lawJoin_mem_bondClosure {μ ν : Setoid T → ℝ} (hμ : μ ∈ bondClosure T)
    (hν : ν ∈ bondClosure T) : lawJoin μ ν ∈ bondClosure T :=
  map_mem_closure₂ continuous_lawJoin hμ hν fun _ h _ h' => lawJoin_mem_bondLaws h h'

variable [Finite T'] (f : T' → T)

/-- The trace of the law of a hyperedge network is the law of a hyperedge network. -/
theorem lawComap_mem_hyperLaws {μ : Setoid T → ℝ} (hμ : μ ∈ hyperLaws T) :
    lawComap f μ ∈ hyperLaws T' := by
  obtain ⟨h, m, G, p, hp, rfl⟩ := hμ
  rw [Network.lawComap_termLaw]
  exact G.termLaw_mem_hyperLaws _ hp

/-- The trace of the law of a bond network is the law of a bond network. -/
theorem lawComap_mem_bondLaws {μ : Setoid T → ℝ} (hμ : μ ∈ bondLaws T) :
    lawComap f μ ∈ bondLaws T' := by
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  rw [Network.lawComap_termLaw]
  exact G.termLaw_mem_bondLaws hG _ hp

/-- **The closed law space is closed under traces.** -/
theorem lawComap_mem_bondClosure {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) :
    lawComap f μ ∈ bondClosure T' :=
  map_mem_closure (continuous_lawComap f) hμ fun _ h => lawComap_mem_bondLaws f h

end Percolation
