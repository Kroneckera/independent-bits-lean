/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TransformClasses
public import Percolation.Law.HyperedgeLaw
public import Percolation.Law.ImageLaws

/-!
# Joins, relabellings and traces of laws

See `GUIDE.md` §1. The join of independent partitions commutes with pushforward.
A trace records exactly the connection probabilities of the selected terminals.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

variable {T T' : Type*} [Finite T] [Finite T']

/-- Every limit of bond laws is a probability law. -/
theorem bondClosure_subset_simplex : bondClosure T ⊆ simplex (Setoid T) := fun _ h =>
  ⟨nonneg_of_mem_bondClosure h, sum_eq_one_of_mem_bondClosure h⟩

/-- Each coordinate of a limit of bond laws has absolute value at most one. -/
theorem abs_le_one_of_mem_bondClosure {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T)
    (π : Setoid T) : |μ π| ≤ 1 := by
  rw [abs_of_nonneg (nonneg_of_mem_bondClosure hμ π), ← sum_eq_one_of_mem_bondClosure hμ]
  exact single_le_sum (fun σ _ => nonneg_of_mem_bondClosure hμ σ) (mem_univ π)

/-- A join of nonnegative laws has nonnegative masses. -/
theorem lawJoin_nonneg {μ ν : Setoid T → ℝ} (hμ : ∀ π, 0 ≤ μ π) (hν : ∀ π, 0 ≤ ν π)
    (π : Setoid T) : 0 ≤ lawJoin μ ν π := by
  rw [lawJoin_apply]
  exact sum_nonneg fun σ _ => sum_nonneg fun τ _ => by
    split_ifs
    exacts [mul_nonneg (hμ σ) (hν τ), le_rfl]

omit [Finite T'] in
/-- A pushforward preserves nonnegativity. -/
theorem lawMap_nonneg (f : T → T') {μ : Setoid T → ℝ} (hμ : ∀ π, 0 ≤ μ π)
    (π : Setoid T') : 0 ≤ lawMap f μ π := by
  rw [lawMap_apply]
  exact sum_nonneg fun σ _ => by
    split_ifs
    exacts [hμ σ, le_rfl]

omit [Finite T'] in
/-- A trace preserves nonnegativity. -/
theorem lawComap_nonneg (f : T' → T) {μ : Setoid T → ℝ} (hμ : ∀ π, 0 ≤ μ π)
    (π : Setoid T') : 0 ≤ lawComap f μ π := by
  rw [lawComap_apply]
  exact sum_nonneg fun σ _ => by
    split_ifs
    exacts [hμ σ, le_rfl]

/-- The connection probability in a trace is the corresponding original probability. -/
@[simp] theorem connProb_lawComap (f : T' → T) (μ : Setoid T → ℝ) (a b : T') :
    connProb (lawComap f μ) a b = connProb μ (f a) (f b) := by
  rw [connProb_def, connProb_def, lawProb_eq_sum_mul, lawProb_eq_sum_mul, sum_lawComap_mul]
  refine sum_congr rfl fun σ _ => ?_
  congr 1

/-- Pushforward distributes over independent join. -/
theorem lawMap_lawJoin (f : T → T') (μ ν : Setoid T → ℝ) :
    lawMap f (lawJoin μ ν) = lawJoin (lawMap f μ) (lawMap f ν) := by
  have key : ∀ φ : Setoid T' → ℝ, ∑ π, lawMap f (lawJoin μ ν) π * φ π =
      ∑ π, lawJoin (lawMap f μ) (lawMap f ν) π * φ π := by
    intro φ
    rw [sum_lawMap_mul, sum_lawJoin_mul, sum_lawJoin_mul]
    simp only [← Finset.mul_sum, mul_assoc, sum_lawMap_mul, Setoid.map_sup]
  funext π
  have h := key (fun ρ => if ρ = π then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- Integrate a function against a single random hyperedge. -/
theorem sum_hyperedgeLaw_mul (s : Finset T) (p : ℝ) (f : Setoid T → ℝ) :
    ∑ π, hyperedgeLaw s p π * f π = (1 - p) * f ⊥ + p * f (Setoid.block (s : Set T)) := by
  rw [hyperedgeLaw_def]
  exact sum_coinLaw_mul p ⊥ (Setoid.block (s : Set T)) f


/-- Mapping a hyperedge law along a terminal map yields the hyperedge law of the image. -/
theorem lawMap_hyperedgeLaw {T T' : Type*} [Finite T] [Finite T'] [DecidableEq T']
    (f : T → T') (S : Finset T) (q : ℝ) :
    lawMap f (hyperedgeLaw S q) = hyperedgeLaw (S.image f) q := by
  classical
  funext π
  have heq (φ : Setoid T' → ℝ) :
      ∑ σ, lawMap f (hyperedgeLaw S q) σ * φ σ =
      ∑ σ, hyperedgeLaw (S.image f) q σ * φ σ := by
    rw [sum_lawMap_mul, sum_hyperedgeLaw_mul, sum_hyperedgeLaw_mul, Setoid.map_bot,
      Finset.coe_image, Setoid.map_block]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using heq (fun σ => if σ = π then 1 else 0)

/-- The support of a join: a nonzero mass of `ρ ⊔ L` comes from partitions `σ, τ` with nonzero
masses `ρ σ` and `L τ`, and `σ ⊔ τ` is the given partition. -/
theorem exists_of_lawJoin_ne_zero {T : Type*} [Finite T] {ρ L : Setoid T → ℝ}
    {π : Setoid T} (h : lawJoin ρ L π ≠ 0) :
    ∃ σ τ, σ ⊔ τ = π ∧ ρ σ ≠ 0 ∧ L τ ≠ 0 := by
  rw [lawJoin_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  split_ifs at hτ with hj
  · exact ⟨σ, τ, hj, left_ne_zero_of_mul hτ, right_ne_zero_of_mul hτ⟩
  · exact absurd rfl hτ

section Trace

variable {K : Type*}

/-- A partition supported on the selected terminals commutes with taking their trace. -/
theorem comap_map_sup_eq_sup_comap {K T : Type*} {f : K → T} (hf : Function.Injective f)
    (π : Setoid K) (ρ : Setoid T) : (π.map f ⊔ ρ).comap f = π ⊔ ρ.comap f := by
  rw [sup_comm, Setoid.comap_sup_of_le_block_range (Setoid.map_le_block_range π f),
    Setoid.comap_map_eq_sup_ker, Setoid.ker_eq_bot_iff.2 hf, sup_bot_eq, sup_comm]

/-- Taking the `f`-marginal of `lawJoin (lawMap f μ) ν` equals `lawJoin μ (lawComap f ν)` for any
injective `f : K → T`. -/
theorem lawComap_lawJoin_lawMap [Finite K] {f : K → T} (hf : Function.Injective f)
    (μ : Setoid K → ℝ) (ν : Setoid T → ℝ) :
    lawComap f (lawJoin (lawMap f μ) ν) = lawJoin μ (lawComap f ν) := by
  classical
  funext π
  have heq (φ : Setoid K → ℝ) :
      ∑ σ, lawComap f (lawJoin (lawMap f μ) ν) σ * φ σ =
      ∑ σ, lawJoin μ (lawComap f ν) σ * φ σ := by
    rw [sum_lawComap_mul, sum_lawJoin_mul, sum_lawJoin_mul]
    simp only [← Finset.mul_sum, mul_assoc]
    rw [sum_lawMap_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [sum_lawComap_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [comap_map_sup_eq_sup_comap hf]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using heq (fun σ => if σ = π then 1 else 0)


end Trace

/-- The trace along `f` of the image `σ.map g` is below every partition: two points of `A` that
`σ.map g` relates lie in the range of `g` (both equal to the shared point `f a = g b`, hence equal)
or are equal already. -/
private theorem single_shared_comap_map_le {A B C : Type*} {f : A → C} {g : B → C}
    (hf : Function.Injective f) {a : A} {b : B}
    (hmeet : ∀ i j, f i = g j → i = a ∧ j = b) (σ : Setoid (B)) (π : Setoid (A)) :
    (σ.map g).comap f ≤ π := by
  refine fun i i' h => ?_
  have h' : (σ.map g) (f i) (f i') := h
  rcases Setoid.block_rel.1 (Setoid.map_le_block_range σ g h') with e | ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩
  · obtain rfl := hf e
    exact π.refl' _
  · have hii' : i = i' := (hmeet i j hj.symm).1.trans (hmeet i' j' hj'.symm).1.symm
    subst hii'
    exact π.refl' _

/-- Partition identity for a single shared vertex: `(p.map f ⊔ q.map g).comap f = p`. -/
private theorem single_shared_comap_sup {A B C : Type*} {f : A → C} {g : B → C}
    (hf : Function.Injective f) {a : A} {b : B}
    (hmeet : ∀ i j, f i = g j → i = a ∧ j = b) (p : Setoid (A)) (q : Setoid (B)) :
    (p.map f ⊔ q.map g).comap f = p := by
  rw [sup_comm]
  exact Setoid.comap_sup_map_of_comap_le (single_shared_comap_map_le hf hmeet q p)

/-- The `f`-marginal of the join of the image laws of `μ` and `ν` is `μ`. -/
theorem lawComap_lawJoin_lawMap_left {A B C : Type*}
    [Finite A] [Finite B] [Finite C] {f : A → C}
    {g : B → C} (hf : Function.Injective f) {a : A} {b : B}
    (hmeet : ∀ i j, f i = g j → i = a ∧ j = b)
    {μ : Setoid (A) → ℝ} {ν : Setoid (B) → ℝ} (hν : ∑ σ, ν σ = 1) :
    lawComap f (lawJoin (lawMap f μ) (lawMap g ν)) = μ := by
  funext π'
  calc lawComap f (lawJoin (lawMap f μ) (lawMap g ν)) π'
      = ∑ τ : Setoid (C), lawJoin (lawMap f μ) (lawMap g ν) τ *
          (if τ.comap f = π' then 1 else 0) := by
        rw [lawComap_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs <;> simp
    _ = ∑ s : Setoid (C), ∑ t : Setoid (C), lawMap f μ s * lawMap g ν t *
          (if (s ⊔ t).comap f = π' then 1 else 0) := sum_lawJoin_mul _ _ _
    _ = ∑ s : Setoid (C), lawMap f μ s * ∑ t : Setoid (C), lawMap g ν t *
          (if (s ⊔ t).comap f = π' then 1 else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc]
    _ = ∑ p : Setoid (A), μ p * ∑ t : Setoid (C), lawMap g ν t *
          (if (p.map f ⊔ t).comap f = π' then 1 else 0) := sum_lawMap_mul f μ _
    _ = ∑ p : Setoid (A), μ p * ∑ q : Setoid (B), ν q *
          (if (p.map f ⊔ q.map g).comap f = π' then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        exact sum_lawMap_mul g ν (fun t => if (p.map f ⊔ t).comap f = π' then 1 else 0)
    _ = ∑ p : Setoid (A), μ p * ∑ q : Setoid (B), ν q * (if p = π' then 1 else 0) := by
        simp only [single_shared_comap_sup hf hmeet]
    _ = ∑ p : Setoid (A), μ p * (if p = π' then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, hν, one_mul]
    _ = μ π' := by
        simp [mul_ite]

/-- Gluing two laws along a single shared vertex preserves both marginals. -/
theorem lawComap_lawJoin_single_shared {A B C : Type*}
    [Finite A] [Finite B] [Finite C] {f : A → C} {g : B → C}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a : A} {b : B} (hmeet : ∀ i j, f i = g j → i = a ∧ j = b)
    {μ : Setoid (A) → ℝ} {ν : Setoid (B) → ℝ}
    (hμ : ∑ π, μ π = 1) (hν : ∑ σ, ν σ = 1) :
    lawComap f (lawJoin (lawMap f μ) (lawMap g ν)) = μ ∧
    lawComap g (lawJoin (lawMap f μ) (lawMap g ν)) = ν := by
  refine ⟨lawComap_lawJoin_lawMap_left hf hmeet hν, ?_⟩
  rw [lawJoin_comm]
  exact lawComap_lawJoin_lawMap_left hg (fun i j h => ⟨(hmeet j i h.symm).2, (hmeet j i h.symm).1⟩)
    hμ


end Percolation
