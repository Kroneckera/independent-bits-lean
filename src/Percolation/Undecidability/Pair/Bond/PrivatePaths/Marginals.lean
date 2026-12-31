/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Defs
public import Percolation.Undecidability.Pair.Bond.Square.Reconstruction
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Marginals of a family of private paths

On the kept labels a path reduces to a bond with the product of the three biases. On the
four labels of a selected path all other edges together supply its closing bond. Both trace
formulas hold for arbitrary real biases. See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {V E T : Type*}

/-- Restricting to a singleton edge gives its two-outcome law. -/
theorem Network.edgeLaw_singleton [Fintype E] [DecidableEq E] (G : Network V E) (p : E → ℝ)
    (e : E) : G.edgeLaw id p {e} = hyperedgeLaw (G.members e) (p e) := by
  classical
  rw [G.edgeLaw_eq_comp id p (fun _ : Unit => e) (fun _ _ _ => Subsingleton.elim _ _)
    (by simp [eq_comm])]
  funext π
  rw [Network.termLaw_apply, bernProb_def, bernExp_unique, hyperedgeLaw_apply]
  simp [Set.indicator_apply, Network.termPartition, Network.conn_eq_iSup, Setoid.comap_id]

/-- A trace distributes over the independent join when the common support vertices are kept. -/
theorem lawComap_lawJoin_of_inter_subset_range [Finite V] [Finite T] (f : T → V)
    {μ ν : Setoid V → ℝ} {A B : Set V}
    (ha : ∀ σ, μ σ ≠ 0 → σ ≤ Setoid.block A) (hb : ∀ τ, ν τ ≠ 0 → τ ≤ Setoid.block B)
    (hs : A ∩ B ⊆ Set.range f) :
    lawComap f (lawJoin μ ν) = lawJoin (lawComap f μ) (lawComap f ν) := by
  have heq (φ : Setoid T → ℝ) :
      ∑ π, lawComap f (lawJoin μ ν) π * φ π =
        ∑ π, lawJoin (lawComap f μ) (lawComap f ν) π * φ π := by
    rw [sum_lawComap_mul, sum_lawJoin_mul, sum_lawJoin_mul]
    simp only [mul_assoc, ← mul_sum]
    rw [sum_lawComap_mul]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hσ : μ σ = 0
    · rw [hσ, zero_mul, zero_mul]
    congr 1
    rw [sum_lawComap_mul]
    refine sum_congr rfl fun τ _ => ?_
    by_cases hτ : ν τ = 0
    · rw [hτ, zero_mul, zero_mul]
    rw [Setoid.comap_sup_of_inter_subset_range (ha σ hσ) (hb τ hτ) hs]
  funext π
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using
    heq (fun σ => if σ = π then 1 else 0)

end Percolation

namespace Percolation.BondPair

private theorem support_map {A B : Type*} [Finite A] (f : A → B) (μ : Setoid A → ℝ)
    (π : Setoid B) (h : lawMap f μ π ≠ 0) : π ≤ Setoid.block (Set.range f) := by
  rw [lawMap_apply] at h
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at hσ with he
  · exact he ▸ Setoid.map_le_block_range σ f
  · exact (hσ rfl).elim

private theorem support_edges {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)
    (p : E → ℝ) (S : Set E) {A : Set V} (ha : ∀ e ∈ S, ∀ v ∈ G.members e, v ∈ A)
    (π : Setoid V) (h : G.edgeLaw id p S π ≠ 0) : π ≤ Setoid.block A := by
  classical
  rw [Network.edgeLaw_def, Network.termLaw_apply] at h
  by_contra hn
  apply h
  refine Eq.trans (congrArg (bernProb _) (Set.eq_empty_of_forall_notMem ?_)) (bernProb_empty _)
  intro ω hω
  apply hn
  rw [← (show (G.comp (Subtype.val : S → E)).termPartition id ω = π from hω)]
  exact Setoid.eqvGen_le fun x y ⟨e, _, hx, hy⟩ =>
    Setoid.block_rel.mpr (.inr ⟨ha _ e.property x hx, ha _ e.property y hy⟩)

private theorem trace_pair {V T : Type*} [Finite V] [Finite T] [DecidableEq T]
    (f : T → V) {μ : Setoid V → ℝ} (hm : ∑ σ, μ σ = 1) (a b : T)
    (hs : ∀ σ, μ σ ≠ 0 → σ.comap f ≤ Setoid.block {a, b}) :
    lawComap f μ = hyperedgeLaw {a, b} (connProb μ (f a) (f b)) := by
  classical
  let B : Setoid T := Setoid.block {a, b}
  let A := {σ : Setoid V | σ (f a) (f b)}
  have hp (σ) (hσ : μ σ ≠ 0) : σ.comap f = if σ ∈ A then B else ⊥ := by
    split_ifs with h
    · apply le_antisymm (hs σ hσ)
      rw [Setoid.block_le_iff]
      have hab : σ.comap f a b := h
      rintro _ (rfl | h₁) _ (rfl | h₂)
      · exact Setoid.refl' _ _
      · exact (show _ = b from h₂).symm ▸ hab
      · exact (show _ = b from h₁).symm ▸ (σ.comap f).symm' hab
      · rw [show _ = b from h₁, show _ = b from h₂]
    · exact (Setoid.le_block_pair_iff.mp (hs σ hσ)).resolve_right fun h' =>
        h (show σ.comap f a b by rw [h']; exact .inr ⟨by simp, by simp⟩)
  have heq (φ : Setoid T → ℝ) : ∑ π, lawComap f μ π * φ π =
      ∑ π, hyperedgeLaw {a, b} (connProb μ (f a) (f b)) π * φ π := by
    rw [sum_lawComap_mul, sum_hyperedgeLaw_mul, coe_pair]
    calc
      _ = ∑ σ, (μ σ * φ ⊥ + μ σ * A.indicator 1 σ * (φ B - φ ⊥)) := by
        refine sum_congr rfl fun σ _ => ?_
        by_cases hσ : μ σ = 0
        · simp only [hσ, zero_mul, add_zero]
        rw [hp σ hσ]
        by_cases h : σ ∈ A <;> simp [h]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, hm, connProb_def, lawProb_eq_sum_mul]
        change 1 * φ ⊥ + _ * (φ B - φ ⊥) = (1 - _) * φ ⊥ + _ * φ B
        unfold A
        ring
  funext π
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using
    heq (fun σ => if σ = π then 1 else 0)

/-- Closing the chain by an independent fourth bond gives the square law. -/
theorem chainLaw_join (q : Fin 3 → ℝ) (t : ℝ) :
    lawJoin (chainLaw q) (hyperedgeLaw {3, 0} t) = bondSquareLaw ![q 0, q 1, q 2, t] := by
  rw [chainLaw, lawJoin_assoc, lawJoin_comm (lawJoin _ _), ← lawJoin_assoc,
    bondSquareLaw_eq_fourEdgeJoin]
  rfl

/-- The three-bond chain is the square with zero closing bias. -/
theorem chainLaw_eq_square (q : Fin 3 → ℝ) : chainLaw q = bondSquareLaw ![q 0, q 1, q 2, 0] := by
  rw [← chainLaw_join]
  have hz : hyperedgeLaw ({3, 0} : Finset (Fin 4)) 0 = Pi.single ⊥ 1 := by
    simp [hyperedgeLaw_def, coinLaw_def]
  rw [hz, lawJoin_comm]
  funext π
  rw [lawJoin_apply, sum_eq_single_of_mem ⊥ (mem_univ _) (fun σ _ h => by simp [h])]
  simp

/-- The probability of traversing all three consecutive bonds. -/
@[simp] theorem connProb_chainLaw (q : Fin 3 → ℝ) :
    connProb (chainLaw q) 0 3 = q 0 * q 1 * q 2 := by
  rw [chainLaw_eq_square, connProb_comm]
  have h := connProb_bondSquareLaw_adj ![q 0, q 1, q 2, 0] 3
  change _ = (0 : ℝ) + (1 - 0) * q 0 * q 1 * q 2 at h
  rw [show (3 : Fin 4) + 1 = 0 by decide, sub_zero, zero_add, one_mul] at h
  exact h

variable {K P : Type*} (endB endW : P → K)

section Single

variable [Finite K] [Finite P]

/-- Restriction to the four path vertices recovers the three-bond chain. -/
@[simp] theorem lawComap_quadEmb_singlePathLaw {endB endW : P → K} {a : P}
    (hne : endB a ≠ endW a) (q : Fin 3 → ℝ) :
    lawComap (quadEmb endB endW a) (singlePathLaw endB endW a q) = chainLaw q :=
  lawComap_lawMap (quadEmb_injective hne) _

/-- Restriction to the kept labels turns one path into the product bond. -/
theorem lawComap_inl_singlePathLaw [DecidableEq K] (a : P) (q : Fin 3 → ℝ) :
    lawComap Sum.inl (singlePathLaw endB endW a q) =
      hyperedgeLaw {endB a, endW a} (q 0 * q 1 * q 2) := by
  have hm : ∑ σ, singlePathLaw endB endW a q σ = 1 := by
    rw [singlePathLaw, sum_lawMap, chainLaw_eq_square, sum_bondSquareLaw]
  have hs (σ) (hσ : singlePathLaw endB endW a q σ ≠ 0) :
      σ.comap Sum.inl ≤ Setoid.block {endB a, endW a} := by
    intro x y hxy
    rcases Setoid.block_rel.mp (support_map _ _ σ hσ hxy) with h | ⟨hx, hy⟩
    · exact .inl (Sum.inl.inj h)
    exact .inr ⟨(inl_mem_range_quadEmb _ _).mp hx, (inl_mem_range_quadEmb _ _).mp hy⟩
  rw [trace_pair Sum.inl hm _ _ hs]
  by_cases h : endB a = endW a
  · funext π
    simp only [hyperedgeLaw_apply, h, coe_pair, Set.insert_eq_of_mem (Set.mem_singleton _),
      Setoid.block_singleton]
    ring
  have ht := congrArg (fun μ => connProb μ 0 3) (lawComap_quadEmb_singlePathLaw h q)
  simp only [connProb_lawComap, quadEmb_zero, quadEmb_three, connProb_chainLaw] at ht
  rw [ht]

end Single

variable [DecidableEq K] [Fintype P] [DecidableEq P]

/-- The network on a selected family of paths, with all labels retained. -/
noncomputable def selectedPathsLaw (r : P → Fin 3 → ℝ) (A : Set P) :
    Setoid (K ⊕ (P × Fin 2)) → ℝ :=
  (privatePathsNet endB endW).edgeLaw id (Function.uncurry r) {e | e.1 ∈ A}

/-- Retaining all paths gives the whole path law. -/
@[simp] theorem selectedPathsLaw_univ (r : P → Fin 3 → ℝ) :
    selectedPathsLaw endB endW r Set.univ = privatePathsLaw endB endW r :=
  Network.edgeLaw_univ _ _ _

/-- Retaining no paths gives the discrete partition. -/
@[simp] theorem selectedPathsLaw_empty (r : P → Fin 3 → ℝ) :
    selectedPathsLaw endB endW r ∅ = Pi.single ⊥ 1 :=
  Network.edgeLaw_empty _ id _ Function.injective_id

variable [Finite K]

/-- Retaining one path gives exactly its three independent bonds. -/
@[simp] theorem selectedPathsLaw_singleton (r : P → Fin 3 → ℝ) (a : P) :
    selectedPathsLaw endB endW r {a} = singlePathLaw endB endW a (r a) := by
  classical
  let G := privatePathsNet endB endW
  let p := Function.uncurry r
  have h₁ := G.edgeLaw_split id p (S := {e | e.1 ∈ ({a} : Set P)}) (A := {(a, 0)})
    (B := {(a, 1), (a, 2)}) (by rintro ⟨b, j⟩; fin_cases j <;> simp) (by simp)
    (fun v hv => (hv ⟨v, rfl⟩).elim)
  have h₂ := G.edgeLaw_split id p (S := {(a, 1), (a, 2)}) (A := {(a, 1)}) (B := {(a, 2)})
    (by simp) (by simp) (fun v hv => (hv ⟨v, rfl⟩).elim)
  rw [h₂, Network.edgeLaw_singleton, Network.edgeLaw_singleton, Network.edgeLaw_singleton] at h₁
  refine h₁.trans ?_
  have he (j : Fin 3) : G.members (a, j) =
      {quadEmb endB endW a j.castSucc, quadEmb endB endW a j.succ} := by
    ext z
    simp only [G, privatePathsNet, Network.mem_ofBonds, Sym2.mem_iff, mem_insert, mem_singleton]
  rw [he, he, he, singlePathLaw_def]
  rfl

/-- Separate one path from a family not containing it. -/
theorem selectedPathsLaw_insert (r : P → Fin 3 → ℝ) {a : P} {A : Set P} (ha : a ∉ A) :
    selectedPathsLaw endB endW r (insert a A) =
      lawJoin (singlePathLaw endB endW a (r a)) (selectedPathsLaw endB endW r A) := by
  rw [← selectedPathsLaw_singleton]
  exact Network.edgeLaw_split _ id _ (fun _ => Iff.rfl)
    (fun _ h h' => ha ((show _ = a from h) ▸ h')) (fun v hv => (hv ⟨v, rfl⟩).elim)

omit [Finite K] in
private theorem selected_support (r : P → Fin 3 → ℝ) (A : Set P) (π)
    (h : selectedPathsLaw endB endW r A π ≠ 0) :
    π ≤ Setoid.block {x | ∀ a s, x = Sum.inr (a, s) → a ∈ A} := by
  apply support_edges (privatePathsNet endB endW) (Function.uncurry r) {e | e.1 ∈ A} _ π h
  rintro e he _ hv b s rfl
  exact (eq_of_inr_mem_privatePathsNet _ _ hv) ▸ (show e.1 ∈ A from he)

/-- The kept-label trace for any subfamily. -/
theorem lawComap_inl_selectedPathsLaw (r : P → Fin 3 → ℝ) (A : Set P) :
    lawComap Sum.inl (selectedPathsLaw endB endW r A) =
      (collapsedPathsNet endB endW).edgeLaw id (fun a => r a 0 * r a 1 * r a 2) A := by
  classical
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty =>
    rw [selectedPathsLaw_empty, Network.edgeLaw_empty _ _ _ Function.injective_id]
    funext π
    rw [lawComap_apply, sum_eq_single_of_mem ⊥ (mem_univ _) (fun σ _ h => by simp [h])]
    have ht : (⊥ : Setoid (K ⊕ (P × Fin 2))).comap Sum.inl = ⊥ :=
      Setoid.ext fun _ _ => Sum.inl_injective.eq_iff
    simp [ht, Pi.single_apply, eq_comm]
  | @insert a A ha _ ih =>
    have hs := (collapsedPathsNet endB endW).edgeLaw_split id
      (fun a => r a 0 * r a 1 * r a 2) (S := insert a A) (A := {a}) (B := A)
      (fun _ => Iff.rfl) (by simpa) (fun v hv => (hv ⟨v, rfl⟩).elim)
    have hm : (collapsedPathsNet endB endW).members a = {endB a, endW a} := by ext; simp
    rw [selectedPathsLaw_insert _ _ _ ha, ← selectedPathsLaw_singleton, hs,
      Network.edgeLaw_singleton, hm, lawComap_lawJoin_of_inter_subset_range _
        (selected_support _ _ _ {a}) (selected_support _ _ _ A), ih,
      selectedPathsLaw_singleton, lawComap_inl_singlePathLaw]
    rintro (i | ⟨b, s⟩) ⟨h, h'⟩
    · exact ⟨i, rfl⟩
    · obtain rfl : b = a := h b s rfl
      exact (ha (h' _ _ rfl)).elim

/-- All paths collapse independently onto the kept labels. -/
theorem lawComap_inl_privatePathsLaw (r : P → Fin 3 → ℝ) :
    lawComap Sum.inl (privatePathsLaw endB endW r) =
      (collapsedPathsNet endB endW).termLaw id (fun a => r a 0 * r a 1 * r a 2) := by
  rw [← selectedPathsLaw_univ, lawComap_inl_selectedPathsLaw, Network.edgeLaw_univ]

/-- The kept-label trace of the augmented law. -/
theorem lawComap_inl_addPrivatePaths (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) :
    lawComap Sum.inl (addPrivatePaths endB endW r μ) =
      lawJoin μ ((collapsedPathsNet endB endW).termLaw id fun a => r a 0 * r a 1 * r a 2) := by
  rw [addPrivatePaths, lawComap_lawJoin_lawMap Sum.inl_injective, lawComap_inl_privatePathsLaw]

/-- Separate a selected path from the old law and all remaining paths. -/
theorem addPrivatePaths_eq_join (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) (a : P) :
    addPrivatePaths endB endW r μ = lawJoin (singlePathLaw endB endW a (r a))
      (lawJoin (lawMap Sum.inl μ) (selectedPathsLaw endB endW r {b | b ≠ a})) := by
  have h := selectedPathsLaw_insert endB endW r (a := a) (A := {b | b ≠ a}) (by simp)
  rw [show insert a {b | b ≠ a} = Set.univ by ext; simp [em], selectedPathsLaw_univ] at h
  rw [addPrivatePaths, h, ← lawJoin_assoc, lawJoin_comm (lawMap _ _), lawJoin_assoc]

/-- On the four path labels the remaining network supplies exactly one independent closing bond. -/
theorem lawComap_quadEmb_addPrivatePaths {endB endW : P → K} {a : P} (hne : endB a ≠ endW a)
    (r : P → Fin 3 → ℝ) {μ : Setoid K → ℝ} (hμ : ∑ π, μ π = 1) :
    lawComap (quadEmb endB endW a) (addPrivatePaths endB endW r μ) =
      bondSquareLaw (pathSquareBias endB endW a r μ) := by
  classical
  let A := {b | b ≠ a}
  let ν := lawJoin (lawMap Sum.inl μ) (selectedPathsLaw endB endW r A)
  let q := quadEmb endB endW a
  have hm : ∑ σ, ν σ = 1 := by
    unfold ν selectedPathsLaw
    rw [sum_lawJoin, sum_lawMap, hμ, Network.sum_edgeLaw, one_mul]
  have hs (σ) (hσ : ν σ ≠ 0) : σ.comap q ≤ Setoid.block {3, 0} := by
    obtain ⟨π, ρ, rfl, hπ, hρ⟩ := exists_of_lawJoin_ne_zero hσ
    let B : Set (K ⊕ (P × Fin 2)) := {x | ∀ b s, x = Sum.inr (b, s) → b ∈ A}
    have hπ' : π ≤ Setoid.block B := (support_map _ _ _ hπ).trans
      (Setoid.block_mono (by rintro _ ⟨i, rfl⟩ _ _ h; cases h))
    have hρ' : ρ ≤ Setoid.block B := selected_support _ _ _ A _ hρ
    have hq (j) (hj : q j ∈ B) : j ∈ ({3, 0} : Set (Fin 4)) := by
      fin_cases j
      · decide
      · exact (hj a 0 rfl rfl).elim
      · exact (hj a 1 rfl rfl).elim
      · decide
    intro i j hij
    rcases Setoid.block_rel.mp (sup_le hπ' hρ' hij) with h | ⟨hi, hj⟩
    · exact .inl (quadEmb_injective hne h)
    · exact .inr ⟨hq i hi, hq j hj⟩
  have hrest : lawComap Sum.inl ν = pathRestLaw endB endW a r μ := by
    unfold ν pathRestLaw
    rw [lawComap_lawJoin_lawMap Sum.inl_injective, lawComap_inl_selectedPathsLaw]
    congr 1
    exact Network.edgeLaw_eq_comp _ _ _ (Subtype.val : {b : P // b ≠ a} → P)
      Subtype.val_injective (fun b => ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩,
        by rintro ⟨i, rfl⟩; exact i.property⟩)
  have hp := trace_pair q hm 3 0 hs
  rw [connProb_comm, show connProb ν (q 0) (q 3) =
      connProb (lawComap Sum.inl ν) (endB a) (endW a) from
        (connProb_lawComap Sum.inl ν (endB a) (endW a)).symm,
    hrest] at hp
  rw [addPrivatePaths_eq_join _ _ _ _ a, singlePathLaw_eq_lawMap,
    lawComap_lawJoin_lawMap (quadEmb_injective hne)]
  exact (congrArg (lawJoin (chainLaw (r a))) hp).trans (chainLaw_join _ _)

end Percolation.BondPair
