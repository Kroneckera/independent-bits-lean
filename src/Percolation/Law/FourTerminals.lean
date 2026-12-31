/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.RationalTest
public import Percolation.Law.Separation

/-!
# Four terminals and one switch

Let `a, b, c, d` be terminals of a network with hyperedges of any size, or consider a limit of laws
of such networks.

* `sqrt_lawProb_add_sqrt_lawProb_le_one`: the probability `m` that `a ∼ b`, `c ∼ d` and `a ≁ c`, and
  the probability `q` that no two of the pairs `a, b`, `c, d`, `a, c` are joined satisfy
  `√m + √q ≤ 1`. This comes from the repulsion of the clusters of `a` and `c`.
* For exactly four terminals, `switchPartition` is the partition with the blocks `{0, 1}` and
  `{2, 3}`, and the *switch* is the law of one fair bit with the values `⊥` and `switchPartition`
  (`switchLaw`). It is the law of an increasing function of one bit
  (`switchLaw_mem_finiteImageLaws`).
* `sqrt_switchPartition_add_sqrt_bot_le_one` is the inequality for the two masses of
  `switchPartition` and `⊥`.
* `isLeast_tvDist_switchLaw`: **the distance of the switch from the networks**. The least total
  variation distance of the switch from a limit of laws of networks is `√2 - 1`. It is attained by
  two independent edges `{0, 1}` and `{2, 3}` that are open with probability `1 / √2`.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Undecidability PosetLaws.Laws
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Two connections in different clusters -/

/-- **Two connections in different clusters.** Under the law of a network, or a limit of such laws,
let `m` be the probability that `a ∼ b` and `c ∼ d` but `a ≁ c`, and `q` the probability that
`a ≁ b`, `c ≁ d` and `a ≁ c`. Then `√m + √q ≤ 1`. -/
theorem sqrt_lawProb_add_sqrt_lawProb_le_one {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hyperLaws T)) (a b c d : T) :
    √(lawProb μ {π | ¬π a c ∧ π a b ∧ π c d}) +
      √(lawProb μ {π | ¬π a c ∧ ¬π a b ∧ ¬π c d}) ≤ 1 := by
  have hcl := closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have hnn := lawProb_nonneg_of_mem_closure hcl
  -- the four parts of the event `a ≁ c`
  set m := lawProb μ {π | ¬π a c ∧ π a b ∧ π c d}
  set q := lawProb μ {π | ¬π a c ∧ ¬π a b ∧ ¬π c d}
  set u := lawProb μ {π | ¬π a c ∧ π a b ∧ ¬π c d}
  set v := lawProb μ {π | ¬π a c ∧ ¬π a b ∧ π c d}
  have hsplit : ∀ A B : Set (Setoid T), lawProb μ A = lawProb μ (A ∩ B) + lawProb μ (A \ B) :=
    fun A B => by rw [← lawProb_union μ Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff]
  have h1 : lawProb μ {π | ¬π a c ∧ π a b} = m + u := by
    rw [hsplit _ {π | π c d}]
    congr 2 <;> ext π <;> simp [and_assoc]
  have h2 : lawProb μ {π | ¬π a c ∧ π c d} = m + v := by
    rw [hsplit _ {π | π a b}]
    congr 2 <;> ext π <;> simp [and_comm, and_left_comm]
  have h3 : lawProb μ {π | ¬π a c ∧ ¬π a b} = v + q := by
    rw [hsplit _ {π | π c d}]
    congr 2 <;> ext π <;> simp [and_assoc]
  have h4 : lawProb μ {π | ¬π a c} = m + u + (v + q) := by
    rw [hsplit _ {π | π a b}, ← h1, ← h3]
    congr 2
  have hrep := lawProb_not_rel_mul_le hμ a b c d
  rw [h1, h2, h4] at hrep
  have hle := lawProb_le_one_of_mem_closure hcl {π | ¬π a c}
  rw [h4] at hle
  have hm : 0 ≤ m := hnn _
  have hq : 0 ≤ q := hnn _
  have hu : 0 ≤ u := hnn _
  have hv : 0 ≤ v := hnn _
  -- `m q ≤ u v ≤ ((1 - m - q) / 2) ^ 2`
  have hmq : √m * √q ≤ (1 - m - q) / 2 := by
    rw [← Real.sqrt_mul hm]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h5 : u + v ≤ 1 - m - q := by linarith
    have h6 : (u + v) ^ 2 ≤ (1 - m - q) ^ 2 := pow_le_pow_left₀ (add_nonneg hu hv) h5 2
    linarith [sq_nonneg (u - v)]
  refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
  linarith [Real.sq_sqrt hm, Real.sq_sqrt hq]

/-! ### The switch -/

/-- The partition of four terminals with the blocks `{0, 1}` and `{2, 3}`. -/
def switchPartition : Setoid (Fin 4) :=
  Setoid.block {0, 1} ⊔ Setoid.block {2, 3}

/-- The connections of the switch partition. -/
theorem switchPartition_rel {x y : Fin 4} :
    switchPartition x y ↔ (x = 0 ∨ x = 1 ↔ y = 0 ∨ y = 1) := by
  rw [switchPartition, Setoid.block_sup_block_rel_iff]
  fin_cases x <;> fin_cases y <;> simp [Set.Nonempty]

/-- **Four towns.** For four terminals and a limit `ν` of laws of networks,
`√(ν (ab|cd)) + √(ν (a|b|c|d)) ≤ 1`. -/
theorem sqrt_switchPartition_add_sqrt_bot_le_one {ν : Setoid (Fin 4) → ℝ}
    (hν : ν ∈ closure (hyperLaws (Fin 4))) : √(ν switchPartition) + √(ν ⊥) ≤ 1 := by
  have hnn := PosetLaws.Laws.nonneg_of_mem_closure
    (closure_mono (hyperLaws_subset_finiteImageLaws (Fin 4)) hν)
  refine le_trans (add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_))
    (sqrt_lawProb_add_sqrt_lawProb_le_one hν 0 1 2 3)
  · rw [← lawProb_singleton ν switchPartition]
    exact lawProb_mono hnn (Set.singleton_subset_iff.2 (by simp [switchPartition_rel]))
  · rw [← lawProb_singleton ν ⊥]
    exact lawProb_mono hnn (Set.singleton_subset_iff.2 ⟨(by decide : (0 : Fin 4) ≠ 2),
      (by decide : (0 : Fin 4) ≠ 1), (by decide : (2 : Fin 4) ≠ 3)⟩)

/-- The law of one fair bit that decides between `⊥` and `switchPartition`: one switch controls two
edges. -/
noncomputable def switchLaw : Setoid (Fin 4) → ℝ :=
  coinLaw (1 / 2) ⊥ switchPartition

open scoped Classical in
/-- The probability of a set of partitions under the switch. -/
theorem lawProb_switchLaw (A : Set (Setoid (Fin 4))) : lawProb switchLaw A =
    (if ⊥ ∈ A then 1 / 2 else 0) + if switchPartition ∈ A then 1 / 2 else 0 := by
  rw [switchLaw, lawProb_coinLaw, sub_half]

/-- The switch has total mass one. -/
theorem sum_switchLaw : ∑ π, switchLaw π = 1 :=
  sum_coinLaw _ _ _

/-- The switch is the law of an increasing function of one bit. -/
theorem switchLaw_mem_finiteImageLaws : switchLaw ∈ finiteImageLaws (Setoid (Fin 4)) :=
  coinLaw_mem_finiteImageLaws ⟨by norm_num, by norm_num⟩ bot_le

/-- The elementary inequality behind the distance of the switch. -/
private theorem sqrt_two_sub_one_le {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (h1 : 1 / 2 - ε ≤ x ^ 2) (h2 : 1 / 2 - ε ≤ y ^ 2) (h3 : 1 - ε ≤ x ^ 2 + y ^ 2) :
    √2 - 1 ≤ ε := by
  wlog hle : y ≤ x generalizing x y
  · exact this hy hx (by linarith) h2 h1 (by linarith) (not_le.1 hle).le
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  by_contra! hε
  -- `y` lies between `1 - √2 / 2` and `1 / 2`
  have hy1 : 1 - √2 / 2 < y := by
    refine lt_of_pow_lt_pow_left₀ 2 hy ?_
    linarith
  have hy2 : y ≤ 1 / 2 := by linarith
  have hx2 : x ^ 2 ≤ (1 - y) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
  have hprod := mul_pos (sub_pos.2 hy1) (by linarith : 0 < 1 - y - (1 - √2 / 2))
  linarith

/-- **The distance of the switch from the networks** is at least `√2 - 1`. -/
theorem sqrt_two_sub_one_le_tvDist_switchLaw {ν : Setoid (Fin 4) → ℝ}
    (hν : ν ∈ closure (hyperLaws (Fin 4))) : √2 - 1 ≤ tvDist ν switchLaw := by
  classical
  have hcl := closure_mono (hyperLaws_subset_finiteImageLaws (Fin 4)) hν
  have hnn := lawProb_nonneg_of_mem_closure hcl
  have hsum : ∑ π, ν π = ∑ π, switchLaw π := by
    rw [PosetLaws.Laws.sum_eq_one_of_mem_closure hcl, sum_switchLaw]
  have hsqrt := sqrt_lawProb_add_sqrt_lawProb_le_one hν 0 1 2 3
  set M : Set (Setoid (Fin 4)) := {π | ¬π 0 2 ∧ π 0 1 ∧ π 2 3} with hM
  set Q : Set (Setoid (Fin 4)) := {π | ¬π 0 2 ∧ ¬π 0 1 ∧ ¬π 2 3} with hQ
  have hMQ : Disjoint M Q := Set.disjoint_left.2 fun π h h' => h'.2.1 h.2.1
  have h0M : ⊥ ∉ M := fun h => absurd h.2.1 (by decide : (0 : Fin 4) ≠ 1)
  have h0Q : ⊥ ∈ Q := ⟨(by decide : (0 : Fin 4) ≠ 2), (by decide : (0 : Fin 4) ≠ 1),
    (by decide : (2 : Fin 4) ≠ 3)⟩
  have h1M : switchPartition ∈ M := by simp [hM, switchPartition_rel]
  have h1Q : switchPartition ∉ Q := by simp [hQ, switchPartition_rel]
  have eM := abs_le.1 (abs_lawProb_sub_le_tvDist hsum M)
  have eQ := abs_le.1 (abs_lawProb_sub_le_tvDist hsum Q)
  have eU := abs_le.1 (abs_lawProb_sub_le_tvDist hsum (M ∪ Q))
  rw [lawProb_union _ hMQ, lawProb_union _ hMQ] at eU
  simp only [lawProb_switchLaw, h0M, h0Q, h1M, h1Q, ite_true, ite_false, zero_add,
    add_zero] at eM eQ eU
  refine sqrt_two_sub_one_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsqrt ?_ ?_ ?_ <;>
    simp only [Real.sq_sqrt (hnn _)] <;> linarith

/-- The law of two independent edges `{0, 1}` and `{2, 3}` that are open with probability
`1 / √2` has the distance `√2 - 1` from the switch. -/
theorem tvDist_twoEdges_switchLaw :
    tvDist (lawJoin (hyperedgeLaw {0, 1} (1 / √2)) (hyperedgeLaw {2, 3} (1 / √2))) switchLaw =
      √2 - 1 := by
  classical
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp : 1 / √2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hs0).2 hs1.le⟩
  have hp2 : 1 / √2 * (1 / √2) = 1 / 2 := by rw [div_mul_div_comm, one_mul, hs]
  have hp' : 1 / √2 = √2 / 2 := by rw [div_eq_div_iff hs0.ne' two_ne_zero, one_mul, hs]
  set μ₁ := hyperedgeLaw ({0, 1} : Finset (Fin 4)) (1 / √2) with hμ₁
  set μ₂ := hyperedgeLaw ({2, 3} : Finset (Fin 4)) (1 / √2) with hμ₂
  have h1 : ∀ π, 0 ≤ μ₁ π := hyperedgeLaw_nonneg _ hp
  have h2 : ∀ π, 0 ≤ μ₂ π := hyperedgeLaw_nonneg _ hp
  have hsum : ∑ π, lawJoin μ₁ μ₂ π = ∑ π, switchLaw π := by
    rw [sum_lawJoin, sum_hyperedgeLaw, sum_hyperedgeLaw, sum_switchLaw, one_mul]
  have hnn : ∀ π, 0 ≤ lawJoin μ₁ μ₂ π := fun π =>
    sum_nonneg fun σ _ => sum_nonneg fun τ _ => by
      split_ifs
      exacts [mul_nonneg (h1 σ) (h2 τ), le_rfl]
  have hne : switchPartition ≠ ⊥ := fun h => by
    have h01 : switchPartition 0 1 := by simp [switchPartition_rel]
    rw [h] at h01
    exact absurd h01 (by decide : (0 : Fin 4) ≠ 1)
  have hsw : ∀ π, switchLaw π = (if π = ⊥ then 1 / 2 else 0) +
      if π = switchPartition then 1 / 2 else 0 := fun π => by
    rw [← lawProb_singleton switchLaw, lawProb_switchLaw]
    simp only [Set.mem_singleton_iff, eq_comm]
  -- both edges are open with probability `1 / 2`
  have hboth : 1 / 2 ≤ lawJoin μ₁ μ₂ switchPartition := by
    have hopen : ∀ (S : Finset (Fin 4)), 1 / √2 ≤ hyperedgeLaw S (1 / √2)
        (Setoid.block (S : Set (Fin 4))) := fun S => by
      rw [hyperedgeLaw_apply, ite_eq_left rfl, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hp.2) (by split_ifs <;> simp))
    have hsup : Setoid.block ((({0, 1} : Finset (Fin 4))) : Set (Fin 4)) ⊔
        Setoid.block ((({2, 3} : Finset (Fin 4))) : Set (Fin 4)) = switchPartition := by
      simp [switchPartition]
    calc 1 / 2 = 1 / √2 * (1 / √2) := hp2.symm
      _ ≤ μ₁ (Setoid.block ((({0, 1} : Finset (Fin 4))) : Set (Fin 4))) *
          μ₂ (Setoid.block ((({2, 3} : Finset (Fin 4))) : Set (Fin 4))) :=
        mul_le_mul (hopen _) (hopen _) hp.1 (h1 _)
      _ ≤ lawJoin μ₁ μ₂ switchPartition := by
        have h3 := single_le_sum (f := fun σ => ∑ τ, if σ ⊔ τ = switchPartition then
          μ₁ σ * μ₂ τ else 0) (fun σ _ => sum_nonneg fun τ _ => by
            split_ifs
            exacts [mul_nonneg (h1 σ) (h2 τ), le_rfl])
          (mem_univ (Setoid.block ((({0, 1} : Finset (Fin 4))) : Set (Fin 4))))
        have h4 := single_le_sum (f := fun τ => if Setoid.block ((({0, 1} : Finset (Fin 4))) :
          Set (Fin 4)) ⊔ τ = switchPartition then
            μ₁ (Setoid.block ((({0, 1} : Finset (Fin 4))) : Set (Fin 4))) * μ₂ τ else 0)
          (fun τ _ => by
            split_ifs
            exacts [mul_nonneg (h1 _) (h2 τ), le_rfl])
          (mem_univ (Setoid.block ((({2, 3} : Finset (Fin 4))) : Set (Fin 4))))
        simp only [ite_eq_left hsup] at h4
        exact h4.trans h3
  rw [tvDist_eq_sub_of_forall_ne hsum ⊥ fun π hπ => ?_]
  · rw [hsw, lawJoin_apply_bot, hμ₁, hμ₂, hyperedgeLaw_bot (S := {0, 1}) (by decide),
      hyperedgeLaw_bot (S := {2, 3}) (by decide), ite_eq_left rfl, ite_eq_right hne.symm, hp']
    linarith
  · rw [hsw, ite_eq_right hπ, zero_add]
    split_ifs with h
    · exact h ▸ hboth
    · exact hnn π

/-- **The switch and the networks.** The least total variation distance of the switch from a limit
of laws of networks with four terminals is `√2 - 1`, and a bond network with two edges attains
it. -/
theorem isLeast_tvDist_switchLaw :
    IsLeast ((tvDist · switchLaw) '' closure (hyperLaws (Fin 4))) (√2 - 1) := by
  have hs1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp : 1 / √2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hs1.le⟩
  refine ⟨⟨_, subset_closure (bondLaws_subset_hyperLaws _ (lawJoin_mem_bondLaws
    (hyperedgeLaw_mem_bondLaws {0, 1} hp (by decide))
    (hyperedgeLaw_mem_bondLaws {2, 3} hp (by decide)))), tvDist_twoEdges_switchLaw⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact sqrt_two_sub_one_le_tvDist_switchLaw hν

end Percolation
