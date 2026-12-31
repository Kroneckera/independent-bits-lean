/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Association
public import PosetLaws.Undecidability.Compactness.Statements
public import Percolation.Elimination.BHK
public import Percolation.Law.ImageLaws
public import Percolation.Law.TransformClasses
public import Percolation.Tools.Combinatorics.FinsetCounting

/-!
# Separation of the law spaces

Outline: `GUIDE.md` §3.7. Source: `site-percolation-framework-strict-inclusions`, Proof §2 and
Proof §6, part 3.

Two inequalities hold on the closures of the law spaces, and simple laws violate them.

* `lawProb_mul_le_lawProb_inter`: **Harris's inequality**. Under a law of an increasing function of
  independent bits, or a limit of such laws, two upper sets of partitions are positively
  correlated.
* `lawProb_not_rel_mul_le`: **separated clusters repel**. Under a law of a hyperedge network, or a
  limit of such laws, given that `a` and `c` are not joined, the events `a ∼ b` and `c ∼ d` are
  negatively correlated (`Network.bernProb_disjoint_cluster_inter_le`).
* `closure_siteLaws_ssubset`: for at least four terminals, the law of one fair bit with the values
  `⊥` and a partition with the blocks `{c, d}` and `{c, d}ᶜ` violates the second inequality, so the
  closure of the laws of site percolation is smaller than the closure of the laws of increasing
  functions of independent bits.
* `not_convex_of_bondLaws_subset`: for at least three terminals, the mean of the point masses at
  `block {a, b}` and `block {a, c}` violates Harris's inequality, so no set between the laws of
  bond networks and the closure of the laws of increasing functions is convex.

On the closure of the laws of increasing functions of independent bits (the closure of the finite
image laws), probabilities lie in `[0, 1]` (`lawProb_mem_Icc_of_mem_closure`), and two laws give
probabilities within twice their total variation distance (`abs_lawProb_sub_le_two_mul_tvDist`),
and within their total variation distance when the total masses agree (`abs_lawProb_sub_le_tvDist`).
The association bounds of the closure, in the form of events:

* `abs_lawProb_pattern_sub_le` (association and inclusion–exclusion): if up-sets `U a`,
  `a ∈ J ∪ K`, have pairwise covariances at most `η`, the probability that those of `J` occur and
  those of `K` do not is within `2^|K| (|J| + |K|)² η` of `∏_J P(U) ∏_K (1 - P(U))`
  (from `PosetLaws.Laws.IsAssociated.abs_sum_inf_sub_prod_le`).
* `lawProb_inter_sub_mul_le_of_compl` (the complement test): the event form of
  `PosetLaws.Laws.IsAssociated.setCov_le_of_compl`.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {T : Type*} [Finite T]

/-- **Harris's inequality on the closure of the finite image laws**: two upper sets of partitions
are positively correlated. -/
theorem lawProb_mul_le_lawProb_inter {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) {A B : Set (Setoid T)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) : lawProb μ A * lawProb μ B ≤ lawProb μ (A ∩ B) := by
  refine closure_minimal (fun ν hν => ?_) (isClosed_le ((continuous_lawProb A).mul
    (continuous_lawProb B)) (continuous_lawProb _)) hμ
  obtain ⟨m, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  have key (C : Set (Setoid T)) : lawProb (readingLaw p f) C = bernProb p (f ⁻¹' C) := by
    rw [lawProb_eq_sum_mul, sum_readingLaw_mul, bernProb_def]
    rfl
  change lawProb _ A * lawProb _ B ≤ lawProb _ (A ∩ B)
  simp only [key, Set.preimage_inter]
  exact bernProb_mul_le_bernProb_inter hp.isBias (hA.preimage hf) (hB.preimage hf)

/-- **Separated clusters repel**, on the closure of the laws of hyperedge networks: given that `a`
and `c` are not joined, the events `a ∼ b` and `c ∼ d` are negatively correlated. -/
theorem lawProb_not_rel_mul_le {μ : Setoid T → ℝ} (hμ : μ ∈ closure (hyperLaws T)) (a b c d : T) :
    lawProb μ {π | ¬π a c} * lawProb μ {π | ¬π a c ∧ π a b ∧ π c d} ≤
      lawProb μ {π | ¬π a c ∧ π a b} * lawProb μ {π | ¬π a c ∧ π c d} := by
  refine closure_minimal (fun ν hν => ?_) (isClosed_le ((continuous_lawProb _).mul
    (continuous_lawProb _)) ((continuous_lawProb _).mul (continuous_lawProb _))) hμ
  obtain ⟨h, m, G, p, hp, rfl⟩ := hν
  classical
  have := Fintype.ofFinite T
  have key := G.bernProb_disjoint_cluster_inter_le hp {Sum.inl a} {Sum.inl c}
    (𝒜 := {S | Sum.inl b ∈ S}) (ℬ := {S | Sum.inl d ∈ S}) (fun _ _ hS h' => hS h')
    (fun _ _ hS h' => hS h')
  have hdisj (ω : Fin m → Bool) (x y : T) :
      Disjoint {Sum.inl x} (G.cluster ω {Sum.inl y}) ↔ ¬G.conn ω (Sum.inl x) (Sum.inl y) := by
    rw [Finset.disjoint_singleton_left, Network.mem_cluster]
    simp only [Finset.mem_singleton, exists_eq_left]
    exact not_congr (G.conn ω).comm'
  have hmem (ω : Fin m → Bool) (x y : T) :
      Sum.inl x ∈ G.cluster ω {Sum.inl y} ↔ G.conn ω (Sum.inl y) (Sum.inl x) := by
    simp only [Network.mem_cluster, Finset.mem_singleton, exists_eq_left]
  have hca (ω : Fin m → Bool) :
      G.conn ω (Sum.inl c) (Sum.inl a) ↔ G.conn ω (Sum.inl a) (Sum.inl c) :=
    (G.conn ω).comm'
  rw [Network.avoidProb_apply, bernExp_ite_one] at key
  simp only [Set.mem_ofPred_eq, hdisj, hmem, hca] at key
  change lawProb _ _ * lawProb _ _ ≤ lawProb _ _ * lawProb _ _
  simp only [lawProb_termLaw, Set.mem_ofPred_eq, Network.termPartition_apply]
  exact key

/-- **Increasing functions of independent bits have more laws than site percolation** for at least
four terminals, also after passing to the closure. -/
theorem closure_siteLaws_ssubset (h : 4 ≤ Nat.card T) :
    closure (siteLaws T) ⊂ closure (finiteImageLaws (Setoid T)) := by
  have hsub : closure (siteLaws T) ⊆ closure (finiteImageLaws (Setoid T)) :=
    closure_mono (siteLaws_eq_hyperLaws T ▸ hyperLaws_subset_finiteImageLaws T)
  obtain ⟨f⟩ := Function.Embedding.nonempty_fin_of_le_natCard h
  have hf : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij => f.injective.ne hij
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ : ∃ a b c d : T, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    ⟨f 0, f 1, f 2, f 3, hf 0 1 (by decide), hf 0 2 (by decide), hf 0 3 (by decide),
      hf 1 2 (by decide), hf 1 3 (by decide), hf 2 3 (by decide)⟩
  -- the partition with the blocks `{c, d}` and `{c, d}ᶜ`
  let π : Setoid T := Setoid.ker fun x => x = c ∨ x = d
  have hπac : ¬π a c := fun h' => by
    have : a = c ∨ a = d := (congrArg id h').mpr (.inl rfl)
    exact this.elim hac had
  have hπab : π a b := propext ⟨fun h' => h'.elim (absurd · hac) (absurd · had),
    fun h' => h'.elim (absurd · hbc) (absurd · hbd)⟩
  have hπcd : π c d := propext ⟨fun _ => .inr rfl, fun _ => .inl rfl⟩
  have hbot : ¬(⊥ : Setoid T) a b := hab
  have hbot' : ¬(⊥ : Setoid T) a c := hac
  have hbot'' : ¬(⊥ : Setoid T) c d := hcd
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨coinLaw (1 / 2) ⊥ π,
    subset_closure (coinLaw_mem_finiteImageLaws ⟨by norm_num, by norm_num⟩ bot_le), fun hρ' => ?_⟩
  rw [siteLaws_eq_hyperLaws] at hρ'
  have key := lawProb_not_rel_mul_le hρ' a b c d
  simp only [lawProb_coinLaw, Set.mem_ofPred_eq, hπac, hπab, hπcd, hbot, hbot', hbot'',
    not_false_eq_true, and_true, and_false, ite_true, ite_false] at key
  norm_num at key

/-- **No convexity**: for at least three terminals, no set between the laws of finite bond
networks and the closure of the laws of increasing functions of independent bits is convex. -/
theorem not_convex_of_bondLaws_subset (h : 3 ≤ Nat.card T) {X : Set (Setoid T → ℝ)}
    (h₁ : bondLaws T ⊆ X) (h₂ : X ⊆ closure (finiteImageLaws (Setoid T))) : ¬Convex ℝ X := by
  classical
  intro hX
  obtain ⟨f⟩ := Function.Embedding.nonempty_fin_of_le_natCard h
  have hf : ∀ i j : Fin 3, i ≠ j → f i ≠ f j := fun i j hij => f.injective.ne hij
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : T, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    ⟨f 0, f 1, f 2, hf 0 1 (by decide), hf 0 2 (by decide), hf 1 2 (by decide)⟩
  have hδ : ∀ S : Finset T, S.card ≤ 2 → hyperedgeLaw S 1 ∈ X := fun S hS =>
    h₁ (hyperedgeLaw_mem_bondLaws S ⟨zero_le_one, le_rfl⟩ hS)
  have hmid := hX (hδ {a, b} (card_le_two)) (hδ {a, c} (card_le_two))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have key := lawProb_mul_le_lawProb_inter (h₂ hmid) (Setoid.isUpperSet_setOf_rel a b)
    (Setoid.isUpperSet_setOf_rel a c)
  have h₁₁ : Setoid.block (({a, b} : Finset T) : Set T) a b := by simp [Setoid.block_rel]
  have h₂₂ : Setoid.block (({a, c} : Finset T) : Set T) a c := by simp [Setoid.block_rel]
  have h₂₁ : ¬Setoid.block (({a, c} : Finset T) : Set T) a b := by
    simp [Setoid.block_rel, hab, hac, hbc, Ne.symm hab]
  have h₁₂ : ¬Setoid.block (({a, b} : Finset T) : Set T) a c := by
    simp [Setoid.block_rel, hab, hac, Ne.symm hac, Ne.symm hbc]
  simp only [lawProb_add, lawProb_smul, lawProb_hyperedgeLaw, Set.mem_ofPred_eq, Set.mem_inter_iff,
    h₁₁, h₂₂, h₂₁, h₁₂, and_false, false_and, ite_true, ite_false, sub_self] at key
  norm_num at key

/-! ### Total variation and the bounds of the closure -/

section TotalVariation

variable {Ω : Type*} [Fintype Ω]

/-- Two vectors give masses of one set within twice their total variation distance. -/
theorem abs_lawProb_sub_le_two_mul_tvDist (μ ν : Ω → ℝ) (A : Set Ω) :
    |lawProb μ A - lawProb ν A| ≤ 2 * tvDist μ ν := by
  rw [tvDist, mul_div_cancel₀ _ two_ne_zero, lawProb_def, lawProb_def, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  by_cases h : π ∈ A <;> simp [h]

/-- Two vectors with the same total mass: a difference of the masses of one set is at most the total
variation distance. -/
theorem abs_lawProb_sub_le_tvDist {μ ν : Ω → ℝ}
    (h : ∑ π, μ π = ∑ π, ν π) (A : Set Ω) :
    |lawProb μ A - lawProb ν A| ≤ tvDist μ ν := by
  have hsub : ∀ B : Set Ω, lawProb μ B - lawProb ν B = ∑ π, B.indicator (μ - ν) π :=
    fun B => by
      rw [lawProb_def, lawProb_def, ← sum_sub_distrib]
      exact sum_congr rfl fun π _ => by by_cases hπ : π ∈ B <;> simp [hπ]
  have hcompl : lawProb μ A - lawProb ν A = -(lawProb μ Aᶜ - lawProb ν Aᶜ) := by
    have hA : ∀ μ : Ω → ℝ, lawProb μ A + lawProb μ Aᶜ = ∑ π, μ π := fun μ => by
      rw [← lawProb_union μ disjoint_compl_right, Set.union_compl_self, lawProb_univ]
    linarith [hA μ, hA ν]
  have h1 : |lawProb μ A - lawProb ν A| = |lawProb μ Aᶜ - lawProb ν Aᶜ| := by rw [hcompl, abs_neg]
  have h2 : |lawProb μ A - lawProb ν A| + |lawProb μ Aᶜ - lawProb ν Aᶜ| ≤ ∑ π, |μ π - ν π| := by
    rw [hsub, hsub]
    refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans_eq ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun π _ => by by_cases hπ : π ∈ A <;> simp [hπ]
  rw [tvDist]
  linarith

/-- Two vectors with the same total mass, the first of which is at least the second except at `π₀`:
their total variation distance is the difference at `π₀`. -/
theorem tvDist_eq_sub_of_forall_ne {μ ν : Ω → ℝ}
    (h : ∑ π, μ π = ∑ π, ν π) (π₀ : Ω) (hle : ∀ π, π ≠ π₀ → ν π ≤ μ π) :
    tvDist μ ν = ν π₀ - μ π₀ := by
  classical
  rw [← add_sum_erase _ _ (mem_univ π₀), ← add_sum_erase _ ν (mem_univ π₀)] at h
  have h1 : ∑ π ∈ univ.erase π₀, |μ π - ν π| = ν π₀ - μ π₀ := by
    rw [sum_congr rfl fun π hπ => abs_of_nonneg (sub_nonneg.2 (hle π (ne_of_mem_erase hπ))),
      sum_sub_distrib]
    linarith
  have h2 : 0 ≤ ν π₀ - μ π₀ := h1 ▸ sum_nonneg fun π _ => abs_nonneg _
  rw [tvDist, ← add_sum_erase _ _ (mem_univ π₀), h1, abs_sub_comm, abs_of_nonneg h2]
  ring

end TotalVariation

section Closure

variable {μ : Setoid T → ℝ}

/-- Probabilities under a law of the closure of the finite image laws are nonnegative. -/
theorem lawProb_nonneg_of_mem_closure (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (A : Set (Setoid T)) : 0 ≤ lawProb μ A :=
  lawProb_nonneg (PosetLaws.Laws.nonneg_of_mem_closure hμ) A

/-- Probabilities under a law of the closure of the finite image laws are at most one. -/
theorem lawProb_le_one_of_mem_closure (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (A : Set (Setoid T)) : lawProb μ A ≤ 1 :=
  lawProb_le_one (PosetLaws.Laws.nonneg_of_mem_closure hμ)
    (PosetLaws.Laws.sum_eq_one_of_mem_closure hμ) A

/-- Probabilities under a law of the closure of the finite image laws lie in `[0, 1]`. -/
theorem lawProb_mem_Icc_of_mem_closure (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (A : Set (Setoid T)) : lawProb μ A ∈ Set.Icc 0 1 :=
  ⟨lawProb_nonneg_of_mem_closure hμ A, lawProb_le_one_of_mem_closure hμ A⟩

end Closure

/-! ### Patterns of up-sets -/

section Pattern

variable {μ : Setoid T → ℝ}

/-- An event as a finite set of partitions. -/
private theorem lawProb_eq_sum_toFinset (μ : Setoid T → ℝ) (E : Set (Setoid T)) :
    lawProb μ E = ∑ π ∈ (Set.toFinite E).toFinset, μ π := by
  rw [← lawProb_coe_finset, Set.Finite.coe_toFinset]

/-- The finite sets of an intersection. -/
private theorem toFinite_inter (A B : Set (Setoid T)) :
    (Set.toFinite (A ∩ B)).toFinset =
      (Set.toFinite A).toFinset ∩ (Set.toFinite B).toFinset := by
  ext x
  simp

/-- The covariance of two events, as the covariance of their finite sets. -/
private theorem setCov_toFinite (μ : Setoid T → ℝ) (A B : Set (Setoid T)) :
    setCov μ (Set.toFinite A).toFinset (Set.toFinite B).toFinset =
      lawProb μ (A ∩ B) - lawProb μ A * lawProb μ B := by
  rw [setCov, ← toFinite_inter, ← lawProb_eq_sum_toFinset, ← lawProb_eq_sum_toFinset,
    ← lawProb_eq_sum_toFinset]

/-- The finite set of an up-set is an up-set. -/
private theorem isUpperSet_toFinite {A : Set (Setoid T)} (hA : IsUpperSet A) :
    IsUpperSet ((Set.toFinite A).toFinset : Set (Setoid T)) := by
  rwa [Set.Finite.coe_toFinset]

/-- **Patterns of up-sets** (association and inclusion–exclusion): if the up-sets `U a`,
`a ∈ J ∪ K`, have pairwise covariances at most `η` under a law of the closure of the finite image
laws, the probability that those of `J` occur and those of `K` do not is within
`2^|K| (|J| + |K|)² η` of `∏_J P(U a) ∏_K (1 - P(U a))`. -/
theorem abs_lawProb_pattern_sub_le (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    {κ : Type*} [DecidableEq κ] (U : κ → Set (Setoid T)) (hU : ∀ a, IsUpperSet (U a))
    {J K : Finset κ} (hJK : Disjoint J K) {η : ℝ} (hη : 0 ≤ η)
    (hcov : ∀ a ∈ J ∪ K, ∀ b ∈ J ∪ K, a ≠ b →
      lawProb μ (U a ∩ U b) - lawProb μ (U a) * lawProb μ (U b) ≤ η) :
    |lawProb μ {π | (∀ a ∈ J, π ∈ U a) ∧ ∀ b ∈ K, π ∉ U b} -
        (∏ a ∈ J, lawProb μ (U a)) * ∏ b ∈ K, (1 - lawProb μ (U b))| ≤
      2 ^ K.card * (((J.card + K.card : ℕ) : ℝ) ^ 2 * η) := by
  induction K using Finset.induction_on generalizing J with
  | empty =>
    have h := (isAssociated_of_mem_closure hμ).abs_sum_inf_sub_prod_le
      (closure_finiteImageLaws_subset_simplex hμ) J
      (U := fun a => (Set.toFinite (U a)).toFinset) (fun a _ => isUpperSet_toFinite (hU a)) hη
      fun a ha b hb hab => by
        rw [setCov_toFinite]
        exact hcov a (mem_union_left _ ha) b (mem_union_left _ hb) hab
    have hinf : J.inf (fun a => (Set.toFinite (U a)).toFinset) =
        (Set.toFinite {π | ∀ a ∈ J, π ∈ U a}).toFinset := by
      ext π
      simp only [mem_inf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hinf] at h
    simp only [← lawProb_eq_sum_toFinset] at h
    simpa using h
  | insert k K hk ih =>
    obtain ⟨hJk, hJK⟩ := disjoint_insert_right.1 hJK
    have h₁ := ih hJK fun a ha b hb =>
      hcov a (union_subset_union_right (subset_insert k K) ha) b
        (union_subset_union_right (subset_insert k K) hb)
    have h₂ := ih (J := insert k J) (disjoint_insert_left.2 ⟨hk, hJK⟩)
      (by rwa [insert_union, ← union_insert])
    rw [card_insert_of_notMem hJk, show J.card + 1 + K.card = J.card + (K.card + 1) by omega,
      prod_insert hJk] at h₂
    have hS : lawProb μ {π | (∀ a ∈ J, π ∈ U a) ∧ ∀ b ∈ K, π ∉ U b} =
        lawProb μ {π | (∀ a ∈ J, π ∈ U a) ∧ ∀ b ∈ insert k K, π ∉ U b} +
          lawProb μ {π | (∀ a ∈ insert k J, π ∈ U a) ∧ ∀ b ∈ K, π ∉ U b} := by
      rw [← lawProb_union μ]
      · congr 1
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_union, forall_mem_insert]
        tauto
      · exact Set.disjoint_left.2 fun π h h' =>
          h.2 k (mem_insert_self k K) (h'.1 k (mem_insert_self k J))
    rw [card_insert_of_notMem hk, pow_succ, prod_insert hk]
    calc _ = |(lawProb μ {π | (∀ a ∈ J, π ∈ U a) ∧ ∀ b ∈ K, π ∉ U b} -
            (∏ a ∈ J, lawProb μ (U a)) * ∏ b ∈ K, (1 - lawProb μ (U b))) -
          (lawProb μ {π | (∀ a ∈ insert k J, π ∈ U a) ∧ ∀ b ∈ K, π ∉ U b} -
            (lawProb μ (U k) * ∏ a ∈ J, lawProb μ (U a)) * ∏ b ∈ K, (1 - lawProb μ (U b)))| := by
          rw [hS]
          congr 1
          ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₁ h₂)
      _ ≤ _ := by
          rw [mul_assoc, two_mul, mul_add]
          gcongr
          omega

/-- **The complement test** for events: if `P(A) + P(C) ≈ 1` and `P(A ∩ H) + P(C ∩ H) ≈ P(H)`
for up-sets `C`, `H`, the covariance of `A` and `H` is at most the sum of the two errors. -/
theorem lawProb_inter_sub_mul_le_of_compl (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    {A C H : Set (Setoid T)} (hC : IsUpperSet C) (hH : IsUpperSet H) {η₁ η₂ : ℝ}
    (h₁ : |lawProb μ A + lawProb μ C - 1| ≤ η₁)
    (h₂ : |lawProb μ (A ∩ H) + lawProb μ (C ∩ H) - lawProb μ H| ≤ η₂) :
    lawProb μ (A ∩ H) - lawProb μ A * lawProb μ H ≤ η₁ + η₂ := by
  rw [← setCov_toFinite]
  rw [lawProb_eq_sum_toFinset μ A, lawProb_eq_sum_toFinset μ C] at h₁
  rw [lawProb_eq_sum_toFinset μ (A ∩ H), lawProb_eq_sum_toFinset μ (C ∩ H),
    lawProb_eq_sum_toFinset μ H, toFinite_inter, toFinite_inter] at h₂
  exact (isAssociated_of_mem_closure hμ).setCov_le_of_compl
    (closure_finiteImageLaws_subset_simplex hμ) (isUpperSet_toFinite hC)
    (isUpperSet_toFinite hH) h₁ h₂

end Pattern

end Percolation
