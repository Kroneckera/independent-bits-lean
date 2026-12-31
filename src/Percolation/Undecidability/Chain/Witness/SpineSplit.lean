/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Percolation.Undecidability.Chain.Witness.Connection

/-!
# Decomposition by the broken spine edges

Condition on the complete spine, then use the independent blocks of spokes. The
probability of a specified set of active probes controls the higher layers. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- The total weight of a hit is at most the sum of the individual probabilities. -/
theorem spoke_union_bound {ι : Type*} [LinearOrder ι] (S : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1) :
    1 - ∏ i ∈ S, (1 - x i) ≤ ∑ i ∈ S, x i := by
  rw [prod_one_sub_ordered, sub_sub_cancel]
  refine sum_le_sum fun i hi => mul_le_of_le_one_right (hx0 i hi) ?_
  exact prod_le_one₀ (fun j hj => sub_nonneg.mpr (hx1 j (mem_filter.mp hj).1))
    fun j hj => sub_le_self _ (hx0 j (mem_filter.mp hj).1)

/-- The union bound overestimates a hit probability by at most the squared total rate. -/
theorem abs_one_sub_prod_sub_sum_le {ι : Type*} [LinearOrder ι] (S : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1) :
    |(1 - ∏ i ∈ S, (1 - x i)) - ∑ i ∈ S, x i| ≤ (∑ i ∈ S, x i) ^ 2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (spoke_union_bound S hx0 hx1)),
    prod_one_sub_ordered, sub_sub_cancel, ← sum_sub_distrib, sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_one_sub]
  have hsub := filter_subset (fun j => j < i) S
  exact mul_le_mul_of_nonneg_left ((spoke_union_bound _ (fun j hj => hx0 j (hsub hj))
    (fun j hj => hx1 j (hsub hj))).trans (sum_le_sum_of_subset_of_nonneg hsub
      fun j hj _ => hx0 j hj)) (hx0 i hi)

/-- Condition a terminal event on the spine configuration. -/
theorem lawProb_spokePathLaw_eq_sum_spine {k : ℕ} (r q : ℝ) (cfg : SpokeParams k)
    (E : Set (Setoid (Fin 8))) :
    lawProb (spokePathLaw r q cfg) E =
      ∑ b : Fin k → Bool,
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s : Fin 6 × Fin (k + 1) → Bool | spokePathPart k b (fun p w => s (p, w)) ∈ E} := by
  rw [spokePathLaw, lawProb_termLaw, spokePathBias, bernProb, bernExp_sumElim, bernExp]
  rfl

/-- Events in distinct probe rows are independent. -/
theorem spoke_block_prob {k : ℕ} (q : Fin 6 × Fin (k + 1) → ℝ)
    (P : Fin 6 → (Fin (k + 1) → Bool) → Prop) :
    bernProb q {s : Fin 6 × Fin (k + 1) → Bool | ∀ p : Fin 6, P p (fun w => s (p, w))} =
      ∏ p : Fin 6, bernProb (fun w => q (p, w)) {sp | P p sp} := by
  classical
  have heq : {s : Fin 6 × Fin (k + 1) → Bool | ∀ p : Fin 6, P p (fun w => s (p, w))} =
      ⋂ p : Fin 6, {s : Fin 6 × Fin (k + 1) → Bool | P p (fun w => s (p, w))} := by
    ext s; simp
  rw [heq, bernProb_iInter_of_dependsOn q (D := fun p : Fin 6 =>
      {e : Fin 6 × Fin (k + 1) | e.1 = p})
    (fun p₁ p₂ hne => Set.disjoint_left.2 fun e h1 h2 => hne (h1.symm.trans h2))
    (fun p s₁ s₂ h => by
      have : (fun w => s₁ (p, w)) = (fun w => s₂ (p, w)) := funext fun w => h (p, w) rfl
      simp [this])]
  refine Finset.prod_congr rfl fun p _ => ?_
  exact bernProb_comp_embedding (Function.Embedding.sectR p (Fin (k + 1))) q {sp | P p sp}

/-- The probability of a hit restricted to a set factors into a hit and outside misses. -/
theorem hit_only_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (S : Finset ι) :
    bernProb q {sp : ι → Bool | (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false} =
      (1 - ∏ w ∈ S, (1 - q w)) * ∏ w ∈ Sᶜ, (1 - q w) := by
  classical
  have hdisj : Disjoint
      {sp : ι → Bool | (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false}
      {sp : ι → Bool | ∀ w : ι, sp w = false} := by
    rw [Set.disjoint_left]
    rintro sp ⟨⟨w, _, hwt⟩, _⟩ hall
    simp [hall w] at hwt
  have hunion :
      {sp : ι → Bool | (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false} ∪
        {sp : ι → Bool | ∀ w : ι, sp w = false} =
      {sp : ι → Bool | ∀ w ∈ Sᶜ, sp w = false} := by
    ext sp
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_compl]
    constructor
    · rintro (⟨_, h⟩ | h) w hw
      · exact h w hw
      · exact h w
    · intro h
      by_cases hex : ∃ w ∈ S, sp w = true
      · exact Or.inl ⟨hex, h⟩
      · right; intro w
        by_cases hw : w ∈ S
        · by_contra hf
          have ht : sp w = true := by cases h' : sp w <;> simp_all
          exact hex ⟨w, hw, ht⟩
        · exact h w hw
  have hadd := bernProb_union_disjoint q hdisj
  rw [hunion, bernProb_forall_mem_false q Sᶜ] at hadd
  have hall : {sp : ι → Bool | ∀ w : ι, sp w = false} =
      {sp | ∀ w ∈ (univ : Finset ι), sp w = false} := by ext; simp
  rw [hall, bernProb_forall_mem_false, ← prod_mul_prod_compl S] at hadd
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq hadd.symm

/-- A hit in a set is the complement of missing the entire set. -/
theorem hit_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (S : Finset ι) :
    bernProb q {sp : ι → Bool | ∃ w ∈ S, sp w = true} = 1 - ∏ w ∈ S, (1 - q w) := by
  have hcompl : {sp : ι → Bool | ∃ w ∈ S, sp w = true} =
      ({sp : ι → Bool | ∀ w ∈ S, sp w = false})ᶜ := by
    ext sp
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall]
    constructor
    · rintro ⟨w, hw, ht⟩; exact ⟨w, hw, by simp [ht]⟩
    · rintro ⟨w, hw, hf⟩; exact ⟨w, hw, by cases h : sp w <;> simp_all⟩
  rw [hcompl, bernProb_compl, bernProb_forall_mem_false]

/-- The intact spine configuration. -/
def spineAllOpen (k : ℕ) : Fin k → Bool := fun _ => true

/-- The spine with its only break at `z`. -/
def spineOneBreak {k : ℕ} (z : Fin k) : Fin k → Bool := fun z' => decide (z' ≠ z)

/-- The spine broken at two specified cuts. -/
def spineTwoBreaks {k : ℕ} (z₁ z₂ : Fin k) : Fin k → Bool :=
  fun z' => decide (z' ≠ z₁ ∧ z' ≠ z₂)

/-- A spine configuration has weight determined by its number of breaks. -/
theorem bernWeight_spine_eq {k : ℕ} (r : ℝ) (b : Fin k → Bool) :
    bernWeight (fun _ : Fin k => 1 - r) b =
      (1 - r) ^ (k - numBreaks b) * r ^ numBreaks b := by
  rw [bernWeight]
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun z : Fin k => b z = false) (fun z : Fin k => if b z = true then 1 - r else 1 - (1 - r))
  rw [← hsplit]
  have h1 : ∏ z ∈ Finset.univ.filter (fun z : Fin k => b z = false),
      (if b z = true then 1 - r else 1 - (1 - r)) = r ^ numBreaks b := by
    rw [Finset.prod_congr rfl (g := fun _ => r) fun z hz => by
      have hf := (Finset.mem_filter.1 hz).2
      simp [hf], Finset.prod_const, numBreaks]
  have h2 : ∏ z ∈ Finset.univ.filter (fun z : Fin k => ¬ b z = false),
      (if b z = true then 1 - r else 1 - (1 - r)) = (1 - r) ^ (k - numBreaks b) := by
    rw [Finset.prod_congr rfl (g := fun _ => 1 - r) fun z hz => by
      have ht : b z = true := by cases h : b z <;> simp_all
      simp [ht], Finset.prod_const]
    congr 1
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun z : Fin k => b z = false)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    unfold numBreaks; omega
  rw [h1, h2, mul_comm]

/-- An intact spine has no breaks. -/
theorem numBreaks_spineAllOpen (k : ℕ) : numBreaks (spineAllOpen k) = 0 := by
  simp [numBreaks, spineAllOpen]

/-- Closing just one bond gives a single break. -/
theorem numBreaks_spineOneBreak {k : ℕ} (z : Fin k) : numBreaks (spineOneBreak z) = 1 := by
  have hfilt : Finset.univ.filter (fun z' : Fin k => spineOneBreak z z' = false) = {z} := by
    ext z'; simp [spineOneBreak]
  simp [numBreaks, hfilt]

/-- Closing two distinct bonds gives two breaks. -/
theorem numBreaks_spineTwoBreaks {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂) :
    numBreaks (spineTwoBreaks z₁ z₂) = 2 := by
  have hfilt : Finset.univ.filter (fun z' : Fin k => spineTwoBreaks z₁ z₂ z' = false) = {z₁, z₂} :=
    by
    ext z'
    by_cases h1 : z' = z₁ <;> by_cases h2 : z' = z₂ <;> simp [spineTwoBreaks, h1, h2]
  rw [numBreaks, hfilt, Finset.card_pair hlt.ne]

/-- The sum over configurations with at least `m` breaks carries a factor `r ^ m`. -/
theorem sum_spine_tail_le {k : ℕ} {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ)
    (f : (Fin k → Bool) → ℝ) (hf : ∀ b, m ≤ numBreaks b → f b ≤ M) (hM : 0 ≤ M) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => m ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b * f b ≤ (2 ^ k : ℝ) * r ^ m * M := by
  have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin k → Bool => m ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b * f b ≤ r ^ m * M := fun b hb => by
    have hm : m ≤ numBreaks b := (Finset.mem_filter.1 hb).2
    have hw : bernWeight (fun _ : Fin k => 1 - r) b ≤ r ^ m := by
      rw [bernWeight_spine_eq]
      have h1 : (1 - r) ^ (k - numBreaks b) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr hr1) (sub_le_self _ hr0)
      have h2 : r ^ numBreaks b ≤ r ^ m := pow_le_pow_of_le_one hr0 hr1 hm
      exact (mul_le_mul h1 h2 (pow_nonneg hr0 _) zero_le_one).trans_eq (one_mul _)
    have hw0 : 0 ≤ bernWeight (fun _ : Fin k => 1 - r) b :=
      bernWeight_nonneg (fun _ => ⟨by linarith only [hr1], by linarith only [hr0]⟩) b
    calc bernWeight (fun _ : Fin k => 1 - r) b * f b
        ≤ bernWeight (fun _ : Fin k => 1 - r) b * M :=
          mul_le_mul_of_nonneg_left (hf b hm) hw0
      _ ≤ r ^ m * M := mul_le_mul_of_nonneg_right hw hM
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun b : Fin k → Bool => m ≤ numBreaks b)).card : ℝ) ≤
      (2 ^ k : ℝ) := by
    have hle : (Finset.univ.filter (fun b : Fin k → Bool => m ≤ numBreaks b)).card ≤ 2 ^ k := by
      calc _ ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ _
        _ = 2 ^ k := by simp
    exact_mod_cast hle
  calc ((Finset.univ.filter (fun b : Fin k → Bool => m ≤ numBreaks b)).card : ℝ) * (r ^ m * M)
      ≤ (2 ^ k : ℝ) * (r ^ m * M) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hr0 m) hM)
    _ = (2 ^ k : ℝ) * r ^ m * M := by ring

/-- Split off the zero- and one-break layers of a spine sum. -/
theorem sum_univ_split_0_1_2 {k : ℕ} (g : (Fin k → Bool) → ℝ) :
    ∑ b : Fin k → Bool, g b =
      (∑ b ∈ Finset.univ.filter (fun b => numBreaks b = 0), g b) +
      ((∑ b ∈ Finset.univ.filter (fun b => numBreaks b = 1), g b) +
       ∑ b ∈ Finset.univ.filter (fun b => 2 ≤ numBreaks b), g b) := by
  have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
      Finset.univ.filter (fun b => numBreaks b = 0) ∪
      (Finset.univ.filter (fun b => numBreaks b = 1) ∪
       Finset.univ.filter (fun b => 2 ≤ numBreaks b)) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd01 : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b = 0)
      (Finset.univ.filter (fun b => numBreaks b = 1) ∪
       Finset.univ.filter (fun b => 2 ≤ numBreaks b)) := by
    rw [Finset.disjoint_left]; intro b h0 h12
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h12; omega
  have hd12 : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b = 1)
      (Finset.univ.filter fun b : Fin k → Bool => 2 ≤ numBreaks b) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hd01, Finset.sum_union hd12]

/-- Isolate the two-break layer of a spine sum. -/
theorem sum_univ_split_le1_2_3 {k : ℕ} (g : (Fin k → Bool) → ℝ) :
    ∑ b : Fin k → Bool, g b =
      (∑ b ∈ Finset.univ.filter (fun b => numBreaks b ≤ 1), g b) +
      ((∑ b ∈ Finset.univ.filter (fun b => numBreaks b = 2), g b) +
       ∑ b ∈ Finset.univ.filter (fun b => 3 ≤ numBreaks b), g b) := by
  have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
      Finset.univ.filter (fun b => numBreaks b ≤ 1) ∪
      (Finset.univ.filter (fun b => numBreaks b = 2) ∪
       Finset.univ.filter (fun b => 3 ≤ numBreaks b)) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd01 : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b ≤ 1)
      (Finset.univ.filter (fun b => numBreaks b = 2) ∪
       Finset.univ.filter (fun b => 3 ≤ numBreaks b)) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2; omega
  have hd12 : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b = 2)
      (Finset.univ.filter fun b : Fin k → Bool => 3 ≤ numBreaks b) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hd01, Finset.sum_union hd12]

/-- Required nonsingleton probes cost a product of sums of spoke biases. -/
theorem required_spokes_le {k : ℕ} {q : Fin 6 × Fin (k + 1) → ℝ} (hq : IsBias q)
    (b : Fin k → Bool) (E : Set (Setoid (Fin 8))) (reqP : Finset (Fin 6))
    (hreq : ∀ π ∈ E, ∀ p ∈ reqP, ¬IsSingleton π (probeIdx p)) :
    bernProb q {s : Fin 6 × Fin (k + 1) → Bool | spokePathPart k b (fun p w => s (p, w)) ∈ E} ≤
      ∏ p ∈ reqP, ∑ w : Fin (k + 1), q (p, w) := by
  have hsub : {s : Fin 6 × Fin (k + 1) → Bool | spokePathPart k b (fun p w => s (p, w)) ∈ E} ⊆
      {s | ∀ p : Fin 6, p ∈ reqP → ∃ w : Fin (k + 1), s (p, w) = true} := by
    intro s hs p hp
    have hns := hreq _ hs p hp
    unfold IsSingleton at hns
    push Not at hns
    rcases hns with ⟨y, hrel, hne⟩
    have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw)
        (.inr p) (spokePathTerm k y) := by
      have h' : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw)
          (spokePathTerm k (probeIdx p)) (spokePathTerm k y) := hrel
      rwa [spokePathTerm_probeIdx] at h'
    have hty : spokePathTerm k y ≠ .inr p := by
      intro heq
      have : y = probeIdx p := by
        have h1 : terminalEquiv.symm y = .inr p := by
          unfold spokePathTerm at heq
          cases h : terminalEquiv.symm y with
          | inl bl => cases bl <;> simp [h] at heq
          | inr p' => rw [h] at heq; simp only [Sum.inr.injEq] at heq; rw [heq]
        have := congrArg terminalEquiv h1
        simpa only [Equiv.apply_symm_apply, terminalEquiv, Equiv.coe_fn_mk] using this
      exact hne this
    exact spokePath_exists_spoke_of_conn_probe b (fun p w => s (p, w)) hconn hty
  refine (bernProb_mono hq hsub).trans ?_
  rw [spoke_block_prob q (fun p sp => p ∈ reqP → ∃ w : Fin (k + 1), sp w = true)]
  have hfac : ∀ p : Fin 6,
      bernProb (fun w => q (p, w)) {sp | p ∈ reqP → ∃ w : Fin (k + 1), sp w = true} ≤
        if p ∈ reqP then ∑ w : Fin (k + 1), q (p, w) else 1 := fun p => by
    by_cases hp : p ∈ reqP
    · simp only [hp, true_imp_iff, ↓reduceIte]
      have hset : {sp : Fin (k + 1) → Bool | ∃ w : Fin (k + 1), sp w = true} =
          {sp | ∃ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = true} := by ext; simp
      rw [hset, hit_prob]
      exact spoke_union_bound _ (fun w _ => (hq (p, w)).1) fun w _ => (hq (p, w)).2
    · simp only [hp, false_implies, ↓reduceIte, Set.ofPred_true, bernProb_univ, le_rfl]
  calc ∏ p : Fin 6,
        bernProb (fun w => q (p, w)) {sp | p ∈ reqP → ∃ w : Fin (k + 1), sp w = true}
      ≤ ∏ p : Fin 6, (if p ∈ reqP then ∑ w : Fin (k + 1), q (p, w) else 1) := by
        gcongr with p _
        · intro p _; exact bernProb_nonneg (fun w => hq (p, w)) _
        · exact hfac p
    _ = ∏ p ∈ reqP, ∑ w : Fin (k + 1), q (p, w) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

end Percolation.BondChain.Spokes
