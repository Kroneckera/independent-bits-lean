/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Cayley

/-!
# Generators maximize the connection probability: finite groups

Outline: `GUIDE.md` §12.8.

Open the bonds `{g, g + s j}` of the Cayley network of a finite additive group independently with
probability `p j`. The comparison of two steps inside a finite part of a group
(`Network.log_mul_meanSeparated_sub_add_le`) applies to the whole group, and an automorphism makes
the two mean numbers of clusters equal.

* `Network.bernProb_conn_cayley_add_le`: **the strict gap in a finite group**. If an automorphism
  `φ` fixes all steps except `s i`, and `φ (s i) ≠ ± s i`, then
  `P(0 ↔ s i) ≥ P(0 ↔ φ (s i)) + (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`.
* `Network.bernProb_conn_cayley_le`: without the condition `φ (s i) ≠ ± s i`,
  `P(0 ↔ s i) ≥ P(0 ↔ φ (s i))`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {Γ ι : Type*} [Fintype Γ] [DecidableEq Γ] [AddGroup Γ] [Fintype ι] [DecidableEq ι]
  {s : ι → Γ} {p : ι → ℝ}

/-- An additive equivalence that permutes the steps, and the biases with them, preserves the
connection probabilities. -/
theorem bernProb_conn_cayley_map (φ : Γ ≃+ Γ) (π : Equiv.Perm ι) (hφ : ∀ j, φ (s j) = s (π j))
    (hp : ∀ j, p (π j) = p j) (g h : Γ) :
    bernProb (fun e => p e.2) {ω | (cayley s).conn ω (φ g) (φ h)} =
      bernProb (fun e => p e.2) {ω | (cayley s).conn ω g h} := by
  refine (bernProb_conn_relabel (G := cayley s) φ.toEquiv (φ.toEquiv.prodCongr π)
    (fun e v => ?_) _ g h).trans ?_
  · simp [← hφ, ← map_add, φ.injective.eq_iff]
  · simp only [Function.comp_def, Equiv.prodCongr_apply, Prod.map_snd, hp]

/-- The connection probabilities are invariant under translations. -/
theorem bernProb_conn_cayley_add_left (s : ι → Γ) (p : ι → ℝ) (a g h : Γ) :
    bernProb (fun e => p e.2) {ω | (cayley s).conn ω (a + g) (a + h)} =
      bernProb (fun e => p e.2) {ω | (cayley s).conn ω g h} :=
  bernProb_conn_relabel (G := cayley s) (Equiv.addLeft a) ((Equiv.addLeft a).prodCongr (.refl ι))
    (fun e v => by simp [add_assoc]) _ g h

/-- The connection probabilities of the displacements `z` and `-z` agree. -/
theorem bernProb_conn_cayley_neg (s : ι → Γ) (p : ι → ℝ) (z : Γ) :
    bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 (-z)} =
      bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 z} := by
  rw [← bernProb_conn_cayley_add_left s p z 0 (-z), add_zero, add_neg_cancel]
  exact congrArg _ (Set.ext fun ω => ((cayley s).conn ω).comm')

/-- In a finite group, the mean number of separated pairs at `z` is `|Γ| P(0 ↮ z)`. -/
private theorem meanSeparated_refl (s : ι → Γ) (p : ι → ℝ) (z : Γ) :
    meanSeparated (.refl Γ) s p z = Fintype.card Γ *
      (1 - bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 z}) := by
  rw [meanSeparated, cayleyOn_refl, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun v _ => ?_
  simp only [Function.Embedding.refl_apply, filter_eq', mem_univ, ite_true, sum_singleton]
  have h := bernProb_conn_cayley_add_left s p v 0 z
  rw [add_zero] at h
  rw [← h, ← bernProb_compl, Set.compl_ofPred]

/-- **The strict gap in a finite group.** Let the bonds `{g, g + s j}` be open independently with
the probabilities `p j`. If the automorphism `φ` fixes every step except `s i`, and
`φ (s i) ≠ ± s i`, then

`P(0 ↔ s i) ≥ P(0 ↔ φ (s i)) + (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`. -/
theorem bernProb_conn_cayley_add_le (hp : IsBias p) {i : ι} (φ : Γ ≃+ Γ)
    (hφ : ∀ j ≠ i, φ (s j) = s j) (h₁ : φ (s i) ≠ s i) (h₂ : φ (s i) ≠ -s i) :
    bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 (φ (s i))} +
        p i / (1 - p i) * ∏ j, (1 - p j) ^ 4 ≤
      bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 (s i)} := by
  -- the gap as a polynomial in the biases
  have hpoly : ∀ q : ι → ℝ, q i / (1 - q i) * ∏ j, (1 - q j) ^ 4 =
      q i * (1 - q i) ^ 3 * ∏ j ∈ univ.erase i, (1 - q j) ^ 4 := fun q => by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    rcases eq_or_ne (1 - q i) 0 with h | h
    · simp [h]
    · field_simp
  simp only [hpoly]
  have hcont : ∀ z : Γ, Continuous fun q : ι → ℝ =>
      bernProb (fun e : Γ × ι => q e.2) {ω | (cayley s).conn ω 0 z} := fun z =>
    (continuous_bernProb _).comp (continuous_pi fun e => continuous_apply e.2)
  refine hp.mem_of_isClosed (S := {q | bernProb (fun e => q e.2)
      {ω | (cayley s).conn ω 0 (φ (s i))} + q i * (1 - q i) ^ 3 *
        ∏ j ∈ univ.erase i, (1 - q j) ^ 4 ≤
      bernProb (fun e => q e.2) {ω | (cayley s).conn ω 0 (s i)}})
    (isClosed_le ((hcont _).add (by fun_prop)) (hcont _)) fun q hq => ?_
  have hs : s i ≠ 0 := fun h => h₁ (by rw [h, map_zero])
  have key := log_mul_meanSeparated_sub_add_le (.refl Γ) hs
    ((map_ne_zero_iff φ φ.injective).2 hs) h₁ h₂ (fun j => (hq j).1.le) (fun j => (hq j).2)
    (m := Fintype.card Γ) (by simp) (by simp)
  -- the automorphism carries the network with the steps `s` to the network at the end
  have hends : (cayleyOn (.refl Γ) (Function.update s i (φ (s i)))).meanClusters
      (fun e => q e.2) = (cayleyOn (.refl Γ) s).meanClusters fun e => q e.2 := by
    have hupd : Function.update s i (φ (s i)) = φ ∘ s := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj, hφ j hj]
    rw [hupd, cayleyOn_refl, cayleyOn_refl]
    exact meanClusters_relabel φ.toEquiv (φ.toEquiv.prodCongr (.refl ι))
      (fun e v => by simp [← map_add, φ.injective.eq_iff]) _
  rw [hends, sub_self, meanSeparated_refl, meanSeparated_refl, hpoly] at key
  have hlog : 0 < -Real.log (1 - q i) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 (hq i).2) (sub_lt_self _ (hq i).1))
  have hcard : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have h := nonpos_of_mul_nonpos_right key hlog
  rw [← mul_sub, ← mul_add] at h
  have h' := nonpos_of_mul_nonpos_right h hcard
  change _ ≤ _
  linarith

/-- **Generators maximize the connection probability**: if the automorphism `φ` fixes every step
except `s i`, then `P(0 ↔ s i) ≥ P(0 ↔ φ (s i))`. -/
theorem bernProb_conn_cayley_le (hp : IsBias p) {i : ι} (φ : Γ ≃+ Γ)
    (hφ : ∀ j ≠ i, φ (s j) = s j) :
    bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 (φ (s i))} ≤
      bernProb (fun e => p e.2) {ω | (cayley s).conn ω 0 (s i)} := by
  by_cases h₁ : φ (s i) = s i
  · rw [h₁]
  by_cases h₂ : φ (s i) = -s i
  · rw [h₂, bernProb_conn_cayley_neg]
  refine (le_add_of_nonneg_right ?_).trans (bernProb_conn_cayley_add_le hp φ hφ h₁ h₂)
  have hq : ∀ j, 0 ≤ 1 - p j := fun j => sub_nonneg.2 (hp j).2
  exact mul_nonneg (div_nonneg (hp i).1 (hq i)) (prod_nonneg fun j _ => pow_nonneg (hq j) 4)

end Percolation.Network
