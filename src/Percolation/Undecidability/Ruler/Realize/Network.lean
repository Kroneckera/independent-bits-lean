/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Tests
public import Percolation.Undecidability.Site.Network.HitSets

/-!
# Contact network for ordered names

See `GUIDE.md` §10. Each port samples names at the same site probability. Within a group unequal
names make contact; across groups a comparison determines the shift. An exterior terminal reads
two complementary rank ranges.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-- The individual rate lies strictly between zero and one for an interior guard rate. -/
theorem siteProb_mem_Ioo {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    siteProb k t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hk)
  have h1t0 : 0 < 1 - t := by linarith
  have h1t1 : 1 - t < 1 := by linarith
  have hr0 : 0 < (1 - t) ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos h1t0 _
  have hr1 : (1 - t) ^ ((k : ℝ)⁻¹) < 1 := Real.rpow_lt_one h1t0.le h1t1 hk0
  exact ⟨by unfold siteProb; linarith, by unfold siteProb; linarith⟩

/-- The deterministic contact graph on `L ⊕ (Σ _ : Fin 18, Fin k)` for the `k`-name ruler with
output thresholds `thresh : L → Fin (k + 1)` on distinct same-group ports `x₀, y₀`. -/
def rulerGraph (k : ℕ) {L : Type*} (x₀ y₀ : Port18) (thresh : L → Fin (k + 1)) :
    SimpleGraph (L ⊕ Σ _i : Fin 18, Fin k) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl l, .inr ⟨i, c⟩ =>
        (port18Equiv.symm i = x₀ ∧ c.val < (thresh l).val) ∨
        (port18Equiv.symm i = y₀ ∧ (thresh l).val ≤ c.val)
    | .inr ⟨i₁, c₁⟩, .inr ⟨i₂, c₂⟩ =>
        let p₁ := port18Equiv.symm i₁
        let p₂ := port18Equiv.symm i₂
        (p₁.1 = p₂.1 ∧ p₁ ≠ p₂ ∧ c₁ ≠ c₂) ∨
        (Facing p₁ p₂ ∧ p₂ = matePort p₁ p₂.1 (rankSignZ c₁ c₂))
    | _, _ => False

/-- The deterministic-environment `ContactExperiment` realizing the `k`-name ruler with exact
guard rate `t` at every port. -/
noncomputable def rulerContactExp (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ContactExperiment 18 L (fun _ => t) where
  Env := Unit
  fintypeEnv := inferInstance
  decEqEnv := inferInstance
  envW := fun _ => 1
  envW_nonneg := fun _ => zero_le_one
  sum_envW := by simp
  numSites := fun _ _ => k
  siteP := fun _ _ _ => siteProb k t
  siteP_mem := fun _ _ _ =>
    let h := siteProb_mem_Ioo hk ht0 ht1
    ⟨h.1.le, h.2.le⟩
  prod_one_sub_siteP := fun _ _ => by
    rw [prod_const, card_univ, Fintype.card_fin, one_sub_siteProb_pow hk ht1.le]
  graph := fun _ => rulerGraph k x₀ y₀ thresh

/-- In a deterministic-environment (`Unit`) contact experiment, every environment covariance is `0`.
-/
theorem rulerContactExp_envCov_eq_zero (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (F G : Unit → ℝ) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).envCov F G = 0 := by
  change ∑ z : Unit, (1 : ℝ) * (F z * G z) -
    (∑ z : Unit, (1 : ℝ) * F z) * (∑ z : Unit, (1 : ℝ) * G z) = 0
  simp

/-- Direct contacts on the ports determined by the sets of open names. -/
def rulerDirectGraph {k : ℕ} (W : (i : Fin 18) → Finset (Fin k)) : SimpleGraph Port18 :=
  SimpleGraph.fromRel fun a b =>
    (a.1 = b.1 ∧ a ≠ b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b), c₁ ≠ c₂) ∨
    (Facing a b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b),
      b = matePort a b.1 (rankSignZ c₁ c₂))

private lemma ruler_pairRel_symm {k : ℕ} {p₁ p₂ : Port18} {c₁ c₂ : Fin k}
    (h : (p₁.1 = p₂.1 ∧ p₁ ≠ p₂ ∧ c₁ ≠ c₂) ∨
      (Facing p₁ p₂ ∧ p₂ = matePort p₁ p₂.1 (rankSignZ c₁ c₂))) :
    (p₂.1 = p₁.1 ∧ p₂ ≠ p₁ ∧ c₂ ≠ c₁) ∨
      (Facing p₂ p₁ ∧ p₁ = matePort p₂ p₁.1 (rankSignZ c₂ c₁)) := by
  rcases h with ⟨hg, hne, hc⟩ | ⟨hf, hm⟩
  · exact .inl ⟨hg.symm, hne.symm, hc.symm⟩
  · refine .inr ⟨hf.symm, ?_⟩
    rw [hm, rankSignZ_comm c₁ c₂, matePort_matePort]

/-- Adjacent ports have conflicting names or a facing comparison edge. -/
lemma rulerDirectGraph_adj_iff {k : ℕ} (W : (i : Fin 18) → Finset (Fin k))
    (a b : Port18) :
    (rulerDirectGraph W).Adj a b ↔
      (a.1 = b.1 ∧ a ≠ b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b), c₁ ≠ c₂) ∨
      (Facing a b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b),
        b = matePort a b.1 (rankSignZ c₁ c₂)) := by
  rw [rulerDirectGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with ⟨hg, hne, c₂, hc₂, c₁, hc₁, hcc⟩ | ⟨hf, c₂, hc₂, c₁, hc₁, hm⟩
      · exact .inl ⟨hg.symm, hne.symm, c₁, hc₁, c₂, hc₂, hcc.symm⟩
      · refine .inr ⟨hf.symm, c₁, hc₁, c₂, hc₂, ?_⟩
        rw [hm, rankSignZ_comm c₂ c₁, matePort_matePort]
  · intro h
    refine ⟨?_, .inl h⟩
    rcases h with ⟨_, hne, _⟩ | ⟨hf, _⟩
    · exact hne
    · exact fun heq => hf.1 (congrArg Prod.fst heq)

private lemma rulerGraph_adj_inl_inr_iff (k : ℕ) {L : Type*} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) (l : L) (i : Fin 18) (c : Fin k) :
    (rulerGraph k x₀ y₀ thresh).Adj (.inl l) (.inr ⟨i, c⟩) ↔
      (port18Equiv.symm i = x₀ ∧ c.val < (thresh l).val) ∨
      (port18Equiv.symm i = y₀ ∧ (thresh l).val ≤ c.val) := by
  simp [rulerGraph, SimpleGraph.fromRel_adj]

private lemma rulerGraph_adj_inr_inr_iff (k : ℕ) {L : Type*} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) (i₁ i₂ : Fin 18) (c₁ c₂ : Fin k) :
    (rulerGraph k x₀ y₀ thresh).Adj (.inr ⟨i₁, c₁⟩) (.inr ⟨i₂, c₂⟩) ↔
      let p₁ := port18Equiv.symm i₁
      let p₂ := port18Equiv.symm i₂
      (p₁.1 = p₂.1 ∧ p₁ ≠ p₂ ∧ c₁ ≠ c₂) ∨
      (Facing p₁ p₂ ∧ p₂ = matePort p₁ p₂.1 (rankSignZ c₁ c₂)) := by
  dsimp only
  rw [rulerGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ruler_pairRel_symm h
  · intro h
    refine ⟨?_, .inl h⟩
    intro heq
    have hi : i₁ = i₂ := congrArg Sigma.fst (Sum.inr.inj heq)
    subst hi
    rcases h with ⟨_, hne, _⟩ | ⟨hf, _⟩
    · exact hne rfl
    · exact hf.1 rfl

private lemma rulerGraph_not_adj_inl_inl (k : ℕ) {L : Type*} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) (l₁ l₂ : L) :
    ¬(rulerGraph k x₀ y₀ thresh).Adj (.inl l₁) (.inl l₂) := by
  simp [rulerGraph, SimpleGraph.fromRel_adj]

/-- There are no edges between exterior terminals. -/
lemma ruler_contactGraph_adj_inl_inl (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (W : (i : Fin 18) → Finset (Fin k)) (l₁ l₂ : L) :
    ¬((rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).contactGraph () W).Adj (.inl l₁) (.inl l₂) := by
  intro hadj
  obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hadj
  · exact rulerGraph_not_adj_inl_inl k x₀ y₀ thresh l₁ l₂ hrel
  · exact rulerGraph_not_adj_inl_inl k x₀ y₀ thresh l₂ l₁ hrel

/-- An exterior terminal sees precisely the prescribed side of its threshold. -/
lemma ruler_contactGraph_adj_inl_inr_iff (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (W : (i : Fin 18) → Finset (Fin k)) (l : L) (i : Fin 18) :
    ((rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).contactGraph () W).Adj (.inl l) (.inr i) ↔
      ∃ c ∈ W i,
        (port18Equiv.symm i = x₀ ∧ c.val < (thresh l).val) ∨
        (port18Equiv.symm i = y₀ ∧ (thresh l).val ≤ c.val) := by
  constructor
  · intro hadj
    obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hadj
    · obtain ⟨c, hcW, hrg⟩ := hrel
      exact ⟨c, hcW, (rulerGraph_adj_inl_inr_iff k x₀ y₀ thresh l i c).1 hrg⟩
    · exact hrel.elim
  · rintro ⟨c, hcW, hcond⟩
    refine (SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl ⟨c, hcW, ?_⟩⟩
    exact (rulerGraph_adj_inl_inr_iff k x₀ y₀ thresh l i c).2 hcond

/-- Port adjacency in the contact graph agrees with direct name adjacency. -/
lemma ruler_contactGraph_adj_inr_inr_iff (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (W : (i : Fin 18) → Finset (Fin k)) (i j : Fin 18) :
    ((rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).contactGraph () W).Adj (.inr i) (.inr j) ↔
      (rulerDirectGraph W).Adj (port18Equiv.symm i) (port18Equiv.symm j) := by
  have hhalf : ∀ a b : Fin 18,
      (a ≠ b ∧ ∃ c₁ ∈ W a, ∃ c₂ ∈ W b,
        (rulerGraph k x₀ y₀ thresh).Adj (.inr ⟨a, c₁⟩) (.inr ⟨b, c₂⟩)) →
      (rulerDirectGraph W).Adj (port18Equiv.symm a) (port18Equiv.symm b) := by
    rintro a b ⟨_, c₁, hc₁, c₂, hc₂, hrg⟩
    rw [rulerDirectGraph_adj_iff]
    rcases (rulerGraph_adj_inr_inr_iff k x₀ y₀ thresh a b c₁ c₂).1 hrg with
      ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2, c₁, by simpa using hc₁, c₂, by simpa using hc₂, h3⟩
    · exact .inr ⟨h1, c₁, by simpa using hc₁, c₂, by simpa using hc₂, h2⟩
  constructor
  · intro hadj
    obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hadj
    · exact hhalf i j hrel
    · exact (hhalf j i hrel).symm
  · intro hadj
    rw [rulerDirectGraph_adj_iff] at hadj
    refine (SimpleGraph.fromRel_adj ..).2 ?_
    rcases hadj with ⟨hgab, hne, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, c₁, hc₁, c₂, hc₂, hm⟩
    · have hij : i ≠ j := fun e => hne (by rw [e])
      rw [Equiv.apply_symm_apply] at hc₁ hc₂
      refine ⟨fun e => hij (Sum.inr.inj e), .inl ⟨hij, c₁, hc₁, c₂, hc₂, ?_⟩⟩
      exact (rulerGraph_adj_inr_inr_iff k x₀ y₀ thresh i j c₁ c₂).2 (.inl ⟨hgab, hne, hcc⟩)
    · have hij : i ≠ j := fun e => hf.1 (by rw [e])
      rw [Equiv.apply_symm_apply] at hc₁ hc₂
      refine ⟨fun e => hij (Sum.inr.inj e), .inl ⟨hij, c₁, hc₁, c₂, hc₂, ?_⟩⟩
      exact (rulerGraph_adj_inr_inr_iff k x₀ y₀ thresh i j c₁ c₂).2 (.inr ⟨hf, hm⟩)

end Percolation.SiteRuler
