/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import Percolation.Lattice.Basic
public import Percolation.Tools.Probability.Bonferroni

/-!
# Shortest paths with one step down

The shortest paths from `eⱼ` to `a eᵢ`, `j ≠ i`, go `k` steps in the direction `eᵢ`, make one step
down to the axis, and go on along the axis. The column `k` of the step down is one of the numbers
`0, …, a`.

* `Lattice.conn_add_nsmul_step`: open bonds along a segment connect its ends.
* `Lattice.ladderPath i j a k`: the bonds of the path that steps down in the column `k`;
  `Lattice.conn_of_ladderPath`: if they are open, then `eⱼ` is connected to `a eᵢ`.
* `Lattice.card_ladderPath_le`, `Lattice.add_three_le_card_ladderPath_union`: one path has at most
  `a + 1` bonds, two different paths have at least `a + 3` bonds together.
* `Lattice.le_twoPoint_step_nsmul_step`: `(a + 1) p ^ (a + 1) (1 - a p²) ≤ τ(eⱼ, a eᵢ)`, at every
  bias, by Bonferroni's inequality.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {i j : Fin d} {a k : ℕ}

/-- Different multiples of a step are different sites. -/
theorem nsmul_step_injective (i : Fin d) : Function.Injective fun n : ℕ => n • step i :=
  fun m n h => by simpa using congrFun h i

/-- Open bonds along a segment in the direction `i` connect its ends. -/
theorem conn_add_nsmul_step {ω : Bond d → Bool} {x : Site d} (i : Fin d) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ l, m ≤ l → l < n → ω (x + l • step i, i) = true) :
    (network d).conn ω (x + m • step i) (x + n • step i) := by
  induction n, hmn using Nat.le_induction with
  | base => exact ((network d).conn ω).refl' _
  | succ n hmn ih =>
    refine ((network d).conn ω).trans' (ih fun l h₁ h₂ => h l h₁ (h₂.trans n.lt_succ_self))
      (Network.conn_of_mem_members (h n hmn n.lt_succ_self) ?_ ?_)
    · exact Finset.mem_insert_self _ _
    · rw [members_network, succ_nsmul, ← add_assoc]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The shortest path from `eⱼ` to `a eᵢ` that steps down in the column `k`: the bonds from `eⱼ` to
`eⱼ + k eᵢ`, the bond from there to `k eᵢ`, and the bonds from `k eᵢ` to `a eᵢ`. -/
def ladderPath (i j : Fin d) (a k : ℕ) : Finset (Bond d) :=
  (Finset.range k).image (fun l => (step j + l • step i, i)) ∪
    insert (k • step i, j) ((Finset.Ico k a).image fun l => (l • step i, i))

/-- Membership in `Lattice.ladderPath`. -/
theorem mem_ladderPath {e : Bond d} : e ∈ ladderPath i j a k ↔
    (∃ l < k, (step j + l • step i, i) = e) ∨ e = (k • step i, j) ∨
      ∃ l, (k ≤ l ∧ l < a) ∧ (l • step i, i) = e := by
  simp only [ladderPath, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    Finset.mem_Ico]

/-- If the bonds of a ladder path are open, its ends are connected. -/
theorem conn_of_ladderPath (hk : k ≤ a) {ω : Bond d → Bool}
    (h : ∀ e ∈ ladderPath i j a k, ω e = true) :
    (network d).conn ω (step j) (a • step i) := by
  have h₁ := conn_add_nsmul_step (ω := ω) (x := step j) i k.zero_le fun l _ hl =>
    h _ (mem_ladderPath.2 (.inl ⟨l, hl, rfl⟩))
  have h₂ : (network d).conn ω (step j + k • step i) (k • step i) :=
    Network.conn_of_mem_members (h _ (mem_ladderPath.2 (.inr (.inl rfl))))
      (by simp [members_network, add_comm]) (by simp [members_network])
  have h₃ := conn_add_nsmul_step (ω := ω) (x := 0) i hk fun l hl hl' =>
    h _ (mem_ladderPath.2 (.inr (.inr ⟨l, ⟨hl, hl'⟩, by simp⟩)))
  rw [zero_nsmul, add_zero] at h₁
  rw [zero_add, zero_add] at h₃
  exact ((network d).conn ω).trans' h₁ (((network d).conn ω).trans' h₂ h₃)

/-- A ladder path to `a eᵢ` has at most `a + 1` bonds. -/
theorem card_ladderPath_le (hk : k ≤ a) : (ladderPath i j a k).card ≤ a + 1 := by
  calc (ladderPath i j a k).card ≤ k + ((a - k) + 1) := by
        refine (Finset.card_union_le _ _).trans
          (add_le_add ?_ ((Finset.card_insert_le _ _).trans ?_))
        · exact Finset.card_image_le.trans_eq (Finset.card_range k)
        · exact Nat.succ_le_succ (Finset.card_image_le.trans_eq (Nat.card_Ico k a))
    _ = a + 1 := by omega

/-- The bond from `l eᵢ` to `l eᵢ + eⱼ` belongs only to the path that steps down in the column
`l`. -/
theorem nsmul_step_mem_ladderPath_iff (hij : i ≠ j) {l : ℕ} :
    (l • step i, j) ∈ ladderPath i j a k ↔ l = k := by
  simp only [mem_ladderPath, Prod.mk.injEq, hij, and_false, and_true, exists_false, false_or,
    or_false]
  exact (nsmul_step_injective i).eq_iff

/-- Two different ladder paths have at least `a + 3` bonds together. -/
theorem add_three_le_card_ladderPath_union (hij : i ≠ j) {k' : ℕ} (hkk : k < k') (hk' : k' ≤ a) :
    a + 3 ≤ (ladderPath i j a k ∪ ladderPath i j a k').card := by
  have hinj := nsmul_step_injective i
  set A := (Finset.range k').image fun l : ℕ => ((step j + l • step i, i) : Bond d)
  set B := (Finset.Ico k a).image fun l : ℕ => ((l • step i, i) : Bond d)
  set D : Finset (Bond d) := {(k • step i, j), (k' • step i, j)}
  have hA : A.card = k' := by
    rw [Finset.card_image_of_injective _ fun m n h =>
      hinj (add_left_cancel (congrArg Prod.fst h)),
      Finset.card_range]
  have hB : B.card = a - k := by
    rw [Finset.card_image_of_injective _ fun m n h =>
      hinj (congrArg Prod.fst h), Nat.card_Ico]
  have hD : D.card = 2 := Finset.card_pair fun h => hkk.ne (hinj (congrArg Prod.fst h))
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨n, -, h⟩ := Finset.mem_image.1 he'
    simpa [step_of_ne hij.symm] using congrFun (congrArg Prod.fst h) j
  have hABD : Disjoint (A ∪ B) D := by
    refine Finset.disjoint_left.2 fun e he he' => hij ?_
    have h₁ : e.2 = i := by
      rcases Finset.mem_union.1 he with he | he <;> obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he <;>
        rfl
    have h₂ : e.2 = j := by
      rcases Finset.mem_insert.1 he' with rfl | he'
      exacts [rfl, by rw [Finset.mem_singleton.1 he']]
    exact h₁.symm.trans h₂
  calc a + 3 ≤ (A ∪ B ∪ D).card := by
        rw [Finset.card_union_of_disjoint hABD, Finset.card_union_of_disjoint hAB, hA, hB, hD]
        omega
    _ ≤ _ := Finset.card_le_card fun e he => by
        simp only [A, B, D, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico,
          Finset.mem_insert, Finset.mem_singleton] at he
        rw [Finset.mem_union, mem_ladderPath, mem_ladderPath]
        rcases he with (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) | rfl | rfl
        · exact .inr (.inl ⟨l, hl, rfl⟩)
        · exact .inl (.inr (.inr ⟨l, hl, rfl⟩))
        · exact .inl (.inr (.inl rfl))
        · exact .inr (.inr (.inl rfl))

/-- **A lower bound above the axis**: `(a + 1) p ^ (a + 1) (1 - a p²) ≤ τ(eⱼ, a eᵢ)`, at every bias.
Each of the `a + 1` ladder paths is open with probability at least `p ^ (a + 1)`, and two of them
are open together with probability at most `p ^ (a + 3)`. -/
theorem le_twoPoint_step_nsmul_step (p : unitInterval) (hij : i ≠ j) (a : ℕ) :
    (a + 1) * (p : ℝ) ^ (a + 1) * (1 - a * p ^ 2) ≤ twoPoint p (step j) (a • step i) := by
  have hp := unitInterval.nonneg p
  have hp₁ := unitInterval.le_one p
  set A : ℕ → Set (Bond d → Bool) := fun k => {ω | ∀ e ∈ ladderPath i j a k, ω e = true}
  have hprob : ∀ F : Finset (Bond d), (law d p).real {ω | ∀ e ∈ F, ω e = true} = p ^ F.card :=
    fun F => by rw [law_def, bernMeasure_forall_mem, Finset.prod_const]
  have h₁ : ∀ k ∈ Finset.range (a + 1), (p : ℝ) ^ (a + 1) ≤ (law d p).real (A k) := fun k hk => by
    rw [hprob]
    exact pow_le_pow_of_le_one hp hp₁ (card_ladderPath_le (Finset.mem_range_succ_iff.1 hk))
  have h₂ : ∀ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a + 1) with l < k,
      (law d p).real (A l ∩ A k) ≤ a * (p : ℝ) ^ (a + 3) := fun k hk => by
    have hk := Finset.mem_range_succ_iff.1 hk
    calc _ ≤ ((Finset.range (a + 1)).filter (· < k)).card • (p : ℝ) ^ (a + 3) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
          have : A l ∩ A k = {ω | ∀ e ∈ ladderPath i j a l ∪ ladderPath i j a k, ω e = true} := by
            ext ω
            simp only [A, Finset.mem_union, or_imp, forall_and]
            rfl
          rw [this, hprob]
          exact pow_le_pow_of_le_one hp hp₁
            (add_three_le_card_ladderPath_union hij (Finset.mem_filter.1 hl).2 hk)
      _ ≤ a * (p : ℝ) ^ (a + 3) := by
          rw [nsmul_eq_mul]
          gcongr
          refine (Finset.card_le_card (t := Finset.range k) fun l hl => ?_).trans
            ((Finset.card_range k).trans_le hk)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
  have hsub : (⋃ k ∈ Finset.range (a + 1), A k) ⊆ {ω | (network d).conn ω (step j) (a • step i)} :=
    Set.iUnion₂_subset fun k hk ω hω => conn_of_ladderPath (Finset.mem_range_succ_iff.1 hk) hω
  calc (a + 1) * (p : ℝ) ^ (a + 1) * (1 - a * p ^ 2)
      = ∑ k ∈ Finset.range (a + 1), (p : ℝ) ^ (a + 1) -
          ∑ k ∈ Finset.range (a + 1), a * (p : ℝ) ^ (a + 3) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ k ∈ Finset.range (a + 1), (law d p).real (A k) - ∑ k ∈ Finset.range (a + 1),
          ∑ l ∈ Finset.range (a + 1) with l < k, (law d p).real (A l ∩ A k) :=
        sub_le_sub (Finset.sum_le_sum h₁) (Finset.sum_le_sum h₂)
    _ ≤ (law d p).real (⋃ k ∈ Finset.range (a + 1), A k) :=
        sum_measureReal_sub_le_measureReal_biUnion _ _ fun _ _ =>
          measurableSet_forall_mem_eq _ true
    _ ≤ twoPoint p (step j) (a • step i) := measureReal_mono hsub

end Percolation.Lattice
