/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.PushForward
public import PosetLaws.Laws.Association
public import PosetLaws.Laws.Interpolation
public import Mathlib.Analysis.MeanInequalities

/-!
# Two pairs of independent events, cut into four pieces

Let `ν` be a limit of laws of increasing maps of independent bits into a finite poset `P`, and let
`A i`, `B j` (`i, j ∈ {0, 1}`) be up-sets with `B j ⊆ A i` up to mass zero. Suppose that the two
events `A i` are independent, and that the two events `B j` are independent.

* **Four pieces** (`exists_four_pieces`): there are four more random bits `Z i j`, so that the
  enlarged law is still a limit of laws of increasing maps of independent bits, with
  `1_{B j} ≤ Z i j ≤ 1_{A i}` almost surely, and the two bits of every row and of every column are
  independent. For `t i j = P(Z i j = 1)` it follows that `1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)`
  and `ν(B j) ≤ t 0 j * t 1 j` (`piece_probabilities`, `exists_piece_probabilities`).
* **The double diamond** (`rpow_add_rpow_le_one_of_independent_pairs`):
  `ν(neither A 0 nor A 1) ^ (1/4) + ν(B 0 ∩ B 1) ^ (1/4) ≤ 1`.

The pieces are put in one after the other with the interpolation theorem; `exists_set_bit` is one
step, on the poset `P × {0, 1}^κ`.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

variable {P : Type*} [Fintype P] [DecidableEq P]

/-! ### Setting one bit -/

section Bits

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The event that the additional bit `k` is `1`. -/
def bitSet (P : Type*) [Fintype P] (k : κ) : Finset (P × (κ → Bool)) :=
  univ.filter fun r => r.2 k = true

omit [DecidableEq P] in
/-- Membership in `bitSet`. -/
@[simp]
theorem mem_bitSet {k : κ} {r : P × (κ → Bool)} : r ∈ bitSet P k ↔ r.2 k = true := by
  simp [bitSet]

/-- An event on `P × {0, 1}^κ` ignores the bit `k`. -/
def IgnoresBit (k : κ) (A : Finset (P × (κ → Bool))) : Prop :=
  ∀ v z b, (v, update z k b) ∈ A ↔ (v, z) ∈ A

omit [DecidableEq P] in
/-- The event that an additional bit is `1` is an up-set. -/
theorem isUpperSet_bitSet [Preorder P] (k : κ) :
    IsUpperSet (bitSet P k : Set (P × (κ → Bool))) := fun r s hrs hr => by
  simp only [mem_coe, mem_bitSet] at hr ⊢
  exact Bool.le_iff_imp.1 (hrs.2 k) hr

omit [DecidableEq P] in
/-- The event of one bit ignores the other bits. -/
theorem ignoresBit_bitSet {k l : κ} (h : l ≠ k) : IgnoresBit k (bitSet P l) := fun v z b => by
  simp [h]

omit [Fintype P] [DecidableEq P] in
/-- An event of the first coordinate ignores all bits. -/
theorem ignoresBit_product (k : κ) (A : Finset P) :
    IgnoresBit k (A ×ˢ (univ : Finset (κ → Bool))) := fun v z b => by
  simp

omit [Fintype P] [DecidableEq P] in
/-- An up-set of the first coordinate is an up-set of the product. -/
theorem isUpperSet_product_univ [Preorder P] {A : Finset P} (hA : IsUpperSet (A : Set P)) :
    IsUpperSet ((A ×ˢ (univ : Finset (κ → Bool)) : Finset (P × (κ → Bool))) :
      Set (P × (κ → Bool))) := fun r s hrs hr => by
  simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, and_true] at hr ⊢
  exact hA hrs.1 hr

variable [PartialOrder P] [MeasurableSpace P]

/-- **Setting one bit.** Let `μ` be a limit of image laws on `P × {0, 1}^κ`, and let the up-sets
`F`, `L`, `Wᵢ` ignore the bit `k`. If `μ(F \ L) = 0` and every `Wᵢ` is independent of `F` or of `L`,
then the bit `k` can be chosen anew, without a change for the events that ignore it, so that it
lies between `F` and `L` and is independent of every `Wᵢ`. -/
theorem exists_set_bit {μ : P × (κ → Bool) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (P × (κ → Bool)))) (k : κ)
    {F L : Finset (P × (κ → Bool))} (hF : IsUpperSet (F : Set (P × (κ → Bool))))
    (hL : IsUpperSet (L : Set (P × (κ → Bool)))) (hFk : IgnoresBit k F) (hLk : IgnoresBit k L)
    (hFL : ∑ r ∈ F \ L, μ r = 0) {α : Type*} [Finite α] {W : α → Finset (P × (κ → Bool))}
    (hW : ∀ i, IsUpperSet (W i : Set (P × (κ → Bool)))) (hWk : ∀ i, IgnoresBit k (W i))
    (hind : ∀ i, setCov μ F (W i) = 0 ∨ setCov μ L (W i) = 0) :
    ∃ μ' ∈ closure (finiteImageLaws (P × (κ → Bool))),
      (∀ A, IgnoresBit k A → ∑ r ∈ A, μ' r = ∑ r ∈ A, μ r) ∧
      ∑ r ∈ F \ bitSet P k, μ' r = 0 ∧ ∑ r ∈ bitSet P k \ L, μ' r = 0 ∧
      ∀ i, setCov μ' (bitSet P k) (W i) = 0 := by
  obtain ⟨ν', hν', hfst, h0, h1, hcov⟩ := exists_interpolation hμ hF hL hFL hW hind
  -- the new bit replaces the bit `k`
  let g : (P × (κ → Bool)) × Bool → P × (κ → Bool) := fun r => (r.1.1, update r.1.2 k r.2)
  have hg : Monotone g := fun r s hrs => Prod.mk_le_mk.2
    ⟨hrs.1.1, update_le_update_iff.2 ⟨hrs.2, fun i _ => hrs.1.2 i⟩⟩
  have hpre : ∀ A, IgnoresBit k A → (univ.filter fun r => g r ∈ A) = A ×ˢ univ := fun A hA => by
    ext ⟨⟨v, z⟩, b⟩
    simp [g, hA v z b]
  have hbit : (univ.filter fun r => g r ∈ bitSet P k) = univ ×ˢ {true} := by
    ext ⟨⟨v, z⟩, b⟩
    simp [g]
  have hsum : ∀ A, IgnoresBit k A → ∑ r ∈ A, pushMass g ν' r = ∑ r ∈ A, μ r := fun A hA => by
    rw [sum_mem_pushMass, hpre A hA, ← hfst, sum_mem_pushMass]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp
  refine ⟨pushMass g ν', pushMass_mem_closure hg hν', hsum, ?_, ?_, fun i => ?_⟩
  · rw [sum_mem_pushMass]
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨⟨v, z⟩, b⟩ := r
    simp only [g, mem_filter, mem_univ, true_and, mem_sdiff, hFk v z b, mem_bitSet, update_self,
      Bool.not_eq_true] at hr
    rw [hr.2]
    exact h0 _ hr.1
  · rw [sum_mem_pushMass]
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨⟨v, z⟩, b⟩ := r
    simp only [g, mem_filter, mem_univ, true_and, mem_sdiff, hLk v z b, mem_bitSet,
      update_self] at hr
    rw [hr.1]
    exact h1 _ hr.2
  · rw [setCov_pushMass, hbit, hpre _ (hWk i)]
    exact hcov i

end Bits

/-- If the masses of `A`, `B` and `A ∩ B` agree, then the covariances agree. -/
theorem setCov_congr {Q : Type*} [DecidableEq Q] {μ μ' : Q → ℝ} {A B : Finset Q}
    (hA : ∑ r ∈ A, μ' r = ∑ r ∈ A, μ r) (hB : ∑ r ∈ B, μ' r = ∑ r ∈ B, μ r)
    (hAB : ∑ r ∈ A ∩ B, μ' r = ∑ r ∈ A ∩ B, μ r) : setCov μ' A B = setCov μ A B := by
  rw [setCov, setCov, hA, hB, hAB]

/-! ### Four pieces -/

variable [PartialOrder P] [MeasurableSpace P] {ν : P → ℝ} {A B : Bool → Finset P}

/-- **Four pieces.** Let `ν` be a limit of laws of increasing maps of independent bits, and let
`A i`, `B j` be up-sets with `ν(B j \ A i) = 0` such that the two events `A i` are independent and
the two events `B j` are independent. Then there is a limit of such laws on `P × {0, 1}⁴` with the
marginal `ν` whose additional bits `Z i j` satisfy `1_{B j} ≤ Z i j ≤ 1_{A i}` almost surely, and
the two bits in each row and in each column are independent. -/
theorem exists_four_pieces (hν : ν ∈ closure (finiteImageLaws P))
    (hA : ∀ i, IsUpperSet (A i : Set P)) (hB : ∀ j, IsUpperSet (B j : Set P))
    (hBA : ∀ i j, ∑ v ∈ B j \ A i, ν v = 0) (hAA : setCov ν (A false) (A true) = 0)
    (hBB : setCov ν (B false) (B true) = 0) :
    ∃ μ ∈ closure (finiteImageLaws (P × (Bool × Bool → Bool))), pushMass Prod.fst μ = ν ∧
      (∀ i j v z, μ (v, z) ≠ 0 → (v ∈ B j → z (i, j) = true) ∧ (z (i, j) = true → v ∈ A i)) ∧
      (∀ i, setCov μ (bitSet P (i, false)) (bitSet P (i, true)) = 0) ∧
      ∀ j, setCov μ (bitSet P (false, j)) (bitSet P (true, j)) = 0 := by
  -- the events on the product
  let a : Bool → Finset (P × (Bool × Bool → Bool)) := fun i => A i ×ˢ univ
  let b : Bool → Finset (P × (Bool × Bool → Bool)) := fun j => B j ×ˢ univ
  let Z : Bool → Bool → Finset (P × (Bool × Bool → Bool)) := fun i j => bitSet P (i, j)
  have ha : ∀ i, IsUpperSet (a i : Set (P × (Bool × Bool → Bool))) :=
    fun i => isUpperSet_product_univ (hA i)
  have hb : ∀ j, IsUpperSet (b j : Set (P × (Bool × Bool → Bool))) :=
    fun j => isUpperSet_product_univ (hB j)
  have hZ : ∀ i j, IsUpperSet (Z i j : Set (P × (Bool × Bool → Bool))) :=
    fun i j => isUpperSet_bitSet _
  have hak : ∀ i k, IgnoresBit k (a i) := fun i k => ignoresBit_product k _
  have hbk : ∀ j k, IgnoresBit k (b j) := fun j k => ignoresBit_product k _
  have hinter : ∀ {k : Bool × Bool} {C D : Finset (P × (Bool × Bool → Bool))}, IgnoresBit k C →
      IgnoresBit k D → IgnoresBit k (C ∩ D) := fun hC hD v z c => by
    simp only [mem_inter, hC v z c, hD v z c]
  have hsdiff : ∀ {k : Bool × Bool} {C D : Finset (P × (Bool × Bool → Bool))}, IgnoresBit k C →
      IgnoresBit k D → IgnoresBit k (C \ D) := fun hC hD v z c => by
    simp only [mem_sdiff, hC v z c, hD v z c]
  -- the law with all additional bits `0`
  let μ₀ : P × (Bool × Bool → Bool) → ℝ := pushMass (fun v => (v, ⊥)) ν
  have hμ₀ : μ₀ ∈ closure (finiteImageLaws (P × (Bool × Bool → Bool))) :=
    pushMass_mem_closure (fun _ _ h => Prod.mk_le_mk.2 ⟨h, le_rfl⟩) hν
  have h₀ : ∀ C : Finset P, ∑ r ∈ C ×ˢ univ, μ₀ r = ∑ v ∈ C, ν v := fun C => by
    rw [sum_mem_pushMass]
    exact sum_congr (by ext v; simp) fun _ _ => rfl
  have hsub : ∀ C D : Finset P, (C ×ˢ (univ : Finset (Bool × Bool → Bool))) \ (D ×ˢ univ) =
      (C \ D) ×ˢ univ := fun C D => by
    ext r
    simp
  have hint : ∀ C D : Finset P, (C ×ˢ (univ : Finset (Bool × Bool → Bool))) ∩ (D ×ˢ univ) =
      (C ∩ D) ×ˢ univ := fun C D => by
    ext r
    simp
  have aa₀ : setCov μ₀ (a false) (a true) = 0 := by
    rw [setCov, hint, h₀, h₀, h₀]
    exact hAA
  have bb₀ : setCov μ₀ (b false) (b true) = 0 := by
    rw [setCov, hint, h₀, h₀, h₀]
    exact hBB
  have ba₀ : ∀ i j, ∑ r ∈ b j \ a i, μ₀ r = 0 := fun i j => by
    rw [hsub, h₀]
    exact hBA i j
  -- a step that sets the bit `k` keeps the covariances of the events that ignore `k`
  have keep : ∀ {k : Bool × Bool} {μ μ' : P × (Bool × Bool → Bool) → ℝ},
      (∀ C, IgnoresBit k C → ∑ r ∈ C, μ' r = ∑ r ∈ C, μ r) → ∀ {C D}, IgnoresBit k C →
      IgnoresBit k D → setCov μ' C D = setCov μ C D := fun h C D hC hD =>
    setCov_congr (h C hC) (h D hD) (h _ (hinter hC hD))
  -- step 1: the piece `(0, 0)` between `B 0` and `A 0`, independent of `B 1` and `A 1`
  obtain ⟨μ₁, hμ₁, k₁, l₁, u₁, c₁⟩ := exists_set_bit hμ₀ (false, false) (hb false) (ha false)
    (hbk _ _) (hak _ _) (ba₀ _ _) (W := fun i => cond i (b true) (a true))
    (Bool.forall_bool.2 ⟨ha _, hb _⟩) (Bool.forall_bool.2 ⟨hak _ _, hbk _ _⟩)
    (Bool.forall_bool.2 ⟨Or.inr aa₀, Or.inl bb₀⟩)
  have aa₁ := (keep k₁ (hak _ _) (hak _ _)).trans aa₀
  have bb₁ := (keep k₁ (hbk _ _) (hbk _ _)).trans bb₀
  have ba₁ : ∀ i j, ∑ r ∈ b j \ a i, μ₁ r = 0 := fun i j =>
    (k₁ _ (hsdiff (hbk _ _) (hak _ _))).trans (ba₀ i j)
  have za₁ : setCov μ₁ (Z false false) (a true) = 0 := c₁ false
  have zb₁ : setCov μ₁ (Z false false) (b true) = 0 := c₁ true
  -- step 2: the piece `(0, 1)` between `B 1` and `A 0`, independent of the first one and `A 1`
  have i₂ : IgnoresBit (false, true) (Z false false) := ignoresBit_bitSet (by decide)
  obtain ⟨μ₂, hμ₂, k₂, l₂, u₂, c₂⟩ := exists_set_bit hμ₁ (false, true) (hb true) (ha false)
    (hbk _ _) (hak _ _) (ba₁ _ _) (W := fun i => cond i (Z false false) (a true))
    (Bool.forall_bool.2 ⟨ha _, hZ _ _⟩) (Bool.forall_bool.2 ⟨hak _ _, i₂⟩)
    (Bool.forall_bool.2 ⟨Or.inr aa₁, Or.inl ((setCov_comm _ _ _).trans zb₁)⟩)
  have bb₂ := (keep k₂ (hbk _ _) (hbk _ _)).trans bb₁
  have ba₂ : ∀ i j, ∑ r ∈ b j \ a i, μ₂ r = 0 := fun i j =>
    (k₂ _ (hsdiff (hbk _ _) (hak _ _))).trans (ba₁ i j)
  have za₂ := (keep k₂ i₂ (hak _ _)).trans za₁
  have zz₂ : setCov μ₂ (Z false true) (Z false false) = 0 := c₂ true
  have ya₂ : setCov μ₂ (Z false true) (a true) = 0 := c₂ false
  -- step 3: the piece `(1, 0)` between `B 0` and `A 1`, independent of the first one and `B 1`
  have i₃ : IgnoresBit (true, false) (Z false false) := ignoresBit_bitSet (by decide)
  have j₃ : IgnoresBit (true, false) (Z false true) := ignoresBit_bitSet (by decide)
  obtain ⟨μ₃, hμ₃, k₃, l₃, u₃, c₃⟩ := exists_set_bit hμ₂ (true, false) (hb false) (ha true)
    (hbk _ _) (hak _ _) (ba₂ _ _) (W := fun i => cond i (Z false false) (b true))
    (Bool.forall_bool.2 ⟨hb _, hZ _ _⟩) (Bool.forall_bool.2 ⟨hbk _ _, i₃⟩)
    (Bool.forall_bool.2 ⟨Or.inl bb₂, Or.inr ((setCov_comm _ _ _).trans za₂)⟩)
  have ba₃ : ∀ i j, ∑ r ∈ b j \ a i, μ₃ r = 0 := fun i j =>
    (k₃ _ (hsdiff (hbk _ _) (hak _ _))).trans (ba₂ i j)
  have zz₃ := (keep k₃ j₃ i₃).trans zz₂
  have ya₃ := (keep k₃ j₃ (hak _ _)).trans ya₂
  have xz₃ : setCov μ₃ (Z true false) (Z false false) = 0 := c₃ true
  have xb₃ : setCov μ₃ (Z true false) (b true) = 0 := c₃ false
  -- step 4: the piece `(1, 1)` between `B 1` and `A 1`, independent of its two neighbours
  have i₄ : IgnoresBit (true, true) (Z false false) := ignoresBit_bitSet (by decide)
  have j₄ : IgnoresBit (true, true) (Z false true) := ignoresBit_bitSet (by decide)
  have l₄ : IgnoresBit (true, true) (Z true false) := ignoresBit_bitSet (by decide)
  obtain ⟨μ, hμ, k, l, u, c⟩ := exists_set_bit hμ₃ (true, true) (hb true) (ha true)
    (hbk _ _) (hak _ _) (ba₃ _ _) (W := fun i => cond i (Z false true) (Z true false))
    (Bool.forall_bool.2 ⟨hZ _ _, hZ _ _⟩) (Bool.forall_bool.2 ⟨l₄, j₄⟩)
    (Bool.forall_bool.2 ⟨Or.inl ((setCov_comm _ _ _).trans xb₃),
      Or.inr ((setCov_comm _ _ _).trans ya₃)⟩)
  have hnn := nonneg_of_mem_closure hμ
  -- all pieces lie between their ends
  have hlow : ∀ i j, ∑ r ∈ b j \ Z i j, μ r = 0 := by
    refine Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨?_, ?_⟩, Bool.forall_bool.2 ⟨?_, l⟩⟩
    · rw [k _ (hsdiff (hbk _ _) i₄), k₃ _ (hsdiff (hbk _ _) i₃), k₂ _ (hsdiff (hbk _ _) i₂)]
      exact l₁
    · rw [k _ (hsdiff (hbk _ _) j₄), k₃ _ (hsdiff (hbk _ _) j₃)]
      exact l₂
    · rw [k _ (hsdiff (hbk _ _) l₄)]
      exact l₃
  have hupp : ∀ i j, ∑ r ∈ Z i j \ a i, μ r = 0 := by
    refine Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨?_, ?_⟩, Bool.forall_bool.2 ⟨?_, u⟩⟩
    · rw [k _ (hsdiff i₄ (hak _ _)), k₃ _ (hsdiff i₃ (hak _ _)), k₂ _ (hsdiff i₂ (hak _ _))]
      exact u₁
    · rw [k _ (hsdiff j₄ (hak _ _)), k₃ _ (hsdiff j₃ (hak _ _))]
      exact u₂
    · rw [k _ (hsdiff l₄ (hak _ _))]
      exact u₃
  refine ⟨μ, hμ, funext fun v => ?_, fun i j v z hvz => ⟨fun hv => ?_, fun hz => ?_⟩,
    Bool.forall_bool.2 ⟨?_, (setCov_comm _ _ _).trans (c false)⟩,
    Bool.forall_bool.2 ⟨?_, (setCov_comm _ _ _).trans (c true)⟩⟩
  · have hv : pushMass Prod.fst μ v = ∑ r ∈ {v} ×ˢ univ, μ r := by
      rw [pushMass_apply]
      exact sum_congr (by ext ⟨w, z⟩; simp [eq_comm]) fun _ _ => rfl
    rw [hv, k _ (ignoresBit_product _ _), k₃ _ (ignoresBit_product _ _),
      k₂ _ (ignoresBit_product _ _), k₁ _ (ignoresBit_product _ _), h₀, sum_singleton]
  · by_contra hz
    exact hvz ((sum_eq_zero_iff_of_nonneg fun r _ => hnn r).1 (hlow i j) (v, z)
      (by simpa [b, Z, hv] using hz))
  · by_contra hv
    exact hvz ((sum_eq_zero_iff_of_nonneg fun r _ => hnn r).1 (hupp i j) (v, z)
      (by simpa [a, Z, hz] using hv))
  · exact (setCov_comm _ _ _).trans ((keep k j₄ i₄).trans zz₃)
  · exact (setCov_comm _ _ _).trans ((keep k l₄ i₄).trans xz₃)

/-- **The probabilities of the four pieces.** For bits `Z i j` as in `exists_four_pieces` the
numbers `t i j = P(Z i j = 1)` satisfy `1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)` and
`ν(B j) ≤ t 0 j * t 1 j`. -/
theorem piece_probabilities {μ : P × (Bool × Bool → Bool) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (P × (Bool × Bool → Bool))))
    (hfst : pushMass Prod.fst μ = ν) (hbet : ∀ i j v z, μ (v, z) ≠ 0 →
      (v ∈ B j → z (i, j) = true) ∧ (z (i, j) = true → v ∈ A i))
    (hrow : ∀ i, setCov μ (bitSet P (i, false)) (bitSet P (i, true)) = 0)
    (hcol : ∀ j, setCov μ (bitSet P (false, j)) (bitSet P (true, j)) = 0) :
    (∀ i, 1 - ∑ v ∈ A i, ν v ≤
      (1 - ∑ r ∈ bitSet P (i, false), μ r) * (1 - ∑ r ∈ bitSet P (i, true), μ r)) ∧
    ∀ j, ∑ v ∈ B j, ν v ≤
      (∑ r ∈ bitSet P (false, j), μ r) * ∑ r ∈ bitSet P (true, j), μ r := by
  have hnn := nonneg_of_mem_closure hμ
  have hmarg : ∀ C : Finset P, ∑ v ∈ C, ν v = ∑ r with r.1 ∈ C, μ r := fun C => by
    rw [← hfst, sum_mem_pushMass]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · -- if one of the bits of the row is `1`, then `A i` occurs
    have h1 : ∑ r ∈ bitSet P (i, false) ∪ bitSet P (i, true), μ r ≤ ∑ v ∈ A i, ν v := by
      rw [hmarg, ← sum_filter_ne_zero]
      refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => hnn r
      simp only [mem_filter, mem_union, mem_bitSet] at hr
      exact mem_filter.2 ⟨mem_univ _, hr.1.elim ((hbet _ _ r.1 r.2 hr.2).2)
        ((hbet _ _ r.1 r.2 hr.2).2)⟩
    have h2 := sum_union_inter (s₁ := bitSet P (i, false)) (s₂ := bitSet P (i, true)) (f := μ)
    have h3 := hrow i
    rw [setCov, sub_eq_zero] at h3
    linarith
  · have h1 : ∑ v ∈ B j, ν v ≤ ∑ r ∈ bitSet P (false, j) ∩ bitSet P (true, j), μ r := by
      rw [hmarg, ← sum_filter_ne_zero]
      refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => hnn r
      simp only [mem_filter, mem_univ, true_and] at hr
      simp only [mem_inter, mem_bitSet]
      exact ⟨(hbet _ _ r.1 r.2 hr.2).1 hr.1, (hbet _ _ r.1 r.2 hr.2).1 hr.1⟩
    exact h1.trans_eq (sub_eq_zero.1 (hcol j))

/-- Under the hypotheses of `exists_four_pieces` there are numbers `t i j ∈ [0, 1]` with
`1 - ν(A i) ≤ (1 - t i 0) (1 - t i 1)` and `ν(B j) ≤ t 0 j * t 1 j`. -/
theorem exists_piece_probabilities (hν : ν ∈ closure (finiteImageLaws P))
    (hA : ∀ i, IsUpperSet (A i : Set P)) (hB : ∀ j, IsUpperSet (B j : Set P))
    (hBA : ∀ i j, ∑ v ∈ B j \ A i, ν v = 0) (hAA : setCov ν (A false) (A true) = 0)
    (hBB : setCov ν (B false) (B true) = 0) :
    ∃ t : Bool → Bool → ℝ, (∀ i j, t i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 1 - ∑ v ∈ A i, ν v ≤ (1 - t i false) * (1 - t i true)) ∧
      ∀ j, ∑ v ∈ B j, ν v ≤ t false j * t true j := by
  obtain ⟨μ, hμ, hfst, hbet, hrow, hcol⟩ := exists_four_pieces hν hA hB hBA hAA hBB
  exact ⟨fun i j => ∑ r ∈ bitSet P (i, j), μ r, fun i j =>
    ⟨sum_nonneg_of_mem_closure hμ _, sum_le_one_of_mem_closure hμ _⟩,
    piece_probabilities hμ hfst hbet hrow hcol⟩

/-! ### The double diamond -/

/-- The product of four numbers in `[0, 1]` has a fourth root at most their mean. -/
private theorem rpow_mul_le_mean {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ a * b * (c * d)) :
    x ^ (1 / 4 : ℝ) ≤ (a + b + c + d) / 4 := by
  have h1 := Real.geom_mean_le_arith_mean4_weighted (w₁ := 1 / 4) (w₂ := 1 / 4) (w₃ := 1 / 4)
    (w₄ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd
    (by norm_num)
  refine (Real.rpow_le_rpow hx h (by norm_num)).trans ?_
  rw [Real.mul_rpow (mul_nonneg ha hb) (mul_nonneg hc hd), Real.mul_rpow ha hb,
    Real.mul_rpow hc hd, ← mul_assoc]
  linarith

/-- **The double diamond.** Let `ν` be a limit of laws of increasing maps of independent bits, and
let `A i`, `B j` be up-sets with `ν(B j \ A i) = 0`. If the two events `A i` are independent and
the two events `B j` are independent, then
`ν(neither A 0 nor A 1) ^ (1/4) + ν(B 0 ∩ B 1) ^ (1/4) ≤ 1`. -/
theorem rpow_add_rpow_le_one_of_independent_pairs (hν : ν ∈ closure (finiteImageLaws P))
    (hA : ∀ i, IsUpperSet (A i : Set P)) (hB : ∀ j, IsUpperSet (B j : Set P))
    (hBA : ∀ i j, ∑ v ∈ B j \ A i, ν v = 0) (hAA : setCov ν (A false) (A true) = 0)
    (hBB : setCov ν (B false) (B true) = 0) :
    (∑ v ∈ (A false ∪ A true)ᶜ, ν v) ^ (1 / 4 : ℝ) +
      (∑ v ∈ B false ∩ B true, ν v) ^ (1 / 4 : ℝ) ≤ 1 := by
  obtain ⟨t, ht, hrow, hcol⟩ := exists_piece_probabilities hν hA hB hBA hAA hBB
  have h1 : ∑ v ∈ (A false ∪ A true)ᶜ, ν v =
      (1 - ∑ v ∈ A false, ν v) * (1 - ∑ v ∈ A true, ν v) := by
    have e1 := sum_add_sum_compl (A false ∪ A true) ν
    have e2 := sum_union_inter (s₁ := A false) (s₂ := A true) (f := ν)
    rw [sum_eq_one_of_mem_closure hν] at e1
    rw [setCov, sub_eq_zero] at hAA
    linarith
  have h2 : ∑ v ∈ B false ∩ B true, ν v = (∑ v ∈ B false, ν v) * ∑ v ∈ B true, ν v :=
    sub_eq_zero.1 hBB
  have hs := fun C : Finset P => sum_nonneg_of_mem_closure hν C
  have hs' := fun C : Finset P => sub_nonneg.2 (sum_le_one_of_mem_closure hν C)
  have ht' := fun i j => sub_nonneg.2 (ht i j).2
  have h3 := rpow_mul_le_mean (ht' false false) (ht' false true) (ht' true false) (ht' true true)
    (h1 ▸ mul_nonneg (hs' _) (hs' _)) (h1.trans_le (mul_le_mul (hrow false) (hrow true) (hs' _)
      (mul_nonneg (ht' _ _) (ht' _ _))))
  have h4 := rpow_mul_le_mean (ht false false).1 (ht true false).1 (ht false true).1
    (ht true true).1 (h2 ▸ mul_nonneg (hs _) (hs _)) (h2.trans_le (mul_le_mul (hcol false)
      (hcol true) (hs _) (mul_nonneg (ht _ _).1 (ht _ _).1)))
  linarith

end PosetLaws.Laws
