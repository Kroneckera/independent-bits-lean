/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Law.StarCenter

/-!
# Independent leaves and terminal thinning

See `GUIDE.md` §1. Gluing at a single terminal preserves both traces.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The probability of reaching one leaf from the centre is its arm bias. -/
@[simp] theorem connProb_starCenterLaw_none (q : L → ℝ) (i : L) :
    connProb (starCenterLaw q) none (some i) = q i := by
  classical
  have hb : bernProb q {ω : L → Bool | ω i = true} = q i := by
    rw [bernProb_eq_true]
  rw [← hb, starCenterLaw_eq_pushMass, connProb_def, lawProb_eq_sum_mul, sum_pushMass_mul,
    bernProb_def, bernExp]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  by_cases h : ω i = true
  · simp [h]
  · simp [h]

/-- Different leaves communicate exactly when both arms open. -/
theorem connProb_starCenterLaw_some (q : L → ℝ) {i j : L} (hij : i ≠ j) :
    connProb (starCenterLaw q) (some i) (some j) = q i * q j := by
  rw [← connProb_lawComap (Option.some : L → Option L) (starCenterLaw q) i j,
    lawComap_some_starCenterLaw, connProb_starLaw (q := q) hij]

/-- A star with its centre included is a bond law. -/
theorem starCenterLaw_mem_bondLaws {q : L → ℝ} (hq : IsBias q) :
    starCenterLaw q ∈ bondLaws (Option L) := by
  rw [← termLaw_starNetwork_eq_starCenterLaw q]
  exact Network.termLaw_mem_bondLaws _ (Network.isBond_ofBonds _) id hq


variable {T U : Type*} [Finite T] [Finite U]

/-- Attach independent leaves to one root. The maps specify the old and star labels in `U`. -/
noncomputable def attachLeaves (f : T → U) (g : Option L → U) (μ : Setoid T → ℝ)
    (q : L → ℝ) : Setoid U → ℝ :=
  lawJoin (lawMap f μ) (lawMap g (starCenterLaw q))

/-- Attaching a star preserves the rank bound, provided that it allows bonds. -/
theorem attachLeaves_mem_rankLaws (f : T → U) (g : Option L → U) {k : ℕ} (hk : 2 ≤ k)
    {μ : Setoid T → ℝ} (hμ : μ ∈ rankLaws T k) {q : L → ℝ} (hq : IsBias q) :
    attachLeaves f g μ q ∈ rankLaws U k := by
  refine lawJoin_mem_rankLaws (lawMap_mem_rankLaws f hμ)
    (lawMap_mem_rankLaws g (rankLaws_mono _ hk ?_))
  rw [rankLaws_two]
  exact starCenterLaw_mem_bondLaws hq

/-- Attaching a star preserves hyperedge realizability. -/
theorem attachLeaves_mem_hyperLaws (f : T → U) (g : Option L → U)
    {μ : Setoid T → ℝ} (hμ : μ ∈ hyperLaws T) {q : L → ℝ} (hq : IsBias q) :
    attachLeaves f g μ q ∈ hyperLaws U :=
  lawJoin_mem_hyperLaws (lawMap_mem_hyperLaws f hμ)
    (lawMap_mem_hyperLaws g (bondLaws_subset_hyperLaws _ (starCenterLaw_mem_bondLaws hq)))

/-- If the two images meet only at the root, both original laws are recovered by restriction. -/
theorem attachLeaves_traces {f : T → U} {g : Option L → U} (hf : Function.Injective f)
    (hg : Function.Injective g) {a : T} (hmeet : ∀ i j, f i = g j → i = a ∧ j = none)
    {μ : Setoid T → ℝ} (hμ : ∑ π, μ π = 1) (q : L → ℝ) :
    lawComap f (attachLeaves f g μ q) = μ ∧
      lawComap g (attachLeaves f g μ q) = starCenterLaw q :=
  lawComap_lawJoin_single_shared hf hg hmeet hμ (sum_starCenterLaw q)

/-- Index a star by the last `m` terminals and an old root `a`. -/
def leafLabels {n : ℕ} (m : ℕ) (a : Fin n) : Option (Fin m) → Fin (n + m)
  | none => Fin.castAdd m a
  | some j => Fin.natAdd n j

/-- Star labels at the old root and new leaves are distinct. -/
theorem leafLabels_injective {n : ℕ} (m : ℕ) (a : Fin n) :
    Function.Injective (leafLabels m a) := by
  intro i j h
  cases i <;> cases j <;> simp [leafLabels, Fin.ext_iff] at h ⊢ <;> omega

/-- The old and new label sets meet only at the root. -/
theorem leafLabels_meet {n : ℕ} (m : ℕ) (a : Fin n) (i : Fin n) (j : Option (Fin m))
    (h : Fin.castAdd m i = leafLabels m a j) : i = a ∧ j = none := by
  cases j <;> simp [leafLabels, Fin.ext_iff] at h ⊢ <;> omega

/-- On consecutive labels, the old pairs are unchanged, the new arms read their biases,
and the new pairs read products. -/
theorem attachLeaves_spec {n m : ℕ} (a : Fin n) {μ : Setoid (Fin n) → ℝ}
    (hsum : ∑ π, μ π = 1) (q : Fin m → ℝ) :
    let ν := attachLeaves (Fin.castAdd m) (leafLabels m a) μ q
    (∀ i j : Fin n, connProb ν (Fin.castAdd m i) (Fin.castAdd m j) = connProb μ i j) ∧
    (∀ j : Fin m, connProb ν (Fin.castAdd m a) (Fin.natAdd n j) = q j) ∧
    (∀ i j : Fin m, i ≠ j → connProb ν (Fin.natAdd n i) (Fin.natAdd n j) = q i * q j) := by
  obtain ⟨h₁, h₂⟩ := attachLeaves_traces (Fin.castAdd_injective n m) (leafLabels_injective m a)
    (leafLabels_meet m a) hsum q
  refine ⟨fun i j => ?_, fun j => ?_, fun i j hij => ?_⟩
  · rw [← connProb_lawComap, h₁]
  · simpa only [connProb_lawComap, leafLabels] using
      (congrArg (fun ν => connProb ν none (some j)) h₂).trans (connProb_starCenterLaw_none q j)
  · simpa only [connProb_lawComap, leafLabels] using
      (congrArg (fun ν => connProb ν (some i) (some j)) h₂).trans
        (connProb_starCenterLaw_some q hij)

section Thinning

variable {A : Type*} [Finite A]

/-- Apply independent terminal thinnings, one for each entry of `s`. -/
noncomputable def thinTerminals (q : A → ℝ) (s : List A) (μ : Setoid A → ℝ) : Setoid A → ℝ :=
  s.foldr (fun i => lawThin i (q i)) μ

/-- Thinning no terminals leaves the law unchanged. -/
@[simp] theorem thinTerminals_nil (q : A → ℝ) (μ : Setoid A → ℝ) :
    thinTerminals q [] μ = μ := rfl

/-- Separate one independent thinning from the list. -/
@[simp] theorem thinTerminals_cons (q : A → ℝ) (s : List A) (i : A) (μ : Setoid A → ℝ) :
    thinTerminals q (i :: s) μ = lawThin i (q i) (thinTerminals q s μ) := rfl

/-- Thinning preserves total mass. -/
@[simp] theorem sum_thinTerminals (q : A → ℝ) (s : List A) (μ : Setoid A → ℝ) :
    ∑ π, thinTerminals q s μ π = ∑ π, μ π := by
  induction s <;> simp_all only [thinTerminals_nil, thinTerminals_cons, sum_lawThin]

/-- Thinning uses only extra bonds. -/
theorem thinTerminals_mem_rankLaws {k : ℕ} (hk : 2 ≤ k) {q : A → ℝ} (hq : IsBias q)
    (s : List A) {μ : Setoid A → ℝ} (hμ : μ ∈ rankLaws A k) :
    thinTerminals q s μ ∈ rankLaws A k := by
  induction s with
  | nil => exact hμ
  | cons i s ih => exact lawThin_mem_rankLaws i (hq i) hk ih

/-- Independent thinning preserves site realizability. -/
theorem thinTerminals_mem_siteLaws {q : A → ℝ} (hq : IsBias q) (s : List A)
    {μ : Setoid A → ℝ} (hμ : μ ∈ siteLaws A) : thinTerminals q s μ ∈ siteLaws A := by
  classical
  rw [siteLaws_eq_hyperLaws] at hμ ⊢
  obtain ⟨h, m, G, p, hp, rfl⟩ := hμ
  let _ := Fintype.ofFinite A
  let k := max 2 (Fintype.card (A ⊕ Fin h))
  exact rankLaws_subset_hyperLaws A k (thinTerminals_mem_rankLaws (le_max_left _ _) hq s
    ⟨h, m, G, p, fun _ => (card_le_univ _).trans (le_max_right _ _), hp, rfl⟩)

variable [DecidableEq A]

/-- Thinning acts diagonally on off-diagonal pair probabilities. -/
theorem connProb_thinTerminals (q : A → ℝ) {s : List A} (hs : s.Nodup) (μ : Setoid A → ℝ)
    {i j : A} (hij : i ≠ j) :
    connProb (thinTerminals q s μ) i j =
      (if i ∈ s then q i else 1) * (if j ∈ s then q j else 1) * connProb μ i j := by
  induction s with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 hs
    rw [thinTerminals_cons]
    rcases eq_or_ne i a with rfl | hia
    · rw [connProb_lawThin_left hij, ih ht]
      simp [hat, hij.symm, mul_assoc]
    rcases eq_or_ne j a with rfl | hja
    · rw [connProb_lawThin_right hij.symm, ih ht]
      simp [hat, hij, mul_left_comm, mul_assoc]
    rw [connProb_lawThin_of_ne hia hja, ih ht]
    simp [hia, hja]

end Thinning

end Percolation
