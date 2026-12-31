/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Percolation.Undecidability.Hub.Stars

/-!
# Independent stars with one hidden edge

Take independent stars with hidden centres `h : H` and add one edge between the centres `u ≠ v`,
which is open with probability `r`. If this edge is closed, we have the independent stars. If it is
open, the two centres act as one: we have independent stars again, in which the star `u` has an arm
to the terminal `i` that is open if one of the arms from `u` and `v` to `i` is open, and the star
`v` has no arms (`mergeArms`). So the law of the terminals is the mixture of two laws of independent
stars (`hiddenEdgeLaw_eq`). The network is a bond network (`hiddenEdgeLaw_mem_bondLaws`), but not a
hub network.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T H : Type*} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

/-- The arm probabilities when the centres `u` and `v` are united: an arm of the star `u` is open if
one of the two arms is open, and the star `v` has no arms. -/
def mergeArms (u v : H) (p : H → T → ℝ) (h : H) (i : T) : ℝ :=
  if h = u then 1 - (1 - p u i) * (1 - p v i) else if h = v then 0 else p h i

/-- Independent stars with one more edge between the centres `u` and `v`. -/
def hiddenEdgeNetwork (T : Type*) [DecidableEq T] (u v : H) :
    Network (T ⊕ H) ((H × T) ⊕ Unit) :=
  (Network.starFamily T H).union ⟨fun _ => {.inr u, .inr v}⟩

/-- The law of the terminals for independent stars with the arm probabilities `p` and one more edge
between the centres `u` and `v`, which is open with probability `r`. -/
noncomputable def hiddenEdgeLaw (u v : H) (p : H → T → ℝ) (r : ℝ) : Setoid T → ℝ :=
  (hiddenEdgeNetwork T u v).termLaw .inl (Sum.elim (fun e => p e.1 e.2) fun _ => r)

/-- The law of independent stars with a hidden edge is the law of a bond network. -/
theorem hiddenEdgeLaw_mem_bondLaws (u v : H) {p : H → T → ℝ} (hp : ∀ h i, p h i ∈ Set.Icc 0 1)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) : hiddenEdgeLaw u v p r ∈ bondLaws T := by
  refine Network.termLaw_mem_bondLaws _ (Network.isBond_union Network.isBond_starFamily fun _ =>
    card_le_two) _ ?_
  rintro (e | _)
  exacts [hp e.1 e.2, hr]

/-- The arms after the two centres are united. -/
private def mergeBits (u v : H) (z : H × T → Bool) (e : H × T) : Bool :=
  if e.1 = u then z (u, e.2) || z (v, e.2) else if e.1 = v then false else z e

omit [Fintype T] [Fintype H] in
/-- If the hidden edge is open, the partition of the terminals is that of the stars with united
centres. -/
private theorem termPartition_open {u v : H} (huv : u ≠ v) (z : H × T → Bool) :
    (hiddenEdgeNetwork T u v).termPartition .inl (Sum.elim z fun _ => true) =
      (Network.starFamily T H).termPartition .inl (mergeBits u v z) := by
  set S := (hiddenEdgeNetwork T u v).conn (Sum.elim z fun _ => true)
  set S' := (Network.starFamily T H).conn (mergeBits u v z)
  have hS (h : H) (i : T) (hz : z (h, i) = true) : S (.inr h) (.inl i) :=
    (hiddenEdgeNetwork T u v).conn_of_mem_members (e := .inl (h, i)) hz
      (by simp [hiddenEdgeNetwork]) (by simp [hiddenEdgeNetwork])
  have hSuv : S (.inr u) (.inr v) :=
    (hiddenEdgeNetwork T u v).conn_of_mem_members (e := .inr ()) rfl
      (by simp [hiddenEdgeNetwork]) (by simp [hiddenEdgeNetwork])
  have hS' (h : H) (i : T) (hz : mergeBits u v z (h, i) = true) : S' (.inr h) (.inl i) :=
    (Network.starFamily T H).conn_of_mem_members (e := (h, i)) hz (by simp) (by simp)
  apply le_antisymm
  · -- send the centre `v` to the centre `u`
    let φ : T ⊕ H → T ⊕ H := Sum.map id fun h => if h = v then u else h
    have hle : S ≤ S'.comap φ := Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => by
      have harm (h : H) (i : T) (hz : z (h, i) = true) : S' (φ (.inr h)) (.inl i) := by
        by_cases hv : h = v
        · subst hv
          simpa [φ] using hS' u i (by simp [mergeBits, hz])
        · by_cases hu : h = u
          · subst hu
            simpa [φ, hv] using hS' h i (by simp [mergeBits, hz])
          · simpa [φ, hv] using hS' h i (by simp [mergeBits, hz, hu, hv])
      rw [Setoid.comap_rel]
      rcases e with ⟨h, i⟩ | _
      · simp only [hiddenEdgeNetwork, Network.members_union_inl, Network.starFamily_members,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        have h₁ := harm h i he
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [S'.refl' _, S'.symm' h₁, h₁, S'.refl' _]
      · simp only [hiddenEdgeNetwork, Network.members_union_inr, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [φ, huv]
    exact fun i j hij => hle hij
  · have hle : S' ≤ S := Setoid.eqvGen_le fun x y ⟨⟨h, i⟩, he, hx, hy⟩ => by
      have h₁ : S (.inr h) (.inl i) := by
        by_cases hu : h = u
        · subst hu
          have hz : z (h, i) = true ∨ z (v, i) = true := by simpa [mergeBits] using he
          rcases hz with hz | hz
          exacts [hS h i hz, S.trans' hSuv (hS v i hz)]
        · by_cases hv : h = v
          · simp [mergeBits, hv, huv.symm] at he
          · exact hS h i (by simpa [mergeBits, hu, hv] using he)
      simp only [Network.starFamily_members, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [S.refl' _, S.symm' h₁, h₁, S.refl' _]
    exact fun i j hij => hle hij

/-- **One hidden edge**: the law of independent stars with one more edge of probability `r` between
the centres `u ≠ v` is the mixture of two laws of independent stars, without the edge and with
united centres. -/
theorem hiddenEdgeLaw_eq {u v : H} (huv : u ≠ v) (p : H → T → ℝ) (r : ℝ) (π : Setoid T) :
    hiddenEdgeLaw u v p r π =
      (1 - r) * starFamilyLaw p π + r * starFamilyLaw (mergeArms u v p) π := by
  -- the closed edge
  have hclosed (z : H × T → Bool) : (hiddenEdgeNetwork T u v).termPartition .inl
      (Sum.elim z fun _ => false) = (Network.starFamily T H).termPartition .inl z := by
    have hbot : (⟨fun _ => {.inr u, .inr v}⟩ : Network (T ⊕ H) Unit).conn
        (fun _ => false) = ⊥ := Network.conn_false _
    rw [Network.termPartition, Network.termPartition, hiddenEdgeNetwork, Network.conn_union]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hbot, sup_bot_eq]
  -- the arms after the centres are united are independent
  have hmerge : bernProb (fun e : H × T => p e.1 e.2)
      {z | (Network.starFamily T H).termPartition .inl (mergeBits u v z) = π} =
        starFamilyLaw (mergeArms u v p) π := by
    let D : H × T → Set (H × T) := fun e =>
      if e.1 = u then {(u, e.2), (v, e.2)} else if e.1 = v then ∅ else {e}
    have hD : Pairwise (Function.onFun Disjoint D) := fun e e' hne => by
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      simp only [D] at hx hx'
      split_ifs at hx hx' with h₁ h₂ h₃ h₄ h₅ h₆ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx hx'
      · refine Prod.ext (h₁.trans h₂.symm) ?_
        rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simpa using congrArg Prod.snd h
      · rcases hx with rfl | rfl <;> [exact absurd (hx' ▸ rfl) h₂; exact absurd (hx' ▸ rfl) h₃]
      · rcases hx' with rfl | rfl <;> [exact absurd (hx ▸ rfl) h₁; exact absurd (hx ▸ rfl) h₄]
      · exact hx.symm.trans hx'
    have hdep (e : H × T) : DependsOn (fun z => mergeBits u v z e) (D e) := fun z z' h => by
      simp only [D] at h
      simp only [mergeBits]
      split_ifs at h ⊢ with h₁ h₂
      · rw [h (u, e.2) (by simp), h (v, e.2) (by simp)]
      · rfl
      · exact h e (by simp)
    have h := bernExp_comp_of_dependsOn (fun e : H × T => p e.1 e.2) (mergeBits u v) hD hdep
      ({z | (Network.starFamily T H).termPartition .inl z = π}.indicator 1)
    have hprob (e : H × T) : bernProb (fun e : H × T => p e.1 e.2)
        {z | mergeBits u v z e = true} = mergeArms u v p e.1 e.2 := by
      obtain ⟨c, i⟩ := e
      by_cases h₁ : c = u
      · subst h₁
        have hset : {z : H × T → Bool | mergeBits c v z (c, i) = true} =
            {z | (∀ k ∈ (∅ : Finset (H × T)), z k = true) ∧
              ∀ k ∈ ({(c, i), (v, i)} : Finset (H × T)), z k = false}ᶜ := by
          ext z
          simp only [mergeBits, ite_true, Set.mem_ofPred_eq, Set.mem_compl_iff, notMem_empty,
            false_implies, implies_true, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
            forall_eq]
          cases z (c, i) <;> cases z (v, i) <;> simp
        rw [hset, bernProb_compl, bernProb_forall_true_and_forall_false _ (disjoint_empty_left _),
          prod_empty, one_mul, prod_pair (by simpa using huv)]
        simp [mergeArms]
      · by_cases h₂ : c = v
        · simp [mergeBits, mergeArms, h₂, huv.symm, bernProb_empty]
        · have hset : {z : H × T → Bool | mergeBits u v z (c, i) = true} =
              {z | (∀ k ∈ ({(c, i)} : Finset (H × T)), z k = true) ∧
                ∀ k ∈ (∅ : Finset (H × T)), z k = false} := by
            ext z
            simp [mergeBits, h₁, h₂]
          rw [hset, bernProb_forall_true_and_forall_false _ (disjoint_empty_right _)]
          simp [mergeArms, h₁, h₂]
    simp only [hprob] at h
    exact h
  have hsplit := bernExp_sumElim (fun e : H × T => p e.1 e.2) (fun _ : Unit => r)
    ({ω | (hiddenEdgeNetwork T u v).termPartition .inl ω = π}.indicator 1)
  simp only [bernExp_unique, Set.indicator_apply, Set.mem_ofPred_eq, termPartition_open huv,
    hclosed, Pi.one_apply] at hsplit
  rw [bernExp_add, bernExp_const_mul, bernExp_const_mul] at hsplit
  rw [hiddenEdgeLaw, Network.termLaw_apply, ← hmerge, add_comm]
  exact hsplit

end Percolation
