/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Series
public import Percolation.Network.Serial.ParallelStage

/-!
# Concatenation of serial chains

Concatenation realizes series composition. A deterministic bond also lets a parallel
network be attached at a single end without introducing a new possible break.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.SerialChain

/-- Select a stage by its index in the concatenated chain. -/
def appendStage {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ : SerialChain I) (z : Fin (C₁.len + C₂.len)) : SerialStage I :=
  if h : z.val < C₁.len then C₁.stages ⟨z.val, h⟩
  else C₂.stages ⟨z.val - C₁.len, by omega⟩

/-- A property shared by both chains holds at every index of their concatenation. -/
theorem appendStage_eq {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ : SerialChain I) {P : SerialStage I → Prop}
    (h₁ : ∀ z, P (C₁.stages z)) (h₂ : ∀ z, P (C₂.stages z))
    (z : Fin (C₁.len + C₂.len)) : P (appendStage C₁ C₂ z) := by
  unfold appendStage
  split_ifs with h
  · exact h₁ ⟨z.val, h⟩
  · exact h₂ ⟨z.val - C₁.len, by omega⟩

/-- Concatenate two serial chains, identifying their common junction. -/
def append {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ : SerialChain I) : SerialChain I where
  len := C₁.len + C₂.len
  len_pos := Nat.add_pos_left C₁.len_pos C₂.len
  stages := appendStage C₁ C₂
  stage_kind :=
    appendStage_eq C₁ C₂ (P := fun S => S.IsParallel ∨ S.IsExceptional)
      C₁.stage_kind C₂.stage_kind
  no_freePair_of_intact :=
    appendStage_eq C₁ C₂ (P := fun S => ∀ ω i j, ω ∉ S.breakEvent → ¬S.isFreePair i j ω)
      C₁.no_freePair_of_intact C₂.no_freePair_of_intact
  intactNoHits_pos :=
    appendStage_eq C₁ C₂ (P := fun S => 0 < bernProb S.bias {ω | S.intactNoHits ω})
      C₁.intactNoHits_pos C₂.intactNoHits_pos
  breakNoHits_pos :=
    appendStage_eq C₁ C₂ (P := fun S => 0 < S.breakProb → 0 < S.breakNoHitsProb)
      C₁.breakNoHits_pos C₂.breakNoHits_pos

private theorem fin_heq {a b : ℕ} (h : a = b) (x : Fin a) (y : Fin b) (hv : x.val = y.val) :
    HEq x y := by
  subst h; exact heq_of_eq (Fin.ext hv)

private theorem stage_cast_members {I V : Type*} [DecidableEq V]
    {S₁ S₂ : SerialStage I} (hS : S₁ = S₂)
    (f₁ : Bool ⊕ I ⊕ Fin S₁.numHidden → V) (f₂ : Bool ⊕ I ⊕ Fin S₂.numHidden → V)
    (hfL : f₂ (.inl false) = f₁ (.inl false))
    (hfR : f₂ (.inl true) = f₁ (.inl true))
    (hfI : ∀ i, f₂ (.inr (.inl i)) = f₁ (.inr (.inl i)))
    (hfH : ∀ v : Fin S₁.numHidden,
      f₂ (.inr (.inr (Fin.cast (congrArg SerialStage.numHidden hS) v))) = f₁ (.inr (.inr v)))
    (e : Fin S₁.numEdges) :
    (S₂.net.members (Fin.cast (congrArg SerialStage.numEdges hS) e)).image f₂ =
      (S₁.net.members e).image f₁ := by
  subst hS
  refine Finset.image_congr fun x _ => ?_
  rcases x with (false | true) | i | v
  · exact hfL
  · exact hfR
  · exact hfI i
  · exact hfH v

private theorem stage_cast_bias {I : Type*} {S₁ S₂ : SerialStage I} (hS : S₁ = S₂)
    (e : Fin S₁.numEdges) :
    S₂.bias (Fin.cast (congrArg SerialStage.numEdges hS) e) = S₁.bias e := by
  subst hS; rfl

private def decodeVert {I : Type*} [Fintype I] [DecidableEq I] (D : SerialChain I) :
    (Bool ⊕ I) ⊕ ({j : Fin (D.len + 1) // j ≠ 0 ∧ j ≠ Fin.last D.len} ⊕
      Σ z : Fin D.len, Fin (D.stages z).numHidden) ≃ D.Vert where
  toFun := Sum.elim D.termMap (Sum.elim (fun j => .inl j.val) (fun h => .inr (.inr h)))
  invFun := fun v => match v with
    | .inl j =>
      if h0 : j = 0 then .inl (.inl false)
      else if hl : j = Fin.last D.len then .inl (.inl true)
      else .inr (.inl ⟨j, h0, hl⟩)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr h) => .inr (.inr h)
  left_inv := by
    rintro (((false | true) | i) | (⟨j, h0, hl⟩ | h))
    · simp [SerialChain.termMap]
    · have hne : Fin.last D.len ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; have := D.len_pos; omega
      simp [SerialChain.termMap, hne]
    · rfl
    · simp [h0, hl]
    · rfl
  right_inv := by
    rintro (j | i | h)
    · by_cases h0 : j = 0
      · simp [h0, SerialChain.termMap]
      · by_cases hl : j = Fin.last D.len
        · subst hl; simp [h0, SerialChain.termMap]
        · simp [h0, hl]
    · rfl
    · rfl

private theorem exists_append_edge_equiv {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ C : SerialChain I) (hClen : C.len = C₁.len + C₂.len)
    (hS₁ : ∀ z : Fin C₁.len, C₁.stages z = C.stages ⟨z.val, by omega⟩)
    (hS₂ : ∀ z : Fin C₂.len, C₂.stages z = C.stages ⟨C₁.len + z.val, by omega⟩)
    (hS₂_rev : ∀ (z : Fin C.len) (h : ¬z.val < C₁.len),
      C.stages z = C₂.stages ⟨z.val - C₁.len, by omega⟩)
    (emb₁ : C₁.Vert → C.Vert) (emb₂ : C₂.Vert → C.Vert)
    (h₁ : ∀ (z : Fin C₁.len) (e : Fin (C₁.stages z).numEdges),
      (C.toNetwork.members ⟨⟨z.val, by omega⟩,
        Fin.cast (congrArg SerialStage.numEdges (hS₁ z)) e⟩) =
        (C₁.toNetwork.map emb₁).members ⟨z, e⟩)
    (h₂ : ∀ (z : Fin C₂.len) (e : Fin (C₂.stages z).numEdges),
      (C.toNetwork.members ⟨⟨C₁.len + z.val, by omega⟩,
        Fin.cast (congrArg SerialStage.numEdges (hS₂ z)) e⟩) =
        (C₂.toNetwork.map emb₂).members ⟨z, e⟩) :
    ∃ e : C₁.Edge ⊕ C₂.Edge ≃ C.Edge, C.toBias ∘ e = Sum.elim C₁.toBias C₂.toBias ∧
      C.toNetwork.comp e = (C₁.toNetwork.map emb₁).union (C₂.toNetwork.map emb₂) := by
  let eE : C₁.Edge ⊕ C₂.Edge ≃ C.Edge :=
    { toFun := Sum.elim
        (fun ⟨z, e⟩ => ⟨⟨z.val, by omega⟩, Fin.cast (congrArg SerialStage.numEdges (hS₁ z)) e⟩)
        (fun ⟨z, e⟩ =>
          ⟨⟨C₁.len + z.val, by omega⟩, Fin.cast (congrArg SerialStage.numEdges (hS₂ z)) e⟩)
      invFun := fun ⟨z, e⟩ =>
        if h : z.val < C₁.len then
          .inl ⟨⟨z.val, h⟩, Fin.cast (congrArg SerialStage.numEdges (hS₁ ⟨z.val, h⟩).symm) e⟩
        else
          .inr ⟨⟨z.val - C₁.len, by omega⟩,
            Fin.cast (congrArg SerialStage.numEdges (hS₂_rev z h)) e⟩
      left_inv := by
        rintro (⟨z, e⟩ | ⟨z, e⟩)
        · simp only [Sum.elim_inl, z.isLt, ↓reduceDIte, Sum.inl.injEq]
          exact Sigma.ext rfl (fin_heq rfl _ _ rfl)
        · have hnot : ¬(C₁.len + z.val < C₁.len) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
          have hz : (⟨C₁.len + z.val - C₁.len, by omega⟩ : Fin C₂.len) = z :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          exact Sigma.ext hz (fin_heq (congrArg (fun k => (C₂.stages k).numEdges) hz) _ _ rfl)
      right_inv := by
        rintro ⟨z, e⟩
        by_cases h : z.val < C₁.len
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Sigma.ext rfl (fin_heq rfl _ _ rfl)
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          have hz : (⟨C₁.len + (z.val - C₁.len), by omega⟩ : Fin C.len) = z :=
            Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h))
          exact Sigma.ext hz (fin_heq (congrArg (fun k => (C.stages k).numEdges) hz) _ _ rfl) }
  have hp : C.toBias ∘ eE = Sum.elim C₁.toBias C₂.toBias := by
    funext x
    rcases x with ⟨z, e⟩ | ⟨z, e⟩
    · exact stage_cast_bias (hS₁ z) e
    · exact stage_cast_bias (hS₂ z) e
  refine ⟨eE, hp, ?_⟩
  ext x v
  rcases x with ⟨z, e⟩ | ⟨z, e⟩
  · exact Finset.ext_iff.mp (h₁ z e) v
  · exact Finset.ext_iff.mp (h₂ z e) v

private theorem append_decode_injective {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ C : SerialChain I) (hClen : C.len = C₁.len + C₂.len)
    (hS₁ : ∀ z : Fin C₁.len, C₁.stages z = C.stages ⟨z.val, by omega⟩)
    (hS₂ : ∀ z : Fin C₂.len, C₂.stages z = C.stages ⟨C₁.len + z.val, by omega⟩)
    (hS₂_rev : ∀ (z : Fin C.len) (h : ¬z.val < C₁.len),
      C.stages z = C₂.stages ⟨z.val - C₁.len, by omega⟩) :
    let emb₁ : C₁.Vert → C.Vert
      | .inl j => .inl ⟨j.val, by omega⟩
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr ⟨z, v⟩) =>
        .inr (.inr ⟨⟨z.val, by omega⟩, Fin.cast (congrArg SerialStage.numHidden (hS₁ z)) v⟩)
    let emb₂ : C₂.Vert → C.Vert
      | .inl j => .inl ⟨C₁.len + j.val, by omega⟩
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr ⟨z, v⟩) =>
        .inr (.inr ⟨⟨C₁.len + z.val, by omega⟩,
          Fin.cast (congrArg SerialStage.numHidden (hS₂ z)) v⟩)
    let ι : Fin 3 ⊕ I → C.Vert
      | .inl 0 => .inl 0
      | .inl 1 => .inl ⟨C₁.len, by omega⟩
      | .inl 2 => .inl (Fin.last C.len)
      | .inr i => .inr (.inl i)
    Function.Injective (Sum.elim ι (Sum.elim (fun a => emb₁ (decodeVert C₁ (.inr a)))
      (fun a => emb₂ (decodeVert C₂ (.inr a))))) := by
  intro emb₁ emb₂ ι
  have hlen₁ : 0 < C₁.len := C₁.len_pos
  have hlen₂ : 0 < C₂.len := C₂.len_pos
  let A₁ := {j : Fin (C₁.len + 1) // j ≠ 0 ∧ j ≠ Fin.last C₁.len} ⊕
    Σ z : Fin C₁.len, Fin (C₁.stages z).numHidden
  let A₂ := {j : Fin (C₂.len + 1) // j ≠ 0 ∧ j ≠ Fin.last C₂.len} ⊕
    Σ z : Fin C₂.len, Fin (C₂.stages z).numHidden
  let invV : C.Vert → (Fin 3 ⊕ I) ⊕ (A₁ ⊕ A₂)
    | .inl j =>
      if h0 : j.val = 0 then .inl (.inl 0)
      else if h1 : j.val < C₁.len then
        .inr (.inl (.inl ⟨⟨j.val, by omega⟩, fun h => h0 (congrArg Fin.val h),
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩))
      else if h2 : j.val = C₁.len then .inl (.inl 1)
      else if h3 : j.val = C₁.len + C₂.len then .inl (.inl 2)
      else
        .inr (.inr (.inl ⟨⟨j.val - C₁.len, by omega⟩,
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩))
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr ⟨z, u⟩) =>
      if hz : z.val < C₁.len then
        .inr (.inl (.inr ⟨⟨z.val, hz⟩,
          Fin.cast (congrArg SerialStage.numHidden (hS₁ ⟨z.val, hz⟩).symm) u⟩))
      else
        .inr (.inr (.inr ⟨⟨z.val - C₁.len, by omega⟩,
          Fin.cast (congrArg SerialStage.numHidden (hS₂_rev z hz)) u⟩))
  refine Function.LeftInverse.injective (g := invV) ?_
  rintro (a | (⟨j, hj0, hjl⟩ | ⟨z, u⟩) | (⟨j, hj0, hjl⟩ | ⟨z, u⟩))
  · rcases a with a | i
    · fin_cases a
      · simp [invV, ι]
      · simp [invV, ι, Nat.ne_of_gt hlen₁]
      · simp [invV, ι, Nat.ne_of_gt hlen₁, Nat.ne_of_gt hlen₂, hClen]
    · rfl
  · have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have hjlt : j.val < C₁.len :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hjl (Fin.ext h)
    simp [invV, decodeVert, emb₁, hj0', hjlt]
  · simp only [Sum.elim_inr, Sum.elim_inl, decodeVert, Equiv.coe_fn_mk,
      emb₁, invV, z.isLt, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq]
    exact congrArg Sum.inr (Sigma.ext rfl (fin_heq rfl _ _ rfl))
  · have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have hjlt : j.val < C₂.len :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hjl (Fin.ext h)
    have h1 : ¬(C₁.len + j.val < C₁.len) := by omega
    simp [invV, decodeVert, emb₂, h1, Nat.ne_of_gt hlen₁, hj0', Nat.ne_of_lt hjlt]
  · have hnot : ¬(C₁.len + z.val < C₁.len) := by omega
    simp only [Sum.elim_inr, decodeVert, Equiv.coe_fn_mk, emb₂, invV,
      hnot, ↓reduceDIte, Sum.inr.injEq]
    have hz : (⟨C₁.len + z.val - C₁.len, by omega⟩ : Fin C₂.len) = z :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    exact congrArg Sum.inr
      (Sigma.ext hz (fin_heq (congrArg (fun k => (C₂.stages k).numHidden) hz) _ _ rfl))

/-- The law of a concatenation is the series composition of the two laws. -/
theorem append_chainLaw {I : Type*} [Fintype I] [DecidableEq I]
    (C₁ C₂ : SerialChain I) :
    (append C₁ C₂).chainLaw = seriesLaw C₁.chainLaw C₂.chainLaw := by
  let C := append C₁ C₂
  have hClen : C.len = C₁.len + C₂.len := rfl
  have hS₁ : ∀ z : Fin C₁.len, C₁.stages z = C.stages ⟨z.val, by omega⟩ := fun z => by
    simp [C, append, appendStage, z.isLt]
  have hS₂ : ∀ z : Fin C₂.len, C₂.stages z = C.stages ⟨C₁.len + z.val, by omega⟩ := fun z => by
    have hnot : ¬(C₁.len + z.val < C₁.len) := by omega
    simp [C, append, appendStage, hnot]
  have hS₂_rev : ∀ (z : Fin C.len) (h : ¬z.val < C₁.len),
      C.stages z = C₂.stages ⟨z.val - C₁.len, by omega⟩ := fun z h => by
    simp [C, append, appendStage, h]
  let emb₁ : C₁.Vert → C.Vert
    | .inl j => .inl ⟨j.val, by omega⟩
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr ⟨z, v⟩) =>
      .inr (.inr ⟨⟨z.val, by omega⟩, Fin.cast (congrArg SerialStage.numHidden (hS₁ z)) v⟩)
  let emb₂ : C₂.Vert → C.Vert
    | .inl j => .inl ⟨C₁.len + j.val, by omega⟩
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr ⟨z, v⟩) =>
      .inr (.inr ⟨⟨C₁.len + z.val, by omega⟩, Fin.cast (congrArg SerialStage.numHidden (hS₂ z)) v⟩)
  obtain ⟨eE, hp, hnet_eq⟩ := exists_append_edge_equiv C₁ C₂ C hClen hS₁ hS₂ hS₂_rev emb₁ emb₂
    (fun z e => by
      simp only [Network.members_map, SerialChain.toNetwork, Finset.image_image]
      exact stage_cast_members (hS₁ z) (emb₁ ∘ C₁.embedVert z)
        (C.embedVert ⟨z.val, by omega⟩) rfl rfl (fun _ => rfl) (fun _ => rfl) e)
    (fun z e => by
      simp only [Network.members_map, SerialChain.toNetwork, Finset.image_image]
      exact stage_cast_members (hS₂ z) (emb₂ ∘ C₂.embedVert z)
        (C.embedVert ⟨C₁.len + z.val, by omega⟩) rfl
        (by simp [SerialChain.embedVert, emb₂, Nat.add_assoc]) (fun _ => rfl) (fun _ => rfl) e)
  let ι : Fin 3 ⊕ I → C.Vert
    | .inl 0 => .inl 0
    | .inl 1 => .inl ⟨C₁.len, by omega⟩
    | .inl 2 => .inl (Fin.last C.len)
    | .inr i => .inr (.inl i)
  refine termLaw_eq_seriesLaw C.toNetwork C.termMap C.toBias
    C₁.toNetwork C₁.termMap C₁.toBias C₂.toNetwork C₂.termMap C₂.toBias eE hp fun ω₁ ω₂ => ?_
  rw [hnet_eq]
  let G₁' := C₁.toNetwork.map (decodeVert C₁).symm
  let G₂' := C₂.toNetwork.map (decodeVert C₂).symm
  have hG₁_map : G₁'.map (emb₁ ∘ decodeVert C₁) = C₁.toNetwork.map emb₁ := by
    ext e v; simp [G₁', Network.members_map, Finset.image_image]
  have hG₂_map : G₂'.map (emb₂ ∘ decodeVert C₂) = C₂.toNetwork.map emb₂ := by
    ext e v; simp [G₂', Network.members_map, Finset.image_image]
  have hG₁_part : G₁'.termPartition Sum.inl ω₁ = C₁.toNetwork.termPartition C₁.termMap ω₁ := by
    rw [Network.termPartition, Network.termPartition, Network.conn_map]
    have hcomp : Sum.inl = (decodeVert C₁).symm ∘ C₁.termMap := by
      funext s; exact ((decodeVert C₁).symm_apply_apply (.inl s)).symm
    rw [hcomp, Setoid.comap_comp, Setoid.comap_map_eq _ _ (decodeVert C₁).symm.injective]
  have hG₂_part : G₂'.termPartition Sum.inl ω₂ = C₂.toNetwork.termPartition C₂.termMap ω₂ := by
    rw [Network.termPartition, Network.termPartition, Network.conn_map]
    have hcomp : Sum.inl = (decodeVert C₂).symm ∘ C₂.termMap := by
      funext s; exact ((decodeVert C₂).symm_apply_apply (.inl s)).symm
    rw [hcomp, Setoid.comap_comp, Setoid.comap_map_eq _ _ (decodeVert C₂).symm.injective]
  have hC_term : C.termMap = ι ∘ outerMap := by
    funext s; rcases s with (false | true) | i <;> rfl
  rw [← hG₁_map, ← hG₂_map, ← hG₁_part, ← hG₂_part, hC_term]
  refine termPartition_series_of_inj G₁' G₂' (emb₁ ∘ decodeVert C₁)
    (emb₂ ∘ decodeVert C₂) ι
    (fun s => by rcases s with (false | true) | i <;> rfl)
    (fun s => by
      rcases s with (false | true) | i
      · simp [decodeVert, emb₂, ι, rightMap, SerialChain.termMap]
      · simp [decodeVert, emb₂, ι, rightMap, SerialChain.termMap, Fin.last, hClen]
      · rfl)
    (append_decode_injective C₁ C₂ C hClen hS₁ hS₂ hS₂_rev) ω₁ ω₂

/-- A stage with at most one incident probe is parallel. -/
theorem isParallel_of_at_most_one_probe {I : Type*} (S : SerialStage I)
    (h : ∃ opt : Option I, ∀ e k, Sum.inr (Sum.inl k) ∈ S.net.members e → some k = opt) :
    S.IsParallel := by
  rcases h with ⟨opt, hopt⟩
  exact ⟨fun _ => opt, fun _ => opt, fun e k hk => (hopt e k hk).symm, fun _ _ _ => rfl⟩

/-- Attach a parallel bond network `G` (with full-support biases) to one end alongside a
deterministic joining edge `{left, right}` (bias `1`), producing a 1-stage `SerialChain I`. -/
private def wiredStage {I : Type*} [DecidableEq I] {h m : ℕ}
    (G : Network (Bool ⊕ I ⊕ Fin h) (Fin m)) (p : Fin m → ℝ)
    (hbond : G.IsBond) (hp : FullSupport p) : SerialStage I where
  numHidden := h
  numEdges := m + 1
  net :=
    { members := Fin.cons {.inl false, .inl true} G.members }
  bias := Fin.cons 1 p
  isBond e := by
    refine Fin.cases ?_ ?_ e
    · simp
    · intro k; exact hbond k
  isBias e := by
    refine Fin.cases ?_ ?_ e
    · exact ⟨zero_le_one, le_rfl⟩
    · intro k; exact hp.isBias k

/-- A parallel piece attached at one end gives a chain with a deterministic junction. -/
theorem wiredStage_toChain {I : Type*} [Fintype I] [DecidableEq I] {h m : ℕ}
    (G : Network (Bool ⊕ I ⊕ Fin h) (Fin m)) (p : Fin m → ℝ)
    (hbond : G.IsBond) (hp : FullSupport p)
    (hpar : ∃ (eOwner : Fin m → Option I) (vOwner : Fin h → Option I),
      (∀ e i, Sum.inr (Sum.inl i) ∈ G.members e → eOwner e = some i) ∧
      ∀ e v, Sum.inr (Sum.inr v) ∈ G.members e → vOwner v = eOwner e) :
    ∃ C : SerialChain I,
      (∀ ν : Setoid (Bool ⊕ I) → ℝ,
        (∀ e, Sum.inl true ∉ G.members e) →
        seriesLaw C.chainLaw ν = lawJoin (G.termLaw (Sum.map id Sum.inl) p) ν) ∧
      (∀ ν : Setoid (Bool ⊕ I) → ℝ,
        (∀ e, Sum.inl false ∉ G.members e) →
        seriesLaw ν C.chainLaw = lawJoin ν (G.termLaw (Sum.map id Sum.inl) p)) := by
  let netD : Network (Bool ⊕ I ⊕ Fin h) (Fin (m + 1)) :=
    { members := Fin.cons {.inl false, .inl true} G.members }
  let S := wiredStage G p hbond hp
  have hS_par : S.IsParallel := by
    rcases hpar with ⟨eO, vO, he, hv⟩
    refine ⟨Fin.cons none eO, vO, ?_, ?_⟩
    · intro e i hi
      refine Fin.cases ?_ ?_ e hi
      · intro h0
        change Sum.inr (Sum.inl i) ∈ ({Sum.inl false, Sum.inl true} : Finset _) at h0
        simp at h0
      · intro k hk; exact he k i hk
    · intro e (v : Fin h) hv'
      refine Fin.cases ?_ ?_ e hv'
      · intro h0
        change Sum.inr (Sum.inr v) ∈ ({Sum.inl false, Sum.inl true} : Finset _) at h0
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at h0
      · intro k hk; exact hv k v hk
  have hS_intact : 0 < bernProb S.bias {ω | S.intactNoHits ω} := by
    let ω₀ : Fin (m + 1) → Bool := Fin.cons true (fun _ => false)
    change 0 < bernProb (Fin.cons 1 p)
      {ω : Fin (m + 1) → Bool | ¬¬netD.conn ω (.inl false) (.inl true) ∧
        ∀ i, ¬(netD.conn ω (.inr (.inl i)) (.inl false) ∨
          netD.conn ω (.inr (.inl i)) (.inl true))}
    refine bernProb_pos_of_mem S.isBias (x := ω₀) ?_ ?_
    · refine ⟨fun hbrk => hbrk (Network.conn_of_mem_members (e := (0 : Fin (m + 1))) rfl
        (by simp [netD]) (by simp [netD])), fun i hi => ?_⟩
      have hconn_le : netD.conn ω₀ ≤ Setoid.block ({.inl false, .inl true} : Set _) := by
        refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
        refine Fin.cases ?_ ?_ e he ha hb
        · intro _ ha' hb'
          exact .inr ⟨by simpa [netD] using ha', by simpa [netD] using hb'⟩
        · intro k hk; simp [ω₀] at hk
      rcases hi with hL | hR
      · rcases hconn_le hL with h | ⟨h1, _⟩
        · simp at h
        · simp at h1
      · rcases hconn_le hR with h | ⟨h1, _⟩
        · simp at h
        · simp at h1
    · change 0 < bernWeight (Fin.cons 1 p) ω₀
      rw [bernWeight, Fin.prod_univ_succ]
      refine mul_pos (by simp [ω₀]) (Finset.prod_pos fun k _ => ?_)
      simp only [ω₀, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
      linarith [(hp k).2]
  have hS_brk : 0 < S.breakProb → 0 < S.breakNoHitsProb := by
    intro hpos
    exfalso
    have hzero : S.breakProb = 0 := by
      rw [SerialStage.breakProb, bernProb_def]
      let fD : (Fin (m + 1) → Bool) → ℝ :=
        ({ω : Fin (m + 1) → Bool | ¬netD.conn ω (.inl false) (.inl true)}).indicator 1
      change bernExp (Fin.cons 1 p) fD = 0
      rw [bernExp_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_self, zero_mul, add_zero, one_mul]
      have h0 : ∀ u : Fin m → Bool, fD (Fin.cons true u) = 0 := by
        intro u
        apply Set.indicator_of_notMem
        intro hbrk
        exact hbrk (Network.conn_of_mem_members (e := 0) rfl
          (by simp [netD]) (by simp [netD]))
      simp [h0, bernExp_const]
    linarith
  let C := single S (.inl hS_par)
    (fun ω i j _ => SerialStage.IsParallel.no_freePair S hS_par i j ω) hS_intact hS_brk
  have hpart_cons : ∀ ω : Fin m → Bool,
      netD.termPartition (Sum.map id Sum.inl) (Fin.cons true ω) =
        G.termPartition (Sum.map id Sum.inl) ω ⊔
          Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I)) := by
    intro ω
    have hconn : netD.conn (Fin.cons true ω) =
        G.conn ω ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I ⊕ Fin h)) := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
        refine Fin.cases ?_ ?_ e he ha hb
        · intro _ ha' hb'
          exact (le_sup_right : Setoid.block _ ≤ _)
            (.inr ⟨by simpa [netD] using ha', by simpa [netD] using hb'⟩)
        · intro k hk ha' hb'
          exact (le_sup_left : G.conn ω ≤ _) (Network.conn_of_mem_members hk ha' hb')
      · exact Setoid.eqvGen_le fun a b ⟨k, hk, ha, hb⟩ =>
          Network.conn_of_mem_members (e := k.succ) hk ha hb
      · refine Setoid.block_le_iff.2 fun a ha b hb =>
          Network.conn_of_mem_members (e := 0) rfl (by simpa [netD] using ha)
            (by simpa [netD] using hb)
    rw [Network.termPartition, hconn, Setoid.comap_sup_of_le_block_range]
    · congr 1
      ext x y
      simp only [Setoid.comap_rel, Setoid.block_rel, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases x with (false | true) | i <;> rcases y with (false | true) | j <;> simp
    · refine Setoid.block_le_iff.2 fun a ha b hb => Setoid.block_rel.2 (.inr ⟨?_, ?_⟩)
      · rcases ha with rfl | rfl
        · exact ⟨.inl false, rfl⟩
        · exact ⟨.inl true, rfl⟩
      · rcases hb with rfl | rfl
        · exact ⟨.inl false, rfl⟩
        · exact ⟨.inl true, rfl⟩
  have hsum_C : ∀ φ : Setoid (Bool ⊕ I) → ℝ,
      ∑ σ : Setoid (Bool ⊕ I), C.chainLaw σ * φ σ =
        ∑ σ : Setoid (Bool ⊕ I), G.termLaw (Sum.map id Sum.inl) p σ *
          φ (σ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))) := by
    intro φ
    rw [single_chainLaw]
    change ∑ σ : Setoid (Bool ⊕ I), netD.termLaw (Sum.map id Sum.inl) (Fin.cons 1 p) σ * φ σ = _
    rw [Network.sum_termLaw_mul, Network.sum_termLaw_mul, bernExp_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_self, zero_mul, add_zero, one_mul]
    exact bernExp_congr p fun ω => congrArg φ (hpart_cons ω)
  refine ⟨C, fun ν hnoT => ?_, fun ν hnoF => ?_⟩
  · funext π
    have hisol : ∀ σ : Setoid (Bool ⊕ I), G.termLaw (Sum.map id Sum.inl) p σ ≠ 0 →
        ∀ x, σ (.inl true) x → x = .inl true := by
      intro σ hne
      have hpos : 0 < G.termLaw (Sum.map id Sum.inl) p σ :=
        lt_of_le_of_ne (G.termLaw_nonneg _ hp.isBias σ) hne.symm
      obtain ⟨ω, hω⟩ := exists_pos_of_bernExp_pos hp.isBias hpos
      have hω_eq : G.termPartition (Sum.map id Sum.inl) ω = σ := by
        by_contra hneq; simp [hneq] at hω
      subst hω_eq
      intro x hx
      have hmem : Sum.map id Sum.inl x = .inl true :=
        Network.mem_of_conn (W := {v | v = .inl true})
          (fun e _ a ha haW b _ => by rw [haW] at ha; exact absurd ha (hnoT e)) hx rfl
      rcases x with (false | true) | i <;> simp at hmem ⊢
    simp only [seriesLaw, lawJoin_apply]
    have hL : (∑ σ, ∑ τ, if seriesPart σ τ = π then C.chainLaw σ * ν τ else 0) =
        ∑ σ, C.chainLaw σ * ∑ τ, if seriesPart σ τ = π then ν τ else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [hL, hsum_C]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : G.termLaw (Sum.map id Sum.inl) p σ = 0
    · simp [hσ]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [seriesPart_sup_block_left (hisol σ hσ)]
      split_ifs <;> simp
  · funext π
    have hisol : ∀ τ : Setoid (Bool ⊕ I), G.termLaw (Sum.map id Sum.inl) p τ ≠ 0 →
        ∀ x, τ (.inl false) x → x = .inl false := by
      intro τ hne
      have hpos : 0 < G.termLaw (Sum.map id Sum.inl) p τ :=
        lt_of_le_of_ne (G.termLaw_nonneg _ hp.isBias τ) hne.symm
      obtain ⟨ω, hω⟩ := exists_pos_of_bernExp_pos hp.isBias hpos
      have hω_eq : G.termPartition (Sum.map id Sum.inl) ω = τ := by
        by_contra hneq; simp [hneq] at hω
      subst hω_eq
      intro x hx
      have hmem : Sum.map id Sum.inl x = .inl false :=
        Network.mem_of_conn (W := {v | v = .inl false})
          (fun e _ a ha haW b _ => by rw [haW] at ha; exact absurd ha (hnoF e)) hx rfl
      rcases x with (false | true) | i <;> simp at hmem ⊢
    simp only [seriesLaw, lawJoin_apply]
    rw [Finset.sum_comm]
    have hL : (∑ τ, ∑ σ, if seriesPart σ τ = π then ν σ * C.chainLaw τ else 0) =
        ∑ τ, C.chainLaw τ * ∑ σ, if seriesPart σ τ = π then ν σ else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [mul_comm]
    rw [hL, hsum_C]
    have hR : (∑ σ, ∑ τ, if σ ⊔ τ = π then ν σ * G.termLaw (Sum.map id Sum.inl) p τ else 0) =
        ∑ τ, G.termLaw (Sum.map id Sum.inl) p τ * ∑ σ, if σ ⊔ τ = π then ν σ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [mul_comm]
    rw [hR]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : G.termLaw (Sum.map id Sum.inl) p τ = 0
    · simp [hτ]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [seriesPart_sup_block_right (hisol τ hτ)]

end Percolation.SerialChain
