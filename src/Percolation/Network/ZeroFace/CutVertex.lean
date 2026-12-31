/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.ZeroFace.Restrict
public import Percolation.Network.Serial.Series
public import Percolation.Tools.Combinatorics.TwoPaths

/-!
# Splitting at a separating vertex

Partition the bonds according to reachability after deleting a separating vertex.
Each new factor lies on the same forbidden face and has strictly fewer bonds.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.ZeroFace

open SerialChain

/-- Any connected `ReducedNet` has a configuration realizing `serialAnchorBlock I`. -/
private theorem ReducedNet.exists_anchor_config {I : Type*}
    (M : ReducedNet I) (hMconn : M.graph.Connected) :
    ∃ ω : Fin M.numE → Bool, M.net.termPartition M.termMap ω = serialAnchorBlock I := by
  classical
  let ω₀ : Fin M.numE → Bool := fun e => decide (∀ i : I, Sum.inr i ∉ M.net.members e)
  have hisol : ∀ (k : I) (v : Fin M.numV ⊕ I), M.net.conn ω₀ (.inr k) v → v = .inr k :=
    fun k v hv => Network.mem_of_conn (W := {x | x = .inr k}) (fun e he a ha haW _ _ =>
      absurd (haW ▸ ha)
        (of_decide_eq_true (show decide (∀ i : I, Sum.inr i ∉ M.net.members e) = true from he) k))
      hv rfl
  refine ⟨ω₀, le_antisymm ?_ ?_⟩
  · intro x y hxy
    rcases x with (false | true) | i <;> rcases y with (false | true) | j
    · exact (serialAnchorBlock I).refl' _
    · exact .inr ⟨.inl rfl, .inr rfl⟩
    · exact absurd (hisol j _ ((M.net.conn ω₀).symm' hxy)) (by simp [ReducedNet.termMap])
    · exact .inr ⟨.inr rfl, .inl rfl⟩
    · exact (serialAnchorBlock I).refl' _
    · exact absurd (hisol j _ ((M.net.conn ω₀).symm' hxy)) (by simp [ReducedNet.termMap])
    · exact absurd (hisol i _ hxy) (by simp [ReducedNet.termMap])
    · exact absurd (hisol i _ hxy) (by simp [ReducedNet.termMap])
    · rw [Sum.inr.inj (hisol i _ hxy)]
  · refine Setoid.block_le_iff.2 ?_
    have hconn_ab : M.net.conn ω₀ (.inl M.left) (.inl M.right) := by
      obtain ⟨l, _, hch, hlast⟩ := exists_nodup_isChain_of_reflTransGen
        ((M.graph.reachable_iff_reflTransGen M.left M.right).1
          (hMconn.preconnected M.left M.right))
      refine M.conn_of_isChain_subset (S := Finset.univ.image Sum.inl) (fun e he => ?_) hch hlast
        (fun z _ => Finset.mem_image_of_mem Sum.inl (Finset.mem_univ z))
      refine decide_eq_true fun i hi => ?_
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 (he hi)
      simp at h
    rintro a (rfl | rfl) b (rfl | rfl)
    · exact (M.net.termPartition M.termMap ω₀).refl' _
    · exact hconn_ab
    · exact (M.net.conn ω₀).symm' hconn_ab
    · exact (M.net.termPartition M.termMap ω₀).refl' _

private theorem ReducedNet.split_cut_conn_left {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (hconn : N.graph.Connected) {w : Fin N.numV} (hwL : w ≠ N.left)
    {U : Fin N.numV → Prop}
    (hU_def : ∀ x, U x ↔ x ≠ w ∧
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ w ∧ b ≠ w) N.left x)
    (hUL : U N.left) (hUR : ¬U N.right)
    {PE₁ : Fin N.numE → Prop} (hPE₁_def : ∀ e, PE₁ e ↔ ∃ x, U x ∧ Sum.inl x ∈ N.net.members e)
    {nV₁ nE₁ : ℕ}
    (eV₁ : {v : Fin N.numV // U v ∨ v = w} ≃ Fin nV₁)
    (eE₁ : {e : Fin N.numE // PE₁ e} ≃ Fin nE₁)
    (hcl₁ : ∀ e, PE₁ e → ∀ v, Sum.inl v ∈ N.net.members e → U v ∨ v = w) :
    (N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm).graph.Connected := by
  let N₁ := N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm
  obtain ⟨lP, _, hPch, hPlast⟩ := exists_nodup_isChain_of_reflTransGen
    ((N.graph.reachable_iff_reflTransGen N.left N.right).1 (hconn.preconnected N.left N.right))
  have : Nonempty (Fin N₁.numV) := ⟨N₁.left⟩
  refine ⟨fun a b => ?_⟩
  suffices hL : ∀ x : Fin N₁.numV, N₁.graph.Reachable N₁.left x from (hL a).symm.trans (hL b)
  intro x
  rw [N₁.graph.reachable_iff_reflTransGen]
  have hstep_U : ∀ y : Fin N.numV, (hy : U y) →
      Relation.ReflTransGen N₁.graph.Adj N₁.left (eV₁ ⟨y, .inl hy⟩) := by
    intro y hy
    rcases (hU_def y).1 hy with ⟨hyw, hrt⟩
    induction hrt with
    | refl => exact .refl
    | @tail c d hlc hcd ih =>
      have hcU : U c := (hU_def c).2 ⟨hcd.2.1, hlc⟩
      have hdU : U d := (hU_def d).2 ⟨hcd.2.2, hlc.tail hcd⟩
      obtain ⟨e, heq⟩ := N.exists_edge_of_adj hcd.1
      have hPE : PE₁ e := (hPE₁_def e).2 ⟨c, hcU, heq ▸ Finset.mem_insert_self _ _⟩
      refine (ih hcU hcd.2.1).tail ⟨fun h => hcd.1.ne (congrArg Subtype.val (eV₁.injective h)),
        eE₁ ⟨e, hPE⟩, ?_, ?_⟩
      · exact (N.restrict_mem_inl_iff eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm _ _).2
          (by simp [heq])
      · exact (N.restrict_mem_inl_iff eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm _ _).2
          (by simp [heq])
  rcases (eV₁.symm x).property with hU | hxw
  · have hx_eq : eV₁ ⟨(eV₁.symm x).val, .inl hU⟩ = x := eV₁.apply_symm_apply x
    rw [← hx_eq]; exact hstep_U _ hU
  · obtain ⟨u, v, hadj, huU, hvU⟩ : ∃ u v, N.graph.Adj u v ∧ U u ∧ ¬U v := by
      by_contra! hc
      apply hUR
      have hr := reflTransGen_of_mem_isChain hPch (List.mem_of_getLast? hPlast)
      suffices hU : ∀ y, Relation.ReflTransGen N.graph.Adj N.left y → U y from hU _ hr
      intro y hy
      induction hy with
      | refl => exact hUL
      | tail _ h ih => exact hc _ _ h ih
    have hvw : v = w := by
      by_contra hne
      have hu' := (hU_def u).1 huU
      exact hvU ((hU_def v).2 ⟨hne, hu'.2.tail ⟨hadj, hu'.1, hne⟩⟩)
    subst v
    obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
    have hPE : PE₁ e := (hPE₁_def e).2 ⟨u, huU, heq ▸ Finset.mem_insert_self _ _⟩
    have hx_eq : eV₁ ⟨w, .inr rfl⟩ = x := by
      have : (⟨w, .inr rfl⟩ : {v // U v ∨ v = w}) = eV₁.symm x := Subtype.ext hxw.symm
      rw [this]; exact eV₁.apply_symm_apply x
    rw [← hx_eq]
    refine (hstep_U u huU).tail ⟨fun h => hadj.ne (congrArg Subtype.val (eV₁.injective h)),
      eE₁ ⟨e, hPE⟩, ?_, ?_⟩
    · exact (N.restrict_mem_inl_iff eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm _ _).2
        (by simp [heq])
    · exact (N.restrict_mem_inl_iff eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm _ _).2
        (by simp [heq])

private theorem ReducedNet.split_cut_conn_right {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (hconn : N.graph.Connected) {w : Fin N.numV} (hwR : w ≠ N.right)
    {U : Fin N.numV → Prop}
    (hU_def : ∀ x, U x ↔ x ≠ w ∧
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ w ∧ b ≠ w) N.left x)
    (hUw : ¬U w) (hUR : ¬U N.right)
    {PE₂ : Fin N.numE → Prop} (hPE₂_def : ∀ e, PE₂ e ↔ ¬∃ x, U x ∧ Sum.inl x ∈ N.net.members e)
    {nV₂ nE₂ : ℕ}
    (eV₂ : {v : Fin N.numV // ¬U v} ≃ Fin nV₂)
    (eE₂ : {e : Fin N.numE // PE₂ e} ≃ Fin nE₂)
    (hcl₂ : ∀ e, PE₂ e → ∀ v, Sum.inl v ∈ N.net.members e → ¬U v) :
    (N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR).graph.Connected := by
  let N₂ := N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR
  let AvoidW : Fin N.numV → Fin N.numV → Prop := fun a b => N.graph.Adj a b ∧ a ≠ w ∧ b ≠ w
  have : Nonempty (Fin N₂.numV) := ⟨N₂.left⟩
  refine ⟨fun a b => ?_⟩
  suffices hW : ∀ x : Fin N₂.numV, N₂.graph.Reachable N₂.left x from (hW a).symm.trans (hW b)
  intro x
  set z := (eV₂.symm x).val
  have hz : ¬U z := (eV₂.symm x).property
  by_cases hzw : z = w
  · have hx_eq : N₂.left = x := by
      have : (⟨w, hUw⟩ : {v // ¬U v}) = eV₂.symm x := Subtype.ext hzw.symm
      change eV₂ ⟨w, hUw⟩ = x
      rw [this]; exact eV₂.apply_symm_apply x
    rw [hx_eq]
  · obtain ⟨m, _, hmch, hmlast⟩ := exists_nodup_isChain_of_reflTransGen
      ((N.graph.reachable_iff_reflTransGen z N.left).1 (hconn.preconnected z N.left))
    have hw_on_m : w ∈ z :: m := by
      by_contra hnw
      have hrt : Relation.ReflTransGen AvoidW N.left z := by
        have hsym : Relation.ReflTransGen AvoidW z N.left := by
          have h1 : ∀ (a : Fin N.numV) (l : List (Fin N.numV)),
              (a :: l).IsChain N.graph.Adj → N.left ∈ (a :: l).getLast? → w ∉ a :: l →
              Relation.ReflTransGen AvoidW a N.left := by
            intro a l hc hlast hnw'
            induction l generalizing a with
            | nil =>
              have : a = N.left := (List.mem_singleton.1 (List.mem_of_getLast? hlast)).symm
              subst this; exact .refl
            | cons a' t ih =>
              obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
              rw [List.getLast?_cons_cons] at hlast
              exact Relation.ReflTransGen.head
                ⟨hadj, fun h => hnw' (h ▸ List.mem_cons_self),
                  fun h => hnw' (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
                (ih a' hc' hlast fun h => hnw' (List.mem_cons_of_mem _ h))
          exact h1 z m hmch hmlast hnw
        have : Std.Symm AvoidW := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        exact Relation.ReflTransGen.stdSymm.symm _ _ hsym
      exact hz ((hU_def z).2 ⟨hzw, hrt⟩)
    have hreach_zw : Relation.ReflTransGen N₂.graph.Adj x N₂.left := by
      have haux : ∀ (a : Fin N.numV) (ha : ¬U a) (l : List (Fin N.numV)),
          (a :: l).IsChain N.graph.Adj → w ∈ a :: l →
          Relation.ReflTransGen N₂.graph.Adj (eV₂ ⟨a, ha⟩) N₂.left := by
        intro a ha l hc hwm
        induction l generalizing a with
        | nil =>
          have haw : a = w := (List.mem_singleton.1 hwm).symm
          have : eV₂ ⟨a, ha⟩ = N₂.left := congrArg eV₂ (Subtype.ext haw)
          rw [this]
        | cons a' t ih =>
          by_cases haw : a = w
          · have : eV₂ ⟨a, ha⟩ = N₂.left := congrArg eV₂ (Subtype.ext haw)
            rw [this]
          · obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
            have hwm' : w ∈ a' :: t := (List.mem_cons.1 hwm).resolve_left (Ne.symm haw)
            have ha' : ¬U a' := fun hUa' => by
              rcases (hU_def a').1 hUa' with ⟨ha'w, hrt'⟩
              exact ha ((hU_def a).2 ⟨haw, hrt'.tail ⟨hadj.symm, ha'w, haw⟩⟩)
            obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
            have hPE₂ : PE₂ e := (hPE₂_def e).2 fun ⟨y, hyU, hye⟩ => by
              rw [heq, Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with h | h
              · exact ha ((Sum.inl.inj h) ▸ hyU)
              · exact ha' ((Sum.inl.inj h) ▸ hyU)
            have hadj₂ : N₂.graph.Adj (eV₂ ⟨a, ha⟩) (eV₂ ⟨a', ha'⟩) := by
              refine ⟨fun h => hadj.ne (congrArg Subtype.val (eV₂.injective h)),
                eE₂ ⟨e, hPE₂⟩, ?_, ?_⟩
              · exact (N.restrict_mem_inl_iff eV₂ eE₂ hcl₂ w N.right hUw hUR hwR _ _).2
                  (by simp [heq])
              · exact (N.restrict_mem_inl_iff eV₂ eE₂ hcl₂ w N.right hUw hUR hwR _ _).2
                  (by simp [heq])
            exact Relation.ReflTransGen.head hadj₂ (ih a' ha' hc' hwm')
      have hx_eq : eV₂ ⟨z, hz⟩ = x := eV₂.apply_symm_apply x
      rw [← hx_eq]; exact haux z hz m hmch hw_on_m
    exact ((N₂.graph.reachable_iff_reflTransGen x N₂.left).2 hreach_zw).symm

private theorem ReducedNet.split_cut_series_part {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {w : Fin N.numV} (hwL : w ≠ N.left) (hwR : w ≠ N.right)
    {U : Fin N.numV → Prop} (hUL : U N.left) (hUw : ¬U w) (hUR : ¬U N.right)
    {PE₁ : Fin N.numE → Prop} {nV₁ nE₁ nV₂ nE₂ : ℕ}
    (eV₁ : {v : Fin N.numV // U v ∨ v = w} ≃ Fin nV₁)
    (eE₁ : {e : Fin N.numE // PE₁ e} ≃ Fin nE₁)
    (eV₂ : {v : Fin N.numV // ¬U v} ≃ Fin nV₂)
    (eE₂ : {e : Fin N.numE // ¬PE₁ e} ≃ Fin nE₂)
    (hcl₁ : ∀ e, PE₁ e → ∀ v, Sum.inl v ∈ N.net.members e → U v ∨ v = w)
    (hcl₂ : ∀ e, ¬PE₁ e → ∀ v, Sum.inl v ∈ N.net.members e → ¬U v)
    (eAllE : Fin (N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm).numE ⊕
      Fin (N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR).numE ≃ Fin N.numE)
    (heAllE : ∀ e, eAllE e = Sum.elim (fun e => (eE₁.symm e).val) (fun e => (eE₂.symm e).val) e)
    (ω₁ : Fin (N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm).numE → Bool)
    (ω₂ : Fin (N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR).numE → Bool) :
    (N.net.comp eAllE).termPartition N.termMap (Sum.elim ω₁ ω₂) =
      seriesPart
        ((N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm).net.termPartition
          (N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm).termMap ω₁)
        ((N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR).net.termPartition
          (N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR).termMap ω₂) := by
  let N₁ := N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm
  let N₂ := N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR
  let A₁ := {v : Fin N.numV // U v ∧ v ≠ N.left}
  let A₂ := {v : Fin N.numV // ¬U v ∧ v ≠ w ∧ v ≠ N.right}
  let decV₁ : (Bool ⊕ I) ⊕ A₁ ≃ Fin N₁.numV ⊕ I :=
    { toFun := Sum.elim N₁.termMap (fun v => .inl (eV₁ ⟨v.val, .inl v.property.1⟩))
      invFun := fun x => match x with
        | .inr i => .inl (.inr i)
        | .inl v =>
          if hL : (eV₁.symm v).val = N.left then .inl (.inl false)
          else if hW : (eV₁.symm v).val = w then .inl (.inl true)
          else .inr ⟨(eV₁.symm v).val, (eV₁.symm v).property.resolve_right hW, hL⟩
      left_inv := by
        rintro (((false | true) | i) | ⟨v, hUv, hL⟩)
        · simp [ReducedNet.termMap, N₁, ReducedNet.restrict]
        · simp [ReducedNet.termMap, N₁, ReducedNet.restrict, hwL]
        · rfl
        · have hW : v ≠ w := fun h => hUw (h ▸ hUv)
          simp [hL, hW]
      right_inv := by
        rintro (v | i)
        · by_cases hL : (eV₁.symm v).val = N.left
          · simp only [hL, ↓reduceDIte, Sum.elim_inl]
            change Sum.inl (eV₁ ⟨N.left, .inl hUL⟩) = Sum.inl v
            have hsub : (⟨N.left, .inl hUL⟩ : {v // U v ∨ v = w}) = eV₁.symm v :=
              Subtype.ext hL.symm
            rw [hsub]; exact congrArg Sum.inl (eV₁.apply_symm_apply v)
          · by_cases hW : (eV₁.symm v).val = w
            · simp only [hW, hwL, ↓reduceDIte, Sum.elim_inl]
              change Sum.inl (eV₁ ⟨w, .inr rfl⟩) = Sum.inl v
              have hsub : (⟨w, .inr rfl⟩ : {v // U v ∨ v = w}) = eV₁.symm v := Subtype.ext hW.symm
              rw [hsub]; exact congrArg Sum.inl (eV₁.apply_symm_apply v)
            · simp only [hL, hW, ↓reduceDIte, Sum.elim_inr]
              exact congrArg Sum.inl (eV₁.apply_symm_apply v)
        · rfl }
  let decV₂ : (Bool ⊕ I) ⊕ A₂ ≃ Fin N₂.numV ⊕ I :=
    { toFun := Sum.elim N₂.termMap (fun v => .inl (eV₂ ⟨v.val, v.property.1⟩))
      invFun := fun x => match x with
        | .inr i => .inl (.inr i)
        | .inl v =>
          if hW : (eV₂.symm v).val = w then .inl (.inl false)
          else if hR : (eV₂.symm v).val = N.right then .inl (.inl true)
          else .inr ⟨(eV₂.symm v).val, (eV₂.symm v).property, hW, hR⟩
      left_inv := by
        rintro (((false | true) | i) | ⟨v, hnU, hW, hR⟩)
        · simp [ReducedNet.termMap, N₂, ReducedNet.restrict]
        · simp [ReducedNet.termMap, N₂, ReducedNet.restrict, hwR.symm]
        · rfl
        · simp [hW, hR]
      right_inv := by
        rintro (v | i)
        · by_cases hW : (eV₂.symm v).val = w
          · simp only [hW, ↓reduceDIte, Sum.elim_inl]
            change Sum.inl (eV₂ ⟨w, hUw⟩) = Sum.inl v
            have hsub : (⟨w, hUw⟩ : {v // ¬U v}) = eV₂.symm v := Subtype.ext hW.symm
            rw [hsub]; exact congrArg Sum.inl (eV₂.apply_symm_apply v)
          · by_cases hR : (eV₂.symm v).val = N.right
            · simp only [hR, hwR.symm, ↓reduceDIte, Sum.elim_inl]
              change Sum.inl (eV₂ ⟨N.right, hUR⟩) = Sum.inl v
              have hsub : (⟨N.right, hUR⟩ : {v // ¬U v}) = eV₂.symm v := Subtype.ext hR.symm
              rw [hsub]; exact congrArg Sum.inl (eV₂.apply_symm_apply v)
            · simp only [hW, hR, ↓reduceDIte, Sum.elim_inr]
              exact congrArg Sum.inl (eV₂.apply_symm_apply v)
        · rfl }
  let ι : Fin 3 ⊕ I → Fin N.numV ⊕ I
    | .inl 0 => .inl N.left
    | .inl 1 => .inl w
    | .inl 2 => .inl N.right
    | .inr i => .inr i
  let g₁ : (Bool ⊕ I) ⊕ A₁ → Fin N.numV ⊕ I := Sum.map (fun v => (eV₁.symm v).val) id ∘ decV₁
  let g₂ : (Bool ⊕ I) ⊕ A₂ → Fin N.numV ⊕ I := Sum.map (fun v => (eV₂.symm v).val) id ∘ decV₂
  let G₁' := N₁.net.map decV₁.symm
  let G₂' := N₂.net.map decV₂.symm
  have hcomp_net : N.net.comp eAllE = (G₁'.map g₁).union (G₂'.map g₂) := by
    refine Network.ext (funext fun e => Finset.ext fun x => ?_)
    rcases e with e | e
    · have h1 : (G₁'.map g₁).members e =
          (N₁.net.map (Sum.map (fun v => (eV₁.symm v).val) id)).members e := by
        simp only [G₁', Network.members_map, Finset.image_image, g₁]
        exact Finset.image_congr fun y _ =>
          congrArg (Sum.map (fun v => (eV₁.symm v).val) id) (decV₁.apply_symm_apply y)
      have h2 : (N₁.net.map (Sum.map (fun v => (eV₁.symm v).val) id)).members e =
          N.net.members (eE₁.symm e).val :=
        congrArg (fun net => net.members e)
          (N.restrict_map_eq eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm)
      rw [Network.members_union_inl, h1, h2, Network.members_comp, heAllE]; rfl
    · have h1 : (G₂'.map g₂).members e =
          (N₂.net.map (Sum.map (fun v => (eV₂.symm v).val) id)).members e := by
        simp only [G₂', Network.members_map, Finset.image_image, g₂]
        exact Finset.image_congr fun y _ =>
          congrArg (Sum.map (fun v => (eV₂.symm v).val) id) (decV₂.apply_symm_apply y)
      have h2 : (N₂.net.map (Sum.map (fun v => (eV₂.symm v).val) id)).members e =
          N.net.members (eE₂.symm e).val :=
        congrArg (fun net => net.members e)
          (N.restrict_map_eq eV₂ eE₂ hcl₂ w N.right hUw hUR hwR)
      rw [Network.members_union_inr, h1, h2, Network.members_comp, heAllE]; rfl
  have hG₁_part : G₁'.termPartition Sum.inl ω₁ = N₁.net.termPartition N₁.termMap ω₁ := by
    have hcomp : Sum.inl = decV₁.symm ∘ N₁.termMap := by
      funext s; exact (decV₁.symm_apply_apply (.inl s)).symm
    rw [Network.termPartition, Network.termPartition, Network.conn_map, hcomp,
      Setoid.comap_comp, Setoid.comap_map_eq _ _ decV₁.symm.injective]
  have hG₂_part : G₂'.termPartition Sum.inl ω₂ = N₂.net.termPartition N₂.termMap ω₂ := by
    have hcomp : Sum.inl = decV₂.symm ∘ N₂.termMap := by
      funext s; exact (decV₂.symm_apply_apply (.inl s)).symm
    rw [Network.termPartition, Network.termPartition, Network.conn_map, hcomp,
      Setoid.comap_comp, Setoid.comap_map_eq _ _ decV₂.symm.injective]
  have hterm_eq : N.termMap = ι ∘ outerMap := by funext s; rcases s with (false | true) | i <;> rfl
  change (N.net.comp eAllE).termPartition N.termMap (Sum.elim ω₁ ω₂) =
    seriesPart (N₁.net.termPartition N₁.termMap ω₁) (N₂.net.termPartition N₂.termMap ω₂)
  rw [hcomp_net, hterm_eq, ← hG₁_part, ← hG₂_part]
  refine termPartition_series_of_inj G₁' G₂' g₁ g₂ ι
    (fun s => by
      rcases s with (false | true) | i
      · change Sum.inl (eV₁.symm (eV₁ ⟨N.left, .inl hUL⟩)).val = Sum.inl N.left
        rw [eV₁.symm_apply_apply]
      · change Sum.inl (eV₁.symm (eV₁ ⟨w, .inr rfl⟩)).val = Sum.inl w
        rw [eV₁.symm_apply_apply]
      · rfl)
    (fun s => by
      rcases s with (false | true) | i
      · change Sum.inl (eV₂.symm (eV₂ ⟨w, hUw⟩)).val = Sum.inl w
        rw [eV₂.symm_apply_apply]
      · change Sum.inl (eV₂.symm (eV₂ ⟨N.right, hUR⟩)).val = Sum.inl N.right
        rw [eV₂.symm_apply_apply]
      · rfl)
    ?_ ω₁ ω₂
  classical
  let invV : Fin N.numV ⊕ I → (Fin 3 ⊕ I) ⊕ (A₁ ⊕ A₂)
    | .inr i => .inl (.inr i)
    | .inl v =>
      if hL : v = N.left then .inl (.inl 0)
      else if hW : v = w then .inl (.inl 1)
      else if hR : v = N.right then .inl (.inl 2)
      else if hUv : U v then .inr (.inl ⟨v, hUv, hL⟩)
      else .inr (.inr ⟨v, hUv, hW, hR⟩)
  refine Function.LeftInverse.injective (g := invV) ?_
  rintro (a | ⟨v, hUv, hL⟩ | ⟨v, hnU, hW, hR⟩)
  · rcases a with a | i
    · fin_cases a
      · simp [invV, ι]
      · simp [invV, ι, hwL]
      · simp [invV, ι, N.ne_ends.symm, hwR.symm]
    · rfl
  · have hW : v ≠ w := fun h => hUw (h ▸ hUv)
    have hR : v ≠ N.right := fun h => hUR (h ▸ hUv)
    have hval : g₁ (.inr ⟨v, hUv, hL⟩) = .inl v := by
      change Sum.inl (eV₁.symm (eV₁ ⟨v, .inl hUv⟩)).val = Sum.inl v
      rw [eV₁.symm_apply_apply]
    change invV (g₁ (.inr ⟨v, hUv, hL⟩)) = _; rw [hval]; simp [invV, hL, hW, hR, hUv]
  · have hL : v ≠ N.left := fun h => hnU (h ▸ hUL)
    have hval : g₂ (.inr ⟨v, hnU, hW, hR⟩) = .inl v := by
      change Sum.inl (eV₂.symm (eV₂ ⟨v, hnU⟩)).val = Sum.inl v
      rw [eV₂.symm_apply_apply]
    change invV (g₂ (.inr ⟨v, hnU, hW, hR⟩)) = _; rw [hval]; simp [invV, hL, hW, hR, hnU]

/-- split a connected `ReducedNet` at an internal cut vertex `w` into two strictly smaller
connected `ReducedNet`s `N₁` (from `left` to `w`) and `N₂` (from `w` to `right`) whose series law
equals `N.law`. -/
theorem ReducedNet.split_cut_vertex {I : Type*} [Finite I] (N : ReducedNet I)
    (hconn : N.graph.Connected) (hforb : N.NoForb) {w : Fin N.numV}
    (hw : w ≠ N.left ∧ w ≠ N.right ∧ ∀ p : N.graph.Walk N.left N.right, w ∈ p.support) :
    ∃ N₁ N₂ : ReducedNet I,
      N₁.numE < N.numE ∧ N₂.numE < N.numE ∧
      N₁.graph.Connected ∧ N₂.graph.Connected ∧ N₁.NoForb ∧ N₂.NoForb ∧
      seriesLaw N₁.law N₂.law = N.law := by
  classical
  rcases hw with ⟨hwL, hwR, hcut⟩
  let AvoidW : Fin N.numV → Fin N.numV → Prop := fun a b => N.graph.Adj a b ∧ a ≠ w ∧ b ≠ w
  let U : Fin N.numV → Prop := fun x => x ≠ w ∧ Relation.ReflTransGen AvoidW N.left x
  have hUL : U N.left := ⟨hwL.symm, .refl⟩
  have hUR : ¬U N.right := by
    intro ⟨_, hrt⟩
    obtain ⟨m, _, hmch, hmlast⟩ := exists_nodup_isChain_of_reflTransGen hrt
    obtain ⟨p, hp⟩ := N.graph.exists_walk_support (hmch.imp fun _ _ h => h.1) hmlast
    have hw_mem : w ∈ N.left :: m := hp ▸ hcut p
    rcases List.mem_cons.1 hw_mem with h | hw'
    · exact hwL h
    · have hrt_w := reflTransGen_of_mem_isChain hmch (List.mem_cons_of_mem _ hw')
      cases hrt_w with
      | refl => exact hwL rfl
      | tail _ hstep => exact hstep.2.2 rfl
  have hUw : ¬U w := fun h => h.1 rfl
  let PV₁ : Fin N.numV → Prop := fun v => U v ∨ v = w
  let PV₂ : Fin N.numV → Prop := fun v => ¬U v
  let PE₁ : Fin N.numE → Prop := fun e => ∃ x, U x ∧ Sum.inl x ∈ N.net.members e
  let PE₂ : Fin N.numE → Prop := fun e => ¬PE₁ e
  have hcl₁ : ∀ e, PE₁ e → ∀ v, Sum.inl v ∈ N.net.members e → PV₁ v := by
    rintro e ⟨x, ⟨hxw, hrt⟩, hxe⟩ v hve
    by_cases hvw : v = w
    · exact .inr hvw
    · left
      by_cases hxv : x = v
      · exact hxv ▸ ⟨hxw, hrt⟩
      · exact ⟨hvw, hrt.tail ⟨⟨hxv, e, hxe, hve⟩, hxw, hvw⟩⟩
  have hcl₂ : ∀ e, PE₂ e → ∀ v, Sum.inl v ∈ N.net.members e → PV₂ v :=
    fun e hPE₂ v hve hUv => hPE₂ ⟨v, hUv, hve⟩
  let eV₁ := Fintype.equivFin {v : Fin N.numV // PV₁ v}
  let eE₁ := Fintype.equivFin {e : Fin N.numE // PE₁ e}
  let eV₂ := Fintype.equivFin {v : Fin N.numV // PV₂ v}
  let eE₂ := Fintype.equivFin {e : Fin N.numE // PE₂ e}
  let N₁ := N.restrict eV₁ eE₁ hcl₁ N.left w (.inl hUL) (.inr rfl) hwL.symm
  let N₂ := N.restrict eV₂ eE₂ hcl₂ w N.right hUw hUR hwR
  obtain ⟨lP, _, hPch, hPlast⟩ := exists_nodup_isChain_of_reflTransGen
    ((N.graph.reachable_iff_reflTransGen N.left N.right).1 (hconn.preconnected N.left N.right))
  have hPE₁_ne : ∃ e, PE₁ e := by
    cases lP with
    | nil => exact absurd (Option.some.inj hPlast) N.ne_ends
    | cons a t =>
      obtain ⟨e, heq⟩ := N.exists_edge_of_adj (List.isChain_cons_cons.1 hPch).1
      exact ⟨e, N.left, hUL, heq ▸ Finset.mem_insert_self _ _⟩
  have hPE₂_ne : ∃ e, PE₂ e := by
    obtain ⟨a, hadj⟩ : ∃ a, N.graph.Adj a N.right := by
      obtain ⟨q⟩ := hconn.preconnected N.right N.left
      have haux : ∀ x, N.right ≠ x → N.graph.Walk N.right x → ∃ a, N.graph.Adj a N.right := by
        intro x hx p
        cases p with
        | nil => exact (hx rfl).elim
        | cons he _ => exact ⟨_, he.symm⟩
      exact haux _ N.ne_ends.symm q
    obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
    refine ⟨e, fun ⟨x, hxU, hxe⟩ => ?_⟩
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with h | h
    · have hxa : x = a := Sum.inl.inj h
      subst hxa; exact hUR ⟨hwR.symm, hxU.2.tail ⟨hadj, hxU.1, hwR.symm⟩⟩
    · exact hUR ((Sum.inl.inj h) ▸ hxU)
  have hlt₁ : N₁.numE < N.numE := by
    obtain ⟨e₀, he₀⟩ := hPE₂_ne
    simpa [N₁, ReducedNet.restrict, Fintype.card_fin] using
      Fintype.card_subtype_lt (p := PE₁) (x := e₀) he₀
  have hlt₂ : N₂.numE < N.numE := by
    obtain ⟨e₀, he₀⟩ := hPE₁_ne
    simpa [N₂, ReducedNet.restrict, Fintype.card_fin] using
      Fintype.card_subtype_lt (p := PE₂) (x := e₀) (not_not.2 he₀)
  have hconn₁ : N₁.graph.Connected :=
    N.split_cut_conn_left hconn hwL (fun _ => Iff.rfl) hUL hUR (fun _ => Iff.rfl) eV₁ eE₁ hcl₁
  have hconn₂ : N₂.graph.Connected :=
    N.split_cut_conn_right hconn hwR (fun _ => Iff.rfl) hUw hUR (fun _ => Iff.rfl) eV₂ eE₂ hcl₂
  let eAllE : Fin N₁.numE ⊕ Fin N₂.numE ≃ Fin N.numE :=
    { toFun := Sum.elim (fun e => (eE₁.symm e).val) (fun e => (eE₂.symm e).val)
      invFun := fun e => if h : PE₁ e then .inl (eE₁ ⟨e, h⟩) else .inr (eE₂ ⟨e, h⟩)
      left_inv := by
        rintro (e | e)
        · have he : PE₁ (eE₁.symm e).val := (eE₁.symm e).property
          simp only [Sum.elim_inl, he, ↓reduceDIte]
          exact congrArg Sum.inl (eE₁.apply_symm_apply e)
        · have he : ¬PE₁ (eE₂.symm e).val := (eE₂.symm e).property
          simp only [Sum.elim_inr, he, ↓reduceDIte]
          exact congrArg Sum.inr (eE₂.apply_symm_apply e)
      right_inv := fun e => by
        by_cases h : PE₁ e
        · simp only [h, ↓reduceDIte]; exact congrArg Subtype.val (eE₁.symm_apply_apply ⟨e, h⟩)
        · simp only [h, ↓reduceDIte]; exact congrArg Subtype.val (eE₂.symm_apply_apply ⟨e, h⟩) }
  have hpart_series : ∀ (ω₁ : Fin N₁.numE → Bool) (ω₂ : Fin N₂.numE → Bool),
      (N.net.comp eAllE).termPartition N.termMap (Sum.elim ω₁ ω₂) =
        seriesPart (N₁.net.termPartition N₁.termMap ω₁) (N₂.net.termPartition N₂.termMap ω₂) :=
    N.split_cut_series_part hwL hwR hUL hUw hUR eV₁ eE₁ eV₂ eE₂ hcl₁ hcl₂ eAllE (fun _ => rfl)
  have hlaw_eq : seriesLaw N₁.law N₂.law = N.law :=
    (termLaw_eq_seriesLaw N.net N.termMap N.bias N₁.net N₁.termMap N₁.bias
      N₂.net N₂.termMap N₂.bias eAllE (by funext e; rcases e with e | e <;> rfl) hpart_series).symm
  have hforb₁ : N₁.NoForb := by
    intro ω₁ hmem
    obtain ⟨ω₂, hω₂⟩ := N₂.exists_anchor_config hconn₂
    let ω_all := Sum.elim ω₁ ω₂ ∘ eAllE.symm
    have hcomp_ω : ω_all ∘ eAllE = Sum.elim ω₁ ω₂ := by funext e; simp [ω_all]
    have hpart : N.net.termPartition N.termMap ω_all = N₁.net.termPartition N₁.termMap ω₁ := by
      have h1 : N.net.termPartition N.termMap ω_all =
          (N.net.comp eAllE).termPartition N.termMap (Sum.elim ω₁ ω₂) := by
        rw [Network.termPartition, Network.termPartition, ← hcomp_ω, N.net.conn_comp]
      rw [h1, hpart_series ω₁ ω₂, hω₂]
      have hblk :
          serialAnchorBlock I = ⊥ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I)) := by
        rw [bot_sup_eq]; rfl
      rw [hblk, seriesPart_sup_block_right (π₂ := ⊥) (fun _ hx => Eq.symm hx), sup_bot_eq]
    exact hforb ω_all (hpart.symm ▸ hmem)
  have hforb₂ : N₂.NoForb := by
    intro ω₂ hmem
    obtain ⟨ω₁, hω₁⟩ := N₁.exists_anchor_config hconn₁
    let ω_all := Sum.elim ω₁ ω₂ ∘ eAllE.symm
    have hcomp_ω : ω_all ∘ eAllE = Sum.elim ω₁ ω₂ := by funext e; simp [ω_all]
    have hpart : N.net.termPartition N.termMap ω_all = N₂.net.termPartition N₂.termMap ω₂ := by
      have h1 : N.net.termPartition N.termMap ω_all =
          (N.net.comp eAllE).termPartition N.termMap (Sum.elim ω₁ ω₂) := by
        rw [Network.termPartition, Network.termPartition, ← hcomp_ω, N.net.conn_comp]
      rw [h1, hpart_series ω₁ ω₂, hω₁]
      have hblk :
          serialAnchorBlock I = ⊥ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I)) := by
        rw [bot_sup_eq]; rfl
      rw [hblk, seriesPart_sup_block_left (π₁ := ⊥) (fun _ hx => Eq.symm hx), bot_sup_eq]
    exact hforb ω_all (hpart.symm ▸ hmem)
  exact ⟨N₁, N₂, hlt₁, hlt₂, hconn₁, hconn₂, hforb₁, hforb₂, hlaw_eq⟩

end Percolation.ZeroFace
