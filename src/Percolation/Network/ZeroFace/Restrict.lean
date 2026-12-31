/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.ZeroFace.Reduced

/-!
# Restriction and deletion of disconnected components

Restrict a network along compatible vertex and bond sets. Components away from the
anchors can be discarded without changing any terminal connection.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.ZeroFace

open SerialChain

/-- General restriction of an `ReducedNet` to a vertex subset `PV` and edge subset `PE` closed under
endpoints, given explicit equivalences `eV` and `eE` and new anchor ends `uL ≠ uR` in `PV`. -/
def ReducedNet.restrict {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {PV : Fin N.numV → Prop} {PE : Fin N.numE → Prop} {nV nE : ℕ}
    (eV : {v : Fin N.numV // PV v} ≃ Fin nV)
    (eE : {e : Fin N.numE // PE e} ≃ Fin nE)
    (hclosed : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → PV v)
    (uL uR : Fin N.numV) (huL : PV uL) (huR : PV uR) (hne : uL ≠ uR) : ReducedNet I where
  numV := nV
  numE := nE
  net :=
    { members := fun e =>
        (N.net.members (eE.symm e).val).attach.image fun y =>
          match h : y.val with
          | .inl v => .inl (eV ⟨v, hclosed _ (eE.symm e).property v (h ▸ y.property)⟩)
          | .inr i => .inr i }
  bias := fun e => N.bias (eE.symm e).val
  fullSupp := fun e => N.fullSupp (eE.symm e).val
  card_two := fun e => by
    have hinj : Function.Injective (fun (y : {x // x ∈ N.net.members (eE.symm e).val}) =>
        match h : y.val with
        | .inl v => (Sum.inl (eV ⟨v, hclosed _ (eE.symm e).property v (h ▸ y.property)⟩) :
            Fin nV ⊕ I)
        | .inr i => .inr i) := by
      rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ h
      · simp only [Sum.inl.injEq] at h
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (eV.injective h)))
      · simp at h
      · simp at h
      · simp only [Sum.inr.injEq] at h; exact Subtype.ext (congrArg Sum.inr h)
    change ((N.net.members (eE.symm e).val).attach.image _).card = 2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact N.card_two (eE.symm e).val
  no_probe_probe := fun e i j hi hj => by
    obtain ⟨⟨a, ha⟩, _, hia⟩ := Finset.mem_image.1 hi
    obtain ⟨⟨b, hb⟩, _, hjb⟩ := Finset.mem_image.1 hj
    rcases a with v | i'
    · simp at hia
    · rcases b with w | j'
      · simp at hjb
      · simp only [Sum.inr.injEq] at hia hjb
        exact N.no_probe_probe (eE.symm e).val i j (hia ▸ ha) (hjb ▸ hb)
  left := eV ⟨uL, huL⟩
  right := eV ⟨uR, huR⟩
  ne_ends := fun h => hne (congrArg Subtype.val (eV.injective h))

/-- Internal incidence after restriction. -/
theorem ReducedNet.restrict_mem_inl_iff {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {PV : Fin N.numV → Prop} {PE : Fin N.numE → Prop} {nV nE : ℕ}
    (eV : {v : Fin N.numV // PV v} ≃ Fin nV)
    (eE : {e : Fin N.numE // PE e} ≃ Fin nE)
    (hclosed : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → PV v)
    (uL uR : Fin N.numV) (huL : PV uL) (huR : PV uR) (hne : uL ≠ uR)
    (e : Fin nE) (v : Fin nV) :
    Sum.inl v ∈ (N.restrict eV eE hclosed uL uR huL huR hne).net.members e ↔
      Sum.inl (eV.symm v).val ∈ N.net.members (eE.symm e).val := by
  change Sum.inl v ∈ ((N.net.members (eE.symm e).val).attach.image fun y =>
    match h : y.val with
    | .inl v => (Sum.inl (eV ⟨v, hclosed _ (eE.symm e).property v (h ▸ y.property)⟩) : Fin nV ⊕ I)
    | .inr i => .inr i) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a | i, ha⟩, _, h⟩
    · simp only [Sum.inl.injEq] at h
      have hv : (eV.symm v).val = a := by
        rw [← h, eV.symm_apply_apply]
      rwa [hv]
    · simp at h
  · intro h
    refine ⟨⟨.inl (eV.symm v).val, h⟩, Finset.mem_attach _ _, ?_⟩
    simp

/-- Probe incidence after restriction. -/
theorem ReducedNet.restrict_mem_inr_iff {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {PV : Fin N.numV → Prop} {PE : Fin N.numE → Prop} {nV nE : ℕ}
    (eV : {v : Fin N.numV // PV v} ≃ Fin nV)
    (eE : {e : Fin N.numE // PE e} ≃ Fin nE)
    (hclosed : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → PV v)
    (uL uR : Fin N.numV) (huL : PV uL) (huR : PV uR) (hne : uL ≠ uR)
    (e : Fin nE) (i : I) :
    Sum.inr i ∈ (N.restrict eV eE hclosed uL uR huL huR hne).net.members e ↔
      Sum.inr i ∈ N.net.members (eE.symm e).val := by
  change Sum.inr i ∈ ((N.net.members (eE.symm e).val).attach.image fun y =>
    match h : y.val with
    | .inl v => (Sum.inl (eV ⟨v, hclosed _ (eE.symm e).property v (h ▸ y.property)⟩) : Fin nV ⊕ I)
    | .inr i => .inr i) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a | j, ha⟩, _, h⟩
    · simp at h
    · simp only [Sum.inr.injEq] at h; exact h ▸ ha
  · intro h
    exact ⟨⟨.inr i, h⟩, Finset.mem_attach _ _, rfl⟩

/-- Embedding the restricted vertices recovers the selected edge family. -/
theorem ReducedNet.restrict_map_eq {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {PV : Fin N.numV → Prop} {PE : Fin N.numE → Prop} {nV nE : ℕ}
    (eV : {v : Fin N.numV // PV v} ≃ Fin nV)
    (eE : {e : Fin N.numE // PE e} ≃ Fin nE)
    (hclosed : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → PV v)
    (uL uR : Fin N.numV) (huL : PV uL) (huR : PV uR) (hne : uL ≠ uR) :
    (N.restrict eV eE hclosed uL uR huL huR hne).net.map
        (Sum.map (fun v => (eV.symm v).val) id) =
      N.net.comp (fun e : Fin nE => (eE.symm e).val) := by
  refine Network.ext (funext fun (e : Fin nE) => Finset.ext fun x => ?_)
  change x ∈ ((N.restrict eV eE hclosed uL uR huL huR hne).net.members e).image
      (Sum.map (fun v => (eV.symm v).val) id) ↔ x ∈ N.net.members (eE.symm e).val
  constructor
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨v | i, hv, rfl⟩
    · exact (N.restrict_mem_inl_iff eV eE hclosed uL uR huL huR hne e v).1 hv
    · exact (N.restrict_mem_inr_iff eV eE hclosed uL uR huL huR hne e i).1 hv
  · intro hx
    refine Finset.mem_image.2 ?_
    rcases x with v | i
    · refine ⟨.inl (eV ⟨v, hclosed _ (eE.symm e).property v hx⟩), ?_, by simp⟩
      exact (N.restrict_mem_inl_iff eV eE hclosed uL uR huL huR hne e _).2 (by simpa using hx)
    · exact ⟨.inr i, (N.restrict_mem_inr_iff eV eE hclosed uL uR huL huR hne e i).2 hx, rfl⟩

private theorem ReducedNet.drop_disconnected_part_keep {I : Type*} (N : ReducedNet I)
    (hreach : N.graph.Reachable N.left N.right) (hforb : N.NoForb) {nE : ℕ}
    (eE : {e : Fin N.numE // ∀ v, Sum.inl v ∈ N.net.members e →
      N.graph.Reachable N.left v} ≃ Fin nE)
    (ω : Fin N.numE → Bool) :
    N.net.termPartition N.termMap ω =
      (N.net.comp fun e : Fin nE => (eE.symm e).val).termPartition N.termMap
        (fun e => ω (eE.symm e).val) := by
  classical
  let K : Fin N.numV → Prop := fun x => N.graph.Reachable N.left x
  let PE : Fin N.numE → Prop := fun e => ∀ v, Sum.inl v ∈ N.net.members e → K v
  obtain ⟨lP, _, hPch, hPlast⟩ :=
    exists_nodup_isChain_of_reflTransGen
      ((N.graph.reachable_iff_reflTransGen N.left N.right).1 hreach)
  have hP_in_K : ∀ v ∈ N.left :: lP, K v := by
    intro v hv
    have haux : ∀ (u : Fin N.numV) (l : List (Fin N.numV)), (u :: l).IsChain N.graph.Adj →
        N.graph.Reachable N.left u → v ∈ u :: l → N.graph.Reachable N.left v := by
      intro u l hc hu hv'
      induction l generalizing u with
      | nil => exact (List.mem_singleton.1 hv') ▸ hu
      | cons u' t ih =>
        rcases List.mem_cons.1 hv' with rfl | hv''
        · exact hu
        · obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
          exact ih u' hc' (hu.trans hadj.reachable) hv''
    exact haux N.left lP hPch .rfl hv
  let ω' : Fin N.numE → Bool := fun e => if PE e then ω e else false
  have hle1 : (N.net.comp (fun e : Fin nE => (eE.symm e).val)).conn
      (fun e => ω (eE.symm e).val) = N.net.conn ω' := by
    refine le_antisymm
      (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
        have hpe : PE (eE.symm e).val := (eE.symm e).property
        exact .rel _ _ ⟨(eE.symm e).val, by simp [ω', hpe, he], ha, hb⟩)
      (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
    by_cases hPE : PE e
    · refine .rel _ _ ⟨eE ⟨e, hPE⟩, ?_, ?_, ?_⟩
      · simpa [ω', hPE] using he
      · change a ∈ N.net.members (eE.symm (eE ⟨e, hPE⟩)).val
        rw [eE.symm_apply_apply]; exact ha
      · change b ∈ N.net.members (eE.symm (eE ⟨e, hPE⟩)).val
        rw [eE.symm_apply_apply]; exact hb
    · simp [ω', hPE] at he
  have hcomp_le : N.net.conn ω' ≤ N.net.conn ω := N.net.conn_mono fun e => by
    simp only [ω']; split_ifs <;> simp
  let compSet (v : Fin N.numV) : Finset (Fin N.numV) :=
    Finset.univ.filter fun w => N.graph.Reachable v w
  have hcomp_ne (v : Fin N.numV) : (compSet v).Nonempty :=
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, .rfl⟩⟩
  have hcomp_eq {v w : Fin N.numV} (h : N.graph.Reachable v w) : compSet v = compSet w := by
    ext z; simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hvz => h.symm.trans hvz, fun hwz => h.trans hwz⟩
  let φ : Fin N.numV ⊕ I → Fin N.numV ⊕ I
    | .inr i => .inr i
    | .inl v =>
      if K v then .inl v
      else if h : ∃ w, N.graph.Reachable v w ∧ ∃ i, N.HasColour w i then
        .inr h.choose_spec.2.choose
      else .inl ((compSet v).min' (hcomp_ne v))
  have havoid : ∀ {a b : Fin N.numV}, ¬K a → N.graph.Reachable a b →
      Relation.ReflTransGen
        (fun x y => N.graph.Adj x y ∧ x ∉ N.left :: lP ∧ y ∉ N.left :: lP) a b := by
    intro a b hna hab
    have hrt := (N.graph.reachable_iff_reflTransGen a b).1 hab
    clear hab
    induction hrt with
    | refl => exact .refl
    | @tail c d hac hcd ih =>
      have hnc : ¬K c := fun hc =>
        hna (hc.trans ((N.graph.reachable_iff_reflTransGen a c).2 hac).symm)
      have hnd : ¬K d := fun hd => hnc (hd.trans hcd.symm.reachable)
      exact ih.tail ⟨hcd, fun h => hnc (hP_in_K c h), fun h => hnd (hP_in_K d h)⟩
  have hφ_eq_of_reach : ∀ {v w : Fin N.numV}, ¬K v → N.graph.Reachable v w →
      φ (.inl v) = φ (.inl w) := by
    intro v w hnv hvw
    have hnw : ¬K w := fun h => hnv (h.trans hvw.symm)
    have hex_iff : (∃ z, N.graph.Reachable v z ∧ ∃ i, N.HasColour z i) ↔
        (∃ z, N.graph.Reachable w z ∧ ∃ i, N.HasColour z i) :=
      ⟨fun ⟨z, hz, hi⟩ => ⟨z, hvw.symm.trans hz, hi⟩,
       fun ⟨z, hz, hi⟩ => ⟨z, hvw.trans hz, hi⟩⟩
    simp only [φ, hnv, hnw, ↓reduceIte]
    by_cases hex : ∃ z, N.graph.Reachable v z ∧ ∃ i, N.HasColour z i
    · have hex' : ∃ z, N.graph.Reachable w z ∧ ∃ i, N.HasColour z i := hex_iff.1 hex
      simp only [hex, hex', ↓reduceDIte, Sum.inr.injEq]
      have hreach12 : N.graph.Reachable hex.choose hex'.choose :=
        hex.choose_spec.1.symm.trans (hvw.trans hex'.choose_spec.1)
      have hnc1 : ¬K hex.choose := fun h => hnv (h.trans hex.choose_spec.1.symm)
      have hnc2 : ¬K hex'.choose := fun h => hnw (h.trans hex'.choose_spec.1.symm)
      exact N.colour_unique_off_path hforb hPch hPlast
        (fun h => hnc1 (hP_in_K _ h)) (fun h => hnc2 (hP_in_K _ h))
        (havoid hnc1 hreach12) hex.choose_spec.2.choose_spec hex'.choose_spec.2.choose_spec
    · have hex' : ¬∃ z, N.graph.Reachable w z ∧ ∃ i, N.HasColour z i := mt hex_iff.2 hex
      simp only [hex, hex', ↓reduceDIte, Sum.inl.injEq]
      congr 1; exact hcomp_eq hvw
  have hφ_probe : ∀ {v : Fin N.numV} {i : I}, ¬K v → N.HasColour v i → φ (.inl v) = .inr i := by
    intro v i hnv hvi
    have hex : ∃ z, N.graph.Reachable v z ∧ ∃ j, N.HasColour z j := ⟨v, .rfl, i, hvi⟩
    simp only [φ, hnv, ↓reduceIte, hex, ↓reduceDIte, Sum.inr.injEq]
    have hnc : ¬K hex.choose := fun h => hnv (h.trans hex.choose_spec.1.symm)
    exact N.colour_unique_off_path hforb hPch hPlast
      (fun h => hnc (hP_in_K _ h)) (fun h => hnv (hP_in_K _ h))
      (havoid hnc hex.choose_spec.1.symm) hex.choose_spec.2.choose_spec hvi
  have hle2 : N.net.conn ω ≤ (N.net.conn ω').comap φ := by
    refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
    by_cases hPE : PE e
    · have hφa : φ a = a := by
        rcases a with v | i
        · simp [φ, hPE v ha]
        · rfl
      have hφb : φ b = b := by
        rcases b with v | i
        · simp [φ, hPE v hb]
        · rfl
      rw [Setoid.comap_rel, hφa, hφb]
      exact .rel _ _ ⟨e, by simp [ω', hPE, he], ha, hb⟩
    · suffices hφeq : φ a = φ b by rw [Setoid.comap_rel, hφeq]
      rcases N.edge_cases e with ⟨x, y, hxy, heq⟩ | ⟨x, i, heq⟩
      · have hnx : ¬K x := by
          intro hKx; apply hPE; intro v hv
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv | hv
          · exact (Sum.inl.inj hv) ▸ hKx
          · exact (Sum.inl.inj hv) ▸ hKx.trans (SimpleGraph.Adj.reachable ⟨hxy, e,
              heq ▸ Finset.mem_insert_self _ _,
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        have hreach_xy : N.graph.Reachable x y := SimpleGraph.Adj.reachable
          ⟨hxy, e, heq ▸ Finset.mem_insert_self _ _,
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hφ_eq_of_reach hnx hreach_xy
        · exact (hφ_eq_of_reach hnx hreach_xy).symm
        · rfl
      · have hnx : ¬K x := by
          intro hKx; apply hPE; intro v hv
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv | hv
          · exact (Sum.inl.inj hv) ▸ hKx
          · simp at hv
        have hcol : N.HasColour x i :=
          ⟨e, heq ▸ Finset.mem_insert_self _ _,
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hφ_probe hnx hcol
        · exact (hφ_probe hnx hcol).symm
        · rfl
  have hφ_term : φ ∘ N.termMap = N.termMap := by
    funext s; rcases s with (false | true) | i
    · simp [φ, ReducedNet.termMap, K]
    · simp [φ, ReducedNet.termMap, K, hreach]
    · rfl
  rw [Network.termPartition, Network.termPartition, hle1]
  refine le_antisymm ?_ (Setoid.comap_monotone N.termMap hcomp_le)
  calc (N.net.conn ω).comap N.termMap
      ≤ ((N.net.conn ω').comap φ).comap N.termMap := Setoid.comap_monotone N.termMap hle2
    _ = (N.net.conn ω').comap (φ ∘ N.termMap) := (Setoid.comap_comp _ _ _).symm
    _ = (N.net.conn ω').comap N.termMap := by rw [hφ_term]

/-- drop components of `N.graph` not containing `N.left`. Every dropped component has at
most one probe colour, so `termPartition` is preserved pointwise and `N'.graph` is connected. -/
theorem ReducedNet.drop_disconnected {I : Type*} (N : ReducedNet I)
    (hreach : N.graph.Reachable N.left N.right) (hforb : N.NoForb) :
    ∃ N' : ReducedNet I, N'.law = N.law ∧ N'.graph.Connected ∧ N'.NoForb := by
  classical
  let K : Fin N.numV → Prop := fun x => N.graph.Reachable N.left x
  let PE : Fin N.numE → Prop := fun e => ∀ v, Sum.inl v ∈ N.net.members e → K v
  have hclosed : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → K v := fun _ h => h
  let eV : {v : Fin N.numV // K v} ≃ Fin (Fintype.card {v : Fin N.numV // K v}) :=
    Fintype.equivFin _
  let eE : {e : Fin N.numE // PE e} ≃ Fin (Fintype.card {e : Fin N.numE // PE e}) :=
    Fintype.equivFin _
  let N' := N.restrict eV eE hclosed N.left N.right .rfl hreach N.ne_ends
  let embV : Fin N'.numV ⊕ I → Fin N.numV ⊕ I := Sum.map (fun v => (eV.symm v).val) id
  have hembV_inj : embV.Injective :=
    Sum.map_injective.2 ⟨Subtype.val_injective.comp eV.symm.injective, Function.injective_id⟩
  have hmap_net : N'.net.map embV = N.net.comp (fun e : Fin N'.numE => (eE.symm e).val) :=
    N.restrict_map_eq eV eE hclosed N.left N.right .rfl hreach N.ne_ends
  have hterm_emb : embV ∘ N'.termMap = N.termMap := by
    funext s; rcases s with (false | true) | i <;>
      simp [embV, ReducedNet.termMap, N', ReducedNet.restrict]
  have hpart_keep := N.drop_disconnected_part_keep hreach hforb eE
  have hlaw' : N'.law = N.law := by
    rw [ReducedNet.law, ReducedNet.law, ← N'.net.termLaw_map hembV_inj N'.termMap N'.bias, hmap_net,
      hterm_emb]
    funext π
    rw [Network.termLaw_apply, Network.termLaw_apply]
    let κ : Fin N'.numE ↪ Fin N.numE :=
      ⟨fun e => (eE.symm e).val, Subtype.val_injective.comp eE.symm.injective⟩
    have hbias : N.bias ∘ κ = N'.bias := rfl
    rw [← hbias, ← bernProb_comp_embedding κ N.bias]
    congr 1; ext ω
    exact iff_of_eq (congrArg (· = π) (hpart_keep ω).symm)
  have hconn' : N'.graph.Connected := by
    have : Nonempty (Fin N'.numV) := ⟨N'.left⟩
    refine ⟨fun a b => ?_⟩
    suffices hL : ∀ x : Fin N'.numV, N'.graph.Reachable N'.left x from
      (hL a).symm.trans (hL b)
    intro x
    have hxK : N.graph.Reachable N.left (eV.symm x).val := (eV.symm x).property
    obtain ⟨m, _, hmch, hmlast⟩ :=
      exists_nodup_isChain_of_reflTransGen ((N.graph.reachable_iff_reflTransGen _ _).1 hxK)
    rw [N'.graph.reachable_iff_reflTransGen]
    have haux : ∀ (u : Fin N.numV) (hu : K u) (l : List (Fin N.numV)),
        (u :: l).IsChain N.graph.Adj → (eV.symm x).val ∈ (u :: l).getLast? →
        Relation.ReflTransGen N'.graph.Adj (eV ⟨u, hu⟩) x := by
      intro u hu l hc hlast
      induction l generalizing u with
      | nil =>
        have heq : u = (eV.symm x).val := Option.some.inj hlast
        have hsub : (⟨u, hu⟩ : {v // K v}) = eV.symm x := Subtype.ext heq
        have hx' : eV ⟨u, hu⟩ = x := by rw [hsub]; exact eV.apply_symm_apply x
        rw [hx']
      | cons u' t ih =>
        obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
        rw [List.getLast?_cons_cons] at hlast
        have hu' : K u' := hu.trans hadj.reachable
        obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
        have hPE : PE e := by
          intro v hv
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv | hv
          · exact (Sum.inl.inj hv) ▸ hu
          · exact (Sum.inl.inj hv) ▸ hu'
        have hadj' : N'.graph.Adj (eV ⟨u, hu⟩) (eV ⟨u', hu'⟩) := by
          refine ⟨fun h => hadj.ne (congrArg Subtype.val (eV.injective h)), eE ⟨e, hPE⟩, ?_, ?_⟩
          · exact (N.restrict_mem_inl_iff eV eE hclosed N.left N.right .rfl hreach N.ne_ends _ _).2
              (by simp [heq])
          · exact (N.restrict_mem_inl_iff eV eE hclosed N.left N.right .rfl hreach N.ne_ends _ _).2
              (by simp [heq])
        exact Relation.ReflTransGen.head hadj' (ih u' hu' hc' hlast)
    exact haux N.left .rfl m hmch hmlast
  have hforb' : N'.NoForb := by
    intro ω' hmem
    let ω : Fin N.numE → Bool := fun e =>
      if h : PE e then ω' (eE ⟨e, h⟩) else false
    have hω_comp : (fun e : Fin N'.numE => ω (eE.symm e).val) = ω' := by
      funext e
      simp only [ω, (eE.symm e).property, ↓reduceDIte]
      exact congrArg ω' (eE.apply_symm_apply e)
    have hpart : N'.net.termPartition N'.termMap ω' = N.net.termPartition N.termMap ω := by
      rw [hpart_keep ω]
      change _ = (N.net.comp fun e : Fin N'.numE => (eE.symm e).val).termPartition N.termMap
        (fun e => ω (eE.symm e).val)
      rw [hω_comp, ← hterm_emb, Network.termPartition, Network.termPartition,
        ← hmap_net, Network.conn_map, Setoid.comap_comp, Setoid.comap_map_eq _ _ hembV_inj]
    exact hforb ω (hpart ▸ hmem)
  exact ⟨N', hlaw', hconn', hforb'⟩

end Percolation.ZeroFace
