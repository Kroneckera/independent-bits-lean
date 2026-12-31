/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Stage
public import Percolation.Law.Algebra
public import Mathlib.Data.Fin.Rev

/-!
# Independence and orientation of a serial chain

The stage coordinates form independent blocks. Reversing the chain acts on the terminal
law by the transposition of the anchors. Intact runs connect their junctions.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {I : Type*} [DecidableEq I]

namespace SerialStage

/-- Exchange the two ends, fixing the probes and private vertices. -/
def reverse (S : SerialStage I) : SerialStage I where
  numHidden := S.numHidden
  numEdges := S.numEdges
  net := S.net.map (Sum.map Bool.not id)
  bias := S.bias
  isBond := Network.isBond_map S.isBond _
  isBias := S.isBias

variable (S : SerialStage I)

/-- A preimage of a probe or hidden vertex under the end exchange is the same vertex. -/
private theorem eq_of_map_not_eq_inr {β : Type*} {a : Bool ⊕ β} {x : β}
    (h : Sum.map Bool.not id a = Sum.inr x) : a = Sum.inr x := by
  cases a with
  | inl b => cases h
  | inr y => exact h

/-- Membership of a probe or hidden vertex in a reversed hyperedge comes from the original one. -/
private theorem mem_of_mem_reverse {e : Fin S.numEdges} {x : I ⊕ Fin S.numHidden}
    (hm : Sum.inr x ∈ S.reverse.net.members e) : Sum.inr x ∈ S.net.members e := by
  obtain ⟨a, ha, hsa⟩ := Finset.mem_image.1 hm
  rw [eq_of_map_not_eq_inr hsa] at ha
  exact ha

/-- Relabelling exchanges the two ends in each connection. -/
theorem reverse_conn (ω : Fin S.numEdges → Bool) (x y : Bool ⊕ I ⊕ Fin S.numHidden) :
    S.reverse.net.conn ω (Sum.map Bool.not id x) (Sum.map Bool.not id y) ↔ S.net.conn ω x y :=
  Setoid.ext_iff.1 (S.net.comap_conn_map (Sum.map_injective.2
    ⟨Function.Involutive.injective Bool.not_not, Function.injective_id⟩) ω) x y

/-- A break does not depend on the choice of orientation. -/
@[simp] theorem reverse_breakEvent : S.reverse.breakEvent = S.breakEvent := by
  ext ω
  change ¬S.reverse.net.conn ω (.inl false) (.inl true) ↔ ¬S.net.conn ω (.inl false) (.inl true)
  exact not_congr ((S.reverse_conn ω (.inl true) (.inl false)).trans
    ⟨(S.net.conn ω).symm', (S.net.conn ω).symm'⟩)

/-- A hit on the reversed stage is a hit on the opposite side. -/
@[simp] theorem reverse_hitEvent (b : Bool) (i : I) :
    S.reverse.hitEvent b i = S.hitEvent (!b) i := by
  ext ω
  cases b
  · exact S.reverse_conn ω (.inr (.inl i)) (.inl true)
  · exact S.reverse_conn ω (.inr (.inl i)) (.inl false)

/-- The unoriented hit predicate is unchanged by reversal. -/
@[simp] theorem reverse_hitsEnd (i : I) (ω : Fin S.numEdges → Bool) :
    S.reverse.hitsEnd i ω ↔ S.hitsEnd i ω := by
  simp only [hitsEnd, reverse_hitEvent, Bool.not_false, Bool.not_true]; exact or_comm

/-- Reversal does not change a free pair. -/
@[simp] theorem reverse_isFreePair (i j : I) (ω : Fin S.numEdges → Bool) :
    S.reverse.isFreePair i j ω ↔ S.isFreePair i j ω := by
  simp only [isFreePair, reverse_hitsEnd]
  exact and_congr Iff.rfl (and_congr (S.reverse_conn ω (.inr (.inl i)) (.inr (.inl j))) Iff.rfl)

/-- Parallel pieces remain parallel after exchanging the ends. -/
theorem IsParallel.reverse (h : S.IsParallel) : S.reverse.IsParallel := by
  obtain ⟨eOwner, vOwner, h1, h2⟩ := h
  exact ⟨eOwner, vOwner, fun e i hm => h1 e i (S.mem_of_mem_reverse hm),
    fun e v hm => h2 e v (S.mem_of_mem_reverse hm)⟩

/-- Exchanging the ends does not change which probes have incident bonds. -/
theorem IsExceptional.reverse (h : S.IsExceptional) : S.reverse.IsExceptional := by
  obtain ⟨i₀, j₀, hne, h⟩ := h
  exact ⟨i₀, j₀, hne, fun k hk₁ hk₂ e hm => h k hk₁ hk₂ e (S.mem_of_mem_reverse hm)⟩

/-- The intact no-hit event is invariant under reversal. -/
@[simp] theorem reverse_intactNoHits (ω : Fin S.numEdges → Bool) :
    S.reverse.intactNoHits ω ↔ S.intactNoHits ω := by
  unfold intactNoHits
  rw [reverse_breakEvent]
  exact and_congr Iff.rfl (forall_congr' fun i => not_congr (S.reverse_hitsEnd i ω))

/-- Reversal preserves the probability of a break. -/
@[simp] theorem reverse_breakProb : S.reverse.breakProb = S.breakProb := by
  rw [breakProb, reverse_breakEvent]; rfl

/-- The reference weight is independent of orientation. -/
@[simp] theorem reverse_breakNoHitsProb : S.reverse.breakNoHitsProb = S.breakNoHitsProb := by
  unfold breakNoHitsProb
  apply congrArg (bernProb S.bias)
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, reverse_breakEvent]
  exact and_congr Iff.rfl (forall_congr' fun i => not_congr (S.reverse_hitsEnd i ω))

/-- Reversal preserves the probability of a hit on either side. -/
@[simp] theorem reverse_hitProb (i : I) : S.reverse.hitProb i = S.hitProb i := by
  exact congrArg (bernProb S.bias) (Set.ext fun ω => S.reverse_hitsEnd i ω)

/-- Reversal preserves miss probabilities. -/
@[simp] theorem reverse_missProb (i : I) : S.reverse.missProb i = S.missProb i := by
  rw [missProb, reverse_hitProb]; rfl

end SerialStage

namespace SerialChain

variable [Fintype I] (C : SerialChain I)

/-- Reverse the order of the stages and the orientation within each stage. -/
def reverse : SerialChain I where
  len := C.len
  len_pos := C.len_pos
  stages z := (C.stages z.rev).reverse
  stage_kind z := (C.stage_kind z.rev).imp (SerialStage.IsParallel.reverse _)
    (SerialStage.IsExceptional.reverse _)
  no_freePair_of_intact z ω i j := by
    rw [SerialStage.reverse_breakEvent]
    exact fun h hp => C.no_freePair_of_intact z.rev ω i j h
      (((C.stages z.rev).reverse_isFreePair i j ω).mp hp)
  intactNoHits_pos z := by
    have he : {ω | (C.stages z.rev).reverse.intactNoHits ω} =
        {ω | (C.stages z.rev).intactNoHits ω} :=
      Set.ext fun ω => (C.stages z.rev).reverse_intactNoHits ω
    change 0 < bernProb (C.stages z.rev).bias {ω | (C.stages z.rev).reverse.intactNoHits ω}
    exact (C.intactNoHits_pos z.rev).trans_eq (congrArg (bernProb (C.stages z.rev).bias) he.symm)
  breakNoHits_pos z := by
    simp only [SerialStage.reverse_breakProb, SerialStage.reverse_breakNoHitsProb]
    exact C.breakNoHits_pos z.rev

/-- Reversal preserves the number of stages. -/
@[simp] theorem reverse_len : C.reverse.len = C.len := rfl

/-- Stage `z` in the reversed chain is the reversal of stage `z.rev`. -/
theorem reverse_stages (z : Fin C.len) : C.reverse.stages z = (C.stages z.rev).reverse := rfl

/-- Reverse a stage index without changing the local edge index. -/
def reverseEdge : C.reverse.Edge ≃ C.Edge :=
  Equiv.sigmaCongrLeft (β := fun z => Fin (C.stages z).numEdges) Fin.revPerm

/-- Reverse the junctions, leave probes fixed, and reverse hidden-vertex owners. -/
def reverseVert : C.reverse.Vert ≃ C.Vert :=
  Equiv.sumCongr Fin.revPerm (Equiv.sumCongr (Equiv.refl I)
    (Equiv.sigmaCongrLeft (β := fun z => Fin (C.stages z).numHidden) Fin.revPerm))

private theorem reverse_embed (z : Fin C.len) :
    C.reverseVert ∘ C.reverse.embedVert z ∘ Sum.map Bool.not id = C.embedVert z.rev := by
  funext x
  rcases x with (false | true) | i | v
  · change Sum.inl z.succ.rev = (Sum.inl z.rev.castSucc : C.Vert)
    congr 1; ext; simp [Fin.rev]
  · change Sum.inl z.castSucc.rev = (Sum.inl z.rev.succ : C.Vert)
    congr 1; ext; simp [Fin.rev]; omega
  · rfl
  · rfl

private theorem reverse_network :
    C.reverse.toNetwork.map C.reverseVert = C.toNetwork.comp C.reverseEdge := by
  ext : 1
  suffices h : ∀ (z : Fin C.len) (e : Fin (C.stages z.rev).numEdges),
      (C.reverse.toNetwork.map C.reverseVert).members ⟨z, e⟩ =
        (C.toNetwork.comp C.reverseEdge).members ⟨z, e⟩ from funext fun x => h x.1 x.2
  intro z e
  change ((((C.stages z.rev).net.members e).image (Sum.map Bool.not id)).image
    (C.reverse.embedVert z)).image C.reverseVert =
      ((C.stages z.rev).net.members e).image (C.embedVert z.rev)
  erw [Finset.image_image, Finset.image_image]
  exact congrArg (fun f => Finset.image f ((C.stages z.rev).net.members e)) (C.reverse_embed z)

/-- The terminal law of the reversed chain exchanges precisely the two anchors. -/
theorem chainLaw_reverse : C.reverse.chainLaw = lawMap (Sum.map Bool.not id) C.chainLaw := by
  let e : Equiv.Perm (Bool ⊕ I) := Equiv.sumCongr
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    (Equiv.refl I)
  have hterm : C.reverseVert ∘ C.reverse.termMap = C.termMap ∘ Sum.map Bool.not id := by
    funext x
    rcases x with (false | true) | i
    · change (Sum.inl (0 : Fin (C.len + 1)).rev : C.Vert) = .inl (Fin.last C.len)
      rw [Fin.rev_zero]
    · change (Sum.inl (Fin.last C.len).rev : C.Vert) = .inl 0
      rw [Fin.rev_last]
    · rfl
  have hswap : lawMap (Sum.map Bool.not id) C.chainLaw = lawComap e C.chainLaw := by
    change lawMap e.symm C.chainLaw = _
    calc lawMap e.symm C.chainLaw = lawComap e (lawComap e.symm (lawMap e.symm C.chainLaw)) :=
           (lawComap_lawComap_symm e _).symm
      _ = _ := by rw [lawComap_lawMap e.symm.injective]
  rw [hswap, chainLaw, chainLaw, Network.lawComap_termLaw,
    ← C.reverse.toNetwork.termLaw_map C.reverseVert.injective, hterm, C.reverse_network]
  exact C.toNetwork.termLaw_comp C.reverseEdge (C.termMap ∘ e) C.toBias

/-- Events on separate stages are independent. -/
theorem bernProb_forall_stage (C : SerialChain I)
    (P : ∀ z : Fin C.len, (Fin (C.stages z).numEdges → Bool) → Prop) :
    bernProb C.toBias {ω | ∀ z : Fin C.len, P z (fun e => ω ⟨z, e⟩)} =
      ∏ z : Fin C.len, bernProb (C.stages z).bias {ω' | P z ω'} := by
  classical
  rw [bernProb_def]
  have hind : ({ω : C.Edge → Bool | ∀ z : Fin C.len, P z (fun e => ω ⟨z, e⟩)}).indicator
      (1 : (C.Edge → Bool) → ℝ) =
      fun ω => ∏ z : Fin C.len,
        ({ω' | P z ω'} : Set (Fin (C.stages z).numEdges → Bool)).indicator
          (1 : (Fin (C.stages z).numEdges → Bool) → ℝ) (fun e => ω ⟨z, e⟩) := by
    funext ω
    by_cases h : ∀ z : Fin C.len, P z (fun e => ω ⟨z, e⟩)
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      exact (Finset.prod_eq_one fun z _ => by rw [Set.indicator_of_mem (h z), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem h]
      push Not at h
      obtain ⟨z, hz⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ z)
        (Set.indicator_of_notMem (show (fun e => ω ⟨z, e⟩) ∉ {ω' | P z ω'} from hz) _)).symm
  rw [hind, bernExp_prod_sigma]
  rfl

/-- Product rule for a selected subset of stages. -/
theorem bernProb_forall_stage_subset (C : SerialChain I) (S : Finset (Fin C.len))
    (P : ∀ z : Fin C.len, (Fin (C.stages z).numEdges → Bool) → Prop) :
    bernProb C.toBias {ω | ∀ z ∈ S, P z (fun e => ω ⟨z, e⟩)} =
      ∏ z ∈ S, bernProb (C.stages z).bias {ω' | P z ω'} := by
  classical
  let P' : ∀ z : Fin C.len, (Fin (C.stages z).numEdges → Bool) → Prop :=
    fun z ω' => z ∈ S → P z ω'
  have hset : {ω : C.Edge → Bool | ∀ z ∈ S, P z (fun e => ω ⟨z, e⟩)} =
      {ω | ∀ z : Fin C.len, P' z (fun e => ω ⟨z, e⟩)} := rfl
  rw [hset, bernProb_forall_stage]
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun z hz => ?_
    congr 1; ext ω'; simp [P', hz]
  · intro z _ hz
    have hu : {ω' | P' z ω'} = Set.univ := Set.eq_univ_of_forall fun _ h => absurd h hz
    rw [hu, bernProb_univ]

/-- Projection to one stage has its prescribed bias law. -/
theorem bernProb_stage (C : SerialChain I) (z₀ : Fin C.len)
    (P : (Fin (C.stages z₀).numEdges → Bool) → Prop) :
    bernProb C.toBias {ω | P (fun e => ω ⟨z₀, e⟩)} = bernProb (C.stages z₀).bias {ω' | P ω'} := by
  classical
  let F : ∀ z : Fin C.len, (Fin (C.stages z).numEdges → Bool) → Prop :=
    fun z ω' => ∀ h : z = z₀, P (h ▸ ω')
  have hset : {ω : C.Edge → Bool | P (fun e => ω ⟨z₀, e⟩)} =
      {ω | ∀ z ∈ ({z₀} : Finset (Fin C.len)), F z (fun e => ω ⟨z, e⟩)} := by
    ext ω; simp [F]
  rw [hset, bernProb_forall_stage_subset, Finset.prod_singleton]
  congr 1; ext ω'; simp [F]

/-- The joint law on two distinct stages is a product. -/
theorem bernProb_two_stages (C : SerialChain I) {z₁ z₂ : Fin C.len} (hne : z₁ ≠ z₂)
    (P₁ : (Fin (C.stages z₁).numEdges → Bool) → Prop)
    (P₂ : (Fin (C.stages z₂).numEdges → Bool) → Prop) :
    bernProb C.toBias
      {ω | P₁ (fun e => ω ⟨z₁, e⟩) ∧ P₂ (fun e => ω ⟨z₂, e⟩)} =
      bernProb (C.stages z₁).bias {ω' | P₁ ω'} * bernProb (C.stages z₂).bias {ω' | P₂ ω'} := by
  classical
  let F : ∀ z : Fin C.len, (Fin (C.stages z).numEdges → Bool) → Prop :=
    fun z ω' => (∀ h : z = z₁, P₁ (h ▸ ω')) ∧ (∀ h : z = z₂, P₂ (h ▸ ω'))
  have hset : {ω : C.Edge → Bool | P₁ (fun e => ω ⟨z₁, e⟩) ∧ P₂ (fun e => ω ⟨z₂, e⟩)} =
      {ω | ∀ z ∈ ({z₁, z₂} : Finset (Fin C.len)), F z (fun e => ω ⟨z, e⟩)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, F]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun _ => h1, fun h => absurd h hne⟩, ⟨fun h => absurd h.symm hne, fun _ => h2⟩⟩
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
      exact ⟨h1 trivial, h2 trivial⟩
  rw [hset, bernProb_forall_stage_subset, Finset.prod_pair hne]
  congr 1
  · congr 1; ext ω'; simp [F, hne]
  · congr 1; ext ω'; simp [F, hne.symm]

/-- A connection in one stage persists in the assembled network. -/
theorem conn_embedVert (C : SerialChain I) (z : Fin C.len) (ω : C.Edge → Bool)
    {u v : Bool ⊕ I ⊕ Fin (C.stages z).numHidden}
    (h : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) u v) :
    C.toNetwork.conn ω (C.embedVert z u) (C.embedVert z v) := by
  rw [Network.conn_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, ha, hb⟩ := step
    exact ih.tail ⟨⟨z, e⟩, he, Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩

/-- Junctions separated only by intact stages are connected. -/
theorem conn_junctions_of_intact_range (C : SerialChain I) (ω : C.Edge → Bool)
    {a b : Fin (C.len + 1)} (hab : a ≤ b)
    (hint : ∀ z : Fin C.len, a.val ≤ z.val → z.val < b.val →
      (fun e => ω ⟨z, e⟩) ∉ (C.stages z).breakEvent) :
    C.toNetwork.conn ω (.inl a) (.inl b) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + k := ⟨b.val - a.val, by omega⟩
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact (C.toNetwork.conn ω).refl' _
  | succ k ih =>
    let b' : Fin (C.len + 1) := ⟨a.val + k, by omega⟩
    let z : Fin C.len := ⟨a.val + k, by omega⟩
    have hb' : C.toNetwork.conn ω (.inl a) (.inl b') :=
      ih (by change a.val ≤ b'.val; simp [b'])
        (fun z' h1 h2 => hint z' h1 (by simp [b'] at h2; omega)) rfl
    have hz : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inl false) (.inl true) := by
      have hnb := hint z (by simp [z]) (by simp [z]; omega)
      simpa [SerialStage.mem_breakEvent] using hnb
    have hstep := conn_embedVert C z ω hz
    have hleft : C.embedVert z (.inl false) = .inl b' := by
      simp [SerialChain.embedVert, b', z, Fin.castSucc]
    have hright : C.embedVert z (.inl true) = .inl b := by
      simp only [SerialChain.embedVert, Sum.inl.injEq]
      ext; simp [z]; omega
    rw [hleft, hright] at hstep
    exact (C.toNetwork.conn ω).trans' hb' hstep

/-- An anchor connection avoiding all probes requires every stage to be intact. -/
theorem noBreak_of_iso_conn_anchors (C : SerialChain I) (ω : C.Edge → Bool)
    (hiso : ∀ i : I, ¬C.toNetwork.conn ω (.inl 0) (.inr (.inl i)))
    (hconn : C.toNetwork.conn ω (.inl 0) (.inl (Fin.last C.len))) :
    ∀ z : Fin C.len, (fun e => ω ⟨z, e⟩) ∉ (C.stages z).breakEvent := by
  intro z₀ hbrk
  let W : Set C.Vert :=
    {u | match u with
      | .inl k => C.toNetwork.conn ω (.inl 0) u ∧ k.val ≤ z₀.val
      | .inr (.inl _) => False
      | .inr (.inr ⟨z, v⟩) =>
          C.toNetwork.conn ω (.inl 0) u ∧
            (z.val < z₀.val ∨
              ∃ h : z = z₀, (C.stages z₀).net.conn (fun e => ω ⟨z₀, e⟩) (.inl false)
                (.inr (.inr (h ▸ v))))}
  have hW : ∀ e, ω e = true → ∀ a ∈ C.toNetwork.members e, a ∈ W →
      ∀ b ∈ C.toNetwork.members e, b ∈ W := by
    rintro ⟨z, e⟩ he a ha haW b hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have h0a : C.toNetwork.conn ω (.inl 0) (C.embedVert z a') := by
      cases a' with
      | inl s => cases s <;> exact haW.1
      | inr p => cases p with
        | inl i => exact haW.elim
        | inr v => exact haW.1
    have h0b : C.toNetwork.conn ω (.inl 0) (C.embedVert z b') :=
      (C.toNetwork.conn ω).trans' h0a (Network.conn_of_mem_members he ha hb)
    have hlt_or : z.val < z₀.val ∨ z = z₀ := by
      cases a' with
      | inl s =>
        cases s with
        | false =>
          have hle : z.val ≤ z₀.val := haW.2
          rcases hle.lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr (Fin.ext heq)
        | true =>
          have hle : z.val + 1 ≤ z₀.val := haW.2
          exact Or.inl (by omega)
      | inr p =>
        cases p with
        | inl i => exact haW.elim
        | inr v =>
          rcases haW.2 with hlt | ⟨rfl, _⟩
          · exact Or.inl hlt
          · exact Or.inr rfl
    rcases hlt_or with hlt | rfl
    · cases b' with
      | inl s =>
        cases s with
        | false => exact ⟨h0b, by simp [Fin.castSucc]; omega⟩
        | true => exact ⟨h0b, by simp [Fin.succ]; omega⟩
      | inr p =>
        cases p with
        | inl i => exact absurd h0b (hiso i)
        | inr v => exact ⟨h0b, Or.inl hlt⟩
    · have ha_conn : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inl false) a' := by
        cases a' with
        | inl s =>
          cases s with
          | false => exact ((C.stages z).net.conn _).refl' _
          | true =>
            have hle : z.val + 1 ≤ z.val := haW.2
            omega
        | inr p =>
          cases p with
          | inl i => exact haW.elim
          | inr v =>
            rcases haW.2 with hlt | ⟨_, hc⟩
            · exact absurd hlt (lt_irrefl _)
            · exact hc
      have hb_conn : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inl false) b' :=
        ((C.stages z).net.conn _).trans' ha_conn (Network.conn_of_mem_members he ha' hb')
      cases b' with
      | inl s =>
        cases s with
        | false => exact ⟨h0b, le_rfl⟩
        | true => exact absurd hb_conn hbrk
      | inr p =>
        cases p with
        | inl i => exact absurd h0b (hiso i)
        | inr v => exact ⟨h0b, Or.inr ⟨rfl, hb_conn⟩⟩
  have h0W : (.inl 0 : C.Vert) ∈ W := ⟨(C.toNetwork.conn ω).refl' _, Nat.zero_le _⟩
  have hlastW := Network.mem_of_conn hW hconn h0W
  have hle : C.len ≤ z₀.val := hlastW.2
  omega

end SerialChain

/-- An isolated vertex connects only to itself. -/
theorem isolated_of_no_incident_edges {V E : Type*} (G : Network V E) (ω : E → Bool)
    {u v : V} (hu : ∀ e, u ∉ G.members e) (h : G.conn ω u v) : v = u := by
  have hW : ∀ e, ω e = true → ∀ a ∈ G.members e, a ∈ ({u} : Set V) →
      ∀ b ∈ G.members e, b ∈ ({u} : Set V) := by
    intro e _ a ha haW _ _
    rw [Set.mem_singleton_iff] at haW
    subst haW
    exact absurd ha (hu e)
  exact Set.mem_singleton_iff.1 (Network.mem_of_conn hW h (Set.mem_singleton u))

end Percolation
