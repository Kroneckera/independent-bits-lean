/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Independence
public import Percolation.Network.Serial.ParallelStage

/-!
# Stage outcomes and the projected partition

Record the hits and possible free pair at each break. Summing over the resulting finite
records, grouped by their number of breaks, gives the terminal-partition law.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- Stage-level outcome record (before identifying probe copies across stages). -/
inductive StageOutcome (I : Type*)
  /-- Stage intact (ends connected), recording the set of probes hitting the ends. -/
  | intact (hits : Finset I)
  /-- Stage broken (ends separated), recording disjoint left/right hit sets and any local free
  pair (at most one exists in an exceptional stage, none in a parallel stage). -/
  | broken (leftHits rightHits : Finset I) (freePair : Option (Sym2 I))

namespace StageOutcome

variable {I : Type*}

/-- Whether the outcome is a break. -/
def isBroken : StageOutcome I → Bool
  | .intact _ => false
  | .broken _ _ _ => true

/-- Reverse the orientation of an outcome without changing its free pair. -/
def swap : StageOutcome I → StageOutcome I
  | .intact H => .intact H
  | .broken L R p => .broken R L p

/-- Reversing an outcome twice has no effect. -/
@[simp] theorem swap_swap (o : StageOutcome I) : o.swap.swap = o := by cases o <;> rfl

/-- The break flag is independent of orientation. -/
@[simp] theorem isBroken_swap (o : StageOutcome I) : o.swap.isBroken = o.isBroken := by
  cases o <;> rfl

/-- Equivalence with a sum of finite products, yielding `Fintype (StageOutcome I)`. -/
def equivSum (I : Type*) :
    StageOutcome I ≃ Finset I ⊕ (Finset I × Finset I × Option (Sym2 I)) where
  toFun
    | .intact hits => .inl hits
    | .broken L R fp => .inr (L, R, fp)
  invFun
    | .inl hits => .intact hits
    | .inr (L, R, fp) => .broken L R fp
  left_inv
    | .intact _ => rfl
    | .broken _ _ _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (_, _, _) => rfl

/-- Enumerate the two constructors by their payloads. -/
instance instFintype [Fintype I] : Fintype (StageOutcome I) :=
  Fintype.ofEquiv _ (equivSum I).symm

/-- Number of probes in `W` that have a recorded incidence (hit or free pair) in this stage. -/
def incidenceCount [DecidableEq I] (W : Finset I) : StageOutcome I → ℕ
  | .intact hits => (hits ∩ W).card
  | .broken L R none => ((L ∪ R) ∩ W).card
  | .broken L R (some e) => ((L ∪ R ∪ e.toFinset) ∩ W).card

/-- Partition on `Fin (m + 1) ⊕ I` contributed by stage `z : Fin m` with outcome `o`. -/
def stagePart {m : ℕ} [DecidableEq I] (z : Fin m) : StageOutcome I → Setoid (Fin (m + 1) ⊕ I)
  | .intact hits =>
      Setoid.block (insert (.inl z.castSucc)
        (insert (.inl z.succ) ((hits.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _)))
  | .broken L R fp =>
      Setoid.block (insert (.inl z.castSucc)
        ((L.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _)) ⊔
      Setoid.block (insert (.inl z.succ)
        ((R.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _)) ⊔
      match fp with
      | none => ⊥
      | some e => Setoid.block ((e.toFinset.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _)

/-- Global terminal partition on `Bool ⊕ I` projected from a full chain record
`r : Fin m → StageOutcome I`. -/
def projectChain {m : ℕ} [DecidableEq I] (r : Fin m → StageOutcome I) : Setoid (Bool ⊕ I) :=
  (⨆ z : Fin m, stagePart z (r z)).comap (Sum.map (fun b => if b then Fin.last m else 0) id)

end StageOutcome

namespace SerialStage

variable {I : Type*} [Fintype I] [DecidableEq I] (S : SerialStage I)

open scoped Classical in
/-- The `StageOutcome` read off a stage configuration `ω`. -/
noncomputable def outcome (ω : Fin S.numEdges → Bool) : StageOutcome I :=
  if ω ∈ S.breakEvent then
    let L := Finset.univ.filter fun i => ω ∈ S.hitEvent false i
    let R := Finset.univ.filter fun i => ω ∈ S.hitEvent true i
    let fp : Option (Sym2 I) :=
      if h : ∃ i j : I, S.isFreePair i j ω then
        some s(h.choose, h.choose_spec.choose)
      else none
    .broken L R fp
  else
    .intact (Finset.univ.filter fun i => S.hitsEnd i ω)

/-- True intact subprobability `M_z(o)` on `StageOutcome I`. -/
noncomputable def trueIntactWeight (o : StageOutcome I) : ℝ :=
  if o.isBroken then 0 else bernProb S.bias {ω | S.outcome ω = o}

/-- True break subprobability `N_z(o)` on `StageOutcome I`. -/
noncomputable def trueBreakWeight (o : StageOutcome I) : ℝ :=
  if o.isBroken then bernProb S.bias {ω | S.outcome ω = o} else 0

/-- Comparison intact weight `M_z^*(o)`: independent probe hits with marginals `1 - q_{zi}`. -/
noncomputable def compIntactWeight : StageOutcome I → ℝ
  | .intact hits => (∏ i ∈ hits, S.hitProb i) * ∏ i ∈ hitsᶜ, S.missProb i
  | .broken _ _ _ => 0

open scoped Classical in
/-- Comparison break weight `N_z^*(o)`: true break law with any free pair erased. -/
noncomputable def compBreakWeight : StageOutcome I → ℝ
  | .intact _ => 0
  | .broken L R none =>
      bernProb S.bias {ω | ω ∈ S.breakEvent ∧
        (Finset.univ.filter fun i => ω ∈ S.hitEvent false i) = L ∧
        (Finset.univ.filter fun i => ω ∈ S.hitEvent true i) = R}
  | .broken _ _ (some _) => 0

end SerialStage

namespace SerialChain

variable {I : Type*} [Fintype I] [DecidableEq I] (C : SerialChain I)
/-- True `k`-break layer weight on chain records `r : Fin C.len → StageOutcome I`. -/
noncomputable def trueLayer (k : ℕ) (r : Fin C.len → StageOutcome I) : ℝ :=
  if (Finset.univ.filter fun z => (r z).isBroken = true).card = k then
    ∏ z : Fin C.len,
      if (r z).isBroken then (C.stages z).trueBreakWeight (r z)
      else (C.stages z).trueIntactWeight (r z)
  else 0

/-- Comparison `k`-break layer weight `P_k^*` on chain records. -/
noncomputable def compLayer (k : ℕ) (r : Fin C.len → StageOutcome I) : ℝ :=
  if (Finset.univ.filter fun z => (r z).isBroken = true).card = k then
    ∏ z : Fin C.len,
      if (r z).isBroken then (C.stages z).compBreakWeight (r z)
      else (C.stages z).compIntactWeight (r z)
  else 0

private def stageEmbed (z : Fin C.len) : Bool ⊕ I → Fin (C.len + 1) ⊕ I
  | .inl false => .inl z.castSucc
  | .inl true => .inl z.succ
  | .inr i => .inr i

private def stageLift (z : Fin C.len) :
    (Bool ⊕ I) ⊕ Fin (C.stages z).numHidden → C.Vert :=
  C.embedVert z ∘ Equiv.sumAssoc Bool I (Fin (C.stages z).numHidden)

private lemma map_comap_equiv {α β γ : Type*} (e : α ≃ β) (f : β → γ) (r : Setoid β) :
    (r.comap e).map (f ∘ e) = r.map f := by
  refine le_antisymm (Setoid.gc_map_comap.l_le fun a b h => ?_)
    (Setoid.gc_map_comap.l_le fun x y h => ?_)
  · exact Setoid.le_comap_map (f := f) h
  · have h' : (r.comap e) (e.symm x) (e.symm y) := by
      simpa only [Setoid.comap_rel, Equiv.apply_symm_apply] using h
    have h'' := Setoid.le_comap_map (f := f ∘ e) h'
    simpa only [Setoid.comap_rel, Function.comp_apply, Equiv.apply_symm_apply] using h''

private lemma conn_eq_iSup_stageLift (ω : C.Edge → Bool) :
    C.toNetwork.conn ω =
      ⨆ z : Fin C.len, (((C.stages z).net.conn fun e => ω ⟨z, e⟩).comap
        (Equiv.sumAssoc Bool I (Fin (C.stages z).numHidden))).map (C.stageLift z) := by
  rw [Network.conn_eq_iSup, iSup_sigma]
  refine iSup_congr fun z => ?_
  rw [stageLift, map_comap_equiv, Network.conn_eq_iSup, Setoid.map_iSup]
  refine iSup_congr fun e => ?_
  rw [Setoid.map_iSup]
  refine iSup_congr fun _ => ?_
  rw [Setoid.map_block]
  simp [toNetwork, Finset.coe_image]

private lemma stage_trace_eq_stagePart_broken (z : Fin C.len)
    (ω : Fin (C.stages z).numEdges → Bool) (hbrk : ω ∈ (C.stages z).breakEvent) :
    (((C.stages z).net.conn ω).comap
      (Equiv.sumAssoc Bool I (Fin (C.stages z).numHidden) ∘ Sum.inl)).map (C.stageEmbed z) =
      StageOutcome.stagePart z ((C.stages z).outcome ω) := by
  classical
  let S := C.stages z
  let emb : Bool ⊕ I → Bool ⊕ I ⊕ Fin S.numHidden :=
    Equiv.sumAssoc Bool I (Fin S.numHidden) ∘ Sum.inl
  set L := Finset.univ.filter fun i => ω ∈ S.hitEvent false i
  set R := Finset.univ.filter fun i => ω ∈ S.hitEvent true i
  set fp : Option (Sym2 I) :=
    if h : ∃ i j : I, S.isFreePair i j ω then some s(h.choose, h.choose_spec.choose) else none
  set B_L : Set (Bool ⊕ I) :=
    insert (.inl false) ((L.image Sum.inr : Finset (Bool ⊕ I)) : Set _)
  set B_R : Set (Bool ⊕ I) :=
    insert (.inl true) ((R.image Sum.inr : Finset (Bool ⊕ I)) : Set _)
  let F_fp : Setoid (Bool ⊕ I) :=
    fp.elim ⊥ fun e => Setoid.block ((e.toFinset.image Sum.inr : Finset (Bool ⊕ I)) : Set _)
  have hbrk' : ω ∈ S.breakEvent := hbrk
  have hout : S.outcome ω = .broken L R fp := by simp [SerialStage.outcome, hbrk', L, R, fp]
  have htrace : (S.net.conn ω).comap emb = Setoid.block B_L ⊔ Setoid.block B_R ⊔ F_fp := by
    refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
    · intro x y hxy
      change S.net.conn ω (emb x) (emb y) at hxy
      rcases x with bx | i <;> rcases y with by_ | j
      · cases bx <;> cases by_
        · exact Setoid.refl' _ _
        · exact (hbrk hxy).elim
        · exact (hbrk ((S.net.conn ω).symm' hxy)).elim
        · exact Setoid.refl' _ _
      · cases bx
        · have hj : j ∈ L := by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (S.net.conn ω).symm' hxy
          exact (le_sup_left.trans le_sup_left : Setoid.block B_L ≤ _)
            (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))⟩)
        · have hj : j ∈ R := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (S.net.conn ω).symm' hxy
          exact (le_sup_right.trans le_sup_left : Setoid.block B_R ≤ _)
            (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))⟩)
      · cases by_
        · have hi : i ∈ L := by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxy
          exact (le_sup_left.trans le_sup_left : Setoid.block B_L ≤ _)
            (Or.inr ⟨Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)), Set.mem_insert _ _⟩)
        · have hi : i ∈ R := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxy
          exact (le_sup_right.trans le_sup_left : Setoid.block B_R ≤ _)
            (Or.inr ⟨Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)), Set.mem_insert _ _⟩)
      · by_cases hij : i = j
        · subst hij; exact Setoid.refl' _ _
        · by_cases hiL : ω ∈ S.hitEvent false i
          · have hi : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩
            have hj : j ∈ L := by
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (S.net.conn ω).trans' ((S.net.conn ω).symm' hxy) hiL
            exact (le_sup_left.trans le_sup_left : Setoid.block B_L ≤ _)
              (Or.inr ⟨Set.mem_insert_of_mem _
                (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)),
                Set.mem_insert_of_mem _
                (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))⟩)
          · by_cases hiR : ω ∈ S.hitEvent true i
            · have hi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩
              have hj : j ∈ R := by
                simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
                exact (S.net.conn ω).trans' ((S.net.conn ω).symm' hxy) hiR
              exact (le_sup_right.trans le_sup_left : Setoid.block B_R ≤ _)
                (Or.inr ⟨Set.mem_insert_of_mem _
                  (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)),
                  Set.mem_insert_of_mem _
                  (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))⟩)
            · have hmissI : ¬S.hitsEnd i ω := fun h => h.elim hiL hiR
              have hmissJ : ¬S.hitsEnd j ω := by
                rintro (hjL | hjR)
                · exact hiL ((S.net.conn ω).trans' hxy hjL)
                · exact hiR ((S.net.conn ω).trans' hxy hjR)
              have hfree : S.isFreePair i j ω := ⟨hij, hxy, hmissI, hmissJ⟩
              rcases C.stage_kind z with hPar | ⟨i₀, j₀, hi₀j₀, hExc⟩
              · exact (SerialStage.IsParallel.no_freePair S hPar i j ω hfree).elim
              · have hex : ∃ a b : I, S.isFreePair a b ω := ⟨i, j, hfree⟩
                have hfp_eq : fp = some s(hex.choose, hex.choose_spec.choose) := by
                  simp only [fp, hex, ↓reduceDIte]
                have hmem_pair : ∀ u v : I, S.isFreePair u v ω →
                    (u = i₀ ∨ u = j₀) ∧ (v = i₀ ∨ v = j₀) := by
                  intro u v ⟨huv, huvc, _, _⟩
                  have hinc : ∀ k : I, k ≠ i₀ → k ≠ j₀ →
                      ∀ x, S.net.conn ω (.inr (.inl k)) x → x = .inr (.inl k) :=
                    fun k hki hkj x hkx =>
                    Network.mem_of_conn (W := {.inr (.inl k)}) (fun e _ a ha haW _ _ => by
                      rw [Set.mem_singleton_iff.1 haW] at ha; exact (hExc k hki hkj e ha).elim)
                      hkx rfl
                  refine ⟨?_, ?_⟩
                  · by_contra hu; push Not at hu
                    exact huv (Sum.inl.inj (Sum.inr.inj (hinc u hu.1 hu.2 _ huvc))).symm
                  · by_contra hv; push Not at hv
                    exact huv (Sum.inl.inj (Sum.inr.inj
                      (hinc v hv.1 hv.2 _ ((S.net.conn ω).symm' huvc))))
                obtain ⟨hi0, hj0⟩ := hmem_pair i j hfree
                set a := hex.choose; set b := hex.choose_spec.choose
                have hab_free : S.isFreePair a b ω := hex.choose_spec.choose_spec
                obtain ⟨ha0, hb0⟩ := hmem_pair a b hab_free
                have hab_ne : a ≠ b := hab_free.1
                have hi_mem : i ∈ s(a, b).toFinset := by
                  rw [Sym2.mem_toFinset, Sym2.mem_iff]
                  rcases hi0 with rfl | rfl <;> rcases ha0 with ha0 | ha0 <;>
                    rcases hb0 with hb0 | hb0 <;> simp_all
                have hj_mem : j ∈ s(a, b).toFinset := by
                  rw [Sym2.mem_toFinset, Sym2.mem_iff]
                  rcases hj0 with rfl | rfl <;> rcases ha0 with ha0 | ha0 <;>
                    rcases hb0 with hb0 | hb0 <;> simp_all
                refine (le_sup_right : F_fp ≤ _) ?_
                rw [show F_fp = Setoid.block ((s(a, b).toFinset.image Sum.inr :
                  Finset (Bool ⊕ I)) : Set _) by dsimp only [F_fp]; rw [hfp_eq]; rfl]
                exact Or.inr ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi_mem),
                  Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj_mem)⟩
    · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
      have hconn : ∀ u ∈ B_L, S.net.conn ω (emb u) (.inl false) := fun u hu => by
        rcases Set.mem_insert_iff.1 hu with rfl | hu
        · exact (S.net.conn ω).refl' _
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          exact (Finset.mem_filter.1 hk).2
      exact (S.net.conn ω).trans' (hconn x hx) ((S.net.conn ω).symm' (hconn y hy))
    · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
      have hconn : ∀ u ∈ B_R, S.net.conn ω (emb u) (.inl true) := fun u hu => by
        rcases Set.mem_insert_iff.1 hu with rfl | hu
        · exact (S.net.conn ω).refl' _
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          exact (Finset.mem_filter.1 hk).2
      exact (S.net.conn ω).trans' (hconn x hx) ((S.net.conn ω).symm' (hconn y hy))
    · dsimp only [F_fp]
      by_cases hex : ∃ a b : I, S.isFreePair a b ω
      · have hfp_eq : fp = some s(hex.choose, hex.choose_spec.choose) := by
          simp only [fp, hex, ↓reduceDIte]
        rw [hfp_eq]
        have hab : S.net.conn ω (.inr (.inl hex.choose)) (.inr (.inl hex.choose_spec.choose)) :=
          hex.choose_spec.choose_spec.2.1
        refine Setoid.block_le_iff.2 fun x hx y hy => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (S.net.conn ω).refl' _
        · exact hab
        · exact (S.net.conn ω).symm' hab
        · exact (S.net.conn ω).refl' _
      · have hfp_eq : fp = none := by simp only [fp, hex, ↓reduceDIte]
        rw [hfp_eq]; exact bot_le
  rw [hout, htrace, Setoid.map_sup, Setoid.map_sup, Setoid.map_block, Setoid.map_block]
  have himgL : C.stageEmbed z '' B_L =
      insert (.inl z.castSucc) ((L.image Sum.inr : Finset (Fin (C.len + 1) ⊕ I)) : Set _) := by
    ext x; simp [B_L, stageEmbed]
  have himgR : C.stageEmbed z '' B_R =
      insert (.inl z.succ) ((R.image Sum.inr : Finset (Fin (C.len + 1) ⊕ I)) : Set _) := by
    ext x; simp [B_R, stageEmbed]
  rw [himgL, himgR]
  dsimp only [F_fp]
  cases fp with
  | none => simp [StageOutcome.stagePart]
  | some e =>
    dsimp only [Option.elim]
    rw [Setoid.map_block]
    have himgE : C.stageEmbed z '' ((e.toFinset.image Sum.inr : Finset (Bool ⊕ I)) : Set _) =
        ((e.toFinset.image Sum.inr : Finset (Fin (C.len + 1) ⊕ I)) : Set _) := by
      ext x; simp [stageEmbed]
    rw [himgE]; rfl

private lemma stage_trace_eq_stagePart_intact (z : Fin C.len)
    (ω : Fin (C.stages z).numEdges → Bool) (hbrk : ω ∉ (C.stages z).breakEvent) :
    (((C.stages z).net.conn ω).comap
      (Equiv.sumAssoc Bool I (Fin (C.stages z).numHidden) ∘ Sum.inl)).map (C.stageEmbed z) =
      StageOutcome.stagePart z ((C.stages z).outcome ω) := by
  classical
  let S := C.stages z
  let emb : Bool ⊕ I → Bool ⊕ I ⊕ Fin S.numHidden :=
    Equiv.sumAssoc Bool I (Fin S.numHidden) ∘ Sum.inl
  have hft : S.net.conn ω (.inl false) (.inl true) := by
    simpa only [SerialStage.mem_breakEvent, not_not] using hbrk
  set H := Finset.univ.filter fun i => S.hitsEnd i ω
  have hbrk' : ω ∉ S.breakEvent := hbrk
  have hout : S.outcome ω = .intact H := by simp [SerialStage.outcome, hbrk', H]
  set B : Set (Bool ⊕ I) :=
    insert (.inl false) (insert (.inl true) ((H.image Sum.inr : Finset (Bool ⊕ I)) : Set _))
  have htrace : (S.net.conn ω).comap emb = Setoid.block B := by
    refine le_antisymm ?_ (Setoid.block_le_iff.2 fun x hx y hy => ?_)
    · intro x y hxy
      change S.net.conn ω (emb x) (emb y) at hxy
      rcases x with bx | i <;> rcases y with by_ | j
      · exact Or.inr ⟨by cases bx <;> simp [B], by cases by_ <;> simp [B]⟩
      · have hj : S.hitsEnd j ω := by
          cases bx
          · exact Or.inl ((S.net.conn ω).symm' hxy)
          · exact Or.inr ((S.net.conn ω).symm' hxy)
        have hjH : j ∈ H := by simp [H, hj]
        exact Or.inr ⟨by cases bx <;> simp [B], Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjH)))⟩
      · have hi : S.hitsEnd i ω := by
          cases by_
          · exact Or.inl hxy
          · exact Or.inr hxy
        have hiH : i ∈ H := by simp [H, hi]
        exact Or.inr ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hiH))), by cases by_ <;> simp [B]⟩
      · by_cases hij : i = j
        · exact Or.inl (congrArg Sum.inr hij)
        · by_cases hi : S.hitsEnd i ω
          · have hj : S.hitsEnd j ω := by
              rcases hi with hiL | hiR
              · exact Or.inl ((S.net.conn ω).trans' ((S.net.conn ω).symm' hxy) hiL)
              · exact Or.inr ((S.net.conn ω).trans' ((S.net.conn ω).symm' hxy) hiR)
            have hiH : i ∈ H := by simp [H, hi]
            have hjH : j ∈ H := by simp [H, hj]
            exact Or.inr ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hiH))),
              Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjH)))⟩
          · have hj : ¬S.hitsEnd j ω := by
              rintro (hjL | hjR)
              · exact hi (Or.inl ((S.net.conn ω).trans' hxy hjL))
              · exact hi (Or.inr ((S.net.conn ω).trans' hxy hjR))
            exact (C.no_freePair_of_intact z ω i j hbrk ⟨hij, hxy, hi, hj⟩).elim
    · have hconn : ∀ u ∈ B, S.net.conn ω (emb u) (.inl false) := fun u hu => by
        rcases Set.mem_insert_iff.1 hu with rfl | hu
        · exact (S.net.conn ω).refl' _
        · rcases Set.mem_insert_iff.1 hu with rfl | hu
          · exact (S.net.conn ω).symm' hft
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
            rcases (Finset.mem_filter.1 hk).2 with hkL | hkR
            · exact hkL
            · exact (S.net.conn ω).trans' hkR ((S.net.conn ω).symm' hft)
      exact (S.net.conn ω).trans' (hconn x hx) ((S.net.conn ω).symm' (hconn y hy))
  rw [hout, htrace, Setoid.map_block]
  have himg : C.stageEmbed z '' B =
      insert (.inl z.castSucc)
        (insert (.inl z.succ) ((H.image Sum.inr : Finset (Fin (C.len + 1) ⊕ I)) : Set _)) := by
    ext x; simp [B, stageEmbed]
  rw [himg]; rfl

private lemma stage_trace_eq_stagePart (z : Fin C.len) (ω : Fin (C.stages z).numEdges → Bool) :
    (((C.stages z).net.conn ω).comap
      (Equiv.sumAssoc Bool I (Fin (C.stages z).numHidden) ∘ Sum.inl)).map (C.stageEmbed z) =
      StageOutcome.stagePart z ((C.stages z).outcome ω) := by
  by_cases hbrk : ω ∈ (C.stages z).breakEvent
  · exact C.stage_trace_eq_stagePart_broken z ω hbrk
  · exact C.stage_trace_eq_stagePart_intact z ω hbrk

/-- **Exact stage-record projection**: the global terminal partition of `C.toNetwork` equals
`StageOutcome.projectChain` of the stage outcomes. -/
theorem termPartition_eq_projectChain (ω : C.Edge → Bool) :
    C.toNetwork.termPartition C.termMap ω =
      StageOutcome.projectChain fun z => (C.stages z).outcome fun e => ω ⟨z, e⟩ := by
  let baseIncl : Fin (C.len + 1) ⊕ I → C.Vert := Sum.map id Sum.inl
  have hinj : Function.Injective (Sum.elim baseIncl fun x : Σ z : Fin C.len,
      Fin (C.stages z).numHidden => C.stageLift x.1 (.inr x.2)) := by
    rintro ((k | i) | ⟨z₁, v₁⟩) ((k' | i') | ⟨z₂, v₂⟩) h
    · simp only [Sum.elim_inl, baseIncl, Sum.map_inl, id_eq, Sum.inl.injEq] at h
      rw [h]
    · simp [baseIncl] at h
    · simp [baseIncl, stageLift, embedVert] at h
    · simp [baseIncl] at h
    · simp only [Sum.elim_inl, baseIncl, Sum.map_inr, Sum.inr.injEq, Sum.inl.injEq] at h
      rw [h]
    · simp [baseIncl, stageLift, embedVert] at h
    · simp [baseIncl, stageLift, embedVert] at h
    · simp [baseIncl, stageLift, embedVert] at h
    · simp only [Sum.elim_inr, stageLift, Function.comp_apply, Equiv.sumAssoc_apply_inr,
        embedVert, Sum.inr.injEq] at h
      exact congrArg Sum.inr h
  have hcomp : ∀ (z : Fin C.len) (t : Bool ⊕ I),
      C.stageLift z (.inl t) = baseIncl (C.stageEmbed z t) := by
    rintro z (b | i)
    · cases b <;> rfl
    · rfl
  have hglue : (C.toNetwork.conn ω).comap baseIncl =
      ⨆ z : Fin C.len,
        StageOutcome.stagePart z ((C.stages z).outcome fun e => ω ⟨z, e⟩) := by
    rw [C.conn_eq_iSup_stageLift ω, Setoid.comap_iSup_map _ C.stageEmbed C.stageLift baseIncl hinj
      hcomp]
    refine iSup_congr fun z => ?_
    exact C.stage_trace_eq_stagePart z (fun e => ω ⟨z, e⟩)
  have hterm : C.termMap = baseIncl ∘ Sum.map (fun b => if b then Fin.last C.len else 0) id := by
    funext x
    rcases x with b | i
    · cases b <;> rfl
    · rfl
  rw [Network.termPartition, hterm]
  change ((C.toNetwork.conn ω).comap baseIncl).comap
    (Sum.map (fun b : Bool => if b = true then Fin.last C.len else 0) id) = _
  rw [hglue]
  rfl

/-- Summing `trueLayer` over all break counts `k` reproduces `C.chainLaw`. -/
theorem chainLaw_eq_sum_trueLayer (π : Setoid (Bool ⊕ I)) :
    C.chainLaw π = ∑ k ∈ Finset.range (C.len + 1),
      ∑ r : Fin C.len → StageOutcome I,
        if StageOutcome.projectChain r = π then C.trueLayer k r else 0 := by
  classical
  have hrhs : ∑ k ∈ Finset.range (C.len + 1),
      ∑ r : Fin C.len → StageOutcome I,
        (if StageOutcome.projectChain r = π then C.trueLayer k r else 0) =
      ∑ r : Fin C.len → StageOutcome I,
        if StageOutcome.projectChain r = π then
          ∏ z : Fin C.len, bernProb (C.stages z).bias
            {ω_z | (C.stages z).outcome ω_z = r z}
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hπ : StageOutcome.projectChain r = π
    · simp only [hπ, ↓reduceIte, trueLayer]
      set c := (Finset.univ.filter fun z : Fin C.len => (r z).isBroken = true).card
      have hc : c ∈ Finset.range (C.len + 1) := by
        rw [Finset.mem_range]
        have hle : c ≤ Fintype.card (Fin C.len) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        omega
      rw [Finset.sum_ite_eq (Finset.range (C.len + 1)) c]
      simp only [hc, ↓reduceIte]
      refine Finset.prod_congr rfl fun z _ => ?_
      cases hb : (r z).isBroken <;>
        simp [SerialStage.trueBreakWeight, SerialStage.trueIntactWeight, hb]
    · simp [hπ]
  rw [hrhs, chainLaw, Network.termLaw_apply]
  have hset : {ω : C.Edge → Bool | C.toNetwork.termPartition C.termMap ω = π} =
      {ω : C.Edge → Bool | StageOutcome.projectChain
        (fun z => (C.stages z).outcome fun e => ω ⟨z, e⟩) = π} := by
    ext ω; simp [C.termPartition_eq_projectChain ω]
  let record (ω : C.Edge → Bool) := fun z => (C.stages z).outcome fun e => ω ⟨z, e⟩
  rw [hset, ← sum_bernProb_inter_eq _ _ record]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hp : StageOutcome.projectChain r = π
  · rw [ite_eq_left hp, ← C.bernProb_forall_stage (fun z ω => (C.stages z).outcome ω = r z)]
    apply congrArg (bernProb C.toBias)
    ext ω
    change (StageOutcome.projectChain (record ω) = π ∧ record ω = r) ↔ ∀ z, record ω z = r z
    rw [← funext_iff]
    exact and_iff_right_of_imp fun he => he.symm ▸ hp
  · rw [ite_eq_right hp]
    apply Eq.trans _ (bernProb_empty C.toBias)
    apply congrArg (bernProb C.toBias)
    exact Set.eq_empty_of_forall_notMem fun ω h => hp (by
      change StageOutcome.projectChain (record ω) = π ∧ record ω = r at h
      rw [← h.2]; exact h.1)

end SerialChain

end Percolation
