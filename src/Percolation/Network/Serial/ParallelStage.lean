/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Stage

/-!
# Probe states in parallel stages

Restrict the configuration to the edge pieces. A broken stage is the intersection of the
piecewise breaks, and each probe state is then determined on its own piece. Normalizing
by the all-miss event gives the product rule for arbitrary restrictions.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace SerialStage

variable {I : Type*} (S : SerialStage I)

private noncomputable def pieceCfg (eOwner : Fin S.numEdges → Option I) (o : Option I)
    (ω : Fin S.numEdges → Bool) : Fin S.numEdges → Bool :=
  open scoped Classical in fun e => if eOwner e = o then ω e else false

private lemma pieceCfg_le (eOwner : Fin S.numEdges → Option I) (o : Option I)
    (ω : Fin S.numEdges → Bool) : S.pieceCfg eOwner o ω ≤ ω := by
  intro e
  simp only [pieceCfg]
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

private lemma dependsOn_pieceCfg (eOwner : Fin S.numEdges → Option I) (o : Option I) :
    DependsOn (S.pieceCfg eOwner o) {e | eOwner e = o} := by
  intro ω ω' h
  funext e
  simp only [pieceCfg]
  split_ifs with he
  · exact h e he
  · rfl

private def ownsProbe (vOwner : Fin S.numHidden → Option I) (i : I) :
    Bool ⊕ I ⊕ Fin S.numHidden → Prop
  | .inl _ => False
  | .inr (.inl k) => k = i
  | .inr (.inr v) => vOwner v = some i

private lemma mem_of_conn_probe {eOwner : Fin S.numEdges → Option I}
    {vOwner : Fin S.numHidden → Option I}
    (heI : ∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i)
    (heV : ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e)
    {i : I} {ω : Fin S.numEdges → Bool}
    (hmiss : ¬S.hitsEnd i (S.pieceCfg eOwner (some i) ω)) {x : Bool ⊕ I ⊕ Fin S.numHidden}
    (hconn : S.net.conn ω (.inr (.inl i)) x) :
    S.ownsProbe vOwner i x ∧ S.net.conn (S.pieceCfg eOwner (some i) ω) (.inr (.inl i)) x := by
  refine Network.mem_of_conn (W := {y |
      S.ownsProbe vOwner i y ∧ S.net.conn (S.pieceCfg eOwner (some i) ω) (.inr (.inl i)) y})
    ?_ hconn ⟨rfl, (S.net.conn _).refl' _⟩
  rintro e he a ha ⟨haOwn, haConn⟩ b hb
  have heo : eOwner e = some i := by
    rcases a with b' | k | v
    · exact haOwn.elim
    · rw [← haOwn]; exact heI e k ha
    · rw [← haOwn]; exact (heV e v ha).symm
  have hep : S.pieceCfg eOwner (some i) ω e = true := by
    simp only [pieceCfg, heo, ↓reduceIte, he]
  have hbConn : S.net.conn (S.pieceCfg eOwner (some i) ω) (.inr (.inl i)) b :=
    (S.net.conn _).trans' haConn (Network.conn_of_mem_members hep ha hb)
  refine ⟨?_, hbConn⟩
  rcases b with b' | k | v
  · cases b'
    · exact hmiss (Or.inl hbConn)
    · exact hmiss (Or.inr hbConn)
  · exact Option.some.inj ((heI e k hb).symm.trans heo)
  · exact (heV e v hb).trans heo

private lemma hitsEnd_iff_pieceCfg {eOwner : Fin S.numEdges → Option I}
    {vOwner : Fin S.numHidden → Option I}
    (heI : ∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i)
    (heV : ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e)
    (i : I) (ω : Fin S.numEdges → Bool) :
    S.hitsEnd i ω ↔ S.hitsEnd i (S.pieceCfg eOwner (some i) ω) := by
  constructor
  · intro h
    by_contra hmiss
    rcases h with hL | hR
    · exact (S.mem_of_conn_probe heI heV hmiss hL).1
    · exact (S.mem_of_conn_probe heI heV hmiss hR).1
  · exact S.isUpperSet_hitsEnd i (S.pieceCfg_le eOwner (some i) ω)

private def endPieceReach (eOwner : Fin S.numEdges → Option I)
    (vOwner : Fin S.numHidden → Option I) (ω : Fin S.numEdges → Bool) (b : Bool) :
    Bool ⊕ I ⊕ Fin S.numHidden → Prop
  | .inl b' => b' = b
  | .inr (.inl i) => S.net.conn (S.pieceCfg eOwner (some i) ω) (.inl b) (.inr (.inl i))
  | .inr (.inr v) => S.net.conn (S.pieceCfg eOwner (vOwner v) ω) (.inl b) (.inr (.inr v))

private lemma mem_of_conn_end {eOwner : Fin S.numEdges → Option I}
    {vOwner : Fin S.numHidden → Option I}
    (heI : ∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i)
    (heV : ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e)
    {ω : Fin S.numEdges → Bool}
    (hbrk : ∀ o : Option I, S.pieceCfg eOwner o ω ∈ S.breakEvent)
    (b : Bool) {x : Bool ⊕ I ⊕ Fin S.numHidden}
    (hconn : S.net.conn ω (.inl b) x) :
    S.endPieceReach eOwner vOwner ω b x := by
  refine Network.mem_of_conn (W := {y | S.endPieceReach eOwner vOwner ω b y}) ?_ hconn rfl
  rintro e he a ha haW c hc
  set o := eOwner e
  have hep : S.pieceCfg eOwner o ω e = true := by
    simp only [pieceCfg, o, ↓reduceIte, he]
  have haConn : S.net.conn (S.pieceCfg eOwner o ω) (.inl b) a := by
    rcases a with b' | i | v
    · have hbb : b' = b := haW
      subst hbb; exact (S.net.conn _).refl' _
    · have ho : o = some i := heI e i ha
      rw [ho]; exact haW
    · have ho : vOwner v = o := heV e v ha
      rw [← ho]; exact haW
  have hcConn : S.net.conn (S.pieceCfg eOwner o ω) (.inl b) c :=
    (S.net.conn _).trans' haConn (Network.conn_of_mem_members hep ha hc)
  rcases c with b' | k | v
  · change b' = b
    by_contra hne
    have hft : S.net.conn (S.pieceCfg eOwner o ω) (.inl false) (.inl true) := by
      cases b <;> cases b'
      · exact (hne rfl).elim
      · exact hcConn
      · exact (S.net.conn _).symm' hcConn
      · exact (hne rfl).elim
    exact hbrk o hft
  · change S.net.conn (S.pieceCfg eOwner (some k) ω) (.inl b) (.inr (.inl k))
    have ho : o = some k := heI e k hc
    rwa [← ho]
  · change S.net.conn (S.pieceCfg eOwner (vOwner v) ω) (.inl b) (.inr (.inr v))
    have ho : vOwner v = o := heV e v hc
    rwa [ho]

private lemma isBreak_iff_forall_pieceCfg {eOwner : Fin S.numEdges → Option I}
    {vOwner : Fin S.numHidden → Option I}
    (heI : ∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i)
    (heV : ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e)
    (ω : Fin S.numEdges → Bool) :
    ω ∈ S.breakEvent ↔ ∀ o : Option I, S.pieceCfg eOwner o ω ∈ S.breakEvent := by
  constructor
  · intro hF o
    exact S.isLowerSet_breakEvent (S.pieceCfg_le eOwner o ω) hF
  · intro hF hc
    have h : true = false := S.mem_of_conn_end heI heV hF false hc
    cases h

private lemma hitEvent_piece {eOwner : Fin S.numEdges → Option I}
    {vOwner : Fin S.numHidden → Option I}
    (heI : ∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i)
    (heV : ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e)
    {ω : Fin S.numEdges → Bool} (hF : ω ∈ S.breakEvent) (i : I) (b : Bool) :
    ω ∈ S.hitEvent b i ↔ S.pieceCfg eOwner (some i) ω ∈ S.hitEvent b i := by
  constructor
  · intro h
    have hbrk := (S.isBreak_iff_forall_pieceCfg heI heV ω).1 hF
    exact (S.net.conn _).symm' (S.mem_of_conn_end heI heV hbrk b ((S.net.conn _).symm' h))
  · exact S.isUpperSet_hitEvent b i (S.pieceCfg_le eOwner (some i) ω)

/-- In a parallel stage, no free pair can occur. -/
theorem IsParallel.no_freePair (hP : S.IsParallel) (i j : I) (ω : Fin S.numEdges → Bool) :
    ¬S.isFreePair i j ω := by
  obtain ⟨eOwner, vOwner, heI, heV⟩ := hP
  rintro ⟨hij, hconn, hmiss, -⟩
  have hmiss' : ¬S.hitsEnd i (S.pieceCfg eOwner (some i) ω) :=
    fun h => hmiss ((S.hitsEnd_iff_pieceCfg heI heV i ω).2 h)
  exact hij ((S.mem_of_conn_probe heI heV hmiss' hconn).1).symm

/-- In a parallel stage, the hit indicators `{Y_{zi}}` are mutually independent across `i : I`. -/
theorem IsParallel.bernProb_hitsEnd_prod [Fintype I] [DecidableEq I] (hP : S.IsParallel)
    (A : Finset I) :
    bernProb S.bias {ω | ∀ i : I, S.hitsEnd i ω ↔ i ∈ A} =
      (∏ i ∈ A, S.hitProb i) * ∏ i ∈ Aᶜ, S.missProb i := by
  obtain ⟨eOwner, vOwner, heI, heV⟩ := hP
  have hset : {ω | ∀ i : I, S.hitsEnd i ω ↔ i ∈ A} =
      ⋂ i : I, {ω | S.hitsEnd i ω ↔ i ∈ A} := by
    ext ω; simp
  have hD : Pairwise (Function.onFun Disjoint fun i : I => {e | eOwner e = some i}) := by
    intro i j hij
    exact Set.disjoint_left.2 fun e hi hj => hij (Option.some.inj (hi.symm.trans hj))
  have hdep : ∀ i : I,
      DependsOn (· ∈ {ω | S.hitsEnd i ω ↔ i ∈ A}) {e | eOwner e = some i} := by
    intro i ω ω' h
    have hpc : S.pieceCfg eOwner (some i) ω = S.pieceCfg eOwner (some i) ω' :=
      S.dependsOn_pieceCfg eOwner (some i) h
    simp only [Set.mem_ofPred_eq]
    rw [S.hitsEnd_iff_pieceCfg heI heV i ω, S.hitsEnd_iff_pieceCfg heI heV i ω', hpc]
  rw [hset, bernProb_iInter_of_dependsOn S.bias hD hdep, ← Finset.prod_mul_prod_compl A]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi, SerialStage.hitProb]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hni : i ∉ A := Finset.mem_compl.1 hi
    have hcompl : {ω | S.hitsEnd i ω ↔ i ∈ A} = {ω | S.hitsEnd i ω}ᶜ := by
      ext ω; simp [hni]
    rw [hcompl, bernProb_compl, SerialStage.missProb, SerialStage.hitProb]

/-- In a parallel stage, `hitCov i j = 0` for all `i ≠ j`. -/
theorem IsParallel.hitCov_eq_zero (hP : S.IsParallel) {i j : I} (hij : i ≠ j) :
    S.hitCov i j = 0 := by
  obtain ⟨eOwner, vOwner, heI, heV⟩ := hP
  have hdisj : Disjoint {e | eOwner e = some i} {e | eOwner e = some j} :=
    Set.disjoint_left.2 fun e hi hj => hij (Option.some.inj (hi.symm.trans hj))
  have hdep : ∀ k : I,
      DependsOn ({ω | S.hitsEnd k ω}.indicator (1 : (Fin S.numEdges → Bool) → ℝ))
        {e | eOwner e = some k} := by
    intro k
    refine dependsOn_indicator_one fun ω ω' h => ?_
    have hpc : S.pieceCfg eOwner (some k) ω = S.pieceCfg eOwner (some k) ω' :=
      S.dependsOn_pieceCfg eOwner (some k) h
    simp only [Set.mem_ofPred_eq]
    rw [S.hitsEnd_iff_pieceCfg heI heV k ω, S.hitsEnd_iff_pieceCfg heI heV k ω', hpc]
  rw [hitCov, bernCov, bernExp_mul_of_dependsOn S.bias hdisj (hdep i) (hdep j), sub_self]


/-- Before normalization, an arbitrary state restriction factors over the parallel pieces. -/
private theorem exists_piece_weights [Fintype I] (hP : S.IsParallel) :
    ∃ (K : ℝ) (q : I → (Option Bool → Prop) → ℝ), ∀ P : I → Option Bool → Prop,
      bernProb S.bias {ω | ω ∈ S.breakEvent ∧ ∀ i, P i (S.probeState ω i)} =
        K * ∏ i, q i (P i) := by
  classical
  obtain ⟨eOwner, vOwner, heI, heV⟩ := hP
  let cfg := S.pieceCfg eOwner
  let B := {ω | cfg none ω ∈ S.breakEvent}
  let Q (i : I) (p : Option Bool → Prop) :=
    {ω | cfg (some i) ω ∈ S.breakEvent ∧ p (S.probeState (cfg (some i) ω) i)}
  refine ⟨bernProb S.bias B, fun i p => bernProb S.bias (Q i p), fun P => ?_⟩
  let A : Option I → Set (Fin S.numEdges → Bool) := fun o => o.elim B fun i => Q i (P i)
  have hstate (ω) (h : ω ∈ S.breakEvent) (i) :
      S.probeState ω i = S.probeState (cfg (some i) ω) i := by
    simp only [probeState, cfg, S.hitEvent_piece heI heV h i false,
      S.hitEvent_piece heI heV h i true]
  have he : {ω | ω ∈ S.breakEvent ∧ ∀ i, P i (S.probeState ω i)} = ⋂ o, A o := by
    ext ω
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨h, hp⟩ o
      have hb := (S.isBreak_iff_forall_pieceCfg heI heV ω).mp h o
      cases o with
      | none => exact hb
      | some i => exact ⟨hb, (hstate ω h i) ▸ hp i⟩
    · intro hm
      have hb := (S.isBreak_iff_forall_pieceCfg heI heV ω).mpr (fun o => by
        cases o with
        | none => exact hm none
        | some i => exact (hm (some i)).1)
      exact ⟨hb, fun i => by rw [hstate ω hb i]; exact (hm (some i)).2⟩
  have hd : Pairwise (Function.onFun Disjoint fun o : Option I => {e | eOwner e = o}) :=
    fun _ _ hne => Set.disjoint_left.2 fun _ h₁ h₂ => hne (h₁.symm.trans h₂)
  have hdep : ∀ o : Option I, DependsOn (· ∈ A o) {e | eOwner e = o} := by
    intro o ω ω' h
    have heq : cfg o ω = cfg o ω' := S.dependsOn_pieceCfg eOwner o h
    cases o <;> simp only [A, Option.elim, B, Q, Set.mem_ofPred_eq, heq]
  rw [he, bernProb_iInter_of_dependsOn S.bias hd hdep, Fintype.prod_option]
  rfl

/-- Restricting just one probe while every other probe misses yields its local weight. -/
private theorem stateWeight_ratio (hB : 0 < S.breakNoHitsProb) (i : I) (o : Option Bool) :
    bernProb S.bias {ω | ω ∈ S.breakEvent ∧ S.probeState ω i = o ∧
      ∀ j, j ≠ i → ¬S.hitsEnd j ω} = S.breakNoHitsProb * S.stateWeight i o := by
  cases o with
  | none =>
    rw [stateWeight_none, mul_one, breakNoHitsProb]
    apply congrArg (bernProb S.bias)
    ext ω
    simp only [Set.mem_ofPred_eq, probeState_eq_none]
    exact and_congr_right fun _ => ⟨fun ⟨hi, hj⟩ j => by
      by_cases he : j = i
      · exact he.symm ▸ hi
      · exact hj j he, fun h => ⟨h i, fun j _ => h j⟩⟩
  | some b =>
    rw [stateWeight, mul_div_cancel₀ _ hB.ne']
    apply congrArg (bernProb S.bias)
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun h => and_congr_left' (S.probeState_eq_some h i b)

private theorem restrict_one_state (hB : 0 < S.breakNoHitsProb) (i : I) (P : Option Bool → Prop)
    [DecidablePred P] :
    bernProb S.bias {ω | ω ∈ S.breakEvent ∧ P (S.probeState ω i) ∧
      ∀ j, j ≠ i → ¬S.hitsEnd j ω} =
      S.breakNoHitsProb * ∑ o, if P o then S.stateWeight i o else 0 := by
  rw [← sum_bernProb_inter_eq _ _ (fun ω => S.probeState ω i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hp : P o
  · rw [ite_eq_left hp, ← S.stateWeight_ratio hB]
    apply congrArg (bernProb S.bias)
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h, _, hj⟩, he⟩ => ⟨h, he, hj⟩,
      fun ⟨h, he, hj⟩ => ⟨⟨h, he.symm ▸ hp, hj⟩, he⟩⟩
  · rw [ite_eq_right hp, mul_zero]
    have he : {ω | ω ∈ S.breakEvent ∧ P (S.probeState ω i) ∧ ∀ j, j ≠ i → ¬S.hitsEnd j ω} ∩
        {ω | S.probeState ω i = o} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ h => hp (h.2 ▸ h.1.2.1)
    rw [he, bernProb_empty]

/-- **Independence of probe states on a broken parallel stage.** The reference weight is
that of a break with no hits, so a missing probe has weight one. -/
theorem IsParallel.bernProb_forall_probeState [Fintype I] {S : SerialStage I} (hP : S.IsParallel)
    (hB : 0 < S.breakNoHitsProb) (P : I → Option Bool → Prop) [∀ i, DecidablePred (P i)] :
    bernProb S.bias {ω | ω ∈ S.breakEvent ∧ ∀ i, P i (S.probeState ω i)} =
      S.breakNoHitsProb * ∏ i, ∑ o, if P i o then S.stateWeight i o else 0 := by
  classical
  obtain ⟨K, q, hf⟩ := S.exists_piece_weights hP
  let miss : Option Bool → Prop := (· = none)
  let r (i : I) := ∑ o, if P i o then S.stateWeight i o else 0
  have href : S.breakNoHitsProb = K * ∏ i, q i miss := by
    simpa only [miss, probeState_eq_none, breakNoHitsProb] using hf (fun _ => miss)
  have hq (i : I) : q i (P i) = q i miss * r i := by
    let R (j : I) := if j = i then P i else miss
    have he : {ω | ω ∈ S.breakEvent ∧ ∀ j, R j (S.probeState ω j)} =
        {ω | ω ∈ S.breakEvent ∧ P i (S.probeState ω i) ∧ ∀ j, j ≠ i → ¬S.hitsEnd j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun h => ⟨by simpa [R] using h i, fun j hj => ?_⟩, ?_⟩
      · simpa only [R, ite_eq_right hj, miss, probeState_eq_none] using h j
      · rintro ⟨hi, hj⟩ j
        by_cases he : j = i
        · subst j; simpa [R] using hi
        · simpa only [R, ite_eq_right he, miss, probeState_eq_none] using hj j he
    have hx := hf R
    rw [he, S.restrict_one_state hB, href, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => q j (R j)) (Finset.mem_univ i)] at hx
    have hp : (∏ j ∈ Finset.univ.erase i, q j (R j)) = ∏ j ∈ Finset.univ.erase i, q j miss :=
      Finset.prod_congr rfl fun j hj => by
        rw [show R j = miss from ite_eq_right (Finset.mem_erase.mp hj).1]
    rw [hp, show R i = P i from ite_eq_left rfl, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (q i miss)] at hx
    have hne : K * (∏ j ∈ Finset.univ.erase i, q j miss) ≠ 0 := by
      rw [href, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc] at hB
      exact left_ne_zero_of_mul hB.ne'
    exact mul_left_cancel₀ hne hx.symm
  rw [hf, href]
  simp_rw [hq]
  rw [Finset.prod_mul_distrib, mul_assoc]

end SerialStage

end Percolation
