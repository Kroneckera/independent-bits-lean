/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Network
public import Percolation.Network.Serial.ParallelStage

/-!
# Junctions and bare bonds

A wired junction holds one spoke per probe. A bare bond carries only a break bit.
Both are parallel stages and neither admits a free pair. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- A wired junction with independent spokes at the left end. -/
noncomputable def junctionStage (p : Fin 6 → ℝ) (hp : IsBias p) : SerialStage (Fin 6) where
  numHidden := 0
  numEdges := 7
  net := ⟨fun e =>
    if h : e.val < 6 then {.inr (.inl ⟨e.val, h⟩), .inl false} else {.inl false, .inl true}⟩
  bias := fun e => if h : e.val < 6 then p ⟨e.val, h⟩ else 1
  isBond e := by
    dsimp only
    split_ifs <;> exact Finset.card_le_two
  isBias e := by
    dsimp only
    split_ifs with h
    · exact hp ⟨e.val, h⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-- A single spine bond with closing probability `r` and no incident probes. -/
noncomputable def spineStage (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    SerialStage (Fin 6) where
  numHidden := 0
  numEdges := 1
  net := ⟨fun _ => {.inl false, .inl true}⟩
  bias := fun _ => 1 - r
  isBond _ := Finset.card_le_two
  isBias _ := ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩

/-- Assigning each spoke to its own probe witnesses parallelism. -/
theorem junctionStage_isParallel (p : Fin 6 → ℝ) (hp : IsBias p) :
    (junctionStage p hp).IsParallel := by
  refine ⟨fun e => if h : e.val < 6 then some ⟨e.val, h⟩ else none, Fin.elim0, ?_, ?_⟩
  · intro e i hi
    change Sum.inr (Sum.inl i) ∈
      (if h : e.val < 6 then ({.inr (.inl ⟨e.val, h⟩), .inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
       else {.inl false, .inl true}) at hi
    split_ifs at hi with h
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, or_false] at hi
      dsimp only; rw [dite_eq_left h, hi]
    · simp at hi
  · intro _ v; exact Fin.elim0 v

/-- A bare bond is a parallel stage without probe edges. -/
theorem spineStage_isParallel (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (spineStage r hr).IsParallel := by
  refine ⟨fun _ => none, Fin.elim0, ?_, ?_⟩
  · intro _ _ hi
    change Sum.inr (Sum.inl _) ∈ ({.inl false, .inl true} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0)) at hi
    simp at hi
  · intro _ v; exact Fin.elim0 v

private theorem junctionStage_probe_isolated (p : Fin 6 → ℝ) (hp : IsBias p)
    (i : Fin 6) (ω : Fin (junctionStage p hp).numEdges → Bool)
    (hf : ω ⟨i.val, by change i.val < 7; omega⟩ ≠ true)
    {u v : Bool ⊕ Fin 6 ⊕ Fin (junctionStage p hp).numHidden}
    (huv : (junctionStage p hp).net.conn ω u v) :
    u = .inr (.inl i) ↔ v = .inr (.inl i) := by
  induction huv with
  | rel u v hstep =>
    rcases hstep with ⟨e, he, hu, hv⟩
    change u ∈ (if h : e.val < 6 then ({.inr (.inl ⟨e.val, h⟩), .inl false} : Finset _)
      else {.inl false, .inl true}) at hu
    change v ∈ (if h : e.val < 6 then ({.inr (.inl ⟨e.val, h⟩), .inl false} : Finset _)
      else {.inl false, .inl true}) at hv
    split_ifs at hu hv with h
    · by_cases hi : (⟨e.val, h⟩ : Fin 6) = i
      · have he_eq : e = ⟨i.val, by change i.val < 7; omega⟩ :=
          Fin.ext (by simpa using congrArg Fin.val hi)
        rw [he_eq] at he; exact absurd he hf
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hi]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem junctionStage_hitsLeft_iff (p : Fin 6 → ℝ) (hp : IsBias p)
    (i : Fin 6) (ω : Fin (junctionStage p hp).numEdges → Bool) :
    ω ∈ (junctionStage p hp).hitEvent false i ↔ ω ⟨i.val, by change i.val < 7; omega⟩ = true := by
  constructor
  · intro hconn
    by_contra hf
    have := (junctionStage_probe_isolated p hp i ω hf hconn).1 rfl
    simp at this
  · intro ht
    refine Relation.EqvGen.rel _ _ ⟨⟨i.val, by change i.val < 7; omega⟩, ht, ?_, ?_⟩
    · change Sum.inr (Sum.inl i) ∈
        (if h : i.val < 6 then
          ({Sum.inr (Sum.inl ⟨i.val, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
         else {Sum.inl false, Sum.inl true})
      simp [i.isLt]
    · change Sum.inl false ∈
        (if h : i.val < 6 then
          ({Sum.inr (Sum.inl ⟨i.val, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
         else {Sum.inl false, Sum.inl true})
      simp [i.isLt]

private theorem junctionStage_hitsEnd_iff (p : Fin 6 → ℝ) (hp : IsBias p)
    (i : Fin 6) (ω : Fin (junctionStage p hp).numEdges → Bool) :
    (junctionStage p hp).hitsEnd i ω ↔ ω ⟨i.val, by change i.val < 7; omega⟩ = true := by
  constructor
  · rintro (hl | hr)
    · exact (junctionStage_hitsLeft_iff p hp i ω).1 hl
    · by_contra hf
      have := (junctionStage_probe_isolated p hp i ω hf hr).1 rfl
      simp at this
  · intro ht; exact Or.inl ((junctionStage_hitsLeft_iff p hp i ω).2 ht)

/-- Every connected pair of probes at a junction hits an end. -/
theorem junctionStage_not_isFreePair (p : Fin 6 → ℝ) (hp : IsBias p)
    (ω : Fin (junctionStage p hp).numEdges → Bool) (i j : Fin 6) :
    ¬(junctionStage p hp).isFreePair i j ω := by
  rintro ⟨hij, hconn, hni, _⟩
  have hf : ω ⟨i.val, by change i.val < 7; omega⟩ ≠ true := fun ht =>
    hni ((junctionStage_hitsEnd_iff p hp i ω).2 ht)
  have := (junctionStage_probe_isolated p hp i ω hf hconn).1 rfl
  simp [hij.symm] at this

/-- The deterministic junction bond excludes breaks almost surely. -/
theorem junctionStage_breakProb_eq_zero (p : Fin 6 → ℝ) (hp : IsBias p) :
    (junctionStage p hp).breakProb = 0 := by
  classical
  let e6 : Fin (junctionStage p hp).numEdges := ⟨6, by change 6 < 7; decide⟩
  rw [SerialStage.breakProb, bernProb, bernExp]
  refine Finset.sum_eq_zero fun ω _ => ?_
  by_cases h6 : ω e6 = true
  · have hnot : ¬ω ∈ (junctionStage p hp).breakEvent := fun hb =>
      hb (Relation.EqvGen.rel _ _ ⟨e6, h6,
        by
          change Sum.inl false ∈
            (if h : 6 < 6 then
              ({Sum.inr (Sum.inl ⟨6, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
             else {Sum.inl false, Sum.inl true})
          simp,
        by
          change Sum.inl true ∈
            (if h : 6 < 6 then
              ({Sum.inr (Sum.inl ⟨6, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
             else {Sum.inl false, Sum.inl true})
          simp⟩)
    simp only [Set.indicator_of_notMem hnot, mul_zero]
  · have hf : ω e6 = false := by cases h : ω e6 <;> simp_all
    have hw0 : bernWeight (junctionStage p hp).bias ω = 0 := by
      rw [bernWeight]
      refine Finset.prod_eq_zero (Finset.mem_univ e6) ?_
      rw [hf]
      change (if false = true then (if h : 6 < 6 then p ⟨6, h⟩ else 1)
        else 1 - (if h : 6 < 6 then p ⟨6, h⟩ else 1)) = 0
      simp
    rw [hw0, zero_mul]

/-- The junction is intact with all probes isolated with positive probability. -/
theorem junctionStage_intactNoHits_pos (p : Fin 6 → ℝ) (hp : IsBias p)
    (hp1 : ∀ i : Fin 6, p i < 1) :
    0 < bernProb (junctionStage p hp).bias {ω | (junctionStage p hp).intactNoHits ω} := by
  classical
  let e6 : Fin (junctionStage p hp).numEdges := ⟨6, by change 6 < 7; decide⟩
  let ω₀ : Fin (junctionStage p hp).numEdges → Bool := fun e => decide (e.val = 6)
  have hmem : ω₀ ∈ {ω | (junctionStage p hp).intactNoHits ω} := by
    refine ⟨fun hb => hb (Relation.EqvGen.rel _ _ ⟨e6, rfl,
      by
        change Sum.inl false ∈
          (if h : 6 < 6 then
            ({Sum.inr (Sum.inl ⟨6, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
           else {Sum.inl false, Sum.inl true})
        simp,
      by
        change Sum.inl true ∈
          (if h : 6 < 6 then
            ({Sum.inr (Sum.inl ⟨6, h⟩), Sum.inl false} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
           else {Sum.inl false, Sum.inl true})
        simp⟩), fun i hi => ?_⟩
    have := (junctionStage_hitsEnd_iff p hp i ω₀).1 hi
    simp only [ω₀, decide_eq_true_eq] at this
    omega
  have hw_pos : 0 < bernWeight (junctionStage p hp).bias ω₀ := by
    rw [bernWeight]
    refine Finset.prod_pos fun e _ => ?_
    by_cases h6 : e.val < 6
    · have hne : ¬ e.val = 6 := by omega
      change 0 < if ω₀ e = true then (if h : e.val < 6 then p ⟨e.val, h⟩ else 1)
        else 1 - (if h : e.val < 6 then p ⟨e.val, h⟩ else 1)
      simp only [ω₀, hne, decide_false, Bool.false_eq_true, ↓reduceIte, h6, ↓reduceDIte]
      linarith only [hp1 ⟨e.val, h6⟩]
    · have heq : e.val = 6 := by
        have hlt : e.val < 7 := e.isLt
        omega
      change 0 < if ω₀ e = true then (if h : e.val < 6 then p ⟨e.val, h⟩ else 1)
        else 1 - (if h : e.val < 6 then p ⟨e.val, h⟩ else 1)
      simp only [ω₀, heq, decide_true, ↓reduceIte, show ¬(6 < 6) by decide, ↓reduceDIte]
      exact zero_lt_one
  rw [bernProb, bernExp]
  have hle := Finset.single_le_sum (f := fun ω =>
      bernWeight (junctionStage p hp).bias ω *
        Set.indicator {ω | (junctionStage p hp).intactNoHits ω} 1 ω)
    (fun ω _ => mul_nonneg (bernWeight_nonneg (junctionStage p hp).isBias ω)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (Finset.mem_univ ω₀)
  rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one] at hle
  exact hw_pos.trans_le hle

/-- The hit probability of a junction probe is its own spoke bias. -/
theorem junctionStage_hitProb (p : Fin 6 → ℝ) (hp : IsBias p) (i : Fin 6) :
    (junctionStage p hp).hitProb i = p i := by
  rw [SerialStage.hitProb]
  let ei : Fin (junctionStage p hp).numEdges := ⟨i.val, by change i.val < 7; omega⟩
  have hset : {ω | (junctionStage p hp).hitsEnd i ω} = {ω | ω ei = true} := by
    ext ω; exact junctionStage_hitsEnd_iff p hp i ω
  rw [hset]
  have hcompl : {ω : Fin (junctionStage p hp).numEdges → Bool | ω ei = true} =
      ({ω | ∀ w ∈ ({ei} : Finset (Fin (junctionStage p hp).numEdges)), ω w = false})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_singleton, forall_eq]
    cases ω ei <;> simp
  rw [hcompl, bernProb_compl, bernProb_forall_mem_false, Finset.prod_singleton]
  change 1 - (1 - if h : i.val < 6 then p ⟨i.val, h⟩ else 1) = p i
  simp [i.isLt]

private theorem spineStage_probe_isolated (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 6) (ω : Fin (spineStage r hr).numEdges → Bool)
    {u v : Bool ⊕ Fin 6 ⊕ Fin (spineStage r hr).numHidden}
    (huv : (spineStage r hr).net.conn ω u v) : u = .inr (.inl i) ↔ v = .inr (.inl i) := by
  induction huv with
  | rel u v hstep =>
    rcases hstep with ⟨_, _, hu, hv⟩
    change u ∈ ({.inl false, .inl true} : Finset _) at hu
    change v ∈ ({.inl false, .inl true} : Finset _) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The bare bond has no incident probes. -/
theorem spineStage_not_hitsEnd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 6) (ω : Fin (spineStage r hr).numEdges → Bool) : ¬(spineStage r hr).hitsEnd i ω := by
  rintro (hl | hr')
  · have := (spineStage_probe_isolated r hr i ω hl).1 rfl; simp at this
  · have := (spineStage_probe_isolated r hr i ω hr').1 rfl; simp at this

/-- The bare bond has no free pairs. -/
theorem spineStage_not_isFreePair (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ω : Fin (spineStage r hr).numEdges → Bool) (i j : Fin 6) :
    ¬(spineStage r hr).isFreePair i j ω := by
  rintro ⟨hij, hconn, _, _⟩
  have := (spineStage_probe_isolated r hr i ω hconn).1 rfl
  simp [hij.symm] at this

private theorem spineStage_isBreak_iff (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ω : Fin (spineStage r hr).numEdges → Bool) :
    ω ∈ (spineStage r hr).breakEvent ↔ ω ⟨0, by change 0 < 1; decide⟩ = false := by
  let e0 : Fin (spineStage r hr).numEdges := ⟨0, by change 0 < 1; decide⟩
  constructor
  · intro hb
    by_contra hne
    have ht : ω e0 = true := by cases h : ω e0 <;> simp_all [e0]
    exact hb (Relation.EqvGen.rel _ _ ⟨e0, ht,
      by
        change Sum.inl false ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
        simp,
      by
        change Sum.inl true ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
        simp⟩)
  · intro hf hconn
    have hinv : ∀ {u v : Bool ⊕ Fin 6 ⊕ Fin (spineStage r hr).numHidden},
        (spineStage r hr).net.conn ω u v → u = v := by
      intro u v huv
      induction huv with
      | rel u v hstep =>
        rcases hstep with ⟨e, he, _, _⟩
        have he1 : e.val < 1 := e.isLt
        have he0 : e = e0 := Fin.ext (by change e.val = 0; omega)
        rw [he0] at he; simp [e0, hf] at he
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have := hinv hconn
    simp at this

private theorem spineStage_breakProb (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (spineStage r hr).breakProb = r := by
  rw [SerialStage.breakProb]
  let e0 : Fin (spineStage r hr).numEdges := ⟨0, by change 0 < 1; decide⟩
  have hset : (spineStage r hr).breakEvent =
      {ω | ∀ w ∈ ({e0} : Finset (Fin (spineStage r hr).numEdges)), ω w = false} := by
    ext ω; simp only [spineStage_isBreak_iff, mem_singleton, forall_eq, Set.mem_ofPred_eq]; rfl
  rw [hset, bernProb_forall_mem_false, Finset.prod_singleton]
  change 1 - (1 - r) = r; ring

/-- Every break of the bare bond has no hits. -/
theorem spineStage_breakNoHitsProb (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (spineStage r hr).breakNoHitsProb = r := by
  rw [SerialStage.breakNoHitsProb]
  have hset : {ω | ω ∈ (spineStage r hr).breakEvent ∧ ∀ i, ¬(spineStage r hr).hitsEnd i ω} =
      (spineStage r hr).breakEvent := by
    ext ω; simp [spineStage_not_hitsEnd]
  rw [hset]
  exact spineStage_breakProb r hr

/-- An intact bare bond contributes its opening probability. -/
theorem spineStage_intactNoHits_prob (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    bernProb (spineStage r hr).bias {ω | (spineStage r hr).intactNoHits ω} = 1 - r := by
  have hset : {ω | (spineStage r hr).intactNoHits ω} =
      ((spineStage r hr).breakEvent)ᶜ := by
    ext ω; simp [SerialStage.intactNoHits, spineStage_not_hitsEnd]
  rw [hset, bernProb_compl]
  exact congrArg (1 - ·) (spineStage_breakProb r hr)

/-- All hit rates vanish at a bare bond. -/
theorem spineStage_hitProb (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : Fin 6) :
    (spineStage r hr).hitProb i = 0 := by
  rw [SerialStage.hitProb]
  have hempty : {ω | (spineStage r hr).hitsEnd i ω} = ∅ := by
    ext ω; simp [spineStage_not_hitsEnd]
  rw [hempty, bernProb_empty]

/-- The normalized break weight of a bare bond is its closing probability. -/
theorem spineStage_alpha (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (spineStage r hr).alpha = r := by
  rw [SerialStage.alpha, spineStage_breakNoHitsProb, SerialStage.allMissProd]
  have h1 : ∀ i : Fin 6, (spineStage r hr).missProb i = 1 := fun i => by
    rw [SerialStage.missProb, spineStage_hitProb, sub_zero]
  simp [h1]

/-- At each junction the spoke biases form an admissible bias vector. -/
theorem witness_spoke_isBias {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (w : Fin (k + 1)) :
    IsBias (fun p : Fin 6 => spokeOnlyBias r q cfg (p, w)) :=
  fun p => ⟨(hp p w).1, (hp p w).2.le⟩

end Percolation.BondChain.Spokes
