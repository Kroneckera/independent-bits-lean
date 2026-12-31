/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.StepSoundness

/-!
# Correctness of the ten-copy elimination order

The trace on the retained vertices suffices to evaluate all subsequent copies.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open MaskPartition

private theorem comap_sup_eq_of_supported (keep : ℕ) {s₁ s₂ r : Setoid (Fin 12)}
    (h : s₁.comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12) =
      s₂.comap Subtype.val)
    (hr : r ≤ Setoid.block {v : Fin 12 | keep.testBit v.val}) :
    (s₁ ⊔ r).comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12) =
      (s₂ ⊔ r).comap Subtype.val := by
  have hr' : r ≤ Setoid.block
      (Set.range (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12)) := by
    rw [Subtype.range_coe_subtype]
    exact hr
  rw [Setoid.comap_sup_of_le_block_range hr', Setoid.comap_sup_of_le_block_range hr', h]

private theorem copyStateSetoid_le_block (c : Fin 10) (s : Fin 5) (K : ℕ)
    (hK : ∀ i : Fin 3, K.testBit (tenTriple c i).val) :
    copyStateSetoid c s ≤ Setoid.block {v : Fin 12 | K.testBit v.val} := by
  change (threeStateToSetoid s).map (tenTriple c) ≤ _
  refine (Setoid.map_le_block_range _ _).trans (Setoid.block_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact hK i

/-- Weight of copy `k` in state `s` when copy `j` is conditioned to state `v`. -/
private def copyWeight (j : Fin 10) (v : Fin 5) (k : Fin 10) (s : Fin 5) : ℝ :=
  if k = j then (if s = v then 1 else 0) else (centerWeightNat s : ℝ)

/-- Weight of copy `k` in state `s` over the active copies `S`: an inactive copy is forced to the
empty state `0`. -/
private def activeWeight (j : Fin 10) (v : Fin 5) (S : List (Fin 10)) (k : Fin 10)
    (s : Fin 5) : ℝ :=
  if k ∈ S then copyWeight j v k s else if s = 0 then 1 else 0

/-- The backward functional over the active copies `S`, evaluated at the partition `r`. -/
private noncomputable def dpPhi (j : Fin 10) (v : Fin 5) (S : List (Fin 10))
    (g : Setoid (Fin 12) → ℝ) (r : Setoid (Fin 12)) : ℝ :=
  ∑ x : Fin 10 → Fin 5,
    (∏ k, activeWeight j v S k (x k)) * g (r ⊔ ⨆ k, copyStateSetoid k (x k))

/-- Summing over all configurations splits along the value of one coordinate `c`, which is
moved to `0` on each fibre. -/
private theorem sum_split_at (c : Fin 10) (F : (Fin 10 → Fin 5) → ℝ) :
    ∑ x : Fin 10 → Fin 5, F x =
      ∑ s : Fin 5, ∑ y ∈ univ.filter (fun y : Fin 10 → Fin 5 => y c = 0),
        F (Function.update y c s) := by
  have hfib : ∀ s : Fin 5, ∑ y ∈ univ.filter (fun y : Fin 10 → Fin 5 => y c = 0),
      F (Function.update y c s) =
        ∑ x ∈ univ.filter (fun x : Fin 10 → Fin 5 => x c = s), F x := by
    intro s
    refine Finset.sum_nbij' (fun y => Function.update y c s) (fun x => Function.update x c 0)
      ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Function.update_idem]
      conv_rhs => rw [← Function.update_eq_self c y]
      rw [hy]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Function.update_idem]
      conv_rhs => rw [← Function.update_eq_self c x]
      rw [hx]
    · intro y _
      rfl
  simp only [hfib]
  rw [← Finset.sum_fiberwise univ (fun x : Fin 10 → Fin 5 => x c) F]

/-- Joining the copy at `c` with the partition of the other copies, when `c` sits at `0`. -/
private theorem iSup_update_eq (c : Fin 10) (s : Fin 5) (y : Fin 10 → Fin 5) (hy : y c = 0) :
    ⨆ k, copyStateSetoid k (Function.update y c s k) =
      copyStateSetoid c s ⊔ ⨆ k, copyStateSetoid k (y k) := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    by_cases hk : k = c
    · subst hk
      rw [Function.update_self]
      exact le_sup_left
    · rw [Function.update_of_ne hk]
      exact le_sup_of_le_right (le_iSup (fun k' => copyStateSetoid k' (y k')) k)
  · refine sup_le ?_ (iSup_le fun k => ?_)
    · have h := le_iSup (fun k' => copyStateSetoid k' (Function.update y c s k')) c
      rwa [Function.update_self] at h
    · by_cases hk : k = c
      · subst hk
        rw [hy, copyStateSetoid_zero]
        exact bot_le
      · have h := le_iSup (fun k' => copyStateSetoid k' (Function.update y c s k')) k
        rwa [Function.update_of_ne hk] at h

/-- The weight of a configuration with coordinate `c` set to `s` splits as the weight of `c`
times the weight of the other coordinates, when `c` is not active in `S`. -/
private theorem activeWeight_update (j : Fin 10) (v : Fin 5) (c : Fin 10) (S : List (Fin 10))
    (hc : c ∉ S) (y : Fin 10 → Fin 5) (hy : y c = 0) (s : Fin 5) :
    ∏ k, activeWeight j v (c :: S) k (Function.update y c s k) =
      copyWeight j v c s * ∏ k, activeWeight j v S k (y k) := by
  rw [← Finset.mul_prod_erase univ (fun k => activeWeight j v (c :: S) k
      (Function.update y c s k)) (Finset.mem_univ c),
    ← Finset.mul_prod_erase univ (fun k => activeWeight j v S k (y k)) (Finset.mem_univ c)]
  have h1 : ∀ k ∈ univ.erase c, activeWeight j v (c :: S) k (Function.update y c s k) =
      activeWeight j v S k (y k) := by
    intro k hk
    have hkc : k ≠ c := Finset.ne_of_mem_erase hk
    rw [Function.update_of_ne hkc]
    by_cases hkS : k ∈ S
    · simp [activeWeight, hkS]
    · simp [activeWeight, hkS, hkc]
  rw [Finset.prod_congr rfl h1]
  have h2 : activeWeight j v (c :: S) c (Function.update y c s c) = copyWeight j v c s := by
    simp [activeWeight]
  have h3 : activeWeight j v S c (y c) = 1 := by simp [activeWeight, hc, hy]
  rw [h2, h3, one_mul]

/-- The recursion of the backward functional over one more active copy `c`. -/
private theorem dpPhi_cons (j : Fin 10) (v : Fin 5) (c : Fin 10) (S : List (Fin 10)) (hc : c ∉ S)
    (g : Setoid (Fin 12) → ℝ) (r : Setoid (Fin 12)) :
    dpPhi j v (c :: S) g r =
      ∑ s : Fin 5, copyWeight j v c s * dpPhi j v S g (r ⊔ copyStateSetoid c s) := by
  unfold dpPhi
  rw [sum_split_at c]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y c = 0
  · simp only [hy, ↓reduceIte]
    rw [activeWeight_update j v c S hc y hy s, iSup_update_eq c s y hy, sup_assoc]
    ring
  · have hprod : ∏ k, activeWeight j v S k (y k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by simp [activeWeight, hc, hy])
    simp only [hy, ↓reduceIte, hprod, zero_mul, mul_zero]

/-- The backward functional over no active copy is the evaluation at the partition itself. -/
private theorem dpPhi_nil (j : Fin 10) (v : Fin 5) (g : Setoid (Fin 12) → ℝ) (r : Setoid (Fin 12)) :
    dpPhi j v [] g r = g r := by
  unfold dpPhi
  rw [Finset.sum_eq_single (fun _ : Fin 10 => (0 : Fin 5))]
  · simp [activeWeight, copyStateSetoid_zero]
  · intro b _ hb
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 :=
      by_contra fun h => hb (funext fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [activeWeight, hk]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The backward functional only sees the trace on the keep set `K`, as soon as the active
copies lie in `K`. -/
private theorem dpPhi_inv (j : Fin 10) (v : Fin 5) (K : ℕ) (g : Setoid (Fin 12) → ℝ)
    (hg : ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {x : Fin 12 // K.testBit x.val} → Fin 12) =
        s₂.comap Subtype.val → g s₁ = g s₂) :
    ∀ (S : List (Fin 10)), S.Nodup →
      (∀ k ∈ S, ∀ i : Fin 3, K.testBit (tenTriple k i).val) →
      ∀ s₁ s₂ : Setoid (Fin 12),
        s₁.comap (Subtype.val : {x : Fin 12 // K.testBit x.val} → Fin 12) =
          s₂.comap Subtype.val → dpPhi j v S g s₁ = dpPhi j v S g s₂
  | [], _, _, s₁, s₂, h => by
    rw [dpPhi_nil, dpPhi_nil]
    exact hg s₁ s₂ h
  | c :: S, hnd, hS, s₁, s₂, h => by
    have hc : c ∉ S := (List.nodup_cons.1 hnd).1
    have hS' : S.Nodup := (List.nodup_cons.1 hnd).2
    rw [dpPhi_cons j v c S hc g s₁, dpPhi_cons j v c S hc g s₂]
    refine Finset.sum_congr rfl fun s _ => ?_
    have key := dpPhi_inv j v K g hg S hS' (fun k hk i => hS k (List.mem_cons_of_mem _ hk) i)
      (s₁ ⊔ copyStateSetoid c s) (s₂ ⊔ copyStateSetoid c s)
      (comap_sup_eq_of_supported K h (copyStateSetoid_le_block c s K (hS c (by simp))))
    rw [key]

open scoped Classical in
/-- The outer indicator `s ↦ [s.comap outerInc = u]` sees only the trace on `K ⊇ {0,1,2}`. -/
private theorem fend_inv (K : ℕ) (hK : ∀ i : Fin 3, K.testBit (outerInc i).val) (u : Fin 5)
    (s₁ s₂ : Setoid (Fin 12))
    (h : s₁.comap (Subtype.val : {v : Fin 12 // K.testBit v.val} → Fin 12) =
      s₂.comap Subtype.val) :
    (if s₁.comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0) =
      if s₂.comap outerInc = threeStateToSetoid u then 1 else 0 := by
  have hc : s₁.comap outerInc = s₂.comap outerInc := by
    ext x y
    have h' := Setoid.ext_iff.1 h ⟨outerInc x, hK x⟩ ⟨outerInc y, hK y⟩
    simpa only [Setoid.comap_rel] using h'
  rw [hc]

/-! ### The ten-step schedule as an induction over its suffixes -/

/-- The copy index of a schedule entry `(c, m₀, m₁, m₂, kp)`. -/
abbrev copyOf (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 10 :=
  ⟨x.1 % 10, Nat.mod_lt _ (by norm_num)⟩

private theorem copyOf_val (x : ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x.1 < 10) : (copyOf x).val = x.1 :=
  Nat.mod_eq_of_lt hx

/-- The schedule entry `(c, m₀, m₁, m₂, kp)` is a legal elimination of copy `c` before the entries
`rest`: `c` is below `10`, its masks are the triple of `c`, `c` is not used by `rest`, and the
later copies and the outer terminals lie in `kp`. -/
private def GoodStep (x : ℕ × ℕ × ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    Prop :=
  x.1 < 10 ∧
    x.2.1 = 1 <<< (tenTriple (copyOf x) 0).val ∧
    x.2.2.1 = 1 <<< (tenTriple (copyOf x) 1).val ∧
    x.2.2.2.1 = 1 <<< (tenTriple (copyOf x) 2).val ∧
    copyOf x ∉ rest.map copyOf ∧
    (∀ k ∈ rest.map copyOf, ∀ i : Fin 3, x.2.2.2.2.testBit (tenTriple k i).val) ∧
    ∀ i : Fin 3, x.2.2.2.2.testBit (outerInc i).val

/-- Every entry of the list is a legal elimination before the entries after it. -/
private def GoodSteps : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Prop
  | [] => True
  | x :: rest => GoodStep x rest ∧ GoodSteps rest

/-- The keep set after a list of schedule entries, starting from the keep set `K`. -/
private def lastKeep : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ
  | K, [] => K
  | _, x :: rest => lastKeep x.2.2.2.2 rest

/-- One DP step of the schedule: the fixed copy `j` (in state `v`) or a summed copy. -/
private def stepOp (j : Fin 10) (v : Fin 5) (st : List (ℕ × ℕ)) (x : ℕ × ℕ × ℕ × ℕ × ℕ) :
    List (ℕ × ℕ) :=
  if x.1 == j.val then runStepFixed x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v.val st
  else runStepAll x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 st

private theorem sum_copyWeight_of_eq (j c : Fin 10) (hcj : c = j) (v : Fin 5) (G : Fin 5 → ℝ) :
    ∑ s : Fin 5, copyWeight j v c s * G s = G v := by
  subst hcj
  simp [copyWeight]

private theorem sum_copyWeight_of_ne (j c : Fin 10) (hcj : c ≠ j) (v : Fin 5) (G : Fin 5 → ℝ) :
    ∑ s : Fin 5, copyWeight j v c s * G s = ∑ s : Fin 5, (centerWeightNat s : ℝ) * G s := by
  simp [copyWeight, hcj]

/-- One schedule step evaluates the functional `F` through the join of its copy. -/
private theorem step_eval (j : Fin 10) (v : Fin 5) (x : ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x.1 < 10)
    (hm0 : x.2.1 = 1 <<< (tenTriple (copyOf x) 0).val)
    (hm1 : x.2.2.1 = 1 <<< (tenTriple (copyOf x) 1).val)
    (hm2 : x.2.2.2.1 = 1 <<< (tenTriple (copyOf x) 2).val)
    (K : ℕ) (st : List (ℕ × ℕ)) (hst : ValidState K st) (F : Setoid (Fin 12) → ℝ)
    (hF : ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {w : Fin 12 // x.2.2.2.2.testBit w.val} → Fin 12) =
        s₂.comap Subtype.val → F s₁ = F s₂) :
    ValidState x.2.2.2.2 (stepOp j v st x) ∧
      evalList (stepOp j v st x) F =
        evalList st (fun r => ∑ s : Fin 5, copyWeight j v (copyOf x) s *
          F (r ⊔ copyStateSetoid (copyOf x) s)) := by
  have hg := runStep_generic (copyOf x) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 K hm0 hm1 hm2 st hst F hF
  have hcopy : copyOf x = j ↔ x.1 = j.val := by
    constructor
    · intro h
      rw [← copyOf_val x hx, h]
    · intro h
      apply Fin.ext
      rw [copyOf_val x hx, h]
  unfold stepOp
  by_cases hxj : (x.1 == j.val) = true
  · have hcj : copyOf x = j := hcopy.2 (beq_iff_eq.1 hxj)
    simp only [hxj, ↓reduceIte]
    obtain ⟨hV, he⟩ := hg.1 v
    refine ⟨hV, ?_⟩
    rw [he]
    congr 1
    funext r
    exact (sum_copyWeight_of_eq j (copyOf x) hcj v
      (fun s => F (r ⊔ copyStateSetoid (copyOf x) s))).symm
  · have hne : copyOf x ≠ j := fun h => hxj (beq_iff_eq.2 (hcopy.1 h))
    simp only [hxj, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hV, he⟩ := hg.2
    refine ⟨hV, ?_⟩
    rw [he]
    congr 1
    funext r
    exact (sum_copyWeight_of_ne j (copyOf x) hne v
      (fun s => F (r ⊔ copyStateSetoid (copyOf x) s))).symm

private theorem goodSteps_nodup :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ), GoodSteps L → (L.map copyOf).Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    obtain ⟨hx, hL⟩ := h
    unfold GoodStep at hx
    rw [List.map_cons]
    exact List.nodup_cons.2 ⟨hx.2.2.2.2.1, goodSteps_nodup L hL⟩

/-- The induction over the schedule: every suffix evaluates the functional `f` through the
backward functional of its copies, and the DP state stays valid with the keep set of the suffix. -/
private theorem dp_claim (j : Fin 10) (v : Fin 5) (f : Setoid (Fin 12) → ℝ)
    (hf : ∀ K : ℕ, (∀ i : Fin 3, K.testBit (outerInc i).val) →
      ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {w : Fin 12 // K.testBit w.val} → Fin 12) =
        s₂.comap Subtype.val → f s₁ = f s₂) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)), GoodSteps L →
      ∀ (K : ℕ) (st : List (ℕ × ℕ)),
      ValidState K st →
      ValidState (lastKeep K L) (L.foldl (stepOp j v) st) ∧
        evalList (L.foldl (stepOp j v) st) f = evalList st (dpPhi j v (L.map copyOf) f)
  | [], _, K, st, hst => by
    refine ⟨hst, ?_⟩
    rw [List.foldl_nil, List.map_nil,
      show dpPhi j v [] f = f from funext fun r => dpPhi_nil j v f r]
  | x :: L, hG, K, st, hst => by
    obtain ⟨hGx, hGL⟩ := hG
    unfold GoodStep at hGx
    obtain ⟨hx, hm0, hm1, hm2, hnot, htri, houter⟩ := hGx
    have hnd : (L.map copyOf).Nodup := goodSteps_nodup L hGL
    have hinv : ∀ s₁ s₂ : Setoid (Fin 12),
        s₁.comap (Subtype.val : {w : Fin 12 // x.2.2.2.2.testBit w.val} → Fin 12) =
          s₂.comap Subtype.val → dpPhi j v (L.map copyOf) f s₁ =
            dpPhi j v (L.map copyOf) f s₂ :=
      dpPhi_inv j v x.2.2.2.2 f (hf x.2.2.2.2 houter) (L.map copyOf) hnd htri
    obtain ⟨hV1, he1⟩ :=
      step_eval j v x hx hm0 hm1 hm2 K st hst (dpPhi j v (L.map copyOf) f) hinv
    obtain ⟨hV2, he2⟩ := dp_claim j v f hf L hGL x.2.2.2.2 (stepOp j v st x) hV1
    refine ⟨hV2, ?_⟩
    have hfun : (fun r => ∑ s : Fin 5, copyWeight j v (copyOf x) s *
        dpPhi j v (L.map copyOf) f (r ⊔ copyStateSetoid (copyOf x) s)) =
        dpPhi j v (copyOf x :: L.map copyOf) f :=
      funext fun r => (dpPhi_cons j v (copyOf x) (L.map copyOf) hnot f r).symm
    rw [List.foldl_cons, he2, he1, List.map_cons, hfun]

/-- The concrete ten-step schedule is a legal elimination order. -/
private theorem dpSchedule_good : GoodSteps dpSchedule := by
  simp only [dpSchedule, GoodSteps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (unfold GoodStep; decide)

/-! ### The outer indicator and the ten-copy sum -/

open scoped Classical in
/-- The output state of the ten-copy network, as an indicator on the outer terminals. -/
private theorem tenCopy_indicator (σ : Fin 10 → Fin 5) (u : Fin 5) :
    (if (tenCopyConn σ).comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0) =
      if tenCopyOut σ = u then 1 else 0 := by
  by_cases h : (tenCopyConn σ).comap outerInc = threeStateToSetoid u
  · have h' : tenCopyOut σ = u := by
      change setoidToThreeState ((tenCopyConn σ).comap outerInc) = u
      rw [h, setoidToThreeState_threeStateToSetoid]
    simp [h, h']
  · have h' : tenCopyOut σ ≠ u := by
      intro e
      apply h
      have h2 : threeStateToSetoid (tenCopyOut σ) = (tenCopyConn σ).comap outerInc :=
        threeStateToSetoid_setoidToThreeState _
      rw [e] at h2
      exact h2.symm
    simp [h, h']

open scoped Classical in
/-- The backward functional over all ten copies, at the bottom partition, is the configuration
sum of the statement. -/
private theorem dpPhi_all (j : Fin 10) (v u : Fin 5) (S : List (Fin 10))
    (hS : ∀ k : Fin 10, k ∈ S) :
    dpPhi j v S (fun s => if s.comap outerInc = threeStateToSetoid u then 1 else 0) ⊥ =
      ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
        (∏ k ∈ univ.erase j, (centerWeightNat (σ k) : ℝ)) *
          if tenCopyOut σ = u then 1 else 0 := by
  unfold dpPhi
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw : ∀ k, activeWeight j v S k (σ k) = copyWeight j v k (σ k) := fun k => by
    simp [activeWeight, hS k]
  simp only [hw, bot_sup_eq]
  have hT : (⨆ k, copyStateSetoid k (σ k)) = tenCopyConn σ := rfl
  rw [hT, tenCopy_indicator σ u]
  rw [← Finset.mul_prod_erase univ (fun k => copyWeight j v k (σ k)) (Finset.mem_univ j)]
  have hcw : copyWeight j v j (σ j) = if σ j = v then 1 else 0 := by simp [copyWeight]
  have hcw' : ∀ k ∈ univ.erase j, copyWeight j v k (σ k) = (centerWeightNat (σ k) : ℝ) := by
    intro k hk
    simp [copyWeight, Finset.ne_of_mem_erase hk]
  rw [Finset.prod_congr rfl hcw', hcw]
  by_cases h1 : σ j = v
  · simp [h1]
  · simp [h1]

open scoped Classical in
/-- Evaluating the entire schedule gives the conditional output weight. -/
theorem validState_evalList_runCond (j : Fin 10) (v u : Fin 5) :
    ValidState 7 (runCond j.val v.val) ∧
      evalList (runCond j.val v.val)
          (fun s => if s.comap outerInc = threeStateToSetoid u then 1 else 0) =
        ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
          (∏ k ∈ univ.erase j, (centerWeightNat (σ k) : ℝ)) *
            if tenCopyOut σ = u then 1 else 0 := by
  have hst : ValidState 4095 [(0, 1)] := by
    refine ⟨List.pairwise_singleton _ _, fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    simp [ValidMasks, unpack]
  have hf : ∀ K : ℕ, (∀ i : Fin 3, K.testBit (outerInc i).val) →
      ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {w : Fin 12 // K.testBit w.val} → Fin 12) =
        s₂.comap Subtype.val →
        (if s₁.comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0) =
          if s₂.comap outerInc = threeStateToSetoid u then 1 else 0 :=
    fun K hK s₁ s₂ h => fend_inv K hK u s₁ s₂ h
  obtain ⟨hV, he⟩ :=
    dp_claim j v (fun s => if s.comap outerInc = threeStateToSetoid u then 1 else 0)
    hf dpSchedule dpSchedule_good 4095 [(0, 1)] hst
  have hlast : lastKeep 4095 dpSchedule = 7 := rfl
  have hrun : runCond j.val v.val = dpSchedule.foldl (stepOp j v) [(0, 1)] := rfl
  have hall : ∀ k : Fin 10, k ∈ dpSchedule.map copyOf := by decide
  have hbot : codeToSetoid 0 = ⊥ := rfl
  rw [hrun]
  refine ⟨hlast ▸ hV, ?_⟩
  rw [he]
  simp only [evalList_cons_eq, evalList_nil_eq, add_zero, Nat.cast_one, one_mul]
  rw [hbot]
  exact dpPhi_all j v u _ hall

end Percolation.Influence.LowerBound
