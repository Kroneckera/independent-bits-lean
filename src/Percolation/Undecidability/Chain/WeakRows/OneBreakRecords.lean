/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Defs

/-!
# Reindexing the one-break comparison law

See `GUIDE.md` §10. Fix the break location and the two local hit sets. The remaining
configuration is a matrix of independent Bernoulli bits, and its restrictions separate by
probe. Split each column at the break and sum its admissible words.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Transport a record indicator between predicates with independently chosen decisions. -/
lemma record_ite_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) (a b : ℝ) : @ite ℝ P dP a b = @ite ℝ Q dQ a b :=
  @ite_cond_congr ℝ P Q dP dQ a b (propext h)

private theorem compIntactWeight_eq_prod (S : SerialStage (Fin 6)) (H : Finset (Fin 6)) :
    S.compIntactWeight (.intact H) =
      ∏ p : Fin 6, if p ∈ H then S.hitProb p else S.missProb p := by
  rw [SerialStage.compIntactWeight, ← prod_mul_prod_compl H
    (fun p => if p ∈ H then S.hitProb p else S.missProb p)]
  congr 1
  · exact prod_congr rfl fun p hp => by simp [hp]
  · exact prod_congr rfl fun p hp => by simp [mem_compl.1 hp]

/-- Reindex intact outcomes by the Boolean hit word of each probe. -/
theorem sum_intact_stages_prod_probes (C : SerialChain (Fin 6))
    (U : Finset (Fin C.len)) (Φ : Fin 6 → ({z : Fin C.len // z ∈ U} → Bool) → Prop)
    {dH : DecidablePred fun H : {z : Fin C.len // z ∈ U} → Finset (Fin 6) =>
      ∀ p : Fin 6, Φ p fun z => decide (p ∈ H z)}
    {dΦ : ∀ p, DecidablePred (Φ p)} :
    ∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
        (@ite ℝ (∀ p : Fin 6, Φ p fun z => decide (p ∈ H z)) (dH H)
          (∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))) 0) =
      ∏ p : Fin 6, ∑ b : {z : Fin C.len // z ∈ U} → Bool,
        (@ite ℝ (Φ p b) (dΦ p b)
          (∏ z : {z : Fin C.len // z ∈ U},
            if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p) 0) := by
  let _ : ∀ p, DecidablePred (Φ p) := dΦ
  let e : ({z : Fin C.len // z ∈ U} → Finset (Fin 6)) ≃
      (Fin 6 → ({z : Fin C.len // z ∈ U} → Bool)) :=
    { toFun := fun H p z => decide (p ∈ H z)
      invFun := fun B z => univ.filter fun p => B p z = true
      left_inv := fun H => funext fun z => by ext p; simp
      right_inv := fun B => funext fun p => funext fun z => by simp }
  have h1 : ∀ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
      ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z)) =
      ∏ p : Fin 6, ∏ z : {z : Fin C.len // z ∈ U},
        if e H p z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p := by
    intro H
    simp only [compIntactWeight_eq_prod]
    rw [prod_comm]
    refine prod_congr rfl fun p _ => prod_congr rfl fun z _ => ?_
    simp [e]
  have hstep : (∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
      @ite ℝ (∀ p : Fin 6, Φ p fun z => decide (p ∈ H z)) (dH H)
        (∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))) 0) =
      ∑ B : Fin 6 → ({z : Fin C.len // z ∈ U} → Bool),
        if ∀ p : Fin 6, Φ p (B p) then
          ∏ p : Fin 6, ∏ z : {z : Fin C.len // z ∈ U},
            if B p z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p
        else 0 :=
    Fintype.sum_equiv e _ _ fun H => by
      rw [h1 H]
      exact record_ite_congr Iff.rfl _ _
  rw [hstep, Fintype.prod_sum (fun p b =>
    @ite ℝ (Φ p b) (dΦ p b)
      (∏ z : {z : Fin C.len // z ∈ U},
        if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p) 0)]
  refine sum_congr rfl fun B _ => ?_
  by_cases hB : ∀ p : Fin 6, Φ p (B p)
  · split_ifs
    exact prod_congr rfl fun p _ => by simp [hB p]
  · split_ifs
    push Not at hB
    obtain ⟨p, hp⟩ := hB
    symm
    exact prod_eq_zero (mem_univ p) (by simp [hp])

/-- The mass of the all-false word is the product of miss probabilities. -/
theorem sum_bool_prod_none {α : Type*} [Fintype α] [DecidableEq α] (θ : α → ℝ) :
    ∑ b : α → Bool, (if ∀ a : α, b a = false then
      ∏ a : α, (if b a then θ a else 1 - θ a) else 0) = ∏ a : α, (1 - θ a) := by
  rw [sum_eq_single (fun _ => false)]
  · simp
  · intro b _ hne
    have hnot : ¬∀ a, b a = false := fun h => hne (funext h)
    simp [hnot]
  · intro h; exact absurd (mem_univ _) h

/-- The mass of words containing a hit is one minus the all-miss product. -/
theorem sum_bool_prod_some {α : Type*} [Fintype α] [DecidableEq α] (θ : α → ℝ) :
    ∑ b : α → Bool, (if ∃ a : α, b a = true then
      ∏ a : α, (if b a then θ a else 1 - θ a) else 0) = 1 - ∏ a : α, (1 - θ a) := by
  rw [eq_sub_iff_add_eq, ← sum_bool_prod_none θ, ← sum_add_distrib]
  refine Eq.trans ?_ (sum_bernWeight θ)
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : ∃ a, b a = true
  · have hn : ¬∀ a, b a = false := by
      obtain ⟨a, ha⟩ := hb
      exact fun h => Bool.false_ne_true ((h a).symm.trans ha)
    simp only [hb, hn, ↓reduceIte, add_zero, bernWeight]
  · have hn : ∀ a, b a = false := fun a => Bool.eq_false_iff.mpr fun h => hb ⟨a, h⟩
    rw [ite_eq_right hb, ite_eq_left hn, zero_add]; rfl

/-- Separate two disjoint groups of independent intact coordinates. -/
theorem sum_bool_split_disj {α : Type*} [DecidableEq α] {U U₁ U₂ : Finset α}
    (hU : U = U₁ ∪ U₂) (hdisj : Disjoint U₁ U₂) (θ : α → ℝ)
    (P₁ : ({a : α // a ∈ U₁} → Bool) → Prop) [DecidablePred P₁]
    (P₂ : ({a : α // a ∈ U₂} → Bool) → Prop) [DecidablePred P₂] :
    ∑ b : {a : α // a ∈ U} → Bool,
        (if P₁ (fun x => b ⟨x.val, hU ▸ mem_union_left U₂ x.property⟩) ∧
            P₂ (fun y => b ⟨y.val, hU ▸ mem_union_right U₁ y.property⟩) then
          ∏ z : {a : α // a ∈ U}, (if b z then θ z.val else 1 - θ z.val)
        else 0) =
      (∑ b₁ : {a : α // a ∈ U₁} → Bool, if P₁ b₁ then
          ∏ x : {a : α // a ∈ U₁}, (if b₁ x then θ x.val else 1 - θ x.val) else 0) *
      (∑ b₂ : {a : α // a ∈ U₂} → Bool, if P₂ b₂ then
          ∏ y : {a : α // a ∈ U₂}, (if b₂ y then θ y.val else 1 - θ y.val) else 0) := by
  subst hU
  let eIdx : {a : α // a ∈ U₁} ⊕ {a : α // a ∈ U₂} ≃ {a : α // a ∈ U₁ ∪ U₂} :=
    { toFun := Sum.elim (fun x => ⟨x.val, mem_union_left U₂ x.property⟩)
        (fun y => ⟨y.val, mem_union_right U₁ y.property⟩)
      invFun := fun z =>
        if hz : z.val ∈ U₁ then Sum.inl ⟨z.val, hz⟩
        else Sum.inr ⟨z.val, (mem_union.1 z.property).resolve_left hz⟩
      left_inv := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · simp [ha]
        · have hn : a ∉ U₁ := disjoint_right.1 hdisj ha
          simp [hn]
      right_inv := fun ⟨a, ha⟩ => by by_cases h1 : a ∈ U₁ <;> simp [h1] }
  let eFun : ({a : α // a ∈ U₁ ∪ U₂} → Bool) ≃
      (({a : α // a ∈ U₁} → Bool) × ({a : α // a ∈ U₂} → Bool)) :=
    (Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eFun _ _ fun b => ?_
  have h1 : (eFun b).1 = fun x => b ⟨x.val, mem_union_left U₂ x.property⟩ := rfl
  have h2 : (eFun b).2 = fun y => b ⟨y.val, mem_union_right U₁ y.property⟩ := rfl
  rw [h1, h2]
  have hprod : ∏ z : {a : α // a ∈ U₁ ∪ U₂}, (if b z then θ z.val else 1 - θ z.val) =
      (∏ x : {a : α // a ∈ U₁},
        if b ⟨x.val, mem_union_left U₂ x.property⟩ then θ x.val else 1 - θ x.val) *
      (∏ y : {a : α // a ∈ U₂},
        if b ⟨y.val, mem_union_right U₁ y.property⟩ then θ y.val else 1 - θ y.val) := by
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_sum_type]
    rfl
  by_cases hp1 : P₁ (fun x => b ⟨x.val, mem_union_left U₂ x.property⟩) <;>
    by_cases hp2 : P₂ (fun y => b ⟨y.val, mem_union_right U₁ y.property⟩) <;>
    simp only [hp1, hp2, and_self, and_true, and_false, ↓reduceIte, hprod, mul_zero, zero_mul]

open scoped Classical in
/-- Integrate the two broken-stage hit sets against the original edge law. -/
theorem sum_compBreakWeight_mul (S : SerialStage (Fin 6))
    (G : Finset (Fin 6) → Finset (Fin 6) → ℝ) :
    ∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
        S.compBreakWeight (.broken Ls Rs none) * G Ls Rs =
      bernExp S.bias fun ω =>
        if ω ∈ S.breakEvent then
          G (univ.filter fun p => ω ∈ S.hitEvent false p)
            (univ.filter fun p => ω ∈ S.hitEvent true p)
        else 0 := by
  have hpt : ∀ ω, (if ω ∈ S.breakEvent then
        G (univ.filter fun p => ω ∈ S.hitEvent false p)
          (univ.filter fun p => ω ∈ S.hitEvent true p)
      else 0) =
      ∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
        G Ls Rs * (if ω ∈ S.breakEvent ∧ (univ.filter fun p => ω ∈ S.hitEvent false p) = Ls ∧
            (univ.filter fun p => ω ∈ S.hitEvent true p) = Rs then 1 else 0) := by
    intro ω
    by_cases hb : ω ∈ S.breakEvent
    · simp only [hb, ↓reduceIte, true_and, ite_and, mul_ite, mul_one, mul_zero]
      simp
    · simp [hb]
  rw [bernExp_congr S.bias hpt, bernExp_finset_sum]
  refine sum_congr rfl fun Ls _ => ?_
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun Rs _ => ?_
  rw [bernExp_const_mul, bernExp_ite_one, SerialStage.compBreakWeight, mul_comm]

open scoped Classical in
/-- Parameterize a single break by its two hit sets and the intact outcomes. -/
theorem sum_one_break_records (C : SerialChain (Fin 6)) (s : Fin C.len)
    (P : (Fin C.len → StageOutcome (Fin 6)) → Prop) [DecidablePred P] :
    let U : Finset (Fin C.len) := univ.erase s
    let mkRec (Ls Rs : Finset (Fin 6)) (H : {z : Fin C.len // z ∈ U} → Finset (Fin 6))
        (z : Fin C.len) : StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧ P r then
        C.compLayer 1 r
      else 0) =
    ∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
      (C.stages s).compBreakWeight (.broken Ls Rs none) *
        ∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
          if P (mkRec Ls Rs H) then
            ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))
          else 0 := by
  intro U mkRec
  set S_rec : Finset (Fin C.len → StageOutcome (Fin 6)) :=
    univ.filter fun r => (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r
  have h1 : (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧ P r then
        C.compLayer 1 r else 0) =
      ∑ r ∈ S_rec, if P r then C.compLayer 1 r else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hA : (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r <;>
      by_cases hP : P r <;> simp [hA, hP]
  have hcomp_mk : ∀ Ls Rs H, C.compLayer 1 (mkRec Ls Rs H) =
      (C.stages s).compBreakWeight (.broken Ls Rs none) *
        ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z)) := by
    intro Ls Rs H
    have hfilt : (univ.filter fun z : Fin C.len => (mkRec Ls Rs H z).isBroken = true) =
        {s} := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton, mkRec]
      by_cases hz : z = s <;> simp [hz, StageOutcome.isBroken]
    simp only [SerialChain.compLayer, hfilt, card_singleton, ↓reduceIte]
    rw [← mul_prod_erase univ _ (mem_univ s)]
    congr 1
    · simp [mkRec, StageOutcome.isBroken]
    · rw [← prod_coe_sort U]
      refine prod_congr rfl fun z _ => ?_
      have hne : z.val ≠ s := (mem_erase.1 z.property).1
      simp [mkRec, hne, StageOutcome.isBroken]
  rw [h1]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  refine sum_nbij
    (fun x : (Finset (Fin 6) × Finset (Fin 6)) ×
        ({z : Fin C.len // z ∈ U} → Finset (Fin 6)) => mkRec x.1.1 x.1.2 x.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨Ls, Rs⟩, H⟩ _
    simp only [S_rec, mem_filter, mem_univ, true_and]
    refine ⟨fun z => by by_cases hz : z = s <;> simp [mkRec, hz, StageOutcome.isBroken],
      fun z => by by_cases hz : z = s <;> simp [mkRec, hz]⟩
  · rintro ⟨⟨L1, R1⟩, H1⟩ _ ⟨⟨L2, R2⟩, H2⟩ _ hEq
    have hsEq := congrFun hEq s
    simp only [mkRec, ↓reduceDIte, StageOutcome.broken.injEq, and_true] at hsEq
    have hHEq : H1 = H2 := funext fun z => by
      have hz := congrFun hEq z.val
      have hne : z.val ≠ s := (mem_erase.1 z.property).1
      simp only [mkRec, hne, ↓reduceDIte, StageOutcome.intact.injEq] at hz
      exact hz
    rcases hsEq with ⟨rfl, rfl⟩
    rw [hHEq]
  · intro r hr
    obtain ⟨hbrk, hfp⟩ := (mem_filter.1 hr).2
    have hs_brk : (r s).isBroken = true := by simp [hbrk s]
    cases hrs : r s with
    | intact _ => simp [hrs, StageOutcome.isBroken] at hs_brk
    | broken Ls Rs fp =>
      cases fp with
      | some e => have := hfp s; simp [hrs] at this
      | none =>
        let H : {z : Fin C.len // z ∈ U} → Finset (Fin 6) := fun z =>
          match r z.val with | .intact A => A | .broken _ _ _ => ∅
        refine ⟨((Ls, Rs), H), by simp, ?_⟩
        funext z
        by_cases hz : z = s
        · subst hz; simp [mkRec, hrs]
        · have hnb : (r z).isBroken = false := by simp [hbrk z, hz]
          cases hrz : r z with
          | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
          | intact A =>
            dsimp only [mkRec, H]
            simp only [hz, ↓reduceDIte, hrz]
  · rintro ⟨⟨Ls, Rs⟩, H⟩ _
    by_cases hP : P (mkRec Ls Rs H) <;> simp [hP, hcomp_mk]

/-- The required intact hit word for one probe at a specified break. -/
def oneBreakProbePred (C : SerialChain (Fin 6)) (s : Fin C.len) (side : Bool)
    (T : Finset (Fin 2)) (L R : Finset (Fin 4)) (Ls Rs : Finset (Fin 6))
    (p : Fin 6) (f : {z : Fin C.len // z ∈ univ.erase s} → Bool) : Prop :=
  if hp : p.val < 4 then
    let i : Fin 4 := ⟨p.val, hp⟩
    (((∃ z : {z // z ∈ univ.erase s}, z.val < s ∧ f z = true) ∨ p ∈ Ls) ↔ i ∈ L) ∧
    (((∃ z : {z // z ∈ univ.erase s}, s < z.val ∧ f z = true) ∨ p ∈ Rs) ↔ i ∈ R)
  else
    let sc : Fin 2 := ⟨p.val - 4, by omega⟩
    if side then
      ((∀ z : {z // z ∈ univ.erase s}, z.val < s → f z = false) ∧ p ∉ Ls) ∧
      (sc ∉ T → (∀ z : {z // z ∈ univ.erase s}, s < z.val → f z = false) ∧ p ∉ Rs)
    else
      ((∀ z : {z // z ∈ univ.erase s}, s < z.val → f z = false) ∧ p ∉ Rs) ∧
      (sc ∉ T → (∀ z : {z // z ∈ univ.erase s}, z.val < s → f z = false) ∧ p ∉ Ls)

/-- The segment constraints are the conjunction of the probe constraints. -/
theorem comp_one_break_Phi_iff (C : SerialChain (Fin 6)) (s : Fin C.len) (side : Bool)
    (T : Finset (Fin 2)) (L R : Finset (Fin 4)) (Ls Rs : Finset (Fin 6))
    (H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6)) :
    let mkRec (z : Fin C.len) : StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)
    ((∀ i : Fin 4, weakProbe i ∈ leftSegHits mkRec s ↔ i ∈ L) ∧
     (∀ i : Fin 4, weakProbe i ∈ rightSegHits mkRec s ↔ i ∈ R) ∧
     (∀ sc : Fin 2,
       if side then screenProbe sc ∉ leftSegHits mkRec s ∧
           (sc ∉ T → screenProbe sc ∉ rightSegHits mkRec s)
       else screenProbe sc ∉ rightSegHits mkRec s ∧
           (sc ∉ T → screenProbe sc ∉ leftSegHits mkRec s))) ↔
    (∀ p : Fin 6, oneBreakProbePred C s side T L R Ls Rs p fun z => decide (p ∈ H z)) := by
  intro mkRec
  have hL_hit : ∀ p : Fin 6, p ∈ leftSegHits mkRec s ↔
      (∃ z : {z // z ∈ univ.erase s}, z.val < s ∧ p ∈ H z) ∨ p ∈ Ls := by
    intro p
    simp only [leftSegHits, mem_filter, mem_univ, true_and, mkRec, ↓reduceDIte]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨z, hzs, hz⟩
      simp only [hzs.ne, ↓reduceDIte] at hz
      exact ⟨⟨z, mem_erase.2 ⟨hzs.ne, mem_univ z⟩⟩, hzs, hz⟩
    · rintro ⟨z, hzs, hz⟩; exact ⟨z.val, hzs, by simp [hzs.ne, hz]⟩
  have hR_hit : ∀ p : Fin 6, p ∈ rightSegHits mkRec s ↔
      (∃ z : {z // z ∈ univ.erase s}, s < z.val ∧ p ∈ H z) ∨ p ∈ Rs := by
    intro p
    simp only [rightSegHits, mem_filter, mem_univ, true_and, mkRec, ↓reduceDIte]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨z, hsz, hz⟩
      simp only [hsz.ne', ↓reduceDIte] at hz
      exact ⟨⟨z, mem_erase.2 ⟨hsz.ne', mem_univ z⟩⟩, hsz, hz⟩
    · rintro ⟨z, hsz, hz⟩; exact ⟨z.val, hsz, by simp [hsz.ne', hz]⟩
  constructor
  · rintro ⟨h1, h2, h3⟩ p; dsimp only [oneBreakProbePred]
    by_cases hp : p.val < 4
    · simp only [hp, ↓reduceDIte]
      let i : Fin 4 := ⟨p.val, hp⟩
      have hpeq : weakProbe i = p := Fin.ext rfl
      have h1' := h1 i; have h2' := h2 i
      rw [hpeq] at h1' h2'
      rw [hL_hit] at h1'; rw [hR_hit] at h2'
      simpa only [decide_eq_true_eq] using And.intro h1' h2'
    · simp only [hp, ↓reduceDIte]
      let sc : Fin 2 := ⟨p.val - 4, by omega⟩
      have hpeq : screenProbe sc = p := by ext; simp [screenProbe, sc]; omega
      have h3' := h3 sc
      rw [hpeq] at h3'
      cases side <;>
        simpa only [hL_hit, hR_hit, not_or, not_exists, not_and, decide_eq_false_iff_not,
          Bool.false_eq_true, ↓reduceIte] using h3'
  · intro hΦ
    refine ⟨fun i => ?_, fun i => ?_, fun sc => ?_⟩
    · have h1 := hΦ (weakProbe i)
      have hlt : (weakProbe i).val < 4 := i.isLt
      have hidx : (⟨(weakProbe i).val, hlt⟩ : Fin 4) = i := Fin.ext rfl
      simp only [oneBreakProbePred, hlt, ↓reduceDIte, hidx, decide_eq_true_eq] at h1
      simpa only [hL_hit] using h1.1
    · have h1 := hΦ (weakProbe i)
      have hlt : (weakProbe i).val < 4 := i.isLt
      have hidx : (⟨(weakProbe i).val, hlt⟩ : Fin 4) = i := Fin.ext rfl
      simp only [oneBreakProbePred, hlt, ↓reduceDIte, hidx, decide_eq_true_eq] at h1
      simpa only [hR_hit] using h1.2
    · have h1 := hΦ (screenProbe sc)
      have hlt : ¬(screenProbe sc).val < 4 := by simp [screenProbe]
      have hidx : (⟨(screenProbe sc).val - 4, by omega⟩ : Fin 2) = sc := by
        ext; simp [screenProbe]
      simp only [oneBreakProbePred, hlt, ↓reduceDIte, hidx] at h1
      cases side <;>
        simpa only [hL_hit, hR_hit, not_or, not_exists, not_and, decide_eq_false_iff_not,
          Bool.false_eq_true, ↓reduceIte] using h1

open scoped Classical in
/-- A weak probe contributes its two miss factors and its hit odds. -/
theorem comp_one_break_wk_factor (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (Ls Rs : Finset (Fin 6)) (i : Fin 4) :
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    let a (k : Fin 4) : ℝ := (1 - Q_L (weakProbe k)) / (Q_L (weakProbe k) * h)
    let b (k : Fin 4) : ℝ := (1 - Q_R (weakProbe k)) / (Q_R (weakProbe k) * h)
    (∑ f : {z : Fin C.len // z ∈ univ.erase s} → Bool,
      if oneBreakProbePred C s side T L R Ls Rs (weakProbe i) f then
        ∏ z : {z : Fin C.len // z ∈ univ.erase s},
          if f z then (C.stages z.val).hitProb (weakProbe i)
          else (C.stages z.val).missProb (weakProbe i)
      else 0) =
    if i ∈ L then
      if weakProbe i ∉ Rs then
        Q_L (weakProbe i) * Q_R (weakProbe i) * h *
          (a i + (if weakProbe i ∈ Ls then 1 else 0) / h)
      else 0
    else if i ∈ R then
      if weakProbe i ∉ Ls then
        Q_L (weakProbe i) * Q_R (weakProbe i) * h *
          (b i + (if weakProbe i ∈ Rs then 1 else 0) / h)
      else 0
    else
      if weakProbe i ∉ Ls ∧ weakProbe i ∉ Rs then Q_L (weakProbe i) * Q_R (weakProbe i)
      else 0 := by
  intro Q_L Q_R a b
  set U_L : Finset (Fin C.len) := univ.filter (· < s)
  set U_R : Finset (Fin C.len) := univ.filter (s < ·)
  have hU_eq : univ.erase s = U_L ∪ U_R := by
    ext z; simp only [U_L, U_R, mem_erase, mem_univ, and_true,
      mem_union, mem_filter, true_and]; exact ne_iff_lt_or_gt
  have hU_disj : Disjoint U_L U_R := disjoint_left.2 fun z h1 h2 =>
    lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have hQL_pos : 0 < Q_L (weakProbe i) := prod_pos fun z _ => C.missProb_pos z _
  have hQR_pos : 0 < Q_R (weakProbe i) := prod_pos fun z _ => C.missProb_pos z _
  have hprod_QL : (∏ x : {z : Fin C.len // z ∈ U_L}, (1 - (C.stages x.val).hitProb (weakProbe i))) =
      Q_L (weakProbe i) := prod_coe_sort U_L fun z => 1 - (C.stages z).hitProb (weakProbe i)
  have hprod_QR : (∏ y : {z : Fin C.len // z ∈ U_R}, (1 - (C.stages y.val).hitProb (weakProbe i))) =
      Q_R (weakProbe i) := prod_coe_sort U_R fun z => 1 - (C.stages z).hitProb (weakProbe i)
  have hlt : (weakProbe i).val < 4 := i.isLt
  have hidx : (⟨(weakProbe i).val, hlt⟩ : Fin 4) = i := Fin.ext rfl
  have hΦ_eq : ∀ f : {z : Fin C.len // z ∈ univ.erase s} → Bool,
      oneBreakProbePred C s side T L R Ls Rs (weakProbe i) f ↔
        (((∃ x : {z // z ∈ U_L}, f ⟨x.val, hU_eq ▸ mem_union_left U_R x.property⟩ = true) ∨
            weakProbe i ∈ Ls) ↔ i ∈ L) ∧
        (((∃ y : {z // z ∈ U_R}, f ⟨y.val, hU_eq ▸ mem_union_right U_L y.property⟩ = true) ∨
            weakProbe i ∈ Rs) ↔ i ∈ R) := by
    intro f; simp only [oneBreakProbePred, hlt, ↓reduceDIte, hidx]
    refine and_congr (iff_congr (or_congr ⟨?_, ?_⟩ Iff.rfl) Iff.rfl)
      (iff_congr (or_congr ⟨?_, ?_⟩ Iff.rfl) Iff.rfl)
    · rintro ⟨z, hzs, hbz⟩; exact ⟨⟨z.val, mem_filter.2 ⟨mem_univ _, hzs⟩⟩, hbz⟩
    · rintro ⟨x, hbx⟩; exact ⟨⟨x.val, hU_eq ▸ mem_union_left U_R x.property⟩,
        (mem_filter.1 x.property).2, hbx⟩
    · rintro ⟨z, hsz, hbz⟩; exact ⟨⟨z.val, mem_filter.2 ⟨mem_univ _, hsz⟩⟩, hbz⟩
    · rintro ⟨y, hby⟩; exact ⟨⟨y.val, hU_eq ▸ mem_union_right U_L y.property⟩,
        (mem_filter.1 y.property).2, hby⟩
  simp only [hΦ_eq, SerialStage.missProb]
  refine (sum_bool_split_disj hU_eq hU_disj (fun z => (C.stages z).hitProb (weakProbe i))
    (fun bL => ((∃ x, bL x = true) ∨ weakProbe i ∈ Ls) ↔ i ∈ L)
    (fun bR => ((∃ y, bR y = true) ∨ weakProbe i ∈ Rs) ↔ i ∈ R)).trans ?_
  have hL_eval : (∑ bL : {z : Fin C.len // z ∈ U_L} → Bool,
      if (((∃ x, bL x = true) ∨ weakProbe i ∈ Ls) ↔ i ∈ L) then
        ∏ x : {z : Fin C.len // z ∈ U_L},
          if bL x then (C.stages x.val).hitProb (weakProbe i)
          else 1 - (C.stages x.val).hitProb (weakProbe i) else 0) =
      if i ∈ L then (if weakProbe i ∈ Ls then 1 else 1 - Q_L (weakProbe i))
      else (if weakProbe i ∉ Ls then Q_L (weakProbe i) else 0) := by
    by_cases hiL : i ∈ L <;> by_cases hLs : weakProbe i ∈ Ls
    · simp only [hiL, hLs, or_true, ↓reduceIte]
      exact sum_bernWeight (fun x : {z // z ∈ U_L} => (C.stages x.val).hitProb (weakProbe i))
    · simp only [hiL, hLs, or_false, iff_true, ↓reduceIte, ← hprod_QL]
      exact sum_bool_prod_some (fun x : {z // z ∈ U_L} => (C.stages x.val).hitProb (weakProbe i))
    · simp [hiL, hLs]
    · simp only [hiL, hLs, or_false, iff_false, not_exists, Bool.not_eq_true, not_false_eq_true,
        ↓reduceIte, ← hprod_QL]
      exact sum_bool_prod_none (fun x : {z // z ∈ U_L} => (C.stages x.val).hitProb (weakProbe i))
  have hR_eval : (∑ bR : {z : Fin C.len // z ∈ U_R} → Bool,
      if (((∃ y, bR y = true) ∨ weakProbe i ∈ Rs) ↔ i ∈ R) then
        ∏ y : {z : Fin C.len // z ∈ U_R},
          if bR y then (C.stages y.val).hitProb (weakProbe i)
          else 1 - (C.stages y.val).hitProb (weakProbe i) else 0) =
      if i ∈ R then (if weakProbe i ∈ Rs then 1 else 1 - Q_R (weakProbe i))
      else (if weakProbe i ∉ Rs then Q_R (weakProbe i) else 0) := by
    by_cases hiR : i ∈ R <;> by_cases hRs : weakProbe i ∈ Rs
    · simp only [hiR, hRs, or_true, ↓reduceIte]
      exact sum_bernWeight (fun y : {z // z ∈ U_R} => (C.stages y.val).hitProb (weakProbe i))
    · simp only [hiR, hRs, or_false, iff_true, ↓reduceIte, ← hprod_QR]
      exact sum_bool_prod_some (fun y : {z // z ∈ U_R} => (C.stages y.val).hitProb (weakProbe i))
    · simp [hiR, hRs]
    · simp only [hiR, hRs, or_false, iff_false, not_exists, Bool.not_eq_true, not_false_eq_true,
        ↓reduceIte, ← hprod_QR]
      exact sum_bool_prod_none (fun y : {z // z ∈ U_R} => (C.stages y.val).hitProb (weakProbe i))
  rw [hL_eval, hR_eval]
  by_cases hiL : i ∈ L
  · have hiR : i ∉ R := disjoint_left.1 hLR hiL
    simp only [hiL, hiR, ↓reduceIte]
    by_cases hRs : weakProbe i ∈ Rs
    · simp [hRs]
    · simp only [hRs, not_false_eq_true, ↓reduceIte]
      by_cases hLs : weakProbe i ∈ Ls <;> simp only [hLs, ↓reduceIte, a] <;>
        field_simp [hQL_pos.ne', hh.ne'] <;> ring
  · by_cases hiR : i ∈ R
    · simp only [hiL, hiR, ↓reduceIte]
      by_cases hLs : weakProbe i ∈ Ls
      · simp [hLs]
      · simp only [hLs, not_false_eq_true, ↓reduceIte]
        by_cases hRs : weakProbe i ∈ Rs <;> simp only [hRs, ↓reduceIte, b] <;>
          field_simp [hQR_pos.ne', hh.ne'] <;> ring
    · simp only [hiL, hiR, ↓reduceIte]
      by_cases hLs : weakProbe i ∈ Ls <;> by_cases hRs : weakProbe i ∈ Rs <;> simp [hLs, hRs]

end Percolation.BondChain
