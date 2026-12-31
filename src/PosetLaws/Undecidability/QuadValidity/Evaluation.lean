/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.ListPieces
public import PosetLaws.Undecidability.QuadValidity.Construction

/-!
# The values of the residuals and of the quadratic

Outline: GUIDE.md §6.8.

The forms of the display construction (`QuadValidity/Construction`), evaluated at a law `μ` on
`B 34`. The form of a list of terms has, times `2²²`, the value of the list on the nominal payload
laws `2²² μ(center k, ·)` (`eval_resForm`); the tag and neighbour residuals are differences of tag
masses and of payload means (`eval_tagRes`, `eval_nbRes`). So the quadratic of the instance `(S, h)`
is `h² ∑ r² - z²` (`oneNegSquare_instanceOf`). Both directions of the reduction read the residuals
through this module. For a small system all displays and registers that occur are below their bounds
(`lt_of_mem_dispRes`, `lt_of_getD_occs`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-! ### Values of lists of terms -/

section Values

variable (ν : ℕ → Cube 12 → ℝ)

@[simp] theorem lawVal_nil : lawVal ν [] = 0 := rfl

@[simp] theorem lawVal_cons (t : Term) (r : List Term) :
    lawVal ν (t :: r) = t.2.2 * evMass (ν t.1) t.2.1 + lawVal ν r := by
  simp [lawVal]

@[simp] theorem lawVal_append (r r' : List Term) :
    lawVal ν (r ++ r') = lawVal ν r + lawVal ν r' := by
  simp [lawVal]

@[simp] theorem lawVal_negR (r : List Term) : lawVal ν (negR r) = -lawVal ν r := by
  induction r with
  | nil => simp [negR]
  | cons t r ih => simp only [negR, List.map_cons, lawVal_cons] at ih ⊢; rw [ih]; push_cast; ring

@[simp] theorem lawVal_smulR (c : ℤ) (r : List Term) :
    lawVal ν (smulR c r) = c * lawVal ν r := by
  induction r with
  | nil => simp [smulR]
  | cons t r ih => simp only [smulR, List.map_cons, lawVal_cons] at ih ⊢; rw [ih]; push_cast; ring

theorem lawVal_flatMap {α : Type*} (l : List α) (f : α → List Term) :
    lawVal ν (l.flatMap f) = (l.map fun b => lawVal ν (f b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons, ih]

/-- The value depends only on the laws of the displays of the terms. -/
theorem lawVal_congr {ν' : ℕ → Cube 12 → ℝ} {r : List Term} (h : ∀ t ∈ r, ν t.1 = ν' t.1) :
    lawVal ν r = lawVal ν' r :=
  congrArg List.sum (List.map_congr_left fun t ht => by rw [h t ht])

/-- The comparison residual of register `i` at the payload `y`. -/
theorem lawVal_cmp (i : ℕ) (y : Cube 12) :
    lawVal ν ((cmpDisp i, atomEv y, 720 * 8 ^ 5) :: ((List.range 6).flatMap fun a =>
      (List.range 10).map fun j => (tabDisp i, monoEv a j, -(combCoeff y a j * 8 ^ (5 - a))))) =
      720 * 8 ^ 5 * ν (cmpDisp i) y - ∑ b ∈ range 6, ∑ j ∈ range 10,
        (combCoeff y b j : ℝ) * 8 ^ (5 - b) * evMass (ν (tabDisp i)) (monoEv b j) := by
  rw [lawVal_cons, evMass_atomEv, lawVal_flatMap, List.sum_map_range, sub_eq_add_neg,
    ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (by norm_num) (sum_congr rfl fun b _ => ?_)
  rw [lawVal, List.map_map, List.sum_map_range, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    neg_mul]

/-- The equation residual of equation `p`: the product gates of its quadratic terms, the register
pairs of its linear terms, and the constant times the gate output `x²`. -/
theorem lawVal_eqResOf {S : QuadSystem} {p : ℕ} (hp : p < S.length) :
    lawVal ν (eqResOf S p) =
      ((List.range S[p].1.length).map fun r => ((S[p].1.getD r (0, 0, 0)).1 : ℝ) *
        lawVal ν (outR (498 + occOffset S p + r))).sum +
      (S[p].2.1.map fun t => (t.1 : ℝ) * evMass (ν (regDisp t.2)) (pairEv 10 (t.2 % 10))).sum +
      S[p].2.2 * lawVal ν (outR 0) := by
  have hout (γ : ℕ) : lawVal ν (outR γ) = evMass (ν (gateDisp γ)) (gPH γ) := by
    simp [lawVal, outR]
  simp only [eqResOf, List.getD_eq_getElem _ _ hp, lawVal_append, hout]
  simp only [lawVal, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.sum_singleton]

end Values

/-! ### Evaluation of the forms -/

/-- The form of a term evaluates to its mass at the center of its display. -/
theorem eval_termForm (μ : Cube 34 → ℝ) (t : Term) :
    (termForm t).eval μ = t.2.2 * ∑ y ∈ evSet t.2.1, μ (join (center t.1) y) := by
  rw [termForm, LinForm.eval_map_const, sum_payList_filter, evSet]

/-- The form of a list of terms evaluates, times `2²²`, to its value on the nominal payload
laws. -/
theorem eval_resForm (μ : Cube 34 → ℝ) (r : List Term) :
    2 ^ 22 * (resForm r).eval μ = lawVal (nomLaw μ) r := by
  induction r with
  | nil => simp [resForm, LinForm.eval]
  | cons t r ih =>
    rw [resForm, List.flatMap_cons, LinForm.eval_append, eval_termForm μ, ← resForm,
      mul_add, ih, lawVal_cons, evMass]
    simp only [nomLaw, ← mul_sum]
    ring

/-! ### Bounds of the indices -/

/-- The scale indices of every pair (the default `(0, 0)` included) are below `4`. -/
theorem scalePair_lt (p : ℕ) : (scalePair p).1 < 4 ∧ (scalePair p).2 < 4 := by
  unfold scalePair
  rcases p with _ | _ | _ | _ | _ | _ | p <;> simp

theorem scalePair_fst_lt_snd {p : ℕ} (hp : p < 6) :
    (scalePair p).1 < (scalePair p).2 ∧ (scalePair p).2 < 4 := by
  have key : ∀ p < 6, (scalePair p).1 < (scalePair p).2 ∧ (scalePair p).2 < 4 := by decide
  exact key p hp

theorem exists_scalePair {s s' : ℕ} (h : s < s') (hs' : s' < 4) :
    ∃ p < 6, scalePair p = (s, s') := by
  have key : ∀ s' < 4, ∀ s < s', ∃ p < 6, scalePair p = (s, s') := by decide
  exact key s' hs' s h

/-- The displays of the gates are displays. -/
theorem gateDisp_lt {γ : ℕ} (hγ : γ < 1044) : gateDisp γ < numDisplays := by
  unfold gateDisp numDisplays
  omega

/-! ### The quadratic term occurrences -/

theorem length_occs_le {S : QuadSystem} (hS : S.Small) : (occs S).length ≤ 455 := by
  rw [occs, List.length_flatMap]
  exact ((QuadSystem.small_iff S).1 hS).2

/-- The registers of every quadratic term occurrence of a small system (the default `(0, 0, 0)`
included) are below `475`. -/
theorem lt_of_getD_occs {S : QuadSystem} (hS : S.Small) (o : ℕ) :
    ((occs S).getD o (0, 0, 0)).2.1 < 475 ∧ ((occs S).getD o (0, 0, 0)).2.2 < 475 := by
  by_cases ho : o < (occs S).length
  · obtain ⟨q, hq, ht⟩ := List.mem_flatMap.1 (List.getD_eq_getElem _ _ ho ▸ List.getElem_mem ho)
    exact (((QuadSystem.small_iff S).1 hS).1 q hq).1 _ ht
  · rw [List.getD_eq_default _ _ (not_lt.1 ho)]
    simp

/-- Occurrence `r` of equation `p` is occurrence `occOffset S p + r` of the system. -/
theorem getD_occs_occOffset {S : QuadSystem} {p r : ℕ} (hp : p < S.length)
    (hr : r < S[p].1.length) :
    occOffset S p + r < (occs S).length ∧
      (occs S).getD (occOffset S p + r) (0, 0, 0) = S[p].1.getD r (0, 0, 0) :=
  List.getD_flatMap_offset (·.1) (0, 0, 0) hp hr

/-! ### Bounds of the display residuals -/

/-- Every term of every residual of `L` has display below `1260`. -/
private def InRange (L : List (List Term)) : Prop := ∀ r ∈ L, ∀ t ∈ r, t.1 < 1260

private theorem InRange.append {L L' : List (List Term)} (h : InRange L) (h' : InRange L') :
    InRange (L ++ L') :=
  fun r hr => (List.mem_append.1 hr).elim (h r) (h' r)

private theorem InRange.flatMap {α : Type*} {l : List α} {f : α → List (List Term)}
    (h : ∀ a ∈ l, InRange (f a)) : InRange (l.flatMap f) := fun r hr => by
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
  exact h a ha r hr

/-- The bounds of the terms of a gate, from those of its inputs. -/
private theorem inRange_gateRes {γ : ℕ} (hγ : γ < 1044) {a b : List Term} {β : ℤ}
    (ha : ∀ t ∈ a, t.1 < 1260) (hb : ∀ t ∈ b, t.1 < 1260) : InRange (gateRes γ a b β) := by
  have hD : gateDisp γ < 1260 := by rw [gateDisp]; omega
  simp only [InRange, gateRes, negR, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, hD, true_and]
  exact ⟨ha, ha, hb⟩

private theorem outR_inRange {γ : ℕ} (hγ : γ < 1044) : ∀ t ∈ outR γ, t.1 < 1260 := by
  simp only [outR, gateDisp, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  omega

private theorem vR_inRange {i : ℕ} (hi : i < 475) : ∀ t ∈ vR i, t.1 < 1260 := by
  simp only [vR, regDisp, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  omega

private theorem chainR_inRange {k : ℕ} (hk : k < 16) : ∀ t ∈ chainR k, t.1 < 1260 := by
  rcases k with _ | k
  · simp [chainR, xR, xDisp]
  · exact outR_inRange (by omega)

private theorem inRange_fixedRes : InRange fixedRes := by
  rw [fixedRes]
  refine InRange.append (InRange.append (InRange.append (InRange.append (InRange.append
    (InRange.append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · simp only [InRange, regRes, nReg, xDisp, regDisp, List.forall_mem_append,
      List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons, List.mem_range,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun g hg => by omega, fun i hi => by omega⟩
  · exact InRange.flatMap fun k hk =>
      inRange_gateRes (by simp at hk; omega) (chainR_inRange (by simpa using hk))
        (chainR_inRange (by simpa using hk))
  · refine InRange.flatMap fun p hp => inRange_gateRes (by simp at hp; omega) (outR_inRange ?_)
      (outR_inRange ?_) <;> have := scalePair_lt p <;> omega
  · exact InRange.append (inRange_gateRes (by norm_num) (chainR_inRange (k := 0) (by norm_num))
      (outR_inRange (by norm_num))) (by simpa [InRange] using outR_inRange (by norm_num))
  · refine InRange.flatMap fun i hi =>
      InRange.append (inRange_gateRes (by simp [nReg] at hi; omega) ?_ ?_) ?_
    all_goals simp only [InRange, aR, vR, xR, smulR, outR, tabDisp,
      regDisp, xDisp, gateDisp, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals simp [nReg] at hi; omega
  · refine InRange.flatMap fun i hi => ?_
    have h49 : 49 + i < 1260 := by simp [nReg] at hi; omega
    simp only [InRange, tabResOf, negR, scaleR, outR, tabDisp,
      gateDisp, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
      List.forall_mem_cons, List.mem_range, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, true_and, and_self, h49]
    exact ⟨fun j _ => by omega, fun p _ => by omega⟩
  · refine InRange.flatMap fun i hi => ?_
    simp only [InRange, cmpResOf, cmpDisp, tabDisp,
      List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons, List.mem_range]
    simp [nReg] at hi
    exact fun _ _ => ⟨by omega, fun _ _ _ _ => by omega⟩

private theorem inRange_prodRes {S : QuadSystem} (hS : S.Small) : InRange (prodRes S) := by
  refine InRange.flatMap fun o ho => ?_
  have := length_occs_le hS
  have hr := lt_of_getD_occs hS o
  exact inRange_gateRes (by simp at ho; omega) (vR_inRange hr.1) (vR_inRange hr.2)

private theorem inRange_eqRes {S : QuadSystem} (hS : S.Small) : InRange (eqRes S) := by
  simp only [InRange, eqRes, List.forall_mem_map, List.mem_range]
  intro p hp
  have := length_occs_le hS
  have hQ := ((QuadSystem.small_iff S).1 hS).1 _ (List.getElem_mem hp)
  simp only [eqResOf, List.getD_eq_getElem _ _ hp, gateDisp, regDisp, List.forall_mem_append,
    List.forall_mem_map, List.mem_range, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨fun r hr => ?_, fun t ht => ?_⟩, by norm_num⟩
  · have := (getD_occs_occOffset hp hr).1
    omega
  · have := hQ.2 t ht
    omega

/-- Every term of every display residual of a small system lies on a display. -/
theorem lt_of_mem_dispRes {S : QuadSystem} (hS : S.Small) {r : List Term} (hr : r ∈ dispRes S)
    {t : Term} (ht : t ∈ r) : t.1 < numDisplays := by
  rw [dispRes] at hr
  exact InRange.append (InRange.append inRange_fixedRes (inRange_prodRes hS)) (inRange_eqRes hS)
    r hr t ht

/-! ### The tag and neighbour residuals, `Z`, and the quadratic -/

private theorem eval_tagForm (μ : Cube 34 → ℝ) (b : Cube 22) :
    LinForm.eval ((payList.map fun y => (join b y, (1 : ℤ))) ++
      payList.map fun y => (join (fun _ => false) y, (-1 : ℤ))) μ =
      tagMass μ b - tagMass μ (fun _ => false) := by
  simp only [LinForm.eval_append, LinForm.eval_map_const, sum_payList_map, tagMass]
  push_cast
  ring

/-- Every tag pattern has a tag residual: its total mass minus that of the bottom pattern. -/
theorem eval_tagRes (μ : Cube 34 → ℝ) (b : Cube 22) :
    ∃ L ∈ tagRes, L.eval μ = tagMass μ b - tagMass μ (fun _ => false) :=
  ⟨_, List.mem_map.2 ⟨b, by simp [tagList], rfl⟩, eval_tagForm μ b⟩

private theorem eval_nbForm (μ : Cube 34 → ℝ) (k : ℕ) (i : Fin 22) (j : Fin 12) :
    LinForm.eval (((payList.filter fun y => y j).map fun y => (join (center k) y, (1 : ℤ))) ++
      (payList.filter fun y => y j).map fun y => (join (flipTag (center k) i) y, (-1 : ℤ))) μ =
      (payloadMean μ (center k) j - payloadMean μ (flipTag (center k) i) j) / 2 ^ 22 := by
  simp only [LinForm.eval_append, LinForm.eval_map_const, payloadMean, sum_payList_filter]
  push_cast
  ring

/-- Every center, tag direction and payload bit has a neighbour residual. -/
theorem eval_nbRes (μ : Cube 34 → ℝ) {k : ℕ} (hk : k < numDisplays) (i : Fin 22) (j : Fin 12) :
    ∃ L ∈ nbRes, L.eval μ =
      (payloadMean μ (center k) j - payloadMean μ (flipTag (center k) i) j) / 2 ^ 22 :=
  ⟨_, List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_flatMap.2
    ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩⟩, eval_nbForm μ k i j⟩

/-- The residuals of `tagRes` and `nbRes` are among those of `eval_tagRes` and `eval_nbRes`. -/
theorem mem_tagRes_nbRes {L : LinForm (Cube 34)} (hL : L ∈ tagRes ++ nbRes) :
    (∃ b : Cube 22, ∀ μ, L.eval μ = tagMass μ b - tagMass μ (fun _ => false)) ∨
      ∃ k < numDisplays, ∃ (i : Fin 22) (j : Fin 12), ∀ μ, L.eval μ =
        (payloadMean μ (center k) j - payloadMean μ (flipTag (center k) i) j) / 2 ^ 22 := by
  simp only [tagRes, nbRes, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hL
  rcases hL with ⟨b, -, rfl⟩ | ⟨k, hk, i, -, j, -, rfl⟩
  · exact .inl ⟨b, fun μ => eval_tagForm μ b⟩
  · exact .inr ⟨k, hk, i, j, fun μ => eval_nbForm μ k i j⟩

/-- The form `Z` has nonnegative coefficients. -/
theorem zForm_nonneg : ∀ t ∈ zForm, 0 ≤ t.2 := by
  simp [zForm, resForm, outR, termForm]

/-- `Z` reads the output of gate `15`. -/
theorem eval_zForm (μ : Cube 34 → ℝ) :
    zForm.eval μ = ∑ y ∈ evSet (gPH 15), μ (join (center (gateDisp 15)) y) := by
  rw [zForm, resForm, outR, List.flatMap_singleton, eval_termForm μ]
  simp

private theorem list_sum_map_mul_sq {α : Type*} (rs : List α) (c : ℝ) (f : α → ℝ) :
    (rs.map fun a => (c * f a) ^ 2).sum = c ^ 2 * (rs.map fun a => f a ^ 2).sum := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    ring

private theorem oneNegSquare_pair_map_smul {σ : Type*} (rs : List (LinForm σ))
    (z : LinForm σ) (h : ℕ) (μ : σ → ℝ) :
    oneNegSquare (rs.map (LinForm.smul h), z) μ =
      (h : ℝ) ^ 2 * (rs.map fun L => L.eval μ ^ 2).sum - z.eval μ ^ 2 := by
  rw [oneNegSquare_def, List.map_map]
  dsimp only [Function.comp_def]
  have hcongr : (rs.map fun x => (LinForm.smul (↑h) x).eval μ ^ 2) =
      rs.map fun L => ((h : ℝ) * L.eval μ) ^ 2 :=
    List.map_congr_left fun L _ => by rw [LinForm.eval_smul, Int.cast_natCast]
  rw [hcongr, list_sum_map_mul_sq]

/-- The quadratic of the instance is `h² ∑ r² - z²`. -/
theorem oneNegSquare_instanceOf (S : QuadSystem) (h : ℕ) (μ : Cube 34 → ℝ) :
    oneNegSquare (instanceOf S h) μ =
      (h : ℝ) ^ 2 * ((residuals S).map fun L => L.eval μ ^ 2).sum - zForm.eval μ ^ 2 := by
  rw [instanceOf]
  exact oneNegSquare_pair_map_smul (residuals S) zForm h μ

end PosetLaws.Undecidability
