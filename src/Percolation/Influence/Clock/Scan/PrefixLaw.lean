/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Scan.Prefix
public import Percolation.Tools.Probability.ArrivalShift
public import Percolation.Tools.Probability.MarkedPoisson.Superpose

/-!
# Exact law of an adaptively scanned prefix

On one edge, use the marked arrival count and the independent residual sequence. For a hit,
conditioning on the first wait and mark reduces the law to that for the shorter road. For a
miss, feed the residual sequence to the next edge. Superposition adds the lengths put aside
when an edge is retired after its first hit.

See `GUIDE.md` §11.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- Split off the first wait and the first uniform mark, leaving independent tails. -/
theorem lintegral_heads {v : ℝ} (hv : 0 < v)
    {H : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hm : Measurable (Function.uncurry H)) :
    (∫⁻ W, ∫⁻ M, H W M ∂unitSeqLaw ∂expSeqLaw v) =
      ∫⁻ w, ∫⁻ m : Fin 1 → ℝ, ∫⁻ W, ∫⁻ M, H (consSeq w W) (consSeq (m 0) M)
        ∂unitSeqLaw ∂expSeqLaw v ∂unitCubeMeas 1 ∂expMeasure v := by
  have : IsProbabilityMeasure (expSeqLaw v) := isProbabilityMeasure_expSeqLaw hv
  have h := lintegral_expSeqLaw_cons hv (G := fun w W =>
    ∫⁻ M, H (consSeq w W) M ∂unitSeqLaw) (hm.lintegral_prod_right'.comp measurable_consSeq)
  simp only [consSeq_self] at h
  rw [h]
  refine lintegral_congr fun w => ?_
  have hs (W : ℕ → ℝ) : (∫⁻ M, H (consSeq w W) M ∂unitSeqLaw) =
      ∫⁻ m : Fin 1 → ℝ, ∫⁻ M, H (consSeq w W) (consSeq (m 0) M) ∂unitSeqLaw ∂unitCubeMeas 1 := by
    have hm₀ : Measurable fun p : (Fin 1 → ℝ) × (ℕ → ℝ) => p.1 0 := by fun_prop
    have hm' := lintegral_shiftMarks 1 (Ψ := fun m M => H (consSeq w W) (consSeq (m 0) M))
      (hm.comp ((measurable_const (a := consSeq w W)).prodMk
        (measurable_consSeq.comp (hm₀.prodMk measurable_snd))))
    have hs' (M : ℕ → ℝ) : consSeq (restrictFin 1 M 0) (shiftMarks 1 M) = M := by
      have ht : shiftMarks 1 M = fun i => M (i + 1) := funext fun i => by simp [add_comm]
      rw [ht]; exact consSeq_self M
    simpa only [hs'] using hm'
  simp_rw [hs]
  have hm₀ : Measurable fun p : ((ℕ → ℝ) × (Fin 1 → ℝ)) × (ℕ → ℝ) => p.1.2 0 := by fun_prop
  have hm' : Measurable fun p : ((ℕ → ℝ) × (Fin 1 → ℝ)) × (ℕ → ℝ) =>
      H (consSeq w p.1.1) (consSeq (p.1.2 0) p.2) :=
    hm.comp ((measurable_consSeq.comp
      ((measurable_const (a := w)).prodMk measurable_fst.fst)).prodMk
      (measurable_consSeq.comp (hm₀.prodMk measurable_snd)))
  exact lintegral_lintegral_swap hm'.lintegral_prod_right'.aemeasurable

private theorem ae_head {v : ℝ} (hv : 0 < v) (L : ℝ) :
    ∀ᵐ w ∂expMeasure v, 0 < w ∧ w ≠ L := by
  have hpos : ∀ᵐ w ∂expMeasure v, 0 < w := by
    rw [← map_eval_expSeqLaw hv 0]
    refine (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ioi).2 ?_
    exact (ae_expSeqLaw_pos hv).mono fun W hW => hW 0
  have hne : ∀ᵐ w ∂expMeasure v, w ≠ L := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton L)
  exact hpos.and hne

private theorem count_cons_hit {L w : ℝ} (hw : 0 < w) (h : w < L) {W : ℕ → ℝ}
    (hW : GoodSeq W) :
    countIn L (consSeq w W) = countIn (L - w) W + 1 := by
  have hc := (countIn_eq_iff hW (sub_nonneg.mpr h.le) _).mp rfl
  apply countIn_eq_of_mem
  · rintro (_ | i) <;> simp only [consSeq_zero, consSeq_succ]
    · exact hw
    · exact hW.1 _
  rw [waitSum_consSeq_succ, waitSum_consSeq_succ]
  exact ⟨add_comm w _ ▸ le_sub_iff_add_le.mp hc.1, by
    rw [add_comm w]; exact sub_lt_iff_lt_add.mp hc.2⟩

variable {E : Type*}

/-- The marks on an edge, except that on an empty edge the unused sequences are passed
directly to the continuation `D`. -/
private noncomputable def roadTest (e : E) (L : ℝ) (F : List (E × ℝ) → ℝ≥0∞)
    (D : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞) (W M : ℕ → ℝ) : ℝ≥0∞ :=
  if countIn L W = 0 then D (shiftAfter L W) (shiftMarks (countIn L W) M)
  else F (List.ofFn fun i : Fin (countIn L W) => (e, M i))

private theorem measurable_roadTest (e : E) (L : ℝ) {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ n : ℕ, Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (e, u i)))
    {D : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) :
    Measurable (Function.uncurry (roadTest e L F D)) := by
  let A := fun (p : (ℕ → ℝ) × (ℕ → ℝ)) (n : ℕ) =>
    if n = 0 then D (shiftAfter L p.1) (shiftMarks n p.2)
    else F (List.ofFn fun i : Fin n => (e, p.2 i))
  have hm : Measurable (Function.uncurry A) := by
    refine measurable_from_prod_countable_left fun n => ?_
    by_cases hn : n = 0
    · simp only [A, Function.uncurry_apply_pair, hn, ↓reduceIte]
      exact hD.comp (((measurable_shiftAfter L).comp measurable_fst).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply (0 + i)).comp measurable_snd))
    · simp only [A, Function.uncurry_apply_pair, hn, ↓reduceIte]
      exact (hF n).comp (Measurable.of_eval fun i =>
        (measurable_pi_apply i.val).comp measurable_snd)
  exact hm.comp (measurable_id.prodMk ((measurable_countIn L).comp measurable_fst))

variable [Fintype E] [DecidableEq E]

private theorem singleton_integral (e : E) (a : ℝ) (F : List (E × ℝ) → ℝ≥0∞) :
    poissonLIntegral (fun f => if f = e then a else 0) F =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-a) * a ^ n / n.factorial) *
        ∫⁻ u : Fin n → ℝ, F (List.ofFn fun i => (e, u i)) ∂unitCubeMeas n := by
  unfold poissonLIntegral
  refine tsum_congr fun n => ?_
  rw [sum_eq_single (fun _ : Fin n => e)]
  · simp only [sum_ite_eq', mem_univ, ↓reduceIte, prod_const, card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
  · intro π _ hπ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hπ
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), ENNReal.ofReal_zero, zero_mul]
  · exact fun h => (h (mem_univ _)).elim

private theorem roadTest_law (e : E) {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ n : ℕ, Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (e, u i)))
    {D : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hD : Measurable (Function.uncurry D))
    (h₀ : F [] = ∫⁻ W, ∫⁻ M, D W M ∂unitSeqLaw ∂expSeqLaw v) :
    poissonLIntegral (fun f => if f = e then v * L else 0) F =
      ∫⁻ W, ∫⁻ M, roadTest e L F D W M ∂unitSeqLaw ∂expSeqLaw v := by
  have : IsProbabilityMeasure (expSeqLaw v) := isProbabilityMeasure_expSeqLaw hv
  let Φ := fun (n : ℕ) (u : Fin n → ℝ) (W M : ℕ → ℝ) =>
    if n = 0 then D W M else F (List.ofFn fun i => (e, u i))
  have hΦ : ∀ n : ℕ, Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) =>
      Φ n p.1 p.2.1 p.2.2 := by
    intro n
    by_cases hn : n = 0
    · simp only [Φ, hn, ↓reduceIte]; exact hD.comp measurable_snd
    · simp only [Φ, hn, ↓reduceIte]; exact (hF n).comp measurable_fst
  refine Eq.trans (singleton_integral e (v * L) F) ?_
  refine Eq.trans ?_ (lintegral_countIn_shiftAfter_marks hv hL Φ hΦ).symm
  refine tsum_congr fun n => congrArg _ (lintegral_congr fun u => ?_)
  by_cases hn : n = 0
  · subst n; simpa only [Φ, ↓reduceIte, List.ofFn_zero] using h₀
  · simp only [Φ, hn, ↓reduceIte, lintegral_const, measure_univ, mul_one]

private theorem full_road (e : E) {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ n : ℕ, Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (e, u i))) :
    poissonLIntegral (fun f => if f = e then v * L else 0) F =
      ∫⁻ W, ∫⁻ M, F (List.ofFn fun i : Fin (countIn L W) => (e, M i))
        ∂unitSeqLaw ∂expSeqLaw v := by
  have : IsProbabilityMeasure (expSeqLaw v) := isProbabilityMeasure_expSeqLaw hv
  rw [roadTest_law e hv hL hF (D := fun _ _ => F []) measurable_const (by simp)]
  refine lintegral_congr fun W => lintegral_congr fun M => ?_
  unfold roadTest
  by_cases h : countIn L W = 0 <;> simp only [h, ↓reduceIte, List.ofFn_zero]


private theorem decision_law (e : E) {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i)))
    {H D : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hD : Measurable (Function.uncurry D))
    (h₀ : F [] = ∫⁻ W, ∫⁻ M, D W M ∂unitSeqLaw ∂expSeqLaw v)
    (hmiss : ∀ w, L < w → ∀ W M, H (consSeq w W) M = D (consSeq (w - L) W) M)
    (hhit : ∀ w, 0 < w → w < L → ∀ m : ℝ,
      poissonLIntegral (fun f => if f = e then v * (L - w) else 0) (fun l => F ((e, m) :: l)) =
        ∫⁻ W, ∫⁻ M, H (consSeq w W) (consSeq m M) ∂unitSeqLaw ∂expSeqLaw v) :
    poissonLIntegral (fun f => if f = e then v * L else 0) F =
      ∫⁻ W, ∫⁻ M, H W M ∂unitSeqLaw ∂expSeqLaw v := by
  have hm := fun n => hF n (fun _ => e)
  rw [roadTest_law e hv hL hm hD h₀, lintegral_heads hv (measurable_roadTest e L hm hD),
    lintegral_heads hv hH]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_head hv L] with w hw
  refine lintegral_congr fun m => ?_
  rcases hw.2.lt_or_gt with hit | miss
  · rw [← hhit w hw.1 hit (m 0), full_road e hv (sub_nonneg.mpr hit.le)
      (fun n => measurable_marks_cons hF e (m 0) n (fun _ => e))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_goodSeq hv] with W hW
    refine lintegral_congr fun M => ?_
    simp only [roadTest, count_cons_hit hw.1 hit hW, Nat.succ_ne_zero, ↓reduceIte,
      List.ofFn_succ, Fin.val_cast, Fin.val_zero, consSeq_zero, Fin.val_succ, consSeq_succ]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_expSeqLaw_pos hv] with W hW
    have hc : countIn L (consSeq w W) = 0 := by
      apply countIn_eq_of_mem
      · rintro (_ | i)
        · exact (consSeq_zero _ _).symm ▸ hw.1
        · simpa only [consSeq_succ] using hW i
      · simpa only [waitSum_succ, waitSum_zero, zero_add, consSeq_zero] using And.intro hL miss
    have hs : shiftAfter L (consSeq w W) = consSeq (w - L) W := by
      rw [shiftAfter_eq_of_count hc]
      funext i
      cases i <;> simp [waitSum_succ]
    refine lintegral_congr fun M => ?_
    have hz (A : ℕ → ℝ) : shiftMarks 0 A = A := funext fun i => by simp
    simp only [roadTest, hc, ↓reduceIte, hs, hmiss w miss, hz]


/-! ### The induction over the two budgets -/

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : Network V E) (eqv : Setoid V) (chooseNext : Finset V → Finset E → Option E)
  (allAtoms : Bool) (maxSteps : ℕ)

/-- Evaluate a marked test after scanning and completing both the unexamined lengths
and the lengths `x` already set aside. -/
noncomputable def scanTest (k s : ℕ) (v : ℝ) (r x : E → ℝ) (S : Finset V) (D : Finset E)
    (F : List (E × ℝ) → ℝ≥0∞) (W M : ℕ → ℝ) : ℝ≥0∞ :=
  let res := scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k s r S D W M
  poissonLIntegral (fun f => v * (res.2.1 f + x f)) (fun l => F (res.1 ++ l))

/-- The completed test is jointly measurable in the wait and mark sequences. -/
theorem measurable_scanTest (k s : ℕ) (v : ℝ) (r x : E → ℝ) (S : Finset V) (D : Finset E)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    Measurable (Function.uncurry
      (scanTest G eqv chooseNext allAtoms maxSteps k s v r x S D F)) := by
  refine measurable_scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k s S D
    (measurable_const (a := r)) measurable_fst measurable_snd
    (fun _ l q => poissonLIntegral (fun f => v * (q f + x f)) (fun w => F (l ++ w))) ?_
  intro n π u q hu hq
  refine measurable_poissonLIntegral (Measurable.of_eval fun f => measurable_const.mul
    (((measurable_pi_apply f).comp hq).add_const _)) fun m ρ => ?_
  exact measurable_marks_append hF π ρ (hu.comp measurable_fst) measurable_snd

private theorem split_road (e : E) {v : ℝ} (hv : 0 < v) {r x : E → ℝ}
    (hr : ∀ f, 0 ≤ r f) (hx : ∀ f, 0 ≤ x f) {L : ℝ} (hL : 0 ≤ L)
    {F : List (E × ℝ) → ℝ≥0∞} (hp : ∀ a b, List.Perm a b → F a = F b)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    poissonLIntegral (fun f => v * (Function.update r e L f + x f)) F =
      poissonLIntegral (fun f => if f = e then v * L else 0) fun l =>
        poissonLIntegral (fun f => v * (Function.update r e 0 f + x f)) fun w => F (l ++ w) := by
  have h₁ : ∀ f : E, 0 ≤ if f = e then v * L else 0 := by
    intro f; split <;> [exact mul_nonneg hv.le hL; exact le_rfl]
  have h₂ : ∀ f, 0 ≤ v * (Function.update r e 0 f + x f) := by
    intro f
    refine mul_nonneg hv.le (add_nonneg ?_ (hx f))
    rw [Function.update_apply]; split <;> [exact le_rfl; exact hr _]
  rw [← poissonLIntegral_superpose h₁ h₂ hp hm]
  congr 1
  funext f
  by_cases h : f = e <;> simp [h, mul_add]

/-- With separate arrival and retry budgets, the completed test has the Poisson mean
for the combined lengths `r + x`. -/
theorem scanTest_law {v : ℝ} (hv : 0 < v) (k s : ℕ) {r x : E → ℝ}
    (hr : ∀ f, 0 ≤ r f) (hx : ∀ f, 0 ≤ x f) (S : Finset V) (D : Finset E)
    {F : List (E × ℝ) → ℝ≥0∞} (hp : ∀ a b, List.Perm a b → F a = F b)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    poissonLIntegral (fun f => v * (r f + x f)) F =
      ∫⁻ W, ∫⁻ M, scanTest G eqv chooseNext allAtoms maxSteps k s v r x S D F W M
        ∂unitSeqLaw ∂expSeqLaw v := by
  have : IsProbabilityMeasure (expSeqLaw v) := isProbabilityMeasure_expSeqLaw hv
  induction k generalizing s r x S D F with
  | zero => simp [scanTest]
  | succ k ih =>
    induction s generalizing r D with
    | zero => simp [scanTest]
    | succ s retry =>
      cases hd : chooseNext S D with
      | none => simp only [scanTest, scanPrefixWithFuel_step, hd, List.nil_append,
          lintegral_const, measure_univ, mul_one]
      | some e =>
        have hs := split_road e hv hr hx (hr e) hp hm
        rw [Function.update_eq_self] at hs
        refine hs.trans (decision_law e hv (hr e) ?_
          (measurable_scanTest G eqv chooseNext allAtoms maxSteps _ _ _ _ _ _ _ hm)
          (measurable_scanTest G eqv chooseNext allAtoms maxSteps (k + 1) s v
            (Function.update r e 0) x S (insert e D) hm) ?_ ?_ ?_)
        · intro n π
          exact measurable_poissonLIntegral measurable_const fun m ρ =>
            measurable_marks_append hm π ρ measurable_fst measurable_snd
        · exact retry (r := Function.update r e 0) (fun f => by
            rw [Function.update_apply]; split <;> [exact le_rfl; exact hr _]) (insert e D)
        · intro w hw W M
          have he : Function.update (consSeq w W) 0 (w - r e) = consSeq (w - r e) W := by
            funext i
            cases i <;> simp
          simp only [scanTest, scanPrefixWithFuel_step G eqv chooseNext allAtoms maxSteps k s,
            hd, consSeq_zero,
            not_lt.mpr hw.le, ↓reduceIte, he]
        · intro w _ hw m
          let F' := fun l => F ((e, m) :: l)
          have hp' : ∀ a b, List.Perm a b → F' a = F' b :=
            fun _ _ h => hp _ _ (h.cons _)
          have hsub := sub_nonneg.mpr hw.le
          have hs' := split_road e hv hr hx hsub hp' (measurable_marks_cons hm e m)
          simp only [F'] at hs'
          refine hs'.symm.trans ?_
          let b := if allAtoms then r e - w else 0
          let y := fun f => (if allAtoms then 0 else if f = e then r e - w else 0) + x f
          have hb : ∀ f, 0 ≤ Function.update r e b f := by
            intro f
            rw [Function.update_apply]
            unfold b; split_ifs <;> first | exact hr _ | exact le_rfl | exact hsub
          have hy : ∀ f, 0 ≤ y f := by
            intro f
            refine add_nonneg ?_ (hx f)
            split_ifs <;> first | exact le_rfl | exact hsub
          have hsplit : (fun f => v * (Function.update r e (r e - w) f + x f)) =
              fun f => v * (Function.update r e b f + y f) := by
            funext f
            by_cases hf : f = e <;> cases allAtoms <;> simp [b, y, hf]
          rw [hsplit, ih maxSteps hb hy (scanExpand G eqv S e)
            (if allAtoms then D else insert e D) hp' (measurable_marks_cons hm e m)]
          refine lintegral_congr fun W => lintegral_congr fun M => ?_
          simp only [scanTest, scanPrefixWithFuel_step G eqv chooseNext allAtoms maxSteps k s,
            hd, consSeq_zero, hw, ↓reduceIte,
            consSeq_succ, b, y, F', List.cons_append, add_assoc]

/-- Completing the observed prefix by an independent marked Poisson word of the remaining
lengths gives the original law for every permutation-invariant measurable test. -/
theorem scanPrefix_poisson_law (k : ℕ) {v : ℝ} (hv : 0 < v) {r : E → ℝ} (hr : ∀ f, 0 ≤ r f)
    (reached : Finset V) (done : Finset E) {F : List (E × ℝ) → ℝ≥0∞}
    (hFperm : ∀ a b, List.Perm a b → F a = F b)
    (hFm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    poissonLIntegral (fun f => v * r f) F =
      ∫⁻ W, ∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral (fun f => v * res.2.1 f) (fun w => F (res.1 ++ w))
      ∂unitSeqLaw ∂expSeqLaw v := by
  simpa only [scanTest, scanPrefix, add_zero] using
    scanTest_law G eqv chooseNext allAtoms maxSteps hv k maxSteps hr
      (x := fun _ => 0) (fun _ => le_rfl) reached done hFperm hFm


/-! ### Interchanging independent completions -/

section Swap

omit [DecidableEq E]

private noncomputable def wordWeight (r : E → ℝ) (a : Σ n : ℕ, Fin n → E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ f, r f) / a.1.factorial) * ENNReal.ofReal (∏ i, r (a.2 i))

private theorem poisson_sigma (r : E → ℝ) (F : List (E × ℝ) → ℝ≥0∞) :
    poissonLIntegral r F = ∑' a : Σ n : ℕ, Fin n → E, wordWeight r a *
      ∫⁻ u : Fin a.1 → ℝ, F (List.ofFn fun i => (a.2 i, u i)) ∂unitCubeMeas a.1 := by
  rw [tsum_sigma']
  unfold poissonLIntegral
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => (mul_assoc _ _ _).symm

private theorem poisson_pair (r t : E → ℝ) {H : List (E × ℝ) → List (E × ℝ) → ℝ≥0∞}
    (hm : ∀ (m n : ℕ) (π : Fin m → E) (ρ : Fin n → E),
      Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
        H (List.ofFn fun i => (π i, p.1 i)) (List.ofFn fun j => (ρ j, p.2 j))) :
    poissonLIntegral r (fun l => poissonLIntegral t (H l)) =
      ∑' a : Σ n : ℕ, Fin n → E, ∑' b : Σ n : ℕ, Fin n → E, wordWeight r a * wordWeight t b *
        ∫⁻ u : Fin a.1 → ℝ, ∫⁻ w : Fin b.1 → ℝ,
          H (List.ofFn fun i => (a.2 i, u i)) (List.ofFn fun j => (b.2 j, w j))
        ∂unitCubeMeas b.1 ∂unitCubeMeas a.1 := by
  rw [poisson_sigma]
  refine tsum_congr fun a => ?_
  simp_rw [poisson_sigma t]
  rw [lintegral_tsum (fun b => ((hm a.1 b.1 a.2 b.2).lintegral_prod_right'.const_mul
    (wordWeight t b)).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [lintegral_const_mul _ (hm a.1 b.1 a.2 b.2).lintegral_prod_right', mul_assoc]

/-- Tonelli's theorem for two marked words. The test need not be symmetric in either word. -/
theorem poissonLIntegral_swap (r₁ r₂ : E → ℝ) {H : List (E × ℝ) → List (E × ℝ) → ℝ≥0∞}
    (hH_m : ∀ (m₁ m₂ : ℕ) (π₁ : Fin m₁ → E) (π₂ : Fin m₂ → E),
      Measurable fun p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) =>
        H (List.ofFn fun i => (π₁ i, p.1 i)) (List.ofFn fun j => (π₂ j, p.2 j))) :
    poissonLIntegral r₁ (fun w₁ => poissonLIntegral r₂ fun w₂ => H w₁ w₂) =
      poissonLIntegral r₂ (fun w₂ => poissonLIntegral r₁ fun w₁ => H w₁ w₂) := by
  rw [poisson_pair r₁ r₂ hH_m, poisson_pair r₂ r₁ (H := fun b a => H a b)
    (fun n m ρ π => (hH_m m n π ρ).comp measurable_swap), tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  rw [mul_comm (wordWeight r₁ a)]
  exact congrArg _ (lintegral_lintegral_swap (hH_m _ _ a.2 b.2).aemeasurable)

end Swap

end Percolation.Influence.Clock
