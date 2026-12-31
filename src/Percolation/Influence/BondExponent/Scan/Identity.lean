/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.Influence.BondExponent.Scan.Step
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra

/-!
# Change of intensity for a stopped component search

Splitting at the first mark of the next edge gives the Bernoulli recursion at the new
intensity. The single induction works at every discovery cap and for any nonnegative
payoff on the reached set. See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.BondExponent

open Clock

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

namespace Scan

private theorem hit_integral {a t : ℝ} (ha : 0 ≤ a) (ht : t < 1) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a * Real.exp (-a * x)) *
      (ENNReal.ofReal (Real.exp (t * (a * max 0 x)) * (1 - t)) * c)) =
      ENNReal.ofReal (1 - Real.exp (-((1 - t) * a))) * c := by
  have hu := sub_pos.mpr ht
  have h : 0 ≤ 1 - Real.exp (-((1 - t) * a)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le ha)))
  calc
    _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a * Real.exp (-(1 - t) * a * x)) *
        (ENNReal.ofReal (1 - t) * c) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [max_eq_right hx.1.le, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc,
        ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_pos _).le), mul_assoc a, ← Real.exp_add]
      rw [show -a * x + t * (a * x) = -(1 - t) * a * x by ring]
    _ = _ := by
      rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc),
        setLIntegral_exp_Ioo hu ha, neg_mul, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h hu.le),
        div_mul_cancel₀ _ hu.ne']

private theorem split_weight {r : E → ℝ} (hr : ∀ i, 0 ≤ r i) (e : E) {t : ℝ} (ht : t < 1)
    {F H : List (E × ℝ) → ℝ≥0∞} (hF : ∀ w w', w.Perm w' → F w = F w')
    (hH : ∀ w w', w.Perm w' → H w = H w')
    (hmF : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun s : Fin m → ℝ => F (List.ofFn fun i => (π i, s i)))
    (hmH : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun s : Fin m → ℝ => H (List.ofFn fun i => (π i, s i)))
    (hfin : poissonLIntegral (Function.update r e 0) H ≠ ⊤) :
    poissonLIntegral r (fun w =>
      let w' := w.filter fun p => decide (p.1 ≠ e)
      if wordOccupied w e then
        ENNReal.ofReal (Real.exp (t * (r e * max 0 (wordMinMark e w))) * (1 - t)) * H w'
      else ENNReal.ofReal (Real.exp (t * r e)) * F w') =
        ENNReal.ofReal (Real.exp (-((1 - t) * r e))) *
          poissonLIntegral (Function.update r e 0) F +
        ENNReal.ofReal (1 - Real.exp (-((1 - t) * r e))) *
          poissonLIntegral (Function.update r e 0) H := by
  let A := fun w => ENNReal.ofReal (Real.exp (t * r e)) * F w
  let B := fun x w => ENNReal.ofReal (Real.exp (t * (r e * max 0 x)) * (1 - t)) * H w
  refine (poissonLIntegral_split_edge_min hr e (Φ0 := A) (Φ1 := B)
    (fun w w' h => congrArg (_ * ·) (hF w w' h))
    (fun x w w' h => congrArg (_ * ·) (hH w w' h))
    (fun m π => measurable_const.mul (hmF m π)) (fun m π => Measurable.mul ?_
      ((hmH m π).comp measurable_snd))).trans ?_
  · exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul
        (measurable_const.max measurable_fst)))).mul measurable_const)
  · unfold A B
    simp_rw [poissonLIntegral_const_mul _ ENNReal.ofReal_ne_top]
    rw [hit_integral (hr e) ht _ hfin, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -r e + t * r e = -((1 - t) * r e) by ring]


variable (G : Network V E) (eqv : Setoid V) (r : E → ℝ) (t : ℝ) (f : Finset V → ℝ)

private noncomputable def value (n k : ℕ) (S : Finset V) (D : Finset E) (w : List (E × ℝ)) : ℝ :=
  let z := run G eqv (wordOccupied w) n k S D
  f z.reached * prefixLikelihood t (length r w z.queried) z.hits

private noncomputable def weight (n k : ℕ) (S : Finset V) (D : Finset E) (w : List (E × ℝ)) :
    ℝ≥0∞ := ENNReal.ofReal (value G eqv r t f n k S D w)

private theorem weight_perm (n k : ℕ) (S : Finset V) (D : Finset E) (w w' : List (E × ℝ))
    (h : w.Perm w') : weight G eqv r t f n k S D w = weight G eqv r t f n k S D w' := by
  simp only [weight, value, length, wordOccupied_perm h, wordMinMark_perm _ h]

private theorem measurable_value (n k : ℕ) (S : Finset V) (D : Finset E)
    (m : ℕ) (π : Fin m → E) : Measurable fun s : Fin m → ℝ =>
      value G eqv r t f n k S D (List.ofFn fun i => (π i, s i)) := by
  simp only [value, wordOccupied_ofFn, prefixLikelihood]
  exact measurable_const.mul ((Real.measurable_exp.comp
    (measurable_const.mul (continuous_length r π _).measurable)).mul measurable_const)

private theorem measurable_weight (n k : ℕ) (S : Finset V) (D : Finset E)
    (m : ℕ) (π : Fin m → E) : Measurable fun s : Fin m → ℝ =>
      weight G eqv r t f n k S D (List.ofFn fun i => (π i, s i)) :=
  ENNReal.measurable_ofReal.comp (measurable_value G eqv r t f n k S D m π)

private theorem weight_drop (n k : ℕ) (S : Finset V) (D : Finset E) (w : List (E × ℝ)) (e : E) :
    weight G eqv r t f n k S (insert e D) (w.filter fun p => decide (p.1 ≠ e)) =
      weight G eqv r t f n k S (insert e D) w := by
  have ho : run G eqv (wordOccupied (w.filter fun p => decide (p.1 ≠ e))) n k S (insert e D) =
      run G eqv (wordOccupied w) n k S (insert e D) := by
    refine run_congr G eqv n k S fun i hi => ?_
    have hne : i ≠ e := fun h => hi (mem_insert.mpr (.inl h))
    simp only [wordOccupied, decide_eq_decide]
    refine exists_congr fun p => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hne⟩, h.2⟩⟩
  simp only [weight, value, ho]
  have hlen : length r (w.filter fun p => decide (p.1 ≠ e))
      (run G eqv (wordOccupied w) n k S (insert e D)).queried =
      length r w (run G eqv (wordOccupied w) n k S (insert e D)).queried := by
    refine sum_congr rfl fun i hi => ?_
    have hne : i ≠ e := fun h => run_fresh G eqv (wordOccupied w) n k S (insert e D) i
      (mem_insert.mpr (.inl h)) hi
    have hm : wordMinMark i (w.filter fun p => decide (p.1 ≠ e)) = wordMinMark i w := by
      unfold wordMinMark
      rw [List.filter_filter]
      congr 1
      exact List.filter_congr fun p _ => by by_cases h : p.1 = i <;> simp [h, hne]
    rw [hm]
  rw [hlen]

open Classical in
private theorem weight_step (n k : ℕ) (S : Finset V) (D : Finset E) {e : E}
    (he : nextEdge G S D = some e) (ht : t < 1) (w : List (E × ℝ)) :
    weight G eqv r t f (n + 1) (k + 1) S D w =
      let w' := w.filter fun p => decide (p.1 ≠ e)
      if wordOccupied w e then
        ENNReal.ofReal (Real.exp (t * (r e * max 0 (wordMinMark e w))) * (1 - t)) *
          weight G eqv r t f n k (scanExpand G eqv S e) (insert e D) w'
      else ENNReal.ofReal (Real.exp (t * r e)) *
        weight G eqv r t f n (k + 1) S (insert e D) w' := by
  classical
  dsimp only
  rw [weight_drop, weight_drop]
  have hq := fun j T => run_fresh G eqv (wordOccupied w) n j T (insert e D) e (mem_insert_self ..)
  unfold weight value
  rw [run, he]
  dsimp only
  split
  · simp only [prefixLikelihood, length, sum_insert (hq k _), pow_succ, mul_add, Real.exp_add]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.le))]
    congr 1
    ac_rfl
  · rename_i hn
    have hm : wordMinMark e w = 1 := by
      have h : w.filter (fun p => decide (p.1 = e)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun p hp hd => hn (decide_eq_true ⟨p, hp, of_decide_eq_true hd⟩)
      rw [wordMinMark, h, List.foldr_nil]
    simp only [prefixLikelihood, length, sum_insert (hq (k + 1) _), hm, max_eq_right zero_le_one,
      mul_one, mul_add, Real.exp_add]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    ac_rfl

variable {r t f}

open Classical in
private theorem bern_step (p : E → ℝ) (n k : ℕ) (S : Finset V) (D : Finset E)
    {e : E} (he : nextEdge G S D = some e) :
    bernExp p (fun ω => f (run G eqv ω (n + 1) (k + 1) S D).reached) =
      (1 - p e) * bernExp p (fun ω => f (run G eqv ω n (k + 1) S (insert e D)).reached) +
      p e * bernExp p (fun ω =>
        f (run G eqv ω n k (scanExpand G eqv S e) (insert e D)).reached) := by
  have hi (ω : E → Bool) (b : Bool) (j : ℕ) (T : Finset V) :
      run G eqv (Function.update ω e b) n j T (insert e D) = run G eqv ω n j T (insert e D) :=
    run_congr G eqv n j T fun i h => Function.update_of_ne
      (fun he' => h (mem_insert.mpr (.inl he'))) _ _
  rw [bernExp_split _ _ e, add_comm]
  simp only [run, he, Function.update_self, ↓reduceIte, Bool.false_eq_true, hi]

private theorem integral_weight (hr : ∀ i, 0 ≤ r i) (ht : t < 1) (hf : ∀ S, 0 ≤ f S)
    (n k : ℕ) (S : Finset V) (D : Finset E) {q : E → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqr : ∀ i ∉ D, q i = r i) :
    poissonLIntegral q (weight G eqv r t f n k S D) =
      ENNReal.ofReal (bernExp (rateBias fun i => (1 - t) * r i)
        (fun ω => f (run G eqv ω n k S D).reached)) := by
  classical
  have stop (n k : ℕ) (S : Finset V) (D : Finset E) (q : E → ℝ) (hq : ∀ i, 0 ≤ q i)
      (h : ∀ ω, run G eqv ω n k S D = ⟨S, 0, ∅⟩) :
      poissonLIntegral q (weight G eqv r t f n k S D) =
      ENNReal.ofReal (bernExp (rateBias fun i => (1 - t) * r i)
        (fun ω => f (run G eqv ω n k S D).reached)) := by
    unfold weight
    simp only [value, h, length, sum_empty, prefixLikelihood, mul_zero, Real.exp_zero,
      pow_zero, mul_one, poissonLIntegral_const hq, bernExp_const]
  have hp := isBias_rateBias (fun i => mul_nonneg (sub_nonneg.mpr ht.le) (hr i))
  induction n generalizing k S D q with
  | zero => exact stop _ _ _ _ q hq (fun _ => rfl)
  | succ n ih =>
    cases k with
    | zero => exact stop _ _ _ _ q hq (fun _ => rfl)
    | succ k =>
      cases he : nextEdge G S D with
      | none => exact stop _ _ _ _ q hq (fun _ => by rw [run, he])
      | some e =>
        have hqe := hqr e (nextEdge_some G he).1
        have hq' : ∀ i, 0 ≤ Function.update q e 0 i := by
          intro i
          rw [Function.update_apply]
          split <;> [exact le_rfl; exact hq _]
        have hqr' : ∀ i ∉ insert e D, Function.update q e 0 i = r i := by
          intro i hi
          simp only [mem_insert, not_or] at hi
          rw [Function.update_of_ne hi.1, hqr i hi.2]
        have hhit := ih k (scanExpand G eqv S e) (insert e D) hq' hqr'
        have hmiss := ih (k + 1) S (insert e D) hq' hqr'
        have hsplit := split_weight hq e ht
          (weight_perm G eqv r t f n (k + 1) S (insert e D))
          (weight_perm G eqv r t f n k (scanExpand G eqv S e) (insert e D))
          (fun _ _ => measurable_weight ..) (fun _ _ => measurable_weight ..)
          (by rw [hhit]; exact ENNReal.ofReal_ne_top)
        rw [hqe, hhit, hmiss] at hsplit
        rw [bern_step G eqv _ n k S D he, funext (weight_step G eqv r t f n k S D he ht), hsplit]
        have h0 : 0 ≤ 1 - Real.exp (-((1 - t) * r e)) := (hp e).1
        simp only [rateBias_apply, sub_sub_cancel]
        rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (bernExp_nonneg hp fun _ => hf _))
            (mul_nonneg h0 (bernExp_nonneg hp fun _ => hf _)),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul h0]

/-- For any discovery budget, tilting the observed prefix changes the law of its reached set
as if all rates had been multiplied by `1 - t`. -/
theorem markedPoissonExp_search (hr : ∀ i, 0 ≤ r i) (v : V) (k : ℕ) (ht0 : 0 ≤ t) (ht : t < 1)
    (hf : ∀ S, 0 ≤ f S) :
    markedPoissonExp r (fun _ π s _ =>
      let z := search G eqv (occupied π) v k
      f z.reached * prefixLikelihood t (length r (List.ofFn fun i => (π i, s i)) z.queried)
        z.hits) =
      bernExp (rateBias fun i => (1 - t) * r i) (fun ω => f (search G eqv ω v k).reached) := by
  classical
  let S := univ.filter fun w => eqv v w
  let F := value G eqv r t f (Fintype.card E) k S ∅
  let M := univ.sup' univ_nonempty f
  have hM (T : Finset V) : f T ≤ M := le_sup' f (mem_univ T)
  have hM0 := (hf S).trans (hM S)
  have hu := sub_nonneg.mpr ht.le
  have hF0 (w) : 0 ≤ F w := mul_nonneg (hf _)
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hu _))
  have hF (w) : F w ≤ M * Real.exp (t * ∑ e, r e) := by
    unfold F value prefixLikelihood
    exact mul_le_mul (hM _) ((mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ hu (sub_le_self _ ht0))).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (length_mem hr w _).2 ht0)))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hu _)) hM0
  have h := markedPoissonExp_eq_toReal_poissonLIntegral hr
    (mul_nonneg hM0 (Real.exp_pos _).le) hF0 hF
    (measurable_value G eqv r t f (Fintype.card E) k S ∅)
  rw [← markedPoissonExp_swap_su r (fun _ π s => F (List.ofFn fun i => (π i, s i))),
    show (fun w => ENNReal.ofReal (F w)) = weight G eqv r t f (Fintype.card E) k S ∅ from rfl,
    integral_weight G eqv hr ht hf _ _ _ _ hr (fun _ _ => rfl),
    ENNReal.toReal_ofReal (bernExp_nonneg (isBias_rateBias (fun i => mul_nonneg hu (hr i)))
      (fun _ => hf _))] at h
  simpa only [search, S, F, value, wordOccupied_ofFn] using h

end Scan

open Classical in
/-- Changing intensity for a component payoff requires only the likelihood on the intervals
actually inspected by the loop-skipping search. -/
theorem markedPoissonExp_bondScanLikelihood_eq {G : Network V E} (hG : G.IsBond) (eqv : Setoid V)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (v : V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {f : Finset V → ℝ} (hf0 : ∀ S, 0 ≤ f S) :
    markedPoissonExp r (fun _ π s _ =>
        f (univ.filter fun w : V => (eqv ⊔ G.conn (occupied π)) v w) *
          bondScanLikelihood G eqv r π s v t) =
      bernExp (rateBias fun e => (1 - t) * r e)
        (fun ω => f (univ.filter fun w : V => (eqv ⊔ G.conn ω) v w)) := by
  simpa only [bondScanLikelihood, bondCompRank, bondScanRate, (Scan.search_full hG eqv _ v).1,
    (Scan.search_full hG eqv _ v).2] using
    Scan.markedPoissonExp_search G eqv hr v (Fintype.card E) ht0 ht1 hf0

end Percolation.Influence.BondExponent
