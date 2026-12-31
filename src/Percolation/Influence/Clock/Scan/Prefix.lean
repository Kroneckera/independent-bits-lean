/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Basic
public import Percolation.Tools.Probability.MarkedPoisson.Word

/-!
# Finite prefixes of an adaptive scan

The scan reads one wait per arrival, not per edge. An empty edge consumes part of the
current wait. After a hit we either keep scanning the edge or put its unused length aside
for the independent completion. The rule sees only the reached vertices and finished edges.

See `GUIDE.md` §11.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Add every initial class meeting the selected edge to the reached vertices. -/
noncomputable def scanExpand (G : Network V E) (eqv : Setoid V)
    (reached : Finset V) (e : E) : Finset V := by
  classical
  exact reached ∪ univ.filter fun z => ∃ u ∈ G.members e, eqv u z

/-- Membership after one expansion. -/
@[simp]
theorem mem_scanExpand (G : Network V E) (eqv : Setoid V) (reached : Finset V) (e : E) (z : V) :
    z ∈ scanExpand G eqv reached e ↔ z ∈ reached ∨ ∃ u ∈ G.members e, eqv u z := by
  simp [scanExpand]

variable [DecidableEq E] (G : Network V E) (eqv : Setoid V)
  (chooseNext : Finset V → Finset E → Option E)
  (allAtoms : Bool) (maxSteps : ℕ)

/-- Scan with a separate budget for the edges inspected before the next arrival.
A hit restores the full budget `maxSteps`; a miss keeps the residual wait. -/
noncomputable def scanPrefixWithFuel : ℕ → ℕ → (E → ℝ) → Finset V → Finset E →
    (ℕ → ℝ) → (ℕ → ℝ) → List (E × ℝ) × (E → ℝ) × Finset V
  | 0 => fun _ r S _ _ _ => ([], r, S)
  | k + 1 => Nat.rec (motive := fun _ => (E → ℝ) → Finset V → Finset E →
      (ℕ → ℝ) → (ℕ → ℝ) → List (E × ℝ) × (E → ℝ) × Finset V)
      (fun r S _ _ _ => ([], r, S)) fun _ retry r S D W M =>
        match chooseNext S D with
        | none => ([], r, S)
        | some e =>
          if W 0 < r e then
            let res := scanPrefixWithFuel k maxSteps
              (Function.update r e (if allAtoms then r e - W 0 else 0)) (scanExpand G eqv S e)
              (if allAtoms then D else insert e D) (fun i => W (i + 1)) (fun i => M (i + 1))
            ((e, M 0) :: res.1, (fun f => res.2.1 f +
              if allAtoms then 0 else if f = e then r e - W 0 else 0), res.2.2)
          else retry (Function.update r e 0) S (insert e D) (Function.update W 0 (W 0 - r e)) M

/-- No arrival budget means no observations. -/
@[simp]
theorem scanPrefixWithFuel_zero (s : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E)
    (W M : ℕ → ℝ) :
    scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps 0 s r S D W M = ([], r, S) := rfl

/-- An exhausted edge budget stops the scan. -/
@[simp]
theorem scanPrefixWithFuel_zero_fuel (k : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E)
    (W M : ℕ → ℝ) :
    scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) 0 r S D W M = ([], r, S) :=
  rfl

/-- A single decision of the scan, including the tie convention: a wait equal to the length
is passed to the next edge with residual zero. -/
theorem scanPrefixWithFuel_step (k s : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E)
    (W M : ℕ → ℝ) :
    scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) (s + 1) r S D W M =
      match chooseNext S D with
      | none => ([], r, S)
      | some e =>
        if W 0 < r e then
          let res := scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k maxSteps
            (Function.update r e (if allAtoms then r e - W 0 else 0)) (scanExpand G eqv S e)
            (if allAtoms then D else insert e D) (fun i => W (i + 1)) (fun i => M (i + 1))
          ((e, M 0) :: res.1, (fun f => res.2.1 f +
            if allAtoms then 0 else if f = e then r e - W 0 else 0), res.2.2)
        else scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) s
          (Function.update r e 0) S (insert e D) (Function.update W 0 (W 0 - r e)) M := rfl

/-- The first `k` marked arrivals, remaining lengths and final reached set. -/
noncomputable def scanPrefix (k : ℕ) :=
  scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k maxSteps

/-- The empty prefix leaves both the lengths and the reached set unchanged. -/
@[simp]
theorem scanPrefix_zero (r : E → ℝ) (S : Finset V) (D : Finset E) (W M : ℕ → ℝ) :
    scanPrefix G eqv chooseNext allAtoms maxSteps 0 r S D W M = ([], r, S) := rfl

/-- At most one atom is observed per arrival. -/
theorem scanPrefix_length_le (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E)
    (W M : ℕ → ℝ) :
    (scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M).1.length ≤ k := by
  unfold scanPrefix
  induction k generalizing r reached done W M with
  | zero => exact le_rfl
  | succ k ih =>
    suffices ∀ t r D W, (scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) t
        r reached D W M).1.length ≤ k + 1 from this maxSteps r done W
    intro t
    induction t with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ t retry =>
      intro r D W
      rw [scanPrefixWithFuel_step]
      split
      · exact Nat.zero_le _
      · split
        · exact Nat.succ_le_succ (ih ..)
        · exact retry ..

/-- With nonnegative waits, the unused length on each edge lies between zero and its
initial length, including any length put aside after the first hit. -/
theorem scanPrefix_r_rem_bounds (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E)
    (W M : ℕ → ℝ) (hr : ∀ f, 0 ≤ r f) (hW : ∀ i, 0 ≤ W i) (f : E) :
    0 ≤ (scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M).2.1 f ∧
      (scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M).2.1 f ≤ r f := by
  unfold scanPrefix
  induction k generalizing r reached done W M with
  | zero => exact ⟨hr f, le_rfl⟩
  | succ k ih =>
    suffices ∀ t r D W, (∀ g, 0 ≤ r g) → (∀ i, 0 ≤ W i) →
        let res := scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) t r reached D W M
        0 ≤ res.2.1 f ∧ res.2.1 f ≤ r f from this maxSteps r done W hr hW
    intro t
    induction t with
    | zero => exact fun _ _ _ h _ => ⟨h f, le_rfl⟩
    | succ t retry =>
      intro r D W hr hW
      rw [scanPrefixWithFuel_step]
      split
      · exact ⟨hr f, le_rfl⟩
      · rename_i e _
        split
        · rename_i hw
          have hsub := sub_nonneg.mpr hw.le
          have h := ih (Function.update r e (if allAtoms then r e - W 0 else 0))
            (scanExpand G eqv reached e) (if allAtoms then D else insert e D)
            (fun i => W (i + 1)) (fun i => M (i + 1))
            (fun g => by
              rw [Function.update_apply]
              split_ifs <;> first | exact hsub | exact hr _ | exact le_rfl)
            (fun i => hW _)
          refine ⟨add_nonneg h.1 ?_, (add_le_add_left h.2 _).trans ?_⟩
          · split_ifs <;> first | exact hsub | exact le_rfl
          · by_cases he : f = e
            · subst f
              cases allAtoms <;> simpa using sub_le_self (r e) (hW 0)
            · simp [he]
        · rename_i hw
          have h := retry (Function.update r e 0) (insert e D)
            (Function.update W 0 (W 0 - r e))
            (fun g => by simp only [Function.update_apply]; split <;> [exact le_rfl; exact hr _])
            (fun i => by rw [Function.update_apply]; split
                         · exact sub_nonneg.mpr (not_lt.mp hw)
                         · exact hW _)
          refine ⟨h.1, h.2.trans ?_⟩
          rw [Function.update_apply]
          split <;> [exact hr _; exact le_rfl]

/-- The scan reads only the first `k` waits, including when some waits are zero. -/
theorem scanPrefix_eq_of_agree_lt (k : ℕ) (r : E → ℝ) (reached : Finset V) (done : Finset E)
    (W₁ W₂ M : ℕ → ℝ) (hW : ∀ i < k, W₁ i = W₂ i) :
    scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W₁ M =
      scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W₂ M := by
  unfold scanPrefix
  induction k generalizing r reached done W₁ W₂ M with
  | zero => rfl
  | succ k ih =>
    suffices ∀ t r D A B, (∀ i < k + 1, A i = B i) →
        scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) t r reached D A M =
          scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps (k + 1) t r reached D B M
        from this maxSteps r done W₁ W₂ hW
    intro t
    induction t with
    | zero => exact fun _ _ _ _ _ => rfl
    | succ t retry =>
      intro r D A B hab
      rw [scanPrefixWithFuel_step, scanPrefixWithFuel_step, hab 0 (Nat.succ_pos _)]
      split
      · rfl
      · split
        · dsimp only
          rw [ih _ _ _ (fun i => A (i + 1)) (fun i => B (i + 1)) _
            (fun i hi => hab _ (Nat.succ_lt_succ hi))]
        · apply retry
          intro i hi
          simp only [Function.update_apply, hab i hi]


/-! ### Measurability on each fixed list of edge labels -/

section Marks

variable {α : Type*} [MeasurableSpace α]

omit [DecidableEq E] in
/-- Two blocks of marks may depend measurably on a common parameter. -/
theorem measurable_marks_append {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i)))
    {m n : ℕ} (π : Fin m → E) (ρ : Fin n → E) {u : α → Fin m → ℝ} {v : α → Fin n → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => F (List.ofFn (fun i => (π i, u a i)) ++
      List.ofFn (fun j => (ρ j, v a j))) := by
  have hm : Measurable fun a i => Fin.append (u a) (v a) i := by
    refine Measurable.of_eval fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (measurable_pi_apply j).comp hu
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp hv
  convert (hF _ (Fin.append π ρ)).comp hm using 1
  funext a
  rw [← List.ofFn_fin_append]
  dsimp only [Function.comp_apply]
  congr 2
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i

omit [DecidableEq E] in
/-- Measurability of the marked Poisson integral in a parameter that can affect both
lengths and the test function. -/
theorem measurable_poissonLIntegral [Fintype E] {r : α → E → ℝ} (hr : Measurable r)
    {F : α → List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ (n : ℕ) (π : Fin n → E), Measurable fun p : α × (Fin n → ℝ) =>
      F p.1 (List.ofFn fun i => (π i, p.2 i))) :
    Measurable fun a => poissonLIntegral (r a) (F a) := by
  unfold poissonLIntegral
  refine Measurable.tsum fun n => Measurable.mul ?_ (Finset.measurable_sum _ fun π _ => ?_)
  · exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp hr).neg).div_const _)
  · exact (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_pi_apply (π i)).comp hr)).mul (hF n π).lintegral_prod_right'

omit [DecidableEq E] in
/-- Prepending a single marked atom preserves measurability in the other marks. -/
theorem measurable_marks_cons {F : List (E × ℝ) → ℝ≥0∞}
    (hF : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i)))
    (e : E) (m : ℝ) (n : ℕ) (π : Fin n → E) :
    Measurable fun u : Fin n → ℝ => F ((e, m) :: List.ofFn fun i => (π i, u i)) := by
  simpa only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, id_eq] using
    measurable_marks_append hF (fun _ : Fin 1 => e) π
      (measurable_const (a := fun _ : Fin 1 => m)) measurable_id

private theorem measurable_cons_marks {n : ℕ} {u : α → Fin n → ℝ} {m : α → ℝ}
    (hu : Measurable u) (hm : Measurable m) :
    Measurable fun a => (Fin.cons (m a) (u a) : Fin (n + 1) → ℝ) := by
  refine Measurable.of_eval fun i => Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hm
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hu

private theorem measurable_scan_branch {β : Type*} {f g : α → β} (H : α → β → ℝ≥0∞)
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a})
    (hf : Measurable fun a => H a (f a)) (hg : Measurable fun a => H a (g a)) :
    Measurable fun a => H a (if p a then f a else g a) := by
  simp only [apply_ite (H _)]
  exact Measurable.ite hp hf hg

/-- A scan followed by a test measurable in the emitted marks and the remaining lengths
is measurable. Parameters in the test may also affect the input lengths and sequences. -/
theorem measurable_scanPrefixWithFuel (k s : ℕ) (S : Finset V) (D : Finset E)
    {r : α → E → ℝ} {W M : α → ℕ → ℝ}
    (hr : Measurable r) (hW : Measurable W) (hM : Measurable M)
    (F : α → List (E × ℝ) → (E → ℝ) → ℝ≥0∞)
    (hF : ∀ (n : ℕ) (π : Fin n → E) (u : α → Fin n → ℝ) (q : α → E → ℝ),
      Measurable u → Measurable q →
      Measurable fun a => F a (List.ofFn fun i => (π i, u a i)) (q a)) :
    Measurable fun a =>
      let res := scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k s (r a) S D (W a) (M a)
      F a res.1 res.2.1 := by
  induction k generalizing s S D r W M F with
  | zero => exact hF 0 Fin.elim0 (fun _ => 0) r measurable_const hr
  | succ k ih =>
    induction s generalizing r D W with
    | zero => exact hF 0 Fin.elim0 (fun _ => 0) r measurable_const hr
    | succ s retry =>
      simp_rw [scanPrefixWithFuel_step]
      cases hd : chooseNext S D with
      | none => exact hF 0 Fin.elim0 (fun _ => 0) r measurable_const hr
      | some e =>
        have hw := (measurable_pi_apply 0).comp hW
        have he := (measurable_pi_apply e).comp hr
        refine measurable_scan_branch (β := List (E × ℝ) × (E → ℝ) × Finset V)
          (fun a z => F a z.1 z.2.1) (measurableSet_lt hw he) ?_ ?_
        · let q := fun a => Function.update (r a) e (if allAtoms then r a e - W a 0 else 0)
          have hq : Measurable q := by
            have hx : Measurable fun a => if allAtoms then r a e - W a 0 else 0 := by
              cases allAtoms <;> [exact measurable_const; exact he.sub hw]
            exact (measurable_update' (a := e)).comp (hr.prodMk hx)
          refine ih maxSteps (scanExpand G eqv S e) (if allAtoms then D else insert e D) hq
            (Measurable.of_eval fun i => (measurable_pi_apply (i + 1)).comp hW)
            (Measurable.of_eval fun i => (measurable_pi_apply (i + 1)).comp hM)
            (fun a l t => F a ((e, M a 0) :: l) fun f => t f +
              if allAtoms then 0 else if f = e then r a e - W a 0 else 0) ?_
          · intro n π u t hu ht
            have ht' : Measurable fun a f => t a f +
                if allAtoms then 0 else if f = e then r a e - W a 0 else 0 := by
              refine Measurable.of_eval fun f => ((measurable_pi_apply f).comp ht).add ?_
              split_ifs <;> first | exact he.sub hw | exact measurable_const
            simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply] using
              hF (n + 1) (Fin.cons e π) _ _
                (measurable_cons_marks hu ((measurable_pi_apply 0).comp hM)) ht'
        · exact retry (insert e D) (measurable_update_left.comp hr)
            (measurable_update'.comp (hW.prodMk (hw.sub he)))

end Marks

/-- Joint measurability with an initial marked word and independent extra lengths. -/
theorem measurable_scanPrefix_poissonLIntegral [Fintype E] (v : ℝ)
    {F : List (E × ℝ) → ℝ≥0∞}
    (_hFperm : ∀ w₁ w₂ : List (E × ℝ), w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F (List.ofFn fun i => (π i, u i)))
    (k l : ℕ) (π₀ : Fin l → E) (reached : Finset V) (done : Finset E) :
    Measurable fun p : (Fin l → ℝ) × (E → ℝ) × (E → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) =>
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k p.2.1 reached done
        p.2.2.2.1 p.2.2.2.2
      poissonLIntegral (fun f => v * (res.2.1 f + p.2.2.1 f))
        (fun w => F ((List.ofFn fun i => (π₀ i, p.1 i)) ++ res.1 ++ w)) := by
  refine measurable_scanPrefixWithFuel G eqv chooseNext allAtoms maxSteps k maxSteps reached done
    measurable_snd.fst measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd
    (fun (p : (Fin l → ℝ) × (E → ℝ) × (E → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) l r =>
      poissonLIntegral (fun f => v * (r f + p.2.2.1 f))
      fun w => F ((List.ofFn fun i => (π₀ i, p.1 i)) ++ l ++ w)) ?_
  intro n π u q hu hq
  refine measurable_poissonLIntegral (Measurable.of_eval fun i => measurable_const.mul
    (((measurable_pi_apply i).comp hq).add
      ((measurable_pi_apply i).comp measurable_snd.snd.fst))) ?_
  intro m ρ
  have hv : Measurable fun p : ((Fin l → ℝ) × (E → ℝ) × (E → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) ×
      (Fin m → ℝ) => Fin.append p.1.1 (u p.1) := by
    refine Measurable.of_eval fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (measurable_pi_apply j).comp measurable_fst.fst
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp (hu.comp measurable_fst)
  convert measurable_marks_append hFm (Fin.append π₀ π) ρ hv measurable_snd using 1
  funext p
  rw [← List.ofFn_fin_append (fun i => (π₀ i, p.1.1 i)) (fun i => (π i, u p.1 i))]
  congr 3
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i

end Percolation.Influence.Clock
