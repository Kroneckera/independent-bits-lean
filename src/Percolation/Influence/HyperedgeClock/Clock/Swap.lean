/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Clock.Survival
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra
public import Percolation.Influence.Clock.Step.PrefixCost
public import Percolation.Influence.HyperedgeClock.Clock.WordRetention

/-!
# Censored hyperedge clock under the placement law

We specialize the finite-horizon survival identities to the first-port clock, and exchange
integration in age with the marked expectation. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [DecidableEq E] {m : ℕ} (G : Network V E) (a b : V) (eqv : Setoid V)
  (j : PortLabel V E) (π : Fin m → E) (u : Fin m → ℝ) {b₀ L : ℝ}

/-- At an uncensored age this is the endpoint density; at the cutoff it is the atom mass. -/
noncomputable def clockWeight (b₀ L : ℝ) (c : Bool) : ℝ :=
  if c then clockSurv G a b eqv j π u b₀ L
  else clockSpeed G a b eqv j π u L * clockSurv G a b eqv j π u b₀ L / hW

/-- At the cutoff the surviving mass is assigned to the censor. -/
@[simp] theorem clockWeight_true (b₀ L : ℝ) :
    clockWeight G a b eqv j π u b₀ L true = clockSurv G a b eqv j π u b₀ L := rfl

/-- Before censoring the density is speed times survival divided by the mean budget. -/
@[simp] theorem clockWeight_false (b₀ L : ℝ) : clockWeight G a b eqv j π u b₀ L false =
    clockSpeed G a b eqv j π u L * clockSurv G a b eqv j π u b₀ L / hW := rfl

/-- The density and the atom are bounded by one, independently of the placement. -/
theorem clockWeight_mem (b₀ L : ℝ) (c : Bool) :
    clockWeight G a b eqv j π u b₀ L c ∈ Set.Icc 0 1 := by
  have hs := clockSurv_bounds G a b eqv j π u b₀ L
  cases c
  · have hp := mul_nonneg (clockSpeed_nonneg G a b eqv j π u L) hs.1
    exact ⟨div_nonneg hp hW_pos.le, (div_le_self hp (by norm_num [hW] : 1 ≤ hW)).trans
      ((mul_le_of_le_one_left hs.1 (clockSpeed_le_one G a b eqv j π u L)).trans hs.2)⟩
  · exact hs

/-- Joint measurability of the endpoint kernel in age and marks. -/
theorem measurable_clockWeight (b₀ : ℝ) (c : Bool) : Measurable fun p : ℝ × (Fin m → ℝ) =>
    clockWeight G a b eqv j π p.2 b₀ p.1 c := by
  have hs := measurable_clockSurv_joint G a b eqv j π (measurable_const (a := b₀))
    (measurable_fst (β := Fin m → ℝ)) measurable_snd
  cases c
  · exact ((measurable_clockSpeed_joint G a b eqv j π).mul hs).div_const hW
  · exact hs

private theorem clockCumul_eq_intervalIntegral (h : b₀ ≤ L) :
    clockCumul G a b eqv j π u b₀ L = ∫ l in b₀..L, clockSpeed G a b eqv j π u l := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo, clockCumul]

/-- The endpoint density and censoring atom sum to one for each individual word. -/
theorem integral_clockWeight_add_atom (h : b₀ ≤ L) :
    (∫ l in Set.Ioo b₀ L, clockWeight G a b eqv j π u b₀ l false) +
      clockSurv G a b eqv j π u b₀ L = 1 := by
  have h' := integral_surv_density_add_atom_meas h hW_pos (measurable_clockSpeed G a b eqv j π u)
    (clockSpeed_nonneg G a b eqv j π u) (clockSpeed_le_one G a b eqv j π u)
  dsimp only at h'
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo] at h'
  refine Eq.trans (congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioo ?_) ?_) h'
  · intro l hl
    dsimp only
    rw [clockWeight_false, clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u hl.1.le]
  · rw [clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u h]

/-- Mean spent hazard, including the censored endpoint, equals the uncensored mass. -/
theorem integral_clockCumul_mul_clockWeight (h : b₀ ≤ L) :
    (∫ l in Set.Ioo b₀ L, clockCumul G a b eqv j π u b₀ l / hW *
      clockWeight G a b eqv j π u b₀ l false) +
      clockCumul G a b eqv j π u b₀ L / hW * clockSurv G a b eqv j π u b₀ L =
      1 - clockSurv G a b eqv j π u b₀ L := by
  have h' := integral_surv_trunc_exp_meas h hW_pos (measurable_clockSpeed G a b eqv j π u)
    (clockSpeed_nonneg G a b eqv j π u) (clockSpeed_le_one G a b eqv j π u)
  dsimp only at h'
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo] at h'
  rw [clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u h]
  refine Eq.trans (congrArg (· + _) (setIntegral_congr_fun measurableSet_Ioo ?_)) h'
  intro l hl
  dsimp only
  rw [clockWeight_false, clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u hl.1.le]

/-- Mean elapsed time of the censored clock is the area under its survival curve. -/
theorem integral_age_mul_clockWeight (h : b₀ ≤ L) :
    (∫ l in Set.Ioo b₀ L, (l - b₀) * clockWeight G a b eqv j π u b₀ l false) +
      (L - b₀) * clockSurv G a b eqv j π u b₀ L =
      ∫ l in Set.Ioo b₀ L, clockSurv G a b eqv j π u b₀ l := by
  have h' := integral_age_eq_integral_surv_meas h hW_pos (measurable_clockSpeed G a b eqv j π u)
    (clockSpeed_nonneg G a b eqv j π u) (clockSpeed_le_one G a b eqv j π u)
  dsimp only at h'
  simp only [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo] at h'
  rw [clockSurv, clockCumul]
  refine Eq.trans (congrArg (· + _) (setIntegral_congr_fun measurableSet_Ioo ?_))
    (h'.trans (setIntegral_congr_fun measurableSet_Ioo ?_))
  · intro l hl
    dsimp only
    rw [clockWeight_false, clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u hl.1.le]
  · intro l hl
    dsimp only
    rw [clockSurv, clockCumul_eq_intervalIntegral G a b eqv j π u hl.1.le]

/-! ### The clock under the marked law -/

/-- Averaging the endpoint kernel over a Poisson word preserves its total mass. The
placement test may depend on the full occupation, in particular on the label event. -/
theorem integral_markedPoissonExp_clockWeight_add_atom [Fintype E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (h : b₀ ≤ L) {Ψ : (E → Bool) → ℝ} (hΨ : ∀ ω, 0 ≤ Ψ ω) :
    (∫ l in Set.Ioo b₀ L, markedPoissonExp r fun _ π _ u =>
      clockWeight G a b eqv j π u b₀ l false * Ψ (BernoulliCube.occupied π)) +
      (markedPoissonExp r fun _ π _ u =>
        clockSurv G a b eqv j π u b₀ L * Ψ (BernoulliCube.occupied π)) =
      BernoulliCube.bernExp (BernoulliCube.rateBias r) Ψ := by
  let C := Finset.univ.sup' Finset.univ_nonempty Ψ
  have hC (ω) : Ψ ω ≤ C := Finset.le_sup' Ψ (Finset.mem_univ ω)
  have hC0 := (hΨ ⊥).trans (hC ⊥)
  let f (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) :=
    ∫ l in Set.Ioo b₀ L, clockWeight G a b eqv j π u b₀ l false * Ψ (BernoulliCube.occupied π)
  let g (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) :=
    clockSurv G a b eqv j π u b₀ L * Ψ (BernoulliCube.occupied π)
  have hs := setIntegral_markedPoissonExp_swap hr (measurableSet_Ioo (a := b₀) (b := L))
    (F := fun l _ π u => clockWeight G a b eqv j π u b₀ l false * Ψ (BernoulliCube.occupied π))
    (integrableOn_const (C := C) measure_Ioo_lt_top.ne) (fun _ _ => hC0)
    (fun l _ _ π u => mul_nonneg (clockWeight_mem G a b eqv j π u b₀ l false).1 (hΨ _))
    (fun l _ _ π u => (mul_le_of_le_one_left (hΨ _)
      (clockWeight_mem G a b eqv j π u b₀ l false).2).trans (hC _))
    (fun _ π => (measurable_clockWeight G a b eqv j π b₀ false).mul_const _)
  have hfg (m) (π : Fin m → E) (u) : f m π u + g m π u = Ψ (BernoulliCube.occupied π) := by
    dsimp only [f, g]
    rw [integral_mul_const, ← add_mul, integral_clockWeight_add_atom G a b eqv j π u h, one_mul]
  have hg (m) (π : Fin m → E) : Measurable (g m π) :=
    (measurable_clockSurv G a b eqv j π b₀ L).mul_const _
  have hgb (m) (π : Fin m → E) (u) : g m π u ∈ Set.Icc 0 C := by
    have ht := clockSurv_bounds G a b eqv j π u b₀ L
    exact ⟨mul_nonneg ht.1 (hΨ _), (mul_le_of_le_one_left (hΨ _) ht.2).trans (hC _)⟩
  have hf (m) (π : Fin m → E) : Measurable (f m π) := by
    have he : f m π = fun u => Ψ (BernoulliCube.occupied π) - g m π u :=
      funext fun u => eq_sub_of_add_eq (hfg m π u)
    rw [he]
    exact measurable_const.sub (hg m π)
  have hfb (m) (π : Fin m → E) (u) : |f m π u| ≤ C := by
    have h0 : 0 ≤ f m π u := integral_nonneg fun l =>
      mul_nonneg (clockWeight_mem G a b eqv j π u b₀ l false).1 (hΨ _)
    rw [abs_of_nonneg h0]
    exact (le_add_of_nonneg_right (hgb m π u).1).trans ((hfg m π u).le.trans (hC _))
  have hadd := markedPoissonExp_add_s hr hfb (fun m π u =>
    (abs_of_nonneg (hgb m π u).1).trans_le (hgb m π u).2) hf hg
  simp_rw [markedPoissonExp_swap_su, hfg] at hadd
  rw [hs]
  exact hadd.symm.trans (markedPoissonExp_occupied r Ψ)

end Percolation.Influence.HyperedgeClock

open Finset ProbabilityTheory

namespace Percolation.Influence.HyperedgeClock

open Clock

variable {V E : Type*} [DecidableEq E] (G : Network V E) (eqv : Setoid V) (a b : V)

/-- Extra visible atoms preserve both terminal hits and the required component mass. -/
theorem visiblePass_mono {w z : List (E × ℝ)} (h : w.Sublist z) {d : ℝ} {v : V} :
    visiblePass G eqv a b w d v → visiblePass G eqv a b z d v := by
  have hle : wordOccupied w ≤ wordOccupied z := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := of_decide_eq_true he
    exact decide_eq_true ⟨p, h.subset hp, rfl⟩
  have hP := sup_le_sup_left (G.conn_mono hle) eqv
  rintro ((ha | hb) | hm)
  · exact .inl (.inl (hP ha))
  · exact .inl (.inr (hP hb))
  · refine .inr (hm.trans (Nat.cast_le.mpr ((List.countP_mono_left ?_).trans h.countP_le)))
    intro p _ hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨x, hx, hconn⟩ := hp
    exact ⟨x, hx, hP hconn⟩

variable [Fintype V] [DecidableEq V] [Fintype E]

open scoped Classical in
/-- A successful completion forces a passing test on the promoted prefix alone. -/
theorem scanPrefix_visiblePass (v tgt : V) (htgt : tgt = a ∨ tgt = b)
    (ch : Finset V → Finset E → Option E)
    (hnew : ∀ S D e, ch S D = some e → e ∉ D)
    (hnone : ∀ S D, ch S D = none → tgt ∉ S → ∀ e : E, e ∉ D →
      (∃ x ∈ G.members e, x ∈ S) → (∃ y ∈ G.members e, y ∉ S) → False)
    (hinc : ∀ S D e, ch S D = some e → ∃ x ∈ G.members e, x ∈ S)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {k : ℕ} {u d : ℝ} (hu : u < 1) (hd : d ≤ k)
    (W M : ℕ → ℝ) (hW : ∀ i, 0 ≤ W i) (hM : ∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) :
    let S := univ.filter fun x => eqv v x
    let res := scanPrefix G eqv ch true (Fintype.card E) k r S ∅ W M
    ∀ z : List (E × ℝ), (∀ p ∈ z, 0 < res.2.1 p.1) →
      (eqv ⊔ G.conn (wordOccupied (res.1 ++ z))) v tgt →
      ∀ y : List (E × ℝ), visiblePass G eqv a b (wordAbove (fun _ => u)
        (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++ y)) d v := by
  intro S res z hz hc y
  let f := fun p : E × ℝ => (p.1, u + (1 - u) * p.2)
  have hat := scanPrefix_incident_marks G eqv ch hinc true (Fintype.card E) k r S ∅ W M hM
  have hall : wordAbove (fun _ => u) (res.1.map f) = res.1.map f := by
    rw [wordAbove, List.filter_eq_self]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu) (hat q hq).2.1))
  have hsub : (res.1.map f).Sublist (wordAbove (fun _ => u) (res.1.map f ++ y)) := by
    unfold wordAbove at hall ⊢
    rw [List.filter_append, hall]
    exact List.sublist_append_left ..
  apply visiblePass_mono G eqv a b hsub
  have hsat : ∀ x ∈ S, ∀ y, eqv x y → y ∈ S := fun x hx y hxy =>
    mem_filter.mpr ⟨mem_univ _, eqv.trans' (mem_filter.mp hx).2 hxy⟩
  have hd0 : ∀ e ∈ (∅ : Finset E), r e = 0 := by simp
  have hreach := scanPrefix_reached_conn G eqv ch true (Fintype.card E) (v₀ := v) hinc k r S
    ∅ W M (fun _ hx => (le_sup_left : eqv ≤ eqv ⊔ G.conn (wordOccupied [])) (mem_filter.mp hx).2)
  unfold visiblePass
  rw [wordOccupied_map_snd (fun _ t => u + (1 - u) * t)]
  by_cases ht : tgt ∈ res.2.2
  · have hc' := hreach tgt ht
    exact .inl (htgt.elim (fun h => .inl (h ▸ hc')) (fun h => .inr (h ▸ hc')))
  · have hlen : k ≤ res.1.length := le_of_not_gt fun hl =>
      scanPrefix_exhaust_no_conn G eqv ch true hnew hnone k r S ∅ W M hd0 hsat
        (mem_filter.mpr ⟨mem_univ _, eqv.refl' v⟩) hr hW hl ht z hz hc
    have hem := (scanPrefix_boundary_inv G eqv ch true hnew hnone k r S ∅ W M hd0 hsat hr hW).2.2.1
    refine .inr (hd.trans (Nat.cast_le.mpr ?_))
    rw [List.countP_map, List.countP_eq_length.mpr]
    · exact hlen
    · intro p hp
      obtain ⟨x, hx⟩ := (hat p hp).1
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact ⟨x, hx, hreach x (hem p hp x hx)⟩

end Percolation.Influence.HyperedgeClock

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

open Clock

variable {V E J : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (eqv : Setoid V) (a b : V)

open scoped Classical in
private theorem miss_add_pass {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (P : (E → Bool) → Prop)
    (u d : ℝ) (v : V) :
    (markedPoissonExp r fun _ π _ x =>
      if P (occupied π) ∧ ¬compPasses G eqv a b π x u d v then 1 else 0) +
    (markedPoissonExp r fun _ π _ x =>
      if P (occupied π) ∧ compPasses G eqv a b π x u d v then 1 else 0) =
      bernProb (rateBias r) {ω | P ω} := by
  let f (c : Bool) (m : ℕ) (π : Fin m → E) (x : Fin m → ℝ) :=
    if P (occupied π) ∧ (if c then compPasses G eqv a b π x u d v
      else ¬compPasses G eqv a b π x u d v) then (1 : ℝ) else 0
  have hb (c m π x) : |f c m π x| ≤ 1 := by unfold f; split_ifs <;> simp
  have hm (c m π) : Measurable (f c m π) := by
    have hpass : MeasurableSet {x : Fin m → ℝ | compPasses G eqv a b π x u d v} :=
      measurableSet_compPasses G a b eqv π measurable_id measurable_const measurable_const v
    cases c
    · exact Measurable.ite ((MeasurableSet.const _).inter hpass.compl)
        measurable_const measurable_const
    · exact Measurable.ite ((MeasurableSet.const _).inter hpass) measurable_const measurable_const
  have h := markedPoissonExp_add_s hr (hb false) (hb true) (hm false) (hm true)
  simp_rw [markedPoissonExp_swap_su] at h
  have he (m π x) : f false m π x + f true m π x = if P (occupied π) then 1 else 0 := by
    by_cases hs : P (occupied π) <;> by_cases ht : compPasses G eqv a b π x u d v <;>
      simp [f, hs, ht]
  simp_rw [he] at h
  rw [markedPoissonExp_occupied r (fun ω => if P ω then 1 else 0), bernExp_ite_one] at h
  exact h.symm

variable [Finite V]

open scoped Classical in
/-- Exterior success without a visible terminal or enough visible atoms. The estimate
holds even when some revealed edges have positive rates, since success ignores them. -/
theorem scan_ext_miss (γ : ArmState J V E) (tgt : V) (htgt : tgt = a ∨ tgt = b)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {u d : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) (hk : 1 ≤ k) (hd : d ≤ k) :
    let p := bernProb (rateBias r) {ω | γ.Success G eqv tgt ω}
    (markedPoissonExp r fun _ π _ x => if γ.Success G eqv tgt (occupied π) ∧
      ¬compPasses G eqv a b π x u d γ.seed then 1 else 0) ≤
      p * (u * Real.sqrt k * Real.sqrt (2 * -Real.log p) +
        (1 / 2 + u) * (u * Real.sqrt k) ^ 2) := by
  intro p
  let := Fintype.ofFinite V
  let P := γ.Success G eqv tgt
  let A (w : List (E × ℝ)) := if P (wordOccupied w) then (1 : ℝ) else 0
  let B (w : List (E × ℝ)) := if P (wordOccupied w) ∧
    visiblePass G eqv a b (wordAbove (fun _ => u) w) d γ.seed then (1 : ℝ) else 0
  let q := markedPoissonExp r fun _ π _ x => B (List.ofFn fun i => (π i, x i))
  have hq : 0 ≤ q := markedPoissonExp_nonneg hr fun _ _ _ _ => by unfold B; split <;> simp
  have hB (m) (π : Fin m → E) : Measurable fun x : Fin m → ℝ =>
      B (List.ofFn fun i => (π i, x i)) := by
    simp only [B, wordOccupied_ofFn, visiblePass_ofFn]
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_compPasses G a b eqv π
      measurable_id measurable_const measurable_const γ.seed)) measurable_const measurable_const
  have hP : poissonLIntegral r (fun w => ENNReal.ofReal (A w)) = ENNReal.ofReal p := by
    rw [poissonLIntegral_occupied_eq_bernExp hr (Ψ := fun ω => if P ω then 1 else 0)
      (fun _ => by split <;> simp), bernExp_ite_one]
  have hQ : poissonLIntegral r (fun w => ENNReal.ofReal (B w)) = ENNReal.ofReal q :=
    poissonLIntegral_eq_ofReal_markedPoissonExp hr (C := 1) (fun _ => by unfold B; split <;> simp)
      (fun _ => by unfold B; split <;> simp) hB
  have hm := miss_add_pass G eqv a b hr P u d γ.seed
  have hmiss : (markedPoissonExp r fun _ π _ x => if P (occupied π) ∧
      ¬compPasses G eqv a b π x u d γ.seed then 1 else 0) = p - q := by
    rw [eq_sub_iff_add_eq]
    simpa only [p, q, B, wordOccupied_ofFn, visiblePass_ofFn, P] using hm
  refine hmiss.trans_le ?_
  let I (S : Finset V) (D : Finset E) (e : E) := e ∉ D ∧ ∃ x ∈ G.members e, x ∈ S
  let ch (S : Finset V) (D : Finset E) := if h : ∃ e, I S D e then some h.choose else none
  have hch (S D e) (he : ch S D = some e) : I S D e := by
    unfold ch at he
    split at he
    · rename_i h
      exact Option.some.inj he ▸ h.choose_spec
    · contradiction
  let S := univ.filter fun x => eqv γ.seed x
  have hp := isBias_rateBias hr
  refine scanPrefix_deficit_le G eqv ch true (Fintype.card E) S ∅ hr hu hu' hk
    (F := fun w => ENNReal.ofReal (A w)) (H := fun w => ENNReal.ofReal (B w))
    (fun _ => by unfold A; split <;> simp)
    (fun w z h => by simp only [A, wordOccupied_perm h])
    (fun w z h => by simp only [B, wordOccupied_perm h,
      visiblePass_perm G eqv a b (wordAbove_perm _ h)])
    (fun _ _ => by simp only [A, wordOccupied_ofFn]; exact measurable_const)
    (fun m π => (hB m π).ennreal_ofReal) ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩ hq hP hQ ?_
  intro W M hW hM res lo rem hrem
  by_cases hs : P (wordOccupied (res.1 ++ rem))
  · have ho : wordOccupied (res.1 ++ rem) ≤ wordOccupied
        (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
          lo.map (fun p => (p.1, u * p.2)) ++ rem) := by
      rw [wordOccupied_append, wordOccupied_append, wordOccupied_append,
        wordOccupied_map_snd (fun _ t => u + (1 - u) * t)]
      exact sup_le_sup_right (le_sup_left : wordOccupied res.1 ≤ _ ⊔ _) _
    have hs' : P (wordOccupied (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
        lo.map (fun p => (p.1, u * p.2)) ++ rem)) := by
      refine sup_le_sup_left (G.conn_mono ?_) eqv hs
      intro e
      dsimp only
      split <;> [exact le_rfl; exact ho e]
    have hc : (eqv ⊔ G.conn (wordOccupied (res.1 ++ rem))) γ.seed tgt := by
      refine sup_le_sup_left (G.conn_mono ?_) eqv hs
      intro e
      dsimp only
      split <;> [exact Bool.false_le _; exact le_rfl]
    have hv := scanPrefix_visiblePass G eqv a b γ.seed tgt htgt ch
      (fun _ _ _ h => (hch _ _ _ h).1) (by
        intro S D hn _ e he hx _
        have h : ∃ f, I S D f := ⟨e, he, hx⟩
        simp [ch, h] at hn) (fun _ _ _ h => (hch _ _ _ h).2) hr
      (show u < 1 by linarith only [hu']) hd W M hW hM rem hrem hc
      (lo.map (fun p => (p.1, u * p.2)) ++ rem)
    rw [← List.append_assoc] at hv
    unfold A B
    rw [ite_eq_left hs, ite_eq_left ⟨hs', hv⟩]
  · simp [A, hs]

end Percolation.Influence.HyperedgeClock
