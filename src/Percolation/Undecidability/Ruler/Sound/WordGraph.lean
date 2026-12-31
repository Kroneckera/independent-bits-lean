/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The random graph of active words

See `GUIDE.md` §10. The two-port views define a random graph whose induced subgraphs determine
all cut events. Product weights give independence on disjoint coordinate sets and invariance
under resampling a coordinate.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

section Fibre

variable {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
  {X : ce.Env → Type*} [∀ z, Fintype (X z)] (w : (z : ce.Env) → X z → ℝ)

/-- Average over a finite environment with an independent conditional law in each fibre. -/
noncomputable def fibreMean : ((z : ce.Env) → X z → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ce.envExp fun z => lawExp (w z) (F z)
  map_add' F G := by simp only [Pi.add_apply, map_add, ce.envExp_add]
  map_smul' c F := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, ce.envExp_const_mul]

/-- Normalized conditional laws leave a function of the environment unchanged in mean. -/
theorem fibreMean_env (hw : ∀ z, ∑ x, w z x = 1) (f : ce.Env → ℝ) :
    fibreMean ce w (fun z _ => f z) = ce.envExp f := by
  change ce.envExp (fun z => lawExp (w z) (fun _ => f z)) = _
  simp only [lawExp_apply, ← sum_mul, hw, one_mul]

/-- Positivity of the fibre weights suffices for monotonicity. -/
theorem fibreMean_mono (hw : ∀ z x, 0 ≤ w z x) : Monotone (fibreMean ce w) :=
  fun _ _ h => ce.envExp_mono fun z => lawExp_mono (hw z) (h z)

/-- The conditional absolute-value estimate, averaged over the environment. -/
theorem abs_fibreMean_le (hw : ∀ z x, 0 ≤ w z x) (F : (z : ce.Env) → X z → ℝ) :
    |fibreMean ce w F| ≤ fibreMean ce w (fun z x => |F z x|) :=
  (ce.abs_envExp_le _).trans (ce.envExp_mono fun z => abs_lawExp_le (hw z) (F z))

/-- Exchange a finite sum with both averages. -/
theorem fibreMean_sum {β : Type*} (s : Finset β) (F : β → (z : ce.Env) → X z → ℝ) :
    fibreMean ce w (fun z x => ∑ b ∈ s, F b z x) = ∑ b ∈ s, fibreMean ce w (F b) := by
  rw [← map_sum]
  congr 1; funext z x
  simp only [Finset.sum_apply]

end Fibre

section ActiveGraph

variable {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)

/-- A full 18-port tuple of site sets in environment `z`. -/
abbrev ActiveTuple (z : ce.Env) : Type :=
  (i : Fin 18) → Finset (Fin (ce.numSites z i))

/-- Joint independent active-word probability of a tuple `W` in environment `z`. -/
noncomputable def tupleProb (z : ce.Env) (W : ActiveTuple ce z) : ℝ :=
  ∏ i : Fin 18, ce.activeWordProb z i (W i)

/-- Expectation over environment `z` and independent active-word tuple `W`. -/
noncomputable def rulerExp (F : (z : ce.Env) → ActiveTuple ce z → ℝ) : ℝ :=
  fibreMean ce (tupleProb ce) F

/-- Two distinct ports `x, y` touch in `(z, W)` if they connect in the two-port view `{x, y}`
(directly or through the always-open part `L`). -/
def wordGraph (z : ce.Env) (W : ActiveTuple ce z) : SimpleGraph Port18 where
  Adj x y := x ≠ y ∧
    (ce.viewObs z {port18Equiv x, port18Equiv y} W).2
      (.inr (port18Equiv x)) (.inr (port18Equiv y))
  symm := ⟨fun x y h => ⟨h.1.symm, by
    have hpair : ({port18Equiv y, port18Equiv x} : Finset (Fin 18)) =
        {port18Equiv x, port18Equiv y} := Finset.pair_comm _ _
    rw [hpair]
    exact Setoid.symm' _ h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Single-group display `D_P = 1`: the six ports of group `P` have no internal edges. -/
def groupDisplay (G : SimpleGraph Port18) (P : Fin 3) : Prop :=
  ∀ x ∈ groupPorts P, ∀ y ∈ groupPorts P, ¬G.Adj x y

/-- Two-group display `D_{PQ} = D_P D_Q = 1`. -/
def twoDisplay (G : SimpleGraph Port18) (P Q : Fin 3) : Prop :=
  groupDisplay G P ∧ groupDisplay G Q

/-- Translation matching of shift `r : ZMod 3` from group `P` to group `Q` (`P < Q`). -/
def hasShiftMatching (G : SimpleGraph Port18) (P Q : Fin 3) (r : ZMod 3) : Prop :=
  ∀ x ∈ groupPorts P, ∀ y ∈ groupPorts Q, G.Adj x y ↔ y = matePort x Q r

/-- Deterministic good-graph predicate: no forbidden external edges, every group is
internally edgeless or internally connected, and every displayed pair `(P, Q)` (`P < Q`) has a
unique translation matching shift `r : ZMod 3`. -/
def GoodGraph (G : SimpleGraph Port18) : Prop :=
  (∀ e ∈ nonfacingPairs, ¬G.Adj e.1 e.2) ∧
  (∀ P : Fin 3, groupDisplay G P ∨
    ∀ (x : Port18) (hx : x ∈ groupPorts P) (y : Port18) (hy : y ∈ groupPorts P),
      (G.induce {u : Port18 | u.1 = P}).Reachable ⟨x, mem_groupPorts.1 hx⟩
        ⟨y, mem_groupPorts.1 hy⟩) ∧
  (∀ P Q : Fin 3, P < Q → twoDisplay G P Q → ∃! r : ZMod 3, hasShiftMatching G P Q r)

/-- Full three-group agreement event `C`: all three groups display and all three pairs have shift
`0` (`=`). -/
def fullAgreeEvent (G : SimpleGraph Port18) : Prop :=
  (∀ P : Fin 3, groupDisplay G P) ∧
    (∀ P Q : Fin 3, P < Q → hasShiftMatching G P Q 0)

/-- Opponent agreement event `W_X` for group `X`: its two opponent groups display and have shift
`0` (`=`). -/
def oppMatchEvent (G : SimpleGraph Port18) (X : Fin 3) : Prop :=
  twoDisplay G (opponents X).1 (opponents X).2 ∧
    hasShiftMatching G (opponents X).1 (opponents X).2 0

/-- Direct-report predicate `U_S` for center `x`, opponent `P ≠ x.1`, and sign subset `S`:
`x` is adjacent to `matePort x P u` for some `u ∈ S`. -/
def hasReport (G : SimpleGraph Port18) (x : Port18) (P : Fin 3) (S : Finset (ZMod 3)) : Prop :=
  ∃ u ∈ S, G.Adj x (matePort x P u)

open scoped Classical in
/-- Selected sign of center `x` against opponent `P`: the unique `u : ZMod 3` with
`G.Adj x (matePort x P u)` if unique, and `0` otherwise. -/
noncomputable def selectSign (G : SimpleGraph Port18) (x : Port18) (P : Fin 3) : ZMod 3 :=
  if h : ∃! u : ZMod 3, G.Adj x (matePort x P u) then h.choose else 0

open scoped Classical in
/-- Conditional tie probability `e_x(P)` at fixed environment `z` and opponent tuple `W`,
averaging only over an independent active word at port `x`. -/
noncomputable def tieProbAt (z : ce.Env) (W : ActiveTuple ce z) (x : Port18) (P : Fin 3) : ℝ :=
  ∑ w : Finset (Fin (ce.numSites z (port18Equiv x))),
    ce.activeWordProb z (port18Equiv x) w *
      (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x P = 0 then 1 else 0)

end ActiveGraph

/-! ### Common infrastructure: parameters, `rulerExp`, and `wordGraph` views -/

section CommonInfra

private lemma rulerParams_pow_mul_a_le_one {a s : ℝ} (hp : RulerParams a s) {k : ℕ}
    (hk : k ≤ rulerScaleExp) : (2 : ℝ) ^ k * a ≤ 1 := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ rulerScaleExp := pow_le_pow_right₀ (by norm_num) hk
  calc (2 : ℝ) ^ k * a = a * (2 : ℝ) ^ k := mul_comm _ _
    _ ≤ a * (2 : ℝ) ^ rulerScaleExp := mul_le_mul_of_nonneg_left h1 hp.a_pos.le
    _ ≤ 1 := hp.a_le

open scoped Classical in
/-- Compare an exponent with the scale exponent through a smaller power of two. -/
lemma le_rulerScaleExp_of_le_pow {k m : ℕ} (hkm : k ≤ 2 ^ m) (hm : m ≤ 20) :
    k ≤ rulerScaleExp :=
  hkm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hm)

/-- Absorb a dyadic multiple of the exceptional mass into the linear tolerance. -/
lemma rulerParams_delta_le_div {a s : ℝ} (hp : RulerParams a s) {k : ℕ}
    (hk : k + 24 ≤ rulerScaleExp) : (2 : ℝ) ^ k * ((2 : ℝ) ^ 24 * a ^ 3) ≤ a := by
  have h1 : (2 : ℝ) ^ (k + 24) * a ≤ 1 := rulerParams_pow_mul_a_le_one hp hk
  have h2 : a ^ 2 ≤ a := by nlinarith [hp.a_pos, hp.a_lt_one]
  calc (2 : ℝ) ^ k * ((2 : ℝ) ^ 24 * a ^ 3)
      = ((2 : ℝ) ^ (k + 24) * a) * a ^ 2 := by rw [pow_add]; ring
    _ ≤ 1 * a := mul_le_mul h1 h2 (sq_nonneg a) zero_le_one
    _ = a := one_mul a

/-- The exceptional mass bound is at most the linear tolerance. -/
lemma rulerParams_delta_le_a {a s : ℝ} (hp : RulerParams a s) :
    (2 : ℝ) ^ 24 * a ^ 3 ≤ a := by
  classical
  have h := rulerParams_delta_le_div hp (k := 0)
    (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
  simpa using h

section ExpAPI

variable {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)

/-- The weight of a tuple of active words is nonnegative. -/
lemma tupleProb_nonneg (ht : ∀ i, 0 ≤ t i) (z : ce.Env) (W : ActiveTuple ce z) :
    0 ≤ tupleProb ce z W :=
  prod_nonneg fun i _ => ce.activeWordProb_nonneg z i (ht i) (W i)

/-- Independent active words have total mass one at every environment. -/
lemma sum_tupleProb (ht : ∀ i, 0 < t i) (z : ce.Env) :
    ∑ W : ActiveTuple ce z, tupleProb ce z W = 1 := by
  unfold tupleProb
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (ht i)

/-- A constant has its own value as ruler mean. -/
lemma rulerExp_const (ht : ∀ i, 0 < t i) (c : ℝ) :
    rulerExp ce (fun _ _ => c) = c :=
  (fibreMean_env ce (tupleProb ce) (sum_tupleProb ce ht) (fun _ => c)).trans (ce.envExp_const c)

/-- The ruler mean preserves addition. -/
lemma rulerExp_add (F G : (z : ce.Env) → ActiveTuple ce z → ℝ) :
    rulerExp ce (fun z W => F z W + G z W) = rulerExp ce F + rulerExp ce G :=
  map_add (fibreMean ce (tupleProb ce)) F G

/-- The ruler mean preserves subtraction. -/
lemma rulerExp_sub (F G : (z : ce.Env) → ActiveTuple ce z → ℝ) :
    rulerExp ce (fun z W => F z W - G z W) = rulerExp ce F - rulerExp ce G :=
  map_sub (fibreMean ce (tupleProb ce)) F G

/-- A constant factor passes through the ruler mean. -/
lemma rulerExp_const_mul (c : ℝ) (F : (z : ce.Env) → ActiveTuple ce z → ℝ) :
    rulerExp ce (fun z W => c * F z W) = c * rulerExp ce F :=
  map_smul (fibreMean ce (tupleProb ce)) c F

/-- A pointwise bound implies a bound on ruler means. -/
lemma rulerExp_mono (ht : ∀ i, 0 ≤ t i)
    {F G : (z : ce.Env) → ActiveTuple ce z → ℝ} (hFG : ∀ z W, F z W ≤ G z W) :
    rulerExp ce F ≤ rulerExp ce G :=
  fibreMean_mono ce (tupleProb ce) (tupleProb_nonneg ce ht) hFG

/-- The mean absolute value bounds the absolute ruler mean. -/
lemma abs_rulerExp_le (ht : ∀ i, 0 ≤ t i) (F : (z : ce.Env) → ActiveTuple ce z → ℝ) :
    |rulerExp ce F| ≤ rulerExp ce (fun z W => |F z W|) :=
  abs_fibreMean_le ce (tupleProb ce) (tupleProb_nonneg ce ht) F

/-- Exchange the ruler mean and a finite sum. -/
lemma rulerExp_finset_sum {β : Type*} (s : Finset β)
    (F : β → (z : ce.Env) → ActiveTuple ce z → ℝ) :
    rulerExp ce (fun z W => ∑ b ∈ s, F b z W) = ∑ b ∈ s, rulerExp ce (F b) :=
  fibreMean_sum ce (tupleProb ce) s F

open scoped Classical in
/-- A cut reading is the ruler mean of its indicator. -/
lemma cutProb_eq_rulerExp (c : RulerCut) :
    cutProb ce c =
      rulerExp ce (fun z W => if c.holds (ce.viewObs z c.viewFin W) then 1 else 0) :=
  rfl

/-- Only the two endpoint words affect adjacency. -/
lemma wordGraph_adj_eq_of_eq (z : ce.Env) {W W' : ActiveTuple ce z} {x y : Port18}
    (hx : W (port18Equiv x) = W' (port18Equiv x))
    (hy : W (port18Equiv y) = W' (port18Equiv y)) :
    (wordGraph ce z W).Adj x y ↔ (wordGraph ce z W').Adj x y := by
  classical
  have hv : ce.viewObs z {port18Equiv x, port18Equiv y} W =
      ce.viewObs z {port18Equiv x, port18Equiv y} W' := by
    unfold ContactExperiment.viewObs ContactExperiment.viewConfig
    congr 1; funext ⟨i, s⟩
    by_cases hi : i ∈ ({port18Equiv x, port18Equiv y} : Finset (Fin 18))
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [hx, hy]
    · simp [hi]
  change x ≠ y ∧ (ce.viewObs z {port18Equiv x, port18Equiv y} W).2 _ _ ↔
    x ≠ y ∧ (ce.viewObs z {port18Equiv x, port18Equiv y} W').2 _ _
  rw [hv]

/-- There are three comparison signs. -/
lemma zmod3_cases (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by
  classical
  match u with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr rfl)

/-- Coordinatewise independence: if `F` depends only on `A` and `G` only on `B` with `Disjoint A B`,
then at fixed environment `z`, the expectation of `F * G` factors. -/
lemma sum_tupleProb_mul_eq_of_disjoint (ht : ∀ i, 0 < t i) (z : ce.Env)
    {A B : Finset (Fin 18)} (hAB : Disjoint A B)
    {F G : ActiveTuple ce z → ℝ}
    (hF : ∀ W W', (∀ i ∈ A, W i = W' i) → F W = F W')
    (hG : ∀ W W', (∀ i ∈ B, W i = W' i) → G W = G W') :
    (∑ W : ActiveTuple ce z, tupleProb ce z W * (F W * G W)) =
      (∑ W : ActiveTuple ce z, tupleProb ce z W * F W) *
        (∑ W : ActiveTuple ce z, tupleProb ce z W * G W) := by
  classical
  let pA : Fin 18 → Prop := fun i => i ∈ A
  let e : ActiveTuple ce z ≃
      ((i : {i : Fin 18 // pA i}) → Finset (Fin (ce.numSites z i.val))) ×
      ((i : {i : Fin 18 // ¬pA i}) → Finset (Fin (ce.numSites z i.val))) :=
    Equiv.piEquivPiSubtypeProd pA _
  let padA (WA : (i : {i : Fin 18 // pA i}) → Finset (Fin (ce.numSites z i.val))) :
      ActiveTuple ce z :=
    fun i => if hi : pA i then WA ⟨i, hi⟩ else ∅
  let padC (WC : (i : {i : Fin 18 // ¬pA i}) → Finset (Fin (ce.numSites z i.val))) :
      ActiveTuple ce z :=
    fun i => if hi : pA i then ∅ else WC ⟨i, hi⟩
  have hF' : ∀ WA WC, F (e.symm (WA, WC)) = F (padA WA) := fun WA WC =>
    hF _ _ fun i hi => by
      have hp : pA i := hi
      simp [e, padA, Equiv.piEquivPiSubtypeProd_symm_apply, hp]
  have hG' : ∀ WA WC, G (e.symm (WA, WC)) = G (padC WC) := fun WA WC =>
    hG _ _ fun i hi => by
      have hiA : ¬pA i := Finset.disjoint_right.1 hAB hi
      simp [e, padC, Equiv.piEquivPiSubtypeProd_symm_apply, hiA]
  have hprob : ∀ WA WC, tupleProb ce z (e.symm (WA, WC)) =
      (∏ i : {i : Fin 18 // pA i}, ce.activeWordProb z i.val (WA i)) *
        (∏ i : {i : Fin 18 // ¬pA i}, ce.activeWordProb z i.val (WC i)) := fun WA WC => by
    unfold tupleProb
    rw [← prod_filter_mul_prod_filter_not univ pA]
    congr 1
    · refine prod_bij (fun i hi => ⟨i, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.val, mem_filter.2 ⟨mem_univ _, i.property⟩, rfl⟩)
        (fun i hi => by simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, (mem_filter.1 hi).2])
    · refine prod_bij (fun i hi => ⟨i, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.val, mem_filter.2 ⟨mem_univ _, i.property⟩, rfl⟩)
        (fun i hi => by simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, (mem_filter.1 hi).2])
  have hsumA : ∑ WA : (i : {i : Fin 18 // pA i}) → Finset (Fin (ce.numSites z i.val)),
      ∏ i : {i : Fin 18 // pA i}, ce.activeWordProb z i.val (WA i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i.val (ht i.val)
  have hsumC : ∑ WC : (i : {i : Fin 18 // ¬pA i}) → Finset (Fin (ce.numSites z i.val)),
      ∏ i : {i : Fin 18 // ¬pA i}, ce.activeWordProb z i.val (WC i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i.val (ht i.val)
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, hprob, hF', hG']
  let wA (WA : (i : {i : Fin 18 // pA i}) → Finset (Fin (ce.numSites z i.val))) : ℝ :=
    ∏ i, ce.activeWordProb z i.val (WA i)
  let wC (WC : (i : {i : Fin 18 // ¬pA i}) → Finset (Fin (ce.numSites z i.val))) : ℝ :=
    ∏ i, ce.activeWordProb z i.val (WC i)
  change (∑ WA, ∑ WC, (wA WA * wC WC) * (F (padA WA) * G (padC WC))) =
    (∑ WA, ∑ WC, (wA WA * wC WC) * F (padA WA)) *
      (∑ WA, ∑ WC, (wA WA * wC WC) * G (padC WC))
  have h1 : (∑ WA, ∑ WC, (wA WA * wC WC) * (F (padA WA) * G (padC WC))) =
      (∑ WA, wA WA * F (padA WA)) * (∑ WC, wC WC * G (padC WC)) := by
    rw [sum_mul]
    refine sum_congr rfl fun WA _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun WC _ => by ring
  have h2 : (∑ WA, ∑ WC, (wA WA * wC WC) * F (padA WA)) = ∑ WA, wA WA * F (padA WA) := by
    refine sum_congr rfl fun WA _ => ?_
    have : ∀ WC, (wA WA * wC WC) * F (padA WA) = (wA WA * F (padA WA)) * wC WC := fun _ => by ring
    simp_rw [this, ← mul_sum]
    rw [show ∑ WC, wC WC = 1 from hsumC, mul_one]
  have h3 : (∑ WA, ∑ WC, (wA WA * wC WC) * G (padC WC)) = ∑ WC, wC WC * G (padC WC) := by
    rw [sum_comm]
    refine sum_congr rfl fun WC _ => ?_
    have : ∀ WA, (wA WA * wC WC) * G (padC WC) = wA WA * (wC WC * G (padC WC)) := fun _ => by ring
    simp_rw [this, ← sum_mul]
    rw [show ∑ WA, wA WA = 1 from hsumA, one_mul]
  rw [h1, h2, h3]

/-- Averaging a function of `W` over an independent fresh draw at a single port `i₀` preserves
the expectation under `tupleProb`. -/
lemma sum_tupleProb_update_eq (ht : ∀ i, 0 < t i) (z : ce.Env) (i₀ : Fin 18)
    (F : ActiveTuple ce z → ℝ) :
    (∑ W : ActiveTuple ce z, tupleProb ce z W *
        ∑ w : Finset (Fin (ce.numSites z i₀)),
          ce.activeWordProb z i₀ w * F (Function.update W i₀ w)) =
      ∑ W : ActiveTuple ce z, tupleProb ce z W * F W := by
  classical
  let e : ActiveTuple ce z ≃
      Finset (Fin (ce.numSites z i₀)) ×
      ((i : {i : Fin 18 // i ≠ i₀}) → Finset (Fin (ce.numSites z i.val))) :=
    { toFun := fun W => (W i₀, fun i => W i.val)
      invFun := fun ⟨w, W'⟩ i => if h : i = i₀ then h ▸ w else W' ⟨i, h⟩
      left_inv := fun W => funext fun i => by
        dsimp only; by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨w, W'⟩ => Prod.ext (by simp)
        (funext fun i => by dsimp only; exact dite_eq_right i.property) }
  have hprob : ∀ w W', tupleProb ce z (e.symm (w, W')) =
      ce.activeWordProb z i₀ w *
        ∏ i : {i : Fin 18 // i ≠ i₀}, ce.activeWordProb z i.val (W' i) := fun w W' => by
    unfold tupleProb
    rw [← mul_prod_erase univ _ (mem_univ i₀)]
    congr 1
    · simp [e]
    · rw [← prod_coe_sort]
      let eqSub : {i : Fin 18 // i ∈ univ.erase i₀} ≃ {i : Fin 18 // i ≠ i₀} :=
        { toFun := fun ⟨i, hi⟩ => ⟨i, (mem_erase.1 hi).1⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.prod_equiv eqSub _ _ fun i => ?_
      have hi : i.val ≠ i₀ := (mem_erase.1 i.property).1
      simp [e, eqSub, hi]
  have hupd : ∀ w₀ W' w, Function.update (e.symm (w₀, W')) i₀ w = e.symm (w, W') := by
    intro w₀ W' w
    funext i; by_cases h : i = i₀
    · subst h; simp [e]
    · simp [e, h]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, hprob, hupd]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun W' _ => ?_
  have hl : ∀ w₀, ce.activeWordProb z i₀ w₀ *
        (∏ i : {i : Fin 18 // i ≠ i₀}, ce.activeWordProb z i.val (W' i)) *
        (∑ w, ce.activeWordProb z i₀ w * F (e.symm (w, W'))) =
      ce.activeWordProb z i₀ w₀ *
        ((∏ i : {i : Fin 18 // i ≠ i₀}, ce.activeWordProb z i.val (W' i)) *
          ∑ w, ce.activeWordProb z i₀ w * F (e.symm (w, W'))) := fun _ => by ring
  simp_rw [hl, ← sum_mul, ce.sum_activeWordProb z i₀ (ht i₀), one_mul, mul_sum]
  refine sum_congr rfl fun w _ => by ring

/-! ### Exact induced-subgraph equivalence between `viewObs` and `wordGraph` -/

/-- Site connectivity is reachability by edges with both endpoints open. -/
lemma siteConn_iff_reflTransGen {V : Type*} (A : SimpleGraph V) (ω : V → Bool)
    (u v : V) :
    siteConn A ω u v ↔
      Relation.ReflTransGen (fun a b => A.Adj a b ∧ ω a = true ∧ ω b = true) u v := by
  classical
  have hsym : ∀ a b,
      Relation.ReflTransGen (fun x y => A.Adj x y ∧ ω x = true ∧ ω y = true) a b →
      Relation.ReflTransGen (fun x y => A.Adj x y ∧ ω x = true ∧ ω y = true) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩ ih
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.ReflTransGen.single hab
    | refl _ => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact hsym a b ih
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · exact Relation.reflTransGen_le_eqvGen _ _ _

private lemma siteConn_eq_of_closed {V : Type*} (A : SimpleGraph V) (ω : V → Bool)
    {u v : V} (hu : ω u = false) (h : siteConn A ω u v) : u = v := by
  classical
  rw [siteConn_iff_reflTransGen] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ =>
    rw [hu] at hstep
    exact absurd hstep.2.1 Bool.false_ne_true

private lemma viewObs_port_iff_reachable (z : ce.Env) (S : Finset Port18) (W : ActiveTuple ce z)
    {x y : Port18} (hx : x ∈ S) (hy : y ∈ S) :
    (ce.viewObs z (S.map port18Equiv.toEmbedding) W).2
        (.inr (port18Equiv x)) (.inr (port18Equiv y)) ↔
      ((wordGraph ce z W).induce (S : Set Port18)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  set Sfin : Finset (Fin 18) := S.map port18Equiv.toEmbedding
  set openV : L ⊕ Fin 18 → Bool := Sum.elim (fun _ => true) (fun i => decide (i ∈ Sfin))
  set openSingle : Port18 → L ⊕ Fin 18 → Bool :=
    fun b => Sum.elim (fun _ => true) (fun j => decide (j = port18Equiv b))
  have hmemS : ∀ p : Port18, port18Equiv p ∈ Sfin ↔ p ∈ S := fun p => by
    simp [Sfin]
  constructor
  · intro h
    rw [ce.viewObs_rel_iff, siteConn_iff_reflTransGen] at h
    have hinv : ∀ u v : L ⊕ Fin 18,
        Relation.ReflTransGen
          (fun a b => (ce.contactGraph z W).Adj a b ∧ openV a = true ∧ openV b = true) u v →
        (∃ (b : Port18) (hb : b ∈ S),
          ((wordGraph ce z W).induce (S : Set Port18)).Reachable ⟨x, hx⟩ ⟨b, hb⟩ ∧
          siteConn (ce.contactGraph z W) (openSingle b) u (.inr (port18Equiv b))) →
        (∃ (b : Port18) (hb : b ∈ S),
          ((wordGraph ce z W).induce (S : Set Port18)).Reachable ⟨x, hx⟩ ⟨b, hb⟩ ∧
          siteConn (ce.contactGraph z W) (openSingle b) v (.inr (port18Equiv b))) := by
      intro u v hrt
      induction hrt with
      | refl => exact id
      | @tail u' v' _ hstep ih =>
        intro hstart
        obtain ⟨b, hb, hreach, hlreach⟩ := ih hstart
        obtain ⟨hadj, hu'_open, hv'_open⟩ := hstep
        rcases v' with l | j
        · -- `v' = .inl l`: keep the same witness `b`
          have hu'_open_b : openSingle b u' = true := by
            rcases u' with l' | i
            · rfl
            · by_contra hne
              have hf : openSingle b (.inr i) = false := Bool.eq_false_iff.2 hne
              have heq := siteConn_eq_of_closed _ _ hf hlreach
              have hi : i = port18Equiv b := Sum.inr.inj heq
              exact hne (by simp [openSingle, hi])
          have hstep_b : siteConn (ce.contactGraph z W) (openSingle b) (.inl l) u' :=
            .rel _ _ ⟨hadj.symm, rfl, hu'_open_b⟩
          exact ⟨b, hb, hreach, Setoid.trans' _ hstep_b hlreach⟩
        · -- `v' = .inr j`: step to `c = port18Equiv.symm j ∈ S`
          have hjS : j ∈ Sfin := by simpa [openV] using hv'_open
          set c : Port18 := port18Equiv.symm j
          have hcj : port18Equiv c = j := port18Equiv.apply_symm_apply j
          have hc : c ∈ S := (hmemS c).1 (by rwa [hcj])
          refine ⟨c, hc, ?_, ?_⟩
          · by_cases hbc : b = c
            · subst hbc; exact hreach
            · have hadj_bc : (wordGraph ce z W).Adj b c := by
                refine ⟨hbc, ?_⟩
                rw [ce.viewObs_rel_iff]
                set openPair : L ⊕ Fin 18 → Bool :=
                  Sum.elim (fun _ => true)
                    (fun k => decide (k ∈ ({port18Equiv b, port18Equiv c} : Finset (Fin 18))))
                have hle_b : openSingle b ≤ openPair := by
                  rintro (l | k)
                  · exact le_rfl
                  · dsimp [openSingle, openPair]
                    by_cases hk : k = port18Equiv b <;> simp [hk]
                have h1 : siteConn (ce.contactGraph z W) openPair u' (.inr (port18Equiv b)) :=
                  siteConn_mono (ce.contactGraph z W) hle_b hlreach
                have hu'_pair : openPair u' = true := by
                  rcases u' with l' | i
                  · rfl
                  · by_contra hne
                    have hf : openSingle b (.inr i) = false := by
                      by_contra ht
                      have := Bool.le_iff_imp.1 (hle_b (.inr i)) (Bool.eq_true_of_not_eq_false ht)
                      exact hne this
                    have hi : i = port18Equiv b :=
                      Sum.inr.inj (siteConn_eq_of_closed _ _ hf hlreach)
                    exact hne (by simp [openPair, hi])
                have h2 : siteConn (ce.contactGraph z W) openPair u' (.inr (port18Equiv c)) :=
                  .rel _ _ ⟨by rwa [hcj], hu'_pair, by simp [openPair]⟩
                exact Setoid.trans' _ (Setoid.symm' _ h1) h2
              exact hreach.trans (SimpleGraph.Adj.reachable (show ((wordGraph ce z W).induce _).Adj
                ⟨b, hb⟩ ⟨c, hc⟩ from hadj_bc))
          · simp only [hcj]; exact Setoid.refl' _ _
    obtain ⟨b, hb, hreach, hlreach⟩ := hinv _ _ h ⟨x, hx, .refl _, Setoid.refl' _ _⟩
    have hyb : y = b := by
      by_contra hne
      have hf : openSingle b (.inr (port18Equiv y)) = false := by
        simp [openSingle, port18Equiv.injective.ne hne]
      have heq := siteConn_eq_of_closed _ _ hf hlreach
      exact hne (port18Equiv.injective (Sum.inr.inj heq))
    subst hyb
    exact hreach
  · rintro ⟨p⟩
    have hwalk : ∀ {u v : {p : Port18 // p ∈ (S : Set Port18)}},
        ((wordGraph ce z W).induce (S : Set Port18)).Walk u v →
        (ce.viewObs z Sfin W).2 (.inr (port18Equiv u.val)) (.inr (port18Equiv v.val)) := by
      intro u v p'
      induction p' with
      | nil => exact Setoid.refl' _ _
      | @cons u v w hadj _ ih =>
        have hadj' : (wordGraph ce z W).Adj u.val v.val := hadj
        have hpair_conn :
            (ce.viewObs z {port18Equiv u.val, port18Equiv v.val} W).2
              (.inr (port18Equiv u.val)) (.inr (port18Equiv v.val)) := hadj'.2
        rw [ce.viewObs_rel_iff] at hpair_conn ih ⊢
        have hle :
            Sum.elim (fun _ : L => true)
                (fun i => decide (i ∈ ({port18Equiv u.val, port18Equiv v.val} : Finset (Fin 18)))) ≤
              openV := by
          rintro (l | i)
          · exact le_rfl
          · dsimp [openV]
            by_cases hi : i ∈ ({port18Equiv u.val, port18Equiv v.val} : Finset (Fin 18))
            · simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl
              · simp [Sfin]
              · simp [Sfin]
            · simp [hi]
        exact Setoid.trans' _ (siteConn_mono (ce.contactGraph z W) hle hpair_conn) ih
    exact hwalk p

/-- Graph-theoretic reformulation of a `RulerCut` holding on `G`. -/
def cutHoldsGraph (G : SimpleGraph Port18) (c : RulerCut) : Prop :=
  ∀ r ∈ c.red, ∀ b ∈ c.blue, ∀ (hr : r ∈ c.view) (hb : b ∈ c.view),
    ¬(G.induce (c.view : Set Port18)).Reachable ⟨r, hr⟩ ⟨b, hb⟩

/-- A cut of a view is equivalent to separation in the induced word graph. -/
lemma holds_viewObs_iff_cutHoldsGraph (z : ce.Env) (W : ActiveTuple ce z) (c : RulerCut)
    (hred : c.red ⊆ c.view) (hblue : c.blue ⊆ c.view) :
    c.holds (ce.viewObs z c.viewFin W) ↔ cutHoldsGraph (wordGraph ce z W) c := by
  constructor
  · intro h r hr b hb hrv hbv hreach
    exact h r hr b hb ((viewObs_port_iff_reachable ce z c.view W hrv hbv).2 hreach)
  · intro h r hr b hb hconn
    exact h r hr b hb (hred hr) (hblue hb)
      ((viewObs_port_iff_reachable ce z c.view W (hred hr) (hblue hb)).1 hconn)

end ExpAPI

end CommonInfra

end Percolation.SiteRuler
