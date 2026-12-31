/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Score
public import BernoulliCube.Russo
public import Percolation.Influence.ClusterExploration
public import Percolation.Influence.Excess
public import Percolation.Tools.Analysis.ExcessIntegral

/-!
# The size test and the contact bound

Outline: `GUIDE.md` §11.2.

Vertices have masses `w ≥ 0`, hyperedges masses `ν ≥ 1`, and each hyperedge is open with probability
`u`. The size test `Y_z ≥ t` of an atom has total influence at most `√((t + 1) / (u² (1 - u)))`
(`Network.sum_influence_atomMass_le_sqrt`), so `4 √(t + 1)` for `u ∈ [3/8, 1/2]`; the mean value
theorem bounds the change of its probability between two such levels
(`Network.bernProb_atomMass_sub_le_of_three_eighths_le`). By the layer cake
`(y - s)₊ / y = ∫_s^∞ s t⁻² 1_{y ≥ t} dt`, the total influence on `E_u G_s` is at most `12 M √s`,
`M` the total mass (`Network.sum_influence_excessMass_le_of_three_eighths_le`), which gives the
contact bound (1) (`Network.sum_bernExp_contacts_sub_one_le_of_three_eighths_le`) and the
two-contact bound (`Network.sum_bernProb_two_le_contacts_le_sum_mass`).
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation

/-! ### The influence of a relative excess -/

/-- The size-test indicator `1_{t ≤ Y ω}` is measurable in `t`. -/
private theorem measurable_indicator_le {ι : Type*} (Y : (ι → Bool) → ℝ) (ω : ι → Bool) :
    Measurable fun t : ℝ => ({ω' | t ≤ Y ω'}).indicator (1 : (ι → Bool) → ℝ) ω := by
  have h : (fun t : ℝ => ({ω' | t ≤ Y ω'}).indicator (1 : (ι → Bool) → ℝ) ω) =
      (Set.Iic (Y ω)).indicator (1 : ℝ → ℝ) :=
    funext fun t => by simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic, Pi.one_apply]
  rw [h]
  exact measurable_one.indicator measurableSet_Iic

/-- The size-test indicator `1_{t ≤ Y ω}` takes values in `[0, 1]`. -/
private theorem abs_indicator_le_one {ι : Type*} (Y : (ι → Bool) → ℝ) (ω : ι → Bool) (t : ℝ) :
    |({ω' | t ≤ Y ω'}).indicator (1 : (ι → Bool) → ℝ) ω| ≤ 1 := by
  rw [Set.indicator_apply]
  split_ifs <;> simp

/-- The total influence is a linear functional: `∑ᵢ influence p f i = ∑ x, κ x * f x`. -/
private theorem exists_sum_influence_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∃ κ : (ι → Bool) → ℝ, ∀ f : (ι → Bool) → ℝ, ∑ i, influence p f i = ∑ x, κ x * f x :=
  ⟨fun x => ∑ i, (if x i then 1 else -1) * ∏ j ∈ univ.erase i, if x j then p j else 1 - p j,
    fun f => by simp only [influence_eq_sum, sum_mul]; exact sum_comm⟩

/-- **Influence of a layer cake**: if each size test `1_{t ≤ Y}` has total influence at most
`c √(t + 1)`, then `max (Y - s) 0 / Y` has total influence at most `c · 2√2 √s`, for `s ≥ 1`. -/
private theorem sum_influence_layer_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {Y : (ι → Bool) → ℝ} {s c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c)
    (H : ∀ t : ℝ, 0 ≤ t → ∑ i, influence p ({ω | t ≤ Y ω}.indicator 1) i ≤ c * √(t + 1)) :
    ∑ i, influence p (fun ω => max (Y ω - s) 0 / Y ω) i ≤ c * (2 * √2 * √s) := by
  obtain ⟨κ, hκ⟩ := exists_sum_influence_eq p
  have hs0 : 0 < s := by linarith
  have hF : (fun ω => max (Y ω - s) 0 / Y ω) =
      fun ω => ∫ t in Set.Ioi s, s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 ω := by
    funext ω
    rw [max_sub_div_eq_integral hs0]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic, Pi.one_apply]
  have hI : ∀ x, IntegrableOn (fun t => s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 x)
      (Set.Ioi s) := fun x =>
    integrableOn_div_sq_mul_of_abs_le hs0 (measurable_indicator_le Y x) (abs_indicator_le_one Y x)
  calc ∑ i, influence p (fun ω => max (Y ω - s) 0 / Y ω) i
      = ∑ x, κ x * ∫ t in Set.Ioi s, s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 x := by
        rw [hF, hκ]
    _ = ∑ x, ∫ t in Set.Ioi s, κ x * (s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 x) :=
        sum_congr rfl fun x _ => (integral_const_mul _ _).symm
    _ = ∫ t in Set.Ioi s, ∑ x, κ x * (s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 x) :=
        (integral_finsetSum _ fun x _ => (hI x).const_mul _).symm
    _ ≤ ∫ t in Set.Ioi s, c * (s / t ^ 2 * √(t + 1)) := by
        refine setIntegral_mono_on
          (integrable_finsetSum _ fun x _ => (hI x).const_mul _)
          ((integrableOn_mul_sqrt hs).const_mul c) measurableSet_Ioi fun t ht => ?_
        calc ∑ x, κ x * (s / t ^ 2 * ({ω' | t ≤ Y ω'}).indicator 1 x)
            = s / t ^ 2 * ∑ i, influence p ({ω | t ≤ Y ω}.indicator 1) i := by
              rw [hκ, mul_sum]
              exact sum_congr rfl fun x _ => by ring
          _ ≤ s / t ^ 2 * (c * √(t + 1)) :=
              mul_le_mul_of_nonneg_left (H t (hs0.trans ht).le)
                (div_nonneg hs0.le (sq_nonneg t))
          _ = c * (s / t ^ 2 * √(t + 1)) := by ring
    _ = c * ∫ t in Set.Ioi s, s / t ^ 2 * √(t + 1) := integral_const_mul _ _
    _ ≤ c * (2 * √2 * √s) := mul_le_mul_of_nonneg_left (integral_mul_sqrt_le hs) hc

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)
  {w : V → ℝ} {ν : E → ℝ}

/-! ### The size test of an atom -/

/-- **The size test is decided by its exploration**: for `t ≤ D`, whether `Y_z ≥ t` is decided
by the complete transcript of the exploration of `z` stopped at mass `D`. -/
theorem le_atomMass_iff_of_history_eq (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {t D : ℝ}
    (htD : t ≤ D) (z : V ⊕ E) {x y : E → Bool}
    (h : (G.exploreRule (atomRoots z).1 (atomRoots z).2 (massStop w ν D)).history
        (Fintype.card E) x =
      (G.exploreRule (atomRoots z).1 (atomRoots z).2 (massStop w ν D)).history
        (Fintype.card E) y) :
    t ≤ G.atomMass w ν x z ↔ t ≤ G.atomMass w ν y z := by
  by_cases hz : ∀ e, (atomRoots z).2 = some e → (G.members e).Nonempty
  · rw [G.atomMass_eq_clusterMass_exploreRoots, G.atomMass_eq_clusterMass_exploreRoots,
      G.le_clusterMass_iff_le_reachedMass hw hν hz htD,
      G.le_clusterMass_iff_le_reachedMass hw hν hz htD, h]
  · -- a hyperedge without members has mass `0` in every configuration
    push Not at hz
    obtain ⟨e, he, hm⟩ := hz
    obtain rfl : z = .inr e := by
      rcases z with v | f
      · simp [atomRoots] at he
      · exact congrArg Sum.inr (Option.some.inj he)
    rw [G.atomMass_inr_of_members_eq_empty hm, G.atomMass_inr_of_members_eq_empty hm]

/-- **The derivative of a size test**: for `u ∈ (0, 1)` and `t ≥ 0`, the total influence on the
event `Y_z ≥ t` is at most `√((t + 1) / (u² (1 - u)))`. -/
theorem sum_influence_atomMass_le_sqrt (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e) {u t : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (ht : 0 ≤ t) (z : V ⊕ E) :
    ∑ i, influence (fun _ => u) ({ω | t ≤ G.atomMass w ν ω z}.indicator 1) i ≤
      √((t + 1) / (u ^ 2 * (1 - u))) := by
  set A : Set (E → Bool) := {ω | t ≤ G.atomMass w ν ω z}
  set r := G.exploreRule (atomRoots z).1 (atomRoots z).2 (massStop w ν t)
  have hp : IsBias (fun _ : E => u) := fun _ => ⟨hu0.le, hu1.le⟩
  have hν0 : ∀ e, 0 ≤ ν e := fun e => zero_le_one.trans (hν e)
  have hd := (hasDerivAt_bernExp_const (A.indicator 1) u).deriv
  have hopen : bernExp (fun _ => u) (fun x => (r.openCount (Fintype.card E) x : ℝ)) ≤ t + 1 := by
    refine (bernExp_mono hp fun x => ?_).trans_eq (bernExp_const _ _)
    rw [← card_openEdges_history]
    exact G.card_openEdges_exploreRule_history_massStop_le hw hν ht _ _ x _
  have hJ : bernExp (fun _ => u) (fun x => (r.probeCount (Fintype.card E) x : ℝ)) ≤
      (t + 1) / u := by
    rw [le_div_iff₀ hu0, mul_comm, ← ProbeRule.bernExp_openCount_const]
    exact hopen
  have hP := bernProb_le_one hp A
  have hP0 := bernProb_nonneg hp A
  have hJ0 : 0 ≤ bernExp (fun _ => u) (fun x => (r.probeCount (Fintype.card E) x : ℝ)) :=
    bernExp_nonneg hp fun x => Nat.cast_nonneg _
  have hX := r.abs_deriv_bernProb_le (Fintype.card E) (A := A)
    (fun x y hxy => G.le_atomMass_iff_of_history_eq hw hν0 le_rfl z hxy) hu0 hu1
  simp only [bernProb_def] at hX
  rw [hd] at hX
  refine (le_abs_self _).trans (hX.trans (Real.sqrt_le_sqrt ?_))
  have hu : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  rw [div_le_div_iff₀ hu (by positivity)]
  calc bernProb (fun _ => u) A *
        bernExp (fun _ => u) (fun x => (r.probeCount (Fintype.card E) x : ℝ)) * (u ^ 2 * (1 - u))
      ≤ 1 * ((t + 1) / u) * (u ^ 2 * (1 - u)) := by gcongr
    _ = (t + 1) * (u * (1 - u)) := by field_simp

/-- **The derivative of a size test** on `[3/8, 1/2]`: at most `4 √(t + 1)`. -/
theorem sum_influence_atomMass_le_of_three_eighths_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e)
    {u t : ℝ} (hu : 3 / 8 ≤ u) (hu' : u ≤ 1 / 2) (ht : 0 ≤ t) (z : V ⊕ E) :
    ∑ i, influence (fun _ => u) ({ω | t ≤ G.atomMass w ν ω z}.indicator 1) i ≤ 4 * √(t + 1) := by
  have hu2 : 1 / 16 ≤ u ^ 2 * (1 - u) :=
    calc (1 : ℝ) / 16 ≤ (3 / 8) ^ 2 * (1 / 2) := by norm_num
      _ ≤ u ^ 2 * (1 - u) := by gcongr; linarith
  refine (G.sum_influence_atomMass_le_sqrt hw hν (by linarith) (by linarith) ht z).trans
    (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (lt_of_lt_of_le (by norm_num) hu2)]
  linarith [mul_le_mul_of_nonneg_left hu2 (show 0 ≤ t + 1 by linarith)]

/-- **The size test between two levels** `3/8 ≤ l ≤ h ≤ 1/2`, by the mean value theorem:
`P_h(Y_z ≥ t) - P_l(Y_z ≥ t) ≤ 4 √(t + 1) (h - l)`. -/
theorem bernProb_atomMass_sub_le_of_three_eighths_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e)
    {l h t : ℝ} (hl : 3 / 8 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1 / 2) (ht : 0 ≤ t) (z : V ⊕ E) :
    bernProb (fun _ => h) {ω | t ≤ G.atomMass w ν ω z} -
        bernProb (fun _ => l) {ω | t ≤ G.atomMass w ν ω z} ≤ 4 * √(t + 1) * (h - l) := by
  have hd := hasDerivAt_bernExp_const ({ω | t ≤ G.atomMass w ν ω z}.indicator (1 : (E → Bool) → ℝ))
  refine (convex_Icc l h).image_sub_le_mul_sub_of_deriv_le
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) l
    (Set.left_mem_Icc.2 hlh) h (Set.right_mem_Icc.2 hlh) hlh
  rw [interior_Icc] at hu
  rw [(hd u).deriv]
  exact G.sum_influence_atomMass_le_of_three_eighths_le hw hν (hl.trans hu.1.le) (hu.2.le.trans hh)
    ht z

/-! ### The derivative of `E_u G_s` and the contact bound -/

/-- **The derivative of `E_u G_s`** on `[3/8, 1/2]`: for `s ≥ 1` the total influence on `G_s` is at
most `12 M √s`, `M` the total mass. -/
theorem sum_influence_excessMass_le_of_three_eighths_le (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {u s : ℝ} (hu : 3 / 8 ≤ u) (hu' : u ≤ 1 / 2) (hs : 1 ≤ s) :
    ∑ i, influence (fun _ => u) (G.excessMass w ν s) i ≤ 12 * (∑ v, w v + ∑ e, ν e) * √s := by
  have hmz : ∀ z, 0 ≤ Sum.elim w ν z := Sum.forall.2 ⟨hw, fun e => zero_le_one.trans (hν e)⟩
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  -- the layer cake for one atom
  have hlayer : ∀ z, ∑ i, influence (fun _ => u)
      (fun ω => max (G.atomMass w ν ω z - s) 0 / G.atomMass w ν ω z) i ≤ 12 * √s := fun z =>
    (sum_influence_layer_le (fun _ => u) hs (c := 4) (by norm_num) fun t ht =>
      G.sum_influence_atomMass_le_of_three_eighths_le hw hν hu hu' ht z).trans
        (by linarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg s)])
  rw [show G.excessMass w ν s = fun ω => ∑ z, Sum.elim w ν z *
    (max (G.atomMass w ν ω z - s) 0 / G.atomMass w ν ω z) from
      funext (G.excessMass_eq_sum_atomMass (by linarith))]
  simp only [influence_finset_sum, influence_const_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlayer z) (hmz z)).trans_eq ?_
  rw [← sum_mul, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- The contact bound from `∑ᵢ E_u Dᵢ G_s ≤ c √s`, by the insertion increment. -/
theorem sum_bernExp_contacts_sub_one_le_of_sum_influence_le (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {u s c : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 0 < s)
    (h : ∑ i, influence (fun _ => u) (G.excessMass w ν s) i ≤ c * √s) :
    ∑ i, bernExp (fun _ => u) (fun ω => ((G.contacts w ν s ω i - 1 : ℕ) : ℝ)) ≤ c / √s := by
  have hp : IsBias (fun _ : E => u) := fun _ => ⟨hu0, hu1⟩
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have key : s * ∑ i, bernExp (fun _ => u) (fun ω => ((G.contacts w ν s ω i - 1 : ℕ) : ℝ)) ≤
      c * √s := by
    refine le_trans ?_ h
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← bernExp_const_mul]
    exact bernExp_mono hp fun ω => G.mul_contacts_sub_one_le_coordDeriv hw hν hs.le ω i
  rw [le_div_iff₀ hsq]
  refine le_of_mul_le_mul_left ?_ hsq
  calc √s * ((∑ i, bernExp (fun _ => u) fun ω => ((G.contacts w ν s ω i - 1 : ℕ) : ℝ)) * √s)
      = s * ∑ i, bernExp (fun _ => u) (fun ω => ((G.contacts w ν s ω i - 1 : ℕ) : ℝ)) := by
        rw [mul_comm, mul_assoc, Real.mul_self_sqrt hs.le, mul_comm]
    _ ≤ c * √s := key
    _ = √s * c := mul_comm _ _

/-- **The contact bound (1)** on `[3/8, 1/2]`: `∑ᵢ E_u (k_{i,s} - 1)₊ ≤ 12 M / √s` for `s ≥ 1`, `M`
the total mass. -/
theorem sum_bernExp_contacts_sub_one_le_of_three_eighths_le (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {u s : ℝ} (hu : 3 / 8 ≤ u) (hu' : u ≤ 1 / 2) (hs : 1 ≤ s) :
    ∑ i, bernExp (fun _ => u) (fun ω => ((G.contacts w ν s ω i - 1 : ℕ) : ℝ)) ≤
      12 * (∑ v, w v + ∑ e, ν e) / √s :=
  G.sum_bernExp_contacts_sub_one_le_of_sum_influence_le hw (fun e => zero_le_one.trans (hν e))
    (by linarith) (by linarith) (by linarith)
    (G.sum_influence_excessMass_le_of_three_eighths_le hw hν hu hu' hs)

/-- **Two large contacts** (the contact bound (1) for the events `k_{i,s} ≥ 2`): for `s ≥ 1` and a
level `3 / 8 ≤ u ≤ 1 / 2`, `∑ᵢ P_u(k_{i,s} ≥ 2)` is at most `12 / √s` times the total mass. -/
theorem sum_bernProb_two_le_contacts_le_sum_mass (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {u s : ℝ} (hu : 3 / 8 ≤ u) (hu' : u ≤ 1 / 2) (hs : 1 ≤ s) :
    ∑ i, bernProb (fun _ => u) {ω | 2 ≤ G.contacts w ν s ω i} ≤
      12 * (∑ v, w v + ∑ e, ν e) / √s := by
  have hp : IsBias (fun _ : E => u) := fun _ => ⟨by linarith, by linarith⟩
  refine (sum_le_sum fun i _ => ?_).trans
    (G.sum_bernExp_contacts_sub_one_le_of_three_eighths_le hw hν hu hu' hs)
  rw [bernProb_def]
  refine bernExp_mono hp fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with h
  · exact_mod_cast Nat.le_sub_one_of_lt h
  · exact Nat.cast_nonneg _

end Network

end Percolation
