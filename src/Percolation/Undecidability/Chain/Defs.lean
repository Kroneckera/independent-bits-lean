/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Probability
public import Percolation.Tools.Analysis.MidpointQuantization.Defs
public import Percolation.Undecidability.Definability.PositivePrimitive

/-!
# Observables of two anchors and six probes

See `GUIDE.md` §10. Terminals 0 and 1 are the anchors, 2 to 5 the weak probes and 6 and 7
the screens. The event definitions are independent of any realization by a chain. The
normalizations use the masses of the discrete partition and the isolated anchor pair.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-! ### Eight-terminal layout -/

/-- Left anchor `a = 0`. -/
def anchorA : Fin 8 := 0

/-- Right anchor `b = 1`. -/
def anchorB : Fin 8 := 1

/-- The six probe terminals `2, …, 7` inside `Fin 8`. -/
def probeIdx (i : Fin 6) : Fin 8 := ⟨i.val + 2, by omega⟩

/-- The four weak probe terminals `2, 3, 4, 5` inside `Fin 8`. -/
def weakIdx (i : Fin 4) : Fin 8 := ⟨i.val + 2, by omega⟩

/-- The four weak probes as indices inside `Fin 6`. -/
def weakProbe (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩

/-- The two screen terminals `6, 7` inside `Fin 8`. -/
def screenIdx (i : Fin 2) : Fin 8 := ⟨i.val + 6, by omega⟩

/-- The two screen probes as indices inside `Fin 6`. -/
def screenProbe (i : Fin 2) : Fin 6 := ⟨i.val + 4, by omega⟩

/-- First screen `c = 6`. -/
def screenC : Fin 8 := 6

/-- Second screen `d = 7`. -/
def screenD : Fin 8 := 7

/-- First screen as a probe index `4 : Fin 6`. -/
def screenProbeC : Fin 6 := 4

/-- Second screen as a probe index `5 : Fin 6`. -/
def screenProbeD : Fin 6 := 5

/-- Indicator `w_i ∈ {0, 1}` of whether a probe `i : Fin 6` is weak (`i < 4`). -/
def weakWeight (i : Fin 6) : ℕ := if i.val < 4 then 1 else 0

/-- Equivalence between `Bool ⊕ Fin 6` (left/right anchor + six probes) and `Fin 8`. -/
def terminalEquiv : Bool ⊕ Fin 6 ≃ Fin 8 where
  toFun
    | .inl false => 0
    | .inl true => 1
    | .inr i => probeIdx i
  invFun x :=
    if x.val = 0 then .inl false
    else if x.val = 1 then .inl true
    else .inr ⟨x.val - 2, by omega⟩
  left_inv
    | .inl false => rfl
    | .inl true => rfl
    | .inr i => by simp [probeIdx]
  right_inv x := by
    fin_cases x <;> rfl

/-- The first two entries in the terminal enumeration are the anchors. -/
@[simp] theorem terminalEquiv_inl (b : Bool) :
    terminalEquiv (.inl b) = if b then anchorB else anchorA := by cases b <;> rfl

/-- Probe labels agree in the two terminal enumerations. -/
@[simp] theorem terminalEquiv_inr (i : Fin 6) : terminalEquiv (.inr i) = probeIdx i := rfl

/-- Weak probes occupy the first four positions of the probe list. -/
@[simp] theorem probeIdx_weakProbe (i : Fin 4) : probeIdx (weakProbe i) = weakIdx i := rfl

/-- Screen probes occupy the last two positions of the probe list. -/
@[simp] theorem probeIdx_screenProbe (i : Fin 2) : probeIdx (screenProbe i) = screenIdx i := rfl

/-- An incidence with a weak probe costs one power of the weak scale. -/
@[simp] theorem weakWeight_weakProbe (i : Fin 4) : weakWeight (weakProbe i) = 1 :=
  ite_eq_left i.isLt

/-- An incidence with a screen has weight zero. -/
@[simp] theorem weakWeight_screenProbe (i : Fin 2) : weakWeight (screenProbe i) = 0 :=
  ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _))

/-- Probe labels are distinct. -/
theorem probeIdx_injective : Function.Injective probeIdx :=
  fun _ _ h => Sum.inr.inj (terminalEquiv.injective h)

/-- The weak-probe inclusion is injective. -/
theorem weakProbe_injective : Function.Injective weakProbe :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val 6) h)

/-- The screen inclusion is injective. -/
theorem screenProbe_injective : Function.Injective screenProbe :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- The weak probes and screens have disjoint labels. -/
theorem weakProbe_ne_screenProbe (i : Fin 4) (s : Fin 2) : weakProbe i ≠ screenProbe s :=
  by
  intro h
  have hw := congrArg weakWeight h
  rw [weakWeight_weakProbe, weakWeight_screenProbe] at hw
  exact one_ne_zero hw

/-- Every probe is either a weak probe or a screen. -/
theorem probe_eq_weak_or_screen (p : Fin 6) :
    (∃ i : Fin 4, p = weakProbe i) ∨ (∃ sc : Fin 2, p = screenProbe sc) := by
  by_cases h : p.val < 4
  · exact .inl ⟨⟨p.val, h⟩, rfl⟩
  · exact .inr ⟨⟨p.val - 4, by omega⟩, Fin.ext (Nat.sub_add_cancel (le_of_not_gt h)).symm⟩

/-- Weak terminal labels are distinct. -/
theorem weakIdx_injective : Function.Injective weakIdx :=
  fun _ _ h => weakProbe_injective (probeIdx_injective h)

/-- Screen terminal labels are distinct. -/
theorem screenIdx_injective : Function.Injective screenIdx :=
  fun _ _ h => screenProbe_injective (probeIdx_injective h)

/-- A weak terminal is not a screen terminal. -/
theorem weakIdx_ne_screenIdx (i : Fin 4) (s : Fin 2) : weakIdx i ≠ screenIdx s :=
  fun h => weakProbe_ne_screenProbe i s (probeIdx_injective h)

/-- No probe is the left anchor. -/
theorem probeIdx_ne_anchorA (i : Fin 6) : probeIdx i ≠ anchorA :=
  terminalEquiv.injective.ne (show Sum.inr i ≠ Sum.inl false by simp)

/-- No probe is the right anchor. -/
theorem probeIdx_ne_anchorB (i : Fin 6) : probeIdx i ≠ anchorB :=
  terminalEquiv.injective.ne (show Sum.inr i ≠ Sum.inl true by simp)

/-! ### Exact-block and singleton predicates on `Setoid (Fin 8)` -/

/-- Terminal `x` is a singleton in partition `π`. -/
def IsSingleton {T : Type*} (π : Setoid T) (x : T) : Prop :=
  ∀ y, π x y → y = x

/-- `S` is an exact block of partition `π` (all members of `S` are related to each other, and to
nothing outside `S`). -/
def IsExactBlock {T : Type*} (π : Setoid T) (S : Finset T) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, π x y) ∧ ∀ x ∈ S, ∀ y, π x y → y ∈ S

/-- Event `A`: `{0, 1}` is the unique nonsingleton block (the partition `Setoid.block {0, 1}`). -/
def anchorPairPart : Setoid (Fin 8) :=
  Setoid.block ({anchorA, anchorB} : Set (Fin 8))

/-- Event `G_i`: probe `i` is not a singleton. -/
def probeHitEvent (i : Fin 6) : Set (Setoid (Fin 8)) :=
  {π | ¬IsSingleton π (probeIdx i)}

/-- Event `U_{ij}`: `{i, j}` is an exact block (no conditions elsewhere). -/
def exactPairEvent (i j : Fin 6) : Set (Setoid (Fin 8)) :=
  {π | IsExactBlock π {probeIdx i, probeIdx j}}

/-- Event `E_i`: all observed terminals other than `i` are mutually separate. -/
def sepOtherEvent (i : Fin 6) : Set (Setoid (Fin 8)) :=
  {π | ∀ x y : Fin 8, x ≠ probeIdx i → y ≠ probeIdx i → π x y → x = y}

/-- Oriented one-break event: anchors `0, 1` are separate, `L` is the exact set of probes with `0`,
`R` is the exact set of probes with `1`, and all remaining probes are singletons. -/
def orientedEvent (L R : Finset (Fin 4)) : Set (Setoid (Fin 8)) :=
  {π | ¬π anchorA anchorB ∧
    IsExactBlock π (insert anchorA (L.image weakIdx)) ∧
    IsExactBlock π (insert anchorB (R.image weakIdx)) ∧
    ∀ x : Fin 8, x ≠ anchorA → x ≠ anchorB →
      x ∉ L.image weakIdx → x ∉ R.image weakIdx → IsSingleton π x}

/-- Middle-block event for `B ⊆ Fin 4`: `B` is the sole nonsingleton block, all other terminals
(including both anchors and screens) are singletons. -/
def middleEvent (B : Finset (Fin 4)) : Set (Setoid (Fin 8)) :=
  {π | IsExactBlock π (B.image weakIdx) ∧
    ∀ x : Fin 8, x ∉ B.image weakIdx → IsSingleton π x}

/-- Left screen-arm event `A_B(T)` (or `A_B^j(T)` when `jOpt = some j`):
anchors `0, 1` are separate; `{0} ∪ B` is an exact block; `1`'s block contains `jOpt` (if present)
and is contained in `{1} ∪ jOpt ∪ T`; every terminal outside both anchor blocks is a singleton. -/
def screenArmLeftEvent (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) :
    Set (Setoid (Fin 8)) :=
  {π | ¬π anchorA anchorB ∧
    IsExactBlock π (insert anchorA (B.image weakIdx)) ∧
    (∀ j, jOpt = some j → π anchorB (weakIdx j)) ∧
    (∀ x : Fin 8, π anchorB x →
      x = anchorB ∨ (∃ j, jOpt = some j ∧ x = weakIdx j) ∨ x ∈ T.image screenIdx) ∧
    ∀ x : Fin 8, ¬π anchorA x → ¬π anchorB x → IsSingleton π x}

/-- Right (reflected) screen-arm event `B_K(T)` (or `B_K^j(T)` when `jOpt = some j`). -/
def screenArmRightEvent (K : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) :
    Set (Setoid (Fin 8)) :=
  {π | ¬π anchorA anchorB ∧
    IsExactBlock π (insert anchorB (K.image weakIdx)) ∧
    (∀ j, jOpt = some j → π anchorA (weakIdx j)) ∧
    (∀ x : Fin 8, π anchorA x →
      x = anchorA ∨ (∃ j, jOpt = some j ∧ x = weakIdx j) ∨ x ∈ T.image screenIdx) ∧
    ∀ x : Fin 8, ¬π anchorA x → ¬π anchorB x → IsSingleton π x}

/-- Forward middle-triple event `W^j_{B, K}`: exact block `{c, d, j}`, and either
(when `Disjoint B K`) separate exact anchor blocks `{a} ∪ B`, `{b} ∪ K`, or (when `B = K = {i}`)
exact merged anchor block `{a, b, i}`; all remaining weak probes are singletons. -/
def screenForwardEvent (j : Fin 4) (B K : Finset (Fin 4)) : Set (Setoid (Fin 8)) :=
  let J : Finset (Fin 8) := {screenC, screenD, weakIdx j}
  if Disjoint B K then
    {π | ¬π anchorA anchorB ∧
      IsExactBlock π J ∧
      IsExactBlock π (insert anchorA (B.image weakIdx)) ∧
      IsExactBlock π (insert anchorB (K.image weakIdx)) ∧
      ∀ x : Fin 8, x ∉ J → x ≠ anchorA → x ≠ anchorB →
        x ∉ B.image weakIdx → x ∉ K.image weakIdx → IsSingleton π x}
  else
    {π | IsExactBlock π J ∧
      IsExactBlock π (insert anchorA (insert anchorB ((B ∪ K).image weakIdx))) ∧
      ∀ x : Fin 8, x ∉ J → x ≠ anchorA → x ≠ anchorB →
        x ∉ (B ∪ K).image weakIdx → IsSingleton π x}

/-- Singleton membership means that every relative is the terminal itself. -/
theorem isSingleton_iff {T : Type*} {π : Setoid T} {x : T} :
    IsSingleton π x ↔ ∀ y, π x y → y = x := Iff.rfl

/-- An exact block is internally connected and closed under the relation. -/
theorem isExactBlock_iff {T : Type*} {π : Setoid T} {S : Finset T} :
    IsExactBlock π S ↔ (∀ x ∈ S, ∀ y ∈ S, π x y) ∧ ∀ x ∈ S, ∀ y, π x y → y ∈ S := Iff.rfl

/-- A probe is hit precisely when it is not isolated. -/
@[simp] theorem mem_probeHitEvent {π : Setoid (Fin 8)} {i : Fin 6} :
    π ∈ probeHitEvent i ↔ ¬IsSingleton π (probeIdx i) := Iff.rfl

/-- The specified probes form a whole block. -/
@[simp] theorem mem_exactPairEvent {π : Setoid (Fin 8)} {i j : Fin 6} :
    π ∈ exactPairEvent i j ↔ IsExactBlock π {probeIdx i, probeIdx j} := Iff.rfl

/-- Away from the distinguished probe the partition is discrete. -/
@[simp] theorem mem_sepOtherEvent {π : Setoid (Fin 8)} {i : Fin 6} :
    π ∈ sepOtherEvent i ↔ ∀ x y, x ≠ probeIdx i → y ≠ probeIdx i → π x y → x = y := Iff.rfl

/-! ### Observable real-valued readings on `μ : Setoid (Fin 8) → ℝ` -/

section Readings

variable (μ : Setoid (Fin 8) → ℝ)

/-- Mass `O = μ ⊥` of the discrete partition. -/
noncomputable def massO : ℝ := μ ⊥

/-- Mass `A` of the partition with sole nonsingleton block `{0, 1}`. -/
noncomputable def massA : ℝ := μ anchorPairPart

/-- Mass `Z` of the anchor-forbidden event `anchorForbiddenEvent anchorA anchorB`. -/
noncomputable def massZ : ℝ := lawProb μ (anchorForbiddenEvent anchorA anchorB)

/-- The forbidden mass is the probability of the anchor event. -/
theorem massZ_def : massZ μ = lawProb μ (anchorForbiddenEvent anchorA anchorB) := rfl

/-- Scale ratio `ρ = O / A`. -/
noncomputable def ratioRho : ℝ := massO μ / massA μ

/-- Weak-probe scale `h = ρ ^ 4`. -/
noncomputable def scaleH : ℝ := (ratioRho μ) ^ 4

/-- The scale compares the two reference masses. -/
theorem ratioRho_def : ratioRho μ = massO μ / massA μ := rfl

/-- The weak scale is quartic in the mass ratio. -/
theorem scaleH_def : scaleH μ = ratioRho μ ^ 4 := rfl

/-- Nonsingleton probability `p_i = Pr(G_i)` for probe `i : Fin 6`. -/
noncomputable def probeHitProb (i : Fin 6) : ℝ := lawProb μ (probeHitEvent i)

/-- Singleton probability `Q_i = 1 - p_i` for probe `i : Fin 6`. -/
noncomputable def probeMissProb (i : Fin 6) : ℝ := 1 - probeHitProb μ i

/-- Exact-pair probability `U_{ij}` for probes `i, j : Fin 6`. -/
noncomputable def exactPairProb (i j : Fin 6) : ℝ := lawProb μ (exactPairEvent i j)

/-- Probability `Pr(E_i)` that all terminals other than weak probe `i` are mutually separate. -/
noncomputable def sepOtherProb (i : Fin 4) : ℝ := lawProb μ (sepOtherEvent (weakProbe i))

/-- Joint probability `Pr(G_i ∩ E_i)`. -/
noncomputable def hitAndSepOtherProb (i : Fin 4) : ℝ :=
  lawProb μ (probeHitEvent (weakProbe i) ∩ sepOtherEvent (weakProbe i))

/-- Neutral loss reading `L_i = (p_i - Pr(G_i | E_i)) / (ρ h)`. -/
noncomputable def weakLoss (i : Fin 4) : ℝ :=
  (probeHitProb μ (weakProbe i) - hitAndSepOtherProb μ i / sepOtherProb μ i) /
    (ratioRho μ * scaleH μ)

/-- Oriented one-break reading `H_{L, R} = Pr(orientedEvent L R) / (O h^(|L| + |R|))`. -/
noncomputable def orientedRow (L R : Finset (Fin 4)) : ℝ :=
  lawProb μ (orientedEvent L R) / (massO μ * scaleH μ ^ (L.card + R.card))

/-- All-left one-break reading `H_B = orientedRow B ∅`. -/
noncomputable def leftRow (B : Finset (Fin 4)) : ℝ := orientedRow μ B ∅

/-- Middle-block reading `M_B = Pr(middleEvent B) / (O ρ h^|B|)`. -/
noncomputable def middleRow (B : Finset (Fin 4)) : ℝ :=
  lawProb μ (middleEvent B) / (massO μ * ratioRho μ * scaleH μ ^ B.card)

/-- Left screen arm `A_B(T)`. -/
noncomputable def screenArmLeft (B : Finset (Fin 4)) (T : Finset (Fin 2)) : ℝ :=
  lawProb μ (screenArmLeftEvent B T none) / (massO μ * scaleH μ ^ B.card)

/-- Primed left screen arm `A_B^j(T)`. -/
noncomputable def screenArmLeftPrime (j : Fin 4) (B : Finset (Fin 4)) (T : Finset (Fin 2)) : ℝ :=
  lawProb μ (screenArmLeftEvent B T (some j)) / (massO μ * scaleH μ ^ (B.card + 1))

/-- Right screen arm `B_K(T)`. -/
noncomputable def screenArmRight (K : Finset (Fin 4)) (T : Finset (Fin 2)) : ℝ :=
  lawProb μ (screenArmRightEvent K T none) / (massO μ * scaleH μ ^ K.card)

/-- Primed right screen arm `B_K^j(T)`. -/
noncomputable def screenArmRightPrime (j : Fin 4) (K : Finset (Fin 4)) (T : Finset (Fin 2)) : ℝ :=
  lawProb μ (screenArmRightEvent K T (some j)) / (massO μ * scaleH μ ^ (K.card + 1))

/-- Forward middle-triple row `W^j_{B, K}`. -/
noncomputable def screenForward (j : Fin 4) (B K : Finset (Fin 4)) : ℝ :=
  lawProb μ (screenForwardEvent j B K) /
    (massO μ * ratioRho μ * scaleH μ ^ (B.card + K.card + 1))

/-- Bilinear screen combination
`ℬ_q(U, U'; V, V') = ((1 - q) / h) U V - q (U' V + U V' + h U' V')`. -/
noncomputable def screenBilin (h q U U' V V' : ℝ) : ℝ :=
  ((1 - q) / h) * U * V - q * (U' * V + U * V' + h * U' * V')

/-- Screened row `R^j_{B, K}`. -/
noncomputable def screenRow (j : Fin 4) (B K : Finset (Fin 4)) : ℝ :=
  screenForward μ j B K +
    ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
      (∏ s ∈ T, probeMissProb μ (screenProbe s)) *
      screenBilin (scaleH μ) (probeMissProb μ (weakProbe j))
        (screenArmLeft μ B T) (screenArmLeftPrime μ j B T)
        (screenArmRight μ K T) (screenArmRightPrime μ j K T)

/-- Contrast reading `K^j_{i, l} = R^j_{ii} + R^j_{ll} - R^j_{il} - R^j_{li}`. -/
noncomputable def contrastRow (j i l : Fin 4) : ℝ :=
  screenRow μ j {i} {i} + screenRow μ j {l} {l} -
    screenRow μ j {i} {l} - screenRow μ j {l} {i}

/-- Screen ratio `v = Q_c / (Q_c + Q_d)` (also `s(μ)` in `ExactFace`). -/
noncomputable def auxV : ℝ :=
  probeMissProb μ screenProbeC / (probeMissProb μ screenProbeC + probeMissProb μ screenProbeD)

/-- The eight auxiliary scalar readings, four for activities and four for orientations. -/
noncomputable def auxU (idx : Fin 8) : ℝ :=
  if hlt : idx.val < 4 then
    let i : Fin 4 := ⟨idx.val, hlt⟩
    let d := probeHitProb μ (weakProbe i) / scaleH μ - 1
    d ^ 2 / (d ^ 2 + ratioRho μ)
  else
    let i : Fin 4 := ⟨idx.val - 4, by omega⟩
    let d := orientedRow μ {i} ∅ - orientedRow μ ∅ {i}
    d ^ 2 / (d ^ 2 + 4 * ratioRho μ)

/-! ### Colour-word targets and moment readings -/

/-- Canonical `d`-element subset `B(j, d)` of `Fin 4 \ {j}` (`0 ≤ d ≤ 3`). -/
def avoidSubset (j : Fin 4) (d : ℕ) : Finset (Fin 4) :=
  ((Finset.univ.erase j).sort (· ≤ ·)).take d |>.toFinset

/-- Up to three other probes can be selected. -/
theorem card_avoidSubset (j : Fin 4) {d : ℕ} (hd : d ≤ 3) : (avoidSubset j d).card = d := by
  have hnodup : ((Finset.univ.erase j).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlen : ((Finset.univ.erase j).sort (· ≤ ·)).length = 3 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  rw [avoidSubset, List.toFinset_card_of_nodup hnodup.take, List.length_take, hlen]
  exact min_eq_left hd

/-- The distinguished probe is never selected. -/
theorem not_mem_avoidSubset (j : Fin 4) (d : ℕ) : j ∉ avoidSubset j d := by
  intro hj
  have hmem := List.mem_of_mem_take (List.mem_toFinset.1 hj)
  exact (Finset.mem_erase.1 ((Finset.mem_sort _).1 hmem)).1 rfl

/-- Observed colour-word moment `N̂_{jr}(μ, s)` for weak index `j ∈ {1, 2, 3}` (colours `2, 3, 4`)
and degree `0 ≤ r ≤ 3`. -/
noncomputable def netColourMoment (s : ℝ) (j : Fin 4) (r : ℕ) : ℝ :=
  (6 / s ^ 3) * ∑ d ∈ Finset.range (r + 1),
    ((Nat.choose r d : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ (r - d) * s ^ (-(d : ℤ)) *
      (screenRow μ j (avoidSubset j d) ∅ - midpointWeightedInc d s)

/-! ### Positivity of denominators on `massA μ > 0 ∧ massO μ > 0` -/

/-- The discrete partition separates the other terminals. -/
theorem sepOtherEvent_bot (i : Fin 6) : (⊥ : Setoid (Fin 8)) ∈ sepOtherEvent i := by
  intro x y _ _ hxy
  exact hxy

/-- The isolated anchor pair leaves all probes singletons. -/
theorem anchorPairPart_not_mem_probeHitEvent (i : Fin 6) :
    anchorPairPart ∉ probeHitEvent i := by
  simp only [probeHitEvent, Set.mem_ofPred_eq, not_not, IsSingleton, anchorPairPart,
    Setoid.block_rel]
  intro y hy
  rcases hy with rfl | ⟨hi, _⟩
  · rfl
  · rcases Set.mem_insert_iff.1 hi with h | h
    · exact absurd h (probeIdx_ne_anchorA i)
    · exact absurd (Set.mem_singleton_iff.1 h) (probeIdx_ne_anchorB i)

/-- The discrete partition contributes to every separation probability. -/
theorem massO_le_sepOtherProb {μ : Setoid (Fin 8) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (i : Fin 4) :
    massO μ ≤ sepOtherProb μ i := by
  rw [massO, ← lawProb_singleton μ ⊥]
  exact lawProb_mono hnn (Set.singleton_subset_iff.mpr (sepOtherEvent_bot _))

/-- The isolated anchor pair contributes to the probability of missing any probe. -/
theorem massA_le_probeMissProb {μ : Setoid (Fin 8) → ℝ} (hnn : ∀ π, 0 ≤ μ π)
    (hsum : ∑ π, μ π = 1) (i : Fin 6) : massA μ ≤ probeMissProb μ i := by
  have h := lawProb_union μ disjoint_compl_right (A := probeHitEvent i)
  rw [Set.union_compl_self, lawProb_univ, hsum, add_comm] at h
  rw [massA, ← lawProb_singleton μ anchorPairPart, probeMissProb, probeHitProb, h,
    add_sub_cancel_right]
  exact lawProb_mono hnn (Set.singleton_subset_iff.mpr (anchorPairPart_not_mem_probeHitEvent i))

/-- Positive reference masses give a positive ratio. -/
theorem ratioRho_pos {μ : Setoid (Fin 8) → ℝ} (hA : 0 < massA μ) (hO : 0 < massO μ) :
    0 < ratioRho μ := div_pos hO hA

/-- Positive reference masses give a positive weak scale. -/
theorem scaleH_pos {μ : Setoid (Fin 8) → ℝ} (hA : 0 < massA μ) (hO : 0 < massO μ) :
    0 < scaleH μ := pow_pos (ratioRho_pos hA hO) 4

end Readings

end Percolation.BondChain
