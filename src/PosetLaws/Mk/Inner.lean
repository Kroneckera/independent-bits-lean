/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Dual
public import PosetLaws.Mk.Region

/-!
# Every law of the region `I_k` comes from `k + 1` independent bits

Statement in words (`regionI_subset_finiteImageLawsDim`): every law on the star `Mₖ` with
`H ≥ 0` and `∏ᵢ (M + aᵢ) ≤ M^(k-1)`, `M` the mass of the heavier pole, is the law of an increasing
map of `k + 1` independent bits.

Two maps are enough. The first one (`triggerMap`) has one trigger for every color and an override:
all bits off give the bottom, trigger `i` alone gives color `i`, everything else gives the top. It
produces every law of the region in which the bottom is the heavier pole
(`exists_readingLaw_triggerMap_eq`): if the bottom has mass `s > 0`, trigger `i` is on with
probability `aᵢ / (s + aᵢ)` and the override is off with probability `∏ᵢ (s + aᵢ) / s^(k-1) ≤ 1`.
If both poles are empty, then `H ≥ 0` leaves one color, and its trigger is always on. The second
map (`dualTriggerMap`) is the first one with both orders turned round (`Mk/Dual`); it produces the
laws in which the top is the heavier pole (`exists_readingLaw_dualTriggerMap_eq`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on five values.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube Function OrderDual PosetLaws.Laws

variable {k : ℕ}

/-! ### The bottom is the heavier pole -/

/-- The word in which the trigger of color `i` is on and all other bits are off. -/
def triggerWord (i : Fin k) : Fin (k + 1) → Bool := update ⊥ i.castSucc true

open Classical in
/-- The trigger map of `k + 1` bits: the bits `0, …, k - 1` are the triggers of the colors, bit `k`
is the override. All bits off give the bottom, trigger `i` alone gives color `i`, everything else
gives the top. -/
noncomputable def triggerMap (x : Fin (k + 1) → Bool) : Mk k :=
  if x = ⊥ then .bot else if h : ∃ i, x = triggerWord i then .atom h.choose else .top

theorem triggerWord_ne_bot (i : Fin k) : triggerWord i ≠ ⊥ := fun h => by
  simpa [triggerWord] using congrFun h i.castSucc

theorem triggerWord_injective : Injective (triggerWord (k := k)) := fun i j h => by
  by_contra hij
  have := congrFun h i.castSucc
  simp [triggerWord, update_of_ne ((Fin.castSucc_injective k).ne hij)] at this

/-- The value is the bottom exactly if all bits are off. -/
theorem triggerMap_eq_bot_iff {x : Fin (k + 1) → Bool} : triggerMap x = .bot ↔ x = ⊥ := by
  unfold triggerMap
  split_ifs <;> simp_all

/-- The value is color `i` exactly if trigger `i` is the only bit that is on. -/
theorem triggerMap_eq_atom_iff {x : Fin (k + 1) → Bool} {i : Fin k} :
    triggerMap x = .atom i ↔ x = triggerWord i := by
  unfold triggerMap
  split_ifs with h h'
  · simp [h, (triggerWord_ne_bot i).symm]
  · rw [Mk.atom.injEq]
    exact ⟨fun hi => hi ▸ h'.choose_spec,
      fun hx => triggerWord_injective (h'.choose_spec.symm.trans hx)⟩
  · simpa using fun hx => h' ⟨i, hx⟩

/-- The trigger map is increasing. -/
theorem monotone_triggerMap : Monotone (triggerMap (k := k)) := fun x y hxy => by
  cases hy : triggerMap y with
  | bot =>
    rw [triggerMap_eq_bot_iff] at hy
    rw [triggerMap_eq_bot_iff.2 (le_bot_iff.1 (hy ▸ hxy))]
  | atom i =>
    rw [triggerMap_eq_atom_iff] at hy
    rw [le_atom_iff, triggerMap_eq_bot_iff, triggerMap_eq_atom_iff]
    -- below a word with one bit there are only this word and the word of zeros
    refine or_iff_not_imp_left.2 fun hx => le_antisymm (hy ▸ hxy) fun j => ?_
    obtain ⟨l, hl⟩ : ∃ l, x l = true := by
      by_contra hcon
      exact hx (funext fun l => by simpa using not_exists.1 hcon l)
    have hli : l = i.castSucc := by
      by_contra hne
      have := hxy l
      rw [hl, hy, triggerWord, update_of_ne hne] at this
      exact Bool.noConfusion (Bool.le_iff_imp.1 this rfl)
    by_cases hj : j = i.castSucc
    · rw [hj, ← hli, hl]
      exact le_top
    · simp [triggerWord, update_of_ne hj]
  | top => exact Or.inr (Or.inl rfl)

/-- The law of the trigger map at the bottom: all bits are off. -/
theorem readingLaw_triggerMap_bot (p : Fin (k + 1) → ℝ) :
    readingLaw p triggerMap (.bot : Mk k) =
      (∏ i : Fin k, (1 - p i.castSucc)) * (1 - p (Fin.last k)) := by
  simp only [readingLaw, triggerMap_eq_bot_iff, bernExp_ite_eq, bernWeight, Fin.prod_univ_castSucc]
  simp

/-- The law of the trigger map at color `i`: compare the word of trigger `i` with the word of
zeros. -/
theorem readingLaw_triggerMap_atom (p : Fin (k + 1) → ℝ) (i : Fin k) :
    readingLaw p triggerMap (.atom i) * (1 - p i.castSucc) =
      p i.castSucc * readingLaw p triggerMap (.bot : Mk k) := by
  simp only [readingLaw, triggerMap_eq_bot_iff, triggerMap_eq_atom_iff, bernExp_ite_eq, bernWeight]
  rw [← mul_prod_erase _ _ (mem_univ i.castSucc),
    ← mul_prod_erase _ (fun j => if (⊥ : Fin (k + 1) → Bool) j = true then _ else _)
      (mem_univ i.castSucc)]
  rw [prod_congr rfl fun j hj => by rw [triggerWord, update_of_ne (ne_of_mem_erase hj)]]
  simp [triggerWord]
  ring

/-- A law on `Mₖ` with `s = ν ⊥ > 0` and `∏ᵢ (s + aᵢ) ≤ s^(k-1)` is the law of the trigger map:
trigger `i` is on with probability `aᵢ / (s + aᵢ)`, and the override is off with probability
`∏ᵢ (s + aᵢ) / s^(k-1)`. -/
theorem exists_readingLaw_triggerMap_eq_of_prod_le {ν : Mk k → ℝ}
    (hν : ν ∈ simplex (Mk k)) (h0 : 0 < ν .bot)
    (h : ∏ i, (ν .bot + ν (.atom i)) ≤ ν .bot ^ (k - 1)) :
    ∃ p, IsBias p ∧ readingLaw p triggerMap = ν := by
  set s := ν .bot with hs
  have hpos : ∀ i, 0 < s + ν (.atom i) := fun i => add_pos_of_pos_of_nonneg h0 (hν.1 _)
  -- the probability that the override is off
  set κ := s * ∏ i, ((s + ν (.atom i)) / s) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg h0.le (prod_nonneg fun i _ => (div_pos (hpos i) h0).le)
  have hκ1 : κ ≤ 1 := by
    rw [hκ, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, mul_div_assoc',
      div_le_one (pow_pos h0 k)]
    rcases k with _ | n
    · have h1 := hν.2
      rw [sum_univ_mk, univ_eq_empty, sum_empty, add_zero, ← hs] at h1
      simpa using h1 ▸ le_add_of_nonneg_right (hν.1 .top)
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left h h0.le
  set p : Fin (k + 1) → ℝ := Fin.snoc (fun i => ν (.atom i) / (s + ν (.atom i))) (1 - κ) with hp
  have hpi : ∀ i : Fin k, p i.castSucc = ν (.atom i) / (s + ν (.atom i)) := fun i => by simp [hp]
  have hpl : p (Fin.last k) = 1 - κ := by simp [hp]
  have hqi : ∀ i : Fin k, 1 - p i.castSucc = s / (s + ν (.atom i)) := fun i => by
    rw [hpi, eq_div_iff (hpos i).ne', sub_mul, div_mul_cancel₀ _ (hpos i).ne']
    ring
  have hbias : IsBias p := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [hpl]
      exact ⟨sub_nonneg.2 hκ1, sub_le_self _ hκ0⟩
    · refine ⟨hpi i ▸ div_nonneg (hν.1 _) (hpos i).le, sub_nonneg.1 ?_⟩
      exact hqi i ▸ div_nonneg h0.le (hpos i).le
  have hbot : readingLaw p triggerMap (.bot : Mk k) = s := by
    rw [readingLaw_triggerMap_bot, hpl, sub_sub_cancel, hκ, mul_left_comm, ← prod_mul_distrib,
      prod_eq_one, mul_one]
    intro i _
    rw [hqi, div_mul_div_cancel₀ (hpos i).ne', div_self h0.ne']
  have hatom : ∀ i, readingLaw p triggerMap (.atom i) = ν (.atom i) := fun i => by
    have := readingLaw_triggerMap_atom p i
    rw [hbot, hqi, hpi, div_mul_eq_mul_div, mul_div_assoc'] at this
    have := (div_left_inj₀ (hpos i).ne').1 this
    exact mul_right_cancel₀ h0.ne' this
  refine ⟨p, hbias, funext fun v => ?_⟩
  have h1 : ∑ v, readingLaw p (triggerMap (k := k)) v = 1 := by
    simpa [bernExp_const] using sum_readingLaw_mul p (triggerMap (k := k)) fun _ => 1
  cases v with
  | bot => exact hbot
  | atom i => exact hatom i
  | top =>
    have h2 := hν.2
    rw [sum_univ_mk] at h1 h2
    simp only [hbot, hatom] at h1
    linarith

/-- **Both poles are empty.** Then `H ≥ 0` leaves only one color. -/
theorem exists_eq_single_of_poles_eq_zero {ν : Mk k → ℝ}
    (hν : ν ∈ simplex (Mk k)) (hb : ν .bot = 0) (ht : ν .top = 0)
    (hH : 0 ≤ Mk.H ν) : ∃ i, ν = Pi.single (.atom i) 1 := by
  have h1 := hν.2
  rw [sum_univ_mk, hb, ht, zero_add, add_zero] at h1
  have he : Mk.e 2 ν = 0 := by
    refine le_antisymm ?_ (e_nonneg hν.1 2)
    rw [Mk.H, hb, zero_mul, zero_sub] at hH
    exact neg_nonneg.1 hH
  obtain ⟨i, hi⟩ : ∃ i, ν (.atom i) ≠ 0 := by
    by_contra! hcon
    simp [hcon] at h1
  have hj : ∀ j, j ≠ i → ν (.atom j) = 0 := fun j hji => by
    by_contra hj0
    exact hji (card_le_one.1 (Nat.lt_succ_iff.1 (card_support_lt_of_e_eq_zero hν.1 he)) j
      (by simpa using hj0) i (by simpa using hi))
  rw [sum_eq_single i (fun j _ => hj j) fun h => absurd (mem_univ i) h] at h1
  refine ⟨i, funext fun v => ?_⟩
  cases v with
  | bot => simpa using hb
  | atom j =>
    by_cases hji : j = i
    · simp [hji, h1]
    · simp [hj j hji, hji]
  | top => simpa using ht

/-- One color has all the mass: its trigger is always on, and all other bits are always off. -/
theorem exists_readingLaw_triggerMap_eq_single (i : Fin k) :
    ∃ p, IsBias p ∧ readingLaw p triggerMap = Pi.single (.atom i : Mk k) 1 := by
  refine ⟨fun j => if triggerWord i j then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    funext fun v => ?_⟩
  rw [readingLaw, bernExp_ite_word fun x => if triggerMap x = v then (1 : ℝ) else 0,
    triggerMap_eq_atom_iff.2 rfl, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **The bottom is the heavier pole**: every such law of the region is a law of the trigger
map. -/
theorem exists_readingLaw_triggerMap_eq {ν : Mk k → ℝ} (hν : ν ∈ Mk.regionI k)
    (h : ν .top ≤ ν .bot) : ∃ p, IsBias p ∧ readingLaw p triggerMap = ν := by
  obtain ⟨hs, hH, hprod⟩ := hν
  rw [max_eq_left h] at hprod
  rcases (hs.1 .bot).eq_or_lt with h0 | h0
  · obtain ⟨i, rfl⟩ := exists_eq_single_of_poles_eq_zero hs h0.symm
      (le_antisymm (h0 ▸ h) (hs.1 _)) hH
    exact exists_readingLaw_triggerMap_eq_single i
  · exact exists_readingLaw_triggerMap_eq_of_prod_le hs h0 hprod

/-! ### The top is the heavier pole -/

/-- The trigger map with both orders turned round: all bits on give the top, all bits on except
trigger `i` give color `i`, everything else gives the bottom. -/
noncomputable def dualTriggerMap (x : Fin (k + 1) → Bool) : Mk k :=
  (dualIso k).symm (toDual (triggerMap fun i => !x i))

/-- The dual trigger map is increasing. -/
theorem monotone_dualTriggerMap : Monotone (dualTriggerMap (k := k)) :=
  monotone_orderIso_dual_comp_not _ monotone_triggerMap

/-- The region `I_k` is invariant under the exchange of the two poles. -/
theorem comp_dualIso_mem_regionI {ν : Mk k → ℝ} (hν : ν ∈ Mk.regionI k) :
    (fun v => ν (ofDual (dualIso k v))) ∈ Mk.regionI k := by
  obtain ⟨hs, hH, hprod⟩ := hν
  refine ⟨⟨fun v => hs.1 _, ?_⟩, ?_, ?_⟩
  · exact (((dualIso k).toEquiv.trans ofDual).sum_comp ν).trans hs.2
  · rwa [Mk.H, dualIso_bot, dualIso_top, mul_comm]
  · simpa only [dualIso_bot, dualIso_top, dualIso_atom, max_comm] using hprod

/-- **The top is the heavier pole**: every such law of the region is a law of the dual trigger
map. -/
theorem exists_readingLaw_dualTriggerMap_eq {ν : Mk k → ℝ}
    (hν : ν ∈ Mk.regionI k) (h : ν .bot ≤ ν .top) :
    ∃ p, IsBias p ∧ readingLaw p dualTriggerMap = ν := by
  obtain ⟨p, hp, hpν⟩ := exists_readingLaw_triggerMap_eq (comp_dualIso_mem_regionI hν) h
  refine ⟨_, hp.one_sub, (readingLaw_one_sub_orderIso_dual (dualIso k) p triggerMap).trans ?_⟩
  rw [hpν]
  funext v
  cases v <;> rfl

/-- **Every law of the region `I_k` comes from `k + 1` independent bits.** -/
theorem regionI_subset_finiteImageLawsDim (k : ℕ) :
    Mk.regionI k ⊆ finiteImageLawsDim (Mk k) (k + 1) := fun ν hν => by
  rcases le_total (ν .top) (ν .bot) with h | h
  · obtain ⟨p, hp, rfl⟩ := exists_readingLaw_triggerMap_eq hν h
    exact mem_finiteImageLawsDim_iff_readingLaw.2 ⟨p, _, hp, monotone_triggerMap, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := exists_readingLaw_dualTriggerMap_eq hν h
    exact mem_finiteImageLawsDim_iff_readingLaw.2 ⟨p, _, hp, monotone_dualTriggerMap, rfl⟩

/-- The laws of the region `I_k` are finite image laws. -/
theorem regionI_subset_finiteImageLaws (k : ℕ) :
    Mk.regionI k ⊆ finiteImageLaws (Mk k) := by
  rw [finiteImageLaws_eq_iUnion]
  exact (regionI_subset_finiteImageLawsDim k).trans (Set.subset_iUnion _ (k + 1))

end PosetLaws.Mk
