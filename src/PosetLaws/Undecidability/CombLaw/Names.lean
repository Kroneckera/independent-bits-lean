/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw.Defs
public import PosetLaws.Tools.Combinatorics.RankIn

/-!
# The name experiment of the comparison law

Outline: GUIDE.md §6.7.

A configuration with counts `c` gives each type `i` a set of `slotNum (cᵢ)` names in `Fin n`.
Slot `0` of a type is named by its least name, slot `1` by its largest, and the rank of a slot
is the dense rank of its name among all names; the twelve bits of a configuration are read off
the names with the precedence of the comparison law.

Statement in words: the ranking of a configuration is valid and its report is the report of
the ranking; each valid ranking with `k` ranks comes from exactly `n.choose k` configurations
(those with a given set of all names are determined by it). Hence a sum over configurations
is the sum over valid rankings weighted by `n.choose k`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools

variable {n : ℕ}

/-- Configurations of the name experiment with counts `c`. -/
def cfgSet (n : ℕ) (c : Counts) : Finset (Fin 3 → Finset (Fin n)) :=
  Fintype.piFinset fun i => powersetCard (slotNum (c i)) univ

/-- The rank of slot `m` of the name set `H` among all names `U`: slot `0` is the least name of
`H`, slot `1` the largest. -/
def hitRank (U H : Finset (Fin n)) (m : Fin 2) : ℕ :=
  if m = 0 then (U.filter fun v => ∀ w ∈ H, v < w).card
  else (U.filter fun v => ∃ w ∈ H, v < w).card

/-- The normalized ranking of a configuration. -/
def cfgRank (c : Counts) (H : Fin 3 → Finset (Fin n)) : Ranking := fun i m =>
  if slotPresent c i m = true then ⟨min (hitRank (univ.biUnion H) (H i) m) 5, by omega⟩ else 0

/-- The sign report of a configuration for the pair `π`, with the precedence of `signReport`. -/
def cfgSign (c : Counts) (H : Fin 3 → Finset (Fin n)) (π a : Fin 3) : Bool :=
  if (c (typePair π).1 : ℕ) = 0 ∨ (c (typePair π).2 : ℕ) = 0 then false
  else if (c (typePair π).1 : ℕ) = 3 ∨ (c (typePair π).2 : ℕ) = 3 then true
  else decide (∃ u ∈ H (typePair π).1, ∃ v ∈ H (typePair π).2, rankSign u v = a)

/-- The twelve reported bits of a configuration. -/
def cfgReport (c : Counts) (H : Fin 3 → Finset (Fin n)) : Cube 12 := fun j =>
  if h : (j : ℕ) < 3 then decide (0 < (c ⟨j, h⟩ : ℕ))
  else cfgSign c H ⟨((j : ℕ) - 3) / 3, by omega⟩ ⟨((j : ℕ) - 3) % 3, by omega⟩

/-! ### Configurations and their names -/

/-- The number of names of type `i` is the number of its slots. -/
theorem card_of_mem_cfgSet {c : Counts} {H : Fin 3 → Finset (Fin n)} (hH : H ∈ cfgSet n c)
    (i : Fin 3) : (H i).card = slotNum (c i) :=
  (mem_powersetCard.1 (Fintype.mem_piFinset.1 hH i)).2

theorem slotPresent_iff_of_mem {c : Counts} {H : Fin 3 → Finset (Fin n)} (hH : H ∈ cfgSet n c)
    (i : Fin 3) (m : Fin 2) : slotPresent c i m = true ↔ (m : ℕ) < (H i).card := by
  rw [slotPresent_eq_true_iff, card_of_mem_cfgSet hH i]

/-- The hit rank of slot `0` is the rank of the least name of `H`. -/
theorem hitRank_zero_eq_of_forall_le (S H : Finset (Fin n)) {u : Fin n} (hu : u ∈ H)
    (hmin : ∀ w ∈ H, u ≤ w) : hitRank S H 0 = rankIn S u := by
  rw [hitRank, ite_eq_left rfl, rankIn]
  exact congrArg card (filter_congr fun v _ =>
    ⟨fun h => h u hu, fun h w hw => lt_of_lt_of_le h (hmin w hw)⟩)

/-- The hit rank of slot `1` is the rank of the largest name of `H`. -/
theorem hitRank_one_eq_of_forall_le (S H : Finset (Fin n)) {u : Fin n} (hu : u ∈ H)
    (hmax : ∀ w ∈ H, w ≤ u) : hitRank S H 1 = rankIn S u := by
  rw [hitRank, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), rankIn]
  exact congrArg card (filter_congr fun v _ =>
    ⟨fun ⟨w, hw, hvw⟩ => lt_of_lt_of_le hvw (hmax w hw), fun h => ⟨u, hu, h⟩⟩)

theorem slot_mem_biUnion {H : Fin 3 → Finset (Fin n)} {i : Fin 3} {x : Fin n} (hx : x ∈ H i) :
    x ∈ univ.biUnion H :=
  mem_biUnion.2 ⟨i, mem_univ _, hx⟩

/-- The names of the present slots: slot `m` of type `i` is named by the least (`m = 0`) or
largest (`m = 1`) element of `H i`; its rank is the dense rank of its name among all names; the
names of the present slots of type `i` are exactly the elements of `H i`. -/
theorem exists_slotName (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) :
    ∃ name : Fin 3 → Fin 2 → Fin n,
      (∀ i m, slotPresent c i m = true → name i m ∈ H i ∧
        hitRank (univ.biUnion H) (H i) m = rankIn (univ.biUnion H) (name i m)) ∧
      (∀ i, ∀ u ∈ H i, ∃ m, slotPresent c i m = true ∧ name i m = u) ∧
      (∀ i, (c i : ℕ) = 2 → name i 0 < name i 1) := by
  classical
  refine ⟨fun i m => if h : (H i).Nonempty then
      (if m = 0 then (H i).min' h else (H i).max' h) else ⟨0, hn⟩, ?_, ?_, ?_⟩
  · intro i m hp
    have hi : (H i).Nonempty :=
      card_pos.1 (by have := (slotPresent_iff_of_mem hH i m).1 hp; omega)
    simp only [dite_eq_left hi]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · rw [ite_eq_left rfl]
      exact ⟨min'_mem _ _, hitRank_zero_eq_of_forall_le _ _ (min'_mem _ _) (min'_le _)⟩
    · rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      exact ⟨max'_mem _ _, hitRank_one_eq_of_forall_le _ _ (max'_mem _ _) (le_max' _)⟩
  · intro i u hu
    have hi : (H i).Nonempty := ⟨u, hu⟩
    simp only [dite_eq_left hi]
    by_cases h0 : u = (H i).min' hi
    · exact ⟨0, (slotPresent_iff_of_mem hH i 0).2 (card_pos.2 hi), h0.symm⟩
    -- a second name: the type has two names and `u` is the largest
    have hmin : (H i).min' hi < u := lt_of_le_of_ne (min'_le _ _ hu) (Ne.symm h0)
    have hc2 : (H i).card = 2 := le_antisymm
      ((card_of_mem_cfgSet hH i).trans_le (slotNum_le_two _))
      (one_lt_card.2 ⟨_, min'_mem _ _, u, hu, hmin.ne⟩)
    refine ⟨1, (slotPresent_iff_of_mem hH i 1).2 (by simp [hc2]), ?_⟩
    rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    by_contra hne
    have := two_lt_card.2 ⟨_, min'_mem _ _, u, hu, _, max'_mem _ _, hmin.ne,
      (hmin.trans_le (le_max' _ _ hu)).ne, fun h => hne h.symm⟩
    omega
  · intro i hc
    have hcard : (H i).card = 2 := by rw [card_of_mem_cfgSet hH i, slotNum_eq_of_le hc.le, hc]
    have hi : (H i).Nonempty := card_pos.1 (by omega)
    dsimp only
    rw [dite_eq_left hi, dite_eq_left hi, ite_eq_left rfl,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    exact min'_lt_max'_of_card _ (by omega)

theorem card_biUnion_le_six {c : Counts} {H : Fin 3 → Finset (Fin n)} (hH : H ∈ cfgSet n c) :
    (univ.biUnion H).card ≤ 6 :=
  calc (univ.biUnion H).card ≤ ∑ i, (H i).card := card_biUnion_le
    _ = slotCount c := by
        rw [slotCount_eq_sum]; exact sum_congr rfl fun i _ => card_of_mem_cfgSet hH i
    _ ≤ 6 := slotCount_le_six c

/-- The value of a present slot's rank is its hit rank (the `min … 5` is inert). -/
theorem cfgRank_val (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) {i : Fin 3} {m : Fin 2} (hp : slotPresent c i m = true) :
    ((cfgRank c H i m : Fin 6) : ℕ) = hitRank (univ.biUnion H) (H i) m := by
  obtain ⟨name, h1, -, -⟩ := exists_slotName hn hH
  have := rankIn_lt_card (slot_mem_biUnion (h1 i m hp).1)
  have := card_biUnion_le_six hH
  rw [cfgRank, ite_eq_left hp]
  exact Nat.min_eq_left (by rw [(h1 i m hp).2]; omega)

theorem image_val_rankSet_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) :
    (rankSet c (cfgRank c H)).image Fin.val =
      (univ.biUnion H).image (rankIn (univ.biUnion H)) := by
  obtain ⟨name, h1, h2, -⟩ := exists_slotName hn hH
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, m, hp, rfl⟩ := mem_rankSet_iff.1 hx
    exact ⟨name i m, slot_mem_biUnion (h1 i m hp).1, by rw [cfgRank_val hn hH hp, (h1 i m hp).2]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hu
    obtain ⟨m, hp, rfl⟩ := h2 i u hi
    exact ⟨cfgRank c H i m, mem_rankSet_iff.2 ⟨i, m, hp, rfl⟩,
      by rw [cfgRank_val hn hH hp, (h1 i m hp).2]⟩

theorem rankCount_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) : rankCount c (cfgRank c H) = (univ.biUnion H).card := by
  rw [rankCount, ← card_image_of_injective _ Fin.val_injective, image_val_rankSet_cfgRank hn hH,
    image_rankIn, card_range]

theorem validRanking_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) : validRanking c (cfgRank c H) = true := by
  simp only [validRanking, decide_eq_true_eq]
  refine ⟨fun i m hp => by simp [cfgRank, hp], fun l => ?_, fun i hc => ?_⟩
  · have hkey := image_val_rankSet_cfgRank hn hH
    rw [rankCount_cfgRank hn hH, ← mem_range, ← image_rankIn, ← hkey]
    exact Fin.val_injective.mem_finset_image.symm
  · obtain ⟨name, h1, -, h3⟩ := exists_slotName hn hH
    have hcard : (H i).card = 2 := by rw [card_of_mem_cfgSet hH i, slotNum_eq_of_le hc.le, hc]
    have p0 : slotPresent c i 0 = true := (slotPresent_iff_of_mem hH i 0).2 (by simp [hcard])
    have p1 : slotPresent c i 1 = true := (slotPresent_iff_of_mem hH i 1).2 (by simp [hcard])
    rw [Fin.lt_def, cfgRank_val hn hH p0, cfgRank_val hn hH p1, (h1 i 0 p0).2, (h1 i 1 p1).2]
    exact (rankIn_lt_rankIn_iff (slot_mem_biUnion (h1 i 0 p0).1)).2 (h3 i hc)

/-- Two names compare as their ranks in a set that contains them. -/
theorem rankSign_eq_of_rankIn {S : Finset (Fin n)} {u v : Fin n} {a b : Fin 6} (hu : u ∈ S)
    (hv : v ∈ S) (ha : (a : ℕ) = rankIn S u) (hb : (b : ℕ) = rankIn S v) :
    rankSign a b = rankSign u v := by
  have hlt : a < b ↔ u < v := by rw [Fin.lt_def, ha, hb]; exact rankIn_lt_rankIn_iff hu
  have heq : a = b ↔ u = v := by
    rw [Fin.ext_iff, ha, hb]
    exact (rankIn_injOn S).eq_iff hu hv
  unfold rankSign
  simp only [hlt, heq]

theorem signReport_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) (π a : Fin 3) :
    signReport c (cfgRank c H) π a = cfgSign c H π a := by
  unfold signReport cfgSign
  split_ifs
  · rfl
  · rfl
  obtain ⟨name, h1, h2, -⟩ := exists_slotName hn hH
  have hval : ∀ i m, slotPresent c i m = true →
      ((cfgRank c H i m : Fin 6) : ℕ) = rankIn (univ.biUnion H) (name i m) :=
    fun i m hp => by rw [cfgRank_val hn hH hp, (h1 i m hp).2]
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨m, m', hp, hp', hc⟩
    exact ⟨name _ m, (h1 _ m hp).1, name _ m', (h1 _ m' hp').1,
      (rankSign_eq_of_rankIn (slot_mem_biUnion (h1 _ m hp).1) (slot_mem_biUnion (h1 _ m' hp').1)
        (hval _ m hp) (hval _ m' hp')).symm.trans hc⟩
  · rintro ⟨u, hu, v, hv, hc⟩
    obtain ⟨m, hp, rfl⟩ := h2 _ u hu
    obtain ⟨m', hp', rfl⟩ := h2 _ v hv
    exact ⟨m, m', hp, hp', (rankSign_eq_of_rankIn (slot_mem_biUnion hu) (slot_mem_biUnion hv)
      (hval _ m hp) (hval _ m' hp')).trans hc⟩

theorem combReport_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) : combReport c (cfgRank c H) = cfgReport c H := by
  funext j
  unfold combReport cfgReport
  split_ifs
  · rfl
  · exact signReport_cfgRank hn hH _ _

/-! ### From a ranking and a set of names back to a configuration -/

/-- The configuration with ranking `r` and set of all names `S`: the names of type `i` are the
elements of `S` whose rank is the rank of a present slot of type `i`. -/
def cfgOfSet (c : Counts) (r : Ranking) (S : Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  fun i => S.filter fun u => ∃ m, slotPresent c i m = true ∧ rankIn S u = (r i m : ℕ)

/-- The ranks of the present slots of type `i` are `slotNum (c i)` distinct values. -/
theorem card_image_present_rank {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    (i : Fin 3) :
    ((univ.filter fun m : Fin 2 => slotPresent c i m = true).image
      fun m => (r i m : ℕ)).card = slotNum (c i) := by
  have hinj : Set.InjOn (fun m : Fin 2 => (r i m : ℕ))
      ↑(univ.filter fun m : Fin 2 => slotPresent c i m = true) := by
    intro m hm m' hm' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hm hm'
    fin_cases m <;> fin_cases m'
    · rfl
    · exact absurd heq (Fin.val_ne_of_ne (validRanking_slot_lt hr hm').ne)
    · exact absurd heq.symm (Fin.val_ne_of_ne (validRanking_slot_lt hr hm).ne)
    · rfl
  rw [card_image_of_injOn hinj, filter_congr fun m _ => slotPresent_eq_true_iff c i m]
  have hk := slotNum_le_two (c i)
  generalize slotNum (c i) = k at hk ⊢
  interval_cases k <;> decide

/-- A present slot `m` of type `i` has a name of rank `r i m` in `cfgOfSet c r S i`. -/
theorem cfgOfSet_slot {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {S : Finset (Fin n)} (hS : S.card = rankCount c r) {i : Fin 3} {m : Fin 2}
    (hm : slotPresent c i m = true) :
    ∃ u ∈ S, rankIn S u = (r i m : ℕ) ∧ u ∈ cfgOfSet c r S i := by
  have hlt : (r i m : ℕ) < rankCount c r :=
    ((of_decide_eq_true hr).2.1 (r i m)).1 (mem_rankSet_iff.2 ⟨i, m, hm, rfl⟩)
  have huS := S.orderEmbOfFin_mem hS ⟨(r i m : ℕ), hlt⟩
  have hrank := rankIn_orderEmbOfFin S hS ⟨(r i m : ℕ), hlt⟩
  exact ⟨_, huS, hrank, mem_filter.2 ⟨huS, m, hm, hrank⟩⟩

theorem cfgOfSet_mem {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {S : Finset (Fin n)} (hS : S.card = rankCount c r) : cfgOfSet c r S ∈ cfgSet n c := by
  refine Fintype.mem_piFinset.2 fun i => mem_powersetCard.2 ⟨subset_univ _, ?_⟩
  -- `rankIn S` maps the names of type `i` bijectively onto the ranks of its present slots
  have hinj : Set.InjOn (rankIn S) (cfgOfSet c r S i) := fun u hu v hv huv =>
    rankIn_injOn S (mem_filter.1 hu).1 (mem_filter.1 hv).1 huv
  rw [← card_image_present_rank hr i, ← card_image_of_injOn hinj]
  congr 1
  ext t
  simp only [mem_image, cfgOfSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨-, m, hm, hu⟩, rfl⟩
    exact ⟨m, hm, hu.symm⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨u, huS, hu, -⟩ := cfgOfSet_slot hr hS hm
    exact ⟨u, ⟨huS, m, hm, hu⟩, hu⟩

/-- Every name of `S` lies in some type's configuration. -/
theorem biUnion_cfgOfSet {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {S : Finset (Fin n)} (hS : S.card = rankCount c r) : univ.biUnion (cfgOfSet c r S) = S := by
  ext u
  rw [mem_biUnion]
  refine ⟨fun ⟨i, _, hu⟩ => (mem_filter.1 hu).1, fun hu => ?_⟩
  have hlt := rankIn_lt_card hu
  have hk := (rankCount_le_slotCount c r).trans (slotCount_le_six c)
  have hmem : (⟨rankIn S u, by omega⟩ : Fin 6) ∈ rankSet c r :=
    ((of_decide_eq_true hr).2.1 _).2 (by rw [← hS]; exact hlt)
  obtain ⟨i, m, hp, hrm⟩ := mem_rankSet_iff.1 hmem
  exact ⟨i, mem_univ _, mem_filter.2 ⟨hu, m, hp, by rw [hrm]⟩⟩

/-- The hit ranks of `cfgOfSet c r S` are the ranks `r`: the names of type `i` carry the ranks
of its present slots, and these are ordered. -/
theorem hitRank_cfgOfSet {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {S : Finset (Fin n)} (hS : S.card = rankCount c r) {i : Fin 3} {m : Fin 2}
    (hm : slotPresent c i m = true) : hitRank S (cfgOfSet c r S i) m = (r i m : ℕ) := by
  obtain ⟨u, huS, hrank, huH⟩ := cfgOfSet_slot hr hS hm
  fin_cases m
  · refine (hitRank_zero_eq_of_forall_le S _ huH fun w hw => ?_).trans hrank
    obtain ⟨hwS, m', hm', hrw⟩ := mem_filter.1 hw
    refine not_lt.1 fun hlt => ?_
    have h := (rankIn_lt_rankIn_iff hwS).2 hlt
    rw [hrw, hrank] at h
    fin_cases m'
    · exact lt_irrefl _ h
    · exact absurd h (not_lt.2 (Fin.le_def.1 (validRanking_slot_lt hr hm').le))
  · refine (hitRank_one_eq_of_forall_le S _ huH fun w hw => ?_).trans hrank
    obtain ⟨hwS, m', hm', hrw⟩ := mem_filter.1 hw
    refine not_lt.1 fun hlt => ?_
    have h := (rankIn_lt_rankIn_iff huS).2 hlt
    rw [hrw, hrank] at h
    fin_cases m'
    · exact absurd h (not_lt.2 (Fin.le_def.1 (validRanking_slot_lt hr hm).le))
    · exact lt_irrefl _ h

theorem cfgRank_cfgOfSet (hn : 0 < n) {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {S : Finset (Fin n)} (hS : S.card = rankCount c r) : cfgRank c (cfgOfSet c r S) = r := by
  funext i m
  apply Fin.ext
  by_cases hm : slotPresent c i m = true
  · rw [cfgRank_val hn (cfgOfSet_mem hr hS) hm, biUnion_cfgOfSet hr hS, hitRank_cfgOfSet hr hS hm]
  · have hm' : slotPresent c i m = false := by simpa using hm
    simp [cfgRank, hm', (of_decide_eq_true hr).1 i m hm']

theorem cfgOfSet_cfgRank (hn : 0 < n) {c : Counts} {H : Fin 3 → Finset (Fin n)}
    (hH : H ∈ cfgSet n c) : cfgOfSet c (cfgRank c H) (univ.biUnion H) = H := by
  obtain ⟨name, hpres, hcov, -⟩ := exists_slotName hn hH
  funext i
  ext u
  simp only [cfgOfSet, mem_filter]
  constructor
  · rintro ⟨huU, m, hm, heq⟩
    rw [cfgRank_val hn hH hm, (hpres i m hm).2] at heq
    rw [rankIn_injOn _ huU (slot_mem_biUnion (hpres i m hm).1) heq]
    exact (hpres i m hm).1
  · intro hu
    obtain ⟨m, hm, rfl⟩ := hcov i u hu
    exact ⟨slot_mem_biUnion hu, m, hm, by rw [cfgRank_val hn hH hm, (hpres i m hm).2]⟩

/-! ### Counting configurations -/

/-- Each normalized ranking with `k` ranks comes from `n.choose k` configurations: those with a
given set of all names `S`, `#S = k`, are determined by `S`. -/
theorem card_filter_cfgRank (hn : 0 < n) {c : Counts} {r : Ranking}
    (hr : validRanking c r = true) :
    ((cfgSet n c).filter fun H => cfgRank c H = r).card = n.choose (rankCount c r) := by
  rw [show n.choose (rankCount c r) = (powersetCard (rankCount c r) (univ : Finset (Fin n))).card
    by simp]
  refine card_nbij' (fun H => univ.biUnion H) (cfgOfSet c r) ?_ ?_ ?_ ?_
  · intro H hH
    rw [coe_filter] at hH
    rw [mem_coe, mem_powersetCard, ← hH.2, rankCount_cfgRank hn hH.1]
    exact ⟨subset_univ _, rfl⟩
  · intro S hS
    rw [mem_coe, mem_powersetCard] at hS
    rw [coe_filter]
    exact ⟨cfgOfSet_mem hr hS.2, cfgRank_cfgOfSet hn hr hS.2⟩
  · intro H hH
    rw [coe_filter] at hH
    simp only
    rw [← hH.2]
    exact cfgOfSet_cfgRank hn hH.1
  · intro S hS
    rw [mem_coe, mem_powersetCard] at hS
    exact biUnion_cfgOfSet hr hS.2

theorem card_cfgSet (c : Counts) : (cfgSet n c).card = ∏ i, n.choose (slotNum (c i)) := by
  simp only [cfgSet, Fintype.card_piFinset, card_powersetCard, card_univ, Fintype.card_fin]

/-- A sum over configurations is the sum over valid rankings weighted by `n.choose k`. -/
theorem sum_cfgSet (hn : 0 < n) {M : Type*} [AddCommMonoid M] (c : Counts) (g : Ranking → M) :
    ∑ H ∈ cfgSet n c, g (cfgRank c H) =
      ∑ r, if validRanking c r = true then n.choose (rankCount c r) • g r else 0 := by
  rw [← sum_fiberwise_of_maps_to (s := cfgSet n c) (t := univ) (g := cfgRank c)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun H hH => congrArg g (mem_filter.1 hH).2, sum_const]
  split_ifs with hr
  · rw [card_filter_cfgRank hn hr]
  · have : (cfgSet n c).filter (fun H => cfgRank c H = r) = ∅ :=
      filter_eq_empty_iff.2 fun H hH hHr => hr (by rw [← hHr]; exact validRanking_cfgRank hn hH)
    rw [this, card_empty, zero_smul]

theorem sum_choose_rankCount (hn : 0 < n) (c : Counts) :
    ∑ r, (if validRanking c r = true then n.choose (rankCount c r) else 0) =
      ∏ i, n.choose (slotNum (c i)) := by
  rw [← card_cfgSet, card_eq_sum_ones, sum_cfgSet hn c (fun _ => (1 : ℕ))]
  simp

end PosetLaws.Undecidability
