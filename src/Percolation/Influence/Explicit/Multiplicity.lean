/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Explicit.Scores
public import Percolation.Influence.Uniform.NeighbourScans

/-!
# Survival with multiplicity

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

The vertices have mass `0` and the hyperedges mass `1`; there are at most `m` hyperedges,
`B = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, and `s = 16 ^ j` is a scale with `j ≥ 2 B`. In the coupling
`auxLevels B q` of the levels of the auxiliary scales `r = 16 ^ (B + k)`, `k < B`, with a base level
`0.4985 ≤ q ≤ 1 / 2`, let `g_{i,r}` be the indicator of `k_{i,r} ≥ 2` at the level of `r`
(`Network.twoContacts`). Then (`Network.sum_bernExp_one_sub_twoContacts_mul_le`)
`∑_r ∑ᵢ E[(1 - g_{i,r}) (k_{i,s} - 1)₊] ≤ 0.4935 B ∑ᵢ E_q (k_{i,s} - 1)₊ + 2.1 B`:
on average more than half of the auxiliary scales see the large contacts of `s`.

The neighbours of `i` are scanned as in the bound that is uniform in the size of the network
(`Percolation.Influence.Uniform.NeighbourScans`). Here the errors may grow with the number of
hyperedges, so no cut is needed, and the sharper count of the lost clusters
(`Network.contacts_sub_one_mul_le_add_lostOther`) gives `3 C₁` for a scan bound with the constant
`C₁` (`Network.ScanBound.bernExp_sum_contacts_le_of_card_le`). The survival of an arm
(`Network.sum_scan_le_selected`, with the prefix factor `4`, `K = 2.01` and the threshold
`m ^ (-3)`) gives the scan bound with the constants `0.1645 B` and `B (m ^ (-3) + m ^ (-4))`
(`Network.scanBound_auxLevels`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Missed contacts without a cut -/

section Missed

variable {w : V → ℝ} {ν : E → ℝ}

/-- **Missed markers, the sharp count.** Let `x ≤ ω` be a lower word at the scale
`r > 0`, whose marker is `1[k_{i,r} ≥ 2 at x]`. When the marker is missed, `(k_{i,s} - 1)₊` is at
most the number of isolated heavy members of `i`, plus the losses after the first, plus, for every
heavy first open neighbour `z₀`, whether the first one other than `z₀` is lost. Indeed at most one
of them survives: either it is the first one, and all later ones are lost, or the first one is
lost. -/
theorem contacts_sub_one_mul_le_add_lostOther {s r : ℝ} (hr : 0 < r) (i : E) {ω x : E → Bool}
    (hx : x ≤ ω) :
    ((G.contacts w ν s ω i - 1 : ℕ) : ℝ) * (1 - if 2 ≤ G.contacts w ν r x i then 1 else 0) ≤
      #(G.isolatedHeavy w s i ω) + G.lostAfterFirst w ν s i ω x r + G.lostOther w ν s i ω x r := by
  classical
  by_cases h2 : 2 ≤ G.contacts w ν r x i
  · simp only [h2, ↓reduceIte, sub_self, mul_zero]
    positivity
  simp only [h2, ↓reduceIte, sub_zero, mul_one]
  have hk := G.contacts_le_card_add_card_heavyFirst (w := w) (ν := ν) s i ω
  set H := G.heavyFirst w ν s i ω
  suffices h : #H - 1 ≤ G.lostAfterFirst w ν s i ω x r + G.lostOther w ν s i ω x r by
    exact_mod_cast (by omega : G.contacts w ν s ω i - 1 ≤ #(G.isolatedHeavy w s i ω) +
      G.lostAfterFirst w ν s i ω x r + G.lostOther w ν s i ω x r)
  rcases H.eq_empty_or_nonempty with hH | hH
  · simp [hH]
  obtain ⟨z₁, hz₁, hmin⟩ := exists_min_image H (G.nbrRank i) hH
  rw [← card_erase_of_mem hz₁]
  by_cases hlow : G.atomMass w ν (Function.update x i false) (.inr z₁) < r
  · -- the first one is lost, and it is the first one other than every other one
    refine le_add_of_nonneg_of_le (Nat.zero_le _) (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (erase_subset z₁ H) fun _ _ _ => Nat.zero_le _))
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z₀ hz₀ => card_pos.2 ⟨z₁, mem_filter.2
      ⟨hz₁, (ne_of_mem_erase hz₀).symm, fun z' hz' _ => hmin z' hz', hlow⟩⟩
  · -- the first one survives, so all others are lost
    refine le_add_of_le_of_nonneg (card_le_card fun z hz => ?_) (Nat.zero_le _)
    obtain ⟨hne, hzH⟩ := mem_erase.1 hz
    refine mem_filter.2 ⟨hzH, ⟨z₁, hz₁, (hmin z hzH).lt_of_ne fun e => hne ?_⟩, not_le.1 fun h =>
      h2 (G.two_le_contacts_of_mem_firstOpen hr hx (G.heavyFirst_subset_firstOpen s i ω hzH)
        (G.heavyFirst_subset_firstOpen s i ω hz₁) hne h (not_lt.1 hlow))⟩
    exact (G.injOn_rank_heavyFirst s i ω hz₁ hzH e).symm

variable {G} {α : Type*} {L : ℕ} {s : ℝ} {i : E} {ℓ : ℕ → ℝ} {b : ℕ} {J : Finset α} {a : α → ℕ}
  {r : α → ℝ} {C₁ C₂ : ℝ}

/-- **Missed contacts without a cut.** Let the marker of the scale `r j` be `1[k_{i, r j} ≥ 2]` at
the level `ℓ (a j)`. Summed over the scales, the excess contacts of `i` at the threshold `s` whose
marker is missed are on average at most the isolated heavy members of `i`, `3 C₁` times the excess
contacts, and an error `(M + 1) M C₂ / ℓ b`, where `M ≥ |E|`. -/
theorem ScanBound.bernExp_sum_contacts_le_of_card_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂)
    (hs : 0 < s) (hβ : IsBias (levelBias (ι := E) ℓ L)) (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    (hb : b ≤ L) (hq : 0 < ℓ b) (ha : ∀ j ∈ J, a j ≤ b) (hr : ∀ j ∈ J, 0 < r j) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) {M : ℕ} (hM : Fintype.card E ≤ M) :
    bernExp (levelBias ℓ L) (fun ξ => ∑ j ∈ J,
        ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ) *
          (1 - if 2 ≤ G.contacts w ν (r j) (levelConfig (a j) ξ) i then 1 else 0)) ≤
      #J * bernExp (levelBias ℓ L) (fun ξ => (#(G.isolatedHeavy w s i (levelConfig b ξ)) : ℝ)) +
        3 * C₁ * bernExp (levelBias ℓ L) (fun ξ =>
          ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ)) +
        (M + 1) * M * (C₂ / ℓ b) := by
  have hfirst : ∀ ω, #(G.firstOpen i ω) ≤ M := fun ω => (card_le_univ _).trans hM
  have hafter := h.bernExp_sum_lostAfterFirst_le hs hβ h0 h1 hb hq ha hC₂
  have hother := h.bernExp_sum_lostOther_le hs hβ h0 h1 hb hq ha hC₁ hC₂ M
  simp only [hfirst, ite_true] at hother
  have hheavy : bernExp (levelBias ℓ L) (fun ξ =>
      ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ)) ≤
        bernExp (levelBias ℓ L) fun ξ => ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ) :=
    bernExp_mono hβ fun ξ => Nat.cast_le.2
      (Nat.sub_le_sub_right (G.card_heavyFirst_le_contacts i (levelConfig b ξ)) 1)
  have hF : bernExp (levelBias ℓ L) (fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ)) ≤ M :=
    (bernExp_mono hβ fun ξ => Nat.cast_le.2 (hfirst _)).trans_eq (bernExp_const _ _)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine (bernExp_mono hβ fun ξ => sum_le_sum fun j (hj : j ∈ J) =>
    G.contacts_sub_one_mul_le_add_lostOther (w := w) (ν := ν) (s := s) (hr j hj) i
      (levelConfig_mono (ha j hj) ξ)).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, bernExp_add, bernExp_const_mul]
  linarith only [hafter, hother, mul_le_mul_of_nonneg_left hheavy hC₁,
    mul_le_mul_of_nonneg_left hF (mul_nonneg (add_nonneg hM0 zero_le_one)
      (div_nonneg hC₂ hq.le))]

end Missed

/-! ### The auxiliary scales -/

/-- The auxiliary scale `16 ^ j`, `B ≤ j < 2 B`, has the index `2 (j - B) + 1`. -/
private theorem auxLevels_scale {B j : ℕ} (hj : j ∈ Ico B (2 * B)) (q : ℝ) :
    auxLevels B q (2 * (j - B) + 1) = scaleLow q j := by
  rw [mem_Ico] at hj
  rw [auxLevels_bot (by omega : j - B < B), Nat.add_sub_cancel' hj.1]

/-- The constant of survival of the auxiliary scales, for the threshold `m ^ (-3)`: at most
`0.1645 B`. -/
private theorem auxLevels_survivalConst_le {m B : ℕ} (hlog : Real.log m ≤ 22.268 * B) (q : ℝ) :
    √(2 * 2.01 ^ 2 * Real.log (((m : ℝ) ^ 3)⁻¹)⁻¹ *
        ∑ k ∈ range (4 * (Ico B (2 * B)).sup (16 ^ ·)), probeWeight (Ico B (2 * B)) (16 ^ ·)
          (fun j => q - auxLevels B q (2 * (j - B) + 1)) 4 k ^ 2) +
      2.01 ^ 2 * (4 : ℕ) * ∑ j ∈ Ico B (2 * B), ((16 ^ j : ℕ) : ℝ) *
        (q - auxLevels B q (2 * (j - B) + 1)) ^ 2 ≤ 0.1645 * B := by
  refine (survivalConst_le (Ico B (2 * B)) (N := B) (C := 1 / 400) (K := 2.01) (δ := 0.1643) 4
    (Nat.cast_le.2 (by rw [Nat.card_Ico]; omega)) (fun j hj => ?_) (by norm_num) ?_).trans ?_
  · rw [auxLevels_scale hj, sub_scaleLow, div_div]
    exact ⟨by positivity, le_rfl⟩
  · rw [inv_inv, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg B)

/-- **The scan bound of the auxiliary scales**: at a scale `16 ^ j`, `j ≥ 2 B`, along every scan of
hyperedges, the auxiliary scales lose on average at most `0.1645 B` per success and
`B (m ^ (-3) + m ^ (-4))` per trial. -/
theorem scanBound_auxLevels {m : ℕ} {B : ℕ} (hB : Nat.log (2 ^ 32) m = B) (hb : 2 ^ 8 ≤ B)
    {j : ℕ} (hj : 2 * B ≤ j) {q : ℝ} (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2) (i : E) :
    G.ScanBound (2 * B + 1) 0 1 (16 ^ j) i (auxLevels B q) (2 * B + 1) (Ico B (2 * B))
      (fun j' => 2 * (j' - B) + 1) (fun j' => 16 ^ j') (0.1645 * B)
        (B * (((m : ℝ) ^ 3)⁻¹ + ((m : ℝ) ^ 4)⁻¹)) := by
  have hB2 : 2 ≤ B := (by norm_num : 2 ≤ 2 ^ 8).trans hb
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (pos_of_one_le_log (hB ▸ Nat.one_le_two_pow.trans hb))
  have hlog := log_le_mul_natLog (hB ▸ hb)
  have hexc := sum_exp_mul_pow_le_card_mul (hB ▸ hb) (J := Ico B (2 * B))
    (fun j hj => hB ▸ (mem_Ico.1 hj).1) (u := fun j => auxLevels B q (2 * (j - B) + 1))
    fun j hj => ⟨auxLevels_scale hj q ▸ le_scaleLow hq (hB2.trans (mem_Ico.1 hj).1),
      (auxLevels_lt_one hB2 hq hq' _).le⟩
  have hcard : #(Ico B (2 * B)) = B := by rw [Nat.card_Ico]; omega
  rw [hB] at hlog
  rw [hcard] at hexc
  have hb0 := auxLevels_base B q
  have h := ScanBound.of_survivalConst_le (G := G) (w := 0) (ν := 1) (fun _ => le_rfl)
    (fun _ => le_rfl) (auxLevels_zero B q) (monotone_auxLevels hB2 hq)
    (auxLevels_lt_one hB2 hq hq') le_rfl
    (by rw [hb0]; linarith) (K := 2.01)
    (by rw [hb0]; exact (inv_anti₀ (by norm_num) hq).trans (by norm_num))
    (by rw [hb0]; exact (inv_anti₀ (by norm_num) (sub_le_sub_left hq' 1)).trans (by norm_num))
    (Ico B (2 * B)) (fun j' => 2 * (j' - B) + 1) (fun j' => 16 ^ j')
    (fun j' hj' => by rw [mem_Ico] at hj'; omega)
    (fun j' hj' => by
      have h1 : 1 / (400 * (4 : ℝ) ^ j') ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
      rw [hb0, auxLevels_scale hj', sub_scaleLow]
      linarith) (s := 16 ^ j)
    (fun j' hj' => by
      rw [mem_Ico] at hj'
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega))
    4 (inv_pos.2 (pow_pos hm 3)) (C₁ := 0.1645 * B)
    (C₂ := B * (((m : ℝ) ^ 3)⁻¹ + ((m : ℝ) ^ 4)⁻¹))
    (by simpa only [hb0] using auxLevels_survivalConst_le hlog q)
    (by rw [hcard, mul_add]; exact add_le_add le_rfl hexc) i
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The errors of the scans of one hyperedge: at most `2.1 B / m`. -/
private theorem scan_error_le {m q B : ℝ} (hm : 400 ≤ m) (hq : 0.4985 ≤ q) (hB : 0 ≤ B) :
    (m + 1) * m * (B * ((m ^ 3)⁻¹ + (m ^ 4)⁻¹) / q) ≤ 2.1 * B / m := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  calc _ = B * (1 + 1 / m) ^ 2 / q / m := by field_simp
    _ ≤ B * (1 + 1 / 400) ^ 2 / 0.4985 / m := by gcongr
    _ ≤ B * 2.1 / m := by
        rw [mul_div_assoc B]
        gcongr
        norm_num
    _ = 2.1 * B / m := by rw [mul_comm B]

/-- **Survival with multiplicity at one hyperedge** `i`:
`∑_r E[(k_{i,s} - 1)₊ (1 - g_{i,r})] ≤ 0.4935 B E_q (k_{i,s} - 1)₊ + 2.1 B / m`. -/
theorem bernExp_sum_contacts_mul_one_sub_le {m : ℕ} (hE : Fintype.card E ≤ m) {B : ℕ}
    (hB : Nat.log (2 ^ 32) m = B) (hb : 2 ^ 8 ≤ B) {j : ℕ} (hj : 2 * B ≤ j)
    {q : ℝ} (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2) (i : E) :
    bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ => ∑ j' ∈ Ico B (2 * B),
        ((G.contacts 0 1 (16 ^ j) (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ) *
          (1 - if 2 ≤ G.contacts 0 1 (16 ^ j') (levelConfig (2 * (j' - B) + 1) ξ) i
            then 1 else 0)) ≤
      0.4935 * B * bernExp (fun _ => q) (fun ω => ((G.contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ)) +
        2.1 * B / m := by
  have hB2 : 2 ≤ B := (by norm_num : 2 ≤ 2 ^ 8).trans hb
  have hm400 : (400 : ℝ) ≤ m := by
    exact_mod_cast ((by norm_num : 400 ≤ 16 ^ 3).trans (Nat.pow_le_pow_right (by norm_num)
      (by omega : 3 ≤ 8 * B))).trans (hB ▸ sixteen_pow_log_le
        (pos_of_one_le_log (hB ▸ Nat.one_le_two_pow.trans hb)).ne')
  have h1 := auxLevels_lt_one hB2 hq hq'
  have hβ : IsBias (levelBias (ι := E) (auxLevels B q) (2 * B + 1)) :=
    isBias_levelBias (monotone_auxLevels hB2 hq) h1
  have hiso : ∀ ω, #(G.isolatedHeavy 0 (16 ^ j) i ω) = 0 := fun ω =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ hv => hv.1.not_gt (pow_pos (by norm_num) j))
  have h := (G.scanBound_auxLevels hB hb hj hq hq' i).bernExp_sum_contacts_le_of_card_le
    (by positivity) hβ (auxLevels_zero B q) (fun k => (h1 k).ne) le_rfl
    (by rw [auxLevels_base]; linarith) (fun j' hj' => by rw [mem_Ico] at hj'; omega)
    (fun _ _ => by positivity) (by positivity) (by positivity) hE
  simp only [hiso, Nat.cast_zero, bernExp_const, mul_zero, zero_add, auxLevels_base] at h
  rw [bernExp_levelConfig (auxLevels_zero B q) (fun k => (h1 k).ne) le_rfl
    (fun ω => ((G.contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ)), auxLevels_base] at h
  exact h.trans (add_le_add (le_of_eq (by ring)) (scan_error_le hm400 hq (Nat.cast_nonneg B)))

/-- **Survival with multiplicity.** With at most `m` hyperedges of mass `1`,
`B = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, a scale `16 ^ j`, `j ≥ 2 B`, and a base level `0.4985 ≤ q ≤ 1 / 2`,
in the coupling `auxLevels B q`,
`∑_r ∑ᵢ E[(1 - g_{i,r}) (k_{i,s} - 1)₊] ≤ 0.4935 B ∑ᵢ E_q (k_{i,s} - 1)₊ + 2.1 B`. -/
theorem sum_bernExp_one_sub_twoContacts_mul_le {m : ℕ} (hE : Fintype.card E ≤ m) {B : ℕ}
    (hB : Nat.log (2 ^ 32) m = B) (hb : 2 ^ 8 ≤ B) {j : ℕ} (hj : 2 * B ≤ j)
    {q : ℝ} (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2) :
    ∑ a ∈ windowIndices B, ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
        (1 - G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ)) *
          ((G.contacts 0 1 (16 ^ j) (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ)) ≤
      0.4935 * B *
          ∑ i, bernExp (fun _ => q) (fun ω => ((G.contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ)) +
        2.1 * B := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (pos_of_one_le_log (hB ▸ Nat.one_le_two_pow.trans hb))
  calc _ = ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
        ∑ j' ∈ Ico B (2 * B), ((G.contacts 0 1 (16 ^ j) (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) :
          ℝ) * (1 - if 2 ≤ G.contacts 0 1 (16 ^ j') (levelConfig (2 * (j' - B) + 1) ξ) i
            then 1 else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← bernExp_finset_sum]
        refine bernExp_congr _ fun ξ => ?_
        rw [sum_windowIndices, sum_Ico_eq_sum_range, show 2 * B - B = B by omega]
        refine sum_congr rfl fun k _ => ?_
        rw [show (2 * k + 1) / 2 = k by omega, Nat.add_sub_cancel_left, mul_comm, twoContacts_def]
    _ ≤ ∑ i, (0.4935 * B * bernExp (fun _ => q)
          (fun ω => ((G.contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ)) + 2.1 * B / m) :=
        sum_le_sum fun i _ => G.bernExp_sum_contacts_mul_one_sub_le hE hB hb hj hq hq' i
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        refine add_le_add le_rfl ?_
        calc (Fintype.card E : ℝ) * (2.1 * B / m) ≤ m * (2.1 * B / m) := by gcongr
          _ = 2.1 * B := mul_div_cancel₀ _ hm.ne'

end Percolation.Network
