/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw.Law
public import PosetLaws.Laws.Product
public import PosetLaws.Laws.Reading
public import BernoulliCube.Product

/-!
# The comparison law at `s = 1/n` is a finite image law

Outline: GUIDE.md §6.7.

Statement in words: for `n ≥ 7` and `0 < t ≤ 1`, `w₁₂(1/n, t)` is the law of an explicit
monotone reading of independent bits. Per type: a hit bit of odds `t/n` for each name in
`Fin n` and an override bit; the count is three on an override, else the number of hits capped
at three; a type with count one or two names its hits, and the twelve bits are those of the
name experiment.

Route: the binomial bound `(1 + t/n)ⁿ ≤ D₀(1/n, t)` makes the override probability a bias; the
weight of the inputs of one type with count `k ≤ 2` and hits `H` is `(t/n)ᵏ / D₀`, and the
count three takes the rest; regrouping the product weight by counts and configurations and
counting configurations by rankings (the name experiment) gives `w₁₂(1/n, t)`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Laws

variable {n : ℕ}

/-- The inputs of one type: a hit bit for each name (`some u`) and an override bit (`none`). -/
abbrev TypeInput (n : ℕ) : Type := Option (Fin n) → Bool

/-- The hits of one type. -/
def typeHits (z : TypeInput n) : Finset (Fin n) := univ.filter fun u => z (some u)

/-- The count of one type: three on an override, else the number of hits capped at three. -/
def typeCount (z : TypeInput n) : Fin 4 :=
  if z none = true then 3 else ⟨min (typeHits z).card 3, by omega⟩

/-- The names of one type in the configuration: its hits when its count is one or two. -/
def typeCfg (z : TypeInput n) : Finset (Fin n) :=
  if (typeCount z : ℕ) ≤ 2 then typeHits z else ∅

/-- The input of one type with hits `H` and no override. -/
def hitInput (H : Finset (Fin n)) : TypeInput n := fun o => o.elim false fun u => decide (u ∈ H)

/-- The reading of the realization. -/
def realMap (x : Fin 3 × Option (Fin n) → Bool) : Cube 12 :=
  cfgReport (fun i => typeCount fun o => x (i, o)) (fun i => typeCfg fun o => x (i, o))

/-- The non-override probability `(1 + t/n)ⁿ / D₀` at `s = 1/n`. -/
noncomputable def keepProb (n : ℕ) (t : ℝ) : ℝ := (1 + t / n) ^ n / countNorm (1 / n) t

/-- Success probabilities of one type: the override and the hits of odds `t/n`. -/
noncomputable def typeBias (n : ℕ) (t : ℝ) (o : Option (Fin n)) : ℝ :=
  o.elim (1 - keepProb n t) fun _ => t / (n + t)

/-- `2 ^ (k+1) ≤ (3+k)!`. -/
theorem two_pow_succ_le_factorial_add (k : ℕ) : 2 ^ (k + 1) ≤ (3 + k).factorial := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show 3 + (k + 1) = (3 + k) + 1 by omega, Nat.factorial_succ, pow_succ]
    nlinarith [ih]

/-- The term of `(1 + t/n)ⁿ` at `j = 3 + k` is at most `t³ (1/2)^(k+1)`. -/
theorem choose_term_le (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (t / n) ^ (3 + k) * (n.choose (3 + k) : ℝ) ≤ t ^ 3 * (1 / 2) ^ (k + 1) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hd : 0 ≤ (t / n) ^ (3 + k) := pow_nonneg (div_nonneg ht hnpos.le) _
  have h1 : (t / n) ^ (3 + k) * (n.choose (3 + k) : ℝ) ≤ t ^ (3 + k) / (3 + k).factorial := by
    calc (t / n) ^ (3 + k) * (n.choose (3 + k) : ℝ)
        ≤ (t / n) ^ (3 + k) * ((n : ℝ) ^ (3 + k) / (3 + k).factorial) :=
          mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div _ _) hd
      _ = t ^ (3 + k) / (3 + k).factorial := by
          rw [div_pow]; field_simp
  have h2 : t ^ (3 + k) ≤ t ^ 3 := pow_le_pow_of_le_one ht ht1 (by omega)
  have h3 : 1 / ((3 + k).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast two_pow_succ_le_factorial_add k
  calc (t / n) ^ (3 + k) * (n.choose (3 + k) : ℝ)
      ≤ t ^ (3 + k) / (3 + k).factorial := h1
    _ = t ^ (3 + k) * (1 / (3 + k).factorial) := div_eq_mul_one_div _ _
    _ ≤ t ^ 3 * (1 / 2) ^ (k + 1) := mul_le_mul h2 h3 (by positivity) (pow_nonneg ht 3)

/-- The first three terms of `(1 + t/n)ⁿ`: `1 + t + (1 - 1/n)/2 · t²`. -/
theorem sum_range_three_choose (hn : 1 ≤ n) (t : ℝ) :
    ∑ j ∈ range 3, (t / n) ^ j * (n.choose j : ℝ) = 1 + t + (1 - 1 / n) / 2 * t ^ 2 := by
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_choose_two, Nat.cast_one, pow_zero, pow_one, one_mul,
    zero_add]
  field_simp

theorem one_div_natCast_le_one (n : ℕ) : 1 / (n : ℝ) ≤ 1 :=
  sub_nonneg.1 (Nat.one_sub_one_div_cast_nonneg n)

/-- The binomial bound `(1 + t/n)ⁿ ≤ D₀(1/n, t)` for `0 ≤ t ≤ 1`. -/
theorem binom_le_countNorm (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t / n) ^ n ≤ countNorm (1 / n) t := by
  have hsum : (1 + t / n) ^ n = ∑ j ∈ range (n + 1), (t / n) ^ j * (n.choose j : ℝ) := by
    rw [add_comm (1 : ℝ) (t / n), add_pow]
    simp only [one_pow, mul_one]
  -- the terms `j ≥ 3` are at most `t³ (1/2)^(j-2)`
  have htail : ∑ k ∈ range (n + 1 - 3), (t / n) ^ (3 + k) * (n.choose (3 + k) : ℝ) ≤ t ^ 3 := by
    have hgeom : ∑ k ∈ range (n + 1 - 3), (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
      simp only [pow_succ, ← sum_mul]
      linarith [sum_geometric_two_le (n + 1 - 3)]
    calc _ ≤ ∑ k ∈ range (n + 1 - 3), t ^ 3 * (1 / 2) ^ (k + 1) :=
          sum_le_sum fun k _ => choose_term_le (by omega) ht ht1 k
      _ ≤ t ^ 3 := by
          rw [← mul_sum]
          exact mul_le_of_le_one_right (pow_nonneg ht 3) hgeom
  rw [countNorm, hsum, ← sum_range_add_sum_Ico _ (show 3 ≤ n + 1 by omega),
    sum_range_three_choose (by omega), sum_Ico_eq_sum_range]
  linarith

/-- The binomial bound `(1 + t/n)ⁿ ≤ D₀(1/n, t)` for `0 ≤ t ≤ 1`. -/
theorem keepProb_le_one (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : keepProb n t ≤ 1 := by
  unfold keepProb
  rw [div_le_one (countNorm_pos (one_div_natCast_le_one n) ht)]
  exact binom_le_countNorm hn ht ht1

theorem isBias_realBias (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsBias fun io : Fin 3 × Option (Fin n) => typeBias n t io.2 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk0 : 0 ≤ keepProb n t := by
    unfold keepProb
    have : 0 ≤ 1 + t / n := by have := div_nonneg ht hnpos.le; linarith
    exact div_nonneg (pow_nonneg this _) (countNorm_pos (one_div_natCast_le_one n) ht).le
  have hk1 := keepProb_le_one hn ht ht1
  unfold IsBias
  intro io
  rcases io with ⟨_, _ | u⟩
  · change 0 ≤ 1 - keepProb n t ∧ 1 - keepProb n t ≤ 1
    constructor <;> linarith
  · change 0 ≤ t / (n + t) ∧ t / (n + t) ≤ 1
    have hpos : (0 : ℝ) < n + t := by linarith
    exact ⟨div_nonneg ht hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- Hits grow with the input. -/
theorem typeHits_mono {z z' : TypeInput n} (h : z ≤ z') : typeHits z ⊆ typeHits z' := by
  intro u hu
  unfold typeHits at hu ⊢
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, Bool.le_iff_imp.mp (Pi.le_def.mp h (some u)) hu.2⟩

/-- The count of one type grows with the input. -/
theorem typeCount_mono {z z' : TypeInput n} (h : z ≤ z') : typeCount z ≤ typeCount z' := by
  unfold typeCount
  by_cases h0 : z none = true
  · have h0' : z' none = true := Bool.le_iff_imp.mp (Pi.le_def.mp h none) h0
    simp [h0, h0']
  · rw [ite_eq_right h0]
    have hc : (typeHits z).card ≤ (typeHits z').card := Finset.card_le_card (typeHits_mono h)
    by_cases h0' : z' none = true
    · rw [ite_eq_left h0']
      exact Fin.le_last _
    · rw [ite_eq_right h0']
      exact Fin.mk_le_mk.mpr (by omega)

/-- The names of one type grow with the input while both counts are at most two. -/
theorem typeCfg_subset {z z' : TypeInput n} (h : z ≤ z') (hc : (typeCount z : ℕ) ≤ 2)
    (hc' : (typeCount z' : ℕ) ≤ 2) : typeCfg z ⊆ typeCfg z' := by
  unfold typeCfg
  rw [ite_eq_left hc, ite_eq_left hc']
  exact typeHits_mono h

/-- The sign reports of a configuration are monotone in the counts and the names. -/
theorem cfgSign_mono {c c' : Counts} {H H' : Fin 3 → Finset (Fin n)}
    (hc : ∀ i, c i ≤ c' i) (hsub : ∀ i, (c i : ℕ) ≤ 2 → (c' i : ℕ) ≤ 2 → H i ⊆ H' i)
    (π a : Fin 3) (h : cfgSign c H π a = true) : cfgSign c' H' π a = true := by
  unfold cfgSign at h ⊢
  have hp : (c (typePair π).1 : ℕ) ≤ c' (typePair π).1 := hc _
  have hq : (c (typePair π).2 : ℕ) ≤ c' (typePair π).2 := hc _
  have := (c' (typePair π).1).isLt
  have := (c' (typePair π).2).isLt
  split_ifs at h ⊢ <;> first
    | rfl
    | (exfalso; omega)
    | (simp only [decide_eq_true_eq] at h ⊢
       obtain ⟨u, hu, v, hv, huv⟩ := h
       exact ⟨u, hsub _ (by omega) (by omega) hu, v, hsub _ (by omega) (by omega) hv, huv⟩)

theorem monotone_realMap : Monotone (realMap (n := n)) := by
  intro x x' hx
  have hz : ∀ i : Fin 3, typeCount (fun o => x (i, o)) ≤ typeCount (fun o => x' (i, o)) :=
    fun i => typeCount_mono (Pi.le_def.mpr fun o => Pi.le_def.mp hx (i, o))
  refine Pi.le_def.mpr fun j => ?_
  refine Bool.le_iff_imp.mpr fun h => ?_
  unfold realMap cfgReport at h ⊢
  by_cases hj : (j : ℕ) < 3
  · rw [dite_eq_left hj] at h ⊢
    rw [decide_eq_true_eq] at h ⊢
    exact lt_of_lt_of_le h (Fin.le_def.mp (hz ⟨(j : ℕ), hj⟩))
  · rw [dite_eq_right hj] at h ⊢
    exact cfgSign_mono (c := fun i => typeCount fun o => x (i, o))
      (c' := fun i => typeCount fun o => x' (i, o))
      (H := fun i => typeCfg fun o => x (i, o)) (H' := fun i => typeCfg fun o => x' (i, o))
      hz (fun i h1 h2 => typeCfg_subset (Pi.le_def.mpr fun o => Pi.le_def.mp hx (i, o)) h1 h2)
      _ _ h

/-- The algebra of the hit law: `(1 + t/n)ⁿ / D` times the weight of `k ≤ n` hits. -/
theorem keep_mul_hit_pow {t D : ℝ} (ht : 0 < t) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    (1 + t / n) ^ n / D * (t / (n + t)) ^ k * (1 - t / (n + t)) ^ (n - k) =
      (t / n) ^ k / D := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnt : (n : ℝ) + t ≠ 0 := by positivity
  have ha : (1 : ℝ) + t / n ≠ 0 := by positivity
  have e2 : 1 - t / (n + t) = 1 / (1 + t / n) := by
    field_simp
    ring
  have e1 : t / (n + t) = (t / n) / (1 + t / n) := by
    field_simp
  have hsplit : (1 + t / (n : ℝ)) ^ n = (1 + t / n) ^ k * (1 + t / n) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [e2, e1, hsplit, div_pow, one_div, inv_pow]
  field_simp

/-- The weight of the input with hits `H` and no override, at odds `t/(n+t)`. -/
theorem bernWeight_hits (t : ℝ) (H : Finset (Fin n)) :
    bernWeight (typeBias n t) (hitInput H) =
      keepProb n t * (t / (n + t)) ^ H.card * (1 - t / (n + t)) ^ (n - H.card) := by
  have hc1 : (univ.filter fun u : Fin n => u ∈ H) = H := by ext; simp
  have hc2 : (univ.filter fun u : Fin n => u ∉ H) = Hᶜ := by ext; simp
  unfold bernWeight
  rw [Fintype.prod_option]
  simp only [hitInput, typeBias, Option.elim, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [prod_ite, hc1, hc2, prod_const, prod_const, card_compl, Fintype.card_fin]
  ring

/-- The count and the configuration of a type with count at most two fix its hits. -/
theorem fiber_facts {z : TypeInput n} {k : Fin 4} {H : Finset (Fin n)}
    (hz : (typeCount z, typeCfg z) = (k, H)) (hk : (k : ℕ) ≤ 2) :
    z none = false ∧ typeHits z = H ∧ H.card = (k : ℕ) := by
  have h1 : (typeCount z : ℕ) = k := congrArg (fun p : Fin 4 × Finset (Fin n) => (p.1 : ℕ)) hz
  have h2 : typeCfg z = H := congrArg Prod.snd hz
  have hnone : z none = false := by
    by_contra h
    have h' : z none = true := by simpa using h
    unfold typeCount at h1
    simp [h'] at h1
    omega
  have hcfg : typeHits z = H := by
    unfold typeCfg at h2
    have hle : (typeCount z : ℕ) ≤ 2 := by omega
    simp only [hle, ↓reduceIte] at h2
    exact h2
  refine ⟨hnone, hcfg, ?_⟩
  rw [← hcfg]
  unfold typeCount at h1
  simp [hnone] at h1
  omega

/-- A type with count at most two is the input with hits its configuration. -/
theorem typeInput_eq_hits {z : TypeInput n} {k : Fin 4} {H : Finset (Fin n)}
    (hz : (typeCount z, typeCfg z) = (k, H)) (hk : (k : ℕ) ≤ 2) :
    z = hitInput H := by
  obtain ⟨hnone, hcfg, -⟩ := fiber_facts hz hk
  funext o
  cases o with
  | none => simp [hnone, hitInput, Option.elim]
  | some u =>
    have hu : z (some u) = true ↔ u ∈ H := by
      rw [← hcfg]
      simp [typeHits]
    cases h : z (some u) <;> simp_all [hitInput, Option.elim]

/-- The input with hits `H` has count `k` and configuration `H` when `#H = k ≤ 2`. -/
theorem fiber_hits_mem {H : Finset (Fin n)} {k : Fin 4} (hk : (k : ℕ) ≤ 2)
    (hH : H.card = (k : ℕ)) : (typeCount (hitInput H), typeCfg (hitInput H)) = (k, H) := by
  have hhits : typeHits (hitInput H) = H := by ext u; simp [typeHits, hitInput]
  have hcount : typeCount (hitInput H) = k :=
    Fin.ext (by simp [typeCount, hitInput, hhits, hH]; omega)
  simp [typeCfg, hcount, hk, hhits]

/-- The count weight of `k ≤ 2` is the number of `k`-sets times `(t/n)ᵏ`. -/
theorem countWeight_eq_choose (hn : 2 ≤ n) {t : ℝ} {k : Fin 4} (hk : (k : ℕ) ≤ 2) :
    countWeight (1 / n) t k = (n.choose k : ℝ) * (t / n) ^ (k : ℕ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  fin_cases k
  · simp [countWeight]
  · simp [countWeight]
    field_simp
  · simp [countWeight, Nat.cast_choose_two]
    field_simp
  · simp at hk

theorem countWeight_div_choose (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {k : Fin 4}
    (hk : (k : ℕ) ≤ 2) :
    countWeight (1 / n) t k / (countNorm (1 / n) t * n.choose k) =
      (t / n) ^ (k : ℕ) / countNorm (1 / n) t := by
  have hC : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hD := (countNorm_pos (one_div_natCast_le_one n) ht.le).ne'
  rw [countWeight_eq_choose hn hk]
  field_simp

/-- The fibre of a count `k ≤ 2` and a set `H`: the weight of the one input with hits `H`. -/
private theorem sum_fiber_le_two_aux (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {k : Fin 4}
    (hk : (k : ℕ) ≤ 2) (H : Finset (Fin n)) :
    ∑ z : TypeInput n with (typeCount z, typeCfg z) = (k, H),
        bernWeight (typeBias n t) z =
      if H.card = (k : ℕ) then (t / n) ^ (k : ℕ) / countNorm (1 / n) t else 0 := by
  by_cases hH : H.card = (k : ℕ)
  · simp only [hH, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem (hitInput H)
      (mem_filter.2 ⟨mem_univ _, fiber_hits_mem hk hH⟩)]
    · rw [bernWeight_hits, hH]
      unfold keepProb
      exact keep_mul_hit_pow ht (by omega) (by omega)
    · intro z hz hne
      exact absurd (typeInput_eq_hits (mem_filter.1 hz).2 hk) hne
  · simp only [hH, ↓reduceIte]
    refine Finset.sum_eq_zero fun z hz => ?_
    exact absurd (fiber_facts (mem_filter.1 hz).2 hk).2.2 hH

/-- The total weight of the counts `k ≤ 2`: `countWeight k / D`. -/
theorem sum_fiber_le_two (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {k : Fin 4} (hk : (k : ℕ) ≤ 2) :
    ∑ H : Finset (Fin n), ∑ z : TypeInput n with (typeCount z, typeCfg z) = (k, H),
        bernWeight (typeBias n t) z = countWeight (1 / n) t k / countNorm (1 / n) t := by
  have hc : (univ.filter fun H : Finset (Fin n) => H.card = (k : ℕ)) =
      powersetCard (k : ℕ) univ := by
    ext H
    simp [mem_powersetCard]
  rw [Finset.sum_congr rfl fun H _ => sum_fiber_le_two_aux hn ht hk H, Finset.sum_ite,
    sum_const_zero, add_zero, hc, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, countWeight_eq_choose hn hk]
  ring

/-- A type with count three has no configuration: the fibres with `H ≠ ∅` are empty. -/
theorem fiber_three_ne (t : ℝ) {H : Finset (Fin n)} (hH : H ≠ ∅) :
    ∑ z : TypeInput n with (typeCount z, typeCfg z) = (3, H),
        bernWeight (typeBias n t) z = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  have h := (mem_filter.1 hz).2
  have h1 : typeCount z = 3 := congrArg Prod.fst h
  have h2 : typeCfg z = H := congrArg Prod.snd h
  apply hH
  rw [← h2]
  unfold typeCfg
  have hle : ¬ ((typeCount z : ℕ) ≤ 2) := by
    rw [h1]
    decide
  simp only [hle, ↓reduceIte]

/-- The count-three weight is the complement of the counts `0, 1, 2`. -/
theorem sum_fiber_three_empty (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∑ z : TypeInput n with (typeCount z, typeCfg z) = (3, ∅),
        bernWeight (typeBias n t) z = countWeight (1 / n) t 3 / countNorm (1 / n) t := by
  have htot : ∑ p : Fin 4 × Finset (Fin n),
      ∑ z : TypeInput n with (typeCount z, typeCfg z) = p, bernWeight (typeBias n t) z = 1 :=
    (Finset.sum_fiberwise (univ : Finset (TypeInput n)) (fun z => (typeCount z, typeCfg z))
      (fun z => bernWeight (typeBias n t) z)).trans (sum_bernWeight _)
  rw [Fintype.sum_prod_type, Fin.sum_univ_four] at htot
  have h3 : ∑ H : Finset (Fin n),
      ∑ z : TypeInput n with (typeCount z, typeCfg z) = (3, H), bernWeight (typeBias n t) z
        = ∑ z : TypeInput n with (typeCount z, typeCfg z) = (3, ∅),
          bernWeight (typeBias n t) z :=
    Finset.sum_eq_single_of_mem ∅ (mem_univ _) fun H _ hH => fiber_three_ne t hH
  rw [sum_fiber_le_two hn ht (k := 0) (by norm_num), sum_fiber_le_two hn ht (k := 1) (by norm_num),
    sum_fiber_le_two hn ht (k := 2) (by norm_num), h3] at htot
  have hsum := sum_countWeight (1 / n) t
  rw [Fin.sum_univ_four] at hsum
  have hD := (countNorm_pos (one_div_natCast_le_one n) ht.le).ne'
  have hc : countWeight (1 / n) t 3 = countNorm (1 / n) t - (countWeight (1 / n) t 0 +
      countWeight (1 / n) t 1 + countWeight (1 / n) t 2) := by linarith
  rw [hc, sub_div, div_self hD]
  rw [← add_div, ← add_div] at htot
  linarith

/-- The law of one type on the fibre of a count and a configuration. -/
theorem sum_typeWeight_fiber (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (k : Fin 4) (H : Finset (Fin n)) :
    ∑ z : TypeInput n with (typeCount z, typeCfg z) = (k, H), bernWeight (typeBias n t) z =
      if H ∈ powersetCard (slotNum k) univ then
        countWeight (1 / n) t k / (countNorm (1 / n) t * n.choose (slotNum k))
      else 0 := by
  rcases Nat.lt_or_ge (k : ℕ) 3 with hk | hk
  · have hk2 : (k : ℕ) ≤ 2 := by omega
    rw [sum_fiber_le_two_aux hn ht hk2 H, slotNum_eq_of_le hk2, countWeight_div_choose hn ht hk2]
    by_cases hH : H.card = (k : ℕ) <;> simp [hH, mem_powersetCard]
  · have hk3 : k = 3 := by fin_cases k <;> simp_all
    subst hk3
    have hs : slotNum (3 : Fin 4) = 0 := rfl
    by_cases hH : H = ∅
    · subst hH
      rw [sum_fiber_three_empty hn ht, hs]
      simp [countWeight]
    · rw [fiber_three_ne t hH, hs]
      simp [hH]

/-- The law of the realization, regrouped by counts and configurations. -/
theorem readingLaw_realMap_eq (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (y : Cube 12) :
    readingLaw (fun io : Fin 3 × Option (Fin n) => typeBias n t io.2) realMap y =
      ∑ c : Counts, (∏ i, countWeight (1 / n) t (c i) /
          (countNorm (1 / n) t * n.choose (slotNum (c i)))) *
        ∑ H ∈ cfgSet n c, if cfgReport c H = y then 1 else 0 := by
  simp only [readingLaw, bernExp]
  have step1 : ∑ x : Fin 3 × Option (Fin n) → Bool,
      bernWeight (fun io : Fin 3 × Option (Fin n) => typeBias n t io.2) x *
        (if realMap x = y then (1 : ℝ) else 0) =
      ∑ X : Fin 3 → TypeInput n, (∏ i, bernWeight (typeBias n t) (X i)) *
        (if cfgReport (fun i => typeCount (X i)) (fun i => typeCfg (X i)) = y then
          (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.curry (Fin 3) (Option (Fin n)) Bool) _ _ (fun x => ?_)
    have hw : bernWeight (fun io : Fin 3 × Option (Fin n) => typeBias n t io.2) x =
        ∏ i, bernWeight (typeBias n t) (fun o => x (i, o)) := by
      unfold bernWeight
      rw [Fintype.prod_prod_type]
    rw [hw]
    rfl
  rw [step1]
  refine (sum_pi_prod_fiber (fun z => bernWeight (typeBias n t) z)
    (fun z => (typeCount z, typeCfg z))
    (fun Y : Fin 3 → Fin 4 × Finset (Fin n) =>
      if cfgReport (fun i => (Y i).1) (fun i => (Y i).2) = y then (1 : ℝ) else 0)).trans ?_
  have step3 : ∀ Y : Fin 3 → Fin 4 × Finset (Fin n),
      ∏ i, ∑ b : TypeInput n with (typeCount b, typeCfg b) = Y i,
          bernWeight (typeBias n t) b =
        ∏ i, (if (Y i).2 ∈ powersetCard (slotNum (Y i).1) univ then
          countWeight (1 / n) t (Y i).1 / (countNorm (1 / n) t * n.choose (slotNum (Y i).1))
          else 0) :=
    fun Y => prod_congr rfl fun i _ => sum_typeWeight_fiber hn ht (Y i).1 (Y i).2
  simp only [step3]
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => Fin 4) (fun _ => Finset (Fin n)))
    _ (fun p : (Fin 3 → Fin 4) × (Fin 3 → Finset (Fin n)) =>
      (if cfgReport p.1 p.2 = y then (1 : ℝ) else 0) *
        ∏ i, (if p.2 i ∈ powersetCard (slotNum (p.1 i)) univ then
          countWeight (1 / n) t (p.1 i) / (countNorm (1 / n) t * n.choose (slotNum (p.1 i)))
          else 0))
    (fun Y => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  have hS : ∀ g : (Fin 3 → Finset (Fin n)) → ℝ,
      ∑ H ∈ cfgSet n c, g H = ∑ H, if H ∈ cfgSet n c then g H else 0 := by
    intro g
    rw [sum_ite_mem, univ_inter]
  rw [Finset.mul_sum, hS]
  refine sum_congr rfl fun H _ => ?_
  simp only [cfgSet, Fintype.mem_piFinset, prod_ite_zero, mem_univ, true_implies]
  split_ifs <;> ring

theorem readingLaw_realMap (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    readingLaw (fun io : Fin 3 × Option (Fin n) => typeBias n t io.2) realMap = w12 (1 / n) t := by
  funext y
  rw [readingLaw_realMap_eq hn ht y]
  unfold w12
  refine sum_congr rfl fun c _ => ?_
  have hD := (countNorm_pos (one_div_natCast_le_one n) ht.le).ne'
  have hP := prod_choose_slotNum_ne_zero hn c
  have hsum : ∑ H ∈ cfgSet n c, (if cfgReport c H = y then (1 : ℝ) else 0) =
      ∑ r, if validRanking c r = true then
        n.choose (rankCount c r) • (if combReport c r = y then (1 : ℝ) else 0) else 0 := by
    rw [← sum_cfgSet (by omega) c (fun r => if combReport c r = y then (1 : ℝ) else 0)]
    exact sum_congr rfl fun H hH => by rw [combReport_cfgRank (by omega) hH]
  rw [hsum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases hv : validRanking c r = true
  · by_cases hy : combReport c r = y
    · simp only [hv, hy, and_self, ite_true, nsmul_eq_mul, mul_one]
      rw [← orderWeight_inv_nat hn c r, prod_div_distrib, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin]
      field_simp
    · simp [hv, hy]
  · simp [hv]

/-- **Finite realization** at reciprocal integers. -/
theorem w12_mem_finiteImageLaws (hn : 7 ≤ n) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    w12 (1 / n) t ∈ finiteImageLaws (Cube 12) := by
  rw [← readingLaw_realMap (by omega) ht]
  exact readingLaw_mem_finiteImageLaws (isBias_realBias (by omega) ht.le ht1) monotone_realMap

/-- The comparison law `w₁₂(1/n, t)`, `n ≥ 7`, is a finite-image law for `0 ≤ t ≤ 1`. -/
theorem w12_mem_finiteImageLaws_of_nonneg (hn : 7 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    w12 (1 / n) t ∈ finiteImageLaws (Cube 12) := by
  have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) < 1 / n := div_pos one_pos (by linarith)
  have hs6 : (1 : ℝ) / n < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  rcases ht.eq_or_lt with h | h
  · subst h
    have hfun : w12 (1 / n) 0 = bernWeight (fun _ : Fin 12 => (0 : ℝ)) := funext fun y => by
      rw [w12_zero hs hs6 y, bernWeight_zero]
    rw [hfun]
    exact bernWeight_mem_finiteImageLaws (fun _ => ⟨le_rfl, zero_le_one⟩)
  · exact w12_mem_finiteImageLaws hn h ht1

end PosetLaws.Undecidability
