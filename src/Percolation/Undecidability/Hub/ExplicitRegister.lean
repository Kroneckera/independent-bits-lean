/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.Groups
public import Percolation.Undecidability.Hub.Register
public import Percolation.Undecidability.Reduction.Register

/-!
# The register of four terminals for hub networks, with explicit constants

`hubRegister` is the four-terminal register of the bond networks without an edge between two hidden
vertices, as data for an algorithm. With `t = T ^ 4` its rows are

* for every set `B` of `c ≥ 2` terminals the row `P(B) - t ^ c s ^ (c - 1)`, of the order `11`, `14`
  or `18` for `c = 2, 3, 4`, where `P(B)` is the probability that `B` lies in one block;
* the row `P(01, 23) - t ^ 2 s P(01) - t ^ 2 s P(23) + t ^ 4 s ^ 2 - 8 t ^ 5 s ^ 3 (1 - s)`, of the
  order `22`, for the covariance of the connections `01` and `23`.

`hubRegister_isFor` says that these data describe a register for the class `hubLaws`. A group of
four terminals of a larger hub network has almost a hub law if it is hardly ever joined to another
terminal (`exists_near_trace`); so this register needs the condition on the leak.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Rows -/

/-- The pairs that join the first element of a list to all others. -/
def starPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map fun b => (a, b)

/-- The sets of at least two of the terminals `0, 1, 2, 3`, as lists. -/
def hubBlocks : List (List ℕ) :=
  [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3],
    [0, 1, 2, 3]]

/-- The order of the row of a set of `c` terminals. -/
def hubOrder (c : ℕ) : ℕ :=
  if c = 2 then 11 else if c = 3 then 14 else 18

/-- The row `P(B) - t ^ c s ^ (c - 1)` of a set `B` of `c` terminals. -/
def hubBlockRow (l : List ℕ) : RegisterRow :=
  [((1, 0, 0), starPairs l), ((-1, l.length - 1, 4 * l.length), [])]

/-- The row of the covariance of the connections `01` and `23`. -/
def hubCovRow : RegisterRow :=
  [((1, 0, 0), [(0, 1), (2, 3)]), ((-1, 1, 8), [(0, 1)]), ((-1, 1, 8), [(2, 3)]), ((1, 2, 16), []),
    ((-8, 3, 20), []), ((8, 4, 20), [])]

/-- **The register for hub networks**, as data. -/
def hubRegister : RegisterData where
  size := 4
  rows := hubBlocks.map (fun l => (hubBlockRow l, hubOrder l.length)) ++ [(hubCovRow, 22)]
  order := 22
  degree := 4
  loss := 5
  const := 10 * registerConst
  threshold := 4

/-- The event of `starPairs l`: the terminals of the list lie in one block. -/
theorem connEvent_starPairs {l : List ℕ} (hl : l ≠ []) (hl' : ∀ a ∈ l, a < 4)
    {B : Finset (Fin 4)} (hB : ∀ a : Fin 4, (a : ℕ) ∈ l ↔ a ∈ B) :
    connEvent 4 (starPairs l) = {σ | ∀ i ∈ B, ∀ j ∈ B, σ i j} := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have ha : a < 4 := hl' a List.mem_cons_self
  ext σ
  simp only [mem_connEvent, starPairs, List.forall_mem_map, Set.mem_ofPred_eq]
  constructor
  · intro h
    have key (i : Fin 4) (hi : i ∈ B) : σ ⟨a, ha⟩ i := by
      rcases List.mem_cons.1 ((hB i).2 hi) with h₁ | h₁
      · rw [show i = ⟨a, ha⟩ from Fin.ext h₁]
      · exact h i h₁ ha i.isLt
    exact fun i hi j hj => σ.trans' (σ.symm' (key i hi)) (key j hj)
  · intro h b hb _ hb'
    exact h _ ((hB ⟨a, ha⟩).1 List.mem_cons_self) _ ((hB ⟨b, hb'⟩).1 (List.mem_cons_of_mem a hb))

/-- Every set of at least two terminals is in the list. -/
theorem exists_mem_hubBlocks : ∀ B : Finset (Fin 4), 2 ≤ B.card →
    ∃ l ∈ hubBlocks, l.length = B.card ∧ ∀ a : Fin 4, (a : ℕ) ∈ l ↔ a ∈ B := by
  decide

/-- The members of the list are sets of two, three or four terminals. -/
theorem of_mem_hubBlocks : ∀ l ∈ hubBlocks, (l.length = 2 ∨ l.length = 3 ∨ l.length = 4) ∧
    ∃ B : Finset (Fin 4), l.length = B.card ∧ ∀ a : Fin 4, (a : ℕ) ∈ l ↔ a ∈ B := by
  decide

/-- The terminals in the lists. -/
theorem lt_of_mem_hubBlocks : ∀ l ∈ hubBlocks, l ≠ [] ∧ ∀ a ∈ l, a < 4 := by
  decide

/-- The numbers in the pairs of the rows are less than `4`. -/
theorem lt_of_mem_starPairs : ∀ l ∈ hubBlocks, ∀ e ∈ starPairs l, e.1 < 4 ∧ e.2 < 4 := by
  decide

section Values

variable {s T : ℝ} {P : List (ℕ × ℕ) → ℝ}

/-- The value of the row of a set of terminals. -/
theorem value_hubBlockRow (hP : P [] = 1) (l : List ℕ) : (hubBlockRow l).value s T P =
    P (starPairs l) - (T ^ 4) ^ l.length * s ^ (l.length - 1) := by
  simp only [RegisterRow.value, hubBlockRow, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hP, pow_zero, pow_mul]
  push_cast
  ring

/-- The value of the row of the covariance. -/
theorem value_hubCovRow (hP : P [] = 1) : hubCovRow.value s T P = P [(0, 1), (2, 3)] -
    (T ^ 4) ^ 2 * s * P [(0, 1)] - (T ^ 4) ^ 2 * s * P [(2, 3)] + (T ^ 4) ^ 4 * s ^ 2 -
      8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s) := by
  simp only [RegisterRow.value, hubCovRow, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hP, pow_zero]
  push_cast
  ring

end Values

/-! ### Traces -/

/-- **The trace of a hub law on four terminals** is within the leak of a law of the closure of the
hub laws of four terminals. -/
theorem exists_near_trace {n o : ℕ} (ho : o + 4 ≤ n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (hubLaws (Fin n))) : ∃ ν ∈ closure (hubLaws (Fin 4)), ∀ A,
      |lawProb ν A - lawProb (lawComap (fun a : Fin 4 => (⟨o + a, by omega⟩ : Fin n)) μ) A| ≤
        leak n o 4 μ := by
  let ι : Fin 4 ↪ Fin n := ⟨fun a => ⟨o + a, by omega⟩, fun a b h => by
    have := Fin.mk.inj h
    omega⟩
  have hι (i : Fin n) : i ∈ Set.range ι ↔ o ≤ (i : ℕ) ∧ (i : ℕ) < o + 4 := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩
    · exact fun h => ⟨⟨i - o, by omega⟩, Fin.ext (Nat.add_sub_cancel' h.1)⟩
  have hμ₀ := PosetLaws.Laws.nonneg_of_mem_closure
    (closure_hubLaws_subset_closure_finiteImageLaws _ hμ)
  obtain ⟨ν, hν, h⟩ := exists_mem_closure_hubLaws_abs_lawProb_sub_le ι hμ
  refine ⟨ν, hν, fun A => (h A).trans ((lawProb_mono hμ₀ ?_).trans (lawProb_le_leak hμ₀))⟩
  rintro π ⟨i, hi, j, hj, hij⟩
  rw [hι] at hi hj
  exact ⟨i, j, hij, hi, by omega⟩

/-! ### Soundness -/

/-- The covariance `J - p q` from the row of the covariance, where `J'`, `p'`, `q'` are within
`T ^ 22` of `J`, `p`, `q`, and `p'`, `q'` are within `T ^ 11` of `T ^ 8 s`. -/
private theorem abs_cov_sub_le {T s J J' p p' q q' : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1 / 4) (hs : 0 ≤ s)
    (hs₂ : s ≤ 2) (hJ : |J - J'| ≤ T ^ 22) (hp : |p - p'| ≤ T ^ 22) (hq : |q - q'| ≤ T ^ 22)
    (hp' : |p' - (T ^ 4) ^ 2 * s| ≤ T ^ 11)
    (hq' : |q' - (T ^ 4) ^ 2 * s| ≤ T ^ 11)
    (h : |J' - (T ^ 4) ^ 2 * s * p' - (T ^ 4) ^ 2 * s * q' + (T ^ 4) ^ 4 * s ^ 2 -
      8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s)| ≤ T ^ 22) :
    |J - p * q - 8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s)| ≤ 16 * T ^ 2 * (T ^ 4) ^ 5 := by
  set w := (T ^ 4) ^ 2 * s with hw
  have hT11 : T ^ 11 ≤ 1 / 2 := (pow_le_of_le_one hT (by linarith) (by norm_num)).trans
    (hT₁.trans (by norm_num))
  have hT22 : T ^ 22 = T ^ 11 * T ^ 11 := by ring
  have h11 : 0 ≤ T ^ 11 := pow_nonneg hT _
  have h22 : 2 * T ^ 22 ≤ T ^ 11 := by
    rw [hT22]
    linarith [mul_le_mul_of_nonneg_left hT11 h11]
  have hw₀ : 0 ≤ w := by positivity
  have hw₁ : w ≤ 1 := by
    have h₁ : (T ^ 4) ^ 2 ≤ 1 / 4 := by
      rw [← pow_mul]
      exact (pow_le_of_le_one hT (by linarith) (by norm_num)).trans hT₁
    have := mul_le_mul h₁ hs₂ hs (by norm_num)
    linarith
  have hpw : |p - w| ≤ 2 * T ^ 11 := (abs_sub_le _ p' _).trans (by linarith)
  have hqw : |q - w| ≤ 2 * T ^ 11 := (abs_sub_le _ q' _).trans (by linarith)
  have h₁ : |(p - w) * (q - w)| ≤ 4 * T ^ 22 := by
    rw [abs_mul, hT22]
    calc _ ≤ 2 * T ^ 11 * (2 * T ^ 11) := by gcongr
      _ = _ := by ring
  have h₂ {y : ℝ} (hy : |y| ≤ T ^ 22) : |w * y| ≤ T ^ 22 := by
    rw [abs_mul, abs_of_nonneg hw₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw₁).trans hy
  have h₃ := h₂ hp
  have h₄ := h₂ hq
  have e : J - p * q - 8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s) =
      (J - J') + (J' - w * p' - w * q' + (T ^ 4) ^ 4 * s ^ 2 -
        8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s)) - (p - w) * (q - w) - w * (p - p') - w * (q - q') := by
    rw [hw]
    ring
  have e' : 16 * T ^ 2 * (T ^ 4) ^ 5 = 16 * T ^ 22 := by ring
  have h0 : 0 ≤ T ^ 22 := pow_nonneg hT _
  rw [e, e']
  rw [abs_le] at *
  constructor <;> linarith [hJ.1, hJ.2, h.1, h.2, h₁.1, h₁.2, h₃.1, h₃.2, h₄.1, h₄.2]

/-- **Soundness of the register for hub networks**, for `0 < s ≤ 2`: small rows of the group of the
terminals `o, …, o + 3` force `1 / s` to be near an integer. -/
theorem hubRegister_sound {n o : ℕ} (ho : o + 4 ≤ n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (hubLaws (Fin n))) {s T : ℝ} (hT : 0 < T) (hT₄ : 4 * T ≤ 1) (hs : 0 < s)
    (hs₂ : s ≤ 2) (hleak : leak n o 4 μ ≤ T ^ 22)
    (hblock : ∀ l ∈ hubBlocks, |(hubBlockRow l).value s T fun l => connReading μ (shiftPairs o l)| ≤
      T ^ hubOrder l.length)
    (hcov : |hubCovRow.value s T fun l => connReading μ (shiftPairs o l)| ≤ T ^ 22) :
    ∃ k : ℕ, |s⁻¹ - k| ≤ 10 * registerConst * T * s⁻¹ ^ 5 := by
  obtain ⟨ν, hν, hνμ⟩ := exists_near_trace ho hμ
  set μ' := lawComap (fun a : Fin 4 => (⟨o + a, by omega⟩ : Fin n)) μ
  have hμ₁ : ∑ π, μ π = 1 := PosetLaws.Laws.sum_eq_one_of_mem_closure
    (closure_hubLaws_subset_closure_finiteImageLaws _ hμ)
  have hread {l : List (ℕ × ℕ)} (hl : ∀ e ∈ l, e.1 < 4 ∧ e.2 < 4) :
      connReading μ (shiftPairs o l) = lawProb μ' (connEvent 4 l) :=
    connReading_shiftPairs ho hl μ
  have hnil : connReading μ (shiftPairs o []) = 1 := by
    rw [shiftPairs, List.map_nil, connReading_def, connEvent_nil, lawProb_univ, hμ₁]
  have hT₁ : T ≤ 1 / 4 := by linarith
  have hT1 : T ≤ 1 := by linarith
  have hpow {i j : ℕ} (hij : j ≤ i) : T ^ i ≤ T ^ j := pow_le_pow_of_le_one hT.le hT1 hij
  have hν₂ (A : Set (Setoid (Fin 4))) : |lawProb ν A - lawProb μ' A| ≤ T ^ 22 :=
    (hνμ A).trans hleak
  have hrow (l : List ℕ) (hl : l ∈ hubBlocks) : |connReading μ (shiftPairs o (starPairs l)) -
      (T ^ 4) ^ l.length * s ^ (l.length - 1)| ≤ T ^ hubOrder l.length := by
    have h₁ := hblock l hl
    rwa [value_hubBlockRow (P := fun l => connReading μ (shiftPairs o l)) hnil] at h₁
  -- the block probabilities
  have hB (B : Finset (Fin 4)) (hB₂ : 2 ≤ B.card) :
      |blockProb ν B - (T ^ 4) ^ B.card * s ^ (B.card - 1)| ≤ 16 * T ^ 2 * (T ^ 4) ^ B.card := by
    obtain ⟨l, hl, hlB, hmem⟩ := exists_mem_hubBlocks B hB₂
    obtain ⟨hne, hlt⟩ := lt_of_mem_hubBlocks l hl
    have h₁ := hrow l hl
    rw [hread (lt_of_mem_starPairs l hl), connEvent_starPairs hne hlt hmem, hlB] at h₁
    have h₂ := hν₂ {σ | ∀ i ∈ B, ∀ j ∈ B, σ i j}
    have hcard : B.card ≤ 4 := (card_le_univ B).trans_eq (Fintype.card_fin 4)
    have h₃ : T ^ hubOrder B.card ≤ T ^ 2 * (T ^ 4) ^ B.card := by
      rw [← pow_mul, ← pow_add]
      refine hpow ?_
      interval_cases B.card <;> simp [hubOrder]
    have h₄ : T ^ 22 ≤ T ^ 2 * (T ^ 4) ^ B.card := by
      rw [← pow_mul, ← pow_add]
      exact hpow (by omega)
    have h₅ : 0 ≤ T ^ 2 * (T ^ 4) ^ B.card := by positivity
    rw [blockProb_def, mul_assoc]
    linarith [abs_sub_le (lawProb ν {σ | ∀ i ∈ B, ∀ j ∈ B, σ i j})
      (lawProb μ' {σ | ∀ i ∈ B, ∀ j ∈ B, σ i j}) ((T ^ 4) ^ B.card * s ^ (B.card - 1))]
  -- the covariance
  have hpair {a b : Fin 4} : connEvent 4 [((a : ℕ), (b : ℕ))] = {σ | σ a b} := by
    ext σ
    simp [mem_connEvent]
  have h01 : connEvent 4 [(0, 1)] = {σ : Setoid (Fin 4) | σ 0 1} := hpair (a := 0) (b := 1)
  have h23 : connEvent 4 [(2, 3)] = {σ : Setoid (Fin 4) | σ 2 3} := hpair (a := 2) (b := 3)
  have hC : |pairCov ν 0 1 2 3 - 8 * (T ^ 4) ^ 5 * s ^ 3 * (1 - s)| ≤
      16 * T ^ 2 * (T ^ 4) ^ 5 := by
    have hpq : connEvent 4 [(0, 1), (2, 3)] = {σ : Setoid (Fin 4) | σ 0 1 ∧ σ 2 3} := by
      change connEvent 4 ([(0, 1)] ++ [(2, 3)]) = _
      rw [connEvent_append, h01, h23]
      rfl
    rw [value_hubCovRow (P := fun l => connReading μ (shiftPairs o l)) hnil,
      hread (l := [(0, 1), (2, 3)]) (by simp), hread (l := [(0, 1)]) (by simp),
      hread (l := [(2, 3)]) (by simp), hpq, h01, h23] at hcov
    have hp : |lawProb μ' {σ | σ 0 1} - (T ^ 4) ^ 2 * s| ≤ T ^ 11 := by
      have h₁ := hrow [0, 1] (by simp [hubBlocks])
      rwa [show starPairs [0, 1] = [(0, 1)] from rfl, hread (by simp), h01,
        show ([0, 1] : List ℕ).length = 2 from rfl, pow_one] at h₁
    have hq : |lawProb μ' {σ | σ 2 3} - (T ^ 4) ^ 2 * s| ≤ T ^ 11 := by
      have h₁ := hrow [2, 3] (by simp [hubBlocks])
      rwa [show starPairs [2, 3] = [(2, 3)] from rfl, hread (by simp), h23,
        show ([2, 3] : List ℕ).length = 2 from rfl, pow_one] at h₁
    rw [pairCov_def, connProb_def, connProb_def]
    exact abs_cov_sub_le hT.le hT₁ hs.le hs₂ (hν₂ _) (hν₂ _) (hν₂ _) hp hq hcov
  -- the register theorem at the relative error `16 T ^ 2`
  have ht : T ^ 4 < 1 / 4 := by
    calc T ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hT.le hT₁ 4
      _ < 1 / 4 := by norm_num
  have he : 16 * T ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hT.le hT₁ 2
    linarith
  obtain ⟨k, hk⟩ := register_closure_hubLaws hν (pow_pos hT 4) ht hs hs₂ (by positivity) he hB hC
  refine ⟨k, hk.trans ?_⟩
  have hsqrt : √(16 * T ^ 2 + T ^ 4) ≤ 5 * T := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := hpow (show 2 ≤ 4 by norm_num)
    rw [mul_pow]
    linarith [sq_nonneg T]
  calc _ ≤ 2 * registerConst * (5 * T) * s⁻¹ ^ 5 := by gcongr
    _ = _ := by ring

/-! ### Witnesses -/

/-- The reading of the connection `01`. -/
theorem connReading_hub_01 (ρ : Setoid (Fin 4) → ℝ) : connReading ρ [(0, 1)] = connProb ρ 0 1 := by
  rw [connReading_def, connProb_def]
  congr 1
  ext σ
  simp [mem_connEvent]

/-- The reading of the connection `23`. -/
theorem connReading_hub_23 (ρ : Setoid (Fin 4) → ℝ) : connReading ρ [(2, 3)] = connProb ρ 2 3 := by
  rw [connReading_def, connProb_def]
  congr 1
  ext σ
  simp only [mem_connEvent, List.forall_mem_singleton]
  exact ⟨fun h => h (by norm_num) (by norm_num), fun h _ _ => h⟩

/-- The reading of the two connections `01` and `23`. -/
theorem connReading_hub_pair (ρ : Setoid (Fin 4) → ℝ) :
    connReading ρ [(0, 1), (2, 3)] = lawProb ρ {σ | σ 0 1 ∧ σ 2 3} := by
  rw [connReading_def]
  congr 1
  ext σ
  simp only [mem_connEvent, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨fun h => ⟨h.1 (by norm_num) (by norm_num), h.2 (by norm_num) (by norm_num)⟩,
    fun h => ⟨fun _ _ => h.1, fun _ _ => h.2⟩⟩

/-- **Witnesses**: `k` equal stars with arms of the probability `t / k` store the number `k`. -/
private theorem hubRegister_witness {k : ℕ} (hk : 0 < k) : ∃ K T₁ : ℝ, 0 < T₁ ∧
    ∀ T : ℝ, 0 < T → T < T₁ → ∃ ρ ∈ hubLaws (Fin 4),
      (∀ l ∈ hubBlocks, |(hubBlockRow l).value (k : ℝ)⁻¹ T (connReading ρ)| ≤
        K * T ^ (hubOrder l.length + 1)) ∧
      |hubCovRow.value (k : ℝ)⁻¹ T (connReading ρ)| ≤ K * T ^ (22 + 1) := by
  obtain ⟨K₀, t₁, ht₁, hwit⟩ := exists_register_witness
  obtain ⟨K, hK, hK₀⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₀ ≤ K := ⟨max K₀ 0, le_max_right _ _, le_max_left _ _⟩
  refine ⟨K + K ^ 2, min t₁ 1, lt_min ht₁ one_pos, fun T hT hTT => ?_⟩
  obtain ⟨hT₁, hT1⟩ := lt_min_iff.1 hTT
  have ht := pow_pos hT 4
  obtain ⟨hB, hC⟩ := hwit k hk (T ^ 4) ht
    ((pow_le_of_le_one hT.le hT1.le (by norm_num)).trans_lt hT₁)
  set ρ : Setoid (Fin 4) → ℝ := starFamilyLaw fun (_ : Fin k) (_ : Fin 4) => T ^ 4 / k
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnil : connReading ρ [] = 1 := by
    rw [connReading_def, connEvent_nil, lawProb_univ, sum_starFamilyLaw]
  have hpow {i j : ℕ} (hij : j ≤ i) : T ^ i ≤ T ^ j := pow_le_pow_of_le_one hT.le hT1.le hij
  have hrow (l : List ℕ) (hl : l ∈ hubBlocks) : |connReading ρ (starPairs l) -
      (T ^ 4) ^ l.length * (k : ℝ)⁻¹ ^ (l.length - 1)| ≤ K * (T ^ 4) ^ (l.length + 1) := by
    obtain ⟨hcard, B, hlB, hmem⟩ := of_mem_hubBlocks l hl
    obtain ⟨hne, hlt⟩ := lt_of_mem_hubBlocks l hl
    have h₁ := hB B (by omega)
    rw [blockProb_def, ← hlB, one_div] at h₁
    rw [connReading_def, connEvent_starPairs hne hlt hmem]
    exact h₁.trans (by gcongr)
  refine ⟨ρ, starFamilyLaw_mem_hubLaws _ fun _ _ => ?_, fun l hl => ?_, ?_⟩
  · exact unitInterval.div_mem ht.le (Nat.cast_nonneg _)
      ((pow_le_one₀ hT.le hT1.le).trans hk₁)
  · rw [value_hubBlockRow hnil]
    obtain ⟨hcard, -⟩ := of_mem_hubBlocks l hl
    refine (hrow l hl).trans ?_
    rw [← pow_mul]
    refine mul_le_mul (le_add_of_nonneg_right (sq_nonneg K)) (hpow ?_) (by positivity)
      (by positivity)
    rcases hcard with h | h | h <;> rw [h] <;> norm_num [hubOrder]
  · have hp := hrow [0, 1] (by simp [hubBlocks])
    have hq := hrow [2, 3] (by simp [hubBlocks])
    rw [show starPairs [0, 1] = [(0, 1)] from rfl, show ([0, 1] : List ℕ).length = 2 from rfl,
      pow_one] at hp
    rw [show starPairs [2, 3] = [(2, 3)] from rfl, show ([2, 3] : List ℕ).length = 2 from rfl,
      pow_one] at hq
    rw [value_hubCovRow hnil]
    rw [pairCov_def, ← connReading_hub_01, ← connReading_hub_23, ← connReading_hub_pair,
      one_div] at hC
    set w := (T ^ 4) ^ 2 * (k : ℝ)⁻¹ with hw
    have h₁ : |(connReading ρ [(0, 1)] - w) * (connReading ρ [(2, 3)] - w)| ≤
        K ^ 2 * T ^ 24 := by
      rw [abs_mul]
      calc _ ≤ K * (T ^ 4) ^ 3 * (K * (T ^ 4) ^ 3) := by gcongr
        _ = _ := by ring
    have h₂ : K₀ * (T ^ 4) ^ 6 ≤ K * T ^ 24 := by
      rw [← pow_mul]
      gcongr
    have h₃ : (K + K ^ 2) * T ^ 24 ≤ (K + K ^ 2) * T ^ (22 + 1) := by
      gcongr ?_ * ?_
      exact hpow (by norm_num)
    have e : connReading ρ [(0, 1), (2, 3)] - w * connReading ρ [(0, 1)] -
        w * connReading ρ [(2, 3)] + (T ^ 4) ^ 4 * (k : ℝ)⁻¹ ^ 2 -
          8 * (T ^ 4) ^ 5 * (k : ℝ)⁻¹ ^ 3 * (1 - (k : ℝ)⁻¹) =
        (connReading ρ [(0, 1), (2, 3)] - connReading ρ [(0, 1)] * connReading ρ [(2, 3)] -
          8 * (T ^ 4) ^ 5 * (k : ℝ)⁻¹ ^ 3 * (1 - (k : ℝ)⁻¹)) +
          (connReading ρ [(0, 1)] - w) * (connReading ρ [(2, 3)] - w) := by
      rw [hw]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (hC.trans h₂) h₁).trans ?_)
    linarith

/-- A statement about all rows of `hubRegister`. -/
theorem forall_mem_hubRegister_rows {Q : RegisterRow × ℕ → Prop} :
    (∀ q ∈ hubRegister.rows, Q q) ↔
      (∀ l ∈ hubBlocks, Q (hubBlockRow l, hubOrder l.length)) ∧ Q (hubCovRow, 22) := by
  simp only [hubRegister, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]

/-- **The data `hubRegister` describe a register** for the laws of hub networks. -/
theorem hubRegister_isFor : hubRegister.IsFor (fun n => hubLaws (Fin n)) id where
  labels := forall_mem_hubRegister_rows.2 ⟨by decide, by decide⟩
  degree_le := forall_mem_hubRegister_rows.2 ⟨by decide, by decide⟩
  scale_le := forall_mem_hubRegister_rows.2 ⟨by decide, by decide⟩
  order_le := forall_mem_hubRegister_rows.2 ⟨by decide, le_rfl⟩
  order_pos := by norm_num [hubRegister]
  const_pos := Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (by positivity))
  outer_le _ := le_rfl
  subset _ := subset_closure.trans (closure_hubLaws_subset_closure_finiteImageLaws _)
  sound hμ o ho s T hT hT₄ hs hs₁ hleak hrows := by
    obtain ⟨h₁, h₂⟩ := forall_mem_hubRegister_rows.1 hrows
    obtain ⟨k, hk⟩ := hubRegister_sound ho hμ hT (by simpa [hubRegister] using hT₄) hs
      (hs₁.trans one_le_two) hleak h₁ h₂
    exact ⟨k, hk.trans_eq (by simp only [hubRegister, Nat.cast_mul, Nat.cast_ofNat])⟩
  witness k hk := by
    obtain ⟨K, T₁, hT₁, h⟩ := hubRegister_witness hk
    refine ⟨K, T₁, hT₁, fun T hT hTT => ?_⟩
    obtain ⟨ρ, hρ, h₁, h₂⟩ := h T hT hTT
    exact ⟨ρ, hρ, forall_mem_hubRegister_rows.2 ⟨h₁, h₂⟩⟩
  joint ι _ hq _ hρ := witnessLaw_mem_hubLaws ι hq hρ

end Percolation
