/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Display.Closure
public import PosetLaws.Undecidability.QuadValidity.ConverseReadings
public import PosetLaws.Undecidability.QuadValidity.ResidualSize

/-!
# A violation for the explicit penalty gives a solution

Outline: GUIDE.md §6.9.

Statement in words: let `K` be the sum of the absolute values of the coefficients of a small system
`S`, and let `h ≥ penalty S = (2⁹⁸ (K + 1))³`. If some law in the closure of the finite image laws
of `B 34` makes the quadratic `h² ∑ r² - z²` of the instance `(S, h)` negative, then the system has
a solution in natural numbers (`soluble_of_not_quadValid`). At such a law `μ`, `0 < z ≤ 1` and every
residual is below `ε = z/h`. The tag residuals and `∑ μ = 1` put every tag mass within `2ε` of the
fair mass `2⁻²²` (times `2²²`: within `2²³ ε` of `1`), the neighbour residuals bound the differences
of the nominal payload means by `2²² ε`, and the display lemma gives, on every display, a law in the
closure of the finite image laws of `B 12` within `2¹⁰³ ε` of the nominal payload law
`2²² μ(center k, ·)` (`exists_payloadLaws`). Every display residual has size at most `2⁵⁸ (K + 1)`,
so, read on these laws, it is at most `2¹⁷⁴ (K + 1) ε`, and the reading `Z` of `z` on them is at
least `2²¹ z`; so the display residuals are at most `2¹⁵³ (K + 1) Z / h` (`exists_lawSol`). The
readings then form approximate solutions at level `2⁶² (K + 1) · 2¹⁵³ (K + 1) Z / h`
(`LawSol.approxSol`), and since this is at most `Z / (2⁷⁹ (K + 1))`, rounding them gives a solution
(`soluble_of_approxSol`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools PosetLaws.Laws

/-! ### The display lemma for 22 tag bits and 12 payload bits -/

/-- **The display lemma.** Let `μ` be a law in the closure of the finite image laws of `B 34`.
Suppose that every tag pattern has mass within `δ · 2⁻²²` of the fair mass `2⁻²²`, and that at the
tag pattern `b` the nominal mean of each payload bit differs by at most `δ ≤ 1/8` from its nominal
mean at each tag neighbour of `b`. Then the nominal payload law `2²² μ(b, ·)` is within `2⁸⁰ δ` of a
law in the closure of the finite image laws of `B 12`, coordinatewise. -/
theorem display_lemma {μ : Cube 34 → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube 34)))
    {b : Cube 22} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hfair : ∀ b' : Cube 22, |2 ^ 22 * tagMass μ b' - 1| ≤ δ)
    (hnbr : ∀ (i : Fin 22) (j : Fin 12),
      |payloadMean μ b j - payloadMean μ (flipTag b i) j| ≤ δ) :
    ∃ ν ∈ closure (finiteImageLaws (Cube 12)),
      ∀ y : Cube 12, |2 ^ 22 * μ (join b y) - ν y| ≤ 2 ^ 80 * δ := by
  obtain ⟨ν, hν, h⟩ := exists_display_closure_explicit (d := 22) (l := 12) hμ hδ0 hδ hfair hnbr
  have hC : displayConst 22 12 ≤ 2 ^ 80 := by
    rw [displayConst]
    norm_num
  exact ⟨ν, hν, fun y => (h y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hδ0)⟩

/-! ### Close payload laws -/

/-- Payload laws within `c` pointwise give values of a list of terms within
`4096 c` times the size of the list. -/
theorem abs_lawVal_sub_le {ν ν' : ℕ → Cube 12 → ℝ} {c : ℝ} {r : List Term}
    (h : ∀ t ∈ r, ∀ y, |ν t.1 y - ν' t.1 y| ≤ c) :
    |lawVal ν r - lawVal ν' r| ≤ 4096 * termSize r * c := by
  rw [termSize, mul_comm 4096, mul_assoc, ← List.sum_map_mul_right]
  refine abs_list_sum_map_sub_le _ _ _ _ fun t ht => ?_
  have hc : 0 ≤ c := (abs_nonneg _).trans (h t ht fun _ => false)
  have hcard : ((evSet t.2.1).card : ℝ) ≤ 4096 := by
    exact_mod_cast (card_le_univ _).trans_eq (by simp)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_sub_sum_le_card_mul (h t ht) _).trans
    (mul_le_mul_of_nonneg_right hcard hc)) (abs_nonneg _)

/-! ### A violation and its payload laws -/

/-- A violation: `0 < z ≤ 1` and every residual is below `z/h`. -/
theorem exists_violation {S : QuadSystem} {h : ℕ} (hv : ¬QuadValid 34 (instanceOf S h)) :
    ∃ μ ∈ closure (finiteImageLaws (Cube 34)), 0 < zForm.eval μ ∧ zForm.eval μ ≤ 1 ∧
      ∀ L ∈ residuals S, h * |L.eval μ| < zForm.eval μ := by
  simp only [QuadValid, not_forall, not_le] at hv
  obtain ⟨μ, hμ, hneg⟩ := hv
  rw [oneNegSquare_instanceOf] at hneg
  have hsq : ∀ x ∈ (residuals S).map fun L => L.eval μ ^ 2, 0 ≤ x :=
    List.forall_mem_map.2 fun _ _ => sq_nonneg _
  have hZ0 : 0 ≤ zForm.eval μ := by
    rw [eval_zForm]
    exact sum_nonneg fun y _ => nonneg_of_mem_closure hμ _
  have hZ : 0 < zForm.eval μ := hZ0.lt_of_ne fun h0 => by
    rw [← h0] at hneg
    linarith [mul_nonneg (sq_nonneg (h : ℝ)) (List.sum_nonneg hsq)]
  refine ⟨μ, hμ, hZ, ?_, fun L hL => ?_⟩
  · rw [eval_zForm, ← sum_image fun y _ y' _ h => (join_injective h).2]
    exact sum_le_one_of_mem_closure hμ _
  · have hL2 := List.single_le_sum hsq _ (List.mem_map_of_mem hL)
    refine lt_of_pow_lt_pow_left₀ 2 hZ0 ?_
    rw [mul_pow, sq_abs]
    linarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg (h : ℝ))]

/-- The tag residuals put every tag mass within `2²³ ε` of the fair mass, after scaling by `2²²`. -/
theorem abs_tagMass_sub_one_le {μ : Cube 34 → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube 34)))
    {ε : ℝ} (h : ∀ L ∈ tagRes, |L.eval μ| ≤ ε) (b : Cube 22) :
    |2 ^ 22 * tagMass μ b - 1| ≤ 2 ^ 23 * ε := by
  have hT : ∀ b', |tagMass μ b - tagMass μ b'| ≤ 2 * ε := fun b' => by
    obtain ⟨L, hL, hLe⟩ := eval_tagRes μ b
    obtain ⟨L', hL', hLe'⟩ := eval_tagRes μ b'
    have := abs_sub_le (tagMass μ b) (tagMass μ fun _ => false) (tagMass μ b')
    rw [abs_sub_comm (tagMass μ fun _ => false)] at this
    linarith [hLe ▸ h L hL, hLe' ▸ h L' hL']
  have hsum : ∑ b' : Cube 22, tagMass μ b' = 1 := by
    rw [← sum_eq_one_of_mem_closure hμ, sum_cube34 μ]
    rfl
  have hcard : ((univ : Finset (Cube 22)).card : ℝ) = 2 ^ 22 := by simp; norm_num
  calc |2 ^ 22 * tagMass μ b - 1| = |∑ b' : Cube 22, (tagMass μ b - tagMass μ b')| := by
        rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ _b' : Cube 22, 2 * ε := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b' _ => hT b')
    _ = 2 ^ 23 * ε := by rw [sum_const, nsmul_eq_mul, hcard]; ring

/-- The neighbour residuals bound the differences of the payload means at a center and at its
tag neighbours. -/
theorem abs_payloadMean_center_sub_le {μ : Cube 34 → ℝ} {ε : ℝ}
    (h : ∀ L ∈ nbRes, |L.eval μ| ≤ ε) {k : ℕ} (hk : k < numDisplays) (i : Fin 22) (j : Fin 12) :
    |payloadMean μ (center k) j - payloadMean μ (flipTag (center k) i) j| ≤ 2 ^ 22 * ε := by
  obtain ⟨L, hL, hLe⟩ := eval_nbRes μ hk i j
  have hε := h L hL
  rwa [hLe, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 22), div_le_iff₀ (by positivity),
    mul_comm] at hε

/-- The display lemma on every display. -/
theorem exists_payloadLaws {μ : Cube 34 → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube 34)))
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 26) (hres : ∀ L ∈ tagRes ++ nbRes, |L.eval μ| ≤ ε) :
    ∃ ν : ℕ → Cube 12 → ℝ, ∀ k < numDisplays,
      ν k ∈ closure (finiteImageLaws (Cube 12)) ∧ ∀ y, |nomLaw μ k y - ν k y| ≤ 2 ^ 103 * ε := by
  have key : ∀ k, ∃ ν : Cube 12 → ℝ, k < numDisplays →
      ν ∈ closure (finiteImageLaws (Cube 12)) ∧ ∀ y, |nomLaw μ k y - ν y| ≤ 2 ^ 103 * ε :=
    fun k => by
      by_cases hk : k < numDisplays
      · obtain ⟨ν, hν, hνy⟩ := display_lemma hμ (b := center k) (δ := 2 ^ 23 * ε) (by positivity)
          (by linarith) (abs_tagMass_sub_one_le hμ fun L hL => hres L (List.mem_append_left _ hL))
          fun i j => (abs_payloadMean_center_sub_le (fun L hL => hres L
            (List.mem_append_right _ hL)) hk i j).trans (by linarith)
        exact ⟨ν, fun _ => ⟨hν, fun y => (hνy y).trans_eq (by ring)⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
  choose ν hν using key
  exact ⟨ν, hν⟩

/-! ### Genuine laws with small display residuals -/

/-- **Violations give genuine payload laws**, with display residuals at most
`2¹⁵³ (K + 1) Z / h`. -/
theorem exists_lawSol {S : QuadSystem} (hS : S.Small) {h : ℕ} (hh : 2 ^ 95 ≤ h)
    (hv : ¬QuadValid 34 (instanceOf S h)) : ∃ (ν : ℕ → Cube 12 → ℝ) (η : ℝ),
      LawSol S ν η ∧ 0 < lawVal ν (outR 15) ∧
        η ≤ 2 ^ 153 * (S.coeffSize + 1) * lawVal ν (outR 15) / h := by
  obtain ⟨μ, hμ, hz, hz1, hres⟩ := exists_violation hv
  have hhR : (2 : ℝ) ^ 95 ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhR
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ (S.coeffSize : ℝ) + 1 = A :=
    ⟨_, le_add_of_nonneg_left (Nat.cast_nonneg _), rfl⟩
  rw [hA]
  set z := zForm.eval μ with hzdef
  set ε := z / h with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεz : 2 ^ 95 * ε ≤ z := by
    rw [hεdef, mul_div_assoc', div_le_iff₀ hh0, mul_comm]
    exact mul_le_mul_of_nonneg_left hhR hz.le
  have hsmall : ∀ L ∈ residuals S, |L.eval μ| ≤ ε := fun L hL => by
    rw [hεdef, le_div_iff₀ hh0]
    linarith [hres L hL]
  obtain ⟨ν, hν⟩ := exists_payloadLaws hμ hε0 (by linarith) fun L hL =>
    hsmall L (List.mem_append_left _ hL)
  have hAε : ε ≤ A * ε := le_mul_of_one_le_left hε0 hA1
  have hdisp : ∀ r ∈ dispRes S, |lawVal ν r| ≤ 2 ^ 174 * (A * ε) := by
    intro r hr
    have h1 : |lawVal (nomLaw μ) r| ≤ 2 ^ 22 * ε := by
      rw [← eval_resForm μ r, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 22)]
      exact mul_le_mul_of_nonneg_left
        (hsmall _ (List.mem_append_right _ (List.mem_map_of_mem hr))) (by norm_num)
    have h2 : |lawVal (nomLaw μ) r - lawVal ν r| ≤ 4096 * (2 ^ 58 * A) * (2 ^ 103 * ε) :=
      (abs_lawVal_sub_le fun t ht y => (hν t.1 (lt_of_mem_dispRes hS hr ht)).2 y).trans
        (by gcongr; rw [← hA]; exact termSize_le_of_mem_dispRes hr)
    linarith [abs_sub_abs_le_abs_sub (lawVal ν r) (lawVal (nomLaw μ) r), abs_sub_comm (lawVal ν r)
      (lawVal (nomLaw μ) r)]
  have hZ : |2 ^ 22 * z - lawVal ν (outR 15)| ≤ 4096 * (2 ^ 103 * ε) := by
    have e1 : lawVal (nomLaw μ) (outR 15) = 2 ^ 22 * z := (eval_resForm μ _).symm
    rw [← e1]
    simpa [outR] using abs_lawVal_sub_le (ν := nomLaw μ) (ν' := ν) (r := outR 15)
      (c := 2 ^ 103 * ε) fun t ht y =>
        (hν t.1 (by rw [List.mem_singleton.1 ht]; decide)).2 y
  have hZ' : 2 ^ 21 * z ≤ lawVal ν (outR 15) := by
    linarith [le_abs_self (2 ^ 22 * z - lawVal ν (outR 15))]
  refine ⟨ν, 2 ^ 174 * (A * ε), ⟨by positivity, fun k hk => (hν k hk).1, hdisp⟩,
    by linarith, ?_⟩
  calc 2 ^ 174 * (A * ε) = 2 ^ 153 * A * (2 ^ 21 * z) / h := by rw [hεdef]; ring
    _ ≤ 2 ^ 153 * A * lawVal ν (outR 15) / h := by gcongr

/-! ### The converse direction -/

/-- The penalty for a system: `(2⁹⁸ (K + 1))³`, with `K` the sum of the absolute values of its
coefficients. -/
def penalty (S : QuadSystem) : ℕ := (2 ^ 98 * (S.coeffSize + 1)) ^ 3

theorem two_pow_le_penalty (S : QuadSystem) : 2 ^ 95 ≤ penalty S :=
  calc 2 ^ 95 ≤ 2 ^ 98 := Nat.pow_le_pow_right two_pos (by norm_num)
    _ ≤ 2 ^ 98 * (S.coeffSize + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ (2 ^ 98 * (S.coeffSize + 1)) ^ 3 := Nat.le_self_pow (by norm_num) _

/-- **A violation for a penalty `h ≥ penalty S` gives a solution.** -/
theorem soluble_of_not_quadValid {S : QuadSystem} (hS : S.Small) {h : ℕ} (hh : penalty S ≤ h)
    (hv : ¬QuadValid 34 (instanceOf S h)) : S.Soluble := by
  obtain ⟨ν, η, hν, hZ, hη⟩ := exists_lawSol hS ((two_pow_le_penalty S).trans hh) hv
  have hhR : (2 ^ 98 * ((S.coeffSize : ℝ) + 1)) ^ 3 ≤ h := by exact_mod_cast hh
  have hA := hν.approxSol hS
  have hsol := fun hx => soluble_of_approxSol hS hA (hx := hx)
  obtain ⟨A, hA1, hAdef⟩ : ∃ A : ℝ, 1 ≤ A ∧ (S.coeffSize : ℝ) + 1 = A :=
    ⟨_, le_add_of_nonneg_left (Nat.cast_nonneg _), rfl⟩
  rw [hAdef] at hhR hη hA hsol
  have hpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhR
  have hη' : 2 ^ 62 * A * η ≤ 1 / (2 ^ 79 * A) * lawVal ν (outR 15) :=
    calc 2 ^ 62 * A * η ≤ 2 ^ 62 * A * (2 ^ 153 * A * lawVal ν (outR 15) / h) := by gcongr
      _ = 1 / (2 ^ 79 * A) * lawVal ν (outR 15) * ((2 ^ 98 * A) ^ 3 / h) := by
          field_simp
      _ ≤ 1 / (2 ^ 79 * A) * lawVal ν (outR 15) * 1 := by
          gcongr
          exact (div_le_one hpos).2 hhR
      _ = 1 / (2 ^ 79 * A) * lawVal ν (outR 15) := mul_one _
  have hhalf : 1 / (2 ^ 79 * A) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith)
  obtain ⟨hx, hxε, hηx⟩ := pos_le_of_approxSol hA hZ hhalf hη'
  exact hsol hx hxε hηx

end PosetLaws.Undecidability
