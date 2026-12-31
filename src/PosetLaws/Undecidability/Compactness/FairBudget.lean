/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.PairSelection
public import PosetLaws.Tools.Algebra.Sums
public import PosetLaws.Tools.Analysis.PowEstimates

/-!
# Fair budgets: the limit laws of monotone readings of the fair cube

Outline: GUIDE.md §7.

Statement in words: let `m = |P|`. A fair budget of size `N` for `u ∈ ℝ^P` with bound `B`
(`IsFairBudget`) is a probability weighting of the monotone maps `g : Cube N → P` whose fair laws
have barycenter `u` and mean squared distance to `u` at most `B`. Every point `u` of the closure of
the fair laws of monotone readings has, for every `N`, a fair budget with
`B = 8 m (m + 1) N^(-2/(m+1))` (`exists_isFairBudget_of_mem_closure`), and some single monotone
`f : Cube N → P` with values in the support of `u` satisfies
`tvDist (fairImageLaw f) u ≤ m √(2(m+1)) N^(-1/(m+1))` (`exists_monotone_tvDist_le`). Route: a fair
law on `n > N` bits is split, by the drift-free fold of a cheap pair of bits (`Compactness/Fold`,
`exists_foldCost_le`), into three fair laws on `n - 1` bits with the same mean and second moment
`foldCost`; the bias–variance identity (`isFairBudget_mixture`) and induction on `n`
(`exists_isFairBudget_of_le`) bound the accumulated cost by `8m(m+1)(N^(-α) - n^(-α))`,
`α = 2/(m+1)`, through the telescoping bound `mul_rpow_neg_one_sub_le_sub`. Limits pass through the
compact set of barycenters of budgets (`isCompact_budgetSet`); the total variation bound is
Cauchy–Schwarz on the support of a budget.
-/

@[expose] public section

open Finset PosetLaws.Tools PosetLaws.Laws

namespace PosetLaws.Undecidability

section Budget

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]

/-- A fair budget: a probability weighting `w` of the monotone maps `Cube N → P` whose random
fair law has barycenter `u` and mean squared distance to `u` at most `B`. -/
def IsFairBudget (N : ℕ) (u : P → ℝ) (B : ℝ) (w : (Cube N → P) → ℝ) : Prop :=
  (∀ g, 0 ≤ w g) ∧ (∀ g, w g ≠ 0 → Monotone g) ∧ ∑ g, w g = 1 ∧
    (∀ a, ∑ g, w g * fairImageLaw g a = u a) ∧ ∑ g, w g * ∑ a, (fairImageLaw g a - u a) ^ 2 ≤ B

theorem IsFairBudget.mono {N : ℕ} {u : P → ℝ} {B B' : ℝ} {w : (Cube N → P) → ℝ}
    (h : IsFairBudget N u B w) (hB : B ≤ B') : IsFairBudget N u B' w :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hB⟩

/-- The point mass at a monotone map is a fair budget with second moment `0`. -/
theorem isFairBudget_single {N : ℕ} {g : Cube N → P} (hg : Monotone g) :
    IsFairBudget N (fairImageLaw g) 0 (fun h => if h = g then 1 else 0) := by
  refine ⟨fun h => by dsimp only; split_ifs <;> norm_num, fun h hh => ?_, by simp, fun a => by simp,
    by simp⟩
  obtain rfl : h = g := by_contra fun hne => hh (ite_eq_right hne)
  exact hg

/-- **Mixtures of fair budgets** (bias–variance): a convex combination of fair budgets with
barycenters `u k` is a fair budget with barycenter `∑ c k u k`, and its second moment is the
average of the second moments plus the average squared distance of the `u k` to `u`. -/
theorem isFairBudget_mixture {N : ℕ} {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    (hc1 : ∑ k, c k = 1) {u : ι → P → ℝ} {B : ι → ℝ} {w : ι → (Cube N → P) → ℝ}
    (hw : ∀ k, IsFairBudget N (u k) (B k) (w k)) {v : P → ℝ}
    (hv : ∀ a, ∑ k, c k * u k a = v a) {B' : ℝ}
    (hB : ∑ k, c k * (B k + ∑ a, (u k a - v a) ^ 2) ≤ B') :
    IsFairBudget N v B' (fun g => ∑ k, c k * w k g) := by
  have hsum : ∑ g, ∑ k, c k * w k g = 1 := by
    rw [sum_comm, ← hc1]
    exact sum_congr rfl fun k _ => by
      rw [← mul_sum, (hw k).2.2.1, mul_one]
  refine ⟨fun g => sum_nonneg fun k _ => mul_nonneg (hc0 k) ((hw k).1 g), ?_, hsum,
    ?_, ?_⟩
  · intro g hg
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hg
    exact (hw k).2.1 g (right_ne_zero_of_mul hk)
  · intro a
    rw [← hv a]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← (hw k).2.2.2.1 a, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  · have hk : ∀ k, ∑ g, w k g * ∑ a, (fairImageLaw g a - v a) ^ 2 ≤
        B k + ∑ a, (u k a - v a) ^ 2 := by
      intro k
      rw [sum_mul_sum_sub_sq_eq (hw k).2.2.1 (hw k).2.2.2.1]
      have := (hw k).2.2.2.2
      linarith
    calc ∑ g, (∑ k, c k * w k g) * ∑ a, (fairImageLaw g a - v a) ^ 2
        = ∑ k, c k * ∑ g, w k g * ∑ a, (fairImageLaw g a - v a) ^ 2 := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun g _ => by ring
      _ ≤ ∑ k, c k * (B k + ∑ a, (u k a - v a) ^ 2) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (hc0 k)
      _ ≤ B' := hB

/-- The step of the budget: `16 m (n+1)^(-1-α) ≤ 8m(m+1) (n^(-α) - (n+1)^(-α))`, `α = 2/(m+1)`. -/
private theorem foldCost_bound_le_budget_step (m n : ℕ) (hn : 1 ≤ n) :
    16 * (m : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 - 2 / ((m : ℝ) + 1)) ≤
      8 * (m : ℝ) * (m + 1) *
        ((n : ℝ) ^ (-(2 : ℝ) / (m + 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / (m + 1))) := by
  have hα : (0 : ℝ) < 2 / ((m : ℝ) + 1) := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key := mul_rpow_neg_one_sub_le_sub hα hn'
  rw [Nat.cast_succ, neg_div]
  calc 16 * (m : ℝ) * ((n : ℝ) + 1) ^ (-1 - 2 / ((m : ℝ) + 1)) =
        8 * (m : ℝ) * (m + 1) * (2 / ((m : ℝ) + 1) * ((n : ℝ) + 1) ^ (-1 - 2 / ((m : ℝ) + 1))) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- **The fold iterated** from dimension `n ≥ N` down to `N`: the fair law of a monotone map on
`n` bits is the barycenter of a fair budget on `N` bits with second moment at most
`8m(m+1) (N^(-α) - n^(-α))`. -/
theorem exists_isFairBudget_of_le {N n : ℕ} (hN : 2 ^ (Fintype.card P + 1) ≤ N) (hn : N ≤ n) :
    ∀ f : Cube n → P, Monotone f → ∃ w, IsFairBudget N (fairImageLaw f)
      (8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
        ((N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1)) -
          (n : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1)))) w := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro f hf
    exact ⟨_, (isFairBudget_single hf).mono (by rw [sub_self, mul_zero])⟩
  | succ n hNn ih =>
    intro f hf
    have hn1 : 2 ^ (Fintype.card P + 1) ≤ n + 1 := by omega
    obtain ⟨i, k, hik, hcost⟩ := exists_foldCost_le f hn1
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    obtain ⟨w₁, h₁⟩ := ih _ (hf.comp (monotone_foldId i j))
    obtain ⟨w₂, h₂⟩ := ih _ (hf.comp (monotone_foldPin i j true))
    obtain ⟨w₃, h₃⟩ := ih _ (hf.comp (monotone_foldPin i j false))
    have hsq := fold_sq f i j
    have hstep := foldCost_bound_le_budget_step (Fintype.card P) n (by omega)
    refine ⟨_, isFairBudget_mixture (c := ![1 / 2, 1 / 4, 1 / 4])
      (u := ![fairImageLaw (f ∘ foldId i j), fairImageLaw (f ∘ foldPin i j true),
        fairImageLaw (f ∘ foldPin i j false)]) (w := ![w₁, w₂, w₃])
      (B := fun _ => 8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
        ((N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1)) -
          (n : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1)))) ?_ ?_ ?_ ?_ ?_⟩
    · intro k
      fin_cases k <;> norm_num
    · rw [Fin.sum_univ_three]
      norm_num
    · intro k
      fin_cases k
      exacts [h₁, h₂, h₃]
    · intro a
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using fold_mean f i j a
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith

/-- Every fair law of a monotone map is the barycenter of a fair budget on `N ≥ 2^(m+1)` bits
with second moment at most `8m(m+1) N^(-2/(m+1))`. -/
theorem exists_isFairBudget_of_monotone {N n : ℕ} (hN : 2 ^ (Fintype.card P + 1) ≤ N)
    {f : Cube n → P} (hf : Monotone f) :
    ∃ w, IsFairBudget N (fairImageLaw f) (8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
      (N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1))) w := by
  rcases le_total n N with h | h
  · have hg := isFairBudget_single (hf.comp (Cube.monotone_proj h))
    rw [fairImageLaw_comp_proj] at hg
    exact ⟨_, hg.mono (by positivity)⟩
  · obtain ⟨w, hw⟩ := exists_isFairBudget_of_le hN h f hf
    refine ⟨w, hw.mono (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (by positivity))⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### The limit -/

/-- The barycenter of a weighting of the maps `Cube N → P`. -/
noncomputable def budgetMean {N : ℕ} (w : (Cube N → P) → ℝ) (a : P) : ℝ :=
  ∑ g, w g * fairImageLaw g a

/-- The probability weightings of the monotone maps with second moment at most `B` about their
barycenter. -/
def budgetSet (N : ℕ) (B : ℝ) : Set ((Cube N → P) → ℝ) :=
  {w | (∀ g, 0 ≤ w g) ∧ (∀ g, ¬Monotone g → w g = 0) ∧ ∑ g, w g = 1 ∧
    ∑ g, w g * ∑ a, (fairImageLaw g a - budgetMean w a) ^ 2 ≤ B}

theorem isFairBudget_iff {N : ℕ} {u : P → ℝ} {B : ℝ} {w : (Cube N → P) → ℝ} :
    IsFairBudget N u B w ↔ w ∈ budgetSet N B ∧ budgetMean w = u := by
  constructor
  · rintro ⟨h0, hm, h1, hmean, hsq⟩
    have hu : budgetMean w = u := funext hmean
    refine ⟨⟨h0, fun g hg => by_contra fun h => hg (hm g h), h1, ?_⟩, hu⟩
    rw [hu]
    exact hsq
  · rintro ⟨⟨h0, hm, h1, hsq⟩, rfl⟩
    exact ⟨h0, fun g hg => by_contra fun h => hg (hm g h), h1, fun a => rfl, hsq⟩

omit [PartialOrder P] in
theorem continuous_budgetMean (N : ℕ) : Continuous (budgetMean (P := P) (N := N)) :=
  continuous_pi fun _ => continuous_finsetSum _ fun g _ => (continuous_apply g).mul continuous_const

theorem isCompact_budgetSet (N : ℕ) (B : ℝ) : IsCompact (budgetSet (P := P) N B) := by
  have hsub : budgetSet (P := P) N B ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    rintro w ⟨h0, -, h1, -⟩ g -
    exact ⟨h0 g, h1 ▸ single_le_sum (fun g _ => h0 g) (mem_univ g)⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have hm : Continuous fun w : (Cube N → P) → ℝ =>
      ∑ g, w g * ∑ a, (fairImageLaw g a - budgetMean w a) ^ 2 :=
    continuous_finsetSum _ fun g _ => (continuous_apply g).mul (continuous_finsetSum _ fun a _ =>
      (continuous_const.sub ((continuous_apply a).comp (continuous_budgetMean N))).pow 2)
  have h0 : IsClosed {w : (Cube N → P) → ℝ | ∀ g, 0 ≤ w g} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_le continuous_const (continuous_apply g)
  have h1 : IsClosed {w : (Cube N → P) → ℝ | ∀ g, ¬Monotone g → w g = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply g) continuous_const
  have h2 : IsClosed {w : (Cube N → P) → ℝ | ∑ g, w g = 1} :=
    isClosed_eq (continuous_finsetSum _ fun g _ => continuous_apply g) continuous_const
  convert ((h0.inter h1).inter h2).inter (isClosed_le hm (continuous_const (y := B))) using 1
  ext w
  simp only [budgetSet, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- **A fixed fair budget at every accuracy**: every law `v` of `U(P)` is the
barycenter of a fair budget on `N ≥ 2^(m+1)` bits with second moment at most
`8m(m+1) N^(-2/(m+1))`. -/
theorem exists_isFairBudget_of_mem_closure [MeasurableSpace P] {v : P → ℝ}
    (hv : v ∈ closure (finiteImageLaws P)) {N : ℕ} (hN : 2 ^ (Fintype.card P + 1) ≤ N) :
    ∃ w, IsFairBudget N v (8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
      (N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1))) w := by
  set B := 8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
    (N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1))
  have hK : IsClosed ((budgetMean (P := P) (N := N)) '' budgetSet (P := P) N B) :=
    ((isCompact_budgetSet N B).image (continuous_budgetMean N)).isClosed
  have hsub : {u | ∃ (k : ℕ) (f : Cube k → P), Monotone f ∧ fairImageLaw f = u} ⊆
      (budgetMean (P := P) (N := N)) '' budgetSet (P := P) N B := by
    rintro _ ⟨k, f, hf, rfl⟩
    obtain ⟨w, hw⟩ := exists_isFairBudget_of_monotone hN hf
    exact ⟨w, (isFairBudget_iff.1 hw).1, (isFairBudget_iff.1 hw).2⟩
  obtain ⟨w, hw, hwv⟩ := hK.closure_subset_iff.2 hsub (mem_closure_fairImageLaws hv)
  exact ⟨w, isFairBudget_iff.2 ⟨hw, hwv⟩⟩

/-! ### Total variation -/

/-- Some map of positive weight is within the second-moment bound. -/
theorem IsFairBudget.exists_pos {N : ℕ} {u : P → ℝ} {B : ℝ} {w : (Cube N → P) → ℝ}
    (h : IsFairBudget N u B w) :
    ∃ g, 0 < w g ∧ Monotone g ∧ ∑ a, (fairImageLaw g a - u a) ^ 2 ≤ B := by
  obtain ⟨h0, hm, h1, -, hB⟩ := h
  have hpos : ∀ F : (Cube N → P) → ℝ, ∑ g with 0 < w g, w g * F g = ∑ g, w g * F g := fun F =>
    sum_filter_of_ne fun g _ hg => (h0 g).lt_of_ne (Ne.symm (left_ne_zero_of_mul hg))
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero : ∑ g, w g ≠ 0)
  obtain ⟨g, hgs, hle⟩ := exists_le_of_sum_le
    ⟨g, mem_filter.2 ⟨mem_univ g, (h0 g).lt_of_ne (Ne.symm hg)⟩⟩
    (f := fun g => w g * ∑ a, (fairImageLaw g a - u a) ^ 2) (g := fun g => w g * B)
    (by rw [hpos, hpos, ← sum_mul, h1, one_mul]; exact hB)
  have hg0 := (mem_filter.1 hgs).2
  exact ⟨g, hg0, hm g hg0.ne', le_of_mul_le_mul_left hle hg0⟩

/-- A map of positive weight takes values in the support of the barycenter. -/
theorem IsFairBudget.ne_zero {N : ℕ} {u : P → ℝ} {B : ℝ} {w : (Cube N → P) → ℝ}
    (h : IsFairBudget N u B w) {g : Cube N → P} (hg : 0 < w g) (ω : Cube N) : u (g ω) ≠ 0 := by
  rw [← h.2.2.2.1 (g ω)]
  refine ((mul_pos hg (fairImageLaw_pos g ω)).trans_le ?_).ne'
  exact single_le_sum (f := fun k => w k * fairImageLaw k (g ω))
    (fun k _ => mul_nonneg (h.1 k) (by unfold fairImageLaw; positivity)) (mem_univ g)

/-- `(√m / 2) √(8m(m+1) N^(-2/(m+1))) = m √(2(m+1)) N^(-1/(m+1))`. -/
private theorem sqrt_mul_sqrt_budget (m N : ℕ) :
    √(m : ℝ) / 2 * √(8 * (m : ℝ) * (m + 1) * (N : ℝ) ^ (-(2 : ℝ) / (m + 1))) =
      m * √(2 * ((m : ℝ) + 1)) * (N : ℝ) ^ (-(1 : ℝ) / (m + 1)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / (m + 1)) := Real.rpow_nonneg hN _
  have h2 : (N : ℝ) ^ (-(2 : ℝ) / (m + 1)) = ((N : ℝ) ^ (-(1 : ℝ) / (m + 1))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
    congr 1
    push_cast
    ring
  have h8 : 8 * (m : ℝ) * (m + 1) * ((N : ℝ) ^ (-(1 : ℝ) / (m + 1))) ^ 2 =
      (2 * √(m : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / (m + 1))) ^ 2 * (2 * ((m : ℝ) + 1)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm]
    ring
  rw [h2, h8, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc √(m : ℝ) / 2 * (2 * √(m : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / (m + 1)) * √(2 * ((m : ℝ) + 1))) =
        (√(m : ℝ) * √(m : ℝ)) * √(2 * ((m : ℝ) + 1)) * (N : ℝ) ^ (-(1 : ℝ) / (m + 1)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hm]

/-- **A fair image within an effective radius**. -/
theorem exists_monotone_tvDist_le [MeasurableSpace P] {v : P → ℝ}
    (hv : v ∈ closure (finiteImageLaws P)) {N : ℕ} (hN : 2 ^ (Fintype.card P + 1) ≤ N) :
    ∃ f : Cube N → P, Monotone f ∧ (∀ ω, v (f ω) ≠ 0) ∧
      tvDist (fairImageLaw f) v ≤ Fintype.card P * √(2 * (Fintype.card P + 1)) *
        (N : ℝ) ^ (-(1 : ℝ) / (Fintype.card P + 1)) := by
  obtain ⟨w, hw⟩ := exists_isFairBudget_of_mem_closure hv hN
  obtain ⟨g, hg0, hg, hgB⟩ := hw.exists_pos
  refine ⟨g, hg, hw.ne_zero hg0, ?_⟩
  calc tvDist (fairImageLaw g) v ≤ √(Fintype.card P) / 2 * √(∑ a, (fairImageLaw g a - v a) ^ 2) :=
        tvDist_le_sqrt_mul _ _
    _ ≤ √(Fintype.card P) / 2 * √(8 * (Fintype.card P : ℝ) * (Fintype.card P + 1) *
          (N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1))) := by gcongr
    _ = _ := sqrt_mul_sqrt_budget _ _

end Budget

end PosetLaws.Undecidability
