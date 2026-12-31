/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Undecidability.Syntax.Zeros
public import Percolation.Undecidability.Reduction.Basic
public import Percolation.Undecidability.Reduction.Layout
public import Percolation.Undecidability.Reduction.RegisterCore

/-!
# Equations as polynomial inequalities, for a class of laws with a register

Let `r` be a register for a class `V` of laws (`RegisterData.IsFor`), and let `P` be an equation of
degree at most `g` in `b` unknowns. The polynomial `r.testPoly n₀ b g P` in the probabilities of
connection events uses `b` registers, a root and `b + 3` leaves; the leaves store a scale `x`, two
slack numbers `u`, `v`, and the parameters `s₀, …, s_{b - 1}` of the registers. With `T = x ^ a`,
`a = r.scaleExp g`, and the signal `Z = T ^ M`, `M` the order of the register, it is the sum of the
squares of the following residuals, minus `Z²`:

* `N x + N u - 1`, for the explicit number `N = r.scaleFactor g (‖P‖₁ + 1)`, so that `x ≤ 2 / N`;
* `x + v - ∏ sᵢ`, so that `∏ sᵢ ≥ x / 2`;
* `(∏ sᵢ) ^ g P(1 / s₀, …, 1 / s_{b - 1})`;
* for every register its leak and its rows, a row of the order `m` multiplied by `T ^ (M - m)`.

The function `r.testPoly` is executable and primitive recursive (`primrec_testPoly`), and

* `solvable_of_eval_testPoly_neg`: if it is negative at a law of the closure of `V n`, then the
  equation is solvable in positive integers;
* `exists_eval_testPoly_neg`: if the equation is solvable, then it is negative at a law of `V n`;
* `degree_testPoly_le`: its degree is at most `2 (a M + d + 1 + b (g + 1))`, where `d` is the degree
  of the register.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation.RegisterData

open PosetLaws.PolyList

variable (r : RegisterData)

/-! ### Definition -/

/-- The variable of the leaf `j`: the probability that it is joined to the root. -/
def leafVar (b j : ℕ) : PolyList (List (ℕ × ℕ)) :=
  .var (leafPairs r.size b [j])

/-- The variable of the parameter `sᵢ`. -/
def paramVar (b i : ℕ) : PolyList (List (ℕ × ℕ)) :=
  r.leafVar b (3 + i)

/-- The residual `N x + N u - 1`. -/
def scaleRes (b N : ℕ) : PolyList (List (ℕ × ℕ)) :=
  (r.leafVar b 0).smul N ++ (r.leafVar b 1).smul N ++ PolyList.const (-1)

/-- The residual `x + v - ∏ sᵢ`. -/
def prodRes (b : ℕ) : PolyList (List (ℕ × ℕ)) :=
  r.leafVar b 0 ++ r.leafVar b 2 ++ (prod ((List.range b).map (r.paramVar b))).smul (-1)

/-- The residual `(∏ sᵢ) ^ g P(1 / s₀, …, 1 / s_{b - 1})`. -/
def equationRes (b g : ℕ) (P : PolyList ℕ) : PolyList (List (ℕ × ℕ)) :=
  P.flatMap fun m =>
    (prod ((List.range b).map fun i => (r.paramVar b i).pow (g - m.2.count i))).smul m.1

/-- The residual of the leak of the register `i`. -/
def leakRes (n₀ i : ℕ) : PolyList (List (ℕ × ℕ)) :=
  (leakPairs n₀ (r.size * i) r.size).flatMap fun e => PolyList.var [e]

/-- The residual of a row `q` of the order `q.2` at the register `i`, with the factor
`T ^ (M - q.2)`. -/
def rowRes (b g i : ℕ) (q : RegisterRow × ℕ) : PolyList (List (ℕ × ℕ)) :=
  ((r.leafVar b 0).pow (r.scaleExp g * (r.order - q.2))).mul <| q.1.flatMap fun m =>
    (((r.paramVar b i).pow m.1.2.1).mul (((r.leafVar b 0).pow (r.scaleExp g * m.1.2.2)).mul
      (.var (shiftPairs (r.size * i) m.2)))).smul m.1.1

/-- The residuals of the test. -/
def residuals (n₀ b g : ℕ) (P : PolyList ℕ) : List (PolyList (List (ℕ × ℕ))) :=
  [r.scaleRes b (r.scaleFactor g (P.coeffSum + 1)), r.prodRes b, r.equationRes b g P] ++
    (List.range b).flatMap fun i => r.leakRes n₀ i :: r.rows.map (r.rowRes b g i)

/-- **The polynomial of the equation `P = 0`** in the probabilities of connection events: the sum of
the squares of the residuals, minus the square of the signal `x ^ (a M)`. -/
def testPoly (n₀ b g : ℕ) (P : PolyList ℕ) : PolyList (List (ℕ × ℕ)) :=
  (r.residuals n₀ b g P).flatMap (fun ρ => ρ.pow 2) ++
    (((r.leafVar b 0).pow (r.scaleExp g * r.order)).pow 2).smul (-1)

/-! ### Values -/

section Eval

variable {r} {n₀ b g : ℕ} {P : PolyList ℕ} {ζ : List (ℕ × ℕ) → ℝ}

/-- The value of the residual `N x + N u - 1`. -/
theorem eval_scaleRes (N : ℕ) : (r.scaleRes b N).eval ζ =
    N * ζ (leafPairs r.size b [0]) + N * ζ (leafPairs r.size b [1]) - 1 := by
  simp [scaleRes, leafVar, sub_eq_add_neg, add_assoc]

/-- The value of the residual `x + v - ∏ sᵢ`. -/
theorem eval_prodRes : (r.prodRes b).eval ζ = ζ (leafPairs r.size b [0]) +
    ζ (leafPairs r.size b [2]) - ∏ i ∈ range b, ζ (leafPairs r.size b [3 + i]) := by
  simp [prodRes, leafVar, paramVar, sub_eq_add_neg, add_assoc, List.map_map, Function.comp_def,
    List.prod_map_range]

/-- The value of the residual of the equation. -/
theorem eval_equationRes : (r.equationRes b g P).eval ζ =
    recipValue b g P fun i => ζ (leafPairs r.size b [3 + i]) := by
  simp [equationRes, eval_flatMap, recipValue, leafVar, paramVar, List.map_map, Function.comp_def,
    List.prod_map_range]

/-- The value of the residual of a leak. -/
theorem eval_leakRes (i : ℕ) : (r.leakRes n₀ i).eval ζ =
    ((leakPairs n₀ (r.size * i) r.size).map fun e => ζ [e]).sum := by
  simp [leakRes, eval_flatMap]

/-- The value of the residual of a row. -/
theorem eval_rowRes (i : ℕ) (q : RegisterRow × ℕ) : (r.rowRes b g i q).eval ζ =
    (ζ (leafPairs r.size b [0]) ^ r.scaleExp g) ^ (r.order - q.2) *
      q.1.value (ζ (leafPairs r.size b [3 + i])) (ζ (leafPairs r.size b [0]) ^ r.scaleExp g)
        fun l => ζ (shiftPairs (r.size * i) l) := by
  simp only [rowRes, eval_mul, eval_pow, eval_flatMap, eval_smul, RegisterRow.value, leafVar,
    paramVar, eval_var, pow_mul, mul_assoc]

/-- The value of the polynomial of the test. -/
theorem eval_testPoly : (r.testPoly n₀ b g P).eval ζ =
    (((r.residuals n₀ b g P).map fun ρ => ρ.eval ζ).map (· ^ 2)).sum -
      ((ζ (leafPairs r.size b [0]) ^ r.scaleExp g) ^ r.order) ^ 2 := by
  simp [testPoly, eval_flatMap, leafVar, List.map_map, Function.comp_def, pow_mul, sub_eq_add_neg]

end Eval

/-! ### Soundness -/

section Sound

variable {r} {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ} {b g n : ℕ} {P : PolyList ℕ}
  {x : ℝ}

/-- **Soundness of the polynomial test**: if the polynomial of an equation is negative at a law of
the closure of the class, then the equation is solvable in positive integers. -/
theorem IsFor.solvable_of_eval_testPoly_neg (h : r.IsFor V outer) (hP : P.UsesOnly {i | i < b})
    (hg₁ : 1 ≤ g) (hg : P.degree ≤ g) (hn : r.size * b + 1 + (3 + b) ≤ n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (V n)) (hneg : (r.testPoly (outer n) b g P).eval (connReading μ) < 0) :
    P.HasPosRoot := by
  have hμ' : μ ∈ closure (finiteImageLaws (Setoid (Fin n))) :=
    closure_minimal (h.subset n) isClosed_closure hμ
  have hmem (l : List (ℕ × ℕ)) : connReading μ l ∈ Set.Icc (0 : ℝ) 1 :=
    lawProb_mem_Icc_of_mem_closure hμ' _
  set x := connReading μ (leafPairs r.size b [0])
  set s : ℕ → ℝ := fun i => connReading μ (leafPairs r.size b [3 + i])
  set a := r.scaleExp g
  have hx₀ : 0 ≤ x := (hmem _).1
  have hx₁ : x ≤ 1 := (hmem _).2
  rw [eval_testPoly, sub_neg] at hneg
  obtain ⟨hZ, hres⟩ := pos_and_abs_le_of_sum_sq_lt (pow_nonneg (pow_nonneg hx₀ _) _) hneg
  have ha : a ≠ 0 := by simp only [a, scaleExp]; omega
  have hx : 0 < x := hx₀.lt_of_ne fun h₀ => hZ.ne' (by
    rw [← h₀, zero_pow ha, zero_pow h.order_pos.ne'])
  have hZT : (x ^ a) ^ r.order ≤ x ^ a :=
    pow_le_of_le_one (pow_nonneg hx₀ _) (pow_le_one₀ hx₀ hx₁) h.order_pos.ne'
  have hZg : (x ^ a) ^ r.order ≤ x ^ (g + 2) :=
    hZT.trans (pow_le_pow_of_le_one hx₀ hx₁ (by simp only [a, scaleExp]; omega))
  simp only [residuals, List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, List.forall_mem_flatMap,
    List.mem_range, eval_scaleRes, eval_prodRes, eval_equationRes, eval_leakRes,
    eval_rowRes] at hres
  obtain ⟨⟨hscale, hprod, heq⟩, hreg⟩ := hres
  have hNx := mul_le_two_of_abs_sub_one_le (Nat.cast_nonneg _) (hmem _).1
    (hZT.trans (pow_le_one₀ hx₀ hx₁)) hscale
  have hx2 : x ^ (g + 2) ≤ x / 2 := by
    have h₁ := (scaleFactor_mul_le hx hNx).2.2
    calc x ^ (g + 2) ≤ x ^ 2 := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
      _ = x * x := sq x
      _ ≤ x * (1 / 2) := by
          gcongr
          linarith
      _ = x / 2 := by ring
  refine h.solvable_of_readings hP hg₁ hg (by omega) hμ hx hNx (fun i _ => (hmem _).1)
    (fun i _ => (hmem _).2) (half_le_of_abs_add_sub_le (hmem _).1 hprod
      (by rw [sub_self, abs_zero]) (by linarith)) (fun i hi => (le_abs_self _).trans (hreg i hi).1)
    (fun i hi q hq => ?_) (heq.trans (hZg.trans (le_mul_of_one_le_left (by positivity) (by simp))))
  have h₁ := (hreg i hi).2 q hq
  have hT : 0 < x ^ a := pow_pos hx a
  rw [abs_mul, abs_of_pos (pow_pos hT _)] at h₁
  refine le_of_mul_le_mul_left (h₁.trans_eq ?_) (pow_pos hT (r.order - q.2))
  rw [← pow_add, Nat.sub_add_cancel (h.order_le q hq)]

end Sound

/-! ### Completeness -/

section Complete

variable {r} {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ} {b g n : ℕ} {P : PolyList ℕ}

/-- **Completeness of the polynomial test**: if an equation is solvable in positive integers, then
its polynomial is negative at a law of the class. -/
theorem IsFor.exists_eval_testPoly_neg (h : r.IsFor V outer) (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) (hn : r.size * b + 1 + (3 + b) ≤ n) (hsol : P.HasPosRoot) :
    ∃ μ ∈ V n, (r.testPoly (outer n) b g P).eval (connReading μ) < 0 := by
  obtain ⟨z, hz, h₀⟩ := (PolyList.hasPosRoot_iff ℝ).1 hsol
  set a := r.scaleExp g
  have ha : a ≠ 0 := by simp only [a, scaleExp]; omega
  set N := r.scaleFactor g (P.coeffSum + 1)
  have hN : 1 ≤ N := by simp only [N, scaleFactor]; omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  choose C T₁ hT₁ hwit using fun i : Fin b => h.witness (z i) (hz i)
  set K : ℝ := ∑ i, max (C i) 0
  have hK : 0 ≤ K := sum_nonneg fun i _ => le_max_right _ _
  have hCK (i : Fin b) : C i ≤ K := (le_max_left _ _).trans
    (single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _) (mem_univ i))
  -- the parameters
  set s : ℕ → ℝ := fun i => (z i : ℝ)⁻¹
  have hs (i : ℕ) : s i ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, Nat.cast_inv_le_one _⟩
  have hs₀ (i : ℕ) : 0 < s i := inv_pos.2 (Nat.cast_pos.2 (hz i))
  have hprod : 0 < ∏ i ∈ range b, s i := prod_pos fun i _ => hs₀ i
  have hprod₁ : ∏ i ∈ range b, s i ≤ 1 := prod_le_one₀ (fun i _ => (hs i).1) fun i _ => (hs i).2
  -- the scale
  obtain ⟨x, hx, hxa, hxT, hxK⟩ := exists_small_scale (lt_min (inv_pos.2 hN') hprod) hT₁ ha ha
    ((r.residuals (outer n) b g P).length * K ^ 2)
  obtain ⟨hxN, hxs⟩ := lt_min_iff.1 hxa
  have hN₁ : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
  choose ρ hρ hrows using fun i : Fin b => hwit i (x ^ a) (pow_pos hx a) (hxT i)
  have hρ₁ (i : Fin b) : ∑ σ, ρ i σ = 1 :=
    PosetLaws.Laws.sum_eq_one_of_mem_closure (h.subset _ (hρ i))
  -- the leaves
  let q : ℕ → ℝ := fun j =>
    if j = 0 then x else if j = 1 then (N : ℝ)⁻¹ - x else
      if j = 2 then ∏ i ∈ range b, s i - x else s (j - 3)
  have hq (j : ℕ) : q j ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [q]
    split_ifs
    · exact ⟨hx.le, hxN.le.trans hN₁⟩
    · exact ⟨sub_nonneg.2 hxN.le, (sub_le_self _ hx.le).trans hN₁⟩
    · exact ⟨sub_nonneg.2 hxs.le, (sub_le_self _ hx.le).trans hprod₁⟩
    · exact hs _
  refine ⟨witnessLaw (layoutMap hn) (fun j : Fin (3 + b) => q j) ρ,
    h.joint _ (q := fun j : Fin (3 + b) => q j) (fun j => hq j) hρ, ?_⟩
  set μ := witnessLaw (layoutMap hn) (fun j : Fin (3 + b) => q j) ρ
  have hleaf (j : ℕ) (hj : j < 3 + b) : connReading μ (leafPairs r.size b [j]) = q j :=
    (connReading_witness_leafPairs hn q hρ₁ (List.nodup_singleton j) (by simpa using hj)).trans
      (by simp)
  have hx' : connReading μ (leafPairs r.size b [0]) = x := hleaf 0 (by omega)
  have hu : connReading μ (leafPairs r.size b [1]) = (N : ℝ)⁻¹ - x := hleaf 1 (by omega)
  have hv : connReading μ (leafPairs r.size b [2]) = ∏ i ∈ range b, s i - x := hleaf 2 (by omega)
  have hs' (i : ℕ) (hi : i < b) : connReading μ (leafPairs r.size b [3 + i]) = s i := by
    rw [hleaf _ (by omega)]
    simp only [q]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  have hps : ∏ i ∈ range b, connReading μ (leafPairs r.size b [3 + i]) = ∏ i ∈ range b, s i :=
    prod_congr rfl fun i hi => hs' i (mem_range.1 hi)
  rw [eval_testPoly, sub_neg, hx']
  refine sum_sq_lt_of_abs_le (K := K) (y := x ^ a) (pow_pos (pow_pos hx _) _) ?_
    (by rwa [List.length_map])
  -- all residuals vanish except the rows
  have hzero {y : ℝ} (hy : y = 0) : |y| ≤ K * (x ^ a * (x ^ a) ^ r.order) := by
    rw [hy, abs_zero]
    positivity
  simp only [residuals, List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, List.forall_mem_flatMap,
    List.mem_range, eval_scaleRes, eval_prodRes, eval_equationRes, eval_leakRes, eval_rowRes]
  refine ⟨⟨hzero ?_, hzero ?_, hzero ?_⟩, fun i hi => ⟨hzero ?_, fun q hq => ?_⟩⟩
  · rw [hx', hu]
    field_simp
    ring
  · rw [hx', hv, hps]
    ring
  · have h₁ : recipValue b g P (fun i => connReading μ (leafPairs r.size b [3 + i])) =
        recipValue b g P s := by
      refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
      exact congrArg _ (prod_congr rfl fun i hi => congrArg (· ^ _) (hs' i (mem_range.1 hi)))
    rw [h₁, recipValue_eq hP hg fun i _ => (hs₀ i).ne']
    simp only [s, inv_inv, h₀, mul_zero]
  · exact leak_witness hn q (h.outer_le n) ⟨i, hi⟩
  · have h₁ : (q.1.value (connReading μ (leafPairs r.size b [3 + i]))
        (connReading μ (leafPairs r.size b [0]) ^ r.scaleExp g)
          fun l => connReading μ (shiftPairs (r.size * i) l)) =
        q.1.value (z i : ℝ)⁻¹ (x ^ a) (connReading (ρ ⟨i, hi⟩)) := by
      rw [hs' i hi, hx']
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      exact congrArg _ (connReading_witness_shiftPairs hn _ hρ₁ ⟨i, hi⟩ (h.labels q hq m hm))
    rw [h₁, hx', abs_mul, abs_of_pos (pow_pos (pow_pos hx _) _)]
    calc _ ≤ (x ^ a) ^ (r.order - q.2) * (C ⟨i, hi⟩ * (x ^ a) ^ (q.2 + 1)) := by
          gcongr
          exact hrows ⟨i, hi⟩ q hq
      _ = C ⟨i, hi⟩ * (x ^ a * ((x ^ a) ^ (r.order - q.2) * (x ^ a) ^ q.2)) := by ring
      _ = C ⟨i, hi⟩ * (x ^ a * (x ^ a) ^ r.order) := by
          rw [← pow_add, Nat.sub_add_cancel (h.order_le q hq)]
      _ ≤ _ := by
          gcongr
          exact hCK _

end Complete

/-! ### The degree and computability -/

section Syntax

variable {r} {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ}

/-- **The degree of the polynomial of an equation** in `b` unknowns, for a bound `g` of its
degree. -/
theorem IsFor.degree_testPoly_le (h : r.IsFor V outer) (n₀ b g : ℕ) (P : PolyList ℕ) :
    (r.testPoly n₀ b g P).degree ≤
      2 * (r.scaleExp g * r.order + r.degree + 1 + b * (g + 1)) := by
  set D := r.scaleExp g * r.order + r.degree + 1 + b * (g + 1) with hD
  have hleaf (j m : ℕ) : ((r.leafVar b j).pow m).degree ≤ m := by
    simpa [leafVar] using PolyList.degree_pow_le (r.leafVar b j) m
  have hbg : b * (g + 1) = b * g + b := Nat.mul_succ b g
  have hrange {f : ℕ → PolyList (List (ℕ × ℕ))} {m : ℕ} (hf : ∀ i, (f i).degree ≤ m) :
      (prod ((List.range b).map f)).degree ≤ b * m := by
    refine (degree_prod_le _).trans ((List.sum_le_length_nsmul _ m fun k hk => ?_).trans_eq
      (by simp))
    simp only [List.map_map, List.mem_map] at hk
    obtain ⟨i, -, rfl⟩ := hk
    exact hf i
  have key : ∀ ρ ∈ r.residuals n₀ b g P, ρ.degree ≤ D := by
    simp only [residuals, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    refine ⟨⟨?_, ?_, ?_⟩, fun i _ => ⟨?_, fun q hq => ?_⟩⟩
    · simp only [scaleRes, leafVar, degree_append, degree_smul, degree_var, degree_const]
      omega
    · have h₁ : (prod ((List.range b).map (r.paramVar b))).degree ≤ b * 1 :=
        hrange fun i => le_rfl
      simp only [prodRes, leafVar, degree_append, degree_smul, degree_var]
      omega
    · refine degree_flatMap_le fun m _ => ?_
      rw [degree_smul]
      exact (hrange fun i => (hleaf _ _).trans (Nat.sub_le _ _)).trans (by omega)
    · exact degree_flatMap_le fun e _ => by
        rw [degree_var]
        omega
    · have h₁ := h.order_le q hq
      have h₂ : r.scaleExp g * (r.order - q.2) + r.scaleExp g * q.2 = r.scaleExp g * r.order := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h₁]
      refine (degree_mul_le _ _).trans ((add_le_add (hleaf _ _) (degree_flatMap_le
        (n := r.degree + r.scaleExp g * q.2 + 1) fun m hm => ?_)).trans (by omega))
      rw [degree_smul]
      have h₃ : r.scaleExp g * m.1.2.2 ≤ r.scaleExp g * q.2 :=
        Nat.mul_le_mul_left _ (h.scale_le q hq m hm)
      have h₄ := h.degree_le q hq m hm
      refine (degree_mul_le _ _).trans ((add_le_add (hleaf _ _) ((degree_mul_le _ _).trans
        (add_le_add (hleaf _ _) (degree_var _).le))).trans ?_)
      omega
  rw [testPoly, degree_append, degree_smul]
  refine max_le (degree_flatMap_le fun ρ hρ => (degree_pow_le _ _).trans
    (Nat.mul_le_mul_left 2 (key ρ hρ))) ((degree_pow_le _ _).trans
      (Nat.mul_le_mul_left 2 ((hleaf _ _).trans (by omega))))

/-- **The polynomial of an equation is primitive recursive** in all data. -/
@[fun_prop]
theorem primrec_testPoly {α : Type*} [Primcodable α] {n₀ b g : α → ℕ} {P : α → PolyList ℕ}
    (hn₀ : Primrec n₀) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => r.testPoly (n₀ x) (b x) (g x) (P x) := by
  unfold testPoly residuals scaleRes prodRes equationRes leakRes rowRes paramVar leafVar
    scaleFactor zeroConst errorConst scaleExp
  primrec

end Syntax

end Percolation.RegisterData
