/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetric multilinear maps and their diagonal

Outline: `GUIDE.md` §12.14a.

A symmetric multilinear map is determined by its diagonal. Quantitatively, if
`‖T (v, …, v)‖ ≤ C ‖v‖ ^ n` for a symmetric continuous `n`-linear map `T`, then
`‖T‖ ≤ n ^ n / n! * C`. The derivatives of a `C ^ n` function are symmetric, so that their norms are
controlled by the derivatives along lines.

* `Percolation.Expansion.smul_apply_eq_sum_signs`: the polarization identity.
* `Percolation.Expansion.opNorm_le_of_symm_of_diag`: the bound of the norm by the diagonal.
* `Percolation.Expansion.opNorm_le_two_mul_of_symm_bilin` and
  `Percolation.Expansion.opNorm_le_of_symm_trilin`: the constants `2` and `9 / 2` in degrees two
  and three.
* `Percolation.Expansion.iteratedFDeriv_comp_perm`: the symmetry of the `n`-th derivative of a
  function of class `C ^ n` over `ℝ` or `ℂ`.
-/

@[expose] public section

open Equiv Finset Fintype
open scoped Nat Topology

namespace Percolation.Expansion

/-! ### Polarization -/

section Polarization

variable {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The sum over all signs of `∏ i, ε i * ∏ i, ε (r i)` counts the bijections `r`. -/
private theorem sum_signs_prod_mul_prod_comp [DecidableEq ι] (r : ι → ι)
    [Decidable (Function.Bijective r)] :
    ∑ ε : ι → ℤˣ, (∏ i, ((ε i : ℤ) : 𝕜)) * ∏ i, ((ε (r i) : ℤ) : 𝕜) =
      if Function.Bijective r then 2 ^ card ι else 0 := by
  have hsq : ∀ e : ℤˣ, ((e : ℤ) : 𝕜) * ((e : ℤ) : 𝕜) = 1 := fun e => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  split_ifs with hr
  · have h : ∀ ε : ι → ℤˣ, (∏ i, ((ε i : ℤ) : 𝕜)) * ∏ i, ((ε (r i) : ℤ) : 𝕜) = 1 := fun ε => by
      rw [hr.prod_comp fun i => ((ε i : ℤ) : 𝕜), ← prod_mul_distrib]
      exact prod_eq_one fun i _ => hsq (ε i)
    simp [h, Fintype.card_units_int]
  · obtain ⟨j, hj⟩ : ∃ j, ∀ i, r i ≠ j := by
      have := mt Finite.surjective_iff_bijective.1 hr
      simpa [Function.Surjective] using this
    refine sum_involution (fun ε _ => Function.update ε j (-ε j)) ?_ ?_ (by simp) (by simp)
    · intro ε _
      have h1 : ∏ i, ((Function.update ε j (-ε j) i : ℤ) : 𝕜) = -∏ i, ((ε i : ℤ) : 𝕜) := by
        rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ (fun i => ((ε i : ℤ) : 𝕜))
          (mem_univ j), Function.update_self, Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (ne_of_mem_erase hi)]]
        push_cast
        ring
      have h2 : ∀ i, Function.update ε j (-ε j) (r i) = ε (r i) := fun i =>
        Function.update_of_ne (hj i) _ _
      simp only [h1, h2]
      ring
    · intro ε _ _ h
      have := congrFun h j
      rw [Function.update_self] at this
      exact absurd this (by rcases Int.units_eq_one_or (ε j) with h | h <;> rw [h] <;> decide)

/-- **Polarization identity**: a symmetric multilinear map is an alternating sum of its diagonal
values at the signed sums of the arguments. -/
theorem smul_apply_eq_sum_signs [DecidableEq ι]
    (T : ContinuousMultilinearMap 𝕜 (fun _ : ι => E) F)
    (hT : ∀ (v : ι → E) (σ : Perm ι), T (v ∘ σ) = T v) (v : ι → E) :
    ((2 ^ card ι * (card ι)! : ℕ) : 𝕜) • T v =
      ∑ ε : ι → ℤˣ, (∏ i, ((ε i : ℤ) : 𝕜)) • T fun _ => ∑ i, ((ε i : ℤ) : 𝕜) • v i := by
  classical
  have hexp : ∀ ε : ι → ℤˣ, (T fun _ => ∑ i, ((ε i : ℤ) : 𝕜) • v i) =
      ∑ r : ι → ι, (∏ i, ((ε (r i) : ℤ) : 𝕜)) • T (v ∘ r) := fun ε => by
    rw [T.map_sum]
    exact sum_congr rfl fun r _ => T.map_smul_univ _ _
  simp_rw [hexp, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, sum_signs_prod_mul_prod_comp, ite_smul, zero_smul]
  rw [← sum_filter]
  have hbij : ∑ r with Function.Bijective r, (2 ^ card ι : 𝕜) • T (v ∘ r) =
      ∑ σ : Perm ι, (2 ^ card ι : 𝕜) • T (v ∘ σ) :=
    sum_bij (fun r h => Equiv.ofBijective r (mem_filter.1 h).2) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => by injection h) (fun σ _ => ⟨σ, by simp, by ext; rfl⟩)
      fun _ _ => rfl
  rw [hbij]
  simp only [hT, sum_const, Finset.card_univ, card_perm]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  push_cast
  rw [mul_comm]

/-- On the unit ball a symmetric multilinear map is bounded by its diagonal. -/
private theorem norm_apply_le_of_symm_of_diag
    (T : ContinuousMultilinearMap 𝕜 (fun _ : ι => E) F)
    (hT : ∀ (v : ι → E) (σ : Perm ι), T (v ∘ σ) = T v) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v : E, ‖T fun _ => v‖ ≤ C * ‖v‖ ^ card ι) {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖T v‖ ≤ (card ι : ℝ) ^ card ι / (card ι)! * C := by
  classical
  have hunit : ∀ e : ℤˣ, ‖((e : ℤ) : 𝕜)‖ = 1 := fun e => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hterm : ∀ ε : ι → ℤˣ, ‖(∏ i, ((ε i : ℤ) : 𝕜)) • T fun _ => ∑ i, ((ε i : ℤ) : 𝕜) • v i‖ ≤
      C * (card ι : ℝ) ^ card ι := fun ε => by
    have hsum : ‖∑ i, ((ε i : ℤ) : 𝕜) • v i‖ ≤ card ι := by
      refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (by simp : ∑ _i : ι, (1 : ℝ) = card ι)
      rw [norm_smul, hunit, one_mul]
      exact hv i
    rw [norm_smul, norm_prod, Finset.prod_congr rfl fun i _ => hunit (ε i), prod_const_one, one_mul]
    exact (hdiag _).trans (by gcongr)
  have h := norm_sum_le_of_le univ fun ε _ => hterm ε
  rw [← smul_apply_eq_sum_signs T hT v, norm_smul, RCLike.norm_natCast, sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, nsmul_eq_mul] at h
  push_cast at h
  rw [mul_assoc] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_comm _ C]
  exact le_of_mul_le_mul_left h (by positivity)

/-- **The norm of a symmetric multilinear map is controlled by its diagonal.** -/
theorem opNorm_le_of_symm_of_diag
    (T : ContinuousMultilinearMap 𝕜 (fun _ : ι => E) F)
    (hT : ∀ (v : ι → E) (σ : Perm ι), T (v ∘ σ) = T v) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v : E, ‖T fun _ => v‖ ≤ C * ‖v‖ ^ card ι) :
    ‖T‖ ≤ (card ι : ℝ) ^ card ι / (card ι)! * C := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  by_cases h0 : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [T.map_coord_zero i hi, norm_zero]
    positivity
  push Not at h0
  have hne : ∀ i, ((‖v i‖ : ℝ) : 𝕜) ≠ 0 := fun i =>
    RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 i))
  have hv : v = fun i => ((‖v i‖ : ℝ) : 𝕜) • (((‖v i‖ : ℝ) : 𝕜)⁻¹ • v i) := by
    ext i
    rw [smul_inv_smul₀ (hne i)]
  have hunit : ∀ i, ‖(((‖v i‖ : ℝ) : 𝕜)⁻¹ • v i)‖ ≤ 1 := fun i => by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
  conv_lhs => rw [hv, T.map_smul_univ, norm_smul, norm_prod]
  simp only [RCLike.norm_ofReal, abs_norm]
  rw [mul_comm]
  gcongr
  exact norm_apply_le_of_symm_of_diag T hT hC hdiag hunit

/-- A function of `n + 1` variables is symmetric if it is invariant under the exchanges of two
adjacent variables. -/
theorem comp_perm_eq_of_swap {α β : Type*} {n : ℕ} {f : (Fin (n + 1) → α) → β}
    (h : ∀ (v : Fin (n + 1) → α) (i : Fin n), f (v ∘ swap i.castSucc i.succ) = f v)
    (v : Fin (n + 1) → α) (σ : Perm (Fin (n + 1))) : f (v ∘ σ) = f v := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing v with
  | mem τ hτ => obtain ⟨i, rfl⟩ := hτ; exact h v i
  | one => rfl
  | mul τ ρ _ _ hτ hρ => rw [Perm.coe_mul, ← Function.comp_assoc, hρ, hτ]

/-- A symmetric bilinear map with `‖B (v, v)‖ ≤ C ‖v‖ ^ 2` has norm at most `2 * C`. -/
theorem opNorm_le_two_mul_of_symm_bilin {B : E [×2]→L[𝕜] F}
    (hsymm : ∀ a b, B ![a, b] = B ![b, a]) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v, ‖B ![v, v]‖ ≤ C * ‖v‖ ^ 2) : ‖B‖ ≤ 2 * C := by
  refine (opNorm_le_of_symm_of_diag B (comp_perm_eq_of_swap fun v i => ?_) hC fun v => ?_).trans_eq
    (by norm_num)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    convert hsymm (v 1) (v 0) using 2 <;> ext j <;> fin_cases j <;> rfl
  · rw [Fintype.card_fin]
    convert hdiag v using 3
    ext j
    fin_cases j <;> rfl

/-- A symmetric trilinear map with `‖T (v, v, v)‖ ≤ C ‖v‖ ^ 3` has norm at most `9 / 2 * C`. -/
theorem opNorm_le_of_symm_trilin {T : E [×3]→L[𝕜] F}
    (h01 : ∀ a b c, T ![a, b, c] = T ![b, a, c])
    (h12 : ∀ a b c, T ![a, b, c] = T ![a, c, b]) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v, ‖T ![v, v, v]‖ ≤ C * ‖v‖ ^ 3) : ‖T‖ ≤ 9 / 2 * C := by
  refine (opNorm_le_of_symm_of_diag T (comp_perm_eq_of_swap fun v i => ?_) hC fun v => ?_).trans_eq
    (by norm_num [Nat.factorial])
  · fin_cases i
    · convert h01 (v 1) (v 0) (v 2) using 2 <;> ext j <;> fin_cases j <;> rfl
    · convert h12 (v 0) (v 2) (v 1) using 2 <;> ext j <;> fin_cases j <;> rfl
  · rw [Fintype.card_fin]
    convert hdiag v using 3
    ext j
    fin_cases j <;> rfl

end Polarization

/-! ### Symmetry of the iterated derivative -/

section IteratedFDeriv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}

/-- The derivative of order `n + 2` is symmetric in its first two arguments. -/
private theorem iteratedFDeriv_comp_swap_zero_one {n : ℕ} (hf : ContDiffAt 𝕜 (n + 2 : ℕ) f x)
    (v : Fin (n + 2) → E) :
    iteratedFDeriv 𝕜 (n + 2) f x (v ∘ swap 0 1) = iteratedFDeriv 𝕜 (n + 2) f x v := by
  have hg : ContDiffAt 𝕜 2 (iteratedFDeriv 𝕜 n f) x :=
    hf.iteratedFDeriv_right (by push_cast; rw [add_comm])
  have hsymm : IsSymmSndFDerivAt 𝕜 (iteratedFDeriv 𝕜 n f) x := hg.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 (n + 1) f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
  have hd' : DifferentiableAt 𝕜 (fderiv 𝕜 (iteratedFDeriv 𝕜 n f)) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ : ∀ w : Fin (n + 2) → E, iteratedFDeriv 𝕜 (n + 2) f x w =
      fderiv 𝕜 (fderiv 𝕜 (iteratedFDeriv 𝕜 n f)) x (w 0) (w 1) fun i => w i.succ.succ := fun w => by
    let ev : (E →L[𝕜] E [×n]→L[𝕜] F) →L[𝕜] F :=
      (ContinuousMultilinearMap.apply 𝕜 (fun _ => E) F fun i => w i.succ.succ).comp
        (ContinuousLinearMap.apply 𝕜 _ (w 1))
    rw [hd.iteratedFDeriv_succ_apply_left']
    exact congrArg (fun L => L (w 0)) (ev.hasFDerivAt.comp x hd'.hasFDerivAt).fderiv
  rw [happ, happ]
  have h2 : ∀ i : Fin n, swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ := fun i =>
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right, h2]
  rw [hsymm.eq]

/-- **Symmetry of the `n`-th derivative** of a function of class `C ^ n` at a point. -/
theorem iteratedFDeriv_comp_perm {n : ℕ} (hf : ContDiffAt 𝕜 n f x) (v : Fin n → E)
    (σ : Perm (Fin n)) : iteratedFDeriv 𝕜 n f x (v ∘ σ) = iteratedFDeriv 𝕜 n f x v := by
  induction n generalizing x with
  | zero => rw [Subsingleton.elim (v ∘ σ) v]
  | succ n ih =>
    refine comp_perm_eq_of_swap (fun v i => ?_) v σ
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact iteratedFDeriv_comp_swap_zero_one hf v
      · have hd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 (n + 1) f) x :=
          (hf.iteratedFDeriv_right (m := 1) (by push_cast; rw [add_comm])).differentiableAt
            one_ne_zero
        have htail : Fin.tail (v ∘ swap j.succ.castSucc j.succ.succ) =
            Fin.tail v ∘ swap j.castSucc j.succ := by
          ext k
          simp only [Fin.tail, Function.comp_apply, ← Fin.succ_castSucc]
          rw [(Fin.succ_injective _).swap_apply]
        have h0 : swap j.succ.castSucc j.succ.succ 0 = 0 :=
          swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm
        have hev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 (n + 1 : ℕ) f y :=
          (hf.eventually (by simp)).mono fun y hy => hy.of_le (by exact_mod_cast Nat.le_succ _)
        rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left', htail,
          Function.comp_apply, h0]
        congr 1
        exact Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy => ih hy _ _)

/-- The `n`-th derivative is controlled by its values on the diagonal. -/
theorem norm_iteratedFDeriv_le_of_diag {n : ℕ} (hf : ContDiffAt 𝕜 n f x) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ v : E, ‖iteratedFDeriv 𝕜 n f x fun _ => v‖ ≤ C * ‖v‖ ^ n) :
    ‖iteratedFDeriv 𝕜 n f x‖ ≤ (n : ℝ) ^ n / n ! * C := by
  simpa only [Fintype.card_fin] using opNorm_le_of_symm_of_diag (iteratedFDeriv 𝕜 n f x)
    (iteratedFDeriv_comp_perm hf) hC (by simpa only [Fintype.card_fin] using hdiag)

/-- The third derivative is invariant under the two exchanges of adjacent arguments. -/
theorem iteratedFDeriv_three_symm (hf : ContDiffAt 𝕜 3 f x) :
    (∀ a b c, iteratedFDeriv 𝕜 3 f x ![a, b, c] = iteratedFDeriv 𝕜 3 f x ![b, a, c]) ∧
      ∀ a b c, iteratedFDeriv 𝕜 3 f x ![a, b, c] = iteratedFDeriv 𝕜 3 f x ![a, c, b] := by
  constructor <;> intro a b c
  · rw [← iteratedFDeriv_comp_perm (n := 3) hf ![a, b, c] (swap 0 1)]
    congr 1
    ext j
    fin_cases j <;> rfl
  · rw [← iteratedFDeriv_comp_perm (n := 3) hf ![a, b, c] (swap 1 2)]
    congr 1
    ext j
    fin_cases j <;> rfl

end IteratedFDeriv

end Percolation.Expansion
