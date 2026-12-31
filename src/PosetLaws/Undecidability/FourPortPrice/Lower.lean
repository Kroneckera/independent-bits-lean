/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Program
public import PosetLaws.Undecidability.FourPortPrice.Objective
public import PosetLaws.Laws.Product
public import PosetLaws.Undecidability.CubeLaws

/-!
# The lower bounds

Statements 1 and 2 of the four-port price. A realizable point of the
price program is read exactly by a machine law `μ₀` on `B_{d+12}`; the product of `μ₀` with
three independent bits `O₁, O₂, O₃` (`outLaw`, an `appendLaw`) is a finite image law on
`B_{d+15}` whose objective is `((1 - q₁)(1 - q₂))² - h² (…)` (`priceObj_outLaw`). The
zero-type point (`zeroPoint`) gives the value `0` (statement 1); for a record `j ∈ W` with active
ramp `γ`, the integral-type point with scale `x = min(ξ, γ / R_j)` built from a certificate of
least height (`recordPoint`) gives `P_jl² x^M` (statement 2). In both, `P(O₃ = 1)` is chosen so
that the top mass is `τ t = 2^(-d-2) t`.

Outline: GUIDE.md §11.6, "Lower bounds".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine Slot BernoulliCube PosetLaws.Laws

variable {d : ℕ}

/-! ### Products with independent output bits -/

/-- The law of `(Y, O₁, O₂, O₃)` with `Y ~ μ₀` on `B_{d+12}` and independent bits `O_{i+1}` with
`P(O_{i+1} = 1) = q i`. -/
noncomputable def outLaw (d : ℕ) (μ₀ : Cube (d + 12) → ℝ) (q : Fin 3 → ℝ) : Cube (d + 15) → ℝ :=
  appendLaw (n := 3) μ₀ (bernWeight q)

/-- A finite image law times independent bits is a finite image law. -/
theorem outLaw_mem_finiteImageLaws {μ₀ : Cube (d + 12) → ℝ}
    (hμ₀ : μ₀ ∈ finiteImageLaws (Cube (d + 12))) {q : Fin 3 → ℝ} (hq : IsBias q) :
    outLaw d μ₀ q ∈ finiteImageLaws (Cube (d + 15)) :=
  appendLaw_bernWeight_mem_finiteImageLaws hμ₀ hq

/-- The marginal of `outLaw d μ₀ q` on the machine cube is `μ₀`. -/
theorem marg_outLaw (μ₀ : Cube (d + 12) → ℝ) (q : Fin 3 → ℝ) : marg d (outLaw d μ₀ q) = μ₀ :=
  pushMass_proj_appendLaw (m := d + 12) (n := 3) μ₀ (sum_bernWeight q)

/-- The bit `outBit d j` is the `j`-th coordinate of the last block of `Fin.append a b`. -/
theorem append_outBit (a : Cube (d + 12)) (b : Cube 3) (j : Fin 3) :
    Fin.append a b (outBit d j) = b j := by
  have h : outBit d j = Fin.natAdd (d + 12) j := Fin.ext (by simp [outBit])
  rw [h, Fin.append_right]

/-- The mass of `O_{i+1} = 0` under `outLaw d μ₀ q` is `1 - q i` times the mass of `μ₀`. -/
theorem bitMass_outLaw (μ₀ : Cube (d + 12) → ℝ) (q : Fin 3 → ℝ) (i : Fin 3) :
    bitMass d i (outLaw d μ₀ q) = (1 - q i) * ∑ y, μ₀ y := by
  have happ : ∀ x : Cube (d + 12) × Cube 3, Fin.appendEquiv (d + 12) 3 x = Fin.append x.1 x.2 :=
    fun _ => rfl
  have key : ∀ a : Cube (d + 12), ∑ b : Cube 3,
      (if b i = false then μ₀ a * bernWeight q b else 0) = μ₀ a * (1 - q i) := by
    intro a
    rw [← bernProb_eq_false, bernProb_setOf_eq_sum, Finset.mul_sum, Finset.sum_filter]
  unfold bitMass outLaw
  rw [Finset.sum_filter, ← (Fin.appendEquiv (d + 12) 3).sum_comp, Fintype.sum_prod_type]
  simp only [happ, append_outBit, appendLaw_append]
  simp only [key]
  rw [← Finset.sum_mul]
  ring

/-- The mass of `O₁ = O₂ = 0` under `outLaw d μ₀ q`. -/
theorem bothMass_outLaw (μ₀ : Cube (d + 12) → ℝ) (q : Fin 3 → ℝ) :
    bothMass d (outLaw d μ₀ q) = (1 - q 0) * (1 - q 1) * ∑ y, μ₀ y := by
  have happ : ∀ x : Cube (d + 12) × Cube 3, Fin.appendEquiv (d + 12) 3 x = Fin.append x.1 x.2 :=
    fun _ => rfl
  have key : ∀ a : Cube (d + 12), ∑ b : Cube 3,
      (if b 0 = false ∧ b 1 = false then μ₀ a * bernWeight q b else 0) =
        μ₀ a * ((1 - q 0) * (1 - q 1)) := by
    intro a
    have h := bernProb_forall_mem_false q {0, 1}
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), bernProb_setOf_eq_sum] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    rw [← h, Finset.mul_sum, Finset.sum_filter]
  unfold bothMass outLaw
  rw [Finset.sum_filter, ← (Fin.appendEquiv (d + 12) 3).sum_comp, Fintype.sum_prod_type]
  simp only [happ, append_outBit, appendLaw_append]
  simp only [key]
  rw [← Finset.sum_mul]
  ring

/-- The top mass of `outLaw d μ₀ q`. -/
theorem outLaw_top (μ₀ : Cube (d + 12) → ℝ) (q : Fin 3 → ℝ) :
    outLaw d μ₀ q ⊤ = μ₀ ⊤ * (q 0 * q 1 * q 2) := by
  have hb : bernWeight q ⊤ = q 0 * q 1 * q 2 := by
    simp [bernWeight, Fin.prod_univ_three, Pi.top_apply]
  change μ₀ ⊤ * bernWeight q ⊤ = μ₀ ⊤ * (q 0 * q 1 * q 2)
  rw [hb]

/-- The objective of a product law whose machine part has total mass one and all residuals zero. -/
theorem priceObj_outLaw {μ₀ : Cube (d + 12) → ℝ} (hμ₀ : ∑ y, μ₀ y = 1) (q : Fin 3 → ℝ)
    {sx sp : Finset (Cube (d + 12))} {R : List (ResForm (d + 12))} {t : ℝ}
    (hR : ∀ ρ ∈ R, ρ.eval t μ₀ = 0) (h : ℕ) :
    priceObj d sx sp R h t (outLaw d μ₀ q) =
      ((1 - q 0) * (1 - q 1)) ^ 2 -
        (h : ℝ) ^ 2 * ((1 - q 0 - reading d sx μ₀) ^ 2 + (1 - q 1 - reading d sp μ₀) ^ 2) := by
  have hsum : ∑ ρ ∈ R.toFinset, ρ.eval t μ₀ ^ 2 = 0 :=
    Finset.sum_eq_zero fun ρ hρ => by simp [hR ρ (List.mem_toFinset.mp hρ)]
  simp only [priceObj, bothMass_outLaw, bitMass_outLaw, marg_outLaw, hμ₀, mul_one, hsum]
  ring

/-- The cap `τ t = 2^(-d-2) t`: the machine top mass `2^(-d)` times the mass `c · t / (4 c)` of
the top word of the output bits. -/
theorem inv_two_pow_mul_mul_div_four_mul (d : ℕ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (2 ^ d : ℝ)⁻¹ * (c * (t / (4 * c))) = 2 ^ (-(d + 2 : ℤ)) * t := by
  have h4 : (2 : ℝ) ^ (-(d + 2 : ℤ)) = (2 ^ d : ℝ)⁻¹ * (1 / 4) := by
    rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, mul_inv]
    norm_num
  rw [h4]
  field_simp

/-! ### Realizable points -/

variable (E : Representation)

/-- The phase `l ∈ {0, 1}` as a real satisfies `l = l²`. -/
theorem phase_cast_sq (l : Fin 2) : ((l : ℕ) : ℝ) = ((l : ℕ) : ℝ) * ((l : ℕ) : ℝ) := by
  fin_cases l <;> norm_num

/-- The phase `l ∈ {0, 1}` as a real is at most one. -/
theorem phase_cast_le_one (l : Fin 2) : ((l : ℕ) : ℝ) ≤ 1 := by
  fin_cases l <;> norm_num

/-- The affine identity `z - t' + e₁/2 = 0` at the phase `l`. -/
theorem phase_zed_eq (l : Fin 2) (t : ℝ) :
    t / 2 ^ (l : ℕ) - t + ((l : ℕ) : ℝ) * t / 2 = 0 := by
  fin_cases l <;> norm_num; ring

/-- A form vanishing at a certificate sums to zero over the pair slots, scaled by `x²`. -/
theorem sum_pi_eq_zero (E : Representation) {F : MvPolynomial (Fin (E.k + 1)) ℤ}
    {n : Fin (E.k + 1) → ℕ} (hF : F ∈ E.forms)
    (hF0 : MvPolynomial.eval (fun a => (n a : ℤ)) F = 0) (x : ℝ) :
    ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
      (x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ))) = 0 := by
  have h := Representation.eval_eq_sum_pairs hF (fun a => (n a : ℤ))
  rw [hF0] at h
  have h' : ∑ s ∈ E.pairs, (F.coeff s : ℝ) *
      ((n (E.pairFst s) : ℝ) * (n (E.pairSnd s) : ℝ)) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    linarith
  calc ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
        (x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)))
      = x ^ 2 * ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
          ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = x ^ 2 * ∑ s ∈ E.pairs, (F.coeff s : ℝ) *
          ((n (E.pairFst s) : ℝ) * (n (E.pairSnd s) : ℝ)) := by
        rw [Finset.sum_coe_sort E.pairs (fun s => (F.coeff s : ℝ) *
          ((n (E.pairFst s) : ℝ) * (n (E.pairSnd s) : ℝ)))]
    _ = 0 := by rw [h', mul_zero]

/-- The zero-type point at `t`: `t' = z = t`, `σ_x = ξ`, every other slot `0`. -/
noncomputable def zeroPoint (ξ : ℚ) (t : ℝ) : Slot E → ℝ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl .tCopy))) => t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl .zed))) => t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl .sigX))) => ξ
  | _ => 0

/-- The zero point is realizable. -/
theorem realizable_zeroPoint {ξ : ℚ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (E.priceProgram ξ).Realizable t (zeroPoint E ξ t) := by
  have hξ0' : (0 : ℝ) ≤ ξ := by exact_mod_cast hξ0
  have hξ1' : (ξ : ℝ) ≤ 1 := by exact_mod_cast hξ1
  unfold GateProgram.Realizable
  refine ⟨?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · intro w
    rcases w with a | s | a | p | i
    · simp [zeroPoint]
    · simp [zeroPoint]
    · simp [zeroPoint]
    · cases p <;> simp [zeroPoint, ht.1, ht.2, hξ0', hξ1', Set.mem_Icc]
    · simp [zeroPoint]
  · rw [Representation.priceProgram_prods]
    refine (E.forall_mem_prods_iff (w := zeroPoint E ξ t) (fun a b : ℝ => a = b)).2 ?_
    simp [zeroPoint, Slot.v, Slot.pi, Slot.nm, Slot.y]
  · rw [Representation.priceProgram_affs]
    refine (E.forall_mem_affs_iff (ξ := ξ) (t := t) (w := zeroPoint E ξ t)
      (fun a : ℝ => a = 0)).2 ?_
    simp [zeroPoint, Slot.v, Slot.pi, Slot.sig, Slot.nm]
  · simp [zeroPoint, Slot.v]
  · intro i
    simp [zeroPoint, Slot.v]

/-- The integral-type point of a certificate `n` of `j` at phase `l`, with scale `x` and ramp
value `γ`: `v_a = x n_a`, `Π_ab = x² n_a n_b`, `θ = θ₂ = l`, …,
`V = x P_jl`, `y_i = x^(2^i)`, `P_* = x^65537 P_jl`. -/
noncomputable def recordPoint (n : Fin (E.k + 1) → ℕ) (j : Fin 4 → ℕ) (l : Fin 2)
    (ξ : ℚ) (t x γ : ℝ) : Slot E → ℝ
  | Sum.inl a => x * n a
  | Sum.inr (Sum.inl s) => x ^ 2 * (n (E.pairFst s.val) * n (E.pairSnd s.val))
  | Sum.inr (Sum.inr (Sum.inl a)) => γ - x * n a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
    match p with
    | .tCopy => t
    | .phase => l
    | .phaseSq => l
    | .e₁ => l * t
    | .zed => t / 2 ^ (l : ℕ)
    | .gam => γ
    | .sigX => ξ - x
    | .e₂ => x * (j 1 * t / 2 ^ (l : ℕ))
    | .e₃ => x * γ
    | .sigL => x / 4 * (j 1 * t / 2 ^ (l : ℕ) - j 0 - γ)
    | .sigR => x / 4 * (j 0 + 2 - j 1 * t / 2 ^ (l : ℕ) - γ)
    | .e₄ => l * (x * j 1)
    | .e₅ => l * (x * j 2)
    | .lab => x * label j l
    | .pStar => x ^ 65537 * label j l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => x ^ 2 ^ ((i : ℕ) + 1)

/-- The record point at a general scale `x` and ramp value `γ`, with `u` the argument of the
tent, under the bounds of section 4: the common part of `realizable_recordPoint`. -/
theorem realizable_recordPoint_of_mul_height_le (E : Representation) {n : Fin (E.k + 1) → ℕ}
    {j : Fin 4 → ℕ} (hn : E.IsCertificate j n) (l : Fin 2) (ξ : ℚ) {t x γ u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hξ1 : (ξ : ℝ) ≤ 1) (hx0 : 0 < x) (hxξ : x ≤ ξ)
    (hxR : x * (E.height n : ℝ) ≤ γ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : u = (j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0) (hu0 : 0 < u) (hu2 : u < 2)
    (hγl : γ ≤ u) (hγr : γ ≤ 2 - u) :
    (E.priceProgram ξ).Realizable t (recordPoint E n j l ξ t x γ) := by
  have hport : ∀ i : Fin 4, (n (E.port i) : ℝ) = j i := fun i => by
    exact_mod_cast hn.port_eq i
  have hn0 : (n 0 : ℝ) = 1 := by exact_mod_cast hn.1
  have hnR : ∀ a, (n a : ℝ) ≤ E.height n := fun a => by
    exact_mod_cast Representation.le_height n a
  have hxnγ : ∀ a, x * (n a : ℝ) ≤ γ := fun a =>
    (mul_le_mul_of_nonneg_left (hnR a) hx0.le).trans hxR
  have hxn : ∀ a, 0 ≤ x * (n a : ℝ) ∧ x * (n a : ℝ) ≤ 1 := fun a =>
    ⟨mul_nonneg hx0.le (Nat.cast_nonneg _), (hxnγ a).trans hγ1⟩
  have hx1 : x ≤ 1 := hxξ.trans hξ1
  have hxj : ∀ i : Fin 4, x * (j i : ℝ) ≤ 1 := fun i => by
    have h := (hxn (E.port i)).2
    rwa [hport i] at h
  have ht2 : t ≤ (2 : ℝ) ^ (l : ℕ) := ht.2.trans (one_le_pow₀ (by norm_num))
  have hJ0 : 0 ≤ (j 1 : ℝ) * t / 2 ^ (l : ℕ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1) (by positivity)
  have hJle : (j 1 : ℝ) * t / 2 ^ (l : ℕ) ≤ j 1 := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg _)
  have hlabR : (label j l : ℝ) ≤ E.height n := by
    have h : label j l ≤ E.height n := by
      fin_cases l
      · exact hn.le_height_of_port 1
      · exact hn.le_height_of_port 2
    exact_mod_cast h
  have hlabn : 0 ≤ x * (label j l : ℝ) ∧ x * (label j l : ℝ) ≤ 1 :=
    ⟨mul_nonneg hx0.le (Nat.cast_nonneg _),
      ((mul_le_mul_of_nonneg_left hlabR hx0.le).trans hxR).trans hγ1⟩
  have hx4 : 0 ≤ x / 4 := div_nonneg hx0.le (by norm_num)
  have hsL : 0 ≤ u - γ := by linarith
  have hsL2 : u - γ ≤ 2 := by linarith
  have hsR : 0 ≤ 2 - u - γ := by linarith
  have hsR2 : 2 - u - γ ≤ 2 := by linarith
  have hLe : (j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0 - γ = u - γ := by rw [hu]
  have hRe : (j 0 : ℝ) + 2 - (j 1 : ℝ) * t / 2 ^ (l : ℕ) - γ = 2 - u - γ := by
    rw [hu]; ring
  have h65 : x ^ 65537 = x ^ 2 ^ (((15 : Fin 16) : ℕ) + 1) * x := by
    rw [← pow_succ]
    congr 1
  have hpS : x ^ 65537 * (label j l : ℝ) =
      x ^ 2 ^ (((15 : Fin 16) : ℕ) + 1) * (x * label j l) := by
    rw [h65]; ring
  -- the named slots
  have f_v : ∀ a, recordPoint E n j l ξ t x γ (Slot.v a) = x * (n a : ℝ) := fun a => rfl
  have f_pi : ∀ s : {s // s ∈ E.pairs}, recordPoint E n j l ξ t x γ (Slot.pi s) =
      x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) := fun s => rfl
  have f_sig : ∀ a, recordPoint E n j l ξ t x γ (Slot.sig a) = γ - x * (n a : ℝ) :=
    fun a => rfl
  have f_tCopy : recordPoint E n j l ξ t x γ (Slot.nm .tCopy) = t := rfl
  have f_phase : recordPoint E n j l ξ t x γ (Slot.nm .phase) = ((l : ℕ) : ℝ) := rfl
  have f_phaseSq : recordPoint E n j l ξ t x γ (Slot.nm .phaseSq) = ((l : ℕ) : ℝ) := rfl
  have f_e1 : recordPoint E n j l ξ t x γ (Slot.nm .e₁) = ((l : ℕ) : ℝ) * t := rfl
  have f_zed : recordPoint E n j l ξ t x γ (Slot.nm .zed) = t / 2 ^ (l : ℕ) := rfl
  have f_gam : recordPoint E n j l ξ t x γ (Slot.nm .gam) = γ := rfl
  have f_sigX : recordPoint E n j l ξ t x γ (Slot.nm .sigX) = (ξ : ℝ) - x := rfl
  have f_e2 : recordPoint E n j l ξ t x γ (Slot.nm .e₂) =
      x * ((j 1 : ℝ) * t / 2 ^ (l : ℕ)) := rfl
  have f_e3 : recordPoint E n j l ξ t x γ (Slot.nm .e₃) = x * γ := rfl
  have f_sigL : recordPoint E n j l ξ t x γ (Slot.nm .sigL) =
      x / 4 * ((j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0 - γ) := rfl
  have f_sigR : recordPoint E n j l ξ t x γ (Slot.nm .sigR) =
      x / 4 * ((j 0 : ℝ) + 2 - (j 1 : ℝ) * t / 2 ^ (l : ℕ) - γ) := rfl
  have f_e4 : recordPoint E n j l ξ t x γ (Slot.nm .e₄) =
      ((l : ℕ) : ℝ) * (x * (j 1 : ℝ)) := rfl
  have f_e5 : recordPoint E n j l ξ t x γ (Slot.nm .e₅) =
      ((l : ℕ) : ℝ) * (x * (j 2 : ℝ)) := rfl
  have f_lab : recordPoint E n j l ξ t x γ (Slot.nm .lab) = x * (label j l : ℝ) := rfl
  have f_pS : recordPoint E n j l ξ t x γ (Slot.nm .pStar) =
      x ^ 65537 * (label j l : ℝ) := rfl
  have f_y : ∀ i : Fin 16, recordPoint E n j l ξ t x γ (Slot.y i) = x ^ 2 ^ ((i : ℕ) + 1) :=
    fun i => rfl
  -- the range
  have hnm : ∀ p : PriceSlot,
      recordPoint E n j l ξ t x γ (Slot.nm p) ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    cases p
    · rw [f_tCopy]; exact ht
    · rw [f_phase]; exact ⟨Nat.cast_nonneg _, phase_cast_le_one l⟩
    · rw [f_phaseSq]; exact ⟨Nat.cast_nonneg _, phase_cast_le_one l⟩
    · rw [f_e1]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) ht.1,
        (mul_le_of_le_one_left ht.1 (phase_cast_le_one l)).trans ht.2⟩
    · rw [f_zed]
      exact ⟨div_nonneg ht.1 (by positivity),
        (div_le_one (by positivity)).2 (ht.2.trans (one_le_pow₀ (by norm_num)))⟩
    · rw [f_gam]; exact ⟨hγ0.le, hγ1⟩
    · rw [f_sigX]; exact ⟨by linarith, by linarith⟩
    · rw [f_e2]
      exact ⟨mul_nonneg hx0.le hJ0, (mul_le_mul_of_nonneg_left hJle hx0.le).trans (hxj 1)⟩
    · rw [f_e3]; exact ⟨mul_nonneg hx0.le hγ0.le, (mul_le_of_le_one_left hγ0.le hx1).trans hγ1⟩
    · rw [f_sigL, hLe]
      exact ⟨mul_nonneg hx4 hsL, by
        have := mul_le_mul_of_nonneg_left hsL2 hx4
        linarith⟩
    · rw [f_sigR, hRe]
      exact ⟨mul_nonneg hx4 hsR, by
        have := mul_le_mul_of_nonneg_left hsR2 hx4
        linarith⟩
    · rw [f_e4]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hx0.le (Nat.cast_nonneg _)),
        (mul_le_of_le_one_left (mul_nonneg hx0.le (Nat.cast_nonneg _))
          (phase_cast_le_one l)).trans (hxj 1)⟩
    · rw [f_e5]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hx0.le (Nat.cast_nonneg _)),
        (mul_le_of_le_one_left (mul_nonneg hx0.le (Nat.cast_nonneg _))
          (phase_cast_le_one l)).trans (hxj 2)⟩
    · rw [f_lab]; exact hlabn
    · rw [f_pS, hpS]
      exact ⟨mul_nonneg (pow_nonneg hx0.le _) hlabn.1,
        (mul_le_of_le_one_left hlabn.1 (pow_le_one₀ hx0.le hx1)).trans hlabn.2⟩
  have hv : ∀ a, recordPoint E n j l ξ t x γ (Slot.v a) ∈ Set.Icc (0 : ℝ) 1 := fun a => by
    rw [f_v]; exact ⟨(hxn a).1, (hxn a).2⟩
  have hpi : ∀ s : {s // s ∈ E.pairs},
      recordPoint E n j l ξ t x γ (Slot.pi s) ∈ Set.Icc (0 : ℝ) 1 := fun s => by
    rw [f_pi]
    have e : x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) =
        (x * (n (E.pairFst s.val) : ℝ)) * (x * (n (E.pairSnd s.val) : ℝ)) := by ring
    rw [e]
    exact ⟨mul_nonneg (hxn (E.pairFst s.val)).1 (hxn (E.pairSnd s.val)).1,
      (mul_le_of_le_one_left (hxn (E.pairSnd s.val)).1 (hxn (E.pairFst s.val)).2).trans
        (hxn (E.pairSnd s.val)).2⟩
  have hsig : ∀ a, recordPoint E n j l ξ t x γ (Slot.sig a) ∈ Set.Icc (0 : ℝ) 1 :=
    fun a => by
    rw [f_sig]
    exact ⟨by linarith [hxnγ a], by linarith [(hxn a).1]⟩
  have hyy : ∀ i : Fin 16, recordPoint E n j l ξ t x γ (Slot.y i) ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => by
    rw [f_y]; exact ⟨pow_nonneg hx0.le _, pow_le_one₀ hx0.le hx1⟩
  have hrange : ∀ v : Slot E, recordPoint E n j l ξ t x γ v ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (a | s | a | p | i)
    · exact hv a
    · exact hpi s
    · exact hsig a
    · exact hnm p
    · exact hyy i
  have hprods : ∀ p ∈ (E.priceProgram ξ).prods,
      recordPoint E n j l ξ t x γ p.2.2 =
        recordPoint E n j l ξ t x γ p.1 * recordPoint E n j l ξ t x γ p.2.1 := by
    rw [Representation.priceProgram_prods]
    refine (E.forall_mem_prods_iff (w := recordPoint E n j l ξ t x γ)
      (fun a b : ℝ => a = b)).2 ⟨fun s => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_, ?_⟩
    · simp only [f_pi, f_v]; ring
    · simp only [f_phaseSq, f_phase]; exact phase_cast_sq l
    · simp only [f_e1, f_tCopy, f_phase]; ring
    · simp only [f_e2, f_v, f_zed, hport 1]; ring
    · simp only [f_e3, f_v, f_gam, hn0]; ring
    · simp only [f_e4, f_phase, f_v, hport 1]
    · simp only [f_e5, f_phase, f_v, hport 2]
    · simp only [f_y, f_v, hn0, show ((0 : Fin 16) : ℕ) = 0 from rfl]; ring
    · simp only [f_y, Fin.val_succ, Fin.val_castSucc]
      rw [← pow_add]
      congr 1
      ring
    · simp only [f_pS, f_y, f_lab]
      rw [h65]
      ring
  have haffs : ∀ a ∈ (E.priceProgram ξ).affs,
      a.eval t (recordPoint E n j l ξ t x γ) = 0 := by
    rw [Representation.priceProgram_affs]
    refine (E.forall_mem_affs_iff (ξ := ξ) (t := t) (w := recordPoint E n j l ξ t x γ)
      (fun a : ℝ => a = 0)).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F hF
      simp only [f_pi]
      exact sum_pi_eq_zero E hF (hn.2.2 F hF) x
    · simp only [f_tCopy, sub_self]
    · simp only [f_phaseSq, f_phase, sub_self]
    · simp only [f_zed, f_tCopy, f_e1]
      exact phase_zed_eq l t
    · intro a
      simp only [f_gam, f_v, f_sig]
      ring
    · simp only [f_v, hn0, f_sigX]
      ring
    · simp only [f_e2, f_v, hport 0, f_e3, f_sigL]
      ring
    · simp only [f_v, hport 0, hn0, f_e2, f_e3, f_sigR]
      ring
    · simp only [f_lab, f_v, hport 1, f_e4, f_e5]
      fin_cases l <;> simp [label]
  have hscale : 0 < recordPoint E n j l ξ t x γ (E.priceProgram ξ).scale := by
    rw [Representation.priceProgram_scale, f_v, hn0, mul_one]
    exact hx0
  have hreg : ∀ i : Fin E.k, recordPoint E n j l ξ t x γ ((E.priceProgram ξ).reg i) =
      ((n i.succ : ℕ) : ℝ) * recordPoint E n j l ξ t x γ (E.priceProgram ξ).scale := by
    intro i
    simp only [Representation.priceProgram_reg, Representation.priceProgram_scale, f_v, hn0,
      mul_one]
    ring
  unfold GateProgram.Realizable
  exact ⟨hrange, hprods, haffs, Or.inr ⟨hscale, fun i => ⟨n i.succ, hreg i⟩⟩⟩

/-- The record point is realizable: `n` a certificate of `j` of height `R ≥ 1`, the ramp
`γ = γ_jl(t) > 0`, the scale `x = min(ξ, γ/R)`, `0 < ξ ≤ 1`, `t ∈ [0,1]`. -/
theorem realizable_recordPoint {n : Fin (E.k + 1) → ℕ} {j : Fin 4 → ℕ}
    (hn : E.IsCertificate j n) {l : Fin 2} {ξ : ℚ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < ramp j l t) :
    (E.priceProgram ξ).Realizable t
      (recordPoint E n j l ξ t (min (ξ : ℝ) (ramp j l t / E.height n)) (ramp j l t)) := by
  have hR : (1 : ℝ) ≤ E.height n := by exact_mod_cast hn.one_le_height
  have hRpos : (0 : ℝ) < E.height n := by linarith
  have hγ' : 0 < ramp j l t / E.height n := div_pos hγ hRpos
  have hx0 : 0 < min (ξ : ℝ) (ramp j l t / E.height n) :=
    lt_min (by exact_mod_cast hξ0) hγ'
  have hxξ : min (ξ : ℝ) (ramp j l t / E.height n) ≤ ξ := min_le_left _ _
  have hxR : min (ξ : ℝ) (ramp j l t / E.height n) * E.height n ≤ ramp j l t :=
    (le_div_iff₀ hRpos).1 (min_le_right _ _)
  have htent : 0 < tent ((j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0) := hγ
  obtain ⟨hu0, hu2⟩ := tent_pos_iff.1 htent
  exact realizable_recordPoint_of_mul_height_le (u := (j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0) E hn l ξ ht
    (by exact_mod_cast hξ1) hx0 hxξ hxR hγ (ramp_le_one j l t) rfl hu0 hu2
    (tent_le_left _ htent) (tent_le_right _ htent)

/-! ### Statements 1 and 2 -/

/-- **Statement 1**: a finite image law at the exact cap `τ t` with objective `0`. -/
theorem exists_lower_zero {ξ : ℚ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {S : Slot E → Finset (Cube (d + 12))} {R : List (ResForm (d + 12))}
    (hreal : ∀ (t : ℝ) (w : Slot E → ℝ), (E.priceProgram ξ).Realizable t w →
      ∃ μ ∈ finiteImageLaws (Cube (d + 12)), (∀ v, reading d (S v) μ = w v) ∧
        (∀ ρ ∈ R, ρ.eval t μ = 0) ∧ μ ⊤ = (2 ^ d)⁻¹)
    (h : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μ ∈ finiteImageLaws (Cube (d + 15)), μ ⊤ = 2 ^ (-(d + 2 : ℤ)) * t ∧
      0 ≤ priceObj d (S (v 0)) (S (nm .pStar)) R h t μ := by
  obtain ⟨μ₀, hμ₀, hreading, hR, htop⟩ := hreal t _ (realizable_zeroPoint E hξ0 hξ1 ht)
  have hμ₀sum : ∑ y, μ₀ y = 1 := sum_eq_one_of_mem_closure (subset_closure hμ₀)
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → ℝ, q = ![1, 1, t / 4] := ⟨_, rfl⟩
  have hq0 : q 0 = 1 := by rw [hq]; rfl
  have hq1 : q 1 = 1 := by rw [hq]; rfl
  have hq2 : q 2 = t / 4 := by rw [hq]; rfl
  have hbias : IsBias q := by
    intro i
    fin_cases i
    · change 0 ≤ q 0 ∧ q 0 ≤ 1
      rw [hq0]; norm_num
    · change 0 ≤ q 1 ∧ q 1 ≤ 1
      rw [hq1]; norm_num
    · change 0 ≤ q 2 ∧ q 2 ≤ 1
      rw [hq2]; constructor <;> linarith [ht.1, ht.2]
  refine ⟨outLaw d μ₀ q, outLaw_mem_finiteImageLaws hμ₀ hbias, ?_, ?_⟩
  · rw [outLaw_top, htop, hq0, hq1, hq2]
    rw [← inv_two_pow_mul_mul_div_four_mul d one_ne_zero t]
    ring
  · have h0 : zeroPoint E ξ t (v 0) = 0 := rfl
    have hp : zeroPoint E ξ t (nm .pStar) = 0 := rfl
    rw [priceObj_outLaw hμ₀sum q hR h, hq0, hq1, hreading (v 0), hreading (nm .pStar), h0, hp]
    norm_num

/-- **Statement 2**: for `j ∈ W` and a phase `l`, a finite image law at the exact cap `τ t` with
objective at least `P_jl² min(ξ, γ_jl(t)/R_j)^M`. -/
theorem exists_lower_record {W : Set (Fin 4 → ℕ)} (hE : E.Represents W) {ξ : ℚ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1 / 32) {S : Slot E → Finset (Cube (d + 12))} {R : List (ResForm (d + 12))}
    (hreal : ∀ (t : ℝ) (w : Slot E → ℝ), (E.priceProgram ξ).Realizable t w →
      ∃ μ ∈ finiteImageLaws (Cube (d + 12)), (∀ v, reading d (S v) μ = w v) ∧
        (∀ ρ ∈ R, ρ.eval t μ = 0) ∧ μ ⊤ = (2 ^ d)⁻¹)
    (h : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {j : Fin 4 → ℕ} (hj : j ∈ W) (l : Fin 2) :
    ∃ μ ∈ finiteImageLaws (Cube (d + 15)), μ ⊤ = 2 ^ (-(d + 2 : ℤ)) * t ∧
      (label j l : ℝ) ^ 2 * min (ξ : ℝ) (ramp j l t / E.leastHeight j) ^ priceExp ≤
        priceObj d (S (v 0)) (S (nm .pStar)) R h t μ := by
  by_cases hγ : ramp j l t = 0
  · obtain ⟨μ, hμ, htop, hobj⟩ :=
      exists_lower_zero E (le_of_lt hξ0) (le_trans hξ1 (by norm_num)) hreal h ht
    refine ⟨μ, hμ, htop, ?_⟩
    have hξr : (0 : ℝ) < ξ := by exact_mod_cast hξ0
    have hL : (label j l : ℝ) ^ 2 * min (ξ : ℝ) (ramp j l t / E.leastHeight j) ^ priceExp
        = 0 := by
      rw [hγ, zero_div, min_eq_right hξr.le,
        zero_pow priceExp_ne_zero, mul_zero]
    rw [hL]
    exact hobj
  have hγpos : 0 < ramp j l t := lt_of_le_of_ne (ramp_nonneg j l t) (Ne.symm hγ)
  obtain ⟨n, hn, hheight⟩ :=
    Representation.exists_height_eq_leastHeight (hE.exists_isCertificate hj)
  rw [← hheight]
  have hHpos : (0 : ℝ) < E.height n := by
    have : (1 : ℝ) ≤ (E.height n : ℝ) := by exact_mod_cast hn.one_le_height
    linarith
  have hξr : (0 : ℝ) < ξ := by exact_mod_cast hξ0
  have hξ32 : (ξ : ℝ) ≤ 1 / 32 := by
    have h' := Rat.cast_le (K := ℝ) |>.2 hξ1
    push_cast at h'
    exact h'
  have hξ1' : ξ ≤ 1 := le_trans hξ1 (by norm_num)
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = min (ξ : ℝ) (ramp j l t / E.height n) := ⟨_, rfl⟩
  have hw := realizable_recordPoint E hn hξ0 hξ1' ht hγpos
  rw [← hxdef] at hw
  obtain ⟨μ₀, hμ₀, hreading, hR, htop⟩ := hreal t _ hw
  have hμ₀sum : ∑ y, μ₀ y = 1 := sum_eq_one_of_mem_closure (subset_closure hμ₀)
  have hx0 : 0 < x := by rw [hxdef]; exact lt_min hξr (div_pos hγpos hHpos)
  have hxξ : x ≤ 1 / 32 := by rw [hxdef]; exact le_trans (min_le_left _ _) hξ32
  have hxγ : x * E.height n ≤ ramp j l t := by
    rw [hxdef]; exact (le_div_iff₀ hHpos).1 (min_le_right _ _)
  have hlab : label j l ≤ E.height n := by
    fin_cases l
    · exact hn.le_height_of_port 1
    · exact hn.le_height_of_port 2
  have hLH : (label j l : ℝ) ≤ E.height n := by exact_mod_cast hlab
  have hxL : x * (label j l : ℝ) ≤ 1 := by
    have h1 : x * (label j l : ℝ) ≤ x * (E.height n : ℝ) :=
      mul_le_mul_of_nonneg_left hLH hx0.le
    linarith [ramp_le_one j l t]
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℝ, b = x ^ 65537 * (label j l : ℝ) := ⟨_, rfl⟩
  have hb₂x : b₂ ≤ x := by
    calc b₂ = x ^ 65536 * (x * (label j l : ℝ)) := by rw [hb₂]; ring
      _ ≤ x ^ 65536 * 1 := mul_le_mul_of_nonneg_left hxL (pow_nonneg hx0.le _)
      _ = x ^ 65536 := mul_one _
      _ ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
  have hb₂0 : 0 ≤ b₂ := by
    rw [hb₂]; exact mul_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _)
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → ℝ,
      q = ![1 - x, 1 - b₂, t / (4 * ((1 - x) * (1 - b₂)))] := ⟨_, rfl⟩
  have hq0 : q 0 = 1 - x := by rw [hq]; rfl
  have hq1 : q 1 = 1 - b₂ := by rw [hq]; rfl
  have hq2 : q 2 = t / (4 * ((1 - x) * (1 - b₂))) := by rw [hq]; rfl
  have hP : 1 / 4 ≤ (1 - x) * (1 - b₂) := by
    have h1 : 31 / 32 ≤ 1 - x := by linarith
    have h2 : 31 / 32 ≤ 1 - b₂ := by linarith
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
  have hD : 0 < 4 * ((1 - x) * (1 - b₂)) := by linarith
  have hbias : IsBias q := by
    intro i
    fin_cases i
    · change 0 ≤ q 0 ∧ q 0 ≤ 1
      rw [hq0]; constructor <;> linarith
    · change 0 ≤ q 1 ∧ q 1 ≤ 1
      rw [hq1]; constructor <;> linarith
    · change 0 ≤ q 2 ∧ q 2 ≤ 1
      rw [hq2]
      exact ⟨div_nonneg ht.1 hD.le, by rw [div_le_one hD]; linarith [ht.2]⟩
  refine ⟨outLaw d μ₀ q, outLaw_mem_finiteImageLaws hμ₀ hbias, ?_, ?_⟩
  · rw [outLaw_top, htop, hq0, hq1, hq2]
    exact inv_two_pow_mul_mul_div_four_mul d (by linarith : (0 : ℝ) < (1 - x) * (1 - b₂)).ne' t
  · have hv0 : recordPoint E n j l ξ t x (ramp j l t) (v 0) = x := by
      change x * ((n 0 : ℕ) : ℝ) = x
      simp [hn.1]
    have hp : recordPoint E n j l ξ t x (ramp j l t) (nm .pStar) = b₂ := by
      subst hb₂
      rfl
    rw [← hxdef, priceObj_outLaw hμ₀sum q hR h, hq0, hq1, hreading (v 0),
      hreading (nm .pStar), hv0, hp, hb₂, priceExp_eq_two_mul]
    apply le_of_eq
    ring

end PosetLaws.Undecidability.FourPortPrice
