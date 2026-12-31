/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.SignedPermReal
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Uniqueness

/-!
# Transport of the local amplitudes to every coordinate axis

Outline: `GUIDE.md` §12.14a. Agreement on overlaps gives a common pair of amplitudes.
Uniqueness on integer rays makes these functions invariant under transverse symmetries.
-/

@[expose] public section

open Finset Filter Metric Set Topology

namespace Percolation.Expansion

open Percolation.Lattice

/-- The transverse coordinate projection `u ↦ Fin.tail (u ∘ Equiv.swap 0 i)` as a continuous
linear map of operator norm at most `1`. -/
def tailSwapCLM {m : ℕ} (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Equiv.swap 0 i j.succ)

/-- The transverse coordinates in the chart with axis `i`. -/
theorem tailSwapCLM_apply {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ) (j : Fin m) :
    tailSwapCLM i u j = u (Equiv.swap 0 i j.succ) :=
  rfl

/-- Projection to the transverse coordinates is contractive. -/
theorem norm_tailSwapCLM_apply_le {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ) :
    ‖tailSwapCLM i u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j => norm_le_pi_norm u (Equiv.swap 0 i j.succ)

private theorem norm_tailSwapCLM_le_one {m : ℕ} (i : Fin (m + 1)) : ‖tailSwapCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using norm_tailSwapCLM_apply_le i u

/-- Changing the axial coordinate does not change the projection. -/
theorem tailSwapCLM_update {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ) (c : ℝ) :
    tailSwapCLM i (Function.update u i c) = tailSwapCLM i u := by
  ext j
  have hne : Equiv.swap (0 : Fin (m + 1)) i j.succ ≠ i := fun h => by
    have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact Fin.succ_ne_zero j this
  simp [tailSwapCLM_apply, hne]

/-- Glued axis-0 amplitude functions on `{u : Fin m → ℝ | ‖u‖ < 5 / 2}`, zero outside. -/
noncomputable def gluedB₀ {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀) (u : Fin m → ℝ) : ℝ :=
  if h : ‖u‖ < 5 / 2 then (patch u (by linarith)).b₀Loc u else 0

/-- Glued axis-0 subleading amplitude function on `{u : Fin m → ℝ | ‖u‖ < 5 / 2}`, zero outside. -/
noncomputable def gluedB₁ {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀) (u : Fin m → ℝ) : ℝ :=
  if h : ‖u‖ < 5 / 2 then (patch u (by linarith)).b₁Loc u else 0

/-- Inside the slope domain, read the leading coefficient from the patch at the given slope. -/
theorem gluedB₀_apply {m : ℕ} {p : unitInterval}
    (patch : ∀ s : Fin m → ℝ, ‖s‖ ≤ 3 → LocalPatch m p s) {u : Fin m → ℝ}
    (hu : ‖u‖ < 5 / 2) : gluedB₀ patch u = (patch u (hu.le.trans (by norm_num))).b₀Loc u :=
  dite_eq_left hu

/-- Inside the slope domain, read the order-one correction from the patch at that slope. -/
theorem gluedB₁_apply {m : ℕ} {p : unitInterval}
    (patch : ∀ s : Fin m → ℝ, ‖s‖ ≤ 3 → LocalPatch m p s) {u : Fin m → ℝ}
    (hu : ‖u‖ < 5 / 2) : gluedB₁ patch u = (patch u (hu.le.trans (by norm_num))).b₁Loc u :=
  dite_eq_left hu

/-- Near any point `s₀` with `‖s₀‖ < 5 / 2`, the glued rate and amplitudes agree with the local
patch at `s₀`. -/
theorem glued_axis0_eventuallyEq {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀)
    {s₀ : Fin m → ℝ} (hs₀ : ‖s₀‖ < 5 / 2) :
    let P := patch s₀ (by linarith)
    ((fun u => decayNorm p (Fin.cons 1 u)) =ᶠ[𝓝 s₀]
      fun u => ∑ i : Fin (m + 1), P.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) ∧
    (gluedB₀ patch =ᶠ[𝓝 s₀] P.b₀Loc) ∧
    (gluedB₁ patch =ᶠ[𝓝 s₀] P.b₁Loc) := by
  let P := patch s₀ (by linarith)
  have hmem : ∀ᶠ u in 𝓝 s₀, u ∈ ball s₀ P.r ∧ ‖u‖ < 5 / 2 :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds (mem_ball_self P.hr))).and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hs₀))
  have hb : ∀ᶠ u in 𝓝 s₀, gluedB₀ patch u = P.b₀Loc u ∧ gluedB₁ patch u = P.b₁Loc u := by
    filter_upwards [hmem] with u hu
    simp only [gluedB₀, gluedB₁, hu.2, ↓reduceDIte]
    exact (patch u (hu.2.le.trans (by norm_num))).b₀_b₁_eq_of_mem_inter P
      (mem_ball_self (patch u (hu.2.le.trans (by norm_num))).hr) hu.1
  exact ⟨hmem.mono fun _ hu => (P.rate_eq_decayNorm hu.1).symm,
    hb.mono fun _ h => h.1, hb.mono fun _ h => h.2⟩

/-- Global axis-0 logarithmic expansion on `{‖k / n‖ < 5 / 2}` for `n ≥ patchScale m p`. -/
private theorem glued_axis0_log_expansion {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀)
    {n : ℕ} (hn : patchScale m p ≤ (n : ℝ)) (k : Fin m → ℤ)
    (hk : ‖fun j : Fin m => (k j : ℝ) / n‖ < 5 / 2) :
    |Real.log (twoPoint p 0 (Fin.cons (n : ℤ) k)) +
      decayNorm p (fun i => (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ)) +
      ((m : ℝ) / 2) * Real.log n -
      gluedB₀ patch (fun j => (k j : ℝ) / n) -
      gluedB₁ patch (fun j => (k j : ℝ) / n) / n| ≤
      patchScale m p / (n : ℝ) ^ 2 := by
  set s' : Fin m → ℝ := fun j => (k j : ℝ) / n
  let P := patch s' (by linarith)
  have hn0 : (0 : ℝ) < n := (patchScale_pos m p).trans_le hn
  have hexp := P.log_expansion n hn k (mem_ball_self P.hr)
  have hrate := P.rate_eq_decayNorm (mem_ball_self P.hr)
  have hlin : ∑ i : Fin (m + 1), P.tLoc s' i * (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ) =
      decayNorm p (fun i => (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ)) := by
    have hvec : (fun i : Fin (m + 1) => (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ)) =
        (n : ℝ) • (Fin.cons (1 : ℝ) s' : Fin (m + 1) → ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [s', Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        field_simp [hn0.ne']
    have hsum : ∑ i : Fin (m + 1), P.tLoc s' i * (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ) =
        (n : ℝ) * ∑ i : Fin (m + 1), P.tLoc s' i * (Fin.cons (1 : ℝ) s' : Fin (m + 1) → ℝ) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [congrFun hvec i]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, hrate, hvec, map_smul_eq_mul, Real.norm_of_nonneg hn0.le]
  rw [hlin] at hexp
  simpa only [gluedB₀, gluedB₁, hk, ↓reduceDIte] using hexp

/-- Signed-permutation invariance of `gluedB₀` and `gluedB₁` on all of `ℝ^m`. -/
private theorem glued_axis0_signedPerm {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀)
    (τ : Equiv.Perm (Fin m)) (δ : Fin m → ℤˣ) (u : Fin m → ℝ) :
    gluedB₀ patch (signedPermLIE τ δ u) = gluedB₀ patch u ∧
    gluedB₁ patch (signedPermLIE τ δ u) = gluedB₁ patch u := by
  by_cases hu : ‖u‖ < 5 / 2
  · let U : Set (Fin m → ℝ) := {v | ‖v‖ < 5 / 2}
    have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
    have hb₀_cont : ContinuousOn (gluedB₀ patch) U := fun v hv => by
      have hv' : ‖v‖ < 5 / 2 := hv
      obtain ⟨_, h0, _⟩ := glued_axis0_eventuallyEq patch hv'
      have hc := ((patch v (by linarith)).b₀Loc_smooth.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (patch v (by linarith)).hr))).congr h0.symm
      exact hc.continuousWithinAt
    have hb₁_cont : ContinuousOn (gluedB₁ patch) U := fun v hv => by
      have hv' : ‖v‖ < 5 / 2 := hv
      obtain ⟨_, _, h1⟩ := glued_axis0_eventuallyEq patch hv'
      have hc := ((patch v (by linarith)).b₁Loc_smooth.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (patch v (by linarith)).hr))).congr h1.symm
      exact hc.continuousWithinAt
    have hmaps : MapsTo (signedPermLIE τ δ) U U := fun v hv => by
      change ‖signedPermLIE τ δ v‖ < 5 / 2
      rwa [(signedPermLIE τ δ).norm_map]
    have hrat : ∀ (n : ℕ), 1 ≤ n → ∀ k : Fin m → ℤ, (fun j => (k j : ℝ) / n) ∈ U →
        gluedB₀ patch (signedPermLIE τ δ (fun j => (k j : ℝ) / n)) =
          gluedB₀ patch (fun j => (k j : ℝ) / n) ∧
        gluedB₁ patch (signedPermLIE τ δ (fun j => (k j : ℝ) / n)) =
          gluedB₁ patch (fun j => (k j : ℝ) / n) := by
      intro n hn k hkn
      set q : Fin m → ℝ := fun j => (k j : ℝ) / n
      set k' : Fin m → ℤ := fun j => (δ j : ℤ) * k (τ.symm j)
      have hq' : (fun j : Fin m => (k' j : ℝ) / n) = signedPermLIE τ δ q := by
        ext j
        change (((δ j : ℤ) * k (τ.symm j) : ℤ) : ℝ) / n = ((δ j : ℤ) : ℝ) * ((k (τ.symm j) : ℝ) / n)
        push_cast
        ring
      let σext : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun j => (τ j).succ)
          invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
          left_inv := fun i => Fin.cases rfl (fun j => by simp) i
          right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
      let εext : Fin (m + 1) → ℤˣ := Fin.cases 1 δ
      have hev : ∀ᶠ N : ℕ in atTop,
          |(gluedB₀ patch (signedPermLIE τ δ q) - gluedB₀ patch q) +
            (gluedB₁ patch (signedPermLIE τ δ q) - gluedB₁ patch q) / ((N * n : ℕ) : ℝ)| ≤
            (2 * patchScale m p) / ((N * n : ℕ) : ℝ) ^ 2 := by
        filter_upwards [(tendsto_cast_mul_nat hn).eventually
          (eventually_ge_atTop (patchScale m p)), eventually_ge_atTop 1] with N hNscale hN1
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
        have hslope := nsmul_div_cast_mul (n := n) hN0 k
        have hslope' := (nsmul_div_cast_mul (n := n) hN0 k').trans hq'
        have hsite : (Fin.cons ((N * n : ℕ) : ℤ) (N • k') : Site (m + 1)) =
            Lattice.signedPerm σext εext (Fin.cons ((N * n : ℕ) : ℤ) (N • k)) := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [Lattice.signedPerm_apply, σext, εext]
          · simp only [Fin.cons_succ, nsmul_eq_mul, k', Lattice.signedPerm_apply, σext, εext]
            change (N : ℤ) * ((δ j : ℤ) * k (τ.symm j)) = (δ j : ℤ) * ((N : ℤ) * k (τ.symm j))
            ring
        have htwo : twoPoint p 0 (Fin.cons ((N * n : ℕ) : ℤ) (N • k')) =
            twoPoint p 0 (Fin.cons ((N * n : ℕ) : ℤ) (N • k)) := by
          rw [hsite]
          simpa using twoPoint_signedPerm p σext εext 0 (Fin.cons ((N * n : ℕ) : ℤ) (N • k))
        have hdec : decayNorm p (fun i =>
              (((Fin.cons ((N * n : ℕ) : ℤ) (N • k') : Site (m + 1)) i : ℤ) : ℝ)) =
            decayNorm p (fun i =>
              (((Fin.cons ((N * n : ℕ) : ℤ) (N • k) : Site (m + 1)) i : ℤ) : ℝ)) := by
          rw [hsite]
          simpa [Lattice.signedPerm_apply] using decayNorm_signedPerm p σext εext
            (fun i => (((Fin.cons ((N * n : ℕ) : ℤ) (N • k) : Site (m + 1)) i : ℤ) : ℝ))
        have h1 := glued_axis0_log_expansion patch hNscale (N • k) (by rw [hslope]; exact hkn)
        have h2 := glued_axis0_log_expansion patch hNscale (N • k')
          (by rw [hslope']; exact hmaps hkn)
        rw [hslope] at h1
        rw [hslope', htwo, hdec] at h2
        rw [two_mul]
        exact abs_coefficients_sub_le h2 h1
      obtain ⟨h0, h1⟩ := eq_of_eventually_div_sq hn hev
      exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩
    refine ⟨eq_of_continuousOn_of_rat hU
        (hb₀_cont.comp (signedPermLIE τ δ).continuous.continuousOn hmaps) hb₀_cont
        (fun n hn k hkn => (hrat n hn k hkn).1) hu,
      eq_of_continuousOn_of_rat hU
        (hb₁_cont.comp (signedPermLIE τ δ).continuous.continuousOn hmaps) hb₁_cont
        (fun n hn k hkn => (hrat n hn k hkn).2) hu⟩
  · have hu' : ¬‖signedPermLIE τ δ u‖ < 5 / 2 := by
      rwa [(signedPermLIE τ δ).norm_map]
    simp only [gluedB₀, gluedB₁, hu, hu', ↓reduceDIte, and_self]

/-- Derivative-bound transfer through `tailSwapCLM i` (which has operator norm at most `1`). -/
theorem iteratedFDeriv_tailSwap_le {m : ℕ} {f : (Fin m → ℝ) → ℝ} {E₁ E₂ : ℝ}
    (hf_sm : ContDiffOn ℝ 2 f {v : Fin m → ℝ | ‖v‖ < 5 / 2})
    (hf_bd : ∀ v : Fin m → ℝ, ‖v‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f v‖ ≤ E₁)
    (hE : E₁ ≤ E₂) (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ) (hu : ‖u‖ ≤ 2) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun w => f (tailSwapCLM i w)) u‖ ≤ E₂ := by
  let s : Set (Fin m → ℝ) := {v | ‖v‖ < 5 / 2}
  have hs_open : IsOpen s := isOpen_lt continuous_norm continuous_const
  have hpre_open : IsOpen (tailSwapCLM i ⁻¹' s) := hs_open.preimage (tailSwapCLM i).continuous
  have hLu_le : ‖tailSwapCLM i u‖ ≤ 2 := (norm_tailSwapCLM_apply_le i u).trans hu
  have hLu_mem : tailSwapCLM i u ∈ s := hLu_le.trans_lt (by norm_num)
  have hcomp : iteratedFDeriv ℝ k (f ∘ tailSwapCLM i) u =
      (iteratedFDeriv ℝ k f (tailSwapCLM i u)).compContinuousLinearMap
        fun _ => tailSwapCLM i := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre_open hLu_mem,
      ← iteratedFDerivWithin_of_isOpen k hs_open hLu_mem]
    exact (tailSwapCLM i).iteratedFDerivWithin_comp_right hf_sm hs_open.uniqueDiffOn
      hpre_open.uniqueDiffOn hLu_mem (by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k (f ∘ tailSwapCLM i) u‖ ≤ E₂
  rw [hcomp]
  have hle := (iteratedFDeriv ℝ k f (tailSwapCLM i u)).norm_compContinuousLinearMap_le
    (fun _ => tailSwapCLM i)
  have hprod : ∏ _j : Fin k, ‖tailSwapCLM i‖ ≤ 1 := by
    rw [prod_const, card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_tailSwapCLM_le_one i) k).trans_eq (one_pow k)
  calc ‖(iteratedFDeriv ℝ k f (tailSwapCLM i u)).compContinuousLinearMap
          fun _ => tailSwapCLM i‖
      ≤ ‖iteratedFDeriv ℝ k f (tailSwapCLM i u)‖ * ∏ _j : Fin k, ‖tailSwapCLM i‖ := hle
    _ ≤ ‖iteratedFDeriv ℝ k f (tailSwapCLM i u)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k f (tailSwapCLM i u)‖ := mul_one _
    _ ≤ E₁ := hf_bd (tailSwapCLM i u) hLu_le k hk
    _ ≤ E₂ := hE

/-- Evenness and permutation covariance of the glued multi-axis amplitudes. -/
theorem tailSwap_even_and_perm {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀) :
    let b₀ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i u => gluedB₀ patch (tailSwapCLM i u)
    let b₁ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i u => gluedB₁ patch (tailSwapCLM i u)
    (∀ (i j : Fin (m + 1)) (u : Fin (m + 1) → ℝ),
      b₀ i (Function.update u j (-u j)) = b₀ i u ∧
      b₁ i (Function.update u j (-u j)) = b₁ i u) ∧
    (∀ (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ),
      b₀ (σ i) (fun j => u (σ.symm j)) = b₀ i u ∧
      b₁ (σ i) (fun j => u (σ.symm j)) = b₁ i u) := by
  refine ⟨fun i j u => ?_, fun σ i u => ?_⟩
  · by_cases hji : j = i
    · subst hji
      simp only [tailSwapCLM_update, and_self]
    · set k := Equiv.swap (0 : Fin (m + 1)) i j
      have hk0 : k ≠ 0 := fun h => hji (by
        have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h
        simpa [k] using this)
      let k₀ : Fin m := Fin.pred k hk0
      let δ : Fin m → ℤˣ := fun l => if l = k₀ then -1 else 1
      have heq : tailSwapCLM i (Function.update u j (-u j)) =
          signedPermLIE (Equiv.refl _) δ (tailSwapCLM i u) := by
        ext l
        simp only [tailSwapCLM_apply]
        change Function.update u j (-u j) (Equiv.swap 0 i l.succ) =
          ((δ l : ℤ) : ℝ) * u (Equiv.swap 0 i l.succ)
        by_cases hl : l = k₀
        · subst hl
          have hswap : Equiv.swap (0 : Fin (m + 1)) i k₀.succ = j := by simp [k₀, k]
          rw [hswap]; simp [δ]
        · have hne : Equiv.swap (0 : Fin (m + 1)) i l.succ ≠ j := fun h => hl (by
            have h1 : l.succ = k := by
              have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h
              simpa [k] using this
            exact Fin.succ_injective _ (h1.trans (Fin.succ_pred k hk0).symm))
          simp [δ, hl, hne]
      simpa only [heq] using glued_axis0_signedPerm patch (Equiv.refl _) δ (tailSwapCLM i u)
  · let ρ₁ := Equiv.swap (0 : Fin (m + 1)) i
    let ρ₂ := Equiv.swap (0 : Fin (m + 1)) (σ i)
    let ψ : Equiv.Perm (Fin (m + 1)) := ρ₂.trans (σ.symm.trans ρ₁)
    have hψ0 : ψ 0 = 0 := by simp [ψ, ρ₁, ρ₂]
    have hψ0_symm : ψ.symm 0 = 0 := by
      have := congrArg ψ.symm hψ0
      simpa using this.symm
    let τ : Equiv.Perm (Fin m) :=
      { toFun := fun j => Fin.pred (ψ.symm j.succ) fun h =>
          Fin.succ_ne_zero j (by simpa [hψ0] using congrArg ψ h)
        invFun := fun j => Fin.pred (ψ j.succ) fun h =>
          Fin.succ_ne_zero j (by simpa [hψ0_symm] using congrArg ψ.symm h)
        left_inv := fun j => Fin.succ_injective _ (by
          simp only [Fin.succ_pred, Equiv.apply_symm_apply])
        right_inv := fun j => Fin.succ_injective _ (by
          simp only [Fin.succ_pred, Equiv.symm_apply_apply]) }
    have heq : tailSwapCLM (σ i) (fun j => u (σ.symm j)) =
        signedPermLIE τ 1 (tailSwapCLM i u) := by
      ext j
      change u (σ.symm (ρ₂ j.succ)) = ((1 : ℤ) : ℝ) * u (ρ₁ ((τ.symm j).succ))
      have hsucc : (τ.symm j).succ = ψ j.succ :=
        Fin.succ_pred (ψ j.succ) fun h =>
          Fin.succ_ne_zero j (by simpa [hψ0_symm] using congrArg ψ.symm h)
      rw [hsucc]
      simp [ψ, ρ₁]
    simpa only [heq] using glued_axis0_signedPerm patch τ 1 (tailSwapCLM i u)

/-- Transfer of the axis-0 logarithmic expansion to every coordinate axis `i : Fin (m + 1)`. -/
theorem glued_all_axes_log_expansion {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀)
    (hpatch_le : patchScale m p ≤ expansionScale (m + 1) p)
    (i : Fin (m + 1)) (n : ℕ) (hn : expansionScale (m + 1) p ≤ (n : ℝ))
    (y : Site (m + 1)) (hy : y i = 0) (hyn : supNorm y ≤ 2 * n) :
    |Real.log (twoPoint p 0 (n • step i + y)) +
      decayNorm p (fun j => (((n • step i + y) j : ℤ) : ℝ)) +
      (((m + 1 : ℕ) - 1 : ℝ) / 2) * Real.log n -
      gluedB₀ patch (tailSwapCLM i (fun j => (y j : ℝ) / n)) -
      gluedB₁ patch (tailSwapCLM i (fun j => (y j : ℝ) / n)) / n| ≤
      expansionScale (m + 1) p / (n : ℝ) ^ 2 := by
  have hn_patch : patchScale m p ≤ (n : ℝ) := hpatch_le.trans hn
  have hn0 : (0 : ℝ) < n := (patchScale_pos m p).trans_le hn_patch
  let k : Fin m → ℤ := fun j => y (Equiv.swap 0 i j.succ)
  have hslope_le : ‖fun j : Fin m => (k j : ℝ) / n‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    have h1 : |(k j : ℝ)| ≤ (supNorm y : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.2 (natAbs_le_supNorm y (Equiv.swap 0 i j.succ))
    have h2 : (supNorm y : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hyn
    exact h1.trans h2
  have hsite : n • step i + y =
      Lattice.signedPerm (Equiv.swap 0 i) 1 (Fin.cons (n : ℤ) k) := by
    ext j
    rw [Lattice.signedPerm_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [Pi.one_apply, Units.val_one, one_mul, Equiv.symm_swap]
    by_cases hj : j = i
    · subst hj; simp [hy]
    · have hne0 : Equiv.swap (0 : Fin (m + 1)) i j ≠ 0 := fun h => hj (by
        have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h
        simpa using this)
      set l : Fin m := Fin.pred (Equiv.swap 0 i j) hne0
      have hl : l.succ = Equiv.swap 0 i j := Fin.succ_pred _ _
      rw [← hl, Fin.cons_succ, step_of_ne hj, mul_zero, zero_add]
      simp [k, hl]
  have htwo : twoPoint p 0 (n • step i + y) = twoPoint p 0 (Fin.cons (n : ℤ) k) := by
    rw [hsite]
    simpa using twoPoint_signedPerm p (Equiv.swap 0 i) 1 0 (Fin.cons (n : ℤ) k)
  have hdec : decayNorm p (fun j => (((n • step i + y) j : ℤ) : ℝ)) =
      decayNorm p (fun j => (((Fin.cons (n : ℤ) k : Site (m + 1)) j : ℤ) : ℝ)) := by
    rw [hsite]
    simpa [Lattice.signedPerm_apply] using decayNorm_signedPerm p (Equiv.swap 0 i) 1
      (fun j => (((Fin.cons (n : ℤ) k : Site (m + 1)) j : ℤ) : ℝ))
  have htail : tailSwapCLM i (fun j => (y j : ℝ) / n) = fun j => (k j : ℝ) / n := rfl
  have hexp := glued_axis0_log_expansion patch hn_patch k (hslope_le.trans_lt (by norm_num))
  have hdim : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by push_cast; ring
  rw [htwo, hdec, hdim, htail]
  exact hexp.trans (div_le_div_of_nonneg_right hpatch_le (sq_nonneg _))

end Percolation.Expansion
