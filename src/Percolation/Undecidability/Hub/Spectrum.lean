/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.Groups
public import Percolation.Undecidability.Hub.Register

/-!
# The register of four terminals, with errors that tend to zero

Let `V` be a set between the laws of hub networks with the finite set `T` of terminals and the
closure of these laws, and let `ι` choose four of the terminals. For real numbers `s` and `r` the
conditions `HubPasses ι s r μ` say that the four terminals are never joined to the others under the
law `μ`, and that the block probabilities and the covariance of the four terminals are those of
`1 / s` equal stars with arms of probability `r² s`, up to a relative error `r`.

`forall_exists_hubPasses_iff`: for `0 < s ≤ 1` there are such laws in `V` for arbitrarily small `r`
if and only if `s` is the reciprocal of a positive integer. The conditions are polynomial in `s`,
`r` and the masses, with integer coefficients.
-/

@[expose] public section

open BernoulliCube Filter Finset Topology
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*} [Finite T]

/-- The conditions of the register for the law `μ`, the four terminals `ι 0, …, ι 3`, the number `s`
and the scale `r`: the four terminals are never joined to the others, the block probabilities are
`r ^ (2 |B|) s ^ (|B| - 1)` up to `r ^ (2 |B| + 1)`, and the covariance of the pairs is
`8 r ^ 10 s ^ 3 (1 - s)` up to `r ^ 11`. -/
def HubPasses (ι : Fin 4 ↪ T) (s r : ℝ) (μ : Setoid T → ℝ) : Prop :=
  lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} = 0 ∧
    (∀ B : Finset (Fin 4), 2 ≤ #B →
      |blockProb μ (B.map ι) - r ^ (2 * #B) * s ^ (#B - 1)| ≤ r ^ (2 * #B + 1)) ∧
    |pairCov μ (ι 0) (ι 1) (ι 2) (ι 3) - 8 * r ^ 10 * s ^ 3 * (1 - s)| ≤ r ^ 11

/-- If the terminals `ι 0, …, ι 3` are never joined to the others under a limit `μ` of hub laws,
then the partition of these four terminals has a law that is a limit of hub laws. -/
theorem lawComap_mem_closure_hubLaws_of_eq_zero (ι : Fin 4 ↪ T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hubLaws T))
    (h0 : lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} = 0) :
    lawComap ι μ ∈ closure (hubLaws (Fin 4)) := by
  obtain ⟨ν, hν, h⟩ := exists_mem_closure_hubLaws_abs_lawProb_sub_le ι hμ
  rw [h0] at h
  have heq : lawComap ι μ = ν := funext fun σ => by
    rw [← lawProb_singleton (lawComap ι μ), ← lawProb_singleton ν,
      sub_eq_zero.1 (abs_nonpos_iff.1 (h {σ}))]
  exact heq ▸ hν

/-- The numbers of the register are those of the law of the four terminals. -/
theorem blockProb_lawComap (ι : Fin 4 ↪ T) (μ : Setoid T → ℝ) (B : Finset (Fin 4)) :
    blockProb (lawComap ι μ) B = blockProb μ (B.map ι) := by
  rw [blockProb_def, blockProb_def, lawProb_lawComap]
  congr 1
  ext π
  simp [Setoid.comap_rel]

/-- The covariance of the register is that of the law of the four terminals. -/
theorem pairCov_lawComap (ι : Fin 4 ↪ T) (μ : Setoid T → ℝ) (a b c d : Fin 4) :
    pairCov (lawComap ι μ) a b c d = pairCov μ (ι a) (ι b) (ι c) (ι d) := by
  simp only [pairCov_def, connProb_def, lawProb_lawComap]
  rfl

/-- **The spectrum of the register.** Let `V` lie between the laws of hub networks on the terminals
`T` and the closure of these laws, and let `0 < s ≤ 1`. Laws in `V` satisfy the conditions of the
register at `s` for arbitrarily small `r > 0` if and only if `s` is the reciprocal of a positive
integer. -/
theorem forall_exists_hubPasses_iff {V : Set (Setoid T → ℝ)} (h₁ : hubLaws T ⊆ V)
    (h₂ : V ⊆ closure (hubLaws T)) (ι : Fin 4 ↪ T) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ μ ∈ V, HubPasses ι s r μ) ↔
      ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  constructor
  · intro h
    obtain ⟨K, t₀, ht₀, hreg⟩ := exists_register_closure_hubLaws
    -- the distance of `1 / s` to the integers is at most a bound that tends to `0`
    have hlim : Tendsto (fun r : ℝ => K * √(r + r ^ 2) * s⁻¹ ^ 5) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hclosed : IsClosed (Set.range ((↑) : ℕ → ℝ)) :=
      Nat.isClosedEmbedding_coe_real.isClosed_range
    have hmem : s⁻¹ ∈ Set.range ((↑) : ℕ → ℝ) := by
      rw [← hclosed.closure_eq]
      refine Metric.mem_closure_iff.2 fun δ hδ => ?_
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((hlim.eventually_lt_const hδ).and (hsq.eventually_lt_const ht₀))
      obtain ⟨r, hr, hrε, μ, hμ, h0, hB, hC⟩ := h (min ε 1) (lt_min hε one_pos)
      obtain ⟨hδr, htr⟩ := hball (y := r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact hrε.trans_le (min_le_left _ _))
      obtain ⟨k, hk⟩ := hreg _ (lawComap_mem_closure_hubLaws_of_eq_zero ι (h₂ hμ) h0) (r ^ 2) s r
        (by positivity) htr hs (hs1.trans one_le_two) hr.le (hrε.trans_le (min_le_right _ _)).le
        (fun B hB' => by
          rw [blockProb_lawComap, ← pow_mul]
          exact (hB B hB').trans_eq (by ring))
        (by
          rw [pairCov_lawComap, ← pow_mul]
          exact hC.trans_eq (by ring))
      exact ⟨k, ⟨k, rfl⟩, hk.trans_lt hδr⟩
    obtain ⟨k, hk⟩ := hmem
    refine ⟨k, Nat.pos_of_ne_zero fun h0 => ?_, by rw [hk, inv_inv]⟩
    rw [h0, Nat.cast_zero] at hk
    exact (inv_pos.2 hs).ne hk
  · rintro ⟨k, hk, rfl⟩ ε hε
    obtain ⟨K, t₁, ht₁, hwit⟩ := exists_register_witness
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    -- a scale `r` below `ε` with `r ² < min t₁ 1` and `K r ≤ 1`
    obtain ⟨r, hr, hrε, hrt, hKr⟩ :
        ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ^ 2 < min t₁ 1 ∧ K * r ≤ 1 := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have hK : Tendsto (fun r : ℝ => K * r) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < min t₁ 1 ∧ K * r < 1 := nhdsWithin_le_nhds
        ((hsq.eventually_lt_const (lt_min ht₁ one_pos)).and (hK.eventually_lt_const one_pos))
      obtain ⟨r, ⟨hr₁, hr₂⟩, hr₃⟩ := (hev.and (Ioo_mem_nhdsGT hε)).exists
      exact ⟨r, hr₃.1, hr₃.2, hr₁, hr₂.le⟩
    obtain ⟨hB, hC⟩ := hwit k hk (r ^ 2) (by positivity) (hrt.trans_le (min_le_left _ _))
    set ν := starFamilyLaw fun (_ : Fin k) (_ : Fin 4) => r ^ 2 / (k : ℝ)
    have hν : ν ∈ hubLaws (Fin 4) := starFamilyLaw_mem_hubLaws _ fun _ _ =>
      ⟨by positivity, div_le_one_of_le₀ ((hrt.trans_le (min_le_right _ _)).le.trans
        (Nat.one_le_cast.2 hk)) hk0.le⟩
    have hread : lawComap ι (lawMap ι ν) = ν := lawComap_lawMap ι.injective ν
    refine ⟨r, hr, hrε, lawMap ι ν, h₁ (lawMap_mem_hubLaws ι hν), ?_, fun B hB' => ?_, ?_⟩
    · -- the other terminals are isolated
      rw [lawProb_lawMap, show ((fun σ : Setoid (Fin 4) => σ.map ι) ⁻¹'
        {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j}) = ∅ from ?_, lawProb_def,
        sum_eq_zero fun π _ => by simp]
      refine Set.eq_empty_of_forall_notMem fun σ ⟨i, hi, j, hj, hij⟩ => ?_
      have hle : σ.map ι ≤ Setoid.ker (· ∈ Set.range ι) := Setoid.eqvGen_le
        fun x y ⟨a, b, _, ha, hb⟩ => by simp [Setoid.ker_def, ← ha, ← hb]
      exact hj ((Setoid.ker_def.1 (hle hij)).mp hi)
    · rw [← blockProb_lawComap, hread, pow_mul, inv_eq_one_div]
      refine (hB B hB').trans ?_
      calc K * (r ^ 2) ^ (#B + 1) = K * r * r ^ (2 * #B + 1) := by ring
        _ ≤ r ^ (2 * #B + 1) := mul_le_of_le_one_left (by positivity) hKr
    · rw [← pairCov_lawComap, hread, show r ^ 10 = (r ^ 2) ^ 5 by ring, inv_eq_one_div]
      refine hC.trans ?_
      calc K * (r ^ 2) ^ 6 = K * r * r ^ 11 := by ring
        _ ≤ r ^ 11 := mul_le_of_le_one_left (by positivity) hKr

end Percolation
