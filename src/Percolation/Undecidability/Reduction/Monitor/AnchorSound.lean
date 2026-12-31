/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Reduction.Monitor.Polynomial
public import Percolation.Undecidability.Reduction.Monitor.Entropy
public import Percolation.ThreePoint.ClosureGap.EdgePair

/-!
# Quantitative control of the wired monitors

Thinning retains the fan ratio, and a coupling bounds the change in every old mass.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

namespace Monitor

/-- Joining `X` with an independent law `Y` moves the trace at `π` by at most the mass `1 - Y ⊥`
of the nontrivial partitions of `Y`. -/
private theorem abs_lawComap_lawJoin_sub {T T' : Type*} [Finite T] (f : T' → T)
    {X Y : Setoid T → ℝ} (hX : ∀ σ, 0 ≤ X σ) (hXs : ∑ σ, X σ = 1)
    (hY : ∀ τ, 0 ≤ Y τ) (hYs : ∑ τ, Y τ = 1) (π : Setoid T') :
    |lawComap f (lawJoin X Y) π - lawComap f X π| ≤ 1 - Y ⊥ := by
  classical
  set J : Setoid T → ℝ := fun s => if s.comap f = π then 1 else 0 with hJdef
  have hJ : ∀ μ : Setoid T → ℝ, lawComap f μ π = ∑ s, μ s * J s := fun μ => by
    rw [lawComap_apply]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s.comap f = π <;> simp [hJdef, h]
  have hA : lawComap f X π = ∑ σ, ∑ τ, X σ * Y τ * J σ := by
    rw [hJ X]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : ∑ τ, X σ * Y τ * J σ = X σ * J σ * ∑ τ, Y τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [h1, hYs, mul_one]
  have hB : lawComap f (lawJoin X Y) π = ∑ σ, ∑ τ, X σ * Y τ * J (σ ⊔ τ) := by
    rw [hJ (lawJoin X Y), sum_lawJoin_mul]
  have hbound : ∀ σ τ, |X σ * Y τ * J (σ ⊔ τ) - X σ * Y τ * J σ| ≤
      X σ * Y τ * (if τ = ⊥ then 0 else 1) := by
    intro σ τ
    by_cases hτ : τ = ⊥
    · subst hτ
      simp
    · have hJ01 : |J (σ ⊔ τ) - J σ| ≤ 1 := by
        simp only [hJdef]
        split_ifs <;> norm_num
      have hXY : 0 ≤ X σ * Y τ := mul_nonneg (hX σ) (hY τ)
      rw [← mul_sub, abs_mul, abs_of_nonneg hXY, ite_eq_right hτ]
      exact mul_le_mul_of_nonneg_left hJ01 hXY
  rw [hB, hA, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  calc |∑ σ, ∑ τ, (X σ * Y τ * J (σ ⊔ τ) - X σ * Y τ * J σ)|
      ≤ ∑ σ, ∑ τ, |X σ * Y τ * J (σ ⊔ τ) - X σ * Y τ * J σ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ σ, ∑ τ, X σ * Y τ * (if τ = ⊥ then 0 else 1) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hbound σ τ
    _ = (∑ σ, X σ) * ∑ τ, Y τ * (if τ = ⊥ then 0 else 1) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    _ = 1 - Y ⊥ := by
        rw [hXs, one_mul]
        have h2 : ∀ τ, Y τ * (if τ = ⊥ then (0 : ℝ) else 1) =
            Y τ - if τ = ⊥ then Y τ else 0 := fun τ => by
          split_ifs <;> ring
        simp only [h2, Finset.sum_sub_distrib, hYs]
        simp

/-- The finest partition relates exactly equal points. -/
private theorem bot_rel {T : Type*} (x y : T) : (⊥ : Setoid T) x y ↔ x = y := by
  rw [← Setoid.block_empty, Setoid.block_rel]
  simp

/-- The mass of `⊥` is preserved by an injective image. -/
private theorem lawMap_bot {T T' : Type*} [Finite T] {f : T → T'}
    (hf : Function.Injective f) (μ : Setoid T → ℝ) : lawMap f μ ⊥ = μ ⊥ := by
  rw [lawMap_apply, Finset.sum_eq_single (⊥ : Setoid T)]
  · simp
  · intro σ _ hσ
    have hne : σ.map f ≠ ⊥ := by
      intro h
      apply hσ
      refine Setoid.ext fun a b => ?_
      have hab := Setoid.map_rel_map_iff σ hf (a := a) (b := b)
      rw [h, bot_rel, hf.eq_iff] at hab
      rw [bot_rel]
      exact hab.symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Thinning the terminals `1` and `2`: the masses of `⊤`, `alone 0`, `alone 1`, `alone 2`. -/
private theorem thin_top {ν : Setoid (Fin 3) → ℝ} (q : ℝ) :
    lawThin 1 q (lawThin 2 q ν) ⊤ = q * (q * ν ⊤) := by
  rw [lawThin_apply_top 1, lawThin_apply_top 2]

private theorem thin_alone_zero {ν : Setoid (Fin 3) → ℝ} (q : ℝ) :
    lawThin 1 q (lawThin 2 q ν) (alone 0) = q * (q * ν (alone 0)) := by
  rw [lawThin_fin_three_alone (by decide : (1 : Fin 3) ≠ 0),
    lawThin_fin_three_alone (by decide : (2 : Fin 3) ≠ 0)]

private theorem thin_alone_one {ν : Setoid (Fin 3) → ℝ} (q : ℝ) :
    lawThin 1 q (lawThin 2 q ν) (alone 1) = q * ν (alone 1) + (1 - q) * (q * ν ⊤) := by
  rw [lawThin_apply_alone_self, lawThin_fin_three_alone (by decide : (2 : Fin 3) ≠ 1),
    lawThin_apply_top]

private theorem thin_bot {ν : Setoid (Fin 3) → ℝ} (q : ℝ) :
    lawThin 1 q (lawThin 2 q ν) ⊥ = (ν ⊥ + (1 - q) * (ν (alone 0) + ν (alone 1))) +
      (1 - q) * (q * ν (alone 0) + (ν (alone 2) + (1 - q) * ν ⊤)) := by
  rw [lawThin_fin_three_bot (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 2),
    lawThin_fin_three_bot (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1),
    lawThin_fin_three_alone (by decide : (2 : Fin 3) ≠ 0), lawThin_apply_alone_self]

/-- The thinned law has mass at least `1 - 2 q` at `⊥`, and the mass of the partitions in which
`0` and `2` or `1` and `2` are joined is at most `q`. -/
private theorem thin_bounds {ν : Setoid (Fin 3) → ℝ} (hν : ∀ π, 0 ≤ ν π)
    (hνs : ∑ π, ν π = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    1 - 2 * q ≤ lawThin 1 q (lawThin 2 q ν) ⊥ ∧
      lawThin 1 q (lawThin 2 q ν) ⊤ + lawThin 1 q (lawThin 2 q ν) (alone 0) +
        lawThin 1 q (lawThin 2 q ν) (alone 1) ≤ q := by
  have hs := sum_setoid_fin_three ν
  rw [Fin.sum_univ_three, hνs] at hs
  have hB := hν ⊥
  have hT := hν ⊤
  have h0 := hν (alone 0)
  have h1 := hν (alone 1)
  have h2 := hν (alone 2)
  have hq1' : 0 ≤ 1 - q := by linarith
  rw [thin_bot, thin_top, thin_alone_zero, thin_alone_one]
  constructor
  · nlinarith [mul_nonneg hq0 hB, mul_nonneg hq0 hT, mul_nonneg hq0 h0, mul_nonneg hq0 h1,
      mul_nonneg hq0 h2, mul_nonneg (mul_nonneg hq0 hq1') hB, mul_nonneg (mul_nonneg hq0 hq1') hT,
      mul_nonneg (mul_nonneg hq0 hq1') h0, mul_nonneg (mul_nonneg hq0 hq1') h1,
      mul_nonneg (mul_nonneg hq0 hq1') h2, mul_nonneg hq1' hB, mul_nonneg hq1' hT,
      mul_nonneg hq1' h0, mul_nonneg hq1' h1, mul_nonneg hq1' h2, mul_nonneg hq1' hq1',
      mul_nonneg (mul_nonneg hq1' hq1') hT, mul_nonneg (mul_nonneg hq0 hq0) hB]
  · nlinarith [mul_nonneg hq0 (add_nonneg (add_nonneg hB h2) (mul_nonneg hq1' h0))]

/-- For root bonds of biases `p`
and `t`: the mass of `alone 0` is `(1 - t)(1 - p)` times that of the fan, and the root covariance
is at least `(1 - t)(1 - p)` times the root covariance of the fan. -/
theorem monitor_values {μx : Setoid (Fin 3) → ℝ} (hn : ∀ π, 0 ≤ μx π)
    (hs : ∑ π, μx π = 1) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lawJoin (lawJoin μx (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p))
        (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t) (alone 0) =
        (1 - t) * ((1 - p) * μx (alone 0)) ∧
      (1 - t) * ((1 - p) * rootCov μx 0 1 2) ≤
        rootCov (lawJoin (lawJoin μx (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p))
          (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t)) 0 1 2 := by
  have hH1n : ∀ π, 0 ≤ hyperedgeLaw ({0, 1} : Finset (Fin 3)) p π :=
    hyperedgeLaw_nonneg _ ⟨hp0, hp1⟩
  have hμ'n : ∀ π, 0 ≤ lawJoin μx (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p) π :=
    lawJoin_nonneg hn hH1n
  have hμ's : ∑ π, lawJoin μx (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p) π = 1 := by
    rw [sum_lawJoin, hs, sum_hyperedgeLaw, one_mul]
  obtain ⟨h1a, h1b⟩ := lawJoin_rootBond_rootCov hs (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide) p
  obtain ⟨h2a, h2b⟩ := lawJoin_rootBond_rootCov hμ's (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide) t
  have hsymm (ν : Setoid (Fin 3) → ℝ) : rootCov ν 0 2 1 = rootCov ν 0 1 2 := by
    rw [rootCov_fin_three _ (by decide) (by decide) (by decide),
      rootCov_fin_three _ (by decide) (by decide) (by decide), mul_comm]
  rw [hsymm, hsymm] at h2b
  refine ⟨by rw [h2a, h1a], ?_⟩
  rw [h2b, h1b]
  refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ ?_) (sub_nonneg.2 ht1)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg hp0 (hn _)) (sub_nonneg.2 (lawProb_le_one hn hs _)))) (sub_nonneg.2 hp1)
  · exact mul_nonneg (mul_nonneg ht0 (hμ'n _)) (sub_nonneg.2 (lawProb_le_one hμ'n hμ's _))

/-- **Coupling bound for the glued law.** Gluing the fans `μ1`, `μ2` to the base law `μ₀` along
`Fin.castSucc`, every coordinate of the trace on `Fin n` moves by at most `4 q`, provided that the
fans have mass at least `1 - 2 q` at `⊥`. -/
theorem glue_close {n : ℕ} {μ₀ : Setoid (Fin n) → ℝ} (hμ0n : ∀ π, 0 ≤ μ₀ π)
    (hμ0s : ∑ π, μ₀ π = 1) {μ1 μ2 : Setoid (Fin 3) → ℝ} (hμ1n : ∀ π, 0 ≤ μ1 π)
    (hμ1s : ∑ π, μ1 π = 1) (hμ2n : ∀ π, 0 ≤ μ2 π) (hμ2s : ∑ π, μ2 π = 1)
    {m1 m2 : Fin 3 → Fin (n + 1)} (hm1 : Function.Injective m1) (hm2 : Function.Injective m2)
    {q : ℝ} (h1 : 1 - 2 * q ≤ μ1 ⊥) (h2 : 1 - 2 * q ≤ μ2 ⊥) (π : Setoid (Fin n)) :
    |lawComap Fin.castSucc (lawJoin (lawJoin (lawMap Fin.castSucc μ₀) (lawMap m1 μ1))
        (lawMap m2 μ2)) π - μ₀ π| ≤ 4 * q := by
  have hAn : ∀ σ, 0 ≤ lawMap Fin.castSucc μ₀ σ := lawMap_nonneg _ hμ0n
  have hBn : ∀ σ, 0 ≤ lawMap m1 μ1 σ := lawMap_nonneg _ hμ1n
  have hCn : ∀ σ, 0 ≤ lawMap m2 μ2 σ := lawMap_nonneg _ hμ2n
  have hAs : ∑ σ, lawMap Fin.castSucc μ₀ σ = 1 := by rw [sum_lawMap, hμ0s]
  have hBs : ∑ σ, lawMap m1 μ1 σ = 1 := by rw [sum_lawMap, hμ1s]
  have hCs : ∑ σ, lawMap m2 μ2 σ = 1 := by rw [sum_lawMap, hμ2s]
  have hWn := lawJoin_nonneg hAn hBn
  have hWs : ∑ σ, lawJoin (lawMap Fin.castSucc μ₀) (lawMap m1 μ1) σ = 1 := by
    rw [sum_lawJoin, hAs, hBs, one_mul]
  have hstep1 := abs_lawComap_lawJoin_sub Fin.castSucc hWn hWs hCn hCs π
  have hstep2 := abs_lawComap_lawJoin_sub Fin.castSucc hAn hAs hBn hBs π
  have hCb : lawMap m2 μ2 ⊥ = μ2 ⊥ := lawMap_bot hm2 μ2
  have hBb : lawMap m1 μ1 ⊥ = μ1 ⊥ := lawMap_bot hm1 μ1
  have hAμ : lawComap Fin.castSucc (lawMap Fin.castSucc μ₀) = μ₀ :=
    lawComap_lawMap (Fin.castSucc_injective n) μ₀
  rw [hCb] at hstep1
  rw [hBb, hAμ] at hstep2
  exact (abs_sub_le _ _ _).trans ((add_le_add hstep1 hstep2).trans (by linarith only [h1, h2]))

/-- Injectivity of the three terminals `a, x, last`. -/
theorem inj3 {n : ℕ} {a x : Fin n} (hax : a ≠ x) :
    Function.Injective (![a.castSucc, x.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) := by
  have h1 : a.castSucc ≠ x.castSucc := fun h => hax (Fin.castSucc_injective _ h)
  have h2 : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
  have h3 : x.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last x).ne
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- **Final inequality.** With the fan ratios of the proof, the two monitor values satisfy
`E > 0` for the anchor polynomial. -/
theorem final_ineq {P' P0 s d1 c1 d2 c2 B A1 A1' ρ C1 D1 C2 D2 Z : ℝ}
    (hs : 0 < s) (hP0 : 0 < P0) (hP' : P0 / 2 ≤ P') (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hB : 0 < B) (hA1' : 0 < A1') (hA1lo : A1' ≤ A1) (hA1 : 0 < A1)
    (hD1 : D1 = A1 * d1) (hC1 : A1 * c1 ≤ C1) (hc1 : (4 * s / P0) * d1 < c1)
    (hD2 : D2 = B * d2) (hC2 : B * c2 ≤ C2) (hρ : ρ * d2 < c2)
    (hρA : ρ * (A1' * d1) = 2 * (1 + 1 / B)) (hZ : Z ≤ d2) :
    0 < (P' * C1 + (-s) * D1) * C2 + (-s) * D2 + (-s) * Z := by
  have hD1nn : 0 ≤ D1 := by rw [hD1]; exact (mul_pos hA1 hd1).le
  have hD2nn : 0 ≤ D2 := by rw [hD2]; exact (mul_pos hB hd2).le
  have hA1d1 : 0 < A1' * d1 := mul_pos hA1' hd1
  have hρpos : 0 < ρ := by
    have h1 : 0 < 2 * (1 + 1 / B) := by
      have := one_div_pos.2 hB
      linarith
    nlinarith
  have hP0ne : P0 ≠ 0 := hP0.ne'
  have hX1 : (4 * s / P0) * D1 < C1 := by
    calc (4 * s / P0) * D1 = A1 * ((4 * s / P0) * d1) := by rw [hD1]; ring
      _ < A1 * c1 := mul_lt_mul_of_pos_left hc1 hA1
      _ ≤ C1 := hC1
  have hC1nn : 0 ≤ C1 :=
    le_trans (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs.le) hP0.le) hD1nn) hX1.le
  have hX2 : s * D1 < P' * C1 - s * D1 := by
    have h1 : P0 / 2 * C1 ≤ P' * C1 := mul_le_mul_of_nonneg_right hP' hC1nn
    have h2 : P0 / 2 * ((4 * s / P0) * D1) < P0 / 2 * C1 :=
      mul_lt_mul_of_pos_left hX1 (half_pos hP0)
    have h3 : P0 / 2 * ((4 * s / P0) * D1) = 2 * (s * D1) := by
      field_simp
      ring
    linarith
  have hC2gt : ρ * D2 < C2 := by
    calc ρ * D2 = B * (ρ * d2) := by rw [hD2]; ring
      _ < B * c2 := mul_lt_mul_of_pos_left hρ hB
      _ ≤ C2 := hC2
  have hK3 : (s * D1) * (ρ * D2) < (P' * C1 - s * D1) * C2 :=
    mul_lt_mul'' hX2 hC2gt (mul_nonneg hs.le hD1nn) (mul_nonneg hρpos.le hD2nn)
  have hK4 : s * (A1' * d1) * (ρ * D2) ≤ (s * D1) * (ρ * D2) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hρpos.le hD2nn)
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [hD1]
    exact mul_le_mul_of_nonneg_right hA1lo hd1.le
  have hK6 : 1 / B * D2 = d2 := by
    rw [hD2]
    field_simp
  have hK5 : s * (A1' * d1) * (ρ * D2) = 2 * (s * D2) + 2 * (s * d2) := by
    calc s * (A1' * d1) * (ρ * D2) = s * (ρ * (A1' * d1)) * D2 := by ring
      _ = s * (2 * (1 + 1 / B)) * D2 := by rw [hρA]
      _ = 2 * (s * D2) + 2 * (s * (1 / B * D2)) := by ring
      _ = 2 * (s * D2) + 2 * (s * d2) := by rw [hK6]
  have hsZ : s * Z ≤ s * d2 := mul_le_mul_of_nonneg_left hZ hs.le
  rw [show (P' * C1 + (-s) * D1) * C2 + (-s) * D2 + (-s) * Z =
    (P' * C1 - s * D1) * C2 - s * D2 - s * Z by ring]
  linarith [hK3, hK4, hK5, hsZ, mul_nonneg hs.le hD2nn, mul_pos hs hd2]


/-- A fan with prescribed ratio and small probability of disturbing the old law. -/
theorem exists_thin_fan (C : ℝ) {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1 / 2) :
    ∃ μ ∈ bondLaws (Fin 3), 0 < μ (alone 0) ∧ C * μ (alone 0) < rootCov μ 0 1 2 ∧
      1 - 2 * q ≤ μ ⊥ ∧ μ ⊤ + μ (alone 0) + μ (alone 1) ≤ q := by
  obtain ⟨ν, hν, hd, hc⟩ := exists_bondLaw_fan_ratio_gt C
  have h := bondClosure_subset_simplex (subset_closure hν)
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.le, h1.trans (by norm_num)⟩
  refine ⟨_, lawThin_mem_bondLaws 1 hq' (lawThin_mem_bondLaws 2 hq' hν), ?_, ?_,
    thin_bounds h.1 h.2 hq.le h1⟩
  · rw [thin_alone_zero]; exact mul_pos hq (mul_pos hq hd)
  · rw [thin_alone_zero, rootCov_lawThin_one, rootCov_lawThin_two]
    linarith only [mul_lt_mul_of_pos_left hc (mul_pos hq hq)]

end Monitor

end Percolation
