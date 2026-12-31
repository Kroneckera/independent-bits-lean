/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Network.EdgeInduction
public import Percolation.PathComparison.ColouredRepulsion

/-!
# From repulsion to a power bound for free clusters

For rank at most `k`, put `q = 2 ^ k - 1` and let `w` be the free-class weight.
The key inequality is `E[w ; S ≁ T] ^ q ≤ P(S ≁ T) * E[w] ^ q`. At each induction step
an open hyperedge adds at most `k - 1` vertices to the root set. Repulsion supplies the
slope inequality in `pow_mix_le`, so the normalized moment is convex in the mixing parameter.

At rank two this is Proposition 1 of Feng (arXiv:2612.24674). See `GUIDE.md` §5.6.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### Free-class weight bound for adding a set of red points -/

/-- Adding a finite set `Y` of red points reduces the free-class weight by a factor of at most
`2 ^ #Y`. -/
theorem _root_.Setoid.freeWeight_le_two_pow_mul {α : Type*} [DecidableEq α] {r : Setoid α}
    {S A Y : Finset α} :
    r.freeWeight S A ≤ 2 ^ #Y * r.freeWeight S (A ∪ Y) := by
  induction Y using Finset.induction_on with
  | empty => simp only [card_empty, pow_zero, one_mul, union_empty, le_rfl]
  | insert x Y hx ih =>
      calc r.freeWeight S A
          ≤ 2 ^ #Y * r.freeWeight S (A ∪ Y) := ih
        _ ≤ 2 ^ #Y * (2 * r.freeWeight S (insert x (A ∪ Y))) :=
            mul_le_mul_of_nonneg_left Setoid.freeWeight_le_two_mul (by positivity)
        _ = 2 ^ #(insert x Y) * r.freeWeight S (A ∪ insert x Y) := by
            rw [card_insert_of_notMem hx, pow_succ, union_insert, mul_assoc]

/-! ### The algebraic step -/

/-- **Mixing two power bounds** with exponent `q = 2 ^ k - 1` (`k ≥ 2`). Let
`M₀ ^ q ≤ P₀ * Z₀ ^ q` and `M₁ ^ q ≤ P₁ * Z₁ ^ q` with `0 < Z₁ ≤ Z₀`. If
`2 ^ (k - 1) * M₀ * (Z₀ - Z₁) ≤ (2 ^ (k - 1) - 1) * (M₀ - M₁) * Z₀`, the same bound holds for
the convex combinations of `M`, `P` and `Z` with the weights `1 - x` and `x`. -/
theorem pow_mix_le {k : ℕ} (hk : 2 ≤ k) {x M₀ M₁ Z₀ Z₁ P₀ P₁ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₀)
    (h : 2 ^ (k - 1) * M₀ * (Z₀ - Z₁) ≤ (2 ^ (k - 1) - 1) * (M₀ - M₁) * Z₀)
    (h₀ : M₀ ^ (2 ^ k - 1) ≤ P₀ * Z₀ ^ (2 ^ k - 1))
    (h₁ : M₁ ^ (2 ^ k - 1) ≤ P₁ * Z₁ ^ (2 ^ k - 1)) :
    ((1 - x) * M₀ + x * M₁) ^ (2 ^ k - 1) ≤
      ((1 - x) * P₀ + x * P₁) * ((1 - x) * Z₀ + x * Z₁) ^ (2 ^ k - 1) := by
  let q : ℕ := 2 ^ k - 1
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hq3 : 3 ≤ q := by omega
  have hZ₀ : 0 < Z₀ := hZ₁.trans_le hZ
  have hK2 : (2 : ℝ) ≤ 2 ^ (k - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ one_le_two (by omega)
  have hK1_pos : (0 : ℝ) < 2 ^ (k - 1) - 1 := sub_pos.2 (one_lt_two.trans_le hK2)
  have h2K : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq_cast : (q : ℝ) = 2 * 2 ^ (k - 1) - 1 := by
    dsimp only [q]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_pow, Nat.cast_two, Nat.cast_one, h2K]
  let u : ℝ := M₀ - M₁
  let β : ℝ := Z₀ - Z₁
  let D : ℝ := u * Z₀ - β * M₀
  have hβ : 0 ≤ β := sub_nonneg.2 hZ
  have hD : 0 ≤ D := by
    refine nonneg_of_mul_nonneg_right ?_ hK1_pos
    have hMβ : 0 ≤ M₀ * β := mul_nonneg hM₀ hβ
    dsimp only [D, u, β] at hMβ ⊢
    linear_combination h + hMβ
  have hu : 0 ≤ u := by
    have hKMβ : 0 ≤ (2 : ℝ) ^ (k - 1) * M₀ * β := by positivity
    have h1 : 0 ≤ (2 ^ (k - 1) - 1) * u * Z₀ := hKMβ.trans h
    have h2 : 0 ≤ ((2 ^ (k - 1) - 1) * Z₀) * u := by linear_combination h1
    exact nonneg_of_mul_nonneg_right h2 (mul_pos hK1_pos hZ₀)
  let M : ℝ → ℝ := fun t => (1 - t) * M₀ + t * M₁
  let Z : ℝ → ℝ := fun t => (1 - t) * Z₀ + t * Z₁
  let f : ℝ → ℝ := fun t => (M t / Z t) ^ q
  let f' : ℝ → ℝ := fun t => -(q : ℝ) * D * (M t ^ (q - 1) / Z t ^ (q + 1))
  let f'' : ℝ → ℝ := fun t =>
    (q : ℝ) * D * (M t ^ (q - 2) / Z t ^ (q + 2)) *
      (((q : ℝ) - 1) * u * Z t - ((q : ℝ) + 1) * β * M t)
  have hM_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ M t := fun t ht =>
    add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hM₀) (mul_nonneg ht.1 hM₁)
  have hZ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z t := fun t ht => by
    have h1 : Z₁ ≤ Z t := by
      calc Z₁ = (1 - t) * Z₁ + t * Z₁ := by ring
        _ ≤ (1 - t) * Z₀ + t * Z₁ := by gcongr; exact sub_nonneg.2 ht.2
    exact hZ₁.trans_le h1
  have hM_deriv : ∀ t, HasDerivAt M (-u) t := fun t => by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const M₀).add
      ((hasDerivAt_id t).mul_const M₁)
    exact hd.congr_deriv (by dsimp only [u]; ring)
  have hZ_deriv : ∀ t, HasDerivAt Z (-β) t := fun t => by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const Z₀).add
      ((hasDerivAt_id t).mul_const Z₁)
    exact hd.congr_deriv (by dsimp only [β]; ring)
  have hf_deriv : ∀ t, Z t ≠ 0 → HasDerivAt f (f' t) t := fun t hZt => by
    have hd := ((hM_deriv t).fun_div (hZ_deriv t) hZt).pow q
    refine hd.congr_deriv ?_
    have hnum : (-u) * Z t - M t * (-β) = -D := by dsimp only [M, Z, D, u, β]; ring
    have hZpow : Z t ^ (q + 1) = Z t ^ (q - 1) * Z t ^ 2 := by
      rw [← pow_add, show q - 1 + 2 = q + 1 by omega]
    dsimp only [f']
    rw [hnum, div_pow, hZpow]
    have hZpow' : Z t ^ (q - 1) ≠ 0 := pow_ne_zero _ hZt
    field_simp
  have hf'_deriv : ∀ t, Z t ≠ 0 → HasDerivAt f' (f'' t) t := fun t hZt => by
    have h1 := (hM_deriv t).pow (q - 1)
    have h2 := (hZ_deriv t).pow (q + 1)
    have hd := (h1.fun_div h2 (pow_ne_zero (q + 1) hZt)).const_mul (-(q : ℝ) * D)
    refine hd.congr_deriv ?_
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq1'_cast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    have hMpow : M t ^ (q - 1) = M t ^ (q - 2) * M t := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    have hZpow1 : Z t ^ (q + 1) = Z t ^ q * Z t := pow_succ (Z t) q
    have hZpow2 : Z t ^ (q + 2) = Z t ^ q * Z t ^ 2 := by rw [← pow_add]
    have hZq_ne : Z t ^ q ≠ 0 := pow_ne_zero q hZt
    simp only [f'', Pi.pow_apply]
    rw [show q - 1 - 1 = q - 2 by omega, show q + 1 - 1 = q by omega, hq1_cast, hq1'_cast,
      hMpow, hZpow1, hZpow2]
    field_simp
    ring
  have hf''_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f'' t := fun t ht => by
    have hlin : ((q : ℝ) - 1) * u * Z t - ((q : ℝ) + 1) * β * M t =
        2 * ((2 ^ (k - 1) - 1) * u * Z₀ - 2 ^ (k - 1) * M₀ * β) + 2 * t * u * β := by
      rw [hq_cast]
      dsimp only [M, Z, u, β]
      ring
    have hfac : 0 ≤ ((q : ℝ) - 1) * u * Z t - ((q : ℝ) + 1) * β * M t := by
      rw [hlin]
      exact add_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 h))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) hu) hβ)
    have hMt := hM_nonneg t ht
    have hZt := hZ_pos t ht
    dsimp only [f'']
    positivity
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht => (hf_deriv t (hZ_pos t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht => (hf_deriv t (hZ_pos t (interior_subset ht)).ne').hasDerivWithinAt)
      (fun t ht => (hf'_deriv t (hZ_pos t (interior_subset ht)).ne').hasDerivWithinAt)
      (fun t ht => hf''_nonneg t (interior_subset ht))
  have hfx : f x ≤ (1 - x) * f 0 + x * f 1 := by
    have hc := hconv.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hx1) hx0 (sub_add_cancel 1 x)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
    exact hc
  have hf0 : f 0 ≤ P₀ := by
    dsimp only [f, M, Z]
    simp only [sub_zero, one_mul, zero_mul, add_zero, div_pow]
    exact (div_le_iff₀ (pow_pos hZ₀ q)).2 h₀
  have hf1 : f 1 ≤ P₁ := by
    dsimp only [f, M, Z]
    simp only [sub_self, zero_mul, one_mul, zero_add, div_pow]
    exact (div_le_iff₀ (pow_pos hZ₁ q)).2 h₁
  have hZx_pos : 0 < Z x := hZ_pos x ⟨hx0, hx1⟩
  have hbound : f x ≤ (1 - x) * P₀ + x * P₁ :=
    hfx.trans (add_le_add (mul_le_mul_of_nonneg_left hf0 (sub_nonneg.2 hx1))
      (mul_le_mul_of_nonneg_left hf1 hx0))
  dsimp only [f] at hbound
  rw [div_pow, div_le_iff₀ (pow_pos hZx_pos q)] at hbound
  exact hbound

/-- **Mixing two cube bounds.** Let `M₀ ^ 3 ≤ P₀ * Z₀ ^ 3` and `M₁ ^ 3 ≤ P₁ * Z₁ ^ 3` with
`0 < Z₁ ≤ Z₀`. If `2 * M₀ * (Z₀ - Z₁) ≤ (M₀ - M₁) * Z₀`, the same bound holds for the convex
combinations of `M`, `P` and `Z` with the weights `1 - x` and `x`. -/
theorem cube_mix_le {x M₀ M₁ Z₀ Z₁ P₀ P₁ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₀) (h : 2 * M₀ * (Z₀ - Z₁) ≤ (M₀ - M₁) * Z₀)
    (h₀ : M₀ ^ 3 ≤ P₀ * Z₀ ^ 3) (h₁ : M₁ ^ 3 ≤ P₁ * Z₁ ^ 3) :
    ((1 - x) * M₀ + x * M₁) ^ 3 ≤ ((1 - x) * P₀ + x * P₁) * ((1 - x) * Z₀ + x * Z₁) ^ 3 :=
  pow_mix_le (k := 2) le_rfl hx0 hx1 hM₀ hM₁ hZ₁ hZ (by norm_num; linarith only [h]) h₀ h₁

namespace Network

variable {V E : Type*} [DecidableEq E] [Fintype E] (G : Network V E)

/-- **One hyperedge, for functions of the open clusters.** With probability `1 - p e` the hyperedge
`e` is closed and may be erased; with probability `p e` it is open and joins its members. -/
theorem bernExp_conn_split (p : E → ℝ) (e : E) (F : Setoid V → ℝ) :
    (bernExp p fun ω => F (G.conn ω)) =
      (1 - p e) * (bernExp p fun ω => F ((G.erase e).conn ω)) +
        p e * bernExp p fun ω => F ((G.erase e).conn ω ⊔ Setoid.block (G.members e : Set V)) := by
  rw [bernExp_split p _ e, add_comm]
  simp only [G.conn_update_true, conn_erase]

variable [DecidableEq V] [Fintype V]

/-! ### The induction step -/

/-- The hypothesis of `pow_mix_le` for adding a set `Y` of at most `k - 1` points to the root set
`T`. -/
private theorem two_pow_mul_freeWeight_le {k : ℕ} {p : E → ℝ} (hp : IsBias p)
    (S A T Y : Finset V) (hY : #Y ≤ k - 1) :
    2 ^ (k - 1) * (bernExp p fun ω => if Disjoint S (G.cluster ω T) then
        (G.conn ω).freeWeight S (A ∪ T) else 0) *
        ((bernExp p fun ω => (G.conn ω).freeWeight S (A ∪ T)) -
          bernExp p fun ω => (G.conn ω).freeWeight S (A ∪ (T ∪ Y))) ≤
      (2 ^ (k - 1) - 1) * ((bernExp p fun ω => if Disjoint S (G.cluster ω T) then
          (G.conn ω).freeWeight S (A ∪ T) else 0) -
        bernExp p fun ω => if Disjoint S (G.cluster ω (T ∪ Y)) then
          (G.conn ω).freeWeight S (A ∪ (T ∪ Y)) else 0) *
      bernExp p fun ω => (G.conn ω).freeWeight S (A ∪ T) := by
  have h := G.freeWeight_repulsion_union hp S (subset_union_right (s₁ := A) (s₂ := T)) Y
  rw [union_assoc] at h
  set N₀ : (E → Bool) → ℝ := fun ω => (G.conn ω).freeWeight S (A ∪ T) with hN₀
  set N₁ : (E → Bool) → ℝ := fun ω => (G.conn ω).freeWeight S (A ∪ (T ∪ Y)) with hN₁
  have hcompl : ∀ F : (E → Bool) → ℝ, (bernExp p fun ω => if Disjoint S (G.cluster ω T) then 0
      else F ω) = bernExp p F - bernExp p fun ω => if Disjoint S (G.cluster ω T) then F ω else 0 :=
    fun F => by
      rw [← bernExp_sub]
      exact bernExp_congr p fun ω => by split_ifs <;> simp
  rw [hcompl N₀, hcompl fun ω => N₀ ω - N₁ ω, bernExp_sub p N₀ N₁] at h
  have hv : (2 : ℝ) ^ (k - 1) * (bernExp p fun ω => if Disjoint S (G.cluster ω T) then
      N₀ ω - N₁ ω else 0) ≤
      ((2 : ℝ) ^ (k - 1) - 1) * ((bernExp p fun ω => if Disjoint S (G.cluster ω T) then
          N₀ ω else 0) -
        bernExp p fun ω => if Disjoint S (G.cluster ω (T ∪ Y)) then N₁ ω else 0) := by
    rw [← bernExp_const_mul, ← bernExp_sub, ← bernExp_const_mul]
    refine bernExp_mono hp fun ω => ?_
    have hiff : Disjoint S (G.cluster ω (T ∪ Y)) ↔
        Disjoint S (G.cluster ω T) ∧ Disjoint S (G.cluster ω Y) := by
      rw [disjoint_cluster_iff_apart, disjoint_cluster_iff_apart, disjoint_cluster_iff_apart,
        Setoid.apart_union_right]
    by_cases hT : Disjoint S (G.cluster ω T)
    · by_cases hY' : Disjoint S (G.cluster ω Y)
      · have hN : N₁ ω = N₀ ω := by
          rw [hN₁, hN₀]
          dsimp only
          rw [← union_assoc,
            Setoid.freeWeight_union_right_of_apart (G.disjoint_cluster_iff_apart.1 hY')]
        rw [ite_eq_left hT, ite_eq_left hT, ite_eq_left (hiff.2 ⟨hT, hY'⟩), hN]
        simp
      · have hN : N₀ ω ≤ (2 : ℝ) ^ (k - 1) * N₁ ω := by
          rw [hN₁, hN₀]
          dsimp only
          rw [← union_assoc]
          exact Setoid.freeWeight_le_two_pow_mul.trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hY)
              Setoid.freeWeight_pos.le)
        rw [ite_eq_left hT, ite_eq_left hT, ite_eq_right fun hd => hY' (hiff.1 hd).2]
        linear_combination hN
    · rw [ite_eq_right hT, ite_eq_right hT, ite_eq_right fun hd => hT (hiff.1 hd).1]
      simp
  have hZ : 0 ≤ bernExp p N₀ := bernExp_nonneg hp fun ω => Setoid.freeWeight_pos.le
  have hK : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
  have hv' := mul_le_mul_of_nonneg_right hv hZ
  have h' := mul_le_mul_of_nonneg_left h hK
  linear_combination h' + hv'

/-! ### The power bound for hyperedge networks -/

variable {G}

/-- The power bound when the points of the root set `T` are red. -/
private theorem pow_freeWeight_union_le_of_card_le {k : ℕ} (hk : 2 ≤ k)
    (hG : ∀ e, #(G.members e) ≤ k) {p : E → ℝ} (hp : IsBias p) (S A T : Finset V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then
        (G.conn ω).freeWeight S (A ∪ T) else 0) ^ (2 ^ k - 1) ≤
      G.avoidProb p S T * (bernExp p fun ω => (G.conn ω).freeWeight S (A ∪ T)) ^ (2 ^ k - 1) := by
  revert hG
  refine induction_rootSet (P := fun G T => (∀ e, #(G.members e) ≤ k) →
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then
        (G.conn ω).freeWeight S (A ∪ T) else 0) ^ (2 ^ k - 1) ≤
      G.avoidProb p S T * (bernExp p fun ω => (G.conn ω).freeWeight S (A ∪ T)) ^ (2 ^ k - 1))
    (fun G T hT _ => ?_) (fun G T e he ih₀ ih₁ hG => ?_) G T
  · have hcl : ∀ ω : E → Bool, G.cluster ω T = T := fun ω =>
      (G.cluster_subset subset_rfl fun e _ h => absurd (hT e) h).antisymm (G.subset_cluster ω T)
    have hq : 2 ^ k - 1 ≠ 0 := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    simp only [avoidProb_apply, hcl]
    by_cases hS : Disjoint S T
    · simp [hS, bernExp_const]
    · simp [hS, bernExp_const, hq]
  · have hGe : ∀ f, #((G.erase e).members f) ≤ k := fun f => by
      rcases eq_or_ne f e with rfl | hfe
      · simp
      · simpa [hfe] using hG f
    have ih₀ := ih₀ hGe
    have ih₁ := ih₁ hGe
    obtain ⟨t, htM, htT⟩ := not_disjoint_iff.1 he
    let Y : Finset V := G.members e \ T
    have hTY : T ∪ G.members e = T ∪ Y :=
      (union_sdiff_self_eq_union (s := T) (t := G.members e)).symm
    have hYcard : #Y ≤ k - 1 := by
      have hsub : Y ⊆ (G.members e).erase t := fun v hv => by
        obtain ⟨hvM, hvT⟩ := mem_sdiff.1 hv
        exact mem_erase.2 ⟨fun hvt => hvT (hvt ▸ htT), hvM⟩
      have h1 : #Y ≤ #((G.members e).erase t) := card_le_card hsub
      rw [card_erase_of_mem htM] at h1
      have h2 := hG e
      omega
    have hsep : ∀ ω : E → Bool,
        ((G.erase e).conn ω ⊔ Setoid.block (G.members e : Set V)).Apart S T ↔
          ((G.erase e).conn ω).Apart S (T ∪ G.members e) := fun ω => by
      rw [Setoid.apart_comm, Setoid.apart_sup_block he, Setoid.apart_comm]
    have hweight : ∀ ω : E → Bool,
        ((G.erase e).conn ω ⊔ Setoid.block (G.members e : Set V)).freeWeight S (A ∪ T) =
          ((G.erase e).conn ω).freeWeight S (A ∪ (T ∪ G.members e)) := fun ω => by
      rw [Setoid.freeWeight_sup_block fun hd => he (hd.mono_right subset_union_right), union_assoc]
    classical
    have hZ := G.bernExp_conn_split p e fun r => r.freeWeight S (A ∪ T)
    have hM := G.bernExp_conn_split p e fun r =>
      if r.Apart S T then r.freeWeight S (A ∪ T) else 0
    have hP := G.bernExp_conn_split p e fun r => if r.Apart S T then 1 else 0
    simp only [hsep, hweight, ← disjoint_cluster_iff_apart, ← avoidProb_apply] at hZ hM hP
    rw [hZ, hM, hP]
    rw [hTY] at ih₁ ⊢
    have hpos : ∀ (H : Network V E) (B : Finset V),
        0 < bernExp p fun ω => (H.conn ω).freeWeight S B := fun H B =>
      one_pos.trans_le ((bernExp_const p 1).symm.le.trans
        (bernExp_mono hp fun ω => Setoid.one_le_freeWeight))
    have hnonneg : ∀ (H : Network V E) (B : Finset V), 0 ≤ bernExp p fun ω =>
        if Disjoint S (H.cluster ω B) then (H.conn ω).freeWeight S (A ∪ B) else 0 := fun H B =>
      bernExp_nonneg hp fun ω => by split_ifs <;> simp [Setoid.freeWeight_pos.le]
    exact pow_mix_le hk (hp e).1 (hp e).2 (hnonneg _ _) (hnonneg _ _) (hpos _ _)
      (bernExp_mono hp fun ω => Setoid.freeWeight_anti_right
        (union_subset_union_right subset_union_left))
      ((G.erase e).two_pow_mul_freeWeight_le hp S A T Y hYcard) ih₀ ih₁

/-- **The power bound for hyperedge networks.** Let `G` have rank at most `k` (`2 ≤ k`),
`q = 2 ^ k - 1`, and `w ω = 2 ^ b`, where `b` is the number of open clusters meeting `S` and
missing `A`. Then `E[w ; S ≁ T] ^ q ≤ P(S ≁ T) * E[w] ^ q`. -/
theorem pow_freeWeight_le_of_card_le {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k)
    {p : E → ℝ} (hp : IsBias p) (S A T : Finset V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then (G.conn ω).freeWeight S A else 0) ^
        (2 ^ k - 1) ≤
      G.avoidProb p S T * (bernExp p fun ω => (G.conn ω).freeWeight S A) ^ (2 ^ k - 1) := by
  have h1 : (bernExp p fun ω => if Disjoint S (G.cluster ω T) then
      (G.conn ω).freeWeight S A else 0) = bernExp p fun ω =>
        if Disjoint S (G.cluster ω T) then (G.conn ω).freeWeight S (A ∪ T) else 0 :=
    bernExp_congr p fun ω => by
      split_ifs with hd
      · exact (Setoid.freeWeight_union_right_of_apart (G.disjoint_cluster_iff_apart.1 hd)).symm
      · rfl
  rw [h1]
  refine (pow_freeWeight_union_le_of_card_le hk hG hp S A T).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (bernExp_nonneg hp fun ω => Setoid.freeWeight_pos.le)
      (bernExp_mono hp fun ω => Setoid.freeWeight_anti_right subset_union_left) _)
    (G.avoidProb_nonneg hp S T))

/-- **Weighted hyperedge comparison** (`rpow` form):
`E[2 ^ b_{S, A} ; S ≁ T] ≤ P(S ≁ T) ^ (1 / (2 ^ k - 1)) * E[2 ^ b_{S, A}]`. -/
theorem bernExp_freeWeight_le_of_card_le {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k)
    {p : E → ℝ} (hp : IsBias p) (S A T : Finset V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then (G.conn ω).freeWeight S A else 0) ≤
      G.avoidProb p S T ^ (1 / (2 ^ k - 1 : ℝ)) *
        (bernExp p fun ω => (G.conn ω).freeWeight S A) := by
  have hq : 0 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hP0 : 0 ≤ G.avoidProb p S T := G.avoidProb_nonneg hp S T
  have hZ0 : 0 ≤ bernExp p fun ω => (G.conn ω).freeWeight S A :=
    bernExp_nonneg hp fun ω => Setoid.freeWeight_pos.le
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 ^ k - 1 : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_pow k 2 two_pos), Nat.cast_pow, Nat.cast_two, Nat.cast_one]
  refine le_of_pow_le_pow_left₀ hq.ne' (mul_nonneg (Real.rpow_nonneg hP0 _) hZ0) ?_
  rw [mul_pow, ← Real.rpow_natCast (G.avoidProb p S T ^ _), ← Real.rpow_mul hP0, hcast]
  have hqR : (2 ^ k - 1 : ℝ) ≠ 0 := by rw [← hcast]; exact_mod_cast hq.ne'
  rw [one_div_mul_cancel hqR, Real.rpow_one]
  exact pow_freeWeight_le_of_card_le hk hG hp S A T

/-- **The cube bound.** Let `w ω = 2 ^ b`, where `b` is the number of the open clusters of a bond
network that meet `S` and do not meet `A`. Then `E[w ; S ≁ T] ^ 3 ≤ P(S ≁ T) * E[w] ^ 3`. -/
theorem IsBond.cube_freeWeight_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (S A T : Finset V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then (G.conn ω).freeWeight S A else 0) ^ 3 ≤
      G.avoidProb p S T * (bernExp p fun ω => (G.conn ω).freeWeight S A) ^ 3 :=
  pow_freeWeight_le_of_card_le (k := 2) le_rfl hG hp S A T

end Network

end Percolation
