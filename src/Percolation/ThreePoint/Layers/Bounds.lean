/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Layers.Covariance
public import Percolation.ThreePoint.Layers.LayerGraph

/-!
# The defect and the covariance in the layered network

In the rooted network of `layerGraph L n` let `b` be a vertex of the layer `0` and `c` a vertex of
the layer `D`.

* `LayerParams.bernProb_defect_le`: an upper bound for the probability that `b` and `c` are joined
  to each other but not to the root.
* `LayerParams.le_bernCov`: a lower bound for the covariance of the events that `b` and `c` are
  joined to the root. It is about `D` times the first number, times a constant: the edges that join
  a cluster of `b` with a cluster of `c` may lie between any two neighboring layers from `0` to `D`.

The numbers in the hypotheses are collected in `LayerParams`.
-/

@[expose] public section

open BernoulliCube Finset Real

namespace Percolation

/-- **Parameters of the layered network** with `L` layers of `n` vertices. The edges between the
layers are open with probability `r`, and the contacts are closed with probability `g`. Clusters are
explored up to `K` vertices, and `D` is the distance of two layers. The numbers `q ≤ q'` are a lower
and an upper value for the probability that a vertex misses the root. The numbers `μ' ≤ μ` are two
values for the rate of decay in the distance of the layers. -/
structure LayerParams (L n K D : ℕ) (r g q β μ m q' β' μ' : ℝ) : Prop where
  /-- There are at least three layers. -/
  three_le : 3 ≤ L
  /-- The layers are not empty. -/
  n_ne_zero : n ≠ 0
  /-- Clusters may have one vertex. -/
  one_le_K : 1 ≤ K
  /-- The clusters are small compared with the layers. -/
  K_le : 3 * K ≤ 2 * n
  /-- The distance is smaller than the length of the circle. -/
  D_lt : D < L
  /-- The probability of an edge. -/
  r_mem : r ∈ Set.Icc (0 : ℝ) 1
  /-- The probability of a closed contact. -/
  g_mem : g ∈ Set.Icc (0 : ℝ) 1
  /-- The lower value for the probability of missing the root. -/
  q_mem : q ∈ Set.Icc (0 : ℝ) 1
  /-- The probability that an edge is closed, or that its end misses the root. -/
  β_eq : β = 1 - r + r * q
  /-- This probability is positive. -/
  β_pos : 0 < β
  /-- The rate is positive. -/
  μ_pos : 0 < μ
  /-- The correction at the target. -/
  m_mem : m ∈ Set.Icc (0 : ℝ) 1
  /-- The value `q` is small enough. -/
  q_le : q ≤ g * β ^ (2 * n)
  /-- The correction `m` is large enough. -/
  le_m : 4 * greenConst μ L * (r * q / β) * K ≤ m
  /-- The rate `μ` is large enough. -/
  le_cosh : 1 + r * q / β * K ≤ 2 * n * (r * q / β) * cosh μ * (1 - (1 + 2 * K) / n - m)
  /-- The upper value for the probability of missing the root. -/
  q'_mem : q' ∈ Set.Icc (0 : ℝ) 1
  /-- The probability that an edge is closed, or that its end misses the root. -/
  β'_eq : β' = 1 - r + r * q'
  /-- This probability is positive. -/
  β'_pos : 0 < β'
  /-- The upper rate is positive. -/
  μ'_pos : 0 < μ'
  /-- The value `q'` is large enough. -/
  le_q' : g * β' ^ (2 * n - 3 * K) ≤ q'
  /-- The rate `μ'` is small enough. -/
  cosh_le : 2 * n * (r * q' / β') * cosh μ' ≤ 1

/-- The factor in the lower bound for the probability that two vertices are joined to each other,
but not to the root. -/
noncomputable def layerFactor (n K D : ℕ) (g q μ : ℝ) : ℝ :=
  q / (n * tanh μ) - g ^ K * exp (μ * D)

/-- Unfolding of `layerFactor`. -/
theorem layerFactor_def (n K D : ℕ) (g q μ : ℝ) :
    layerFactor n K D g q μ = q / (n * tanh μ) - g ^ K * exp (μ * D) :=
  rfl

namespace LayerParams

variable {L n K D : ℕ} [NeZero L] {r g q β μ m q' β' μ' : ℝ}

omit [NeZero L] in
/-- The hyperbolic tangent of the rate is positive. -/
private theorem tanh_pos (h : LayerParams L n K D r g q β μ m q' β' μ') : 0 < tanh μ := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 h.μ_pos) (cosh_pos μ)

/-- **Two vertices** whose layers have the distance `k ≤ D` are joined to each other, but not to the
root, by a cluster of fewer than `K` vertices, with probability at least
`layerFactor * exp (-μ k)`, also after the deletion of at most `K` other vertices. -/
private theorem le_missMean (h : LayerParams L n K D r g q β μ m q' β' μ')
    {A : Finset (ZMod L × Fin n)} (hA : #A ≤ K) {x y : ZMod L × Fin n} (hx : x ∉ A) (hy : y ∉ A)
    {k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ D) (hxy : x.1 - y.1 = k ∨ x.1 - y.1 = -k) :
    layerFactor n K D g q μ * exp (-μ * k) ≤
      missMean (layerGraph L n) r g A (fun C => if y ∈ C ∧ #C < K then 1 else 0) {x} := by
  have hkL : k < L := hk.trans_lt h.D_lt
  have hk' : (k : ZMod L) ≠ 0 := fun h0 => hk₀ (by
    rw [← ZMod.val_cast_of_lt hkL, h0, ZMod.val_zero])
  have hne : x.1 - y.1 ≠ 0 := by
    rcases hxy with h' | h' <;> rw [h']
    exacts [hk', neg_ne_zero.2 hk']
  have hf : circleProfile μ L (x.1 - y.1) = circleProfile μ L (k : ZMod L) := by
    rcases hxy with h' | h' <;> rw [h']
    exact circleProfile_neg _
  refine le_trans ?_ (le_missMean_layerGraph h.three_le h.n_ne_zero h.μ_pos h.m_mem h.r_mem h.g_mem
    h.q_mem h.β_eq h.β_pos h.one_le_K h.q_le h.le_m h.le_cosh hA hx hy
    fun h' => hne (by rw [h', sub_self]))
  rw [ite_eq_right hne, sub_zero, hf, layerFactor_def, sub_mul]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.n_ne_zero)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have ht := h.tanh_pos
  refine sub_le_sub ?_ ?_
  · have h1 : 1 / tanh μ ≤ greenConst μ L := by
      rw [greenConst_def]
      have h2 : 0 < 1 - exp (-μ * L) := sub_pos.2 (exp_lt_one_iff.2 (by nlinarith [h.μ_pos]))
      exact one_div_le_one_div_of_le (mul_pos ht h2)
        (mul_le_of_le_one_right ht.le (sub_le_self 1 (exp_pos _).le))
    have h2 := mul_le_mul h1 (exp_le_circleProfile (μ := μ) hkL) (exp_pos _).le
      (greenConst_pos h.μ_pos).le
    calc q / (n * tanh μ) * exp (-μ * k) = q * (1 / tanh μ * exp (-μ * k) / n) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn0.le) h.q_mem.1
  · rw [mul_assoc, ← exp_add]
    refine le_mul_of_one_le_right (pow_nonneg h.g_mem.1 K) (one_le_exp ?_)
    have : (k : ℝ) ≤ D := Nat.cast_le.2 hk
    nlinarith [h.μ_pos]

/-- **The root is near**: every vertex is joined to the root with probability at least
`1 - q' - g ^ K`, also after the deletion of at most `K` other vertices. -/
private theorem root_near (h : LayerParams L n K D r g q β μ m q' β' μ')
    {A : Finset (ZMod L × Fin n)} (hA : #A < K) {x : ZMod L × Fin n} (hx : x ∉ A) :
    1 - q' - g ^ K ≤ bernProb (rootedBias (ZMod L × Fin n) r g)
      {ω | none ∈ rootedCluster (layerGraph L n) A {x} ω} := by
  classical
  have h1 := missMean_layerGraph_le h.three_le h.n_ne_zero h.μ'_pos zero_le_one le_rfl h.r_mem
    h.g_mem h.q'_mem h.β'_eq h.β'_pos h.one_le_K h.K_le h.le_q' h.cosh_le hA.le hx x
  simp only [zero_mul, add_zero, mul_one, one_mul] at h1
  have h2 : missMean (layerGraph L n) r g A (fun _ => 1) {x} =
      1 - bernProb (rootedBias (ZMod L × Fin n) r g)
        {ω | none ∈ rootedCluster (layerGraph L n) A {x} ω} := by
    rw [← bernProb_compl, ← bernExp_ite_one, missMean_def]
    refine bernExp_congr _ fun ω => ?_
    by_cases h3 : none ∈ rootedCluster (layerGraph L n) A {x} ω <;> simp [h3]
  rw [h2] at h1
  linarith

/-- **An upper bound for the defect.** The probability that a vertex `b` of the layer `0` and a
vertex `c` of the layer `D ≠ 0` are joined to each other but not to the root. -/
theorem bernProb_defect_le (h : LayerParams L n K D r g q β μ m q' β' μ') (hD : D ≠ 0)
    {b c : ZMod L × Fin n} (hb : b.1 = 0) (hc : c.1 = D) :
    bernProb (rootedBias (ZMod L × Fin n) r g)
        {ω | (rootedNetwork (layerGraph L n)).conn ω (some b) (some c) ∧
          ¬(rootedNetwork (layerGraph L n)).conn ω none (some b)} ≤
      q' * (greenConst μ' L * (exp (-μ' * D) + exp (-μ' * (L - D))) / n) + g ^ K := by
  classical
  have hD' : (D : ZMod L) ≠ 0 := fun h0 => hD (by
    rw [← ZMod.val_cast_of_lt h.D_lt, h0, ZMod.val_zero])
  have hbc : b.1 - c.1 = -(D : ZMod L) := by rw [hb, hc, zero_sub]
  have h1 := missMean_layerGraph_le h.three_le h.n_ne_zero h.μ'_pos le_rfl zero_le_one h.r_mem
    h.g_mem h.q'_mem h.β'_eq h.β'_pos h.one_le_K h.K_le h.le_q' h.cosh_le
    (A := ∅) (by simp) (notMem_empty b) c
  have hne : b ≠ c := fun h' => hD' (neg_eq_zero.1 (by rw [← hbc, h', sub_self]))
  rw [hbc, circleProfile_neg, ite_eq_right hne, ite_eq_right (neg_ne_zero.2 hD'), circleProfile_def,
    ZMod.val_cast_of_lt h.D_lt] at h1
  simp only [zero_add, one_mul, sub_zero] at h1
  refine le_of_eq_of_le ?_ h1
  rw [← bernExp_ite_one, missMean_def]
  refine bernExp_congr _ fun ω => ?_
  have hcl : rootedCluster (layerGraph L n) ∅ {b} ω =
      (rootedNetwork (layerGraph L n)).cluster ω {some b} := by
    rw [rootedCluster, map_empty, Network.avoid_empty, map_singleton]
    rfl
  rw [hcl]
  simp only [mem_eraseNone, Network.mem_cluster_singleton]
  have hsymm : (rootedNetwork (layerGraph L n)).conn ω (some b) none ↔
      (rootedNetwork (layerGraph L n)).conn ω none (some b) :=
    ((rootedNetwork (layerGraph L n)).conn ω).comm'
  by_cases h1 : (rootedNetwork (layerGraph L n)).conn ω none (some b) <;> simp [hsymm, h1]

/-- **A lower bound for the covariance** of the events that a vertex `b` of the layer `0` and a
vertex `c` of the layer `D` are joined to the root. -/
theorem le_bernCov (h : LayerParams L n K D r g q β μ m q' β' μ') (hϑ : 0 ≤ 1 - q' - g ^ K)
    (hF : 0 ≤ layerFactor n K D g q μ)
    (hw : r * K * (n * layerFactor n K D g q μ * (2 * cosh μ)) ≤ 1) {b c : ZMod L × Fin n}
    (hb : b.1 = 0) (hc : c.1 = D) :
    r * (1 - r) ^ (K * K) * (1 - q' - g ^ K) * ((D - 2 : ℕ) * n * ((n - K : ℕ) *
        layerFactor n K D g q μ ^ 2 * (2 * cosh μ) * exp (-μ * D))) ≤
      bernCov (rootedBias (ZMod L × Fin n) r g)
        ({ω | (rootedNetwork (layerGraph L n)).conn ω none (some b)}.indicator 1)
        ({ω | (rootedNetwork (layerGraph L n)).conn ω none (some c)}.indicator 1) := by
  classical
  set ρ := layerFactor n K D g q μ
  have hch := cosh_pos μ
  -- the weight of a vertex in one of the layers `1, …, D - 2`
  set w : ZMod L × Fin n → ℝ := fun x => if 1 ≤ x.1.val ∧ x.1.val + 2 ≤ D then
    (n - K : ℕ) * ρ * (2 * cosh μ) * exp (-μ * (D - x.1.val)) else 0 with hwdef
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    simp only [hwdef]
    split_ifs <;> positivity
  have hwle : ∀ x, w x ≤ n * ρ * (2 * cosh μ) := fun x => by
    simp only [hwdef]
    split_ifs with hx
    · have h1 : (x.1.val : ℝ) ≤ D := by exact_mod_cast (by omega : x.1.val ≤ D)
      have h2 : exp (-μ * (D - x.1.val)) ≤ 1 :=
        exp_le_one_iff.2 (by nlinarith [h.μ_pos])
      have h3 : ((n - K : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.sub_le n K)
      calc _ ≤ (n - K : ℕ) * ρ * (2 * cosh μ) := mul_le_of_le_one_right (by positivity) h2
        _ ≤ _ := by gcongr
    · positivity
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 h.r_mem.2
  have key := le_bernCov_rootedNetwork (layerGraph L n) h.r_mem h.g_mem h.one_le_K hϑ
    (fun T hT x hx => h.root_near hT hx) b c (w := w) (fun S hS => ?_) (fun S hS hcS => ?_)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg h.r_mem.1 (pow_nonneg h1r _)) hϑ)) key
    -- sum over the layers `1, …, D - 2`
    set T : Finset (ZMod L × Fin n) :=
      (Icc 1 (D - 2)).image (fun i : ℕ => (i : ZMod L)) ×ˢ univ with hT
    have hval : ∀ i ∈ Icc 1 (D - 2), ((i : ℕ) : ZMod L).val = i := fun i hi => by
      have := h.D_lt
      rw [mem_Icc] at hi
      exact ZMod.val_cast_of_lt (by omega)
    have hcard : #T = (D - 2) * n := by
      rw [hT, card_product, card_univ, Fintype.card_fin, card_image_of_injOn, Nat.card_Icc,
        Nat.add_sub_cancel]
      intro i hi j hj hij
      have := congrArg ZMod.val hij
      simp only at this
      rwa [hval i hi, hval j hj] at this
    have hpt : ∀ x ∈ T, (n - K : ℕ) * ρ ^ 2 * (2 * cosh μ) * exp (-μ * D) ≤
        w x * missMean (layerGraph L n) r g ∅ (fun C => if x ∈ C ∧ #C < K then 1 else 0) {b} :=
      fun x hx => by
        obtain ⟨i, hi, hix⟩ := mem_image.1 (mem_product.1 hx).1
        have hi' := mem_Icc.1 hi
        have hv : x.1.val = i := by rw [← hix, hval i hi]
        have h1 := h.le_missMean (A := ∅) (by simp) (notMem_empty b) (notMem_empty x) (k := i)
          (by omega) (by omega) (Or.inr (by rw [hb, ← hix, zero_sub]))
        have h2 : w x = (n - K : ℕ) * ρ * (2 * cosh μ) * exp (-μ * (D - i)) := by
          simp only [hwdef, hv]
          rw [ite_eq_left (by omega)]
        rw [h2]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
        have e : exp (-μ * D) = exp (-μ * (D - i)) * exp (-μ * i) := by
          rw [← exp_add]
          ring_nf
        rw [e]
        ring
    calc _ = #T • ((n - K : ℕ) * ρ ^ 2 * (2 * cosh μ) * exp (-μ * D)) := by
          rw [nsmul_eq_mul, hcard]
          push_cast
          ring
      _ ≤ _ := (card_nsmul_le_sum _ _ _ hpt).trans (sum_le_sum_of_subset_of_nonneg
          (subset_univ T) fun x _ _ => mul_nonneg (hw0 x)
            (missMean_nonneg _ h.r_mem h.g_mem (fun C => by split_ifs <;> norm_num) _))
  · -- the sums of `w` are bounded
    have h1 : ∑ x ∈ S, w x ≤ K * (n * ρ * (2 * cosh μ)) := by
      refine (sum_le_card_nsmul _ _ _ fun x _ => hwle x).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hS.le) (by positivity)
    refine le_trans ?_ hw
    have h2 : r * (1 - r) ^ (K * K) ≤ r :=
      mul_le_of_le_one_right h.r_mem.1 (pow_le_one₀ h1r (sub_le_self 1 h.r_mem.1))
    calc _ ≤ r * (K * (n * ρ * (2 * cosh μ))) :=
          mul_le_mul h2 h1 (sum_nonneg fun x _ => hw0 x) h.r_mem.1
      _ = _ := by ring
  · refine sum_le_sum fun x _ => ?_
    have hnn : ∀ z, 0 ≤ missMean (layerGraph L n) r g S
        (fun C => if z ∈ C ∧ #C < K then 1 else 0) {c} := fun z =>
      missMean_nonneg _ h.r_mem h.g_mem (fun C => by split_ifs <;> norm_num) _
    simp only [hwdef]
    split_ifs with hx
    swap
    · exact sum_nonneg fun z _ => hnn z
    -- the vertices outside `S` in the two layers next to `x`
    obtain ⟨i, hi⟩ : ∃ i, i = x.1.val := ⟨_, rfl⟩
    rw [← hi] at hx ⊢
    have hxi : x.1 = (i : ZMod L) := by rw [hi, ZMod.natCast_zmod_val]
    set T : ZMod L → Finset (ZMod L × Fin n) := fun l => ({l} ×ˢ univ) \ S with hT
    have hTcard : ∀ l, n - K ≤ #(T l) := fun l => by
      refine le_trans ?_ (le_card_sdiff S _)
      rw [card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
      exact Nat.sub_le_sub_left hS.le n
    have hTmem : ∀ {l z}, z ∈ T l → z.1 = l ∧ z ∉ S := fun hz =>
      ⟨mem_singleton.1 (mem_product.1 (mem_sdiff.1 hz).1).1, (mem_sdiff.1 hz).2⟩
    have hTsub : T (x.1 + 1) ∪ T (x.1 - 1) ⊆ outer (layerGraph L n) S ∅ x := fun z hz => by
      have h1 : z ∈ outer (layerGraph L n) ∅ ∅ x := by
        rw [outer_layerGraph h.three_le]
        exact union_subset_union sdiff_subset sdiff_subset hz
      rw [mem_outer] at h1 ⊢
      exact ⟨h1.1, (mem_union.1 hz).elim (fun h => (hTmem h).2) fun h => (hTmem h).2, h1.2.2⟩
    have hTdis : Disjoint (T (x.1 + 1)) (T (x.1 - 1)) := disjoint_left.2 fun z hz hz' =>
      layer_add_one_ne_sub_one h.three_le x.1 ((hTmem hz).1.symm.trans (hTmem hz').1)
    have hsum : ∀ (l : ZMod L) (k : ℕ), k ≠ 0 → k ≤ D → c.1 - l = k →
        (n - K : ℕ) * (ρ * exp (-μ * k)) ≤ ∑ z ∈ T l, missMean (layerGraph L n) r g S
          (fun C => if z ∈ C ∧ #C < K then 1 else 0) {c} := fun l k hk₀ hk hl => by
      refine le_trans ?_ (card_nsmul_le_sum _ _ (ρ * exp (-μ * k)) fun z hz =>
        h.le_missMean hS.le hcS (hTmem hz).2 hk₀ hk (Or.inl (by rw [(hTmem hz).1, hl])))
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hTcard l)) (by positivity)
    have h1 := hsum (x.1 + 1) (D - (i + 1)) (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), hc, hxi]
      push_cast
      ring)
    have h2 := hsum (x.1 - 1) (D - (i - 1)) (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hx.1, hc, hxi]
      push_cast
      ring)
    refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans ((sum_union hTdis).symm.le.trans
      (sum_le_sum_of_subset_of_nonneg hTsub fun z _ _ => hnn z)))
    rw [Nat.cast_sub (by omega : i + 1 ≤ D), Nat.cast_sub (by omega : i - 1 ≤ D),
      Nat.cast_sub hx.1, cosh_eq]
    push_cast
    have e1 : exp (-μ * (D - (i + 1))) = exp (-μ * (D - i)) * exp μ := by
      rw [← exp_add]
      ring_nf
    have e2 : exp (-μ * (D - (i - 1))) = exp (-μ * (D - i)) * exp (-μ) := by
      rw [← exp_add]
      ring_nf
    rw [e1, e2]
    ring

end LayerParams

end Percolation
