/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Layers.Potential
public import Percolation.ThreePoint.Layers.Profile

/-!
# Layers on a circle

The graph `layerGraph L n` has `L` layers on a circle with `n` vertices in each layer, and any two
vertices in neighboring layers are adjacent. So every vertex has `2 n` neighbors. In its rooted
network (`rootedNetwork`) the probability that two vertices `x` and `c` are joined to each other but
not to the root is about `q / n * exp (-μ j) / tanh μ`, where `j` is the distance of their layers,
`q` is about the probability that a vertex misses the root, and `2 n κ cosh μ = 1` with
`κ = r q / (1 - r + r q)`.

* `missMean_layerGraph_le`: an upper bound.
* `le_missMean_layerGraph`: a lower bound for small clusters, also after the deletion of a small set
  of vertices.

They follow from the two potentials of `Percolation.ThreePoint.Layers.Potential` with functions `H`
that are multiples of `circleProfile`, up to a correction in the layer of `c`.
-/

@[expose] public section

open Finset Real

namespace Percolation

/-- **Layers on a circle**: two vertices are adjacent when their layers are neighbors. -/
def layerGraph (L n : ℕ) : SimpleGraph (ZMod L × Fin n) where
  Adj x y := x.1 ≠ y.1 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {L n : ℕ}

/-- Adjacency in `layerGraph`. -/
theorem layerGraph_adj {x y : ZMod L × Fin n} :
    (layerGraph L n).Adj x y ↔ x.1 ≠ y.1 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) :=
  Iff.rfl

variable [NeZero L]

omit [NeZero L] in
/-- In a circle with at least three points, `1` and `2` are not `0`. -/
private theorem one_ne_zero_and_two_ne_zero (hL : 3 ≤ L) :
    (1 : ZMod L) ≠ 0 ∧ (1 : ZMod L) + 1 ≠ 0 := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, ZMod.val_zero] at h1
    exact absurd h1 (by norm_num)
  · have h2 := ZMod.val_add_of_lt (a := (1 : ZMod L)) (b := 1) (by rw [h1]; omega)
    rw [h, h1, ZMod.val_zero] at h2
    exact absurd h2 (by norm_num)

omit [NeZero L] in
/-- The two layers next to a layer are different. -/
theorem layer_add_one_ne_sub_one (hL : 3 ≤ L) (l : ZMod L) : l + 1 ≠ l - 1 := fun h =>
  (one_ne_zero_and_two_ne_zero hL).2 (by linear_combination h)

/-- The neighbors of a vertex form two layers. -/
theorem outer_layerGraph (hL : 3 ≤ L) (x : ZMod L × Fin n) :
    outer (layerGraph L n) ∅ ∅ x = {x.1 + 1} ×ˢ univ ∪ {x.1 - 1} ×ˢ univ := by
  obtain ⟨h1, -⟩ := one_ne_zero_and_two_ne_zero hL
  ext y
  simp only [mem_outer, notMem_empty, not_false_eq_true, true_and, layerGraph_adj, mem_union,
    mem_product, mem_singleton, mem_univ, and_true]
  constructor
  · rintro ⟨-, h | h⟩
    exacts [Or.inl h, Or.inr (by rw [h, add_sub_cancel_right])]
  · rintro (h | h)
    · exact ⟨fun h' => h1 (by rw [h] at h'; exact left_eq_add.1 h'), Or.inl h⟩
    · exact ⟨fun h' => h1 (by rw [h] at h'; exact sub_eq_self.1 h'.symm),
        Or.inr (by rw [h, sub_add_cancel])⟩

/-- A sum over the neighbors of a vertex is a sum over two layers. -/
theorem sum_outer_layerGraph (hL : 3 ≤ L) (x : ZMod L × Fin n) (F : ZMod L × Fin n → ℝ) :
    ∑ y ∈ outer (layerGraph L n) ∅ ∅ x, F y =
      ∑ i, F (x.1 + 1, i) + ∑ i, F (x.1 - 1, i) := by
  rw [outer_layerGraph hL, sum_union, sum_product, sum_product, sum_singleton, sum_singleton]
  exact disjoint_left.2 fun y hy hy' => layer_add_one_ne_sub_one hL x.1
    ((mem_singleton.1 (mem_product.1 hy).1).symm.trans (mem_singleton.1 (mem_product.1 hy').1))

/-- Every vertex has `2 n` neighbors. -/
theorem card_outer_layerGraph (hL : 3 ≤ L) (x : ZMod L × Fin n) :
    #(outer (layerGraph L n) ∅ ∅ x) = 2 * n := by
  have h := sum_outer_layerGraph hL x fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h' : (#(outer (layerGraph L n) ∅ ∅ x) : ℝ) = (2 * n : ℕ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

/-! ### The upper bound -/

/-- The constant `1 / (tanh μ * (1 - exp (-μ L)))` in the Green functions. -/
noncomputable def greenConst (μ : ℝ) (L : ℕ) : ℝ :=
  1 / (tanh μ * (1 - exp (-μ * L)))

omit [NeZero L] in
/-- Unfolding of `greenConst`. -/
theorem greenConst_def (μ : ℝ) (L : ℕ) : greenConst μ L = 1 / (tanh μ * (1 - exp (-μ * L))) :=
  rfl

section Green

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

/-- The denominator in `greenConst` is positive. -/
private theorem denom_pos : 0 < tanh μ * (1 - exp (-μ * L)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  refine mul_pos ?_ (sub_pos.2 (exp_lt_one_iff.2 (by nlinarith)))
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)

/-- The constant is positive. -/
theorem greenConst_pos : 0 < greenConst μ L :=
  one_div_pos.2 (denom_pos hμ)

/-- **The kink** has the height one: `C * f 0 - 1 = C * f 1 / cosh μ` for the constant `C` and the
profile `f`. -/
theorem greenConst_mul_zero (hL : 2 ≤ L) :
    greenConst μ L * circleProfile μ L 0 - 1 = greenConst μ L * circleProfile μ L 1 / cosh μ := by
  have h := circleProfile_zero_sub (μ := μ) hL
  have hd := (denom_pos (L := L) hμ).ne'
  have h1 : greenConst μ L * (tanh μ * (1 - exp (-μ * L))) = 1 := by
    rw [greenConst_def, one_div, inv_mul_cancel₀ hd]
  rw [← h] at h1
  rw [mul_div_assoc]
  linarith

/-- The two neighbors of `j` on the circle. -/
private theorem green_step (hL : 2 ≤ L) (j : ZMod L) :
    greenConst μ L * (circleProfile μ L (j + 1) + circleProfile μ L (j - 1)) =
      2 * cosh μ * (greenConst μ L * circleProfile μ L j - if j = 0 then 1 else 0) := by
  split_ifs with hj
  · rw [hj, greenConst_mul_zero hμ hL, zero_add, zero_sub, circleProfile_neg]
    have := (cosh_pos μ).ne'
    field_simp
    ring
  · rw [circleProfile_add_one_add_sub_one hL hj]
    ring

/-- The function `H` for the potentials: the value `top` at `c`, and `(C f - 1_{layer of c}) / n`
at the other vertices, where `C f` is the multiple `greenConst` of the profile. -/
private noncomputable def green (μ : ℝ) (L n : ℕ) (c : ZMod L × Fin n) (top : ℝ)
    (z : ZMod L × Fin n) : ℝ :=
  if z = c then top else
    (greenConst μ L * circleProfile μ L (z.1 - c.1) - if z.1 - c.1 = 0 then 1 else 0) / n

omit [NeZero L] hμ in
/-- The value at a vertex different from `c`. -/
private theorem green_of_ne {c z : ZMod L × Fin n} (top : ℝ) (h : z ≠ c) : green μ L n c top z =
    (greenConst μ L * circleProfile μ L (z.1 - c.1) - if z.1 - c.1 = 0 then 1 else 0) / n :=
  ite_eq_right h

/-- `C f 0 ≥ 1`. -/
private theorem one_le_greenConst_mul (hL : 2 ≤ L) :
    1 ≤ greenConst μ L * circleProfile μ L 0 := by
  have h := greenConst_mul_zero hμ hL
  have h1 : 0 ≤ greenConst μ L * circleProfile μ L 1 / cosh μ :=
    div_nonneg (mul_nonneg (greenConst_pos hμ).le (circleProfile_pos μ L 1).le) (cosh_pos μ).le
  linarith

/-- The numerator of the function `H` is nonnegative. -/
private theorem green_num_nonneg (hL : 2 ≤ L) (j : ZMod L) :
    0 ≤ greenConst μ L * circleProfile μ L j - if j = 0 then 1 else 0 := by
  split_ifs with hj
  · rw [hj]
    exact sub_nonneg.2 (one_le_greenConst_mul hμ hL)
  · rw [sub_zero]
    exact mul_nonneg (greenConst_pos hμ).le (circleProfile_pos μ L j).le

/-- The function `H` is nonnegative. -/
private theorem green_nonneg (hL : 2 ≤ L) (c : ZMod L × Fin n) {top : ℝ} (htop : 0 ≤ top)
    (z : ZMod L × Fin n) : 0 ≤ green μ L n c top z := by
  rw [green]
  split_ifs with h1
  · exact htop
  all_goals
    have := green_num_nonneg hμ hL (z.1 - c.1)
    simp_all only [ite_true, ite_false]
    positivity

omit [NeZero L] hμ in
/-- **The sum of `H` over a layer.** -/
private theorem sum_green (hn : n ≠ 0) (c : ZMod L × Fin n) (top : ℝ) (l : ZMod L) :
    ∑ i, green μ L n c top (l, i) = greenConst μ L * circleProfile μ L (l - c.1) +
      if l - c.1 = 0 then top - 1 - (greenConst μ L * circleProfile μ L 0 - 1) / n else 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨c₁, c₂⟩ := c
  split_ifs with hl
  · obtain rfl : l = c₁ := sub_eq_zero.1 hl
    rw [← add_sum_erase univ _ (mem_univ c₂), sum_congr rfl fun i hi => green_of_ne top (by
      simpa using (mem_erase.1 hi).1)]
    simp only [green, ite_true, sub_self, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn), Nat.cast_one]
    field_simp
    ring
  · rw [sum_congr rfl fun i _ => green_of_ne top (by
      rintro h
      exact hl (sub_eq_zero.2 (congrArg Prod.fst h)))]
    simp only [hl, ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end Green

variable {r g β q : ℝ} {K : ℕ} {μ : ℝ}

/-- **An upper bound in the layered network.** Let `β = 1 - r + r q`, `κ = r q / β`,
`2 n κ cosh μ ≤ 1` and `g * β ^ (2 n - 3 K) ≤ q`. For a set `A` of at most `K` deleted vertices, a
vertex `x ∉ A` and a vertex `c`, the mean of `s + t 1_{c ∈ C}` over the event that the cluster `C`
of `x` misses the root is at most `q (s + t H x) + (s + t) g ^ K`, where `H` is a Green function on
the layers. -/
theorem missMean_layerGraph_le (hL : 3 ≤ L) (hn : n ≠ 0) (hμ : 0 < μ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q) (hβ₀ : 0 < β) (hK : 1 ≤ K)
    (hKn : 3 * K ≤ 2 * n) (hq' : g * β ^ (2 * n - 3 * K) ≤ q)
    (hκμ : 2 * n * (r * q / β) * cosh μ ≤ 1) {A : Finset (ZMod L × Fin n)} (hA : #A ≤ K)
    {x : ZMod L × Fin n} (hx : x ∉ A) (c : ZMod L × Fin n) :
    missMean (layerGraph L n) r g A (fun C => s + t * if c ∈ C then 1 else 0) {x} ≤
      q * (s + t * ((if x = c then 1 else 0) + (greenConst μ L * circleProfile μ L (x.1 - c.1) -
        if x.1 - c.1 = 0 then 1 else 0) / n)) + (s + t) * g ^ K := by
  have hL2 : 2 ≤ L := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  set top : ℝ := 1 + (greenConst μ L * circleProfile μ L 0 - 1) / n with htop
  have htop0 : 0 ≤ top := by
    have := one_le_greenConst_mul (L := L) hμ hL2
    have : 0 ≤ (greenConst μ L * circleProfile μ L 0 - 1) / n := div_nonneg (by linarith) hn0.le
    linarith
  have hval : ∀ z, green μ L n c top z = (if z = c then 1 else 0) +
      (greenConst μ L * circleProfile μ L (z.1 - c.1) - if z.1 - c.1 = 0 then 1 else 0) / n :=
    fun z => by
      rcases eq_or_ne z c with rfl | hz
      · simp [green, htop]
      · rw [green_of_ne top hz, ite_eq_right hz, zero_add]
  have hlayer : ∀ l, ∑ i, green μ L n c top (l, i) =
      greenConst μ L * circleProfile μ L (l - c.1) := fun l => by
    rw [sum_green hn, htop]
    split_ifs <;> ring
  have h := missMean_singleton_le (Γ₀ := layerGraph L n) hs ht hr hg hq hβ hβ₀
    (fun z => (card_outer_layerGraph hL z).ge) hKn hA hK hq' (c := c) (H := green μ L n c top)
    (green_nonneg hμ hL2 c htop0) (fun z => ?_) hx
  · rwa [hval x] at h
  rw [sum_outer_layerGraph hL, hlayer, hlayer, ← mul_add, hval z, add_sub_right_comm,
    sub_right_comm, green_step hμ hL2]
  refine add_le_add_right ?_ _
  rw [le_div_iff₀ hn0]
  have h1 := green_num_nonneg (L := L) hμ hL2 (z.1 - c.1)
  calc _ = 2 * n * (r * q / β) * cosh μ * (greenConst μ L * circleProfile μ L (z.1 - c.1) -
        if z.1 - c.1 = 0 then 1 else 0) := by ring
    _ ≤ _ := mul_le_of_le_one_left h1 hκμ

/-- **A lower bound in the layered network.** Let `β = 1 - r + r q`, `κ = r q / β`, and let
`q ≤ g * β ^ (2 n)`. Let `m ∈ [0, 1]` with `4 C κ K ≤ m`, where `C = greenConst μ L`, and
`1 + κ K ≤ 2 n κ cosh μ (1 - (1 + 2 K) / n - m)`. For a set `A` of at most `K` deleted vertices and
two different vertices `x`, `c` outside `A`, the probability that the cluster of `x` misses the
root, contains `c` and has fewer than `K` vertices is at least `q H x - g ^ K`, where `H` is a Green
function on the layers. -/
theorem le_missMean_layerGraph (hL : 3 ≤ L) (hn : n ≠ 0) (hμ : 0 < μ) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q) (hβ₀ : 0 < β) (hK : 1 ≤ K)
    (hq' : q ≤ g * β ^ (2 * n)) (hmK : 4 * greenConst μ L * (r * q / β) * K ≤ m)
    (hκμ : 1 + r * q / β * K ≤ 2 * n * (r * q / β) * cosh μ * (1 - (1 + 2 * K) / n - m))
    {A : Finset (ZMod L × Fin n)} (hA : #A ≤ K) {x c : ZMod L × Fin n} (hx : x ∉ A) (hc : c ∉ A)
    (hxc : x ≠ c) :
    q * ((greenConst μ L * circleProfile μ L (x.1 - c.1) - if x.1 - c.1 = 0 then 1 else 0) / n) -
        g ^ K ≤
      missMean (layerGraph L n) r g A (fun C => if c ∈ C ∧ #C < K then 1 else 0) {x} := by
  have hL2 : 2 ≤ L := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hκ : 0 ≤ r * q / β := div_nonneg (mul_nonneg hr.1 hq.1) hβ₀.le
  have hC := (greenConst_pos (L := L) hμ).le
  have hf : ∀ j, 0 ≤ greenConst μ L * circleProfile μ L j := fun j =>
    mul_nonneg hC (circleProfile_pos μ L j).le
  have hf2 : ∀ j, greenConst μ L * circleProfile μ L j ≤ 2 * greenConst μ L := fun j => by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (circleProfile_le_two hμ.le j) hC
  have h0 := one_le_greenConst_mul (L := L) hμ hL2
  have hH := green_nonneg (n := n) hμ hL2 c (sub_nonneg.2 hm.2)
  -- the sum over a layer, from above and from below
  have hup : ∀ l, ∑ i, green μ L n c (1 - m) (l, i) ≤
      greenConst μ L * circleProfile μ L (l - c.1) := fun l => by
    rw [sum_green hn]
    have : 0 ≤ (greenConst μ L * circleProfile μ L 0 - 1) / n := div_nonneg (by linarith) hn0.le
    split_ifs
    · linarith [hm.1]
    · rw [add_zero]
  have hlow : ∀ l, greenConst μ L * circleProfile μ L (l - c.1) * (1 - 1 / n - m) ≤
      ∑ i, green μ L n c (1 - m) (l, i) := fun l => by
    rw [sum_green hn]
    split_ifs with hl
    · rw [hl]
      have h1 := le_mul_of_one_le_left hm.1 h0
      have h2 : 0 < 1 / (n : ℝ) := by positivity
      have e : (greenConst μ L * circleProfile μ L 0 - 1) / n =
          greenConst μ L * circleProfile μ L 0 * (1 / n) - 1 / n := by ring
      rw [e]
      linarith
    · rw [add_zero]
      refine mul_le_of_le_one_right (hf _) ?_
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith [hm.1]
  have h := le_missMean_singleton (Γ₀ := layerGraph L n) (H := green μ L n c (1 - m)) hm hr hg hq
    hβ hβ₀ (fun z => (card_outer_layerGraph hL z).le) hq' hH (by simp [green]) (fun z => ?_)
    (fun z hzA hzc U hU hcU => ?_) hK hx hxc
  · rwa [green_of_ne _ hxc] at h
  · -- the sums over the neighbors are bounded
    rw [sum_outer_layerGraph hL]
    refine le_trans ?_ hmK
    calc (K : ℝ) * (r * q / β * (∑ i, green μ L n c (1 - m) (z.1 + 1, i) +
          ∑ i, green μ L n c (1 - m) (z.1 - 1, i)))
        ≤ K * (r * q / β * (2 * greenConst μ L + 2 * greenConst μ L)) := by
          have h1 := (hup (z.1 + 1)).trans (hf2 _)
          have h2 := (hup (z.1 - 1)).trans (hf2 _)
          gcongr
      _ = _ := by ring
  · -- the vertices of `U ∪ A` are lost
    set Q := greenConst μ L * (circleProfile μ L (z.1 - c.1 + 1) +
      circleProfile μ L (z.1 - c.1 - 1)) with hQ
    have hQ0 : 0 ≤ Q := mul_nonneg hC (add_pos (circleProfile_pos μ L _)
      (circleProfile_pos μ L _)).le
    have hlost : ∑ y ∈ outer (layerGraph L n) ∅ ∅ z ∩ (U ∪ A), green μ L n c (1 - m) y ≤
        2 * K * (Q / n) := by
      have hy : ∀ y ∈ outer (layerGraph L n) ∅ ∅ z ∩ (U ∪ A), green μ L n c (1 - m) y ≤ Q / n :=
        fun y hy => by
          obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
          have hyc : y ≠ c := by
            rintro rfl
            exact (mem_union.1 hy2).elim hcU hc
          rw [green_of_ne _ hyc]
          refine div_le_div_of_nonneg_right ((sub_le_self _ (by split_ifs <;> norm_num)).trans ?_)
            hn0.le
          rw [outer_layerGraph hL, mem_union, mem_product, mem_product, mem_singleton,
            mem_singleton] at hy1
          rw [hQ, mul_add]
          rcases hy1 with h | h
          · rw [h.1, add_sub_right_comm]
            exact le_add_of_nonneg_right (hf _)
          · rw [h.1, sub_right_comm]
            exact le_add_of_nonneg_left (hf _)
      refine (sum_le_card_nsmul _ _ _ hy).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hQ0 hn0.le)
      have : #(outer (layerGraph L n) ∅ ∅ z ∩ (U ∪ A)) ≤ 2 * K :=
        (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by omega))
      exact_mod_cast this
    have hset : outer (layerGraph L n) ∅ ∅ z \ (U ∪ A) = outer (layerGraph L n) A U z := by
      ext y
      simp only [mem_sdiff, mem_union, mem_outer, notMem_empty, not_false_eq_true, true_and]
      tauto
    have hsplit := sum_inter_add_sum_sdiff (outer (layerGraph L n) ∅ ∅ z) (U ∪ A)
      (green μ L n c (1 - m))
    rw [hset, sum_outer_layerGraph hL] at hsplit
    have h1 := hlow (z.1 + 1)
    have h2 := hlow (z.1 - 1)
    rw [add_sub_right_comm] at h1
    rw [sub_right_comm] at h2
    have hsum : Q * (1 - (1 + 2 * K) / n - m) ≤
        ∑ y ∈ outer (layerGraph L n) A U z, green μ L n c (1 - m) y := by
      have e : Q * (1 - (1 + 2 * K) / n - m) = Q * (1 - 1 / n - m) - 2 * K * (Q / n) := by ring
      have e' : Q * (1 - 1 / n - m) = greenConst μ L * circleProfile μ L (z.1 - c.1 + 1) *
          (1 - 1 / n - m) + greenConst μ L * circleProfile μ L (z.1 - c.1 - 1) *
          (1 - 1 / n - m) := by rw [hQ]; ring
      rw [e, e']
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hκ)
    rw [green_of_ne _ hzc, hQ, green_step hμ hL2, ← mul_div_assoc, div_le_iff₀ hn0]
    have h3 := mul_le_mul_of_nonneg_right hκμ (green_num_nonneg (L := L) hμ hL2 (z.1 - c.1))
    refine h3.trans_eq ?_
    ring

end Percolation
