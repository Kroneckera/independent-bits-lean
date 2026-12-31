/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Algebra.Order.Field.GeomSum
public import Percolation.Giant.Aldous.PathTree

/-!
# Bernoulli percolation on the path tree

Outline: `GUIDE.md` §8.7; mathematical source: catalog Theorem 5.6
(`docs/05-giant-component-concentration-and-aldous.md`), the flat-level counterexample.

Estimates for Bernoulli percolation with any biases `p` on the path tree `pathTree ℓ k`:

* `PathTree.bernProb_conn_succ_zero`: a vertex is joined to the hub with the product of the biases
  of the edges below it in its leg.
* `PathTree.sum_bernProb_conn_le`: if the edges of some legs of length `ℓ` are open with
  probability at most `p₀ < 1`, on average at most `ℓ / (1 - p₀)` of their vertices are joined to
  the hub (a geometric sum per leg).
* `PathTree.sum_bernProb_not_conn_le`: if they are closed with probability at most `q`, on average
  at most `ℓ³ q` of their vertices are cut from the hub (a union bound).
* `PathTree.bernExp_topMass_le`, `PathTree.one_sub_bernExp_topMass_le`: the resulting bounds for
  the mean of the largest cluster `L₁`.
* `PathTree.bernProb_goodLow_ge`, `PathTree.bernProb_goodHigh_ge`: the good events of
  `Percolation.Giant.Aldous.PathTree` are likely, by Markov's inequality.
-/

@[expose] public section

open Finset BernoulliCube

namespace Percolation

namespace PathTree

variable {ℓ k A : ℕ}

variable {p : Fin (ℓ ^ 2 + k) → ℝ}

/-- The vertex `i + 1` is joined to the hub with the probability that all edges of its leg up to
`i` are open. -/
theorem bernProb_conn_succ_zero (i : Fin (ℓ ^ 2 + k)) :
    bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} =
      ∏ j ∈ ({j | ℓ * leg ℓ i ≤ (j : ℕ) ∧ j ≤ i} : Finset (Fin (ℓ ^ 2 + k))), p j := by
  rw [← bernProb_forall_mem]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, conn_succ_zero_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h₁ h₂ => h j ⟨h₁, h₂⟩⟩

/-- The edges of the leg of `i` up to `i` are `i + 1 - ℓ c` in number. -/
theorem card_filter_below (i : Fin (ℓ ^ 2 + k)) :
    #({j | ℓ * leg ℓ i ≤ (j : ℕ) ∧ j ≤ i} : Finset (Fin (ℓ ^ 2 + k))) =
      (i : ℕ) + 1 - ℓ * leg ℓ i := by
  rw [← Nat.card_Icc, ← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc,
    Fin.le_def]
  constructor
  · rintro ⟨j, h, rfl⟩
    exact h
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨m, by omega⟩, ⟨h₁, h₂⟩, rfl⟩

/-- A vertex of a leg of length `ℓ` is cut from the hub with probability at most `ℓ q`, if the
edges of its leg are closed with probability at most `q`. -/
theorem bernProb_not_conn_le (hp : IsBias p) {i : Fin (ℓ ^ 2 + k)} (hi : (i : ℕ) < ℓ ^ 2)
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ j : Fin (ℓ ^ 2 + k), leg ℓ j = leg ℓ i → 1 - p j ≤ q) :
    bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} ≤ ℓ * q := by
  set J : Finset (Fin (ℓ ^ 2 + k)) := {j | ℓ * leg ℓ i ≤ (j : ℕ) ∧ j ≤ i} with hJ
  have hset : {ω | ¬(pathTree ℓ k).conn ω i.succ 0} = ⋃ j ∈ J, {ω | ω j = false} := by
    ext ω
    simp [hJ, conn_succ_zero_iff, and_assoc]
  rw [hset]
  refine (bernProb_biUnion_le hp J _).trans ?_
  simp only [bernProb_eq_false]
  calc ∑ j ∈ J, (1 - p j) ≤ ∑ j ∈ J, q := sum_le_sum fun j hj => by
        simp only [hJ, mem_filter, mem_univ, true_and] at hj
        exact h j (leg_eq_of_mul_leg_le hj.1 (Fin.le_def.1 hj.2))
    _ = #J * q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ℓ * q := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        rw [hJ, card_filter_below]
        have := sub_mul_leg_lt_self hi
        exact_mod_cast (by omega : (i : ℕ) + 1 - ℓ * leg ℓ i ≤ ℓ)

private theorem sum_range_mul_mod (ℓ c : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range (ℓ * c), G (m % ℓ) = c * ∑ x ∈ range ℓ, G x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 hx)]

/-- **Reach of the hub cluster into the legs**: if the edges of the legs `a ≤ c < b`, `b ≤ ℓ`,
are open with probability at most `p₀ < 1`, then on average at most `ℓ / (1 - p₀)` of their
vertices are joined to the hub. -/
theorem sum_bernProb_conn_le (hp : IsBias p) {a b : ℕ} (hb : b ≤ ℓ) {p₀ : ℝ} (hp₀ : p₀ < 1)
    (h : ∀ j : Fin (ℓ ^ 2 + k), a ≤ leg ℓ j → leg ℓ j < b → p j ≤ p₀) :
    ∑ i ∈ legs ℓ k a b, bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} ≤ ℓ / (1 - p₀) := by
  rcases (legs ℓ k a b).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · rw [he, sum_empty]
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hp₀.le)
  have h₀ : 0 ≤ p₀ := (hp i₀).1.trans (h i₀ (mem_legs.1 hi₀).1 (mem_legs.1 hi₀).2)
  set G : ℕ → ℝ := fun m => p₀ ^ (m % ℓ + 1) with hG
  have hpos : ∀ i ∈ legs ℓ k a b,
      bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} ≤ G i := fun i hi => by
    rw [bernProb_conn_succ_zero]
    have hi' := lt_sq_of_mem_legs hb hi
    have hmod : (i : ℕ) + 1 - ℓ * leg ℓ i = (i : ℕ) % ℓ + 1 := by
      have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at hi')
      have hleg : leg ℓ i = (i : ℕ) / ℓ :=
        min_eq_left ((Nat.div_lt_iff_lt_mul hℓ).2 (by rwa [← sq])).le
      rw [hleg]
      have := Nat.mod_add_div (i : ℕ) ℓ
      generalize ℓ * ((i : ℕ) / ℓ) = m at this ⊢
      omega
    calc _ ≤ ∏ _j ∈ ({j | ℓ * leg ℓ i ≤ (j : ℕ) ∧ j ≤ i} : Finset (Fin (ℓ ^ 2 + k))), p₀ :=
          prod_le_prod₀ (fun j _ => (hp j).1) fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj
            have := leg_eq_of_mul_leg_le hj.1 (Fin.le_def.1 hj.2)
            exact h j (this ▸ (mem_legs.1 hi).1) (this ▸ (mem_legs.1 hi).2)
      _ = G i := by rw [prod_const, card_filter_below, hmod]
  calc _ ≤ ∑ i ∈ legs ℓ k a b, G i := sum_le_sum hpos
    _ ≤ ∑ i : Fin (ℓ ^ 2 + k), if (i : ℕ) < ℓ ^ 2 then G i else 0 := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
          simpa using lt_sq_of_mem_legs hb hi) fun i _ _ => by positivity
    _ = ∑ m ∈ range (ℓ * ℓ), G m := by
        rw [Fin.sum_univ_eq_sum_range (fun m => if m < ℓ ^ 2 then G m else 0), sum_range_add,
          ← sq]
        simp only [add_lt_iff_neg_left, Nat.not_lt_zero, ↓reduceIte, sum_const_zero, add_zero]
        exact sum_congr rfl fun m hm => by simp [mem_range.1 hm]
    _ = ℓ * ∑ x ∈ range ℓ, p₀ ^ (x + 1) := sum_range_mul_mod ℓ ℓ fun x => p₀ ^ (x + 1)
    _ ≤ ℓ * (1 / (1 - p₀)) := by
        gcongr
        calc ∑ x ∈ range ℓ, p₀ ^ (x + 1) ≤ ∑ x ∈ range ℓ, p₀ ^ x :=
              sum_le_sum fun x _ => pow_le_pow_of_le_one h₀ hp₀.le (Nat.le_succ x)
          _ ≤ p₀ ^ 0 / (1 - p₀) := by
              rw [range_eq_Ico]
              exact geom_sum_Ico_le_of_lt_one h₀ hp₀
          _ = 1 / (1 - p₀) := by rw [pow_zero]
    _ = ℓ / (1 - p₀) := by rw [mul_one_div]

/-- **Deficit of the hub cluster in the legs**: if the edges of the legs `a ≤ c < b`, `b ≤ ℓ`,
are closed with probability at most `q`, then on average at most `ℓ³ q` of their vertices are cut
from the hub. -/
theorem sum_bernProb_not_conn_le (hp : IsBias p) {a b : ℕ} (hb : b ≤ ℓ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : Fin (ℓ ^ 2 + k), a ≤ leg ℓ j → leg ℓ j < b → 1 - p j ≤ q) :
    ∑ i ∈ legs ℓ k a b, bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} ≤ ℓ ^ 3 * q := by
  calc _ ≤ ∑ _i ∈ legs ℓ k a b, (ℓ * q) := sum_le_sum fun i hi =>
        bernProb_not_conn_le hp (lt_sq_of_mem_legs hb hi) hq fun j hj =>
          h j (hj ▸ (mem_legs.1 hi).1) (hj ▸ (mem_legs.1 hi).2)
    _ = #(legs ℓ k a b) * (ℓ * q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (ℓ ^ 2 : ℕ) * (ℓ * q) := by
        gcongr
        calc #(legs ℓ k a b) ≤ #({i | (i : ℕ) < ℓ ^ 2} : Finset (Fin (ℓ ^ 2 + k))) :=
              card_le_card fun i hi => by simpa using lt_sq_of_mem_legs hb hi
          _ = ℓ ^ 2 := by rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_add_right _ _)]
    _ = ℓ ^ 3 * q := by push_cast; ring

/-- The `k` edges of the last leg contribute at most `k` to a sum of numbers that are at most
`1`. -/
private theorem sum_le_sum_legs_add {f : Fin (ℓ ^ 2 + k) → ℝ} (hf : ∀ i, f i ≤ 1) :
    ∑ i, f i ≤ ∑ i ∈ legs ℓ k 0 ℓ, f i + k := by
  calc ∑ i, f i ≤ ∑ i, ((if i ∈ legs ℓ k 0 ℓ then f i else 0) +
        if ℓ ^ 2 ≤ (i : ℕ) then 1 else 0) := sum_le_sum fun i _ => by
        by_cases hi : i ∈ legs ℓ k 0 ℓ
        · have : ¬ℓ ^ 2 ≤ (i : ℕ) := not_le.2 (lt_sq_of_mem_legs le_rfl hi)
          simp only [hi, this, ↓reduceIte, add_zero, le_refl]
        · have : ℓ ^ 2 ≤ (i : ℕ) := by
            rw [← mem_legs_self_iff, mem_legs]
            simp only [mem_legs, zero_le, true_and, not_lt] at hi
            have := leg_le ℓ i
            omega
          simp only [hi, this, ↓reduceIte, zero_add]
          exact hf i
    _ = ∑ i ∈ legs ℓ k 0 ℓ, f i + k := by
        rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_boole, card_filter_sq_le]

/-- **Mean of the largest cluster, upper bound**: if the edges of the legs of length `ℓ` are open
with probability at most `p₀ < 1`, then `E L₁ ≤ c (1 + ℓ / (1 - p₀) + 2 k)` for the weight `c`. -/
theorem bernExp_topMass_le (hp : IsBias p) (hℓk : ℓ ≤ k) {c : ℝ} (hc : 0 ≤ c) {p₀ : ℝ}
    (hp₀ : p₀ < 1) (h : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) < ℓ ^ 2 → p j ≤ p₀) :
    bernExp p (fun ω => ((pathTree ℓ k).conn ω).topMass (fun _ => c) 1) ≤
      c * (1 + ℓ / (1 - p₀) + 2 * k) := by
  classical
  have hsum : ∑ i : Fin (ℓ ^ 2 + k), bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} ≤
      ℓ / (1 - p₀) + k := by
    calc _ ≤ ∑ i ∈ legs ℓ k 0 ℓ, bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} + k :=
          sum_le_sum_legs_add fun i => bernProb_le_one hp _
      _ ≤ ℓ / (1 - p₀) + k := by
          gcongr
          exact sum_bernProb_conn_le hp le_rfl hp₀ fun j _ hj =>
            h j ((leg_lt_iff le_rfl).1 hj |>.trans_eq (sq ℓ).symm)
  calc _ ≤ bernExp p (fun ω => ((pathTree ℓ k).conn ω).mass (fun _ => c) {0} + k * c) :=
        bernExp_mono hp fun ω => (topMass_one_le hℓk hc ω).trans
          (max_le_add_of_nonneg (Setoid.mass_nonneg (fun _ => hc) _) (by positivity))
    _ = c * (1 + ∑ i : Fin (ℓ ^ 2 + k), bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0}) +
        k * c := by
        rw [bernExp_add, bernExp_const]
        congr 1
        simp only [mass_zero_eq]
        rw [bernExp_const_mul, bernExp_add, bernExp_const, bernExp_finset_sum]
        simp only [bernExp_ite_one]
    _ ≤ c * (1 + (ℓ / (1 - p₀) + k)) + k * c := by gcongr
    _ = _ := by ring

/-- **Mean of the largest cluster, lower bound**: if the edges of the legs of length `ℓ` are
closed with probability at most `q`, then `1 - E L₁ ≤ (ℓ³ q + k) / N` for the equal weights
`1 / N`, `N = ℓ² + k + 1`. -/
theorem one_sub_bernExp_topMass_le (hp : IsBias p) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) < ℓ ^ 2 → 1 - p j ≤ q) :
    1 - bernExp p (fun ω => ((pathTree ℓ k).conn ω).topMass
        (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1) ≤ (ℓ ^ 3 * q + k) / ((ℓ : ℝ) ^ 2 + k + 1) := by
  classical
  have hN : (0 : ℝ) < (ℓ : ℝ) ^ 2 + k + 1 := by positivity
  have hsum : ∑ i : Fin (ℓ ^ 2 + k), bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} ≤
      ℓ ^ 3 * q + k := by
    calc _ ≤ ∑ i ∈ legs ℓ k 0 ℓ, bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} + k :=
          sum_le_sum_legs_add fun i => bernProb_le_one hp _
      _ ≤ ℓ ^ 3 * q + k := by
          gcongr
          exact sum_bernProb_not_conn_le hp le_rfl hq fun j _ hj =>
            h j ((leg_lt_iff le_rfl).1 hj |>.trans_eq (sq ℓ).symm)
  have hE := bernExp_mono hp fun ω => Setoid.mass_le_topMass
    (r := (pathTree ℓ k).conn ω) (w := fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) (k := 1)
    (U := {0}) (by simp)
  simp only [mass_zero_eq] at hE
  rw [bernExp_const_mul, bernExp_add, bernExp_const, bernExp_finset_sum] at hE
  simp only [bernExp_ite_one] at hE
  have hcompl : ∀ i : Fin (ℓ ^ 2 + k), bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} =
      1 - bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} := fun i => by
    rw [← bernProb_compl, Set.compl_ofPred]
    simp only [not_not]
  simp only [hcompl, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hE
  push_cast at hE
  rw [inv_mul_eq_div, div_le_iff₀ hN] at hE
  rw [le_div_iff₀ hN]
  nlinarith [hsum, hE]

/-- **The early good event is likely**: if the edges of the legs `c < A` are closed with
probability at most `q`, its probability is at least
`1 - ∑ (1 - p j) - 8 ℓ³ q / k`, the sum over the edges `j` of the last leg. -/
theorem bernProb_goodLow_ge (hp : IsBias p) (hA : A ≤ ℓ) (hk : 0 < k) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : Fin (ℓ ^ 2 + k), leg ℓ j < A → 1 - p j ≤ q) :
    1 - ∑ j ∈ legs ℓ k ℓ (ℓ + 1), (1 - p j) - 8 * ℓ ^ 3 * q / k ≤
      bernProb p (goodLow ℓ k A) := by
  classical
  set D : (Fin (ℓ ^ 2 + k) → Bool) → ℝ := fun ω =>
    ∑ i ∈ legs ℓ k 0 A, if (pathTree ℓ k).conn ω i.succ 0 then 0 else 1 with hD
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set T : Set (Fin (ℓ ^ 2 + k) → Bool) :=
    {ω | ∀ j : Fin (ℓ ^ 2 + k), ℓ ^ 2 ≤ (j : ℕ) → ω j = true} with hTdef
  have hT : 1 - ∑ j ∈ legs ℓ k ℓ (ℓ + 1), (1 - p j) ≤ bernProb p T := by
    have hc : Tᶜ = ⋃ j ∈ legs ℓ k ℓ (ℓ + 1), {ω | ω j = false} := by
      ext ω
      simp only [hTdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_true,
        Set.mem_iUnion, exists_prop, mem_legs_self_iff]
    have := bernProb_biUnion_le hp (legs ℓ k ℓ (ℓ + 1)) fun j => {ω | ω j = false}
    rw [← hc, bernProb_compl] at this
    simp only [bernProb_eq_false] at this
    linarith
  have hED : bernExp p D =
      ∑ i ∈ legs ℓ k 0 A, bernProb p {ω | ¬(pathTree ℓ k).conn ω i.succ 0} := by
    rw [hD, bernExp_finset_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← bernExp_ite_one]
    exact bernExp_congr p fun ω => by split_ifs <;> simp_all
  have hM : bernProb p {ω | 8 * D ω < k}ᶜ ≤ 8 * ℓ ^ 3 * q / k := by
    have hset : {ω | 8 * D ω < k}ᶜ = {ω | (k : ℝ) / 8 ≤ D ω} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine (bernProb_le_bernExp_div hp (fun ω => sum_nonneg fun i _ => by split_ifs <;> norm_num)
      (by positivity)).trans ?_
    calc bernExp p D / ((k : ℝ) / 8) = 8 * bernExp p D / k := by field_simp
      _ ≤ 8 * (ℓ ^ 3 * q) / k := by
          gcongr
          rw [hED]
          exact sum_bernProb_not_conn_le hp hA hq fun j _ hj => h j hj
      _ = 8 * ℓ ^ 3 * q / k := by ring
  have := sub_le_bernProb_inter hp {ω | 8 * D ω < k} T
  have hgood : goodLow ℓ k A = {ω | 8 * D ω < k} ∩ T := rfl
  rw [hgood]
  linarith

/-- **The late good event is likely**: if the edges of the legs `A ≤ c < ℓ` are open with
probability at most `p₀ < 1`, its probability is at least
`1 - p j₀ - 8 ℓ / ((1 - p₀) k)`, where `j₀ = ℓ²` is the first edge of the last leg. -/
theorem bernProb_goodHigh_ge (hp : IsBias p) (hk : 0 < k) {p₀ : ℝ} (hp₀ : p₀ < 1)
    (h : ∀ j : Fin (ℓ ^ 2 + k), A ≤ leg ℓ j → leg ℓ j < ℓ → p j ≤ p₀)
    (j₀ : Fin (ℓ ^ 2 + k)) (hj₀ : (j₀ : ℕ) = ℓ ^ 2) :
    1 - p j₀ - 8 * ℓ / ((1 - p₀) * k) ≤ bernProb p (goodHigh ℓ k A) := by
  classical
  set R : (Fin (ℓ ^ 2 + k) → Bool) → ℝ := fun ω =>
    ∑ i ∈ legs ℓ k A ℓ, if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0 with hR
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp₀' : 0 < 1 - p₀ := sub_pos.2 hp₀
  set T : Set (Fin (ℓ ^ 2 + k) → Bool) :=
    {ω | ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) = ℓ ^ 2 → ω j = false} with hTdef
  have hT : T = {ω | ω j₀ = false} := by
    ext ω
    exact ⟨fun h => h j₀ hj₀, fun h j hj => by rwa [Fin.ext (hj.trans hj₀.symm)]⟩
  have hER : bernExp p R =
      ∑ i ∈ legs ℓ k A ℓ, bernProb p {ω | (pathTree ℓ k).conn ω i.succ 0} := by
    rw [hR, bernExp_finset_sum]
    exact sum_congr rfl fun i _ => bernExp_ite_one _ _
  have hM : bernProb p {ω | 8 * R ω < k}ᶜ ≤ 8 * ℓ / ((1 - p₀) * k) := by
    have hset : {ω | 8 * R ω < k}ᶜ = {ω | (k : ℝ) / 8 ≤ R ω} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine (bernProb_le_bernExp_div hp (fun ω => sum_nonneg fun i _ => by split_ifs <;> norm_num)
      (by positivity)).trans ?_
    calc bernExp p R / ((k : ℝ) / 8) = 8 * bernExp p R / k := by field_simp
      _ ≤ 8 * (ℓ / (1 - p₀)) / k := by
          gcongr
          rw [hER]
          exact sum_bernProb_conn_le hp le_rfl hp₀ h
      _ = 8 * ℓ / ((1 - p₀) * k) := by field_simp
  have := sub_le_bernProb_inter hp {ω | 8 * R ω < k} T
  have hgood : goodHigh ℓ k A = {ω | 8 * R ω < k} ∩ T := rfl
  rw [hT, bernProb_eq_false] at this
  rw [hgood, hT]
  linarith

end PathTree

end Percolation
