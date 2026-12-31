/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Basic
public import Percolation.Undecidability.Reduction.LinearSound

/-!
# Completeness of the explicit quadratic test

Let `r` be a register for a class of laws, let `P` be an equation that is solvable in positive
integers, and let `(L, Z)` be the pair `r.linearTest S n₀ b g P`. Then a law of the class has
`Z > 0` and `∑ L² < Z²` (`RegisterData.IsFor.exists_linearTest_lt`).

The law makes the leaves independent, with the probabilities `z ^ 2 ^ p` for the powers of the scale
`x` and of the parameters `sᵢ = 1 / kᵢ`, where `k` is the solution, and it stores `kᵢ` in the
register `i`, independently. All forms vanish at it except the rows of the registers, which are
`O(x ^ a Z)`. So a small `x` is enough.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation.RegisterData

variable {r : RegisterData} {S : ChainSizes} {b g n : ℕ}

/-- The values of the leaves at the witness: `z c ^ 2 ^ p` at the leaves of a chain, the complement
at the companion, and the numbers `u`, `v` at the slack leaves. -/
noncomputable def leafValue (b : ℕ) (z : ℕ → ℝ) (u v : ℝ) (q : ℕ × ℕ × ℕ) : ℝ :=
  if q.1 = b + 1 then if q.2.2 = 0 then u else v
  else if q.2.2 = 0 then 1 - z q.1 ^ 2 ^ q.2.1 else z q.1 ^ 2 ^ q.2.1

/-- The values of the leaves lie in the unit interval. -/
private theorem leafValue_mem_Icc {z : ℕ → ℝ} {u v : ℝ} (hz : ∀ c, z c ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (q : ℕ × ℕ × ℕ) :
    leafValue b z u v q ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ : 0 ≤ z q.1 ^ 2 ^ q.2.1 := pow_nonneg (hz _).1 _
  have h₂ : z q.1 ^ 2 ^ q.2.1 ≤ 1 := pow_le_one₀ (hz _).1 (hz _).2
  unfold leafValue
  split_ifs
  exacts [hu, hv, ⟨by linarith, by linarith⟩, ⟨h₁, h₂⟩]

/-- The value of a leaf of a chain. -/
private theorem leafValue_of_mem_bits {z : ℕ → ℝ} {u v : ℝ} {q : ℕ × ℕ × ℕ} (hq : q ∈ S.bits b) :
    leafValue b z u v q = z q.1 ^ 2 ^ q.2.1 := by
  obtain ⟨h₁, -, h₂, -⟩ := ChainSizes.mem_bits.1 hq
  rw [leafValue, ite_eq_right (by omega), ite_eq_right (by omega)]

section Witness

variable {μ : Setoid (Fin n) → ℝ} {z : ℕ → ℝ} {N : ℕ}

/-- **The probabilities at the witness**: the leaves are independent, also of the connection events
of a register. -/
structure LeafLaw (r : RegisterData) (S : ChainSizes) (b : ℕ) (μ : Setoid (Fin n) → ℝ)
    (w : ℕ × ℕ × ℕ → ℝ) : Prop where
  /-- The total mass is one. -/
  nil : connReading μ [] = 1
  /-- The leaves are independent. -/
  leaves {J : List (ℕ × ℕ × ℕ)} : (∀ q ∈ J, S.IsLeaf b q) → J.Nodup →
    connReading μ (r.leafEvent S b J) = (J.map w).prod
  /-- The leaves are independent of a register. -/
  joint {J : List (ℕ × ℕ × ℕ)} : (∀ q ∈ J, S.IsLeaf b q) → J.Nodup → ∀ i < b, ∀ l ∈ r.events,
    connReading μ (r.leafEvent S b J ++ shiftPairs (r.size * i) l) =
      (J.map w).prod * connReading μ (shiftPairs (r.size * i) l)

/-- The leaves of a monomial read it exactly. -/
private theorem LeafLaw.prod_mono {u v : ℝ} {k : ℕ} {m : ℕ → ℕ}
    (hm : ∀ q ∈ S.monoBits b k m, q ∈ S.bits b) :
    ((S.monoBits b k m).map (leafValue b z u v)).prod =
      z 0 ^ k * ∏ i ∈ range b, z (i + 1) ^ m i := by
  rw [← S.prod_monoBits b k m z]
  exact congrArg List.prod (List.map_congr_left fun q hq => leafValue_of_mem_bits (hm q hq))

/-- **The forms that make the leaves independent vanish** at the witness. -/
private theorem LeafLaw.calibrationForms_eq_zero {u v : ℝ}
    (hμ : LeafLaw r S b μ (leafValue b z u v)) (hS₁ : 1 ≤ S.Bx) (hS₂ : 1 ≤ S.Bs) :
    ∀ F ∈ r.calibrationForms S b, F.eval (connReading μ) = 0 := by
  -- the leaves of a position
  have hbudget (c p : ℕ) : 1 ≤ S.budget c p := by
    unfold ChainSizes.budget
    split_ifs <;> omega
  have hleaf {c p a : ℕ} (hc : c ≤ b) (hp : p ≤ S.last c) (ha : a ≤ S.budget c p) :
      S.IsLeaf b (c, p, a) := .inl ⟨hc, hp, ha⟩
  have hw₁ {c p a : ℕ} (hc : c ≤ b) (ha : a ≠ 0) :
      leafValue b z u v (c, p, a) = z c ^ 2 ^ p := by
    rw [leafValue, ite_eq_right (by dsimp only; omega), ite_eq_right ha]
  have hw₀ {c p : ℕ} (hc : c ≤ b) : leafValue b z u v (c, p, 0) = 1 - z c ^ 2 ^ p := by
    rw [leafValue, ite_eq_right (by dsimp only; omega), ite_eq_left rfl]
  have hone {c p a : ℕ} (hc : c ≤ b) (hp : p ≤ S.last c) (ha : a ≤ S.budget c p) :
      connReading μ (r.leafEvent S b [(c, p, a)]) = leafValue b z u v (c, p, a) := by
    rw [hμ.leaves (by simpa using hleaf hc hp ha) (List.nodup_singleton _), List.map_singleton,
      List.prod_singleton]
  simp only [calibrationForms, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    List.forall_mem_map, List.mem_range]
  refine ⟨⟨⟨fun q hq => ?_, fun q hq q' hq' => ?_⟩, fun q hq i hi l hl => ?_⟩, fun c hc p hp => ?_⟩
  · obtain ⟨c, p, a⟩ := q
    obtain ⟨hc, hp, ha, ha'⟩ := ChainSizes.mem_bits.1 hq
    dsimp only at hc hp ha ha'
    constructor
    · rw [eval_meanForm, hone hc hp ha', hone hc hp (hbudget c p), hw₁ hc (by omega),
        hw₁ hc one_ne_zero, sub_self]
    · rw [eval_complForm hμ.nil, hone hc hp (hbudget c p), hone hc hp (Nat.zero_le _),
        hw₁ hc one_ne_zero, hw₀ hc]
      ring
  · obtain ⟨c, p, a⟩ := q
    obtain ⟨c', p', a'⟩ := q'
    obtain ⟨hc, hp, ha, ha'⟩ := ChainSizes.mem_bits.1 hq
    obtain ⟨hc', hp', hb, hb'⟩ := ChainSizes.mem_bits.1 hq'
    dsimp only at hc hp ha ha' hc' hp' hb hb'
    split_ifs with hqq
    · simp
    · rw [List.forall_mem_singleton, eval_gateForm]
      have h₁ {a₁ : ℕ} (h₂ : a₁ ≤ S.budget c p) (hne : (c, p, a₁) ≠ (c', p', a')) :
          connReading μ (r.leafEvent S b [(c, p, a₁)] ++ r.leafEvent S b [(c', p', a')]) =
            leafValue b z u v (c, p, a₁) * leafValue b z u v (c', p', a') := by
        change connReading μ (r.leafEvent S b [(c, p, a₁), (c', p', a')]) = _
        rw [hμ.leaves (by simpa using ⟨hleaf hc hp h₂, hleaf hc' hp' hb'⟩) (by simpa using hne)]
        simp
      rw [h₁ ha' hqq, h₁ (Nat.zero_le _) (by simp only [ne_eq, Prod.mk.injEq]; omega),
        hone hc' hp' hb', hw₁ hc (by omega), hw₀ hc]
      ring
  · obtain ⟨c, p, a⟩ := q
    obtain ⟨hc, hp, ha, ha'⟩ := ChainSizes.mem_bits.1 hq
    dsimp only at hc hp ha ha'
    have h₁ {a₁ : ℕ} (h₂ : a₁ ≤ S.budget c p) := hμ.joint (J := [(c, p, a₁)])
      (by simpa using hleaf hc hp h₂) (List.nodup_singleton _) i hi l hl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h₁
    rw [eval_gateForm, h₁ ha', h₁ (Nat.zero_le _), hw₁ hc (by omega), hw₀ hc]
    ring
  · have hc' : c ≤ b := Nat.le_of_lt_succ hc
    have hbudget₂ : S.budget c p = 2 := ite_eq_left hp
    rw [eval_squareForm, hone hc' hp (hbudget _ _), hw₁ hc' one_ne_zero,
      hμ.leaves (J := [(c, p, 1), (c, p, 2)]) (by
        simpa using ⟨hleaf hc' hp.le (by omega), hleaf hc' hp.le (by omega)⟩) (by simp)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hw₁ hc' one_ne_zero, hw₁ hc' two_ne_zero, pow_succ, pow_mul, sq, sub_self]

end Witness

/-! ### The witness -/

section Complete

variable {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ} {P : PolyList ℕ}

/-- **Independent leaves**: for all values of the leaves in the unit interval and all laws of the
registers some law of the class has independent leaves and registers, without leaks. -/
private theorem IsFor.exists_leafLaw (h : r.IsFor V outer)
    (hn : r.size * b + 1 + S.leafCount b ≤ n) {w : ℕ × ℕ × ℕ → ℝ}
    (hw : ∀ q, w q ∈ Set.Icc (0 : ℝ) 1) {ρ : Fin b → Setoid (Fin r.size) → ℝ}
    (hρ : ∀ i, ρ i ∈ V r.size) : ∃ μ ∈ V n, LeafLaw r S b μ w ∧
      (∀ i < b, leak (outer n) (r.size * i) r.size μ = 0) ∧
        ∀ (i : Fin b), ∀ l ∈ r.events, connReading μ (shiftPairs (r.size * i) l) =
          connReading (ρ i) l := by
  classical
  have hρ₁ (i : Fin b) : ∑ σ, ρ i σ = 1 :=
    PosetLaws.Laws.sum_eq_one_of_mem_closure (h.subset _ (hρ i))
  -- the values of the leaves by their numbers
  let q : ℕ → ℝ := fun j => if hj : ∃ ℓ, S.IsLeaf b ℓ ∧ S.index ℓ = j then w hj.choose else 0
  have hq (j : ℕ) : q j ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [q]
    split_ifs
    exacts [hw _, ⟨le_rfl, zero_le_one⟩]
  have hqw {ℓ : ℕ × ℕ × ℕ} (hℓ : S.IsLeaf b ℓ) : q (S.index ℓ) = w ℓ := by
    have hj : ∃ ℓ', S.IsLeaf b ℓ' ∧ S.index ℓ' = S.index ℓ := ⟨ℓ, hℓ, rfl⟩
    simp only [q]
    rw [dite_eq_left hj]
    exact congrArg w (S.index_injOn b hj.choose_spec.1 hℓ hj.choose_spec.2)
  have hnd {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, S.IsLeaf b q) (hJ' : J.Nodup) :
      (J.map S.index).Nodup :=
    hJ'.map_on fun ℓ hℓ ℓ' hℓ' e => S.index_injOn b (hJ ℓ hℓ) (hJ ℓ' hℓ') e
  have hlt {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, S.IsLeaf b q) :
      ∀ j ∈ J.map S.index, j < S.leafCount b :=
    List.forall_mem_map.2 fun ℓ hℓ => ChainSizes.index_lt (hJ ℓ hℓ)
  have hprod {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, S.IsLeaf b q) :
      ((J.map S.index).map q).prod = (J.map w).prod := by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun ℓ hℓ => hqw (hJ ℓ hℓ))
  have hlabels : ∀ l ∈ r.events, ∀ e ∈ l, e.1 < r.size ∧ e.2 < r.size := fun l hl => by
    obtain ⟨p, hp, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact h.labels p hp m hm
  refine ⟨witnessLaw (layoutMap hn) (fun j : Fin (S.leafCount b) => q j) ρ,
    h.joint _ (q := fun j : Fin (S.leafCount b) => q j) (fun j => hq j) hρ, ⟨?_, ?_, ?_⟩,
      fun i hi => leak_witness hn q (h.outer_le n) ⟨i, hi⟩,
        fun i l hl => connReading_witness_shiftPairs hn q hρ₁ i (hlabels l hl)⟩
  · simpa [leafPairs] using connReading_witness_leafPairs hn q hρ₁ List.nodup_nil (by simp)
  · intro J hJ hJ'
    exact (connReading_witness_leafPairs hn q hρ₁ (hnd hJ hJ') (hlt hJ)).trans (hprod hJ)
  · intro J hJ hJ' i hi l hl
    rw [connReading_witness_shiftPairs hn q hρ₁ ⟨i, hi⟩ (hlabels l hl), ← hprod hJ]
    exact connReading_witness hn q hρ₁ (hnd hJ hJ') (hlt hJ) ⟨i, hi⟩ (hlabels l hl)

/-- **Completeness of the quadratic test**: if an equation is solvable in positive integers, then at
a law of the class the signal `Z` of its pair `(L, Z)` is positive, and the sum of the squares of
the forms of `L` is less than `Z²`. -/
theorem IsFor.exists_linearTest_lt (h : r.IsFor V outer) (hS : Fits r S g)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (hn : r.size * b + 1 + S.leafCount b ≤ n) (hsol : P.HasPosRoot) :
    ∃ μ ∈ V n, 0 < (r.linearTest S (outer n) b g P).2.eval (connReading μ) ∧
      ((r.linearTest S (outer n) b g P).1.map fun F => F.eval (connReading μ) ^ 2).sum <
        (r.linearTest S (outer n) b g P).2.eval (connReading μ) ^ 2 := by
  obtain ⟨k, hk, h₀⟩ := (PolyList.hasPosRoot_iff ℝ).1 hsol
  set a := r.scaleExp g
  have ha : a ≠ 0 := by simp only [a, scaleExp]; omega
  set N := r.scaleFactor g (P.coeffSum + 1)
  have hN : 1 ≤ N := by simp only [N, scaleFactor]; omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  choose C T₁ hT₁ hwit using fun i : Fin b => h.witness (k i) (hk i)
  set K : ℝ := ∑ i, max (C i) 0
  have hK : 0 ≤ K := sum_nonneg fun i _ => le_max_right _ _
  have hCK (i : Fin b) : C i ≤ K := (le_max_left _ _).trans
    (single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _) (mem_univ i))
  -- the parameters
  set s : ℕ → ℝ := fun i => (k i : ℝ)⁻¹
  have hs (i : ℕ) : s i ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, Nat.cast_inv_le_one _⟩
  have hs₀ (i : ℕ) : 0 < s i := inv_pos.2 (Nat.cast_pos.2 (hk i))
  have hprod : 0 < ∏ i ∈ range b, s i := prod_pos fun i _ => hs₀ i
  have hprod₁ : ∏ i ∈ range b, s i ≤ 1 := prod_le_one₀ (fun i _ => (hs i).1) fun i _ => (hs i).2
  -- the scale
  set H : ℝ := ((r.penalty S b : ℕ) : ℝ)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  obtain ⟨x, hx, hxa, hxT, hxK⟩ := exists_small_scale (lt_min (inv_pos.2 hN') hprod) hT₁ ha ha
    ((r.linearForms S (outer n) b g P).length * (H * K) ^ 2)
  obtain ⟨hxN, hxs⟩ := lt_min_iff.1 hxa
  have hN₁ : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
  choose ρ hρ hrows using fun i : Fin b => hwit i (x ^ a) (pow_pos hx a) (hxT i)
  -- the witness
  set z : ℕ → ℝ := fun c => if c = 0 then x else s (c - 1)
  have hz₀ : z 0 = x := rfl
  have hz (i : ℕ) : z (i + 1) = s i := rfl
  have hz₁ (c : ℕ) : z c ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [z]
    split_ifs
    exacts [⟨hx.le, hxN.le.trans hN₁⟩, hs _]
  obtain ⟨μ, hμ, hw, hleak, hreg⟩ := h.exists_leafLaw hn (w := leafValue b z ((N : ℝ)⁻¹ - x)
    (∏ i ∈ range b, s i - x)) (leafValue_mem_Icc hz₁
      ⟨sub_nonneg.2 hxN.le, (sub_le_self _ hx.le).trans hN₁⟩
      ⟨sub_nonneg.2 hxs.le, (sub_le_self _ hx.le).trans hprod₁⟩) hρ
  have hmono {j : ℕ} {m : ℕ → ℕ} (hj : j ≤ a * r.order) (hm : ∀ i, m i < (S.Bs + 1) * 2 ^ S.Ls) :
      ∀ q ∈ S.monoBits b j m, q ∈ S.bits b :=
    ChainSizes.monoBits_subset fun c _ => hS.exponent_lt hj hm c
  have hread {j : ℕ} {m : ℕ → ℕ} (hj : j ≤ a * r.order) (hm : ∀ i, m i < (S.Bs + 1) * 2 ^ S.Ls) :
      connReading μ (r.leafEvent S b (S.monoBits b j m)) =
        x ^ j * ∏ i ∈ range b, s i ^ m i := by
    rw [hw.leaves (fun q hq => ChainSizes.isLeaf_of_mem_bits (hmono hj hm q hq))
      (S.nodup_monoBits b j m), LeafLaw.prod_mono (hmono hj hm)]
    simp only [hz, hz₀]
  refine ⟨μ, hμ, ?_⟩
  have hZ : (r.linearTest S (outer n) b g P).2.eval (connReading μ) = (x ^ a) ^ r.order := by
    change (r.signalForm S b g).eval _ = _
    rw [eval_signalForm, hread le_rfl fun _ => zero_lt_one.trans hS.one]
    simp only [pow_zero, prod_const_one, mul_one, pow_mul, a]
  rw [hZ]
  refine ⟨pow_pos (pow_pos hx _) _, ?_⟩
  change (((r.linearForms S (outer n) b g P).map (LinForm.smul (r.penalty S b))).map
    fun F => F.eval (connReading μ) ^ 2).sum < _
  have hlt := sum_sq_lt_of_abs_le (l := (r.linearForms S (outer n) b g P).map fun F =>
    H * F.eval (connReading μ)) (K := H * K) (y := x ^ a) (z := (x ^ a) ^ r.order)
      (pow_pos (pow_pos hx _) _) (List.forall_mem_map.2 fun F hF => ?_)
        (by rwa [List.length_map])
  · simpa only [List.map_map, Function.comp_def, LinForm.eval_smul, Int.cast_natCast] using hlt
  rw [abs_mul, abs_of_nonneg hH, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hH
  revert F
  -- all forms vanish except the rows
  have hzero {y : ℝ} (hy : y = 0) : |y| ≤ K * (x ^ a * (x ^ a) ^ r.order) := by
    rw [hy, abs_zero]
    positivity
  have hleaf (c p e : ℕ) (hq : S.IsLeaf b (c, p, e)) :
      connReading μ (r.leafEvent S b [(c, p, e)]) =
        leafValue b z ((N : ℝ)⁻¹ - x) (∏ i ∈ range b, s i - x) (c, p, e) := by
    rw [hw.leaves (by simpa using hq) (List.nodup_singleton _), List.map_singleton,
      List.prod_singleton]
  have hx' : connReading μ (r.leafEvent S b [(0, 0, 1)]) = x := by
    have h₁ : (0, 0, 1) ∈ S.bits b :=
      ChainSizes.mem_bits.2 ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, by
        have := hS.leaf_scale
        simp only [ChainSizes.budget, ite_true]
        split_ifs <;> omega⟩
    rw [hleaf _ _ _ (ChainSizes.isLeaf_of_mem_bits h₁), leafValue_of_mem_bits h₁, hz₀, pow_zero,
      pow_one]
  have hu : connReading μ (r.leafEvent S b [(b + 1, 0, 0)]) = (N : ℝ)⁻¹ - x := by
    rw [hleaf _ _ _ (.inr ⟨rfl, rfl, Nat.zero_le _⟩)]
    simp [leafValue]
  have hv : connReading μ (r.leafEvent S b [(b + 1, 0, 1)]) = ∏ i ∈ range b, s i - x := by
    rw [hleaf _ _ _ (.inr ⟨rfl, rfl, le_rfl⟩)]
    simp [leafValue]
  simp only [linearForms, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, List.forall_mem_flatMap, List.mem_range,
    List.forall_mem_map]
  refine ⟨⟨fun F hF => hzero (hw.calibrationForms_eq_zero hS.leaf_scale hS.leaf_param F hF),
    hzero ?_, hzero ?_, hzero ?_⟩, fun i hi => ⟨hzero ?_, fun q hq => ?_⟩⟩
  · rw [eval_scaleForm hw.nil, hx', hu]
    change (N : ℝ) * x + N * ((N : ℝ)⁻¹ - x) - 1 = 0
    field_simp
    ring
  · rw [eval_prodForm, hx', hv, hread (Nat.zero_le _) fun _ => hS.one]
    simp only [pow_zero, one_mul, pow_one]
    ring
  · have h₁ : (r.equationForm S b g P).eval (connReading μ) = recipValue b g P s := by
      rw [eval_equationForm]
      refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
      rw [hread (Nat.zero_le _) fun j => (Nat.sub_le _ _).trans_lt hS.equation, pow_zero, one_mul]
    rw [h₁, recipValue_eq hP hg fun i _ => (hs₀ i).ne']
    simp only [s, inv_inv, h₀, mul_zero]
  · rw [eval_leakForm]
    exact hleak i hi
  · -- a row is its weight times its value in the register
    have hTq : r.scaleExp g * (r.order - q.2) + r.scaleExp g * q.2 = a * r.order := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (h.order_le q hq)]
    have h₁ : (r.rowForm S b g i q).eval (connReading μ) = (x ^ a) ^ (r.order - q.2) *
        q.1.value (k i : ℝ)⁻¹ (x ^ a) (connReading (ρ ⟨i, hi⟩)) := by
      rw [eval_rowForm, RegisterRow.value, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      have hl : m.2 ∈ r.events := List.mem_flatMap.2 ⟨q, hq, List.mem_map_of_mem hm⟩
      have hj : r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2 ≤ a * r.order := by
        rw [← hTq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.scale_le q hq m hm)) _
      have hm' (j : ℕ) : (if j = i then m.1.2.1 else 0) < (S.Bs + 1) * 2 ^ S.Ls := by
        split_ifs
        · exact (h.degree_le q hq m hm).trans_lt hS.degree
        · exact zero_lt_one.trans hS.one
      rw [hw.joint (fun q hq => ChainSizes.isLeaf_of_mem_bits (hmono hj hm' q hq))
        (S.nodup_monoBits b _ _) i hi _ hl, LeafLaw.prod_mono (hmono hj hm'),
        hreg ⟨i, hi⟩ _ hl, prod_eq_single_of_mem i (mem_range.2 hi) fun j _ hj => by
          rw [ite_eq_right hj, pow_zero], ite_eq_left rfl, hz₀, hz, pow_add, pow_mul, pow_mul]
      ring
    rw [h₁, abs_mul, abs_of_pos (pow_pos (pow_pos hx _) _)]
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

end Percolation.RegisterData
