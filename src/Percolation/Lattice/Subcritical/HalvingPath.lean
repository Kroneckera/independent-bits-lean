/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Arm
public import Percolation.Tools.Topology.EqualDivision

/-!
# Halving a connection of the lattice

Outline: `GUIDE.md` §12.6.

An open path from `0` to `2 x` can be cut at `d` of its sites into `d + 1` pieces such that the
increments of the even pieces and those of the odd pieces have the same sum, up to a bounded error
(`Percolation.exists_halving_lattice_path`, the equal division of a path). The pieces use disjoint
sets of open bonds. So the van den Berg–Kesten inequality bounds the probability of such a path by
the product of the connection probabilities of the pieces, and Harris' inequality bounds the
products over the even and over the odd pieces by `τ(0, x)`, up to a power of `p`.

* `Lattice.exists_halving_of_conn`: the cut sites for a connection of `0` with `2 x`.
* `Lattice.pow_mul_twoPoint_two_nsmul_le`: **halving inequality**, for all `p` and all radii `n`:
  `p ^ d τ(0, 2 x) ≤ π(n) + (2 n + 1) ^ (d ^ 2) τ(0, x) ^ 2`, where `π(n)` is the one-arm
  probability.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-- Moving the end of a connection costs at most the probability of a shortest path. -/
theorem pow_oneNorm_sub_mul_twoPoint_le (p : unitInterval) (x y : Site d) :
    (p : ℝ) ^ oneNorm (y - x) * twoPoint p 0 y ≤ twoPoint p 0 x := by
  rw [← oneNorm_neg, neg_sub, mul_comm]
  calc _ ≤ twoPoint p 0 y * twoPoint p 0 (x - y) :=
        mul_le_mul_of_nonneg_left (pow_oneNorm_le_twoPoint p _) (twoPoint_nonneg p _ _)
    _ ≤ twoPoint p 0 x := (twoPoint_mul_le p _ _).trans_eq (by rw [add_sub_cancel])

/-- **Halving a connection**: if `0` is connected to `2 x`, then there are sites
`0 = w 0, w 1, …, w (d + 1) = 2 x` in the cluster of `0`, joined in a row by disjoint connections,
such that the increments of the even pieces have the sum `x` up to an error of `ℓ¹` norm at most
`d / 2`, and so have the increments of the odd pieces. -/
theorem exists_halving_of_conn {ω : Bond d → Bool} {x : Site d}
    (h : (network d).conn ω 0 (2 • x)) :
    ∃ w : Fin (d + 2) → Site d, w 0 = 0 ∧ w (Fin.last _) = 2 • x ∧
      (∀ j, (network d).conn ω 0 (w j)) ∧
      ω ∈ boxAll (fun j : Fin (d + 1) => {ω | (network d).conn ω (w j.castSucc) (w j.succ)}) ∧
      2 * oneNorm (∑ j : Fin (d + 1) with Even j.val, (w j.succ - w j.castSucc) - x) ≤ d ∧
      2 * oneNorm (∑ j : Fin (d + 1) with ¬Even j.val, (w j.succ - w j.castSucc) - x) ≤ d := by
  obtain ⟨n, v, e, h0, hn, he, hv⟩ := Network.exists_path_of_conn h
  obtain ⟨c, hc, hc0, hcn, heven, hodd⟩ := exists_halving_lattice_path (n := n) v fun k hk => by
    have := oneNorm_sub_le_one_of_mem (hv ⟨k, hk⟩).2.1 (hv ⟨k, hk⟩).2.2
    rw [← Nat.cast_le (α := ℤ)] at this
    simpa [oneNorm] using this
  -- the sums of `exists_halving_lattice_path` as `ℓ¹` norms
  have key : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ i, |2 * ∑ j ∈ range (d + 1) with P j, (v (c (j + 1)) i - v (c j) i) - (v n i - v 0 i)| ≤ d →
      2 * oneNorm (∑ j : Fin (d + 1) with P j.val, (v (c (j + 1)) - v (c j)) - x) ≤ d := by
    intro P _ hP
    rw [← Nat.cast_le (α := ℤ)]
    refine le_of_eq_of_le ?_ hP
    rw [oneNorm, Nat.cast_mul, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hsum : (∑ j : Fin (d + 1) with P j.val, (v (c (j + 1)) - v (c j))) i =
        ∑ j ∈ range (d + 1) with P j, (v (c (j + 1)) i - v (c j) i) := by
      rw [Finset.sum_apply, sum_filter, sum_filter, sum_range]
      rfl
    rw [Pi.sub_apply, hsum, h0, hn, Nat.cast_natAbs, Int.cast_id, Nat.cast_two, ← abs_two,
      ← abs_mul, abs_two, mul_sub]
    simp
  have hbox := Network.mem_boxAll_conn_of_path he hv hc hcn.le
  refine ⟨fun j => v (c j), by simp [hc0, h0], by simp [hcn, hn], ?_, hbox, key Even heven,
    key (¬Even ·) hodd⟩
  refine Fin.induction (by simp [hc0, h0]) fun j ih => ?_
  exact ((network d).conn ω).trans' ih (hbox.choose_spec.2 j).mem

/-- The cut sites of `Lattice.exists_halving_of_conn` inside the box of radius `n`. -/
private def cutSites (n : ℕ) (x : Site d) : Finset (Fin (d + 2) → Site d) :=
  Fintype.piFinset (Fin.cons {0} (Fin.snoc (α := fun _ => Finset (Site d)) (fun _ => box d n)
    {2 • x}))

private theorem card_cutSites (n : ℕ) (x : Site d) :
    (cutSites n x).card = (2 * n + 1) ^ d ^ 2 := by
  rw [cutSites, Fintype.card_piFinset, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [card_box, ← pow_mul, sq]

/-- The van den Berg–Kesten and Harris inequalities for the pieces of a halved connection. -/
private theorem pow_mul_measureReal_boxAll_le (p : unitInterval) (x : Site d)
    (w : Fin (d + 2) → Site d)
    (heven : 2 * oneNorm (∑ j : Fin (d + 1) with Even j.val, (w j.succ - w j.castSucc) - x) ≤ d)
    (hodd : 2 * oneNorm (∑ j : Fin (d + 1) with ¬Even j.val, (w j.succ - w j.castSucc) - x) ≤ d) :
    (p : ℝ) ^ d * (law d p).real
      (boxAll fun j : Fin (d + 1) => {ω | (network d).conn ω (w j.castSucc) (w j.succ)}) ≤
        twoPoint p 0 x ^ 2 := by
  set y := ∑ j : Fin (d + 1) with Even j.val, (w j.succ - w j.castSucc)
  set z := ∑ j : Fin (d + 1) with ¬Even j.val, (w j.succ - w j.castSucc)
  have h1 : (law d p).real
      (boxAll fun j : Fin (d + 1) => {ω | (network d).conn ω (w j.castSucc) (w j.succ)}) ≤
        twoPoint p 0 y * twoPoint p 0 z := by
    refine ((network d).bernMeasure_boxAll_conn_le_prod (fun _ => p) _ _).trans ?_
    rw [← prod_filter_mul_prod_filter_not univ fun j : Fin (d + 1) => Even j.val]
    exact mul_le_mul (prod_twoPoint_le p _ _ _) (prod_twoPoint_le p _ _ _)
      (prod_nonneg fun _ _ => twoPoint_nonneg p _ _) (twoPoint_nonneg p _ _)
  have h2 : (p : ℝ) ^ d ≤ (p : ℝ) ^ oneNorm (y - x) * (p : ℝ) ^ oneNorm (z - x) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one p.property.1 p.property.2 (by omega)
  calc _ ≤ ((p : ℝ) ^ oneNorm (y - x) * (p : ℝ) ^ oneNorm (z - x)) *
          (twoPoint p 0 y * twoPoint p 0 z) :=
        mul_le_mul h2 h1 measureReal_nonneg (by have := p.property.1; positivity)
    _ = ((p : ℝ) ^ oneNorm (y - x) * twoPoint p 0 y) *
          ((p : ℝ) ^ oneNorm (z - x) * twoPoint p 0 z) := by ring
    _ ≤ twoPoint p 0 x * twoPoint p 0 x :=
        mul_le_mul (pow_oneNorm_sub_mul_twoPoint_le p _ _) (pow_oneNorm_sub_mul_twoPoint_le p _ _)
          (mul_nonneg (pow_nonneg p.property.1 _) (twoPoint_nonneg p _ _)) (twoPoint_nonneg p _ _)
    _ = _ := (sq _).symm

/-- **Halving inequality**: either `0` is connected to the sphere of radius `n`, or a path from `0`
to `2 x` is cut at `d` sites of the box of radius `n` into connections with the displacement `x` in
both classes of pieces. The inequality holds for all biases and all radii. -/
theorem pow_mul_twoPoint_two_nsmul_le (p : unitInterval) (n : ℕ) (x : Site d) :
    (p : ℝ) ^ d * twoPoint p 0 (2 • x) ≤
      armProb d p n + (2 * n + 1) ^ d ^ 2 * twoPoint p 0 x ^ 2 := by
  classical
  let A (w : Fin (d + 2) → Site d) : Set (Bond d → Bool) :=
    boxAll fun j : Fin (d + 1) => {ω | (network d).conn ω (w j.castSucc) (w j.succ)}
  let W := (cutSites n x).filter fun w =>
    2 * oneNorm (∑ j : Fin (d + 1) with Even j.val, (w j.succ - w j.castSucc) - x) ≤ d ∧
      2 * oneNorm (∑ j : Fin (d + 1) with ¬Even j.val, (w j.succ - w j.castSucc) - x) ≤ d
  have hsub : {ω | (network d).conn ω 0 (2 • x)} ⊆
      {ω | ∃ y ∈ sphere d n, (network d).conn ω 0 y} ∪ ⋃ w ∈ W, A w := fun ω hω => by
    obtain ⟨w, hw0, hwn, hconn, hbox, heven, hodd⟩ := exists_halving_of_conn hω
    by_cases hw : ∀ j, w j ∈ box d n
    · refine .inr (Set.mem_biUnion (x := w) (mem_filter.2 ⟨?_, heven, hodd⟩) hbox)
      refine Fintype.mem_piFinset.2 (Fin.cases (by simp [hw0]) (Fin.lastCases ?_ fun j => ?_))
      · simpa using hwn
      · simpa using hw j.castSucc.succ
    · push Not at hw
      obtain ⟨j, hj⟩ := hw
      rw [mem_box, not_le] at hj
      exact .inl (exists_mem_sphere_of_conn (hconn j) hj.le)
  have hp : (p : ℝ) ^ d ≤ 1 := pow_le_one₀ p.property.1 p.property.2
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ d := pow_nonneg p.property.1 _
  calc (p : ℝ) ^ d * twoPoint p 0 (2 • x)
      ≤ (p : ℝ) ^ d * (armProb d p n + ∑ w ∈ W, (law d p).real (A w)) := by
        refine mul_le_mul_of_nonneg_left ?_ hp0
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans
            (add_le_add_right (measureReal_biUnion_finset_le _ _) _))
    _ = (p : ℝ) ^ d * armProb d p n + ∑ w ∈ W, (p : ℝ) ^ d * (law d p).real (A w) := by
        rw [mul_add, mul_sum]
    _ ≤ armProb d p n + ∑ w ∈ W, twoPoint p 0 x ^ 2 := by
        refine add_le_add (mul_le_of_le_one_left measureReal_nonneg hp) (sum_le_sum fun w hw => ?_)
        have hw := (mem_filter.1 hw).2
        exact pow_mul_measureReal_boxAll_le p x w hw.1 hw.2
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _
        exact_mod_cast (card_filter_le _ _).trans_eq (card_cutSites n x)

end Percolation.Lattice
