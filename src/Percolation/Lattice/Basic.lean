/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Norms

/-!
# The two-point function of bond percolation on `ℤ^d`

Outline: `GUIDE.md` §12.1.

Basic properties of `Lattice.twoPoint p x y`, the probability `τ_p(x, y)` that the sites `x` and `y`
are connected.

* `Lattice.graph d`: the nearest-neighbour graph of `ℤ^d`.
* Symmetries of the lattice: translations (`twoPoint_add_left`, `twoPoint_eq_zero_sub`) and the
  permutations and reflections of the coordinates, `Lattice.signedPerm σ ε`
  (`twoPoint_signedPerm`, `twoPoint_perm`). Each of them comes with the relation
  between the clusters (`conn_add_left`, `conn_signedPerm`) and with the invariance of the law
  (`measurePreserving_add_left`, `measurePreserving_signedPerm`).
* `twoPoint_mul_le`: `τ(0, x) τ(0, y) ≤ τ(0, x + y)`, a case of Harris' inequality;
  `prod_twoPoint_le`: the same for finitely many connections in a row.
* `pow_oneNorm_le_twoPoint`: `p ^ ‖x‖₁ ≤ τ(0, x)`; in particular `twoPoint_pos`.
* `one_sub_pow_le_one_sub_twoPoint`, `twoPoint_le_two_mul`: a site is isolated with probability at
  least `(1 - p) ^ (2 d)`, and it has an open bond with probability at most `2 d p`.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {p q : unitInterval}

/-! ### The nearest-neighbour graph -/

/-- The nearest-neighbour graph of `ℤ^d`. -/
def graph (d : ℕ) : SimpleGraph (Site d) := (network d).openGraph fun _ => true

/-- Two sites are neighbours when they differ by a coordinate step. -/
theorem graph_adj {x y : Site d} : (graph d).Adj x y ↔ ∃ i, y = x + step i ∨ x = y + step i := by
  rw [graph, Network.openGraph_adj, Network.joins_iff]
  constructor
  · rintro ⟨hne, ⟨z, i⟩, -, hx, hy⟩
    simp only [network, Network.members_cayley, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl hne, ⟨i, .inl rfl⟩, ⟨i, .inr rfl⟩, absurd rfl hne]
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨by simp [step_ne_zero], (x, i), rfl, by simp [network], by simp [network]⟩
    · exact ⟨by simp [step_ne_zero], (y, i), rfl, by simp [network], by simp [network]⟩

/-- A site and its translate by a coordinate step are neighbours. -/
theorem adj_add_step (x : Site d) (i : Fin d) : (graph d).Adj x (x + step i) :=
  graph_adj.2 ⟨i, .inl rfl⟩

/-- Translations preserve the nearest-neighbour graph. -/
theorem graph_adj_add_right {x y : Site d} (h : (graph d).Adj x y) (z : Site d) :
    (graph d).Adj (x + z) (y + z) := by
  obtain ⟨i, rfl | rfl⟩ := graph_adj.1 h
  exacts [graph_adj.2 ⟨i, .inl (add_right_comm _ _ _)⟩,
    graph_adj.2 ⟨i, .inr (add_right_comm _ _ _)⟩]

/-- Two neighbours in `ℤ^d` are the ends of a bond. -/
theorem exists_members_eq_of_adj {x y : Site d} (h : (graph d).Adj x y) :
    ∃ e, (network d).members e = {x, y} := by
  obtain ⟨i, rfl | rfl⟩ := graph_adj.1 h
  exacts [⟨(x, i), rfl⟩, ⟨(y, i), Finset.pair_comm _ _⟩]

/-! ### Connection probabilities -/

/-- Unfolding of `Lattice.law`. -/
theorem law_def (d : ℕ) (p : unitInterval) : law d p = bernMeasure fun _ => p :=
  rfl

/-- Unfolding of `Lattice.twoPoint`. -/
theorem twoPoint_def (p : unitInterval) (x y : Site d) :
    twoPoint p x y = (law d p).real {ω | (network d).conn ω x y} :=
  rfl

/-- The two-point function is nonnegative. -/
theorem twoPoint_nonneg (p : unitInterval) (x y : Site d) : 0 ≤ twoPoint p x y :=
  (network d).connProb_nonneg _ x y

/-- The two-point function is at most `1`. -/
theorem twoPoint_le_one (p : unitInterval) (x y : Site d) : twoPoint p x y ≤ 1 :=
  (network d).connProb_le_one _ x y

/-- The two-point function on the diagonal. -/
@[simp]
theorem twoPoint_self (p : unitInterval) (x : Site d) : twoPoint p x x = 1 :=
  (network d).connProb_self _ x

/-- The two-point function is symmetric. -/
theorem twoPoint_comm (p : unitInterval) (x y : Site d) : twoPoint p x y = twoPoint p y x :=
  (network d).connProb_comm _ x y

/-- The two-point function increases with the bias. -/
theorem twoPoint_mono (h : p ≤ q) (x y : Site d) : twoPoint p x y ≤ twoPoint q x y :=
  (network d).connProb_mono (fun _ => h) x y

/-- **Harris' inequality** for the two-point function. -/
theorem twoPoint_mul_twoPoint_le (p : unitInterval) (x y z : Site d) :
    twoPoint p x y * twoPoint p y z ≤ twoPoint p x z :=
  (network d).connProb_mul_connProb_le _ x y z

/-! ### Translations -/

/-- The clusters of a translated configuration are the translates of the clusters. -/
theorem conn_add_left (a : Site d) (ω : Bond d → Bool) (x y : Site d) :
    (network d).conn ω (a + x) (a + y) ↔ (network d).conn (fun e => ω (a + e.1, e.2)) x y :=
  Network.conn_cayley_add_left a step ω x y

/-- The law of percolation is invariant under translations. -/
theorem measurePreserving_add_left (p : unitInterval) (a : Site d) :
    MeasurePreserving (fun (ω : Bond d → Bool) (e : Bond d) => ω (a + e.1, e.2))
      (law d p) (law d p) :=
  Network.measurePreserving_cayley_add_left (fun _ => p) a

/-- The two-point function is invariant under translations. -/
@[simp]
theorem twoPoint_add_left (p : unitInterval) (a x y : Site d) :
    twoPoint p (a + x) (a + y) = twoPoint p x y :=
  Network.connProb_cayley_add_left step (fun _ => p) a x y

/-- The two-point function depends only on the difference of the sites. -/
theorem twoPoint_eq_zero_sub (p : unitInterval) (x y : Site d) :
    twoPoint p x y = twoPoint p 0 (y - x) := by
  simpa using (twoPoint_add_left p x 0 (y - x))

/-- The two-point function `τ(0, x)` is even. -/
@[simp]
theorem twoPoint_zero_neg (p : unitInterval) (x : Site d) :
    twoPoint p 0 (-x) = twoPoint p 0 x := by
  rw [twoPoint_comm, twoPoint_eq_zero_sub, zero_sub, neg_neg]

/-- **Supermultiplicativity** of the two-point function: `τ(0, x) τ(0, y) ≤ τ(0, x + y)`. -/
theorem twoPoint_mul_le (p : unitInterval) (x y : Site d) :
    twoPoint p 0 x * twoPoint p 0 y ≤ twoPoint p 0 (x + y) := by
  have h := twoPoint_mul_twoPoint_le p 0 x (x + y)
  rwa [twoPoint_eq_zero_sub p x (x + y), add_sub_cancel_left] at h

/-- **Harris' inequality** for finitely many connections in a row: the product of the connection
probabilities is at most the connection probability of the sum of the displacements. -/
theorem prod_twoPoint_le (p : unitInterval) {J : Type*} (s : Finset J) (u v : J → Site d) :
    ∏ j ∈ s, twoPoint p (u j) (v j) ≤ twoPoint p 0 (∑ j ∈ s, (v j - u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, twoPoint_eq_zero_sub p (u a)]
    exact (mul_le_mul_of_nonneg_left ih (twoPoint_nonneg p _ _)).trans (twoPoint_mul_le p _ _)

/-- The powers of `τ(0, x)` bound the two-point function at the multiples of `x`. -/
theorem twoPoint_pow_le_nsmul (p : unitInterval) (x : Site d) (n : ℕ) :
    twoPoint p 0 x ^ n ≤ twoPoint p 0 (n • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (mul_le_mul_of_nonneg_right ih (twoPoint_nonneg p 0 x)).trans (twoPoint_mul_le p _ x)

/-! ### Permutations and reflections of the coordinates -/

/-- The symmetry of `ℤ^d` that moves the coordinate `σ⁻¹ i` to the place `i` and multiplies it by
the sign `ε i`. -/
def signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : Site d ≃+ Site d where
  toFun x i := ε i * x (σ.symm i)
  invFun x i := ε (σ i) * x (σ i)
  left_inv x := funext fun i => by simp [← mul_assoc, ← Units.val_mul]
  right_inv x := funext fun i => by simp [← mul_assoc, ← Units.val_mul]
  map_add' x y := funext fun i => by simp [mul_add]

/-- The coordinates of the image under a signed permutation. -/
@[simp]
theorem signedPerm_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d) (i : Fin d) :
    signedPerm σ ε x i = ε i * x (σ.symm i) :=
  rfl

/-- Signed permutations preserve the sup norm. -/
@[simp]
theorem supNorm_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d) :
    supNorm (signedPerm σ ε x) = supNorm x := by
  refine eq_of_forall_ge_iff fun n => ?_
  simp only [supNorm_le_iff, signedPerm_apply, Int.natAbs_mul, Int.units_natAbs, one_mul]
  exact σ.symm.forall_congr_right (q := fun i => (x i).natAbs ≤ n)

/-- The image of a step under a signed permutation. -/
theorem signedPerm_step (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (i : Fin d) :
    signedPerm σ ε (step i) = (ε (σ i) : ℤ) • step (σ i) := by
  ext j
  by_cases h : j = σ i
  · subst h
    simp
  · have h' : σ.symm j ≠ i := fun h' => h (by simp [← h'])
    simp [step_of_ne h, step_of_ne h']

/-- The bond onto which a signed permutation carries a bond. If the sign of the direction is `-1`,
the first end of the image is the image of the second end. -/
def signedPermBond (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : Bond d ≃ Bond d where
  toFun e := (signedPerm σ ε e.1 - (if ε (σ e.2) = 1 then 0 else step (σ e.2)), σ e.2)
  invFun e := ((signedPerm σ ε).symm (e.1 + if ε e.2 = 1 then 0 else step e.2), σ.symm e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- A signed permutation carries the ends of a bond to the ends of its image. -/
theorem signedPerm_mem_members (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (e : Bond d)
    (v : Site d) : signedPerm σ ε v ∈ (network d).members (signedPermBond σ ε e) ↔
      v ∈ (network d).members e := by
  have h : (network d).members (signedPermBond σ ε e) =
      ((network d).members e).map (signedPerm σ ε).toEquiv.toEmbedding := by
    simp only [members_network, Finset.map_insert, Finset.map_singleton, signedPermBond]
    rcases Int.units_eq_one_or (ε (σ e.2)) with h | h
    · simp [h, signedPerm_step]
    · simp [h, signedPerm_step, Finset.pair_comm, sub_eq_add_neg]
  rw [h]
  exact Finset.mem_map' _

/-- A signed permutation carries the clusters of the configuration `ω ∘ signedPermBond σ ε` to the
clusters of `ω`. -/
theorem conn_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (ω : Bond d → Bool)
    (x y : Site d) : (network d).conn ω (signedPerm σ ε x) (signedPerm σ ε y) ↔
      (network d).conn (ω ∘ signedPermBond σ ε) x y :=
  Network.conn_relabel (signedPerm σ ε).toEquiv (signedPermBond σ ε)
    (signedPerm_mem_members σ ε) ω x y

/-- The law of percolation is invariant under signed permutations. -/
theorem measurePreserving_signedPerm (p : unitInterval) (σ : Equiv.Perm (Fin d))
    (ε : Fin d → ℤˣ) : MeasurePreserving (fun ω : Bond d → Bool => ω ∘ signedPermBond σ ε)
      (law d p) (law d p) :=
  measurePreserving_bernMeasure_comp (fun _ => p) (signedPermBond σ ε).injective

/-- The two-point function is invariant under signed permutations. -/
@[simp]
theorem twoPoint_signedPerm (p : unitInterval) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (x y : Site d) : twoPoint p (signedPerm σ ε x) (signedPerm σ ε y) = twoPoint p x y :=
  Network.connProb_relabel (signedPerm σ ε).toEquiv (signedPermBond σ ε)
    (signedPerm_mem_members σ ε) _ x y

/-- The two-point function is invariant under permutations of the coordinates. -/
theorem twoPoint_perm (p : unitInterval) (σ : Equiv.Perm (Fin d)) (x y : Site d) :
    twoPoint p (x ∘ σ) (y ∘ σ) = twoPoint p x y := by
  have h : ∀ x : Site d, x ∘ σ = signedPerm σ.symm 1 x := fun x => funext fun i => by simp
  rw [h, h, twoPoint_signedPerm]

/-- The two-point function `τ(0, x)` depends only on the absolute values of the coordinates. -/
theorem twoPoint_zero_abs (p : unitInterval) (x : Site d) :
    twoPoint p 0 |x| = twoPoint p 0 x := by
  have h : |x| = signedPerm (.refl _) (fun i => if 0 ≤ x i then 1 else -1) x := funext fun i => by
    by_cases hi : 0 ≤ x i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (not_le.1 hi)]
  have h' := twoPoint_signedPerm p (.refl _) (fun i => if 0 ≤ x i then 1 else -1) 0 x
  rwa [map_zero, ← h] at h'

/-- The two-point function is at least the product of its values at the projections to the axes. -/
theorem prod_twoPoint_nsmul_step_le (p : unitInterval) (x : Site d) :
    ∏ i, twoPoint p 0 ((x i).natAbs • step i) ≤ twoPoint p 0 x := by
  have h := prod_twoPoint_le p Finset.univ 0 fun i => (x i).natAbs • step i
  have habs : ∑ i, ((x i).natAbs • step i - (0 : Fin d → Site d) i) = |x| := by
    ext j
    simp [step_apply]
  rwa [habs, twoPoint_zero_abs] at h

/-- The two-point function has the same value at the points `n eᵢ` of all axes. -/
theorem twoPoint_nsmul_step_eq (p : unitInterval) (n : ℕ) (i j : Fin d) :
    twoPoint p 0 (n • step i) = twoPoint p 0 (n • step j) := by
  have h := twoPoint_signedPerm p (Equiv.swap i j) 1 0 (n • step i)
  rw [map_zero, map_nsmul, signedPerm_step] at h
  simpa using h.symm

/-- The two-point function has the same value at all neighbours of `0`. -/
theorem twoPoint_step_eq (p : unitInterval) (i j : Fin d) :
    twoPoint p 0 (step i) = twoPoint p 0 (step j) := by
  simpa using twoPoint_nsmul_step_eq p 1 i j

/-! ### Lower bounds -/

/-- The ends of a bond are connected with probability at least `p`. -/
theorem le_twoPoint_add_step (p : unitInterval) (x : Site d) (i : Fin d) :
    (p : ℝ) ≤ twoPoint p x (x + step i) :=
  Network.le_connProb_of_mem (p := fun _ => p) (e := (x, i)) (by simp [members_network])
    (by simp [members_network])

/-- The bias bounds the two-point function at a neighbour of `0`. -/
theorem le_twoPoint_step (p : unitInterval) (i : Fin d) : (p : ℝ) ≤ twoPoint p 0 (step i) := by
  simpa using le_twoPoint_add_step p 0 i

/-- A shortest path from `0` to `x` is open with probability `p ^ ‖x‖₁`, so
`p ^ ‖x‖₁ ≤ τ(0, x)`. -/
theorem pow_oneNorm_le_twoPoint (p : unitInterval) (x : Site d) :
    (p : ℝ) ^ oneNorm x ≤ twoPoint p 0 x := by
  induction h : oneNorm x generalizing x with
  | zero => simp [oneNorm_eq_zero.1 h]
  | succ n ih =>
    obtain ⟨y, i, hy, hxy⟩ := exists_oneNorm_add_one (x := x) (by rintro rfl; simp at h)
    have hstep : (p : ℝ) ≤ twoPoint p y x := by
      rcases hxy with rfl | rfl
      · exact le_twoPoint_add_step p y i
      · exact (le_twoPoint_add_step p x i).trans_eq (twoPoint_comm p _ _)
    exact (mul_le_mul (ih y (by omega)) hstep p.property.1 (twoPoint_nonneg p 0 y)).trans
      (twoPoint_mul_twoPoint_le p 0 y x)

/-- The two-point function is positive for a positive bias. -/
theorem twoPoint_pos (hp : 0 < p) (x y : Site d) : 0 < twoPoint p x y := by
  rw [twoPoint_eq_zero_sub]
  exact (pow_pos (show (0 : ℝ) < p from hp) _).trans_le (pow_oneNorm_le_twoPoint p _)

/-- At the bias `1` all sites are connected. -/
@[simp]
theorem twoPoint_one (x y : Site d) : twoPoint 1 x y = 1 := by
  refine le_antisymm (twoPoint_le_one 1 x y) ?_
  rw [twoPoint_eq_zero_sub]
  simpa using pow_oneNorm_le_twoPoint 1 (y - x)

/-! ### Bonds at a site -/

/-- The bonds with the end `x`. -/
def incidentBonds (x : Site d) : Finset (Bond d) :=
  Finset.univ.image (fun i => (x, i)) ∪ Finset.univ.image fun i => (x - step i, i)

/-- The bonds at `x` are those with the end `x`. -/
@[simp]
theorem mem_incidentBonds {x : Site d} {e : Bond d} :
    e ∈ incidentBonds x ↔ x ∈ (network d).members e := by
  obtain ⟨y, i⟩ := e
  simp only [incidentBonds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq, members_network, Finset.mem_insert, Finset.mem_singleton, exists_eq_right,
    sub_eq_iff_eq_add]

/-- A sum over the bonds at `x`: for every direction there is one bond that starts at `x` and one
that ends at `x`. -/
theorem sum_incidentBonds {M : Type*} [AddCommMonoid M] (x : Site d) (f : Bond d → M) :
    ∑ e ∈ incidentBonds x, f e = ∑ i, f (x, i) + ∑ i, f (x - step i, i) := by
  rw [incidentBonds, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · exact fun i _ j _ h => congrArg Prod.snd h
  · exact fun i _ j _ h => congrArg Prod.snd h
  · refine Finset.disjoint_left.2 fun e h h' => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h'
    simpa using congrArg Prod.fst hj

/-- Every site is an end of `2 d` bonds. -/
@[simp]
theorem card_incidentBonds (x : Site d) : (incidentBonds x).card = 2 * d := by
  rw [Finset.card_eq_sum_ones, sum_incidentBonds]
  simp [two_mul]

/-- **Isolation**: a site is not connected to another site with probability at least
`(1 - p) ^ (2 d)`. -/
theorem one_sub_pow_le_one_sub_twoPoint (p : unitInterval) {x y : Site d} (h : x ≠ y) :
    (1 - p : ℝ) ^ (2 * d) ≤ 1 - twoPoint p x y := by
  simpa [twoPoint] using Network.prod_one_sub_le_one_sub_connProb (fun _ => p)
    (S := incidentBonds x) (fun e he _ => mem_incidentBonds.2 he) h

/-- A site is connected to another site with probability at most `2 d p`, the mean number of its
open bonds. -/
theorem twoPoint_le_two_mul (p : unitInterval) {x y : Site d} (h : x ≠ y) :
    twoPoint p x y ≤ 2 * d * p := by
  simpa [twoPoint] using Network.connProb_le_sum (fun _ => p) (S := incidentBonds x)
    (fun e he _ => mem_incidentBonds.2 he) h

/-- The two-point function is smaller than `1` off the diagonal for a bias smaller than `1`. -/
theorem twoPoint_lt_one (hp : p < 1) {x y : Site d} (h : x ≠ y) : twoPoint p x y < 1 :=
  sub_pos.1 ((pow_pos (sub_pos.2 (show (p : ℝ) < 1 from hp)) _).trans_le
    (one_sub_pow_le_one_sub_twoPoint p h))

/-- At the bias `0` no two sites are connected. -/
theorem twoPoint_zero_of_ne {x y : Site d} (h : x ≠ y) : twoPoint 0 x y = 0 :=
  le_antisymm (by simpa using twoPoint_le_two_mul 0 h) (twoPoint_nonneg 0 x y)

end Percolation.Lattice
