/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.PartitionMass
public import Percolation.Network.CycleRank

/-!
# The path tree of the counterexample to Aldous's conjecture

Outline: `GUIDE.md` §8.7; mathematical source: catalog Theorem 5.6
(`docs/05-giant-component-concentration-and-aldous.md`), the flat-level counterexample.

The path tree `pathTree ℓ k` is a hub `0` with `ℓ` legs of length `ℓ` and one last leg of length
`k`, on the vertices `0, …, ℓ² + k`. The edge `i` joins the vertex `i + 1` to its parent: the hub
at the start of a leg, and the vertex `i` otherwise. The leg of the edge `i` is
`PathTree.leg ℓ i = min (i / ℓ) ℓ`, and `PathTree.legs ℓ k a b` is the set of edges of the legs
`a ≤ c < b`.

* `PathTree.conn_succ_zero_iff`: a vertex is joined to the hub exactly when all edges of its leg
  below it are open. The tree is connected (`PathTree.conn_true`) and has cycle rank zero
  (`PathTree.cycleRank_eq_zero`).
* `PathTree.card_cluster_le`: every cluster away from the hub lies in one leg. Hence, for equal
  weights `c`, the second largest cluster has mass at most `k c` (`PathTree.nthMass_two_le`), and
  the largest one is the hub cluster or has mass at most `k c` (`PathTree.topMass_one_le`).
* `PathTree.le_sum_conn`, `PathTree.sum_conn_le`: counts of the vertices joined to the hub, and
  the two good events `PathTree.goodLow` and `PathTree.goodHigh` that decide the hitting time of
  a tuned level. Their probabilities are estimated in `Percolation.Giant.Aldous.PathTreeBernoulli`.

The general facts `Setoid.topMass_one_le_max` and `Setoid.nthMass_two_le` bound `L₁` and `L₂` when
all classes but one are small.
-/

@[expose] public section

open Finset

namespace Percolation

namespace PathTree

/-- The leg of the edge `i` of a path tree with `ℓ` legs of length `ℓ`: `i / ℓ` if `i < ℓ²`, and
`ℓ` for the edges of the last leg. -/
def leg (ℓ i : ℕ) : ℕ :=
  min (i / ℓ) ℓ

/-- A leg index is at most `ℓ`. -/
theorem leg_le (ℓ i : ℕ) : leg ℓ i ≤ ℓ :=
  min_le_right _ _

/-- The leg of `i` starts at the edge `ℓ c ≤ i`. -/
theorem mul_leg_le (ℓ i : ℕ) : ℓ * leg ℓ i ≤ i :=
  (Nat.mul_le_mul_left ℓ (min_le_left _ _)).trans (Nat.mul_div_le i ℓ)

/-- Later edges lie in later legs. -/
theorem monotone_leg (ℓ : ℕ) : Monotone (leg ℓ) := fun _ _ h =>
  min_le_min_right _ (Nat.div_le_div_right h)

/-- The edges between the start of the leg of `i` and `i` lie in the leg of `i`. -/
theorem leg_eq_of_mul_leg_le {ℓ i j : ℕ} (h₁ : ℓ * leg ℓ i ≤ j) (h₂ : j ≤ i) :
    leg ℓ j = leg ℓ i := by
  refine le_antisymm (monotone_leg ℓ h₂) (le_min ?_ (leg_le ℓ i))
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [leg]
  · exact (Nat.le_div_iff_mul_le hℓ).2 (by rw [mul_comm]; exact h₁)

/-- The edges of the legs `c < A ≤ ℓ` are the edges `i < ℓ A`. -/
theorem leg_lt_iff {ℓ A i : ℕ} (hA : A ≤ ℓ) : leg ℓ i < A ↔ i < ℓ * A := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [Nat.le_zero.1 hA]
  · rw [leg, min_lt_iff, or_iff_left (not_lt.2 hA), Nat.div_lt_iff_lt_mul hℓ, mul_comm]

/-- The last leg starts at the edge `ℓ²`. -/
theorem mul_leg_eq_sq {ℓ i : ℕ} (h : ℓ ^ 2 ≤ i) : ℓ * leg ℓ i = ℓ ^ 2 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [sq] at h ⊢
    rw [leg, min_eq_right ((Nat.le_div_iff_mul_le hℓ).2 h)]

/-- The position `i - ℓ c` of the edge `i` in its leg `c` is less than `k`. -/
theorem sub_mul_leg_lt {ℓ k i : ℕ} (hℓk : ℓ ≤ k) (hi : i < ℓ ^ 2 + k) : i - ℓ * leg ℓ i < k := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simpa [leg] using hi
  unfold leg
  rcases le_total (i / ℓ) ℓ with h | h
  · rw [min_eq_left h]
    have := Nat.lt_mul_div_succ i hℓ
    rw [mul_add, mul_one] at this
    generalize ℓ * (i / ℓ) = m at this ⊢
    omega
  · rw [min_eq_right h, ← sq]
    generalize ℓ ^ 2 = m at hi ⊢
    omega

/-- The position of an edge of a leg of length `ℓ` is less than `ℓ`. -/
theorem sub_mul_leg_lt_self {ℓ i : ℕ} (hi : i < ℓ ^ 2) : i - ℓ * leg ℓ i < ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp at hi
  have h : i / ℓ < ℓ := (Nat.div_lt_iff_lt_mul hℓ).2 (by rwa [← sq])
  rw [leg, min_eq_left h.le]
  have := Nat.lt_mul_div_succ i hℓ
  rw [mul_add, mul_one] at this
  generalize ℓ * (i / ℓ) = m at this ⊢
  omega

/-- The parent of the vertex `i + 1` of the path tree: the hub `0` if the edge `i` starts a leg,
and the vertex `i` otherwise. -/
def parent (ℓ k : ℕ) (i : Fin (ℓ ^ 2 + k)) : Fin (ℓ ^ 2 + k + 1) :=
  if ℓ * leg ℓ i = i then 0 else i.castSucc

/-- The edges of the legs `a ≤ c < b`. The legs `c < A` are the core legs, the legs `A ≤ c < ℓ`
the dust legs, and `legs ℓ k ℓ (ℓ + 1)` is the last leg. -/
def legs (ℓ k a b : ℕ) : Finset (Fin (ℓ ^ 2 + k)) :=
  {i | a ≤ leg ℓ i ∧ leg ℓ i < b}

/-- Membership in `PathTree.legs`. -/
@[simp]
theorem mem_legs {ℓ k a b : ℕ} {i : Fin (ℓ ^ 2 + k)} :
    i ∈ legs ℓ k a b ↔ a ≤ leg ℓ i ∧ leg ℓ i < b := by
  simp [legs]

/-- The parent of a vertex is a smaller vertex. -/
theorem parent_lt {ℓ k : ℕ} (i : Fin (ℓ ^ 2 + k)) : parent ℓ k i < i.succ := by
  unfold parent
  split_ifs
  · exact Fin.succ_pos i
  · exact Fin.castSucc_lt_succ

end PathTree

/-- **The path tree** with `ℓ` legs of length `ℓ` and one leg of length `k`, hung at the hub `0`.
The vertices are `0, …, ℓ² + k`, and the edge `i` joins the vertex `i + 1` to its parent: the hub
at the start of a leg, and the vertex `i` otherwise. The leg `c < ℓ` consists of the vertices
`c ℓ + 1, …, c ℓ + ℓ`, and the last leg of the vertices `ℓ² + 1, …, ℓ² + k`. -/
def pathTree (ℓ k : ℕ) : Network (Fin (ℓ ^ 2 + k + 1)) (Fin (ℓ ^ 2 + k)) :=
  Network.ofBonds fun i => s(i.succ, PathTree.parent ℓ k i)

namespace PathTree

variable {ℓ k A : ℕ}

/-- The edge `i` joins the vertex `i + 1` to its parent. -/
@[simp]
theorem mem_members {i : Fin (ℓ ^ 2 + k)} {x : Fin (ℓ ^ 2 + k + 1)} :
    x ∈ (pathTree ℓ k).members i ↔ x = i.succ ∨ x = parent ℓ k i := by
  simp [pathTree]

/-- The path tree is a bond network. -/
theorem isBond : (pathTree ℓ k).IsBond :=
  Network.isBond_ofBonds _

/-- All edges of the leg of `v` below `v` are open. -/
private def HubPath (ω : Fin (ℓ ^ 2 + k) → Bool) (v : Fin (ℓ ^ 2 + k + 1)) : Prop :=
  ∀ j : Fin (ℓ ^ 2 + k), ℓ * leg ℓ ((v : ℕ) - 1) ≤ j → (j : ℕ) < v → ω j = true

private theorem hubPath_succ_iff {ω : Fin (ℓ ^ 2 + k) → Bool} {e : Fin (ℓ ^ 2 + k)} :
    HubPath ω e.succ ↔ HubPath ω (parent ℓ k e) ∧ ω e = true := by
  simp only [HubPath, Fin.val_succ, Nat.add_sub_cancel]
  unfold parent
  split_ifs with hs
  · simp only [Fin.val_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
    refine ⟨fun h => h e hs.le (Nat.lt_succ_self _), fun he j h₁ h₂ => ?_⟩
    rwa [show j = e from Fin.ext (by omega)]
  · simp only [Fin.val_castSucc]
    have hlt : ℓ * leg ℓ e < e := lt_of_le_of_ne (mul_leg_le _ _) hs
    rw [leg_eq_of_mul_leg_le (i := e) (j := (e : ℕ) - 1) (by omega) (by omega)]
    refine ⟨fun h => ⟨fun j h₁ h₂ => h j h₁ (by omega), h e hlt.le (Nat.lt_succ_self _)⟩,
      fun ⟨h, he⟩ j h₁ h₂ => ?_⟩
    rcases (Nat.lt_succ_iff.1 h₂).lt_or_eq with h₃ | h₃
    · exact h j h₁ h₃
    · rwa [show j = e from Fin.ext h₃]

private theorem hubPath_of_joins {ω : Fin (ℓ ^ 2 + k) → Bool} {x y : Fin (ℓ ^ 2 + k + 1)}
    (h : (pathTree ℓ k).Joins ω x y) (hx : HubPath ω x) : HubPath ω y := by
  obtain ⟨e, he, hxe, hye⟩ := h
  rw [mem_members] at hxe hye
  have key : HubPath ω e.succ ↔ HubPath ω (parent ℓ k e) := by
    simp [hubPath_succ_iff, he]
  rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
  exacts [hx, key.1 hx, key.2 hx, hx]

private theorem hubPath_of_conn {ω : Fin (ℓ ^ 2 + k) → Bool} {v : Fin (ℓ ^ 2 + k + 1)}
    (h : (pathTree ℓ k).conn ω 0 v) : HubPath ω v := by
  rw [Network.conn_iff_reflTransGen] at h
  induction h with
  | refl => exact fun j _ hj => absurd hj (Nat.not_lt_zero _)
  | tail _ hbc ih => exact hubPath_of_joins hbc ih

private theorem conn_zero_of_hubPath {ω : Fin (ℓ ^ 2 + k) → Bool} (v : Fin (ℓ ^ 2 + k + 1)) :
    HubPath ω v → (pathTree ℓ k).conn ω v 0 := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    intro hv
    cases v using Fin.cases with
    | zero => exact ((pathTree ℓ k).conn ω).refl' 0
    | succ e =>
      obtain ⟨hp, he⟩ := hubPath_succ_iff.1 hv
      exact ((pathTree ℓ k).conn ω).trans'
        (Relation.EqvGen.rel _ _ ⟨e, he, mem_members.2 (.inl rfl), mem_members.2 (.inr rfl)⟩)
        (ih _ (parent_lt e) hp)

/-- **The cluster of the hub**: the vertex `i + 1` is joined to the hub exactly when all edges of
its leg up to `i` are open. -/
theorem conn_succ_zero_iff {ω : Fin (ℓ ^ 2 + k) → Bool} {i : Fin (ℓ ^ 2 + k)} :
    (pathTree ℓ k).conn ω i.succ 0 ↔
      ∀ j : Fin (ℓ ^ 2 + k), ℓ * leg ℓ i ≤ (j : ℕ) → j ≤ i → ω j = true := by
  have : HubPath ω i.succ ↔ ∀ j : Fin (ℓ ^ 2 + k), ℓ * leg ℓ i ≤ (j : ℕ) → j ≤ i → ω j = true := by
    simp only [HubPath, Fin.val_succ, Nat.add_sub_cancel, Nat.lt_succ_iff, Fin.le_def]
  rw [← this]
  exact ⟨fun h => hubPath_of_conn (((pathTree ℓ k).conn ω).symm' h), conn_zero_of_hubPath _⟩

/-- The path tree is connected. -/
theorem conn_true (x y : Fin (ℓ ^ 2 + k + 1)) : (pathTree ℓ k).conn (fun _ => true) x y := by
  have h : ∀ v : Fin (ℓ ^ 2 + k + 1), (pathTree ℓ k).conn (fun _ => true) v 0 := fun v => by
    cases v using Fin.cases with
    | zero => exact ((pathTree ℓ k).conn _).refl' 0
    | succ i => exact conn_succ_zero_iff.2 fun _ _ _ => rfl
  exact ((pathTree ℓ k).conn _).trans' (h x) (((pathTree ℓ k).conn _).symm' (h y))

/-- The path tree is a tree. -/
theorem cycleRank_eq_zero (v : Fin (ℓ ^ 2 + k + 1)) : (pathTree ℓ k).cycleRank v = 0 := by
  have hcl : (pathTree ℓ k).cluster (fun _ => true) {v} = univ := by
    ext x
    simp [Network.mem_cluster, conn_true]
  have h₂ : ∀ e : Fin (ℓ ^ 2 + k), 2 ≤ #((pathTree ℓ k).members e) ∧
      ¬Disjoint ((pathTree ℓ k).members e) univ := fun e => by
    refine ⟨?_, fun hd => disjoint_left.1 hd (mem_members.2 (.inl rfl)) (mem_univ _)⟩
    simp only [pathTree, Network.ofBonds, Sym2.card_toFinset, Sym2.mk_isDiag_iff,
      (parent_lt e).ne', ↓reduceIte, le_refl]
  simp [Network.cycleRank, hcl, h₂]

private theorem leg_of_mem_members {e : Fin (ℓ ^ 2 + k)} {x : Fin (ℓ ^ 2 + k + 1)}
    (hx : x ∈ (pathTree ℓ k).members e) (h₀ : x ≠ 0) : leg ℓ ((x : ℕ) - 1) = leg ℓ e := by
  rw [mem_members] at hx
  rcases hx with rfl | rfl
  · simp
  · unfold parent at h₀ ⊢
    split_ifs at h₀ ⊢ with hs
    · exact absurd rfl h₀
    · simp only [Fin.val_castSucc]
      have : ℓ * leg ℓ e < e := lt_of_le_of_ne (mul_leg_le _ _) hs
      exact leg_eq_of_mul_leg_le (by omega) (by omega)

private theorem leg_eq_of_reflTransGen {ω : Fin (ℓ ^ 2 + k) → Bool} {v x : Fin (ℓ ^ 2 + k + 1)}
    (hv : ¬(pathTree ℓ k).conn ω v 0) (h : Relation.ReflTransGen ((pathTree ℓ k).Joins ω) v x) :
    x ≠ 0 ∧ leg ℓ ((x : ℕ) - 1) = leg ℓ ((v : ℕ) - 1) := by
  induction h with
  | refl =>
    refine ⟨?_, rfl⟩
    rintro rfl
    exact hv (((pathTree ℓ k).conn ω).refl' 0)
  | @tail b c hvb hbc ih =>
    obtain ⟨hb₀, hb⟩ := ih
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact hv (((pathTree ℓ k).conn_iff_reflTransGen).2 (hvb.tail hbc))
    obtain ⟨e, -, hbe, hce⟩ := hbc
    exact ⟨hc₀, (leg_of_mem_members hce hc₀).trans ((leg_of_mem_members hbe hb₀).symm.trans hb)⟩

private theorem card_leg_le (hℓk : ℓ ≤ k) (c : ℕ) :
    #({x | x ≠ 0 ∧ leg ℓ ((x : ℕ) - 1) = c} : Finset (Fin (ℓ ^ 2 + k + 1))) ≤ k := by
  refine (card_le_card_of_injOn (t := range k)
    (fun x : Fin (ℓ ^ 2 + k + 1) => (x : ℕ) - 1 - ℓ * c) ?_ ?_).trans (card_range k).le
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [coe_range, Set.mem_Iio]
    rw [← hx.2]
    have : (x : ℕ) ≠ 0 := fun h => hx.1 (Fin.ext h)
    exact sub_mul_leg_lt hℓk (by omega)
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have hx₁ := mul_leg_le ℓ ((x : ℕ) - 1)
    have hy₁ := mul_leg_le ℓ ((y : ℕ) - 1)
    have hx₀ : (x : ℕ) ≠ 0 := fun h => hx.1 (Fin.ext h)
    have hy₀ : (y : ℕ) ≠ 0 := fun h => hy.1 (Fin.ext h)
    rw [hx.2] at hx₁
    rw [hy.2] at hy₁
    simp only at hxy
    exact Fin.ext (by omega)

/-- **Clusters away from the hub** lie in one leg, so they have at most `k` vertices if
`ℓ ≤ k`. -/
theorem card_cluster_le (hℓk : ℓ ≤ k) {ω : Fin (ℓ ^ 2 + k) → Bool} {v : Fin (ℓ ^ 2 + k + 1)}
    (hv : ¬(pathTree ℓ k).conn ω v 0) : #((pathTree ℓ k).cluster ω {v}) ≤ k := by
  refine (card_le_card fun x hx => ?_).trans (card_leg_le hℓk (leg ℓ ((v : ℕ) - 1)))
  simp only [Network.mem_cluster, mem_singleton, exists_eq_left] at hx
  simpa using leg_eq_of_reflTransGen hv (((pathTree ℓ k).conn_iff_reflTransGen).1 hx)

/-! ### Masses for equal weights -/

/-- A cluster away from the hub has mass at most `k c` for the equal weights `c`. -/
theorem mass_le (hℓk : ℓ ≤ k) {c : ℝ} (hc : 0 ≤ c) {ω : Fin (ℓ ^ 2 + k) → Bool}
    {v : Fin (ℓ ^ 2 + k + 1)} (hv : ¬(pathTree ℓ k).conn ω v 0) :
    ((pathTree ℓ k).conn ω).mass (fun _ => c) {v} ≤ k * c := by
  rw [Setoid.mass_conn, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_cluster_le hℓk hv)) hc

/-- **The second largest cluster** of the path tree has at most `k` vertices. -/
theorem nthMass_two_le (hℓk : ℓ ≤ k) {c : ℝ} (hc : 0 ≤ c) (ω : Fin (ℓ ^ 2 + k) → Bool) :
    ((pathTree ℓ k).conn ω).nthMass (fun _ => c) 2 ≤ k * c :=
  Setoid.nthMass_two_le (fun _ => hc) (h := 0) (by positivity) fun _ hv => mass_le hℓk hc hv

/-- The largest cluster is the cluster of the hub or has at most `k` vertices. -/
theorem topMass_one_le (hℓk : ℓ ≤ k) {c : ℝ} (hc : 0 ≤ c) (ω : Fin (ℓ ^ 2 + k) → Bool) :
    ((pathTree ℓ k).conn ω).topMass (fun _ => c) 1 ≤
      max (((pathTree ℓ k).conn ω).mass (fun _ => c) {0}) (k * c) :=
  Setoid.topMass_one_le_max (fun _ => hc) fun _ hv => mass_le hℓk hc hv

open Classical in
/-- The mass of the cluster of the hub counts the vertices joined to the hub. -/
theorem mass_zero_eq (c : ℝ) (ω : Fin (ℓ ^ 2 + k) → Bool) :
    ((pathTree ℓ k).conn ω).mass (fun _ => c) {0} =
      c * (1 + ∑ i : Fin (ℓ ^ 2 + k), if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0) := by
  rw [Setoid.mass_conn, Network.cluster, sum_filter, Fin.sum_univ_succ, mul_add, mul_one,
    mul_sum]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    simp only [mem_singleton, exists_eq_left, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨((pathTree ℓ k).conn ω).symm', ((pathTree ℓ k).conn ω).symm'⟩ rfl rfl

/-- With all edges open, the hub cluster has all vertices. -/
theorem mass_zero_true (c : ℝ) :
    ((pathTree ℓ k).conn fun _ => true).mass (fun _ => c) {0} = (ℓ ^ 2 + k + 1) * c := by
  rw [Setoid.mass_conn, sum_const, nsmul_eq_mul,
    show (pathTree ℓ k).cluster (fun _ => true) {0} = univ by
      ext x
      simp [Network.mem_cluster, conn_true]]
  simp

/-! ### Counting the vertices joined to the hub -/

/-- The legs `c < A` have `ℓ A` edges. -/
theorem card_legs_zero (hA : A ≤ ℓ) : #(legs ℓ k 0 A) = ℓ * A := by
  have : legs ℓ k 0 A = ({i | (i : ℕ) < ℓ * A} : Finset (Fin (ℓ ^ 2 + k))) := by
    ext i
    simp [leg_lt_iff hA]
  rw [this, Fin.card_filter_val_lt, min_eq_right]
  calc ℓ * A ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ hA
    _ ≤ ℓ ^ 2 + k := by rw [sq]; exact Nat.le_add_right _ _

/-- The last leg has `k` edges. -/
theorem card_filter_sq_le : #({j | ℓ ^ 2 ≤ (j : ℕ)} : Finset (Fin (ℓ ^ 2 + k))) = k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (ℓ ^ 2 + k))))
    fun j : Fin (ℓ ^ 2 + k) => (j : ℕ) < ℓ ^ 2
  simp only [Fin.card_filter_val_lt, not_lt, card_univ, Fintype.card_fin,
    min_eq_right (Nat.le_add_right (ℓ ^ 2) k)] at h
  omega

/-- The last leg consists of the edges `j ≥ ℓ²`. -/
theorem mem_legs_self_iff {j : Fin (ℓ ^ 2 + k)} : j ∈ legs ℓ k ℓ (ℓ + 1) ↔ ℓ ^ 2 ≤ (j : ℕ) := by
  have h₁ := leg_le ℓ j
  have h₂ : leg ℓ j < ℓ ↔ (j : ℕ) < ℓ ^ 2 := by rw [leg_lt_iff le_rfl, ← sq]
  rw [mem_legs, show ℓ ^ 2 ≤ (j : ℕ) ↔ ¬leg ℓ j < ℓ by rw [h₂, not_lt]]
  omega

/-- The edges of the legs `c < b ≤ ℓ` are the edges `j < ℓ b`. -/
theorem lt_sq_of_mem_legs {a b : ℕ} (hb : b ≤ ℓ) {j : Fin (ℓ ^ 2 + k)} (hj : j ∈ legs ℓ k a b) :
    (j : ℕ) < ℓ ^ 2 :=
  ((leg_lt_iff hb).1 (mem_legs.1 hj).2).trans_le (by rw [sq]; exact Nat.mul_le_mul_left ℓ hb)

/-- If all edges of the last leg are open, its vertices are joined to the hub. -/
theorem conn_of_sq_le {ω : Fin (ℓ ^ 2 + k) → Bool}
    (h : ∀ j : Fin (ℓ ^ 2 + k), ℓ ^ 2 ≤ (j : ℕ) → ω j = true) {i : Fin (ℓ ^ 2 + k)}
    (hi : ℓ ^ 2 ≤ (i : ℕ)) : (pathTree ℓ k).conn ω i.succ 0 :=
  conn_succ_zero_iff.2 fun j h₁ _ => h j (by rwa [mul_leg_eq_sq hi] at h₁)

/-- If the first edge of the last leg is closed, its vertices are cut from the hub. -/
theorem not_conn_of_sq_le {ω : Fin (ℓ ^ 2 + k) → Bool}
    (h : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) = ℓ ^ 2 → ω j = false) {i : Fin (ℓ ^ 2 + k)}
    (hi : ℓ ^ 2 ≤ (i : ℕ)) : ¬(pathTree ℓ k).conn ω i.succ 0 := fun hc => by
  have h₀ := conn_succ_zero_iff.1 hc ⟨ℓ ^ 2, by omega⟩ (mul_leg_eq_sq hi).le
    (Fin.le_def.2 hi)
  rw [h _ rfl] at h₀
  exact Bool.false_ne_true h₀

open Classical in
/-- If the last leg is open, at least `A ℓ + k` vertices minus the cut vertices of the legs
`c < A` are joined to the hub. -/
theorem le_sum_conn (hA : A ≤ ℓ) {ω : Fin (ℓ ^ 2 + k) → Bool}
    (h : ∀ j : Fin (ℓ ^ 2 + k), ℓ ^ 2 ≤ (j : ℕ) → ω j = true) :
    (A * ℓ + k : ℝ) ≤ (∑ i : Fin (ℓ ^ 2 + k), if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0) +
      ∑ i ∈ legs ℓ k 0 A, if (pathTree ℓ k).conn ω i.succ 0 then 0 else 1 := by
  calc (A * ℓ + k : ℝ) = ∑ i : Fin (ℓ ^ 2 + k),
        ((if i ∈ legs ℓ k 0 A then 1 else 0) + if ℓ ^ 2 ≤ (i : ℕ) then 1 else 0) := by
        rw [sum_add_distrib, sum_boole, sum_boole, filter_mem_eq_inter, univ_inter,
          card_legs_zero hA, card_filter_sq_le]
        push_cast
        ring
    _ ≤ ∑ i : Fin (ℓ ^ 2 + k), ((if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0) +
        if i ∈ legs ℓ k 0 A then (if (pathTree ℓ k).conn ω i.succ 0 then 0 else 1) else 0) :=
        sum_le_sum fun i _ => by
          by_cases hc : i ∈ legs ℓ k 0 A
          · have hs : ¬ℓ ^ 2 ≤ (i : ℕ) := not_le.2 (lt_sq_of_mem_legs hA hc)
            simp only [hc, hs, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [hc, ↓reduceIte, add_zero, zero_add]
            split_ifs with hs hq <;> first | exact absurd (conn_of_sq_le h hs) hq | norm_num
    _ = _ := by rw [sum_add_distrib, sum_ite_mem, univ_inter]

open Classical in
/-- If the first edge of the last leg is closed, at most `A ℓ` vertices of the legs `c < A` and
the joined vertices of the legs `A ≤ c < ℓ` are joined to the hub. -/
theorem sum_conn_le (hA : A ≤ ℓ) {ω : Fin (ℓ ^ 2 + k) → Bool}
    (h : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) = ℓ ^ 2 → ω j = false) :
    (∑ i : Fin (ℓ ^ 2 + k), if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0 : ℝ) ≤
      A * ℓ + ∑ i ∈ legs ℓ k A ℓ, if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0 := by
  calc (∑ i : Fin (ℓ ^ 2 + k), if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0 : ℝ)
      ≤ ∑ i : Fin (ℓ ^ 2 + k), ((if i ∈ legs ℓ k 0 A then 1 else 0) +
        if i ∈ legs ℓ k A ℓ then (if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0) else 0) :=
        sum_le_sum fun i _ => by
          by_cases hc : i ∈ legs ℓ k 0 A
          · simp only [hc, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [hc, ↓reduceIte, zero_add]
            by_cases hd : i ∈ legs ℓ k A ℓ
            · simp only [hd, ↓reduceIte, le_refl]
            · have hs : ℓ ^ 2 ≤ (i : ℕ) := by
                simp only [mem_legs, not_and, not_lt, zero_le, true_implies] at hc hd
                rw [← mem_legs_self_iff, mem_legs]
                have := leg_le ℓ i
                omega
              simp only [hd, not_conn_of_sq_le h hs, ↓reduceIte, le_refl]
    _ = _ := by
        rw [sum_add_distrib, sum_boole, sum_ite_mem, univ_inter, filter_mem_eq_inter, univ_inter,
          card_legs_zero hA]
        push_cast
        ring

open Classical in
/-- The good event at an early time: fewer than `k / 8` vertices of the legs `c < A` are cut from
the hub, and the last leg is open. -/
def goodLow (ℓ k A : ℕ) : Set (Fin (ℓ ^ 2 + k) → Bool) :=
  {ω | 8 * (∑ i ∈ legs ℓ k 0 A, if (pathTree ℓ k).conn ω i.succ 0 then 0 else 1 : ℝ) < k ∧
    ∀ j : Fin (ℓ ^ 2 + k), ℓ ^ 2 ≤ (j : ℕ) → ω j = true}

open Classical in
/-- The good event at a late time: fewer than `k / 8` vertices of the legs `A ≤ c < ℓ` are joined
to the hub, and the first edge of the last leg is closed. -/
def goodHigh (ℓ k A : ℕ) : Set (Fin (ℓ ^ 2 + k) → Bool) :=
  {ω | 8 * (∑ i ∈ legs ℓ k A ℓ, if (pathTree ℓ k).conn ω i.succ 0 then 1 else 0 : ℝ) < k ∧
    ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) = ℓ ^ 2 → ω j = false}

/-- On the early good event the hub cluster has more than `1 + A ℓ + 7 k / 8` vertices. -/
theorem le_mass_zero_of_mem_goodLow (hA : A ≤ ℓ) {ω : Fin (ℓ ^ 2 + k) → Bool}
    (hω : ω ∈ goodLow ℓ k A) {c : ℝ} (hc : 0 ≤ c) :
    c * (1 + A * ℓ + 7 * k / 8) ≤ ((pathTree ℓ k).conn ω).mass (fun _ => c) {0} := by
  rw [mass_zero_eq]
  have := le_sum_conn hA hω.2
  exact mul_le_mul_of_nonneg_left (by linarith [hω.1]) hc

/-- On the late good event the hub cluster has fewer than `1 + A ℓ + k / 8` vertices. -/
theorem mass_zero_le_of_mem_goodHigh (hA : A ≤ ℓ) {ω : Fin (ℓ ^ 2 + k) → Bool}
    (hω : ω ∈ goodHigh ℓ k A) {c : ℝ} (hc : 0 ≤ c) :
    ((pathTree ℓ k).conn ω).mass (fun _ => c) {0} ≤ c * (1 + A * ℓ + k / 8) := by
  rw [mass_zero_eq]
  have := sum_conn_le hA hω.2
  exact mul_le_mul_of_nonneg_left (by linarith [hω.1]) hc

end PathTree

end Percolation
