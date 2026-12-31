/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Percolation.Network.FairTree
public import Percolation.ThreePoint.ReverseHarris.Sharp
public import Percolation.Tools.Order.FreeClassesUnion

/-!
# Means on the fair binary tree

Outline: `GUIDE.md` §5.6. Source: *Monotone Functions of Independent Bits*, the chapter on the
comparison with fixed paths.

All edges of the binary tree of depth `n` are open with probability `1 / 2`. The functions below are
products over the two branches (`rootFactor_succ`, `rayFactor_succ`, `farWeight_succ`,
`missedLeafWeight_succ`), so their means satisfy recursions in the depth, by `bernExp_binaryTree`.

* `meanRootFactor n x`: the mean of `x ^ L`, where `L` is the number of the leaves that are joined
  to the root. It satisfies `f_{n+1} = ((f_n + 1) / 2)²`, and its derivative at `x = 1` is `1`.
* `treeReach n = 1 - meanRootFactor n 0`: the probability that the root is joined to a leaf, with
  `ρ_{n+1} = ρ_n - ρ_n² / 4` and `n ρ_n → 4` (`tendsto_mul_treeReach`).
* `bernExp_rayFactor`: the mean of `x ^ L'`, where `L'` is the number of the leaves that are joined
  to the ray from the root to a fixed leaf, is `x ∏_{j < n} (f_j(x) + 1) / 2`. Its derivative at
  `x = 1` is `1 + n / 2` (`hasDerivAt_rayMean`).
* `meanFar n`, `meanMiss n`: the means `a_n` of `2 ^ b'`, where `b'` is the number of the clusters
  that contain a leaf but not the root, and `d_n` of `2 ^ b` on the event that the root is not
  joined to a leaf, where `b` counts all clusters with a leaf. Then `E[2 ^ b] = 2 a_n - d_n`,
  `a_{n+1} = ((3 a_n - d_n) / 2)²`, `d_{n+1} = a_n²`, and the probability that the root is joined to
  a leaf, weighted with `2 ^ b`, is at most `8 / (3 n + 8)` (`meanFar_sub_meanMiss_le`).
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace Percolation

/-! ### The leaves that are joined to the root, and to a ray -/

section Leaves

open Classical in
/-- The product of `x` over the leaves of the fair binary tree that are joined to the root. -/
noncomputable def rootFactor (n : ℕ) (x : ℝ) (ω : TreeEdge n → Bool) : ℝ :=
  ∏ a, if (binaryTree n).conn ω (treeRoot n) (leafVertex n a) then x else 1

/-- The mean of `rootFactor` for fair edges. -/
noncomputable def meanRootFactor (n : ℕ) (x : ℝ) : ℝ :=
  bernExp (fun _ => 1 / 2) (rootFactor n x)

/-- The ray from the root to a leaf. -/
def leafRay : ∀ n, TreeLeaf n → Finset (TreeVertex n)
  | 0, _ => {treeRoot 0}
  | n + 1, (b, a) => insert (treeRoot (n + 1)) ((leafRay n a).image (branchVertex b))

open Classical in
/-- The product of `x` over the leaves that are joined to the ray of the leaf `a`. -/
noncomputable def rayFactor (n : ℕ) (a : TreeLeaf n) (x : ℝ) (ω : TreeEdge n → Bool) : ℝ :=
  ∏ a', if ∃ u ∈ leafRay n a, (binaryTree n).conn ω u (leafVertex n a') then x else 1

variable {n : ℕ} {x : ℝ}

theorem prod_treeLeaf_succ (F : TreeLeaf (n + 1) → ℝ) : ∏ a, F a = ∏ b, ∏ a, F (b, a) :=
  Fintype.prod_prod_type F

theorem rootFactor_succ (ω : TreeEdge (n + 1) → Bool) : rootFactor (n + 1) x ω =
    ∏ b, if ω (stemEdge n b) = true then rootFactor n x (branchConfig b ω) else 1 := by
  classical
  rw [rootFactor, prod_treeLeaf_succ]
  refine prod_congr rfl fun b _ => ?_
  split_ifs with hb
  · refine prod_congr rfl fun a _ => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    exact (binaryTree_conn_root ω _).trans (and_iff_right hb)
  · refine prod_eq_one fun a _ => ite_eq_right fun h => hb ?_
    exact ((binaryTree_conn_root ω _).1 h).1

theorem treeRoot_mem_leafRay : ∀ (n : ℕ) (a : TreeLeaf n), treeRoot n ∈ leafRay n a
  | 0, _ => mem_singleton_self _
  | _ + 1, (_, _) => mem_insert_self _ _

theorem rayFactor_succ (b : Bool) (a : TreeLeaf n) (ω : TreeEdge (n + 1) → Bool) :
    rayFactor (n + 1) (b, a) x ω = ∏ b', if b' = b then rayFactor n a x (branchConfig b' ω) else
      if ω (stemEdge n b') = true then rootFactor n x (branchConfig b' ω) else 1 := by
  classical
  refine (prod_treeLeaf_succ _).trans (prod_congr rfl fun b' _ => ?_)
  have hmem : ∀ v, (∃ u ∈ leafRay (n + 1) (b, a), (binaryTree (n + 1)).conn ω u v) ↔
      (binaryTree (n + 1)).conn ω (treeRoot (n + 1)) v ∨
        ∃ u ∈ leafRay n a, (binaryTree (n + 1)).conn ω (branchVertex b u) v := fun v => by
    simp [leafRay]
  have hroot : ∀ v, (binaryTree (n + 1)).conn ω (treeRoot (n + 1)) (branchVertex b' v) ↔
      ω (stemEdge n b') = true ∧ (binaryTree n).conn (branchConfig b' ω) (treeRoot n) v :=
    binaryTree_conn_root ω
  by_cases hb : b' = b
  · subst hb
    rw [ite_eq_left rfl]
    refine prod_congr rfl fun a' _ => ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    refine (hmem _).trans ?_
    rw [show leafVertex (n + 1) (b', a') = branchVertex b' (leafVertex n a') from rfl, hroot]
    simp only [binaryTree_conn_branch]
    exact ⟨fun h => h.elim (fun h => ⟨_, treeRoot_mem_leafRay n a, h.2⟩) id, fun h => .inr h⟩
  · rw [ite_eq_right hb]
    have key : ∀ a', (∃ u ∈ leafRay (n + 1) (b, a), (binaryTree (n + 1)).conn ω u
        (leafVertex (n + 1) (b', a'))) ↔ ω (stemEdge n b') = true ∧
          (binaryTree n).conn (branchConfig b' ω) (treeRoot n) (leafVertex n a') := fun a' => by
      refine (hmem _).trans ?_
      rw [show leafVertex (n + 1) (b', a') = branchVertex b' (leafVertex n a') from rfl]
      refine ⟨fun h => h.elim (hroot _).1 fun ⟨u, _, hu⟩ => ?_, fun h => .inl ((hroot _).2 h)⟩
      -- a connection between the branches passes through the root
      obtain rfl : b = !b' := by cases b <;> cases b' <;> simp_all
      exact (hroot _).1 (((binaryTree (n + 1)).conn ω).symm' (binaryTree_conn_branches ω
        (((binaryTree (n + 1)).conn ω).symm' hu)))
    split_ifs with hs
    · exact prod_congr rfl fun a' _ => ite_congr (propext ((key a').trans (and_iff_right hs)))
        (fun _ => rfl) fun _ => rfl
    · exact prod_eq_one fun a' _ => ite_eq_right fun h => hs ((key a').1 h).1

theorem meanRootFactor_zero (x : ℝ) : meanRootFactor 0 x = x := by
  have h : rootFactor 0 x = fun _ => x := funext fun ω => by
    have : rootFactor 0 x ω = ∏ _a : Unit, x := prod_congr rfl fun a _ =>
      ite_eq_left (Setoid.refl' _ _)
    exact this.trans (by simp)
  rw [meanRootFactor, h, bernExp_const]

theorem meanRootFactor_succ (n : ℕ) (x : ℝ) :
    meanRootFactor (n + 1) x = ((meanRootFactor n x + 1) / 2) ^ 2 := by
  have h := bernExp_binaryTree (n := n) fun _ c y => if c = true then rootFactor n x y else 1
  rw [meanRootFactor, funext (rootFactor_succ (x := x)), h]
  simp only [↓reduceIte, Bool.false_eq_true, bernExp_const, prod_const, card_univ,
    Fintype.card_bool]
  rfl

/-- The mean of `rayFactor` for fair edges is the same for all leaves. -/
theorem bernExp_rayFactor : ∀ (n : ℕ) (a : TreeLeaf n) (x : ℝ),
    bernExp (fun _ => 1 / 2) (rayFactor n a x) =
      x * ∏ j ∈ range n, (meanRootFactor j x + 1) / 2
  | 0, a, x => by
    have h : rayFactor 0 a x = fun _ => x := funext fun ω => by
      have : rayFactor 0 a x ω = ∏ _a : Unit, x := prod_congr rfl fun a _ =>
        ite_eq_left ⟨_, mem_singleton_self _, Setoid.refl' _ _⟩
      exact this.trans (by simp)
    rw [h, bernExp_const, range_zero, prod_empty, mul_one]
  | n + 1, (b, a), x => by
    have h := bernExp_binaryTree (n := n) fun b' c y => if b' = b then rayFactor n a x y else
      if c = true then rootFactor n x y else 1
    rw [funext (rayFactor_succ (x := x) b a), h, prod_range_succ, ← mul_assoc,
      ← bernExp_rayFactor n a x]
    cases b <;> simp [bernExp_const, meanRootFactor] <;> ring

theorem rootFactor_zero_right (ω : TreeEdge n → Bool)
    [Decidable (∃ a, (binaryTree n).conn ω (treeRoot n) (leafVertex n a))] :
    rootFactor n 0 ω =
      if ∃ a, (binaryTree n).conn ω (treeRoot n) (leafVertex n a) then 0 else 1 := by
  classical
  rw [rootFactor]
  split_ifs with hω
  · obtain ⟨a, ha⟩ := hω
    exact prod_eq_zero (mem_univ a) (ite_eq_left ha)
  · exact prod_eq_one fun a _ => ite_eq_right fun h => hω ⟨a, h⟩

end Leaves

theorem hasDerivAt_meanRootFactor (n : ℕ) :
    meanRootFactor n 1 = 1 ∧ HasDerivAt (meanRootFactor n) 1 1 := by
  induction n with
  | zero =>
    rw [show meanRootFactor 0 = id from funext meanRootFactor_zero]
    exact ⟨rfl, hasDerivAt_id 1⟩
  | succ n ih =>
    rw [show meanRootFactor (n + 1) = fun x => ((meanRootFactor n x + 1) / 2) ^ 2 from
      funext (meanRootFactor_succ n)]
    refine ⟨by simp only [ih.1]; norm_num, ?_⟩
    convert ((ih.2.add_const 1).div_const 2).fun_pow 2 using 1
    rw [ih.1]
    norm_num

theorem hasDerivAt_rayMean (n : ℕ) :
    (1 : ℝ) * ∏ j ∈ range n, (meanRootFactor j 1 + 1) / 2 = 1 ∧
      HasDerivAt (fun x => x * ∏ j ∈ range n, (meanRootFactor j x + 1) / 2) (1 + n / 2) 1 := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, mul_one, CharP.cast_eq_zero, zero_div, add_zero, true_and]
    exact hasDerivAt_id 1
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hasDerivAt_meanRootFactor n
    simp only [prod_range_succ, ← mul_assoc]
    refine ⟨by rw [ih.1, h1]; norm_num, ?_⟩
    convert ih.2.fun_mul ((h2.add_const 1).div_const 2) using 1
    rw [ih.1, h1]
    push_cast
    ring

/-- The probability that the root of the fair binary tree of depth `n` is joined to a leaf. -/
noncomputable def treeReach (n : ℕ) : ℝ :=
  1 - meanRootFactor n 0

theorem treeReach_zero : treeReach 0 = 1 := by
  rw [treeReach, meanRootFactor_zero, sub_zero]

theorem treeReach_succ (n : ℕ) : treeReach (n + 1) = treeReach n - treeReach n ^ 2 / 4 := by
  rw [treeReach, meanRootFactor_succ, treeReach]
  ring

/-- `n P(root ∼ leaves) → 4`. -/
theorem tendsto_mul_treeReach : Tendsto (fun n : ℕ => n * treeReach n) atTop (𝓝 4) :=
  tendsto_natCast_mul_reach (by rw [treeReach_zero]; exact one_pos) treeReach_zero.le treeReach_succ

theorem treeReach_pos (n : ℕ) : 0 < treeReach n ∧ treeReach n ≤ 1 := by
  induction n with
  | zero => rw [treeReach_zero]; exact ⟨one_pos, le_rfl⟩
  | succ n ih =>
    rw [treeReach_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-! ### The weights of the clusters -/

section Weights

variable {n : ℕ}

/-- The leaves of the tree. -/
def treeLeaves (n : ℕ) : Finset (TreeVertex n) :=
  univ.image (leafVertex n)

/-- The weight `2 ^ b`, where `b` is the number of the clusters that contain a leaf. -/
noncomputable def leafWeight (n : ℕ) (ω : TreeEdge n → Bool) : ℝ :=
  ((binaryTree n).conn ω).freeWeight (treeLeaves n) ∅

/-- The weight `2 ^ b`, where `b` is the number of the clusters that contain a leaf and do not
contain the root. -/
noncomputable def farWeight (n : ℕ) (ω : TreeEdge n → Bool) : ℝ :=
  ((binaryTree n).conn ω).freeWeight (treeLeaves n) {treeRoot n}

open Classical in
/-- The weight `leafWeight` on the event that the root is not joined to a leaf. -/
noncomputable def missedLeafWeight (n : ℕ) (ω : TreeEdge n → Bool) : ℝ :=
  if ∃ v ∈ treeLeaves n, (binaryTree n).conn ω (treeRoot n) v then 0 else leafWeight n ω

theorem leafWeight_eq (ω : TreeEdge n → Bool) :
    leafWeight n ω = 2 * farWeight n ω - missedLeafWeight n ω := by
  classical
  by_cases h : ∃ v ∈ treeLeaves n, (binaryTree n).conn ω (treeRoot n) v
  · rw [missedLeafWeight, ite_eq_left h, sub_zero]
    exact Setoid.freeWeight_eq_two_mul_of_exists h
  · rw [missedLeafWeight, ite_eq_right h, farWeight, Setoid.freeWeight_singleton_of_not_exists h,
      leafWeight]
    ring

theorem missedLeafWeight_of_not_exists {ω : TreeEdge n → Bool}
    (h : ¬∃ v ∈ treeLeaves n, (binaryTree n).conn ω (treeRoot n) v) :
    missedLeafWeight n ω = farWeight n ω := by
  classical
  rw [missedLeafWeight, ite_eq_right h, farWeight, Setoid.freeWeight_singleton_of_not_exists h,
    leafWeight]

theorem treeLeaves_succ (n : ℕ) : treeLeaves (n + 1) =
    (treeLeaves n).image (branchVertex true) ∪ (treeLeaves n).image (branchVertex false) := by
  ext v
  simp only [treeLeaves, mem_union, mem_image, mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨_ | _, a⟩, rfl⟩
    exacts [.inr ⟨a, rfl⟩, .inl ⟨a, rfl⟩]
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [⟨(true, a), rfl⟩, ⟨(false, a), rfl⟩]

theorem exists_treeLeaves_succ_iff (ω : TreeEdge (n + 1) → Bool) :
    (∃ v ∈ treeLeaves (n + 1), (binaryTree (n + 1)).conn ω (treeRoot (n + 1)) v) ↔
      ∃ b, ω (stemEdge n b) = true ∧
        ∃ v ∈ treeLeaves n, (binaryTree n).conn (branchConfig b ω) (treeRoot n) v := by
  rw [treeLeaves_succ]
  constructor
  · rintro ⟨v, hv, h⟩
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨w, hw, rfl⟩ := mem_image.1 hv <;>
      obtain ⟨h1, h2⟩ := (binaryTree_conn_root ω _).1 h
    exacts [⟨true, h1, w, hw, h2⟩, ⟨false, h1, w, hw, h2⟩]
  · rintro ⟨_ | _, h1, w, hw, h2⟩
    · exact ⟨_, mem_union_right _ (mem_image_of_mem _ hw), (binaryTree_conn_root ω _).2 ⟨h1, h2⟩⟩
    · exact ⟨_, mem_union_left _ (mem_image_of_mem _ hw), (binaryTree_conn_root ω _).2 ⟨h1, h2⟩⟩

/-- **The weights of the two branches are multiplied.** -/
theorem farWeight_succ (ω : TreeEdge (n + 1) → Bool) : farWeight (n + 1) ω =
    ∏ b, if ω (stemEdge n b) = true then farWeight n (branchConfig b ω) else
      leafWeight n (branchConfig b ω) := by
  have hbranch : ∀ b, ((binaryTree (n + 1)).conn ω).freeWeight
      ((treeLeaves n).image (branchVertex b)) {treeRoot (n + 1)} =
        if ω (stemEdge n b) = true then farWeight n (branchConfig b ω) else
          leafWeight n (branchConfig b ω) := by
    intro b
    have hroot : ∀ v, (binaryTree (n + 1)).conn ω (branchVertex b v) (treeRoot (n + 1)) ↔
        ω (stemEdge n b) = true ∧
          (binaryTree n).conn (branchConfig b ω) v (treeRoot n) := fun v => by
      rw [((binaryTree (n + 1)).conn ω).comm', binaryTree_conn_root,
        ((binaryTree n).conn (branchConfig b ω)).comm']
    split_ifs with h
    · refine Setoid.freeWeight_image (fun u _ v _ => binaryTree_conn_branch ω u v) fun u _ => ?_
      simp only [mem_singleton, forall_eq, hroot, h, true_and]
    · refine Setoid.freeWeight_image (fun u _ v _ => binaryTree_conn_branch ω u v) fun u _ => ?_
      simp only [mem_singleton, forall_eq, hroot, h, Bool.false_eq_true, false_and,
        not_false_eq_true, notMem_empty, IsEmpty.forall_iff, implies_true]
  rw [farWeight, treeLeaves_succ, Setoid.freeWeight_union_left, hbranch, hbranch,
    Fintype.prod_bool]
  intro u hu v hv h
  obtain ⟨u, -, rfl⟩ := mem_image.1 hu
  obtain ⟨v, -, rfl⟩ := mem_image.1 hv
  exact ⟨_, mem_singleton_self _, binaryTree_conn_branches (b := true) ω h⟩

theorem missedLeafWeight_succ (ω : TreeEdge (n + 1) → Bool) : missedLeafWeight (n + 1) ω =
    ∏ b, if ω (stemEdge n b) = true then missedLeafWeight n (branchConfig b ω) else
      leafWeight n (branchConfig b ω) := by
  classical
  by_cases h : ∃ v ∈ treeLeaves (n + 1), (binaryTree (n + 1)).conn ω (treeRoot (n + 1)) v
  · obtain ⟨b, hb, hv⟩ := (exists_treeLeaves_succ_iff ω).1 h
    rw [missedLeafWeight, ite_eq_left h]
    symm
    refine prod_eq_zero (mem_univ b) ?_
    rw [ite_eq_left hb, missedLeafWeight, ite_eq_left hv]
  · rw [missedLeafWeight_of_not_exists h, farWeight_succ]
    refine prod_congr rfl fun b _ => ?_
    split_ifs with hb
    · exact (missedLeafWeight_of_not_exists fun hv =>
        h ((exists_treeLeaves_succ_iff ω).2 ⟨b, hb, hv⟩)).symm
    · rfl

/-- The mean of `farWeight` for fair edges. -/
noncomputable def meanFar (n : ℕ) : ℝ := bernExp (fun _ => 1 / 2) (farWeight n)

/-- The mean of `missedLeafWeight` for fair edges. -/
noncomputable def meanMiss (n : ℕ) : ℝ := bernExp (fun _ => 1 / 2) (missedLeafWeight n)

theorem meanLeaf_eq (n : ℕ) :
    bernExp (fun _ => 1 / 2) (leafWeight n) = 2 * meanFar n - meanMiss n := by
  rw [funext (leafWeight_eq (n := n)), bernExp_sub, bernExp_const_mul]
  rfl

theorem meanFar_succ (n : ℕ) : meanFar (n + 1) = ((3 * meanFar n - meanMiss n) / 2) ^ 2 := by
  have h := bernExp_binaryTree (n := n) fun _ c y =>
    if c = true then farWeight n y else leafWeight n y
  rw [meanFar, funext (farWeight_succ (n := n)), h]
  simp only [↓reduceIte, Bool.false_eq_true, prod_const, card_univ, Fintype.card_bool]
  rw [meanLeaf_eq, meanFar]
  ring

theorem meanMiss_succ (n : ℕ) : meanMiss (n + 1) = meanFar n ^ 2 := by
  have h := bernExp_binaryTree (n := n) fun _ c y =>
    if c = true then missedLeafWeight n y else leafWeight n y
  rw [meanMiss, funext (missedLeafWeight_succ (n := n)), h]
  simp only [↓reduceIte, Bool.false_eq_true, prod_const, card_univ, Fintype.card_bool]
  rw [meanLeaf_eq, meanMiss]
  ring

theorem meanFar_zero : meanFar 0 = 1 := by
  have h : farWeight 0 = fun _ => 1 := funext fun ω => by
    rw [farWeight, Setoid.freeWeight_def]
    refine (congrArg _ (card_eq_zero.2 (eq_empty_of_forall_notMem fun C hC => ?_))).trans
      (pow_zero _)
    obtain ⟨s, -, hs, -⟩ := Setoid.mem_freeClasses.1 hC
    exact hs _ (mem_singleton_self _) (Setoid.refl' _ _)
  rw [meanFar, h, bernExp_const]

theorem meanMiss_zero : meanMiss 0 = 0 := by
  classical
  have h : missedLeafWeight 0 = fun _ => 0 := funext fun ω =>
    ite_eq_left ⟨leafVertex 0 (), mem_image_of_mem _ (mem_univ _), Setoid.refl' _ _⟩
  rw [meanMiss, h, bernExp_const]

/-- The weighted probability that the root is joined to a leaf is at most `8 / (3 n + 8)`. -/
theorem meanFar_sub_meanMiss_le (n : ℕ) : 0 ≤ meanMiss n ∧ meanMiss n < meanFar n ∧
    (1 + 3 / 8 * n) * (2 * (meanFar n - meanMiss n)) ≤ 2 * meanFar n - meanMiss n := by
  induction n with
  | zero =>
    rw [meanFar_zero, meanMiss_zero]
    norm_num
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [meanFar_succ, meanMiss_succ]
    generalize meanFar n = a at *
    generalize meanMiss n = d at *
    have had : 0 < a - d := sub_pos.2 h1
    refine ⟨sq_nonneg _, by nlinarith, ?_⟩
    have e1 : ((3 * a - d) / 2) ^ 2 - a ^ 2 = (5 * a - d) * (a - d) / 4 := by ring
    have h3 : (1 + 3 / 8 * (n : ℝ)) * (2 * (a - d)) * (5 * a - d) ≤ (2 * a - d) * (5 * a - d) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [e1]
    push_cast
    nlinarith [mul_pos had had]

end Weights

end Percolation
