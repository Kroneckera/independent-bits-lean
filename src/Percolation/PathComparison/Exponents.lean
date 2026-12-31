/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Percolation.Network.Target
public import Percolation.PathComparison.FairTreeMeans
public import Percolation.PathComparison.Main

/-!
# How good are the exponents of the path comparison and of the cube bound?

Outline: `GUIDE.md` §5.6. Source: *Monotone Functions of Independent Bits*, the chapter on the
comparison with fixed paths; the example for the path comparison is due to Feng.

* `exists_pathComparison_gt`: the exponent `1 / 3` in the path comparison
  (`Network.IsBond.pathComparison_sup'`) cannot be replaced by a number `s > 1 / 2`.
* `exists_cube_freeWeight_gt`: the exponent `3` in the cube bound
  (`Network.IsBond.cube_freeWeight_le`) cannot be replaced by a smaller number.

Both examples are the fair binary tree of large depth `n` (`binaryTree`) with one more vertex, the
target. In the first one every leaf is joined to the target by an edge that is closed with
probability `x`, in the second one only the root is. For `x = 1` there is equality in both
inequalities, and the derivatives at `x = 1`, from `PathComparison/FairTreeMeans`, decide what
happens for `x` below `1`. Let `ρ_n` be the probability that the root is joined to a leaf. The first
inequality requires `s (1 + n / 2) ≤ 1 / ρ_n`, and the second one `k ≥ 2 (1 + 3 n / 8) ρ_n`. Since
`n ρ_n → 4`, the limits are `s ≤ 1 / 2` and `k ≥ 3`.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace Percolation

/-! ### The path comparison: the exponent is at most `1 / 2` -/

section Path

variable {n : ℕ}

/-- The binary tree with a target that is joined to every leaf. -/
abbrev leafTarget (n : ℕ) : Network (Option (TreeVertex n)) (TreeEdge n ⊕ TreeLeaf n) :=
  (binaryTree n).withTarget (leafVertex n)

/-- The leaves in the network with a target. -/
def leafSet (n : ℕ) : Finset (Option (TreeVertex n)) :=
  univ.image fun a => some (leafVertex n a)

/-- If the open edges of a configuration that joins the root to the leaf `a` lie in the set `W`, the
ray of `a` lies in `W`. -/
theorem leafRay_subset : ∀ (n : ℕ) (a : TreeLeaf n) {ω : TreeEdge n → Bool}
    {W : Finset (TreeVertex n)}, (∀ e, ω e = true → (binaryTree n).members e ⊆ W) →
      treeRoot n ∈ W → (binaryTree n).conn ω (treeRoot n) (leafVertex n a) → leafRay n a ⊆ W
  | 0, _, _, _, _, hroot, _ => singleton_subset_iff.2 hroot
  | n + 1, (b, a), ω, W, hW, hroot, h => by
    obtain ⟨hs, h⟩ := (binaryTree_conn_root ω _).1 h
    refine insert_subset hroot (image_subset_iff.2 fun u hu => ?_)
    have hb : treeRoot n ∈ W.preimage (branchVertex b) (branchVertex_injective b).injOn :=
      mem_preimage.2 (hW _ hs (by rw [members_stemEdge]; simp))
    refine mem_preimage.1 (leafRay_subset n a (ω := branchConfig b ω) (fun e he v hv => ?_) hb h hu)
    exact mem_preimage.2 (hW _ he (by rw [members_branchEdge]; exact mem_map_of_mem _ hv))

/-- A walk in the network with all edges open is a connection by the edges inside its support. -/
theorem Network.IsBond.conn_of_walk {V E : Type*} [DecidableEq V] {G : Network V E}
    (hG : G.IsBond) {W : Finset V} {x y : V} (γ : (G.openGraph fun _ => true).Walk x y)
    (hγ : ∀ v ∈ γ.support, v ∈ W) : G.conn (fun e => decide (G.members e ⊆ W)) x y := by
  induction γ with
  | nil => exact (G.conn _).refl' _
  | @cons x z y h γ ih =>
    rw [SimpleGraph.Walk.support_cons] at hγ
    refine (G.conn _).trans' ?_ (ih fun v hv => hγ v (List.mem_cons_of_mem _ hv))
    obtain ⟨hxz, e, -, hx, hz⟩ := G.openGraph_adj.1 h
    refine Network.conn_of_mem_members (e := e) (decide_eq_true ?_) hx hz
    have hsub : {x, z} ⊆ G.members e := insert_subset hx (singleton_subset_iff.2 hz)
    have heq : {x, z} = G.members e :=
      eq_of_subset_of_card_le hsub ((hG e).trans (card_pair hxz).ge)
    rw [← heq]
    exact insert_subset (hγ x (List.mem_cons_self ..)) (singleton_subset_iff.2
      (hγ z (List.mem_cons_of_mem _ γ.start_mem_support)))

/-- A path from the root that stops at its first leaf contains the ray of this leaf. -/
theorem exists_leafRay_subset {C : Finset (Option (TreeVertex n))}
    (hC : C ∈ (leafTarget n).hittingPaths (some (treeRoot n)) (leafSet n)) :
    ∃ a, (leafRay n a).image some ⊆ C := by
  obtain ⟨v, hv, γ, -, hfirst, rfl⟩ := Network.mem_hittingPaths.1 hC
  obtain ⟨a, -, rfl⟩ := mem_image.1 hv
  refine ⟨a, ?_⟩
  have hconn := ((isBond_binaryTree n).withTarget (t := leafVertex n)).conn_of_walk
    (W := γ.support.toFinset) γ fun v hv => List.mem_toFinset.2 hv
  set ω : TreeEdge n ⊕ TreeLeaf n → Bool := fun e =>
    decide (((binaryTree n).withTarget (leafVertex n)).members e ⊆ γ.support.toFinset)
  -- a leaf with an open edge to the target is the last vertex of the path
  have htree : (binaryTree n).conn (ω ∘ .inl) (treeRoot n) (leafVertex n a) := by
    rcases Network.conn_withTarget_some_iff.1 hconn with h | ⟨⟨a', ha', h⟩, -⟩
    · exact h
    · have hmem : some (leafVertex n a') ∈ γ.support :=
        List.mem_toFinset.1 (of_decide_eq_true ha' (mem_insert_self _ _))
      rwa [Option.some.inj (hfirst _ hmem (mem_image_of_mem _ (mem_univ a')))] at h
  refine image_subset_iff.2 fun u hu => ?_
  have hroot : treeRoot n ∈ γ.support.toFinset.preimage some (Option.some_injective _).injOn :=
    mem_preimage.2 (List.mem_toFinset.2 γ.start_mem_support)
  refine mem_preimage.1 (leafRay_subset n a (ω := ω ∘ .inl) (fun e he v hv => ?_) hroot htree hu)
  exact mem_preimage.2 (of_decide_eq_true he (mem_map_of_mem Function.Embedding.some hv))

/-- The biases: fair edges in the tree, and edges of probability `ε` to the target. -/
noncomputable def leafBias (n : ℕ) (ε : ℝ) : TreeEdge n ⊕ TreeLeaf n → ℝ :=
  Sum.elim (fun _ => 1 / 2) fun _ => ε

theorem isBias_leafBias {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsBias (leafBias n ε)
  | .inl _ => by norm_num [leafBias]
  | .inr _ => ⟨h0, h1⟩

/-- The probability that the root misses the target. -/
theorem bernProb_root_target (ε : ℝ) : bernProb (leafBias n ε)
    {ω | ¬(leafTarget n).conn ω (some (treeRoot n)) none} = meanRootFactor n (1 - ε) := by
  classical
  refine Eq.trans ?_ (bernProb_forall_inr (fun _ => 1 / 2) ε fun ω a =>
    (binaryTree n).conn ω (treeRoot n) (leafVertex n a))
  refine congrArg _ (Set.ext fun ω => (not_congr Network.conn_withTarget_none_iff).trans ?_)
  rw [not_exists]
  refine forall_congr' fun a => ?_
  rw [not_and', Bool.not_eq_true]

/-- The probability that no leaf is joined to the root. -/
theorem bernProb_not_root_leaf (ε : ℝ) : bernProb (leafBias n ε)
    {ω | ¬∃ a ∈ leafSet n, (leafTarget n).conn ω (some (treeRoot n)) a} = meanRootFactor n 0 := by
  classical
  have h : ∀ ω : TreeEdge n ⊕ TreeLeaf n → Bool,
      (∃ a ∈ leafSet n, (leafTarget n).conn ω (some (treeRoot n)) a) ↔
        ∃ a, (binaryTree n).conn (ω ∘ .inl) (treeRoot n) (leafVertex n a) := fun ω => by
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a, -, rfl⟩ := mem_image.1 hv
      exact (Network.conn_withTarget_some_iff.1 h).elim (fun h => ⟨a, h⟩)
        fun ⟨⟨a', _, h⟩, _⟩ => ⟨a', h⟩
    · rintro ⟨a, h⟩
      exact ⟨_, mem_image_of_mem _ (mem_univ a), Network.conn_withTarget_some_iff.2 (.inl h)⟩
  simp only [h]
  rw [bernProb_def, leafBias, bernExp_sumElim, meanRootFactor]
  refine bernExp_congr _ fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  change bernExp _ (fun _ => if ¬∃ a, (binaryTree n).conn ω (treeRoot n) (leafVertex n a) then
    (1 : ℝ) else 0) = _
  rw [bernExp_const, rootFactor_zero_right, ite_not]

/-- The probability that a path misses the target is at most that of a ray. -/
theorem bernProb_path_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : Finset (Option (TreeVertex n))}
    (hC : C ∈ (leafTarget n).hittingPaths (some (treeRoot n)) (leafSet n)) :
    bernProb (leafBias n ε) {ω | ∀ v ∈ C, ∀ t ∈ ({none} : Finset _), ¬(leafTarget n).conn ω v t} ≤
      (1 - ε) * ∏ j ∈ range n, (meanRootFactor j (1 - ε) + 1) / 2 := by
  classical
  obtain ⟨a, ha⟩ := exists_leafRay_subset hC
  rw [← bernExp_rayFactor n a]
  refine le_of_le_of_eq (bernProb_mono (isBias_leafBias h0 h1) fun ω hω => ?_)
    (bernProb_forall_inr (fun _ => 1 / 2) ε fun ω a' =>
      ∃ u ∈ leafRay n a, (binaryTree n).conn ω u (leafVertex n a'))
  rintro a' ⟨u, hu, hua⟩
  by_contra h
  exact hω (some u) (ha (mem_image_of_mem _ hu)) none (mem_singleton_self _)
    (Network.conn_withTarget_none_iff.2 ⟨a', by simpa using h, hua⟩)

end Path

/-! ### Small probabilities -/

/-- A function that vanishes at `1` with a negative derivative is positive somewhere below `1`. -/
private theorem exists_pos_of_hasDerivAt {Φ : ℝ → ℝ} {c : ℝ} (h : HasDerivAt Φ c 1) (h1 : Φ 1 = 0)
    (hc : c < 0) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Φ x := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hc)
  have hs' : ∀ᶠ x in 𝓝[<] (1 : ℝ), slope Φ 1 x < 0 :=
    hs.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  obtain ⟨x, hx, hx1⟩ := (hs'.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨x, hx1, ?_⟩
  rw [slope_def_field, h1, sub_zero, div_neg_iff] at hx
  exact (hx.resolve_right fun h => absurd h.2 (by linarith [hx1.2])).1

/-- **The exponent of the path comparison is at most `1 / 2`.** For every `s > 1 / 2` there are a
bond network, a vertex `o` and sets `A`, `T` with `P(o ∼ A) > 0` and
`P(o ≁ T | o ∼ A) > (max_γ P(γ ≁ T)) ^ s`, where `γ` runs over the self-avoiding paths from `o` that
stop at their first vertex in `A`: the fair binary tree with its root `o`, its leaves `A`, and a
target that is joined to every leaf by an edge of small probability. -/
theorem exists_pathComparison_gt {s : ℝ} (hs : 1 / 2 < s) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E) (p : E → ℝ) (o : V) (A T : Finset V)
      (hA : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}), G.IsBond ∧ IsBias p ∧
        ((G.hittingPaths o A).sup' (G.hittingPaths_nonempty hA) fun C =>
          bernProb p {ω | ∀ v ∈ C, ∀ t ∈ T, ¬G.conn ω v t}) ^ s <
            bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} /
              bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := by
  -- a depth for which the comparison of the first orders fails
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 < s * (n * treeReach n / 2) := by
    have h := (tendsto_mul_treeReach.div_const 2).const_mul s
    exact (h.eventually (lt_mem_nhds (by linarith : 1 < s * (4 / 2)))).exists
  obtain ⟨hρ0, hρ1⟩ := treeReach_pos n
  have hρ : 1 - meanRootFactor n 0 = treeReach n := rfl
  obtain ⟨hf1, hf⟩ := hasDerivAt_meanRootFactor n
  obtain ⟨hg1, hg⟩ := hasDerivAt_rayMean n
  have hΦ := ((hf.sub_const (meanRootFactor n 0)).div_const (treeReach n)).fun_sub
    (hg.rpow_const (p := s) (.inl (by rw [hg1]; exact one_ne_zero)))
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := exists_pos_of_hasDerivAt hΦ
    (by rw [hg1, hf1, hρ, div_self hρ0.ne', Real.one_rpow, sub_self]) (by
      rw [hg1, Real.one_rpow, mul_one, sub_neg, div_lt_iff₀ hρ0]
      have : 0 < s * treeReach n := mul_pos (by linarith) hρ0
      linarith)
  have hε0 : 0 ≤ 1 - x := by linarith
  have hε1 : 1 - x ≤ 1 := by linarith
  have hp := isBias_leafBias (n := n) hε0 hε1
  -- the probabilities
  have hreach : bernProb (leafBias n (1 - x))
      {ω | ∃ a ∈ leafSet n, (leafTarget n).conn ω (some (treeRoot n)) a} = treeReach n := by
    rw [treeReach, ← bernProb_not_root_leaf (1 - x), ← bernProb_compl]
    congr 1
    ext ω
    simp
  have hmiss : bernProb (leafBias n (1 - x))
      {ω | (∃ a ∈ leafSet n, (leafTarget n).conn ω (some (treeRoot n)) a) ∧
        ∀ t ∈ ({none} : Finset _), ¬(leafTarget n).conn ω (some (treeRoot n)) t} =
          meanRootFactor n x - meanRootFactor n 0 := by
    have h1 := bernProb_root_target (n := n) (1 - x)
    have h2 := bernProb_not_root_leaf (n := n) (1 - x)
    rw [sub_sub_cancel] at h1
    rw [← h1, ← h2, eq_sub_iff_add_eq, ← bernProb_union_disjoint]
    · congr 1
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, mem_singleton, forall_eq]
      refine ⟨fun h => h.elim And.right fun h ht => h ?_, fun h => ?_⟩
      · obtain ⟨a, -, ha⟩ := Network.conn_withTarget_none_iff.1 ht
        exact ⟨_, mem_image_of_mem _ (mem_univ a), Network.conn_withTarget_some_iff.2 (.inl ha)⟩
      · exact (em _).imp (fun h' => ⟨h', h⟩) id
    · exact Set.disjoint_left.2 fun ω h h' => h' h.1
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, leafTarget n,
    leafBias n (1 - x), some (treeRoot n), leafSet n, {none}, by rw [hreach]; exact hρ0,
    (isBond_binaryTree n).withTarget, hp, ?_⟩
  rw [hmiss]
  refine lt_of_lt_of_eq ?_ (congrArg (_ / ·) hreach.symm)
  refine lt_of_le_of_lt (Real.rpow_le_rpow ?_ (sup'_le _ _ fun C hC => ?_) (by linarith))
    (sub_pos.1 hx)
  · obtain ⟨C, hC⟩ := Network.hittingPaths_nonempty (G := leafTarget n) (p := leafBias n (1 - x))
      (o := some (treeRoot n)) (A := leafSet n) (by rw [hreach]; exact hρ0)
    exact (bernProb_nonneg hp _).trans (le_sup' (fun C : Finset _ => bernProb (leafBias n (1 - x))
      {ω | ∀ v ∈ C, ∀ t ∈ ({none} : Finset _), ¬(leafTarget n).conn ω v t}) hC)
  · have := bernProb_path_le hε0 hε1 hC
    rwa [sub_sub_cancel] at this

/-! ### The cube bound: the exponent is at least `3` -/

section Cube

variable {n : ℕ}

/-- The binary tree with a target that is joined to the root. -/
abbrev rootTarget (n : ℕ) : Network (Option (TreeVertex n)) (TreeEdge n ⊕ Unit) :=
  (binaryTree n).withTarget fun _ => treeRoot n

theorem leafSet_eq_image (n : ℕ) : leafSet n = (treeLeaves n).image some := by
  rw [treeLeaves, image_image]
  rfl

section RootTarget

variable (ω : TreeEdge n ⊕ Unit → Bool)

private theorem rootTarget_conn_none_iff (u : TreeVertex n) : (rootTarget n).conn ω (some u) none ↔
    ω (.inr ()) = true ∧ (binaryTree n).conn (ω ∘ .inl) u (treeRoot n) :=
  Network.conn_withTarget_none_iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

private theorem rootTarget_conn_some_iff (u v : TreeVertex n) :
    (rootTarget n).conn ω (some u) (some v) ↔ (binaryTree n).conn (ω ∘ .inl) u v :=
  Network.conn_withTarget_some_iff.trans ⟨fun h => h.elim id fun ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ =>
    ((binaryTree n).conn _).trans' h1 (((binaryTree n).conn _).symm' h2), .inl⟩

private theorem freeWeight_rootTarget : ((rootTarget n).conn ω).freeWeight (leafSet n) {none} =
    if ω (.inr ()) = true then farWeight n (ω ∘ .inl) else leafWeight n (ω ∘ .inl) := by
  rw [leafSet_eq_image]
  split_ifs with h
  · refine Setoid.freeWeight_image (fun u _ v _ => rootTarget_conn_some_iff ω u v) fun u _ => ?_
    simp only [mem_singleton, forall_eq, rootTarget_conn_none_iff, h, true_and]
  · refine Setoid.freeWeight_image (fun u _ v _ => rootTarget_conn_some_iff ω u v) fun u _ => ?_
    simp only [mem_singleton, forall_eq, rootTarget_conn_none_iff, h, Bool.false_eq_true, false_and,
      not_false_eq_true, notMem_empty, IsEmpty.forall_iff, implies_true]

private theorem disjoint_rootTarget_iff :
    Disjoint (leafSet n) ((rootTarget n).cluster ω {none}) ↔ ¬(ω (.inr ()) = true ∧
      ∃ v ∈ treeLeaves n, (binaryTree n).conn (ω ∘ .inl) (treeRoot n) v) := by
  rw [Network.disjoint_cluster_iff_apart, leafSet_eq_image]
  simp only [Setoid.Apart, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_singleton, forall_eq, rootTarget_conn_none_iff, not_and, not_exists]
  exact ⟨fun h hr v hv hc => h v hv hr (((binaryTree n).conn _).symm' hc),
    fun h v hv hr hc => h hr v hv (((binaryTree n).conn _).symm' hc)⟩

end RootTarget

/-- **The exponent `3` of the cube bound is optimal.** For every `k < 3` there are a bond network
and sets `S`, `A`, `T` with `E[2 ^ b; S ≁ T] ^ k > P(S ≁ T) E[2 ^ b] ^ k`, where `b` is the number
of the clusters that meet `S` and do not meet `A`: the fair binary tree with the set `S` of its
leaves, and a target `A = T` that is joined to the root by an edge of small probability. -/
theorem exists_cube_freeWeight_gt {k : ℝ} (hk : k < 3) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E) (p : E → ℝ) (S A T : Finset V), G.IsBond ∧ IsBias p ∧
        G.avoidProb p S T * (bernExp p fun ω => (G.conn ω).freeWeight S A) ^ k <
          (bernExp p fun ω => if Disjoint S (G.cluster ω T) then (G.conn ω).freeWeight S A
            else 0) ^ k := by
  classical
  -- a depth for which the comparison of the first orders fails
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k < 3 / 4 * (n * treeReach n) := by
    have h := tendsto_mul_treeReach.const_mul (3 / 4)
    exact (h.eventually (lt_mem_nhds (by linarith : k < 3 / 4 * 4))).exists
  obtain ⟨hρ0, -⟩ := treeReach_pos n
  obtain ⟨hd0, hda, hσ⟩ := meanFar_sub_meanMiss_le n
  obtain ⟨a, ha⟩ : ∃ a, a = meanFar n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = meanMiss n := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = treeReach n := ⟨_, rfl⟩
  rw [← ha, ← hd] at hσ hda
  rw [← hd] at hd0
  rw [← hρ] at hρ0 hn
  have hζ : 0 < 2 * a - d := by linarith
  have hkey : k * (a - d) < ρ * (2 * a - d) := by
    have h1 : k * (a - d) < 3 / 4 * (n * ρ) * (a - d) :=
      mul_lt_mul_of_pos_right hn (sub_pos.2 hda)
    have h2 := mul_le_mul_of_nonneg_left hσ hρ0.le
    have h3 := mul_pos hρ0 (sub_pos.2 hda)
    linarith
  have hM : HasDerivAt (fun x : ℝ => x * (2 * a - d) + (1 - x) * d) (2 * a - 2 * d) 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).mul_const (2 * a - d)).fun_add
      (((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul_const d) using 1
    ring
  have hZ : HasDerivAt (fun x : ℝ => x * (2 * a - d) + (1 - x) * a) (a - d) 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).mul_const (2 * a - d)).fun_add
      (((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul_const a) using 1
    ring
  have hP : HasDerivAt (fun x : ℝ => x + (1 - x) * (1 - ρ)) ρ 1 := by
    convert (hasDerivAt_id' (1 : ℝ)).fun_add
      (((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul_const (1 - ρ)) using 1
    ring
  have h1M : (1 : ℝ) * (2 * a - d) + (1 - 1) * d = 2 * a - d := by ring
  have h1Z : (1 : ℝ) * (2 * a - d) + (1 - 1) * a = 2 * a - d := by ring
  have h1P : (1 : ℝ) + (1 - 1) * (1 - ρ) = 1 := by ring
  have hΦ := (hM.rpow_const (p := k) (.inl (by rw [h1M]; exact hζ.ne'))).fun_sub
    (hP.fun_mul (hZ.rpow_const (p := k) (.inl (by rw [h1Z]; exact hζ.ne'))))
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := exists_pos_of_hasDerivAt hΦ
    (by rw [h1M, h1Z, h1P, one_mul, sub_self]) (by
      rw [h1M, h1Z, h1P, one_mul]
      have hpow : (2 * a - d) ^ k = (2 * a - d) ^ (k - 1) * (2 * a - d) := by
        rw [← Real.rpow_add_one hζ.ne', sub_add_cancel]
      have hpos : 0 < (2 * a - d) ^ (k - 1) := Real.rpow_pos_of_pos hζ _
      rw [hpow]
      have := mul_lt_mul_of_pos_left hkey hpos
      linarith)
  -- the three means
  let p : TreeEdge n ⊕ Unit → ℝ := Sum.elim (fun _ => 1 / 2) fun _ => 1 - x
  have hp : IsBias p
    | .inl _ => by norm_num [p]
    | .inr _ => ⟨show 0 ≤ 1 - x by linarith, show 1 - x ≤ 1 by linarith⟩
  have eZ : (bernExp p fun ω => ((rootTarget n).conn ω).freeWeight (leafSet n) {none}) =
      x * (2 * a - d) + (1 - x) * a := by
    simp only [freeWeight_rootTarget]
    rw [bernExp_ite_inr, meanLeaf_eq, ha, hd]
    change (1 - x) * meanFar n + _ = _
    ring
  have eM : (bernExp p fun ω => if Disjoint (leafSet n) ((rootTarget n).cluster ω {none}) then
      ((rootTarget n).conn ω).freeWeight (leafSet n) {none} else 0) =
        x * (2 * a - d) + (1 - x) * d := by
    have h : ∀ ω : TreeEdge n ⊕ Unit → Bool,
        (if Disjoint (leafSet n) ((rootTarget n).cluster ω {none}) then
          ((rootTarget n).conn ω).freeWeight (leafSet n) {none} else 0) =
            if ω (.inr ()) = true then missedLeafWeight n (ω ∘ .inl)
            else leafWeight n (ω ∘ .inl) := by
      intro ω
      simp only [disjoint_rootTarget_iff, freeWeight_rootTarget]
      by_cases hr : ω (.inr ()) = true
      · simp only [hr, true_and, ↓reduceIte]
        by_cases hv : ∃ v ∈ treeLeaves n, (binaryTree n).conn (ω ∘ .inl) (treeRoot n) v
        · rw [ite_eq_right (not_not.2 hv), missedLeafWeight, ite_eq_left hv]
        · rw [ite_eq_left hv, missedLeafWeight_of_not_exists hv]
      · simp only [hr, Bool.false_eq_true, false_and, not_false_eq_true, ↓reduceIte]
    rw [bernExp_congr p h, bernExp_ite_inr, meanLeaf_eq, ha, hd]
    change (1 - x) * meanMiss n + _ = _
    ring
  have eP : (rootTarget n).avoidProb p (leafSet n) {none} = x + (1 - x) * (1 - ρ) := by
    have h : ∀ ω : TreeEdge n ⊕ Unit → Bool,
        (if Disjoint (leafSet n) ((rootTarget n).cluster ω {none}) then (1 : ℝ) else 0) =
          if ω (.inr ()) = true then rootFactor n 0 (ω ∘ .inl) else 1 := by
      intro ω
      simp only [disjoint_rootTarget_iff, rootFactor_zero_right]
      by_cases hr : ω (.inr ()) = true
      · simp only [hr, true_and, ↓reduceIte, treeLeaves, mem_image, mem_univ, exists_exists_eq_and,
          ite_not]
      · simp only [hr, Bool.false_eq_true, false_and, not_false_eq_true, ↓reduceIte]
    rw [Network.avoidProb_apply, bernExp_congr p h, bernExp_ite_inr (B := fun _ => 1),
      bernExp_const, hρ, treeReach]
    change (1 - x) * meanRootFactor n 0 + _ = _
    ring
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, rootTarget n, p,
    leafSet n, {none}, {none}, (isBond_binaryTree n).withTarget, hp, ?_⟩
  rw [eP]
  refine lt_of_lt_of_eq (lt_of_eq_of_lt ?_ (sub_pos.1 hx)) (congrArg (· ^ k) ?_)
  · exact congrArg (fun z => (x + (1 - x) * (1 - ρ)) * z ^ k) eZ
  · exact eM.symm

end Cube

end Percolation
