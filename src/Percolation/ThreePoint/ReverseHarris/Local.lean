/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Transfer
public import Percolation.Elimination.TwoSet
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.Isolation.Basic

/-!
# The local inequality for the reverse Harris inequality

Outline: `GUIDE.md` §7.2.

Let `x` be a root and `S` a set of far terminals in a bond network. Let `y` be the probability that
`x` is joined to `S` (`Network.reachProb`), `u` the probability of the event `U` that the vertices
of `S` are pairwise disconnected (`Network.farSepProb`), and `D` the probability of both
(`Network.reachSepProb`). The far terminals are indexed by a type `ι` and the root is
`none : Option ι`; the terminals need not be distinct.

**Local inequality** (`Network.reverseHarris_local`): along an edge `{x, w}`
`(u₀ - u₁) (1 - y₀) ≤ D₀ (y₁ - y₀)`, where `0` and `1` mark the erased and the contracted edge.

For each far terminal `j` it is `BHK06`, Theorem 1.1 (`Network.reverseHarris_one`), applied to the
cluster of `x` with the increasing function
`1[x ∼ j] P(the other far terminals are separated off the cluster)` and the decreasing function
`P(w ∼ another far terminal off the cluster)`, together with Harris' inequality in the fresh
exterior.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E ι : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : Option ι → V)
  (p : E → ℝ)

/-! ### Reach and separation -/

/-- `y`: the probability that the root `t none` is joined to a far terminal. -/
noncomputable def reachProb : ℝ :=
  bernProb p {ω | ∃ j, G.conn ω (t none) (t (some j))}

/-- `u`: the probability that the far terminals are pairwise disconnected. -/
noncomputable def farSepProb : ℝ :=
  bernProb p {ω | ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}

/-- `D`: the probability that the root is joined to a far terminal and the far terminals are
pairwise disconnected. -/
noncomputable def reachSepProb : ℝ :=
  bernProb p {ω | (∃ j, G.conn ω (t none) (t (some j))) ∧
    ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}

variable {p}

/-- The probability that the root is joined to no far terminal and the far terminals are separated
is `u - D`. -/
theorem farSepProb_sub_reachSepProb :
    G.farSepProb t p - G.reachSepProb t p = bernProb p {ω | (∀ j, ¬G.conn ω (t none) (t (some j)))
      ∧ ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k} := by
  have h := bernProb_inter_add_bernProb_diff p
    {ω | ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}
    {ω | ∃ j, G.conn ω (t none) (t (some j))}
  have h1 : {ω | ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k} ∩
      {ω | ∃ j, G.conn ω (t none) (t (some j))} =
      {ω | (∃ j, G.conn ω (t none) (t (some j))) ∧
        ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_comm
  have h2 : {ω | ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k} \
      {ω | ∃ j, G.conn ω (t none) (t (some j))} =
      {ω | (∀ j, ¬G.conn ω (t none) (t (some j))) ∧
        ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_exists]
    exact and_comm
  rw [h1, h2] at h
  unfold farSepProb reachSepProb
  linarith

/-! ### One far terminal -/

section OneTerminal

variable (w : V) (j : ι)

/-- The far terminals other than `j` are pairwise disconnected in `ω`. -/
private def SepOthers (ω : E → Bool) : Prop :=
  ∀ a b, a ≠ j → b ≠ j → G.conn ω (t (some a)) (t (some b)) → a = b

/-- The vertex `w` lies outside `C` and is joined in `ω` to a far terminal other than `j`. -/
private def JoinsOther (C : Finset V) (ω : E → Bool) : Prop :=
  w ∉ C ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))

variable [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype E] [DecidableEq E] in
/-- The far terminals are separated and `x` is joined to `t j` if and only if `x` is joined to
`t j` and to no other far terminal, and the other far terminals are separated off the cluster of
`x`. -/
private theorem separated_and_conn_iff (ω : E → Bool) :
    ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧ G.conn ω (t none) (t (some j))) ↔
      Disjoint {t none} (G.cluster ω ((univ.erase j).image fun k => t (some k))) ∧
        t (some j) ∈ G.cluster ω {t none} ∧
          G.SepOthers t j (G.avoid (G.cluster ω {t none}) ω) := by
  have h := G.separated_iff_avoid_cluster (fun k => t (some k)) (mem_univ j) ω
  simp only [mem_univ, true_implies, mem_erase, and_true] at h
  rw [h, G.disjoint_singleton_cluster_image_iff, mem_cluster_singleton]
  simp only [mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [G.cluster_singleton_eq (mem_cluster_singleton.2 h3)] at h2
    exact ⟨fun k hk hc => hk (h1 k ((G.conn ω).trans' ((G.conn ω).symm' h3) hc)), h3,
      fun a b ha hb hc => h2 a ha b hb hc⟩
  · rintro ⟨h1, h3, h2⟩
    refine ⟨⟨fun k hc => by_contra fun hk => h1 k hk ((G.conn ω).trans' h3 hc), ?_⟩, h3⟩
    rw [G.cluster_singleton_eq (mem_cluster_singleton.2 h3)]
    exact fun a ha b hb hc => h2 a b ha hb hc

omit [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] in
/-- If the root `x` is joined to no far terminal except possibly `t j`, then `w` is joined to
another far terminal if and only if it is so off the cluster of `x`. -/
private theorem joinsOther_avoid_iff {ω : E → Bool}
    (hT : ∀ k, k ≠ j → ¬G.conn ω (t none) (t (some k))) :
    G.JoinsOther t w j (G.cluster ω {t none}) (G.avoid (G.cluster ω {t none}) ω) ↔
      ∃ k, k ≠ j ∧ G.conn ω w (t (some k)) := by
  have hiff : w ∉ G.cluster ω {t none} → ∀ k, G.conn (G.avoid (G.cluster ω {t none}) ω) w
      (t (some k)) ↔ G.conn ω w (t (some k)) := fun hw k =>
    G.conn_avoid_iff_of_subset_cluster subset_rfl hw
  refine ⟨fun ⟨hw, k, hk, hc⟩ => ⟨k, hk, (hiff hw k).1 hc⟩, fun ⟨k, hk, hc⟩ => ?_⟩
  have hw : w ∉ G.cluster ω {t none} := fun h =>
    hT k hk ((G.conn ω).trans' (mem_cluster_singleton.1 h) hc)
  exact ⟨hw, k, hk, (hiff hw k).2 hc⟩

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- **One far terminal** (`BHK06`, Theorem 1.1, with Harris' inequality in the fresh exterior).
With `L = {U, x ∼ t j}`, `H = {w ∼ t k for some k ≠ j}` and `R = {x ≁ S}`:
`P(L ∩ H) P(R) ≤ P(L) P(R ∩ H)`. -/
theorem reverseHarris_one [Finite V] [Finite ι] (hp : IsBias p) :
    bernProb p {ω | ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} *
      bernProb p {ω | ∀ k, ¬G.conn ω (t none) (t (some k))} ≤
    bernProb p {ω | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))} *
      bernProb p {ω | (∀ k, ¬G.conn ω (t none) (t (some k))) ∧
        ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ι
  -- the far terminals, and those other than `t j`
  set F : Finset V := univ.image fun k => t (some k)
  set F' : Finset V := (univ.erase j).image fun k => t (some k)
  have hF : F' ⊆ F := image_subset_image (erase_subset j _)
  have hR : ∀ ω, Disjoint {t none} (G.cluster ω F) ↔ ∀ k, ¬G.conn ω (t none) (t (some k)) :=
    fun ω => by rw [G.disjoint_singleton_cluster_image_iff]; simp
  have hR' : ∀ ω, Disjoint {t none} (G.cluster ω F') ↔
      ∀ k, k ≠ j → ¬G.conn ω (t none) (t (some k)) :=
    fun ω => by rw [G.disjoint_singleton_cluster_image_iff]; simp
  -- the two monotone functions of the cluster of the root
  set φ : Finset V → ℝ := fun C => if t (some j) ∈ C then 1 else 0
  set f : Finset V → ℝ := fun C => φ C * bernProb p {ω | G.SepOthers t j (G.avoid C ω)}
  set g : Finset V → ℝ := fun C => bernProb p {ω | G.JoinsOther t w j C (G.avoid C ω)}
  have hφ : ∀ C, 0 ≤ φ C := fun C => by positivity
  have hφm : Monotone φ := Monotone.ite_one_zero fun _ _ hC hj => hC hj
  have hf0 : ∀ C, 0 ≤ f C := fun C => mul_nonneg (hφ C) (bernProb_nonneg hp _)
  have hf : Monotone f := fun C C' hC => mul_le_mul (hφm hC)
    (bernProb_mono hp fun ω hω a b ha hb hc =>
      hω a b ha hb (G.conn_mono (G.avoid_anti hC ω) hc)) (bernProb_nonneg hp _) (hφ C')
  have hg : Antitone g := fun C C' hC => bernProb_mono hp fun ω ⟨hw, k, hk, hc⟩ =>
    ⟨fun h => hw (hC h), k, hk, G.conn_mono (G.avoid_anti hC ω) hc⟩
  -- `P(L)` and `P(R ∩ H)` are weights of `f` and `g`
  have hL : G.rootedWeight p {t none} F' f = bernProb p
      {ω | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))} := by
    have h := G.rootedWeight_mul_fresh p {t none} F' φ fun _ ω =>
      if G.SepOthers t j ω then 1 else 0
    simp only [bernExp_ite_one] at h
    rw [h, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    simp only [φ, G.separated_and_conn_iff t j ω, ite_and, ite_mul, one_mul, zero_mul, F']
  have hRH : G.rootedWeight p {t none} F g = bernProb p
      {ω | (∀ k, ¬G.conn ω (t none) (t (some k))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} := by
    have h := G.rootedWeight_mul_fresh p {t none} F (fun _ => 1) fun C ω =>
      if G.JoinsOther t w j C ω then 1 else 0
    simp only [bernExp_ite_one, one_mul] at h
    rw [h, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    simp only [hR, ite_and]
    exact if_ctx_congr Iff.rfl
      (fun h => if_congr (G.joinsOther_avoid_iff t w j fun k _ => h k) rfl rfl) fun _ => rfl
  -- `P(L ∩ H)` is at most the weight of `f g`, by Harris' inequality in the fresh exterior
  have hLH : bernProb p {ω | ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
      G.conn ω (t none) (t (some j))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} ≤
      G.rootedWeight p {t none} F' fun C => f C * g C := by
    have h := G.rootedWeight_mul_fresh p {t none} F' φ fun C ω =>
      if G.SepOthers t j ω ∧ G.JoinsOther t w j C ω then 1 else 0
    simp only [bernExp_ite_one] at h
    calc _ = G.rootedWeight p {t none} F' fun C => φ C * bernProb p
          {ω | G.SepOthers t j (G.avoid C ω) ∧ G.JoinsOther t w j C (G.avoid C ω)} := by
          rw [h, ← bernExp_ite_one]
          refine bernExp_congr p fun ω => ?_
          simp only [φ, G.separated_and_conn_iff t j ω, and_assoc, ite_and, ite_mul, one_mul,
            zero_mul, F']
          refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
          rw [if_congr (G.joinsOther_avoid_iff t w j ((hR' ω).1 h)) rfl rfl]
      _ ≤ _ := by
          refine rootedWeight_mono G hp _ _ fun C => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hφ C)
          have hS : IsLowerSet {ω | G.SepOthers t j (G.avoid C ω)} := fun ω ω' h hω a b ha hb hc =>
            hω a b ha hb (G.conn_mono (G.avoid_mono C h) hc)
          have hJ : IsUpperSet {ω | G.JoinsOther t w j C (G.avoid C ω)} :=
            fun ω ω' h ⟨hw, k, hk, hc⟩ => ⟨hw, k, hk, G.conn_mono (G.avoid_mono C h) hc⟩
          have h := bernCov_nonpos hp (hJ.monotone_indicator_one (M := ℝ))
            (hS.antitone_indicator_one (M := ℝ))
          rw [bernCov_indicator_one, Set.inter_comm] at h
          exact (sub_nonpos.1 h).trans_eq (mul_comm _ _)
  -- the inequality for two root sets
  have key := G.twoSet_le hp {t none} F' F hf (fun _ _ hC => sub_le_sub_left (hg hC) 1) hf0
    fun C => sub_nonneg.2 (bernProb_le_one hp _)
  rw [inter_eq_left.2 hF, union_eq_right.2 hF] at key
  have hA : G.avoidProb p {t none} F = bernProb p {ω | ∀ k, ¬G.conn ω (t none) (t (some k))} := by
    simp only [avoidProb_apply, hR, bernExp_ite_one]
  simp only [mul_sub, mul_one, rootedWeight_sub, rootedWeight_const, one_mul, hA, hL] at key
  rw [← hRH]
  linarith [mul_le_mul_of_nonneg_right hLH (hA ▸ G.avoidProb_nonneg hp {t none} F)]

end OneTerminal

/-! ### The local inequality -/

section Local

variable [DecidableEq V] [Fintype ι]

/-- Merging `x` and `w` can only separate fewer far terminals: the far-terminal separation loss is
at most the sum over `j` of the probabilities that `x` is joined to `j`, the far terminals are
separated, and `w` is joined to another far terminal. -/
private theorem farSepProb_sub_le_sum (hp : IsBias p) (w : V) :
    G.farSepProb t p - (G.map (contractTo (t none) w)).farSepProb (contractTo (t none) w ∘ t) p ≤
      ∑ j, bernProb p {ω : E → Bool | ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} := by
  set U : Set (E → Bool) := {ω | ∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b} with hU
  set U₁ : Set (E → Bool) := {ω | ∀ a b, (G.map (contractTo (t none) w)).conn ω
    (contractTo (t none) w (t (some a))) (contractTo (t none) w (t (some b))) → a = b} with hU₁
  have hsub : U₁ ⊆ U := fun ω h a b hab =>
    h a b ((G.conn_map_contractTo_iff (t none) w ω (t _) (t _)).2 (Or.inl hab))
  have hdiff : G.farSepProb t p - (G.map (contractTo (t none) w)).farSepProb
      (contractTo (t none) w ∘ t) p = bernProb p (U \ U₁) := by
    have h := bernProb_inter_add_bernProb_diff p U U₁
    rw [Set.inter_eq_right.2 hsub] at h
    change bernProb p U - bernProb p U₁ = _
    linarith
  rw [hdiff]
  have hpt : ∀ ω : E → Bool, (U \ U₁).indicator (1 : (E → Bool) → ℝ) ω ≤
      ∑ j, ({ω : E → Bool | ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))}).indicator
          (1 : (E → Bool) → ℝ) ω := by
    intro ω
    by_cases hω : ω ∈ U \ U₁
    · have hex : ∃ j, ω ∈ {ω : E → Bool | ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
          G.conn ω (t none) (t (some j))) ∧ ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} := by
        have hn : ¬ ∀ a b, (G.map (contractTo (t none) w)).conn ω
            (contractTo (t none) w (t (some a))) (contractTo (t none) w (t (some b))) → a = b :=
          hω.2
        simp only [not_forall] at hn
        obtain ⟨a, b, hc, hab⟩ := hn
        rcases (G.conn_map_contractTo_iff (t none) w ω (t (some a)) (t (some b))).1 hc with
          h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hω.1 a b h) hab
        · exact ⟨a, ⟨hω.1, (G.conn ω).symm' h1⟩, b, Ne.symm hab, h2⟩
        · exact ⟨b, ⟨hω.1, h2⟩, a, hab, (G.conn ω).symm' h1⟩
      obtain ⟨j, hj⟩ := hex
      rw [Set.indicator_of_mem hω]
      exact (Set.indicator_of_mem hj (1 : (E → Bool) → ℝ)).symm.le.trans
        (Finset.single_le_sum (f := fun i => ({ω : E → Bool |
            ((∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
              G.conn ω (t none) (t (some i))) ∧ ∃ k, k ≠ i ∧ G.conn ω w (t (some k))}).indicator
              (1 : (E → Bool) → ℝ) ω)
          (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Finset.mem_univ j))
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  exact (bernExp_mono hp hpt).trans (le_of_eq (bernExp_finset_sum p Finset.univ _))

omit [DecidableEq V] in
/-- The probability that the root is joined to a far terminal and the far terminals are separated,
summed over the far terminal `j` that the root is joined to. -/
private theorem sum_reachProb_sep_le (hp : IsBias p) :
    ∑ j, bernProb p {ω : E → Bool | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))} ≤ G.reachSepProb t p := by
  change _ ≤ bernProb p {ω : E → Bool | (∃ j, G.conn ω (t none) (t (some j))) ∧
    ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}
  have hpt : ∀ ω : E → Bool,
      ∑ j, ({ω : E → Bool | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
        G.conn ω (t none) (t (some j))}).indicator (1 : (E → Bool) → ℝ) ω ≤
      ({ω : E → Bool | (∃ j, G.conn ω (t none) (t (some j))) ∧
        ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}).indicator (1 : (E → Bool) → ℝ) ω := by
    intro ω
    by_cases hD : ω ∈ {ω : E → Bool | (∃ j, G.conn ω (t none) (t (some j))) ∧
        ∀ j k, G.conn ω (t (some j)) (t (some k)) → j = k}
    · obtain ⟨⟨j₀, hj₀⟩, hU⟩ := id hD
      have hz : ∀ j, j ≠ j₀ → ({ω : E → Bool | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b)
          ∧ G.conn ω (t none) (t (some j))}).indicator (1 : (E → Bool) → ℝ) ω = 0 := by
        intro j hj
        refine Set.indicator_of_notMem (fun hL => hj ?_) _
        exact hU j j₀ ((G.conn ω).trans' ((G.conn ω).symm' hL.2) hj₀)
      rw [Finset.sum_eq_single j₀ (fun j _ hne => hz j hne)
        (fun h => absurd (Finset.mem_univ j₀) h)]
      exact (Set.indicator_le_self' (fun _ _ => zero_le_one) ω).trans
        (Set.indicator_of_mem hD (1 : (E → Bool) → ℝ)).symm.le
    · have hz : ∀ j, ({ω : E → Bool | (∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b) ∧
          G.conn ω (t none) (t (some j))}).indicator (1 : (E → Bool) → ℝ) ω = 0 := by
        intro j
        refine Set.indicator_of_notMem ?_ _
        intro hL
        exact hD ⟨⟨j, hL.2⟩, hL.1⟩
      simp only [hz, Finset.sum_const_zero, Set.indicator_of_notMem hD, le_refl]
  calc _ = bernExp p (fun ω => ∑ j, ({ω : E → Bool | (∀ a b, G.conn ω (t (some a)) (t (some b)) →
          a = b) ∧ G.conn ω (t none) (t (some j))}).indicator (1 : (E → Bool) → ℝ) ω) :=
        (bernExp_finset_sum p Finset.univ _).symm
    _ ≤ _ := bernExp_mono hp hpt

omit [Fintype ι] in
/-- The gain `y₁ - y₀` of the root's reach probability along the edge `{x, w}` is nonnegative,
and it dominates the probability that the root is free while `w` reaches a far terminal other
than `j`. -/
private theorem reachProb_gain (hp : IsBias p) (w : V) :
    0 ≤ (G.map (contractTo (t none) w)).reachProb (contractTo (t none) w ∘ t) p -
        G.reachProb t p ∧
      ∀ j, bernProb p {ω : E → Bool | (∀ k, ¬G.conn ω (t none) (t (some k))) ∧
        ∃ k, k ≠ j ∧ G.conn ω w (t (some k))} ≤
        (G.map (contractTo (t none) w)).reachProb (contractTo (t none) w ∘ t) p -
          G.reachProb t p := by
  set A₀ : Set (E → Bool) := {ω | ∃ j, G.conn ω (t none) (t (some j))} with hA₀
  set A₁ : Set (E → Bool) := {ω | ∃ j, (G.map (contractTo (t none) w)).conn ω
    (contractTo (t none) w (t none)) (contractTo (t none) w (t (some j)))} with hA₁
  have hsub : A₀ ⊆ A₁ := fun ω ⟨j, hj⟩ =>
    ⟨j, (G.conn_map_contractTo_iff (t none) w ω (t none) (t (some j))).2 (Or.inl hj)⟩
  have hdiff : (G.map (contractTo (t none) w)).reachProb (contractTo (t none) w ∘ t) p -
      G.reachProb t p = bernProb p (A₁ \ A₀) := by
    have h := bernProb_inter_add_bernProb_diff p A₁ A₀
    rw [Set.inter_eq_right.2 hsub] at h
    change bernProb p A₁ - bernProb p A₀ = _
    linarith
  rw [hdiff]
  refine ⟨bernProb_nonneg hp _, fun j => bernProb_mono hp ?_⟩
  rintro ω ⟨hR, k, _, hw⟩
  exact ⟨⟨k, (G.conn_map_contractTo_iff (t none) w ω (t none) (t (some k))).2
      (Or.inr (Or.inl ⟨(G.conn ω).refl' _, hw⟩))⟩, fun ⟨j, hj⟩ => hR j hj⟩

omit [Fintype ι] in
/-- **The local inequality** along an edge `{x, w}` at the root `x = t none`:
`(u₀ - u₁) (1 - y₀) ≤ D₀ (y₁ - y₀)`. -/
theorem reverseHarris_local [Finite V] [Finite ι] (hp : IsBias p) (w : V) :
    (G.farSepProb t p - (G.map (contractTo (t none) w)).farSepProb (contractTo (t none) w ∘ t) p) *
        (1 - G.reachProb t p) ≤
      G.reachSepProb t p *
        ((G.map (contractTo (t none) w)).reachProb (contractTo (t none) w ∘ t) p -
          G.reachProb t p) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hE, hD⟩ := G.reachProb_gain t hp w
  have hR : 1 - G.reachProb t p =
      bernProb p {ω : E → Bool | ∀ k, ¬G.conn ω (t none) (t (some k))} := by
    have e : {ω : E → Bool | ∀ k, ¬G.conn ω (t none) (t (some k))} =
        {ω : E → Bool | ∃ j, G.conn ω (t none) (t (some j))}ᶜ := by
      ext ω
      simp
    rw [e, bernProb_compl]
    rfl
  rw [hR]
  refine le_trans (mul_le_mul_of_nonneg_right (G.farSepProb_sub_le_sum t hp w)
    (bernProb_nonneg hp _)) ?_
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun j _ => G.reverseHarris_one t w j hp) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD j)
    (bernProb_nonneg hp _)) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (G.sum_reachProb_sep_le t hp) hE

end Local

end Network

end Percolation
