/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.ResampleProtected
public import Percolation.Law.TransformClasses

/-!
# Every hyperedge size is needed

Outline: `GUIDE.md` §3.6.

Let a network have `r ≥ 3` terminals and hyperedges with fewer than `r` members. Let `μ` be the law
of the terminal partition and `I` the probability that a given terminal is joined to no other one.
Then

`I * (1 - I) ≤ (r - 2) * (1 - μ ⊥ - μ ⊤)`,

so if `I` is neither close to `0` nor close to `1`, the partitions between `⊥` and `⊤` cannot be
rare (`Network.isolProb_termLaw_mul_le`, and `isolProb_mul_le_of_mem_closure_rankLaws` for limits of
such laws). Since `μ ⊥ ≤ I ≤ 1 - μ ⊤`, the same bound holds for `μ ⊥ * μ ⊤`
(`Network.termLaw_bot_mul_termLaw_top_le`, `mul_le_of_mem_closure_rankLaws`).

One hyperedge with the members `S`, open with probability `1 / 2` and traced to `S`, gives the mass
`1 / 2` to `⊥` and to `⊤` (`exists_mem_rankLaws_half`), against the bound. Hence the closures of the
laws with hyperedges of at most `k` members grow strictly with `k` (`closure_rankLaws_ssubset`).

*Proof.* Let `X` and `Y` be independent configurations. Let `F₀` be `X` with the hyperedges at the
cluster of the terminal `i` taken from `Y`, and `F_j` the same with the cluster of the terminal `j`
protected (`Network.resampleProtected`). Then `F₀` is independent of the cluster of `i`, and every
`F_j` has the law of `X`. If all terminals are separated in `X` and `i` is not isolated in `F₀`,
then for some `j ≠ i` the terminal `j` is isolated in `F_j` and `i` is not
(`Network.exists_isolated_of_resampleProtected`): the first hyperedge of an open chain from `i` that
meets the cluster of another terminal misses the cluster of some `j`, as it has fewer than `r`
members. Counting the partitions in which these events hold gives the bound
(`Network.bernProb_isolated_add_sum_le`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V E T : Type*} [DecidableEq V] [Fintype V] (G : Network V E)

/-! ### The main step -/

variable {G} in
/-- **The main step.** Let the hyperedges have fewer members than there are terminals, and let all
terminals be separated in `X`. If the terminal `i` is not isolated after the hyperedges at its
cluster have been resampled, then for some `j ≠ i`, after the same resampling with the cluster of
`j` protected, the terminal `j` is isolated and `i` is not. -/
theorem exists_isolated_of_resampleProtected [Fintype E] [DecidableEq E] [Fintype T]
    (hG : ∀ e, #(G.members e) < Fintype.card T) (t : T → V) (i : T) {X Y : E → Bool}
    (hX : ∀ k l, G.conn X (t k) (t l) → l = k)
    (hY : ¬∀ k, G.conn (G.resample ∅ {t i} X Y) (t i) (t k) → k = i) :
    ∃ j ≠ i, (∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t j) (t k) → k = j) ∧
      ¬∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t i) (t k) → k = i := by
  set F₀ := G.resample ∅ {t i} X Y with hF₀
  set F : T → E → Bool := fun j => G.resampleProtected (t i) (t j) X Y with hF
  -- `j` is isolated in `F j`, and `F j` agrees with `F₀` off the cluster of `j`
  have hiso : ∀ j k, G.conn (F j) (t j) (t k) → k = j := fun j k h => hX j k <| by
    rwa [← mem_cluster_singleton, hF, cluster_resampleProtected, mem_cluster_singleton] at h
  have hFe : ∀ j e, Disjoint (G.members e) (G.cluster X {t j}) → F j e = F₀ e := fun j e he => by
    simp [hF, hF₀, resampleProtected_apply, resample_apply, mem_avoidExploredEdges, he]
  by_contra! hno
  refine hY fun k hk => ?_
  by_contra hki
  -- the vertices that are joined to `i` in every `F j` and to no other terminal in `X`
  let W : Set V := {v | (∀ j ≠ i, G.conn (F j) (t i) v) ∧ ∀ l ≠ i, ¬G.conn X (t l) v}
  have hW : ∀ e, F₀ e = true → ∀ a ∈ G.members e, a ∈ W → ∀ b ∈ G.members e, b ∈ W := by
    intro e he a ha haW b hb
    -- `e` meets the cluster of no other terminal
    have hCs : ∀ y ∈ G.members e, ∀ l ≠ i, ¬G.conn X (t l) y := by
      intro y hy l hl hly
      have hei : ¬Disjoint (G.members e) (G.cluster X {t i}) := fun hei => by
        rw [hF₀, resample_empty_apply_of_disjoint hei] at he
        exact haW.2 l hl (Setoid.trans' _ hly (conn_of_mem_members he hy ha))
      -- some cluster misses `e`
      obtain ⟨j, hj⟩ : ∃ j, Disjoint (G.members e) (G.cluster X {t j}) := by
        by_contra! hall
        choose f hfe hfC using fun j => not_disjoint_iff.1 (hall j)
        have hinj : Function.Injective f := fun k l hkl => (hX l k <| Setoid.trans' _
          (mem_cluster_singleton.1 (hfC l))
            (Setoid.symm' _ (hkl ▸ mem_cluster_singleton.1 (hfC k))))
        have hcard := card_le_card_of_injOn (s := univ) f (fun k _ => hfe k) hinj.injOn
        rw [card_univ] at hcard
        exact absurd (hG e) (not_lt.2 hcard)
      have hji : j ≠ i := fun h => hei (h ▸ hj)
      -- in `F j` the hyperedge `e` is open, and the cluster of `l` is as in `X`
      have h1 : G.conn (F j) (t i) y :=
        Setoid.trans' _ (haW.1 j hji) (conn_of_mem_members ((hFe j e hj).trans he) ha hy)
      have h2 : G.conn (F j) (t l) y := conn_of_forall_mem hly fun f hf z hz hlz => by
        have hfi : Disjoint (G.members f) (G.cluster X {t i}) := disjoint_left.2 fun w hw hwi =>
          hl (hX i l (Setoid.trans' _ (mem_cluster_singleton.1 hwi)
            (Setoid.trans' _ (conn_of_mem_members hf hw hz) (Setoid.symm' _ hlz))))
        simp [hF, resampleProtected_apply, hfi, hf]
      exact hl (hno j hji (hiso j) l (Setoid.trans' _ h1 (Setoid.symm' _ h2)))
    refine ⟨fun j hj => Setoid.trans' _ (haW.1 j hj) (conn_of_mem_members ?_ ha hb), hCs b hb⟩
    exact (hFe j e (disjoint_left.2 fun y hy hyj =>
      hCs y hy j hj (mem_cluster_singleton.1 hyj))).trans he
  have h0 : t i ∈ W := ⟨fun j _ => Setoid.refl' _ _, fun l hl h => hl (hX i l (Setoid.symm' _ h))⟩
  exact (mem_of_conn hW hk h0).2 k hki (Setoid.refl' _ _)

/-! ### The inequality -/

variable [Fintype E] [DecidableEq E] {p : E → ℝ}

omit [DecidableEq V] [Fintype V] in
/-- **The count.** The probability that `i` is isolated and not all terminals are separated, plus
the probabilities that `j` is isolated and `i` is not, for `j ≠ i`, is at most
`(r - 2) (1 - μ(⊥) - μ(⊤))`. -/
theorem bernProb_isolated_add_sum_le [Fintype T] [DecidableEq T] (hp : IsBias p)
    (hT : 3 ≤ Fintype.card T) (t : T → V) (i : T) :
    bernProb p {ω | (∀ k, G.conn ω (t i) (t k) → k = i) ∧ G.termPartition t ω ≠ ⊥} +
        ∑ j ∈ univ.erase i, bernProb p
          {ω | (∀ k, G.conn ω (t j) (t k) → k = j) ∧ ¬∀ k, G.conn ω (t i) (t k) → k = i} ≤
      ((Fintype.card T : ℝ) - 2) * (1 - G.termLaw t p ⊥ - G.termLaw t p ⊤) := by
  classical
  -- the pointwise count: at most `r - 2` on the partitions that are neither `⊥` nor `⊤`
  have key : ∀ π : Setoid T,
      (if (∀ l, π i l → l = i) ∧ π ≠ ⊥ then (1 : ℝ) else 0) +
          ∑ j ∈ univ.erase i, (if (∀ l, π j l → l = j) ∧ ¬∀ l, π i l → l = i then (1 : ℝ) else 0) ≤
        ((Fintype.card T : ℝ) - 2) * (if π ≠ ⊥ ∧ π ≠ ⊤ then 1 else 0) := by
    intro π
    by_cases hb : π = ⊥
    · subst hb
      simp
    by_cases ht : π = ⊤
    · subst ht
      have hnT : ∀ k : T, ¬∀ l : T, l = k := fun k h => by
        obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card T) k
        exact hb (h b)
      simp [hnT]
    rw [ite_eq_left (show π ≠ ⊥ ∧ π ≠ ⊤ from ⟨hb, ht⟩), mul_one]
    by_cases hi : ∀ l, π i l → l = i
    · have hsum : ∑ j ∈ univ.erase i,
          (if (∀ l, π j l → l = j) ∧ ¬∀ l, π i l → l = i then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun h => h.2 hi
      rw [ite_eq_left (show (∀ l, π i l → l = i) ∧ π ≠ ⊥ from ⟨hi, hb⟩), hsum, add_zero]
      have h3 : (3 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
      linarith
    obtain ⟨l, hl⟩ := not_forall.1 hi
    obtain ⟨hil, hli⟩ := not_imp.1 hl
    -- `l` is not isolated: `π l i` and `i ≠ l`
    have hliso : ¬∀ m, π l m → m = l := fun h => hli (h i (Setoid.symm hil)).symm
    have hf : ∀ j, (if (∀ m, π j m → m = j) ∧ ¬∀ m, π i m → m = i then (1 : ℝ) else 0) ≤ 1 :=
      fun j => by split_ifs <;> norm_num
    have hfl : (if (∀ m, π l m → m = l) ∧ ¬∀ m, π i m → m = i then (1 : ℝ) else 0) = 0 :=
      ite_eq_right fun h => hliso h.1
    have hcard : ((univ.erase i).erase l).card + 2 = Fintype.card T := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hli, mem_univ l⟩),
        Finset.card_erase_of_mem (mem_univ i), card_univ]
      omega
    have hcardR : (((univ.erase i).erase l).card : ℝ) + 2 = Fintype.card T := by
      exact_mod_cast hcard
    rw [ite_eq_right (show ¬((∀ l, π i l → l = i) ∧ π ≠ ⊥) from fun h => hi h.1), zero_add]
    calc ∑ j ∈ univ.erase i,
          (if (∀ m, π j m → m = j) ∧ ¬∀ m, π i m → m = i then (1 : ℝ) else 0)
        = ∑ j ∈ (univ.erase i).erase l,
          (if (∀ m, π j m → m = j) ∧ ¬∀ m, π i m → m = i then (1 : ℝ) else 0) :=
          (Finset.sum_erase (univ.erase i) hfl).symm
      _ ≤ ∑ j ∈ (univ.erase i).erase l, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf j
      _ = (Fintype.card T : ℝ) - 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
  -- `⊥` and `⊤` are different partitions
  have hbt : (⊥ : Setoid T) ≠ ⊤ := by
    intro h
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card T) i
    have hib : (⊥ : Setoid T) i b := by
      rw [h]
      trivial
    exact hb (show i = b from hib).symm
  have hdisj : Disjoint {ω : E → Bool | G.termPartition t ω = ⊥}
      {ω : E → Bool | G.termPartition t ω = ⊤} :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      hbt ((show G.termPartition t ω = ⊥ from h1).symm.trans (show G.termPartition t ω = ⊤ from h2))
  have hset : {ω : E → Bool | G.termPartition t ω ≠ ⊥ ∧ G.termPartition t ω ≠ ⊤} =
      ({ω | G.termPartition t ω = ⊥} ∪ {ω | G.termPartition t ω = ⊤})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or]
  have hfin : bernExp p (fun ω => if G.termPartition t ω ≠ ⊥ ∧ G.termPartition t ω ≠ ⊤ then
      (1 : ℝ) else 0) = 1 - G.termLaw t p ⊥ - G.termLaw t p ⊤ := by
    rw [bernExp_ite_one, hset, bernProb_compl, bernProb_union_disjoint _ hdisj,
      ← G.termLaw_apply t p ⊥, ← G.termLaw_apply t p ⊤, sub_sub]
  -- the left side is the expectation of the pointwise count
  have hsum_eq : bernProb p {ω | (∀ k, G.conn ω (t i) (t k) → k = i) ∧ G.termPartition t ω ≠ ⊥} +
      ∑ j ∈ univ.erase i, bernProb p
        {ω | (∀ k, G.conn ω (t j) (t k) → k = j) ∧ ¬∀ k, G.conn ω (t i) (t k) → k = i} =
      bernExp p (fun ω => (if (∀ k, G.conn ω (t i) (t k) → k = i) ∧ G.termPartition t ω ≠ ⊥ then
          (1 : ℝ) else 0) + ∑ j ∈ univ.erase i, (if (∀ k, G.conn ω (t j) (t k) → k = j) ∧
            ¬∀ k, G.conn ω (t i) (t k) → k = i then (1 : ℝ) else 0)) := by
    rw [bernExp_add, bernExp_finset_sum]
    simp only [bernExp_ite_one]
  rw [hsum_eq]
  refine (bernExp_mono hp fun ω => key (G.termPartition t ω)).trans ?_
  rw [bernExp_const_mul, hfin]

omit [DecidableEq V] [Fintype V] in
/-- **The two-copy inequality.** Let `I` be the probability that the terminal `i` is isolated. Then
`I * (1 - I)` is at most the probability that `i` is isolated and not all terminals are separated,
plus the probabilities that `j` is isolated and `i` is not. -/
theorem bernProb_isolated_mul_le_sum [Finite V] [Fintype T] [DecidableEq T]
    (hG : ∀ e, #(G.members e) < Fintype.card T) (hp : IsBias p) (t : T → V) (i : T) :
    bernProb p {ω | ∀ k, G.conn ω (t i) (t k) → k = i} *
        (1 - bernProb p {ω | ∀ k, G.conn ω (t i) (t k) → k = i}) ≤
      bernProb p {ω | (∀ k, G.conn ω (t i) (t k) → k = i) ∧ G.termPartition t ω ≠ ⊥} +
        ∑ j ∈ univ.erase i, bernProb p
          {ω | (∀ k, G.conn ω (t j) (t k) → k = j) ∧ ¬∀ k, G.conn ω (t i) (t k) → k = i} := by
  classical
  cases nonempty_fintype V
  -- `i` is isolated in `X` and not in `F₀`
  have h := G.bernExp_resample_cluster p {t i}
    (fun K => if ∀ k, t k ∈ K → k = i then (1 : ℝ) else 0)
    fun z => if ¬∀ k, G.conn z (t i) (t k) → k = i then (1 : ℝ) else 0
  simp only [mem_cluster_singleton, bernExp_ite_one] at h
  have hc : bernProb p {z | ¬∀ k, G.conn z (t i) (t k) → k = i} =
      1 - bernProb p {ω | ∀ k, G.conn ω (t i) (t k) → k = i} := by
    rw [← bernProb_compl]
    rfl
  rw [← hc, ← h]
  -- the events on the right, for `X` and for the configurations with a protected cluster
  have hR : (bernExp p fun X => bernExp p fun Y =>
      (if (∀ k, G.conn X (t i) (t k) → k = i) ∧ G.termPartition t X ≠ ⊥ then (1 : ℝ) else 0) +
        ∑ j ∈ univ.erase i, if (∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t j) (t k) →
          k = j) ∧ ¬∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t i) (t k) → k = i
            then (1 : ℝ) else 0) =
      bernProb p {ω | (∀ k, G.conn ω (t i) (t k) → k = i) ∧ G.termPartition t ω ≠ ⊥} +
        ∑ j ∈ univ.erase i, bernProb p
          {ω | (∀ k, G.conn ω (t j) (t k) → k = j) ∧ ¬∀ k, G.conn ω (t i) (t k) → k = i} := by
    simp only [bernExp_add, bernExp_finset_sum, bernExp_const, bernExp_ite_one]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)
    have h := G.bernExp_resampleProtected p (t i) (t j) fun z =>
      if (∀ k, G.conn z (t j) (t k) → k = j) ∧ ¬∀ k, G.conn z (t i) (t k) → k = i
        then (1 : ℝ) else 0
    simpa only [bernExp_ite_one] using h
  rw [← hR]
  refine bernExp_mono hp fun X => bernExp_mono hp fun Y => ?_
  have hnn : 0 ≤ ∑ j ∈ univ.erase i, if (∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t j)
      (t k) → k = j) ∧ ¬∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t i) (t k) → k = i
        then (1 : ℝ) else 0 := sum_nonneg fun j _ => by split_ifs <;> simp
  have hnn' : 0 ≤ if (∀ k, G.conn X (t i) (t k) → k = i) ∧ G.termPartition t X ≠ ⊥
      then (1 : ℝ) else 0 := by split_ifs <;> simp
  by_cases h1 : ∀ k, G.conn X (t i) (t k) → k = i
  swap
  · rw [ite_eq_right h1, zero_mul]
    exact add_nonneg hnn' hnn
  by_cases h2 : ∀ k, G.conn (G.resample ∅ {t i} X Y) (t i) (t k) → k = i
  · rw [ite_eq_right (not_not.2 h2), mul_zero]
    exact add_nonneg hnn' hnn
  rw [ite_eq_left h1, ite_eq_left h2, one_mul]
  by_cases h3 : G.termPartition t X = ⊥
  · obtain ⟨j, hj, hj'⟩ := exists_isolated_of_resampleProtected hG t i (X := X) (Y := Y)
      (fun k l hkl => by
        have h : G.termPartition t X k l := hkl
        rw [h3] at h
        exact h.symm) h2
    have hle := single_le_sum (f := fun j => if (∀ k, G.conn (G.resampleProtected (t i) (t j) X Y)
      (t j) (t k) → k = j) ∧ ¬∀ k, G.conn (G.resampleProtected (t i) (t j) X Y) (t i) (t k) → k = i
        then (1 : ℝ) else 0) (fun j _ => by split_ifs <;> simp) (mem_erase.2 ⟨hj, mem_univ j⟩)
    simp only [ite_eq_left hj'] at hle
    exact hle.trans (le_add_of_nonneg_left hnn')
  · rw [ite_eq_left ⟨h1, h3⟩]
    exact le_add_of_nonneg_right hnn

omit [DecidableEq V] [Fintype V] in
/-- **Isolation and intermediate states.** For a network with `r ≥ 3` terminals whose hyperedges
have fewer than `r` members, the probability `I` that a given terminal is isolated satisfies
`I * (1 - I) ≤ (r - 2) * (1 - μ ⊥ - μ ⊤)`, where `μ` is the law of the terminal partition. -/
theorem isolProb_termLaw_mul_le [Finite V] [Fintype T] (hT : 3 ≤ Fintype.card T)
    (hG : ∀ e, #(G.members e) < Fintype.card T) (hp : IsBias p) (t : T → V) (i : T) :
    isolProb (G.termLaw t p) i * (1 - isolProb (G.termLaw t p) i) ≤
      ((Fintype.card T : ℝ) - 2) * (1 - G.termLaw t p ⊥ - G.termLaw t p ⊤) := by
  classical
  rw [isolProb_termLaw]
  exact (G.bernProb_isolated_mul_le_sum hG hp t i).trans (G.bernProb_isolated_add_sum_le hp hT t i)

omit [DecidableEq V] [Fintype V] in
/-- **Every hyperedge size is needed.** For a network with `r ≥ 3` terminals whose hyperedges have
fewer than `r` members, the law `μ` of the terminal partition satisfies
`μ(⊥) μ(⊤) ≤ (r - 2) (1 - μ(⊥) - μ(⊤))`. -/
theorem termLaw_bot_mul_termLaw_top_le [Finite V] [Fintype T] (hT : 3 ≤ Fintype.card T)
    (hG : ∀ e, #(G.members e) < Fintype.card T) (hp : IsBias p) (t : T → V) :
    G.termLaw t p ⊥ * G.termLaw t p ⊤ ≤
      ((Fintype.card T : ℝ) - 2) * (1 - G.termLaw t p ⊥ - G.termLaw t p ⊤) := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card T)
  refine le_trans ?_ (G.isolProb_termLaw_mul_le hT hG hp t i)
  have hnn := G.termLaw_nonneg t hp
  set μ := G.termLaw t p with hμ
  -- `μ ⊥ ≤ I` and `I + μ ⊤ ≤ 1`
  have h1 : μ ⊥ ≤ isolProb μ i := by
    rw [← lawProb_singleton μ ⊥, isolProb_def]
    exact lawProb_mono hnn (Set.singleton_subset_iff.2 fun k h => Eq.symm h)
  have h2 : isolProb μ i + μ ⊤ ≤ 1 := by
    have hd : Disjoint {π : Setoid T | ∀ k, π i k → k = i} {⊤} :=
      Set.disjoint_singleton_right.2 fun h => hij (h j trivial).symm
    rw [← lawProb_singleton μ ⊤, isolProb_def, ← lawProb_union μ hd,
      ← G.sum_termLaw_eq_one t p, ← lawProb_univ]
    exact lawProb_mono hnn (Set.subset_univ _)
  exact mul_le_mul h1 (by linarith) (hnn ⊤) ((hnn ⊥).trans h1)

end Network

/-! ### Closures of the laws with bounded hyperedges -/

/-- **Isolation and intermediate states**, on the closure: a limit `μ` of laws of networks with
`r ≥ 3` terminals and hyperedges with fewer than `r` members satisfies
`I * (1 - I) ≤ (r - 2) * (1 - μ ⊥ - μ ⊤)` for the probability `I` that a given terminal is
isolated. -/
theorem isolProb_mul_le_of_mem_closure_rankLaws {T : Type*} [Fintype T] (hT : 3 ≤ Fintype.card T)
    {μ : Setoid T → ℝ} (hμ : μ ∈ closure (rankLaws T (Fintype.card T - 1))) (i : T) :
    isolProb μ i * (1 - isolProb μ i) ≤ (Fintype.card T - 2) * (1 - μ ⊥ - μ ⊤) := by
  classical
  have hi := continuous_isolProb (T := T) i
  refine closure_minimal (fun ν hν => ?_) (isClosed_le (hi.mul (continuous_const.sub hi))
    (continuous_const.mul ((continuous_const.sub (continuous_apply ⊥)).sub
      (continuous_apply ⊤)))) hμ
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hν
  exact G.isolProb_termLaw_mul_le hT (fun e => (hG e).trans_lt (by omega)) hp Sum.inl i

/-- **Every hyperedge size is needed**, on the closure: a law in the closure of the laws of
hyperedges with at most `r - 1` members, for `r ≥ 3` terminals, satisfies
`μ(⊥) μ(⊤) ≤ (r - 2) (1 - μ(⊥) - μ(⊤))`. -/
theorem mul_le_of_mem_closure_rankLaws {T : Type*} [Fintype T] (hT : 3 ≤ Fintype.card T)
    {μ : Setoid T → ℝ} (hμ : μ ∈ closure (rankLaws T (Fintype.card T - 1))) :
    μ ⊥ * μ ⊤ ≤ (Fintype.card T - 2) * (1 - μ ⊥ - μ ⊤) := by
  classical
  have hcl : IsClosed {μ : Setoid T → ℝ | μ ⊥ * μ ⊤ ≤ (Fintype.card T - 2) * (1 - μ ⊥ - μ ⊤)} :=
    isClosed_le ((continuous_apply ⊥).mul (continuous_apply ⊤))
      (continuous_const.mul ((continuous_const.sub (continuous_apply ⊥)).sub (continuous_apply ⊤)))
  refine closure_minimal (fun ν hν => ?_) hcl hμ
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hν
  exact G.termLaw_bot_mul_termLaw_top_le hT (fun e => (hG e).trans_lt (by omega)) hp Sum.inl

/-- The law of one hyperedge with the members `S`, open with probability `1 / 2`, traced to `S`,
gives the mass `1 / 2` to `⊥` and to `⊤`. -/
theorem exists_mem_rankLaws_half {T : Type*} [Finite T] {S : Finset T} (hS : 1 < #S) :
    ∃ μ ∈ rankLaws T #S, lawComap ((↑) : S → T) μ ⊥ = 1 / 2 ∧
      lawComap ((↑) : S → T) μ ⊤ = 1 / 2 := by
  classical
  have : Nontrivial S := by rwa [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
  have h1 : (Setoid.block (S : Set T)).comap ((↑) : S → T) = ⊤ :=
    Setoid.eq_top_iff.2 fun x y => .inr ⟨x.property, y.property⟩
  have h2 : (⊥ : Setoid T).comap ((↑) : S → T) = ⊥ :=
    Setoid.ext fun _ _ => Subtype.val_injective.eq_iff
  refine ⟨hyperedgeLaw S (1 / 2),
    hyperedgeLaw_mem_rankLaws S ⟨by norm_num, by norm_num⟩ le_rfl, ?_, ?_⟩ <;>
    simp only [lawComap_apply_eq_lawProb, lawProb_hyperedgeLaw, Set.mem_ofPred_eq, h1, h2,
      bot_ne_top, top_ne_bot, ite_true, ite_false] <;>
    norm_num

/-- **The closures grow strictly with the size of the hyperedges**, for sizes `k ≥ 2` below the
number of terminals. -/
theorem closure_rankLaws_ssubset (T : Type*) [Finite T] {k : ℕ} (hk : 2 ≤ k)
    (hkT : k < Nat.card T) : closure (rankLaws T k) ⊂ closure (rankLaws T (k + 1)) := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset T)) (n := k + 1)
    (by rw [card_univ, ← Nat.card_eq_fintype_card]; omega)
  obtain ⟨ν, hν, hν₀, hν₁⟩ := exists_mem_rankLaws_half (S := S) (by omega)
  rw [hS] at hν
  -- the bound for the trace to `S` holds on the closure of the laws of size `k`
  have hc : ∀ π, Continuous fun μ : Setoid T → ℝ => lawComap ((↑) : S → T) μ π := fun π =>
    (continuous_apply π).comp (continuous_lawComap _)
  have hC : IsClosed {μ : Setoid T → ℝ | lawComap ((↑) : S → T) μ ⊥ * lawComap ((↑) : S → T) μ ⊤ ≤
      ((Fintype.card S : ℝ) - 2) *
        (1 - lawComap ((↑) : S → T) μ ⊥ - lawComap ((↑) : S → T) μ ⊤)} :=
    isClosed_le ((hc ⊥).mul (hc ⊤))
      (continuous_const.mul ((continuous_const.sub (hc ⊥)).sub (hc ⊤)))
  have hsub : rankLaws T k ⊆ {μ : Setoid T → ℝ |
      lawComap ((↑) : S → T) μ ⊥ * lawComap ((↑) : S → T) μ ⊤ ≤ ((Fintype.card S : ℝ) - 2) *
        (1 - lawComap ((↑) : S → T) μ ⊥ - lawComap ((↑) : S → T) μ ⊤)} := by
    rintro _ ⟨h, m, G, p, hG, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, Network.lawComap_termLaw]
    have hcard : Fintype.card S = k + 1 := by rw [Fintype.card_coe, hS]
    exact G.termLaw_bot_mul_termLaw_top_le (by omega) (fun e => (hG e).trans_lt (by omega)) hp _
  refine ⟨closure_mono (rankLaws_mono T (Nat.le_succ k)), fun h => ?_⟩
  have hνC := closure_minimal hsub hC (h (subset_closure hν))
  simp only [Set.mem_ofPred_eq, hν₀, hν₁] at hνC
  norm_num at hνC

end Percolation
