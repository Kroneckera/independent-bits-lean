/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Countable
public import Percolation.Tools.Combinatorics.SimpleChain

/-!
# Open paths in a network

Outline: `GUIDE.md` §12.3.

A connection between two vertices contains an open path without repetitions.

* `Network.exists_path_of_conn`: a connection is a path of open hyperedges that does not repeat a
  hyperedge; `Network.mem_boxAll_conn_of_path`: consecutive pieces of such a path are disjoint
  connections, as in the van den Berg–Kesten inequality.
* `Network.HasOpenPath G ω n S x`: there is an open path of `n` steps that starts at `x`, does not
  repeat a vertex, and does not enter `S`.
* `Network.hasOpenPath_of_conn`: a connection of `x` with a vertex at distance at least `n` contains
  such a path. The distance is measured by any function on the vertices that changes by at most one
  along a hyperedge.
* `Network.IsBond.measureReal_hasOpenPath_succ_le`: in a bond network, a path starts with an open
  bond, and the rest of the path is independent of the bonds at the starting vertex. This bounds the
  probability of a long path by the mean number of paths.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### Open paths without repetitions -/

/-- There is an open path of `n` steps from `x` that does not repeat a vertex and, after its start,
does not enter `S`. -/
def HasOpenPath (ω : E → Bool) : ℕ → Set V → V → Prop
  | 0, _, _ => True
  | n + 1, S, x => ∃ e, ω e = true ∧ x ∈ G.members e ∧
      ∃ y ∈ G.members e, y ∉ insert x S ∧ HasOpenPath ω n (insert x S) y

variable {G} {ω : E → Bool} {S : Set V} {x y : V} {n : ℕ}

/-- The path of no steps. -/
@[simp]
theorem hasOpenPath_zero : G.HasOpenPath ω 0 S x :=
  trivial

/-- An open path of `n + 1` steps is an open step followed by an open path of `n` steps. -/
theorem hasOpenPath_succ : G.HasOpenPath ω (n + 1) S x ↔ ∃ e, ω e = true ∧ x ∈ G.members e ∧
    ∃ y ∈ G.members e, y ∉ insert x S ∧ G.HasOpenPath ω n (insert x S) y :=
  Iff.rfl

/-- The beginning of an open path is an open path. -/
theorem HasOpenPath.of_le {m : ℕ} (h : G.HasOpenPath ω n S x) (hmn : m ≤ n) :
    G.HasOpenPath ω m S x := by
  induction m generalizing n S x with
  | zero => trivial
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hmn)
    obtain ⟨e, he, hx, y, hy, hyS, hyn⟩ := h
    exact ⟨e, he, hx, y, hy, hyS, ih hyn (Nat.le_add_right m n)⟩

/-- A repetition-free chain of open steps outside `S` is an open path. -/
theorem hasOpenPath_of_isChain {l : List V} (hn : (x :: l).Nodup)
    (hc : (x :: l).IsChain (G.Joins ω)) (hS : ∀ z ∈ l, z ∉ S) : G.HasOpenPath ω l.length S x := by
  induction l generalizing x S with
  | nil => trivial
  | cons y l ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨e, he, hx, hy⟩, hc⟩ := hc
    obtain ⟨hxl, hn⟩ := List.nodup_cons.1 hn
    have hS' : ∀ z ∈ y :: l, z ∉ insert x S := fun z hz h => by
      rcases h with rfl | h
      exacts [hxl hz, hS z hz h]
    exact ⟨e, he, hx, y, hy, hS' y List.mem_cons_self,
      ih hn hc fun z hz => hS' z (List.mem_cons_of_mem y hz)⟩

/-- **A long connection contains a long open path.** Let `N` be a function on the vertices that
changes by at most one along a hyperedge. If `x` is connected to `y`, there is an open path from `x`
of `n` steps for every `n ≤ N y - N x`. -/
theorem hasOpenPath_of_conn {N : V → ℕ}
    (hN : ∀ e, ∀ u ∈ G.members e, ∀ v ∈ G.members e, N v ≤ N u + 1) (h : G.conn ω x y)
    (hn : N x + n ≤ N y) : G.HasOpenPath ω n ∅ x := by
  obtain ⟨l, hl, hc, hy⟩ :=
    exists_nodup_isChain_of_reflTransGen (G.conn_iff_reflTransGen.1 h)
  have key : ∀ (l : List V) (x : V), (x :: l).IsChain (G.Joins ω) → y ∈ (x :: l).getLast? →
      N y ≤ N x + l.length := by
    intro l
    induction l with
    | nil =>
      intro x _ hy
      obtain rfl : x = y := by simpa using hy
      simp
    | cons z l ih =>
      intro x hc hy
      rw [List.isChain_cons_cons] at hc
      obtain ⟨⟨e, -, hx, hz⟩, hc⟩ := hc
      have h1 := ih z hc (by rwa [List.getLast?_cons_cons] at hy)
      have h2 := hN e x hx z hz
      rw [List.length_cons]
      omega
  have := key l x hc hy
  exact (hasOpenPath_of_isChain hl hc fun _ _ => Set.notMem_empty _).of_le (by omega)

/-! ### The probability of a long path -/

/-- The existence of an open path is a measurable event. -/
theorem measurableSet_setOf_hasOpenPath [Countable E] (n : ℕ) (S : Set V) (x : V) :
    MeasurableSet {ω | G.HasOpenPath ω n S x} := by
  induction n generalizing S x with
  | zero => exact .univ
  | succ n ih =>
    have h : {ω | G.HasOpenPath ω (n + 1) S x} = ⋃ e, ⋃ (_ : x ∈ G.members e), ⋃ y ∈ G.members e,
        ⋃ (_ : y ∉ insert x S), {ω | ω e = true} ∩ {ω | G.HasOpenPath ω n (insert x S) y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hasOpenPath_succ, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop]
      exact exists_congr fun e => ⟨fun ⟨he, hx, y, hy, hyS, h⟩ => ⟨hx, y, hy, hyS, he, h⟩,
        fun ⟨hx, y, hy, hyS, he, h⟩ => ⟨he, hx, y, hy, hyS, h⟩⟩
    rw [h]
    refine .iUnion fun e => .iUnion fun _ => (G.members e).measurableSet_biUnion fun y _ =>
      .iUnion fun _ => .inter ?_ (ih _ y)
    exact measurableSet_setOf_apply_eq e true

/-- In a bond network the existence of an open path outside `S` depends only on the bonds that do
not meet `S`. -/
theorem IsBond.dependsOn_hasOpenPath (hG : G.IsBond) (n : ℕ) (hx : x ∉ S) :
    DependsOn (fun ω : E → Bool => G.HasOpenPath ω n S x)
      {e | Disjoint (G.members e : Set V) S} := by
  induction n generalizing S x with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    -- the implication suffices by symmetry
    suffices key : ∀ ω ω' : E → Bool, (∀ e ∈ {e | Disjoint (G.members e : Set V) S}, ω e = ω' e) →
        G.HasOpenPath ω (n + 1) S x → G.HasOpenPath ω' (n + 1) S x from fun ω ω' h =>
      propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩
    rintro ω ω' h ⟨e, he, hxe, y, hy, hyS, hn⟩
    have hxy : x ≠ y := fun h => hyS (h ▸ Set.mem_insert x S)
    have heS : Disjoint (G.members e : Set V) S := Set.disjoint_left.2 fun z hz hzS => by
      rcases hG.eq_or_eq_of_mem hxe hy hxy hz with rfl | rfl
      exacts [hx hzS, hyS (Set.mem_insert_of_mem x hzS)]
    refine ⟨e, (h e heS).symm.trans he, hxe, y, hy, hyS, (iff_of_eq (ih hyS fun f hf => ?_)).1 hn⟩
    exact h f (Set.disjoint_of_subset_right (Set.subset_insert x S) hf)

/-- **The first step of a path.** In a bond network let `T` contain all bonds from `x` to vertices
outside `S`. If from each such vertex there is an open path of `n` steps outside `S ∪ {x}` with
probability at most `b`, there is an open path of `n + 1` steps from `x` outside `S` with
probability at most `b ∑_{e ∈ T} p e`. -/
theorem IsBond.measureReal_hasOpenPath_succ_le [Countable E] (hG : G.IsBond)
    (p : E → unitInterval) {T : Finset E} {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ e, x ∈ G.members e → (∃ y ∈ G.members e, y ∉ insert x S) → e ∈ T)
    (h : ∀ e ∈ T, x ∈ G.members e → ∀ y ∈ G.members e, y ∉ insert x S →
      (bernMeasure p).real {ω | G.HasOpenPath ω n (insert x S) y} ≤ b) :
    (bernMeasure p).real {ω | G.HasOpenPath ω (n + 1) S x} ≤ (∑ e ∈ T, (p e : ℝ)) * b := by
  set A : E → Set (E → Bool) := fun e => {ω | ω e = true ∧ x ∈ G.members e ∧
    ∃ y ∈ G.members e, y ∉ insert x S ∧ G.HasOpenPath ω n (insert x S) y}
  have hsub : {ω | G.HasOpenPath ω (n + 1) S x} ⊆ ⋃ e ∈ T, A e := fun ω ⟨e, he, hx, y, hy, h⟩ =>
    Set.mem_biUnion (hT e hx ⟨y, hy, h.1⟩) ⟨he, hx, y, hy, h⟩
  have hA : ∀ e ∈ T, (bernMeasure p).real (A e) ≤ p e * b := fun e he => by
    by_cases hxy : x ∈ G.members e ∧ ∃ y ∈ G.members e, y ∉ insert x S
    · obtain ⟨hx, y, hy, hyS⟩ := hxy
      -- the other end `y` of `e` is unique, and the path from `y` does not use bonds at `x`
      have hAe : A e ⊆ {ω | ω e = true} ∩ {ω | G.HasOpenPath ω n (insert x S) y} := by
        rintro ω ⟨he, -, z, hz, hzS, hω⟩
        have hxy : x ≠ y := fun h => hyS (h ▸ Set.mem_insert x S)
        rcases hG.eq_or_eq_of_mem hx hy hxy hz with rfl | rfl
        exacts [absurd (Set.mem_insert z S) hzS, ⟨he, hω⟩]
      refine (measureReal_mono hAe).trans ?_
      have hd : DependsOn (· ∈ {ω : E → Bool | ω e = true}) {e} := fun ω ω' h => by
        simp [h e rfl]
      rw [bernMeasure_inter_eq_mul_of_dependsOn p (measurableSet_setOf_apply_eq e true)
        (measurableSet_setOf_hasOpenPath n _ y) hd
        (hG.dependsOn_hasOpenPath n hyS) (Set.disjoint_singleton_left.2 fun h =>
          Set.disjoint_left.1 h hx (Set.mem_insert x S)), bernMeasure_eq_true]
      exact mul_le_mul_of_nonneg_left (h e he hx y hy hyS) (p e).property.1
    · have : A e = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨_, hx, y, hy, hyS, _⟩ =>
        hxy ⟨hx, y, hy, hyS⟩
      rw [this, measureReal_empty]
      exact mul_nonneg (p e).property.1 hb
  calc (bernMeasure p).real {ω | G.HasOpenPath ω (n + 1) S x}
      ≤ (bernMeasure p).real (⋃ e ∈ T, A e) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ T, (bernMeasure p).real (A e) := measureReal_biUnion_finset_le T A
    _ ≤ ∑ e ∈ T, p e * b := Finset.sum_le_sum hA
    _ = (∑ e ∈ T, (p e : ℝ)) * b := (Finset.sum_mul ..).symm

/-! ### Paths that do not repeat a hyperedge -/

/-- A connection is a sequence of steps along open hyperedges. -/
private theorem exists_joins_of_conn {x y : V} (h : G.conn ω x y) :
    ∃ (n : ℕ) (v : ℕ → V), v 0 = x ∧ v n = y ∧ ∀ k < n, G.Joins ω (v k) (v (k + 1)) := by
  rw [conn_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun k hk => absurd hk k.not_lt_zero⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, v, h0, hn, hv⟩ := ih
    refine ⟨n + 1, fun k => if k ≤ n then v k else z, by simp [h0], by simp, fun k hk => ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
    · simpa [hk.le, Nat.succ_le_of_lt hk] using hv k hk
    · simpa [hn] using hyz

/-- A connection is a **path** of open hyperedges that does not repeat a hyperedge: a shortest
sequence of steps has this property. -/
theorem exists_path_of_conn {x y : V} (h : G.conn ω x y) :
    ∃ (n : ℕ) (v : ℕ → V) (e : Fin n → E), v 0 = x ∧ v n = y ∧ Function.Injective e ∧
      ∀ k : Fin n, ω (e k) = true ∧ v k ∈ G.members (e k) ∧ v (k + 1) ∈ G.members (e k) := by
  classical
  have hex := exists_joins_of_conn h
  obtain ⟨v, h0, hn, hv⟩ := Nat.find_spec hex
  set n := Nat.find hex
  choose e he using fun k : Fin n => hv k k.isLt
  refine ⟨n, v, e, h0, hn, .of_lt_imp_ne fun i j hij heq => ?_, he⟩
  -- if two steps use the same hyperedge, the part between them can be left out
  have hij' : (i : ℕ) < j := hij
  refine Nat.find_min hex (m := n - (j - i)) (by omega)
    ⟨fun k => if k ≤ i then v k else v (k + (j - i)), by simp [h0], ?_, fun k hk => ?_⟩
  · have hj := j.isLt
    simp only [show ¬n - (j - i : ℕ) ≤ i by omega, ite_false]
    rw [Nat.sub_add_cancel (by omega), hn]
  · rcases lt_trichotomy k i with hki | rfl | hki
    · simpa [hki.le, Nat.succ_le_of_lt hki] using hv k (by omega)
    · refine ⟨e i, (he i).1, by simpa using (he i).2.1, ?_⟩
      simp only [show ¬(i : ℕ) + 1 ≤ i by omega, ite_false]
      rw [show (i : ℕ) + 1 + (j - i) = j + 1 by omega, heq]
      exact (he j).2.2
    · simp only [show ¬k ≤ i by omega, show ¬k + 1 ≤ i by omega, ite_false]
      rw [show k + 1 + (j - i : ℕ) = k + (j - i) + 1 by omega]
      exact hv _ (by omega)

/-- Consecutive pieces of a path that does not repeat a hyperedge are **disjoint connections**: the
path `v 0, …, v n` is cut at the times `c 0 ≤ c 1 ≤ …`. -/
theorem mem_boxAll_conn_of_path {n : ℕ} {v : ℕ → V} {e : Fin n → E} (he : Function.Injective e)
    (hv : ∀ k : Fin n, ω (e k) = true ∧ v k ∈ G.members (e k) ∧ v (k + 1) ∈ G.members (e k))
    {c : ℕ → ℕ} (hc : Monotone c) {m : ℕ} (hn : c m ≤ n) :
    ω ∈ boxAll fun j : Fin m => {ω | G.conn ω (v (c j)) (v (c (j + 1)))} := by
  classical
  refine ⟨fun j => ({k : Fin n | c j ≤ k ∧ (k : ℕ) < c (j + 1)} : Finset (Fin n)).image e,
    fun i j hij => ?_, fun j ω' hω' => ?_⟩
  · rw [Function.onFun, Finset.disjoint_image he, Finset.disjoint_left]
    intro k hi hj
    simp only [Finset.mem_filter_univ] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hc (show _ + 1 ≤ _ from h)) (by omega)
    · exact absurd (hc (show _ + 1 ≤ _ from h)) (by omega)
  · have key : ∀ b, c j ≤ b → b ≤ c (j + 1) → G.conn ω' (v (c j)) (v b) := fun b hb => by
      induction b, hb using Nat.le_induction with
      | base => exact fun _ => (G.conn ω').refl' _
      | succ b hb ih =>
        intro hb'
        have hbn : b < n := (Nat.lt_of_succ_le hb').trans_le ((hc j.isLt).trans hn)
        refine (G.conn ω').trans' (ih (by omega))
          (conn_of_mem_members (e := e ⟨b, hbn⟩) ?_ (hv ⟨b, hbn⟩).2.1 (hv ⟨b, hbn⟩).2.2)
        rw [hω' _ (Finset.mem_image_of_mem e (by simpa using ⟨hb, Nat.lt_of_succ_le hb'⟩))]
        exact (hv ⟨b, hbn⟩).1
    exact key _ (hc (Nat.le_succ _)) le_rfl

end Percolation.Network
