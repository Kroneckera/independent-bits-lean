/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableProduct
public import Percolation.DisjointOccurrence.VertexPaths
public import Percolation.Tools.Combinatorics.SimpleChain
public import Percolation.Tools.Order.LogConcave

/-!
# Disjoint open connections in networks and directed multigraphs

Outline: `GUIDE.md` §6.3.

A family of hyperedges `e : E` with entrances `I e` and exits `O e` covers networks (`I e` and `O e`
are the members of `e`) and directed multigraphs (`I e` is the tail and `O e` the head of `e`).
`openConn I O S T` is the event that a chain of open hyperedges leads from the vertex set `S` to the
vertex set `T`.

* `mem_boxPow_openConn_iff`: if `S` and `T` are disjoint, then `openConn I O S T` occurs `k` times
  disjointly exactly when there are `k` disjoint open paths in the directed graph of the hyperedges,
  in which `e` is followed by the hyperedges with an entrance among the exits of `e`.
* `boxPow_openConn_logConcave`, `boxPow_openConn_rootMonotone`: the probability of `k` disjoint
  occurrences is log-concave in `k`, and its `k`-th root does not increase, for countably many
  independent hyperedges.
* `Network.disjointPathProb_logConcave`, `Network.disjointPathProb_rootMonotone`: Gladkov's
  Conjecture 1.4, for all networks with countably many hyperedges.
* `directedPaths_logConcave`, `directedPaths_rootMonotone`: the same for directed multigraphs.
* `Network.mem_boxPow_conn_iff`: two vertices of a network are connected `k` times disjointly
  exactly when there are `k` disjoint sets of open hyperedges, each of which connects them.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation

variable {V E : Type*}

/-! ### Open connections -/

/-- The event that a chain of open hyperedges leads from the vertex set `S` to the vertex set `T`,
where the hyperedge `e` leads from every vertex of `I e` to every vertex of `O e`. -/
def openConn (I O : E → Set V) (S T : Set V) : Set (E → Bool) :=
  {ω | ∃ x ∈ S, ∃ y ∈ T,
    Relation.ReflTransGen (fun x y => ∃ e, ω e = true ∧ x ∈ I e ∧ y ∈ O e) x y}

variable {I O : E → Set V} {S T : Set V} {ω : E → Bool}

/-- Membership in `openConn`. -/
theorem mem_openConn : ω ∈ openConn I O S T ↔ ∃ x ∈ S, ∃ y ∈ T,
    Relation.ReflTransGen (fun x y => ∃ e, ω e = true ∧ x ∈ I e ∧ y ∈ O e) x y :=
  Iff.rfl

/-- An open connection is an increasing event. -/
theorem isUpperSet_openConn (I O : E → Set V) (S T : Set V) : IsUpperSet (openConn I O S T) :=
  fun _ _ h ⟨x, hx, y, hy, hxy⟩ => ⟨x, hx, y, hy, Relation.ReflTransGen.mono
    (fun _ _ ⟨e, he, h1, h2⟩ => ⟨e, Bool.le_iff_imp.1 (h e) he, h1, h2⟩) _ _ hxy⟩

/-- If `S` and `T` have a common vertex, they are always connected. -/
theorem openConn_eq_univ (h : ¬Disjoint S T) : openConn I O S T = Set.univ := by
  obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.1 h
  exact Set.eq_univ_of_forall fun _ => ⟨x, hx, x, hy, .refl⟩

/-- The partial configurations on `F` that force an open connection are the open connections by
hyperedges in `F`. -/
theorem certifying_openConn (F : Finset E) :
    certifying (openConn I O S T) F = openConn (fun e : F => I e) (fun e : F => O e) S T := by
  classical
  ext ω
  rw [(isUpperSet_openConn I O S T).mem_certifying_iff, mem_openConn, mem_openConn]
  have h : ∀ x y, (∃ e, (if h : e ∈ F then ω ⟨e, h⟩ else false) = true ∧ x ∈ I e ∧ y ∈ O e) ↔
      ∃ e : F, ω e = true ∧ x ∈ I e ∧ y ∈ O e := fun x y => by
    constructor
    · rintro ⟨e, he, hx, hy⟩
      split_ifs at he with heF
      exact ⟨⟨e, heF⟩, he, hx, hy⟩
    · rintro ⟨⟨e, heF⟩, he, hx, hy⟩
      exact ⟨e, by rwa [dite_eq_left heF], hx, hy⟩
  simp only [h]

/-! ### The directed graph of the hyperedges -/

/-- The state of the hyperedge `e` as a vertex of a directed graph: if it is open, its
out-neighbours are the hyperedges with an entrance among the exits of `e`. -/
def edgeState (I O : E → Set V) (e : E) (b : Bool) : Option (Set E) :=
  if b then some {e' | (O e ∩ I e').Nonempty} else none

/-- The states of the open hyperedges. -/
theorem mem_edgeState {e : E} {b : Bool} {N : Set E} :
    N ∈ edgeState I O e b ↔ b = true ∧ {e' | (O e ∩ I e').Nonempty} = N := by
  cases b <;> simp [edgeState]

/-- Exactly the closed hyperedges have the state `none`. -/
theorem edgeState_ne_none {e : E} {b : Bool} : edgeState I O e b ≠ none ↔ b = true := by
  cases b <;> simp [edgeState]

/-- An open path in the directed graph of the hyperedges, from the hyperedges with an entrance in
`S` to those with an exit in `T`, connects `S` and `T` as soon as its hyperedges are open. -/
theorem IsOpenVertexPath.mem_openConn {ω' : E → Bool} {l : List E}
    (h : IsOpenVertexPath (fun e => edgeState I O e (ω e)) {e | (I e ∩ S).Nonempty}
      {e | (O e ∩ T).Nonempty} l) (hl : ∀ e ∈ l, ω' e = true) : ω' ∈ openConn I O S T := by
  -- induction along the path, from an entrance of its first hyperedge
  have key : ∀ (l : List E), (∀ e ∈ l, ω' e = true) →
      l.IsChain (fun e e' => (O e ∩ I e').Nonempty) → ∀ e ∈ l.head?, ∀ x ∈ I e,
      (∃ e ∈ l.getLast?, (O e ∩ T).Nonempty) → ∃ y ∈ T,
        Relation.ReflTransGen (fun x y => ∃ e, ω' e = true ∧ x ∈ I e ∧ y ∈ O e) x y := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro hl hc e' he' x hx hlast
      obtain rfl : e = e' := by simpa using he'
      have he := hl e List.mem_cons_self
      cases l with
      | nil =>
        obtain ⟨_, he', y, hy, hyT⟩ := hlast
        obtain rfl : e = _ := by simpa using he'
        exact ⟨y, hyT, .single ⟨e, he, hx, hy⟩⟩
      | cons e₁ l =>
        rw [List.isChain_cons_cons] at hc
        obtain ⟨z, hz, hz'⟩ := hc.1
        obtain ⟨y, hy, hzy⟩ := ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hc.2 e₁ rfl z hz'
          (by simpa using hlast)
        exact ⟨y, hy, .head ⟨e, he, hx, hz⟩ hzy⟩
  obtain ⟨e, he, x, hx, hxS⟩ := h.head_mem
  have hc : l.IsChain fun e e' => (O e ∩ I e').Nonempty := h.isChain.imp fun e e' => by
    rintro ⟨N, hN, he'⟩
    obtain ⟨-, rfl⟩ := mem_edgeState.1 hN
    exact he'
  obtain ⟨y, hy, hxy⟩ := key l hl hc e he x hx h.last_mem
  exact ⟨x, hxS, y, hy, hxy⟩

/-- A connection between disjoint sets of vertices contains an open path in the directed graph of
the hyperedges. -/
theorem exists_isOpenVertexPath_of_mem_openConn (hST : Disjoint S T)
    (h : ω ∈ openConn I O S T) :
    ∃ l, IsOpenVertexPath (fun e => edgeState I O e (ω e)) {e | (I e ∩ S).Nonempty}
      {e | (O e ∩ T).Nonempty} l := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  let r : E → E → Prop := fun e e' => (∃ N ∈ edgeState I O e (ω e), e' ∈ N) ∧ ω e' = true
  -- a chain of open steps from `x` is empty or has a first and a last hyperedge
  have key : x = y ∨ ∃ e, ω e = true ∧ x ∈ I e ∧ ∃ e', y ∈ O e' ∧ Relation.ReflTransGen r e e' := by
    clear hx
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inl rfl
    | head hxz _ ih =>
      obtain ⟨e, he, hxe, hze⟩ := hxz
      rcases ih with rfl | ⟨e₁, he₁, hz₁, e', hy', h'⟩
      · exact .inr ⟨e, he, hxe, e, hze, .refl⟩
      · exact .inr ⟨e, he, hxe, e', hy',
          .head ⟨⟨_, mem_edgeState.2 ⟨he, rfl⟩, _, hze, hz₁⟩, he₁⟩ h'⟩
  obtain rfl | ⟨e, he, hxe, e', hy', h'⟩ := key
  · exact absurd hy (Set.disjoint_left.1 hST hx)
  obtain ⟨l, hl, hc, hlast⟩ := exists_nodup_isChain_of_reflTransGen h'
  refine ⟨e :: l, hl, ?_, hc.imp fun _ _ h => h.1, ⟨e, rfl, x, hxe, hx⟩, ⟨e', hlast, y, hy', hy⟩⟩
  exact fun a ha => edgeState_ne_none.2
    (hc.induction (fun a => ω a = true) _ (fun _ _ h _ => h.2) (fun _ => he) a ha)

/-- **Disjoint connections are disjoint paths**: two disjoint sets of vertices are connected `k`
times disjointly exactly when there are `k` disjoint open paths in the directed graph of the
hyperedges. -/
theorem mem_boxPow_openConn_iff (hST : Disjoint S T) {k : ℕ} :
    ω ∈ boxPow (openConn I O S T) k ↔ ∃ P : Fin k → List E,
      (∀ j, IsOpenVertexPath (fun e => edgeState I O e (ω e)) {e | (I e ∩ S).Nonempty}
        {e | (O e ∩ T).Nonempty} (P j)) ∧ Pairwise fun i j => (P i).Disjoint (P j) := by
  classical
  rw [boxPow, IsUpperSet.mem_boxAll_iff fun _ => isUpperSet_openConn I O S T]
  constructor
  · rintro ⟨K, hK, h⟩
    choose P hP using fun j => exists_isOpenVertexPath_of_mem_openConn hST (h j).2
    have hPK : ∀ j, ∀ e ∈ P j, e ∈ K j := fun j e he =>
      of_decide_eq_true (edgeState_ne_none.1 ((hP j).isOpen e he))
    refine ⟨P, fun j => ⟨(hP j).nodup, fun e he => edgeState_ne_none.2 ((h j).1 e (hPK j e he)), ?_,
      (hP j).head_mem, (hP j).last_mem⟩, fun i j hij e hi hj =>
        Finset.disjoint_left.1 (hK hij) (hPK i e hi) (hPK j e hj)⟩
    refine (hP j).isChain.imp_of_mem_imp fun e e' he _ => ?_
    rintro ⟨N, hN, he'⟩
    exact ⟨N, mem_edgeState.2 ⟨(h j).1 e (hPK j e he), (mem_edgeState.1 hN).2⟩, he'⟩
  · rintro ⟨P, hP, hd⟩
    refine ⟨fun j => (P j).toFinset, fun i j hij => List.disjoint_toFinset_iff_disjoint.2 (hd hij),
      fun j => ⟨fun e he => edgeState_ne_none.1 ((hP j).isOpen e (List.mem_toFinset.1 he)),
        (hP j).mem_openConn fun e he => decide_eq_true (List.mem_toFinset.2 he)⟩⟩

/-! ### Log-concavity -/

/-- **Log-concavity of the number of disjoint open connections** between two sets of vertices, for
finitely many independent hyperedges. -/
theorem boxPow_openConn_logConcave_of_fintype [Fintype E]
    (I O : E → Set V) (S T : Set V) (p : E → unitInterval) (k : ℕ) :
    let f : ℕ → ℝ := fun k =>
      (Measure.pi fun e => Ber(true, false, p e)).real (boxPow (openConn I O S T) k)
    f k * f (k + 2) ≤ f (k + 1) ^ 2 := by
  intro f
  by_cases hST : Disjoint S T
  · have hf : ∀ k, boxPow (openConn I O S T) k = {ω | ∃ P : Fin k → List E,
        (∀ j, IsOpenVertexPath (fun e => edgeState I O e (ω e)) {e | (I e ∩ S).Nonempty}
          {e | (O e ∩ T).Nonempty} (P j)) ∧ Pairwise fun i j => (P i).Disjoint (P j)} :=
      fun k => Set.ext fun ω => mem_boxPow_openConn_iff hST
    simp only [f, hf]
    exact vertexDisjointPaths_logConcave (fun e => Ber(true, false, p e)) (edgeState I O)
      {e | (I e ∩ S).Nonempty} {e | (O e ∩ T).Nonempty} k
  · simp [f, openConn_eq_univ hST]

/-- **Log-concavity of the number of disjoint open connections** between two sets of vertices, for
countably many independent hyperedges. -/
theorem boxPow_openConn_logConcave [Countable E]
    (I O : E → Set V) (S T : Set V) (p : E → unitInterval) (k : ℕ) :
    let f : ℕ → ℝ := fun k =>
      (Measure.infinitePi fun e => Ber(true, false, p e)).real (boxPow (openConn I O S T) k)
    f k * f (k + 2) ≤ f (k + 1) ^ 2 := by
  have hlim := tendsto_pi_real_boxPow_certifying (fun e => Ber(true, false, p e)) (openConn I O S T)
  simp only [certifying_openConn] at hlim
  exact le_of_tendsto_of_tendsto' ((hlim k).mul (hlim (k + 2))) ((hlim (k + 1)).pow 2) fun F =>
    boxPow_openConn_logConcave_of_fintype _ _ S T (fun e : F => p e) k

/-- **Root monotonicity of the number of disjoint open connections**: the `k`-th root of the
probability of `k` disjoint open connections does not increase with `k`. -/
theorem boxPow_openConn_rootMonotone [Countable E]
    (I O : E → Set V) (S T : Set V) (p : E → unitInterval) (k : ℕ) :
    let f : ℕ → ℝ := fun k =>
      (Measure.infinitePi fun e => Ber(true, false, p e)).real (boxPow (openConn I O S T) k)
    f (k + 1) ^ k ≤ f k ^ (k + 1) := by
  intro f
  refine pow_succ_le_pow_of_logConcave (fun _ => measureReal_nonneg) (by simp) (fun k hk => ?_)
    (boxPow_openConn_logConcave I O S T p) k
  exact le_antisymm (hk ▸ measureReal_mono (boxPow_antitone _ k.le_succ)) measureReal_nonneg

/-! ### Networks -/

namespace Network

variable (G : Network V E)

/-- A connection in a network is an open connection whose hyperedges lead from each of their members
to each other. -/
theorem setOf_conn_eq_openConn (s t : V) :
    {ω | G.conn ω s t} =
      openConn (fun e => (G.members e : Set V)) (fun e => (G.members e : Set V)) {s} {t} := by
  ext ω
  simp only [Set.mem_ofPred_eq, conn_iff_reflTransGen, mem_openConn, Set.mem_singleton_iff,
    exists_eq_left]
  rfl

/-- **Disjoint connections in a network**: `s` and `t` are joined `k` times disjointly exactly when
there are `k` pairwise disjoint finite sets of open hyperedges, each of which joins `s` to `t`. -/
theorem mem_boxPow_conn_iff [DecidableEq E] {ω : E → Bool} {s t : V} {k : ℕ} :
    ω ∈ boxPow {ω | G.conn ω s t} k ↔ ∃ K : Fin k → Finset E,
      Pairwise (Function.onFun Disjoint K) ∧
        ∀ j, (∀ e ∈ K j, ω e = true) ∧ G.conn (fun e => decide (e ∈ K j)) s t :=
  IsUpperSet.mem_boxAll_iff fun _ _ _ h hω => G.conn_mono h hω

/-- **Gladkov's Conjecture 1.4, first part**, for every network with countably many hyperedges: the
probability of `k` disjoint open connections between two vertices is log-concave in `k`. -/
theorem disjointPathProb_logConcave [Countable E]
    (p : E → unitInterval) (s t : V) (k : ℕ) :
    G.disjointPathProb p s t k * G.disjointPathProb p s t (k + 2) ≤
      G.disjointPathProb p s t (k + 1) ^ 2 := by
  simp only [disjointPathProb_def, setOf_conn_eq_openConn]
  exact boxPow_openConn_logConcave _ _ _ _ p k

/-- **Gladkov's Conjecture 1.4, second part**: the `k`-th root of the probability of `k` disjoint
open connections does not increase with `k`, stated without roots. -/
theorem disjointPathProb_rootMonotone [Countable E]
    (p : E → unitInterval) (s t : V) (k : ℕ) :
    G.disjointPathProb p s t (k + 1) ^ k ≤ G.disjointPathProb p s t k ^ (k + 1) := by
  simp only [disjointPathProb_def, setOf_conn_eq_openConn]
  exact boxPow_openConn_rootMonotone _ _ _ _ p k

end Network

/-! ### Directed multigraphs -/

/-- In a directed multigraph given by the tails and heads of its arcs, `s` reaches `t` along open
arcs exactly when the arc network joins `{s}` to `{t}` in the sense of `openConn`. -/
theorem setOf_reflTransGen_eq_openConn (tail head : E → V) (s t : V) :
    {ω : E → Bool | Relation.ReflTransGen
      (fun x y => ∃ e, ω e = true ∧ tail e = x ∧ head e = y) s t} =
        openConn (fun e => {tail e}) (fun e => {head e}) {s} {t} := by
  ext ω
  have h : (fun x y => ∃ e, ω e = true ∧ tail e = x ∧ head e = y) =
      fun x y => ∃ e, ω e = true ∧ x ∈ ({tail e} : Set V) ∧ y ∈ ({head e} : Set V) := by
    ext x y
    simp only [Set.mem_singleton_iff, @eq_comm V x, @eq_comm V y]
  simp only [Set.mem_ofPred_eq, mem_openConn, Set.mem_singleton_iff, exists_eq_left, h]

/-- **Log-concavity of the number of arc-disjoint open directed paths** from `s` to `t` in a
directed multigraph with countably many arcs, given by their tails and heads. -/
theorem directedPaths_logConcave [Countable E]
    (tail head : E → V) (p : E → unitInterval) (s t : V) (k : ℕ) :
    let f : ℕ → ℝ := fun k => (Measure.infinitePi fun e => Ber(true, false, p e)).real
      (boxPow {ω | Relation.ReflTransGen
        (fun x y => ∃ e, ω e = true ∧ tail e = x ∧ head e = y) s t} k)
    f k * f (k + 2) ≤ f (k + 1) ^ 2 := by
  rw [setOf_reflTransGen_eq_openConn]
  exact boxPow_openConn_logConcave _ _ _ _ p k

/-- **Root monotonicity of the number of arc-disjoint open directed paths**: the `k`-th root of
the probability of `k` arc-disjoint open directed paths from `s` to `t` does not increase with `k`,
stated without roots, in a directed multigraph with countably many arcs. -/
theorem directedPaths_rootMonotone [Countable E]
    (tail head : E → V) (p : E → unitInterval) (s t : V) (k : ℕ) :
    let f : ℕ → ℝ := fun k => (Measure.infinitePi fun e => Ber(true, false, p e)).real
      (boxPow {ω | Relation.ReflTransGen
        (fun x y => ∃ e, ω e = true ∧ tail e = x ∧ head e = y) s t} k)
    f (k + 1) ^ k ≤ f k ^ (k + 1) := by
  rw [setOf_reflTransGen_eq_openConn]
  exact boxPow_openConn_rootMonotone _ _ _ _ p k

end Percolation
