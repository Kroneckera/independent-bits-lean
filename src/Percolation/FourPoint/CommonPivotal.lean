/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import Percolation.FourPoint.Defs
public import Percolation.Network.EdgeInduction
public import Percolation.Network.Operations
public import Percolation.Tools.Combinatorics.SimpleChain

/-!
# An edge pivotal for two connections forces a crossing

Outline: `GUIDE.md` §9.3; catalog `docs/04-four-point-covariance-and-influences.md`, §4.2, item 1.
Source: the folding argument for four-point near-majority maximizers, proof of item 2 (the paths
`P`, `Q` and their first and last common vertices `z₀`, `z₁`).

Let `G` be a bond network and `e` an edge that can be pivotal for `a ∼ b` and can be pivotal for
`c ∼ d`. Take repetition-free chains `P` from `a` to `b` and `Q` from `c` to `d` of open edges;
both pass through the two ends of `e`. Let `z₀`, `z₁` be the first and the last vertex of `P` on
`Q`. Depending on the order of `z₀` and `z₁` on `Q`, the segments `P[a, z₀] ∪ Q[c, z₀]` and
`P[z₁, b] ∪ Q[z₁, d]` (or the corresponding pair for `d` and `c`) are disjoint; opening exactly the
edges inside the first set or inside the second one gives a crossing.

* `exists_disjoint_eqvGen_of_isChain` (in `Tools/Combinatorics/SimpleChain`): the combinatorial
  core, for two repetition-free chains of a relation that share two distinct elements.
* `Network.IsBond.exists_isCrossing_of_isPivotal`: the plain form; if `e` can be pivotal for both
  connections, some configuration has a crossing.
* `Network.IsBond.exists_isCrossing_of_isPivotal_between`: the form for an interval `[ω₀, ω₁]`
  in which `e` is free, obtained by contracting the clusters of `ω₀` and keeping only the free
  edges (`Network.intervalMinor`, `Network.conn_extendFree`).
* `Network.IsBond.bernProb_inter_of_bernProb_isCrossing_eq_zero`: if a crossing has probability
  zero, then `a ∼ b` and `c ∼ d` are independent. Every configuration between that of the sure edges
  and that of the possible edges has positive weight, so none of them has a crossing, and no random
  edge can be pivotal for both connections there.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

variable {V : Type*}

namespace Network

variable {E : Type*} {G : Network V E}

/-! ### The plain form -/

/-- A chain of single open edges, with `e` open, between two vertices that are not joined with
`e` closed passes through two distinct members of `e`. -/
theorem exists_mem_members_of_isChain [DecidableEq E] {ω : E → Bool} {e : E} {a b : V}
    {l : List V} (hl : (a :: l).IsChain (G.Joins (Function.update ω e true)))
    (hb : b ∈ (a :: l).getLast?) (hab : ¬G.conn (Function.update ω e false) a b) :
    ∃ x ∈ a :: l, ∃ y ∈ a :: l, x ≠ y ∧ x ∈ G.members e ∧ y ∈ G.members e := by
  by_contra h
  push Not at h
  -- a step of the chain with `e` open is a step with `e` closed, or a repeated vertex
  have step : ∀ x y, G.Joins (Function.update ω e true) x y ∧ x ∈ a :: l ∧ y ∈ a :: l →
      G.conn (Function.update ω e false) x y := by
    rintro x y ⟨⟨f, hf, hx, hy⟩, hxL, hyL⟩
    by_cases hfe : f = e
    · subst hfe
      by_cases hxy' : x = y
      · subst hxy'
        exact (G.conn _).refl' x
      · exact absurd hy (h x hxL y hyL hxy' hx)
    · rw [Function.update_of_ne hfe] at hf
      exact Relation.EqvGen.rel _ _ ⟨f, by rwa [Function.update_of_ne hfe], hx, hy⟩
  exact hab (Setoid.eqvGen_le step
    (eqvGen_of_mem_of_isChain hl List.mem_cons_self (List.mem_of_mem_getLast? hb)))

/-- **Separated sets give a crossing.** In a bond network let `S ∋ a` and `T ∋ b` be disjoint
sets such that, through edges inside `S`, `a` is joined to `c`, and through edges inside `T`, `b`
is joined to `d`. Opening exactly the edges inside `S` or inside `T` gives a crossing. -/
theorem IsBond.exists_isCrossing_of_disjoint (hG : G.IsBond) {S T : Set V} (hST : Disjoint S T)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ T)
    (hac : Relation.EqvGen (fun x y => G.Joins (fun _ => true) x y ∧ x ∈ S ∧ y ∈ S) a c)
    (hbd : Relation.EqvGen (fun x y => G.Joins (fun _ => true) x y ∧ x ∈ T ∧ y ∈ T) b d) :
    ∃ ω, IsCrossing (G.conn ω) a b c d := by
  classical
  let η : E → Bool := fun f => decide ((G.members f : Set V) ⊆ S ∨ (G.members f : Set V) ⊆ T)
  have step : ∀ {U : Set V}, U = S ∨ U = T → ∀ {x y : V},
      Relation.EqvGen (fun x y => G.Joins (fun _ => true) x y ∧ x ∈ U ∧ y ∈ U) x y →
        G.conn η x y := by
    intro U hU x y h
    refine Setoid.eqvGen_le (s := G.conn η) ?_ h
    rintro x y ⟨⟨f, -, hxf, hyf⟩, hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      exact (G.conn η).refl' x
    · have hf : (G.members f : Set V) ⊆ U := by
        rw [hG.members_eq_pair hxf hyf hxy, Finset.coe_pair]
        exact Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
      refine Relation.EqvGen.rel _ _ ⟨f, ?_, hxf, hyf⟩
      rcases hU with rfl | rfl <;> simp [η, hf]
  have hsep : G.conn η ≤ Setoid.ker fun v => decide (v ∈ S) := by
    refine Setoid.eqvGen_le fun x y ⟨f, hf, hx, hy⟩ => Setoid.ker_def.2 ?_
    simp only [η, decide_eq_true_eq] at hf
    rcases hf with hf | hf
    · simp [hf hx, hf hy]
    · simp [Set.disjoint_right.1 hST (hf hx), Set.disjoint_right.1 hST (hf hy)]
  refine ⟨η, fun hab => ?_, .inl ⟨step (.inl rfl) hac, step (.inr rfl) hbd⟩⟩
  have := Setoid.ker_def.1 (hsep hab)
  simp [ha, Set.disjoint_right.1 hST hb] at this

/-- **An edge pivotal for two connections forces a crossing** (plain form): in a bond network, if
the edge `e` can be pivotal for `a ∼ b` and can be pivotal for `c ∼ d`, then some configuration
has a crossing. -/
theorem IsBond.exists_isCrossing_of_isPivotal [DecidableEq E] (hG : G.IsBond) {a b c d : V}
    {e : E} {ω ω' : E → Bool} (hA : IsPivotal {ω | G.conn ω a b} e ω)
    (hB : IsPivotal {ω | G.conn ω c d} e ω') : ∃ η, IsCrossing (G.conn η) a b c d := by
  classical
  rw [isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn a b)] at hA
  rw [isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn c d)] at hB
  obtain ⟨hA1, hA0⟩ := hA
  obtain ⟨hB1, hB0⟩ := hB
  obtain ⟨l, hln, hlc, hlb⟩ :=
    exists_nodup_isChain_of_reflTransGen (G.conn_iff_reflTransGen.1 hA1)
  obtain ⟨m, hmn, hmc, hmd⟩ :=
    exists_nodup_isChain_of_reflTransGen (G.conn_iff_reflTransGen.1 hB1)
  obtain ⟨x, hxP, y, hyP, hxy, hxe, hye⟩ := exists_mem_members_of_isChain hlc hlb hA0
  obtain ⟨x', hx'Q, y', hy'Q, hx'y', hx'e, hy'e⟩ := exists_mem_members_of_isChain hmc hmd hB0
  have hpair := hG.members_eq_pair hxe hye hxy
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hx'e hy'e
  have hxQ : x ∈ c :: m ∧ y ∈ c :: m := by
    rcases hx'e with rfl | rfl <;> rcases hy'e with rfl | rfl <;> simp_all
  have hmono : ∀ {ω : E → Bool} ⦃u v : V⦄, G.Joins ω u v → G.Joins (fun _ => true) u v :=
    fun ⟨f, _, hu, hv⟩ => ⟨f, rfl, hu, hv⟩
  obtain ⟨S, T, hST, haS, hbT, h | h⟩ := exists_disjoint_eqvGen_of_isChain hln
    (hlc.imp hmono) hlb hmn (hmc.imp hmono) hmd hxy hxP hyP hxQ.1 hxQ.2
  · exact hG.exists_isCrossing_of_disjoint hST haS hbT h.1 h.2
  · obtain ⟨η, hη⟩ := hG.exists_isCrossing_of_disjoint hST haS hbT h.1 h.2
    exact ⟨η, isCrossing_swap_right.1 hη⟩

/-! ### Contraction of an interval -/

section Interval

variable (ω₀ ω₁ : E → Bool)

/-- The configuration that agrees with `η` on the free edges of the interval `[ω₀, ω₁]` (closed in
`ω₀` and open in `ω₁`) and with `ω₀` on the other edges. -/
def extendFree (η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool) : E → Bool :=
  fun e => if h : ω₀ e = false ∧ ω₁ e = true then η ⟨e, h⟩ else ω₀ e

variable {ω₀ ω₁}

/-- On a free edge `extendFree` reads `η`. -/
theorem extendFree_of_free {η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool} {e : E}
    (h : ω₀ e = false ∧ ω₁ e = true) : extendFree ω₀ ω₁ η e = η ⟨e, h⟩ := by
  simp [extendFree, h.1, h.2]

/-- Off the free edges `extendFree` agrees with `ω₀`. -/
theorem extendFree_of_not_free {η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool} {e : E}
    (h : ¬(ω₀ e = false ∧ ω₁ e = true)) : extendFree ω₀ ω₁ η e = ω₀ e := by
  simp [extendFree, h]

/-- The extension of any configuration of the free edges lies above `ω₀`. -/
private theorem le_extendFree (η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool) :
    ω₀ ≤ extendFree ω₀ ω₁ η := fun e => by
  by_cases hf : ω₀ e = false ∧ ω₁ e = true
  · rw [extendFree_of_free hf, hf.1]
    exact Bool.false_le _
  · exact (extendFree_of_not_free hf).ge

/-- The extension of a configuration of the free edges lies in the interval. -/
theorem extendFree_mem_Icc (h : ω₀ ≤ ω₁) (η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool) :
    ω₀ ≤ extendFree ω₀ ω₁ η ∧ extendFree ω₀ ω₁ η ≤ ω₁ := by
  refine ⟨le_extendFree η, fun e => ?_⟩
  by_cases hf : ω₀ e = false ∧ ω₁ e = true
  · rw [extendFree_of_free hf, hf.2]
    exact Bool.le_true _
  · rw [extendFree_of_not_free hf]
    exact h e

/-- A configuration of the interval is the extension of its restriction to the free edges. -/
theorem extendFree_restrict {ω : E → Bool} (h₀ : ω₀ ≤ ω) (h₁ : ω ≤ ω₁) :
    extendFree ω₀ ω₁ (fun f => ω f.val) = ω := by
  funext e
  by_cases hf : ω₀ e = false ∧ ω₁ e = true
  · exact extendFree_of_free hf
  · rw [extendFree_of_not_free hf]
    have h0 := h₀ e
    have h1 := h₁ e
    revert hf h0 h1
    cases ω₀ e <;> cases ω₁ e <;> cases ω e <;> simp

variable (G ω₀ ω₁)

open Classical in
/-- The minor of `G` for the interval `[ω₀, ω₁]`: the clusters of `ω₀` are contracted to points,
and only the free edges (closed in `ω₀` and open in `ω₁`) are kept. -/
noncomputable def intervalMinor :
    Network (Quotient (G.conn ω₀)) {e // ω₀ e = false ∧ ω₁ e = true} :=
  (G.map (Quotient.mk _)).comp Subtype.val

variable {G}

/-- The minor of an interval of a bond network is a bond network. -/
theorem IsBond.intervalMinor (hG : G.IsBond) : (G.intervalMinor ω₀ ω₁).IsBond := by
  classical
  exact isBond_comp (isBond_map hG _) _

variable {ω₀ ω₁}

/-- **Clusters of the interval minor**: two vertices are joined in the extension of `η` exactly when
their classes are joined in the minor at `η`. -/
theorem conn_extendFree (η : {e // ω₀ e = false ∧ ω₁ e = true} → Bool) :
    G.conn (extendFree ω₀ ω₁ η) = ((G.intervalMinor ω₀ ω₁).conn η).comap (Quotient.mk _) := by
  classical
  set q : V → Quotient (G.conn ω₀) := Quotient.mk _ with hq
  have hminor : (G.intervalMinor ω₀ ω₁).conn η = (G.map q).conn (extendFree ω₀ ω₁ η) := by
    apply le_antisymm
    · refine Setoid.eqvGen_le fun X Y ⟨f, hf, hX, hY⟩ => ?_
      refine Relation.EqvGen.rel _ _
        ⟨f.val, by rw [extendFree_of_free f.property]; exact hf, ?_, ?_⟩
      · simpa [intervalMinor, q] using hX
      · simpa [intervalMinor, q] using hY
    · refine Setoid.eqvGen_le fun X Y ⟨e, he, hX, hY⟩ => ?_
      by_cases hf : ω₀ e = false ∧ ω₁ e = true
      · rw [extendFree_of_free hf] at he
        refine Relation.EqvGen.rel _ _ ⟨⟨e, hf⟩, he, ?_, ?_⟩
        · simpa [intervalMinor, q] using hX
        · simpa [intervalMinor, q] using hY
      · rw [extendFree_of_not_free hf] at he
        rw [members_map, Finset.mem_image] at hX hY
        obtain ⟨x, hx, rfl⟩ := hX
        obtain ⟨y, hy, rfl⟩ := hY
        have hxy : q x = q y := Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, hx, hy⟩)
        rw [hxy]
  have hker : Setoid.ker q = G.conn ω₀ := Setoid.ker_mk_eq _
  rw [hminor, conn_map, Setoid.comap_map_eq_sup_ker, hker]
  exact (sup_eq_left.2 (G.conn_mono (le_extendFree η))).symm

/-- **Pivotality in the interval minor**: for a configuration `ω` of the interval and a free edge
`e`, the edge is pivotal for `x ∼ y` at `ω` exactly when it is pivotal for the connection of the
classes of `x` and `y` in the minor at the restriction of `ω`. -/
theorem isPivotal_intervalMinor_iff [DecidableEq E] {ω : E → Bool} (h₀ : ω₀ ≤ ω) (h₁ : ω ≤ ω₁)
    {e : E} (he : ω₀ e = false ∧ ω₁ e = true) (x y : V) :
    IsPivotal {η | (G.intervalMinor ω₀ ω₁).conn η (Quotient.mk _ x) (Quotient.mk _ y)} ⟨e, he⟩
        (fun f => ω f.val) ↔ IsPivotal {ω | G.conn ω x y} e ω := by
  have key : ∀ t : Bool, Function.update (fun f : {e // ω₀ e = false ∧ ω₁ e = true} => ω f.val)
      ⟨e, he⟩ t = fun f => Function.update ω e t f.val := fun t =>
    (Function.update_comp_eq_of_injective ω Subtype.val_injective ⟨e, he⟩ t).symm
  have hmem : ∀ t : Bool,
      Function.update (fun f => ω f.val) ⟨e, he⟩ t ∈
          {η | (G.intervalMinor ω₀ ω₁).conn η (Quotient.mk _ x) (Quotient.mk _ y)} ↔
        Function.update ω e t ∈ {ω | G.conn ω x y} := by
    intro t
    have hIcc₀ : ω₀ ≤ Function.update ω e t := fun f => by
      rcases eq_or_ne f e with rfl | hf
      · simp [he.1]
      · simpa [Function.update_of_ne hf] using h₀ f
    have hIcc₁ : Function.update ω e t ≤ ω₁ := fun f => by
      rcases eq_or_ne f e with rfl | hf
      · simp [he.2]
      · simpa [Function.update_of_ne hf] using h₁ f
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, key]
    conv_rhs => rw [← extendFree_restrict hIcc₀ hIcc₁]
    rw [conn_extendFree]
    rfl
  simp only [IsPivotal, hmem]

end Interval

/-- **An edge pivotal for two connections forces a crossing**: in a bond network, let `e` be
closed in `ω₀` and open in `ω₁`, and let `e` be pivotal for `a ∼ b` at some configuration between
`ω₀` and `ω₁`, and pivotal for `c ∼ d` at another. Then some configuration between `ω₀` and `ω₁`
has a crossing. -/
theorem IsBond.exists_isCrossing_of_isPivotal_between [DecidableEq E] (hG : G.IsBond)
    (a b c d : V) {ω₀ ω₁ : E → Bool} {e : E} (he₀ : ω₀ e = false) (he₁ : ω₁ e = true)
    (hA : ∃ ω, ω₀ ≤ ω ∧ ω ≤ ω₁ ∧ IsPivotal {ω | G.conn ω a b} e ω)
    (hB : ∃ ω, ω₀ ≤ ω ∧ ω ≤ ω₁ ∧ IsPivotal {ω | G.conn ω c d} e ω) :
    ∃ ω, ω₀ ≤ ω ∧ ω ≤ ω₁ ∧ IsCrossing (G.conn ω) a b c d := by
  obtain ⟨ω, h₀, h₁, hA⟩ := hA
  obtain ⟨ω', h₀', h₁', hB⟩ := hB
  obtain ⟨η, hη⟩ := (hG.intervalMinor ω₀ ω₁).exists_isCrossing_of_isPivotal
    ((isPivotal_intervalMinor_iff h₀ h₁ ⟨he₀, he₁⟩ a b).2 hA)
    ((isPivotal_intervalMinor_iff h₀' h₁' ⟨he₀, he₁⟩ c d).2 hB)
  obtain ⟨hη₀, hη₁⟩ := extendFree_mem_Icc (h₀.trans h₁) η
  exact ⟨extendFree ω₀ ω₁ η, hη₀, hη₁, by rw [conn_extendFree]; exact isCrossing_comap.2 hη⟩

/-! ### Zero crossing -/

/-- **Zero crossing gives independence**: in bond percolation with probabilities in `[0, 1]`, if
a crossing has probability zero, then the events `a ∼ b` and `c ∼ d` are independent. -/
theorem IsBond.bernProb_inter_of_bernProb_isCrossing_eq_zero [Fintype E]
    [DecidableEq E] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V)
    (h : bernProb p {ω | IsCrossing (G.conn ω) a b c d} = 0) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} =
      bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d} := by
  refine bernProb_inter_of_forall_not_isPivotal hp (A := {ω | G.conn ω a b})
    (B := {ω | G.conn ω c d}) fun i h0 h1 => ?_
  by_contra hne
  simp only [not_or, not_forall, not_not, exists_prop] at hne
  obtain ⟨⟨x, hx, hAx⟩, y, hy, hBy⟩ := hne
  rw [bernWeight_pos_iff_mem_Icc hp] at hx hy
  obtain ⟨z, hz₀, hz₁, hz⟩ := hG.exists_isCrossing_of_isPivotal_between a b c d
    (e := i) (by simpa using h1.ne) (by simpa using h0.ne') ⟨x, hx.1, hx.2, hAx⟩
    ⟨y, hy.1, hy.2, hBy⟩
  have hzpos : 0 < bernWeight p z := (bernWeight_pos_iff_mem_Icc hp).2 ⟨hz₀, hz₁⟩
  have hle : ∑ x ∈ {z}, bernWeight p x ≤ bernProb p {ω | IsCrossing (G.conn ω) a b c d} :=
    sum_bernWeight_le_bernProb hp fun x hx => by rwa [Finset.mem_singleton.1 hx]
  rw [Finset.sum_singleton, h] at hle
  exact hzpos.not_ge hle

end Network

end Percolation
