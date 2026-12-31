/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.StarterLaw

/-!
# A starter with three fair spokes

Splitting three spokes into series pairs leaves the outlet partition law unchanged.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

/-- Vertices of the spoke-split starter: `6` hidden vertices, `3` outlets, and `3` spoke midpoints
for hidden vertex `0`. -/
abbrev SplitStarterV : Type := Fin 6 ⊕ Fin 3 ⊕ Fin 3

/-- Edges of the spoke-split starter: hidden complete graph `Sym2 (Fin 6)`, remaining `15` spokes
with `v ≠ 0`, `3` fair bonds `(0, mid_j)`, and `3` gate bonds `(mid_j, outlet_j)`. -/
abbrev SplitStarterE : Type :=
  Sym2 (Fin 6) ⊕ {q : Fin 6 × Fin 3 // q.1 ≠ 0} ⊕ Fin 3 ⊕ Fin 3

/-- The three outlet vertices of `splitStarterNet`. -/
def splitStarterOut : Fin 3 → SplitStarterV :=
  fun j => .inr (.inl j)

/-- The three split starter outlets are distinct. -/
theorem splitStarterOut_injective : Function.Injective splitStarterOut := fun _ _ h =>
  Sum.inl.inj (Sum.inr.inj h)

/-- The spoke-split bond starter network. -/
def splitStarterNet : Network SplitStarterV SplitStarterE where
  members
    | .inl e => e.toFinset.map .inl
    | .inr (.inl ⟨(v, j), _⟩) => {.inl v, .inr (.inl j)}
    | .inr (.inr (.inl j)) => {.inl 0, .inr (.inr j)}
    | .inr (.inr (.inr j)) => {.inr (.inr j), .inr (.inl j)}

/-- `splitStarterNet` is a bond network. -/
theorem isBond_splitStarterNet : splitStarterNet.IsBond := by
  rintro (e | ⟨⟨v, j⟩, _⟩ | j | j)
  · simp only [splitStarterNet, card_map]
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.toFinset_mk_eq]
      exact (card_insert_le _ _).trans (by simp)
  · exact (card_insert_le _ _).trans (by simp)
  · exact (card_insert_le _ _).trans (by simp)
  · exact (card_insert_le _ _).trans (by simp)

/-- Edge biases on `splitStarterNet`: hidden edges `p`, other spokes `1 - x`, three fair bonds
`1 / 2`, three gate bonds `2 (1 - x)`. -/
noncomputable def splitStarterBias (p x : ℝ) : SplitStarterE → ℝ
  | .inl _ => p
  | .inr (.inl _) => 1 - x
  | .inr (.inr (.inl _)) => 1 / 2
  | .inr (.inr (.inr _)) => 2 * (1 - x)

/-- The three fair edges of `splitStarterNet`. -/
def splitFairEdge (j : Fin 3) : SplitStarterE :=
  .inr (.inr (.inl j))

/-- Each designated split edge is fair. -/
@[simp]
theorem splitStarterBias_fair (p x : ℝ) (j : Fin 3) :
    splitStarterBias p x (splitFairEdge j) = 1 / 2 := rfl

/-- The split starter parameters give valid biases. -/
theorem isBias_splitStarterBias {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : (7 / 10 : ℝ) < x) (hx1 : x < (95 / 100 : ℝ)) :
    IsBias (splitStarterBias p x) := by
  rintro (e | ⟨⟨v, j⟩, _⟩ | j | j)
  · exact ⟨hp0, hp1⟩
  · simp only [splitStarterBias]; constructor <;> linarith
  · norm_num [splitStarterBias]
  · simp only [splitStarterBias]; constructor <;> linarith

/-- The gate bond of the midpoint `j` of the spoke-split starter. -/
def splitGateEdge (j : Fin 3) : SplitStarterE := .inr (.inr (.inr j))

/-- Collapse of a configuration of the spoke-split starter onto the complete-graph starter: the
fair and gate bonds of the midpoint `j` act as the spoke `(0, j)`, the other edges are kept. -/
def splitCollapse (ω : SplitStarterE → Bool) : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool
  | .inl e => ω (.inl e)
  | .inr (v, j) => if h : v = 0 then ω (splitFairEdge j) && ω (splitGateEdge j)
      else ω (.inr (.inl ⟨(v, j), h⟩))

/-- The starter edge onto which a spoke-split edge is collapsed. -/
private def splitBlock : SplitStarterE → Sym2 (Fin 6) ⊕ Fin 6 × Fin 3
  | .inl e => .inl e
  | .inr (.inl q) => .inr q.val
  | .inr (.inr (.inl j)) => .inr (0, j)
  | .inr (.inr (.inr j)) => .inr (0, j)

/-- The vertices of the complete-graph starter, as vertices of the spoke-split network. -/
private def splitIncl : Fin 6 ⊕ Fin 3 → SplitStarterV :=
  Sum.elim (fun v => .inl v) (fun j => .inr (.inl j))

private theorem splitStarterNet_members_fair (j : Fin 3) :
    splitStarterNet.members (splitFairEdge j) = {.inl 0, .inr (.inr j)} := rfl

private theorem splitStarterNet_members_gate (j : Fin 3) :
    splitStarterNet.members (splitGateEdge j) = {.inr (.inr j), .inr (.inl j)} := rfl

private theorem splitStarterNet_members_spoke (v : Fin 6) (hv : v ≠ 0) (j : Fin 3) :
    splitStarterNet.members (.inr (.inl ⟨(v, j), hv⟩)) = {.inl v, .inr (.inl j)} := rfl

private theorem splitStarterNet_members_hidden (e : Sym2 (Fin 6)) :
    splitStarterNet.members (.inl e) = e.toFinset.map .inl := rfl

/-- Two-point closure: a predicate that holds at one end of a pair holds at the other. -/
private theorem two_point_closed {P : SplitStarterV → Prop} {p r : SplitStarterV}
    (hpr : P p → P r) (hrp : P r → P p) {a b : SplitStarterV}
    (ha : a ∈ ({p, r} : Finset SplitStarterV)) (hb : b ∈ ({p, r} : Finset SplitStarterV))
    (hwa : P a) : P b := by
  rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hwa
  · exact hpr hwa
  · exact hrp hwa
  · exact hwa

/-- A connection of the collapsed complete-graph starter is a connection of the spoke-split
network. -/
private theorem splitConn_of_starterConn (ω : SplitStarterE → Bool) {u v : Fin 6 ⊕ Fin 3}
    (h : starterNet.conn (splitCollapse ω) u v) :
    splitStarterNet.conn ω (splitIncl u) (splitIncl v) := by
  have hle : starterNet.conn (splitCollapse ω) ≤ (splitStarterNet.conn ω).comap splitIncl := by
    refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
    change splitStarterNet.conn ω (splitIncl a) (splitIncl b)
    rcases e with e0 | ⟨v, j⟩
    · have ha' : a ∈ e0.toFinset.map .inl := ha
      have hb' : b ∈ e0.toFinset.map .inl := hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb'
      exact Network.conn_of_mem_members (G := splitStarterNet) (e := .inl e0) he
        (Finset.mem_map.2 ⟨x, hx, rfl⟩) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    · by_cases hv : v = 0
      · subst hv
        have he' : ω (splitFairEdge j) && ω (splitGateEdge j) = true := by
          simpa [splitCollapse] using he
        rw [Bool.and_eq_true] at he'
        obtain ⟨hf, hg⟩ := he'
        have h1 : splitStarterNet.conn ω (.inl 0) (.inr (.inr j)) :=
          Network.conn_of_mem_members hf (by rw [splitStarterNet_members_fair]; simp)
            (by rw [splitStarterNet_members_fair]; simp)
        have h2 : splitStarterNet.conn ω (.inr (.inr j)) (.inr (.inl j)) :=
          Network.conn_of_mem_members hg (by rw [splitStarterNet_members_gate]; simp)
            (by rw [splitStarterNet_members_gate]; simp)
        have hcon : splitStarterNet.conn ω (.inl 0) (.inr (.inl j)) := Setoid.trans' _ h1 h2
        rcases (mem_starterNet_spoke 0 j a).1 ha with rfl | rfl <;>
          rcases (mem_starterNet_spoke 0 j b).1 hb with rfl | rfl
        · exact (splitStarterNet.conn ω).refl' _
        · exact hcon
        · exact Setoid.symm' _ hcon
        · exact (splitStarterNet.conn ω).refl' _
      · have hopen : ω (.inr (.inl ⟨(v, j), hv⟩)) = true := by
          simpa [splitCollapse, hv] using he
        have hvj : splitStarterNet.conn ω (.inl v) (.inr (.inl j)) :=
          Network.conn_of_mem_members hopen (by rw [splitStarterNet_members_spoke]; simp)
            (by rw [splitStarterNet_members_spoke]; simp)
        rcases (mem_starterNet_spoke v j a).1 ha with rfl | rfl <;>
          rcases (mem_starterNet_spoke v j b).1 hb with rfl | rfl
        · exact (splitStarterNet.conn ω).refl' _
        · exact hvj
        · exact Setoid.symm' _ hvj
        · exact (splitStarterNet.conn ω).refl' _
  exact hle h

/-- The predicate of the vertices of the spoke-split network that are joined to `u` in the
collapsed starter, with the midpoints of `0` joined through an open series pair. -/
private def splitWit (ω : SplitStarterE → Bool) (u : Fin 6 ⊕ Fin 3) : SplitStarterV → Prop
  | .inl v => starterNet.conn (splitCollapse ω) u (.inl v)
  | .inr (.inl j) => starterNet.conn (splitCollapse ω) u (.inr j)
  | .inr (.inr j) => (starterNet.conn (splitCollapse ω) u (.inl 0) ∧ ω (splitFairEdge j) = true) ∨
      (starterNet.conn (splitCollapse ω) u (.inr j) ∧ ω (splitGateEdge j) = true)

/-- The predicate `splitWit` is closed under the open bonds of the spoke-split network. -/
private theorem splitWit_closed (ω : SplitStarterE → Bool) (u : Fin 6 ⊕ Fin 3) :
    ∀ e, ω e = true → ∀ a ∈ splitStarterNet.members e, splitWit ω u a →
      ∀ b ∈ splitStarterNet.members e, splitWit ω u b := by
  intro e he a ha hwa b hb
  rcases e with e0 | ⟨⟨v, j⟩, hv⟩ | j | j
  · rw [splitStarterNet_members_hidden] at ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
    have hxy : starterNet.conn (splitCollapse ω) (.inl x) (.inl y) :=
      Network.conn_of_mem_members (G := starterNet) (e := .inl e0) he
        (Finset.mem_map.2 ⟨x, hx, rfl⟩) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    exact Setoid.trans' _ (show starterNet.conn (splitCollapse ω) u (.inl x) from hwa) hxy
  · -- a spoke `(v, j)` with `v ≠ 0`
    have hopen : splitCollapse ω (.inr (v, j)) = true := by
      simpa [splitCollapse, hv] using he
    have hvj : starterNet.conn (splitCollapse ω) (.inl v) (.inr j) :=
      Network.conn_of_mem_members (G := starterNet) (e := .inr (v, j)) hopen
        ((mem_starterNet_spoke v j _).2 (Or.inl rfl))
        ((mem_starterNet_spoke v j _).2 (Or.inr rfl))
    have ha' : a ∈ ({.inl v, .inr (.inl j)} : Finset SplitStarterV) := ha
    have hb' : b ∈ ({.inl v, .inr (.inl j)} : Finset SplitStarterV) := hb
    exact two_point_closed (P := splitWit ω u) (p := .inl v) (r := .inr (.inl j))
      (fun h => Setoid.trans' _ h hvj) (fun h => Setoid.trans' _ h (Setoid.symm' _ hvj))
      ha' hb' hwa
  · -- the fair bond of the midpoint `j`
    have ha' : a ∈ ({.inl 0, .inr (.inr j)} : Finset SplitStarterV) := ha
    have hb' : b ∈ ({.inl 0, .inr (.inr j)} : Finset SplitStarterV) := hb
    refine two_point_closed (P := splitWit ω u) (p := .inl 0) (r := .inr (.inr j))
      (fun h => Or.inl ⟨h, he⟩) ?_ ha' hb' hwa
    rintro (⟨h0, -⟩ | ⟨h1, hg⟩)
    · exact h0
    · have hc : splitCollapse ω (.inr (0, j)) = true := by
        change (ω (splitFairEdge j) && ω (splitGateEdge j)) = true
        rw [Bool.and_eq_true]
        exact ⟨he, hg⟩
      have hc0 : starterNet.conn (splitCollapse ω) (.inl 0) (.inr j) :=
        Network.conn_of_mem_members (G := starterNet) (e := .inr (0, j)) hc
          ((mem_starterNet_spoke 0 j _).2 (Or.inl rfl))
          ((mem_starterNet_spoke 0 j _).2 (Or.inr rfl))
      exact Setoid.trans' _ h1 (Setoid.symm' _ hc0)
  · -- the gate bond of the midpoint `j`
    have ha' : a ∈ ({.inr (.inr j), .inr (.inl j)} : Finset SplitStarterV) := ha
    have hb' : b ∈ ({.inr (.inr j), .inr (.inl j)} : Finset SplitStarterV) := hb
    refine two_point_closed (P := splitWit ω u) (p := .inr (.inr j)) (r := .inr (.inl j))
      ?_ (fun h => Or.inr ⟨h, he⟩) ha' hb' hwa
    rintro (⟨h0, hf⟩ | ⟨h1, -⟩)
    · have hc : splitCollapse ω (.inr (0, j)) = true := by
        change (ω (splitFairEdge j) && ω (splitGateEdge j)) = true
        rw [Bool.and_eq_true]
        exact ⟨hf, he⟩
      have hc0 : starterNet.conn (splitCollapse ω) (.inl 0) (.inr j) :=
        Network.conn_of_mem_members (G := starterNet) (e := .inr (0, j)) hc
          ((mem_starterNet_spoke 0 j _).2 (Or.inl rfl))
          ((mem_starterNet_spoke 0 j _).2 (Or.inr rfl))
      exact Setoid.trans' _ h0 hc0
    · exact h1

/-- The collapse of the spoke-split network: the outlets are joined in the spoke-split network
exactly when they are joined in the collapsed complete-graph starter. -/
private theorem starterConn_of_splitConn (ω : SplitStarterE → Bool) {u v : Fin 6 ⊕ Fin 3}
    (h : splitStarterNet.conn ω (splitIncl u) (splitIncl v)) :
    starterNet.conn (splitCollapse ω) u v := by
  have hx : splitWit ω u (splitIncl u) := by
    rcases u with x | j
    · exact (starterNet.conn _).refl' _
    · exact (starterNet.conn _).refl' _
  have hy := Network.mem_of_conn (G := splitStarterNet) (W := {z | splitWit ω u z})
    (splitWit_closed ω u) h hx
  rcases v with y | j
  · exact hy
  · exact hy

/-- The partition of the spoke-split network is the partition of the collapsed starter. -/
theorem termPartition_splitStarterNet_eq (ω : SplitStarterE → Bool) :
    splitStarterNet.termPartition splitStarterOut ω =
      starterNet.termPartition .inr (splitCollapse ω) := by
  ext i j
  rw [Network.termPartition_apply, Network.termPartition_apply]
  exact ⟨fun h => starterConn_of_splitConn ω h, fun h => splitConn_of_starterConn ω h⟩

private theorem splitBlock_dependsOn (k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3) :
    DependsOn (fun ω : SplitStarterE → Bool => splitCollapse ω k) {e | splitBlock e = k} := by
  intro ω ω' h
  rcases k with e0 | ⟨v, j⟩
  · exact h (.inl e0) rfl
  · by_cases hv : v = 0
    · subst hv
      change (ω (splitFairEdge j) && ω (splitGateEdge j)) =
        (ω' (splitFairEdge j) && ω' (splitGateEdge j))
      rw [h (splitFairEdge j) rfl, h (splitGateEdge j) rfl]
    · simp only [splitCollapse, hv, ↓reduceDIte]
      exact h (.inr (.inl ⟨(v, j), hv⟩)) rfl

private theorem splitBlock_bernProb (p x : ℝ) (k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3) :
    bernProb (splitStarterBias p x) {ω | splitCollapse ω k = true} = starterBias p x k := by
  rcases k with e0 | ⟨v, j⟩
  · change bernProb (splitStarterBias p x) {ω | ω (.inl e0) = true} = starterBias p x (.inl e0)
    rw [bernProb_eq_true]
    simp [splitStarterBias, starterBias, completeBias]
  · by_cases hv : v = 0
    · subst hv
      have hset : {ω : SplitStarterE → Bool | splitCollapse ω (.inr (0, j)) = true} =
          {ω | ∀ i ∈ ({splitFairEdge j, splitGateEdge j} : Finset SplitStarterE), ω i = true} := by
        ext ω
        simp [splitCollapse]
      rw [hset, bernProb_forall_mem, Finset.prod_pair (by simp [splitFairEdge, splitGateEdge])]
      simp [splitStarterBias, splitFairEdge, splitGateEdge, starterBias, completeBias]
    · have hset : {ω : SplitStarterE → Bool | splitCollapse ω (.inr (v, j)) = true} =
          {ω | ω (.inr (.inl ⟨(v, j), hv⟩)) = true} := by
        ext ω
        simp [splitCollapse, hv]
      rw [hset, bernProb_eq_true]
      simp [splitStarterBias, starterBias, completeBias]

/-- Splitting the three spokes of hidden vertex `0` into `(fair, gate)` pairs of
probabilities `(1 / 2, 2 (1 - x))` preserves the exact terminal partition law. -/
theorem termLaw_splitStarterNet (p x : ℝ) :
    splitStarterNet.termLaw splitStarterOut (splitStarterBias p x) =
      starterNet.termLaw .inr (starterBias p x) := by
  classical
  funext π
  have hpart := termPartition_splitStarterNet_eq
  have hD : Pairwise (Function.onFun Disjoint fun k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 =>
      {e : SplitStarterE | splitBlock e = k}) := fun k k' hkk' =>
    Set.disjoint_left.2 fun e h1 h2 =>
      hkk' ((show splitBlock e = k from h1).symm.trans (show splitBlock e = k' from h2))
  let F : (Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool) → ℝ := fun ω' =>
    if starterNet.termPartition .inr ω' = π then 1 else 0
  have hmeas : bernExp (splitStarterBias p x) (fun ω => F (splitCollapse ω)) =
      bernExp (starterBias p x) F := by
    have h := bernExp_comp_of_dependsOn (splitStarterBias p x) (fun ω => splitCollapse ω) hD
      (fun k => splitBlock_dependsOn k) F
    have hfun : (fun k => bernProb (splitStarterBias p x) {ω | splitCollapse ω k = true}) =
        starterBias p x := funext fun k => splitBlock_bernProb p x k
    exact h.trans (congrArg (fun g => bernExp g F) hfun)
  rw [Network.termLaw_apply, Network.termLaw_apply, ← bernExp_ite_one, ← bernExp_ite_one]
  calc bernExp (splitStarterBias p x)
        (fun ω => if splitStarterNet.termPartition splitStarterOut ω = π then (1 : ℝ) else 0)
      = bernExp (splitStarterBias p x) (fun ω => F (splitCollapse ω)) :=
        bernExp_congr _ fun ω => by simp only [F, hpart ω]
    _ = bernExp (starterBias p x) F := hmeas
    _ = bernExp (starterBias p x)
        (fun ω => if starterNet.termPartition .inr ω = π then (1 : ℝ) else 0) := rfl

end Percolation.Influence.LowerBound
