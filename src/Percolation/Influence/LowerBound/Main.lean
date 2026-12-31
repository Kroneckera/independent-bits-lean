/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.FixedPoint
public import Percolation.Influence.LowerBound.RecTreeNetwork
public import Percolation.Influence.LowerBound.GreedyTree
public import Percolation.Influence.LowerBound.StarterParams
public import Percolation.Influence.LowerBound.SplitStarterDeriv
public import Percolation.Influence.Reduction
public import Percolation.Influence.Statements
public import Percolation.FourPoint.FairRestriction
public import BernoulliCube.Conditioning

/-!
# A polynomial lower bound for total connection influence

Substitute the starter into a greedy tree, pin the other edges, and retain the connected
component of the terminals. The resulting fair bond network has at most the given budget.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Influence.LowerBound

private theorem ten_rpow_le_four : (10 : ℝ) ^ (851 / 2500 : ℝ) ≤ 4 := by
  calc (10 : ℝ) ^ (851 / 2500 : ℝ) ≤ 10 ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ ((4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by gcongr; norm_num
    _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

open RecTree

/-- Averaging over unselected coordinates preserves the sum of influences on `S`. -/
private theorem pin_sum_influence_eq_bernExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (S : Finset ι) (f : (ι → Bool) → ℝ) :
    ∑ i ∈ S, influence p f i =
      bernExp p fun x => ∑ i ∈ S, influence (Sᶜ.piecewise (fun j => bitInd (x j)) p) f i := by
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [influence, ← bernExp_condOn p Sᶜ]
  exact bernExp_congr _ fun x => condOn_eq_bernExp_piecewise _ _ _ _

/-- Restricting a network to a closed cluster preserves connectivity between its vertices. -/
private theorem pin_conn_restrict_iff {V F : Type} (G₁ : Network V F) (C : Finset V)
    (hC : ∀ e, ¬Disjoint (G₁.members e) C → G₁.members e ⊆ C)
    (G' : Network {v // v ∈ C} F)
    (hG' : ∀ e (x : {v // v ∈ C}), x ∈ G'.members e ↔ (x : V) ∈ G₁.members e)
    (τ : F → Bool) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    G'.conn τ ⟨u, hu⟩ ⟨v, hv⟩ ↔ G₁.conn τ u v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ y : {v // v ∈ C}, Relation.ReflTransGen (G'.Joins τ) ⟨u, hu⟩ y →
        Relation.ReflTransGen (G₁.Joins τ) u y.val := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail m z _ hstep ih =>
        obtain ⟨e, he, hm, hz⟩ := G'.joins_iff.1 hstep
        exact ih.tail (G₁.joins_iff.2 ⟨e, he, (hG' e m).1 hm, (hG' e z).1 hz⟩)
    exact (G₁.conn_iff_reflTransGen).2 (key ⟨v, hv⟩ ((G'.conn_iff_reflTransGen).1 h))
  · have key : ∀ y : V, Relation.ReflTransGen (G₁.Joins τ) u y →
        ∃ hy : y ∈ C, G'.conn τ ⟨u, hu⟩ ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => exact ⟨hu, (G'.conn τ).refl' _⟩
      | @tail m z _ hstep ih =>
        obtain ⟨hm, hum⟩ := ih
        obtain ⟨e, he, hxm, hxz⟩ := G₁.joins_iff.1 hstep
        have hzC : z ∈ C := hC e (Finset.not_disjoint_iff.2 ⟨m, hxm, hm⟩) hxz
        have hstepG : G'.conn τ ⟨m, hm⟩ ⟨z, hzC⟩ :=
          Network.conn_of_mem_members he ((hG' e ⟨m, hm⟩).2 hxm) ((hG' e ⟨z, hzC⟩).2 hxz)
        exact ⟨hzC, (G'.conn τ).trans' hum hstepG⟩
    obtain ⟨_, hconn⟩ := key v ((G₁.conn_iff_reflTransGen).1 h)
    exact hconn

/-- Trimming a bond network to the all-open cluster of `ra` yields a connected bond network. -/
private theorem pin_trim {V F : Type} [Finite V] (G₁ : Network V F)
    (hG₁ : G₁.IsBond) {ra rb : V} (hconn : G₁.conn (fun _ => true) ra rb) :
    ∃ (C : Finset V) (G' : Network {v // v ∈ C} F) (hra : ra ∈ C) (hrb : rb ∈ C),
      G'.IsBond ∧ (∀ u v : {v // v ∈ C}, G'.conn (fun _ => true) u v) ∧
        ∀ τ : F → Bool, (G'.conn τ ⟨ra, hra⟩ ⟨rb, hrb⟩ ↔ G₁.conn τ ra rb) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC⟩ : ∃ C : Finset V, C = G₁.cluster (fun _ => true) {ra} := ⟨_, rfl⟩
  have hmemC : ∀ x, x ∈ C ↔ G₁.conn (fun _ => true) ra x := by
    intro x
    rw [hC, Network.mem_cluster]
    constructor
    · rintro ⟨u, hu, hux⟩
      rw [Finset.mem_singleton.1 hu] at hux
      exact hux
    · intro h
      exact ⟨ra, Finset.mem_singleton_self ra, h⟩
  have hraC : ra ∈ C := (hmemC ra).2 ((G₁.conn (fun _ => true)).refl' ra)
  have hrbC : rb ∈ C := (hmemC rb).2 hconn
  have hCsub : ∀ e, ¬Disjoint (G₁.members e) C → G₁.members e ⊆ C := fun e h => by
    rw [hC] at h ⊢
    exact G₁.members_subset_cluster (ω := fun _ => true) rfl h
  obtain ⟨G', hG'⟩ : ∃ G' : Network {v // v ∈ C} F,
      ∀ e (x : {v // v ∈ C}), x ∈ G'.members e ↔ (x : V) ∈ G₁.members e :=
    ⟨⟨fun e => (G₁.members e).subtype (· ∈ C)⟩, fun e x => Finset.mem_subtype⟩
  refine ⟨C, G', hraC, hrbC, ?_, ?_, fun τ =>
    pin_conn_restrict_iff G₁ C hCsub G' hG' τ hraC hrbC⟩
  · intro e
    refine (Finset.card_le_card_of_injOn Subtype.val (fun x hx => (hG' e x).1 hx) ?_).trans
      (hG₁ e)
    exact fun x _ y _ h => Subtype.ext h
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : G₁.conn (fun _ => true) x y :=
      (G₁.conn (fun _ => true)).trans' ((G₁.conn (fun _ => true)).symm' ((hmemC x).1 hx))
        ((hmemC y).1 hy)
    exact (pin_conn_restrict_iff G₁ C hCsub G' hG' _ hx hy).2 hxy

/-- Given a finite bond network `G` with bias `p`, terminals `a, b`, and a subset `S`
of fair edges (`∀ e ∈ S, p e = 1 / 2`) whose total connection influence is strictly positive,
averaging over the unselected edges `Sᶜ`, contracting open pinned edges, deleting closed pinned
edges, and restricting to the connected component of `a` produces a finite connected bond network
`G'` on `E' = S` (with `Fintype.card E' = #S`) and fair bias `fun _ => 1 / 2` whose total
connection influence is at least `∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e`. -/
theorem exists_connected_fair_bondNetwork_of_pinning
    {V E : Type} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) (hG : G.IsBond) (p : E → ℝ) (hp : IsBias p)
    (a b : V) (S : Finset E) (hS : ∀ e ∈ S, p e = 1 / 2)
    (hpos : 0 < ∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (_ : Fintype E') (_ : DecidableEq E')
      (G' : Network V' E') (a' b' : V'),
      G'.IsBond ∧ (∀ u v : V', G'.conn (fun _ => true) u v) ∧
      Fintype.card E' = #S ∧
      ∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
        ∑ e' : E', influence (fun _ => 1 / 2) ({ω | G'.conn ω a' b'}.indicator 1) e' := by
  have : DecidableEq V := Classical.decEq V
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ
    (fun x : E → Bool => ∑ e ∈ S,
      influence (Sᶜ.piecewise (fun j => bitInd (x j)) p) ({ω | G.conn ω a b}.indicator 1) e)
    Finset.univ_nonempty
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : E → ℝ,
      p₀ = Sᶜ.piecewise (fun j => bitInd (x₀ j)) p := ⟨_, rfl⟩
  have havg : ∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
      ∑ e ∈ S, influence p₀ ({ω | G.conn ω a b}.indicator 1) e := by
    have hmax : ∀ x : E → Bool,
        ∑ e ∈ S, influence (Sᶜ.piecewise (fun j => bitInd (x j)) p)
            ({ω | G.conn ω a b}.indicator 1) e ≤
          ∑ e ∈ S, influence p₀ ({ω | G.conn ω a b}.indicator 1) e := fun x => by
      rw [hp₀]
      exact hx₀ x (Finset.mem_univ x)
    rw [pin_sum_influence_eq_bernExp p S]
    exact (bernExp_mono hp hmax).trans_eq (bernExp_const p _)
  have hin : ∀ i ∈ S, p₀ i = 1 / 2 := fun i hi => by
    have hi' : i ∉ Sᶜ := fun h => Finset.mem_compl.1 h hi
    rw [hp₀, Finset.piecewise_eq_of_notMem _ _ _ hi', hS i hi]
  have hout : ∀ i ∉ S, p₀ i = 0 ∨ p₀ i = 1 := fun i hi => by
    have hi' : i ∈ Sᶜ := Finset.mem_compl.2 hi
    rw [hp₀, Finset.piecewise_eq_of_mem _ _ _ hi']
    cases x₀ i
    · exact .inl rfl
    · exact .inr rfl
  have hp0 : ∀ e, p₀ e = 0 ∨ p₀ e = 1 / 2 ∨ p₀ e = 1 := fun e => by
    by_cases he : e ∈ S
    · exact .inr (.inl (hin e he))
    · exact (hout e he).imp_right .inr
  have hR : randomEdges p₀ = S := by
    ext i
    rw [mem_randomEdges]
    by_cases hi : i ∈ S
    · rw [hin i hi]
      exact ⟨fun _ => hi, fun _ => ⟨by norm_num, by norm_num⟩⟩
    · rcases hout i hi with h | h <;> rw [h]
      · exact ⟨fun H => (H.1 rfl).elim, fun H => (hi H).elim⟩
      · exact ⟨fun H => (H.2 rfl).elim, fun H => (hi H).elim⟩
  have hsumS : ∑ e ∈ randomEdges p₀, influence p₀ ({ω | G.conn ω a b}.indicator 1) e =
      ∑ e ∈ S, influence p₀ ({ω | G.conn ω a b}.indicator 1) e := by
    rw [hR]
  have h1 := G.sum_influence_conn_eq_contract hp0 (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (by norm_num : (1 / 2 : ℝ) ≠ 1) a b
  have hkey := havg.trans (le_of_eq (hsumS.symm.trans h1))
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : Network V ↥(randomEdges p₀),
      G₁ = G.contract (sureConfig p₀) (randomEdges p₀) := ⟨_, rfl⟩
  obtain ⟨ra, hra⟩ : ∃ ra : V, ra = G.clusterRep (sureConfig p₀) a := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ rb : V, rb = G.clusterRep (sureConfig p₀) b := ⟨_, rfl⟩
  rw [← hG₁, ← hra, ← hrb] at hkey
  have hbond₁ : G₁.IsBond := by
    intro e
    rw [hG₁, Network.contract_members]
    exact (Finset.card_image_le).trans (hG e)
  have hconn : G₁.conn (fun _ => true) ra rb := by
    by_contra hno
    have hind : ({τ | G₁.conn τ ra rb} : Set (↥(randomEdges p₀) → Bool)).indicator
        (1 : (↥(randomEdges p₀) → Bool) → ℝ) = fun _ => 0 := by
      funext τ
      by_cases h : G₁.conn τ ra rb
      · have hle : τ ≤ fun _ => true := fun e => Bool.le_true (τ e)
        exact absurd (G₁.conn_mono hle h) hno
      · exact Set.indicator_of_notMem h _
    have hzero : ∑ e : ↥(randomEdges p₀), influence (fun _ => 1 / 2)
        ({τ | G₁.conn τ ra rb}.indicator 1) e = 0 := by
      rw [hind]
      simp only [influence_eq_sub, bernExp_const, sub_self, Finset.sum_const_zero]
    exact absurd (hkey.trans_eq hzero) (not_le.2 hpos)
  obtain ⟨C, G', hraC, hrbC, hbond', hconn', hiff⟩ := pin_trim G₁ hbond₁ hconn
  refine ⟨{v // v ∈ C}, ↥(randomEdges p₀), inferInstance, inferInstance, inferInstance,
    inferInstance, G', ⟨ra, hraC⟩, ⟨rb, hrbC⟩, hbond', hconn', ?_, ?_⟩
  · rw [Fintype.card_coe, hR]
  · have hset : {ω : ↥(randomEdges p₀) → Bool | G'.conn ω ⟨ra, hraC⟩ ⟨rb, hrbC⟩} =
        {τ | G₁.conn τ ra rb} := Set.ext fun τ => hiff τ
    rw [hset]
    exact hkey

/-- **Bond influence lower bound**: for every integer `m ≥ 1`, there exist a finite connected
bond network `G` on at most `m` edges, fair bias `p = fun _ => 1 / 2`, and terminals `a, b`
whose total connection influence is at least `10⁻⁸ * m ^ (851 / 2500)`. -/
private theorem exists_bondNetwork_sum_influence_ge_aux (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E) (a b : V),
      G.IsBond ∧ (∀ u v : V, G.conn (fun _ => true) u v) ∧
      Fintype.card E ≤ m ∧
      (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) ≤
        ∑ e : E, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e := by
  -- Fixed symmetric three-outlet law `(a_*, b_*)` in `FixedBox` and starter parameters `(p, x)`.
  obtain ⟨a, b, hab, hfix⟩ := exists_fixedPoint
  obtain ⟨p, x, hp0, hp1, hx0, hx1, hB, hY⟩ := exists_starter_params hab
  have hp0' : 0 ≤ p := by linarith
  have hlaw : splitStarterNet.termLaw splitStarterOut (splitStarterBias p x) =
      symThreeLaw a b := by
    rw [termLaw_splitStarterNet, termLaw_starterNet_eq hB hY]
  have hbiasS : IsBias (splitStarterBias p x) := isBias_splitStarterBias hp0' hp1 hx0 hx1
  -- Choose the largest `N = 1 + 9 * k ≤ m`, so `m < 10 * N`.
  let k : ℕ := (m - 1) / 9
  let N : ℕ := 1 + 9 * k
  have hN_le : N ≤ m := by dsimp only [N, k]; omega
  have hm_lt : m < 10 * N := by dsimp only [N, k]; omega
  have hN_pos : 0 < N := by dsimp only [N]; omega
  -- Build the greedy `RecTree` with `N` leaves.
  let h₀ : Fin 4 → ℝ := ![0, 0, 1, 1]
  obtain ⟨T, hTN, hcone, hleaf⟩ := exists_recTree_leaf_bound hab k
  -- For each leaf `ℓ`, choose a fair spoke bond `e_ℓ` achieving the §4 lower bound.
  have hchoose : ∀ ℓ : T.Leaf, ∃ j : Fin 3,
      let e := splitFairEdge j
      (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          (hNorm (leafTest a b T h₀ ℓ) / (9 / 2 : ℝ)) ≤
        ∑ u : Fin 4, leafTest a b T h₀ ℓ u *
          (splitStarterNet.termLaw splitStarterOut
              (Function.update (splitStarterBias p x) e 1) (threeStateToSetoid u.succ) -
           splitStarterNet.termLaw splitStarterOut
              (Function.update (splitStarterBias p x) e 0) (threeStateToSetoid u.succ)) :=
    fun ℓ => exists_fair_spoke_deriv_ge hp0' hp1 hx0 hx1 (hcone ℓ)
  choose jLeaf hjLeaf using hchoose
  -- Construct the composed bond network `G_T` and test connection of outlets `0` and `1`.
  let GT := T.toNetwork splitStarterNet splitStarterOut
  let pT := T.treeBias (splitStarterBias p x)
  let t0 := T.outVert splitStarterOut 0
  let t1 := T.outVert splitStarterOut 1
  -- Set of `N` selected fair edges `(ℓ, splitFairEdge (jLeaf ℓ))`.
  let sel : T.Leaf ↪ T.Edge SplitStarterE :=
    ⟨fun ℓ => (ℓ, splitFairEdge (jLeaf ℓ)), fun _ _ h => (Prod.mk.inj h).1⟩
  let S : Finset (T.Edge SplitStarterE) := univ.map sel
  have hScard : #S = N := by
    rw [card_map, card_univ, RecTree.card_leaf, hTN]
  have hSfair : ∀ e ∈ S, pT e = 1 / 2 := by
    intro e he
    obtain ⟨ℓ, -, rfl⟩ := mem_map.1 he
    rfl
  -- Identify `{ω | GT.conn ω t0 t1}.indicator 1` with the exterior test `h₀` on `termPartition`.
  classical
  let fOut : Setoid (Fin 3) → ℝ := fun π => if π 0 1 then 1 else 0
  have hfOut_eq : ∀ ω : T.Edge SplitStarterE → Bool,
      ({ω | GT.conn ω t0 t1} : Set _).indicator 1 ω =
        fOut (GT.termPartition (T.outVert splitStarterOut) ω) := by
    intro ω
    simp [Set.indicator_apply, fOut, Network.termPartition, GT, t0, t1]
  have h0_eq : ∀ u : Fin 4,
      fOut (threeStateToSetoid u.succ) - fOut ⊥ = h₀ u := by
    intro u
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp [fOut, h₀, threeStateToSetoid, Setoid.block, alone]
  -- Lower bound each selected edge's influence via `influence_toNetwork_leaf`.
  have hinfl_leaf : ∀ ℓ : T.Leaf,
      (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
        ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ)) ≤
        influence pT ({ω | GT.conn ω t0 t1}.indicator 1) (sel ℓ) := by
    intro ℓ
    have hcongr : influence pT ({ω | GT.conn ω t0 t1}.indicator 1) (sel ℓ) =
        influence pT (fun ω => fOut (GT.termPartition (T.outVert splitStarterOut) ω)) (sel ℓ) :=
      congrArg (influence pT · (sel ℓ)) (funext hfOut_eq)
    rw [hcongr]
    have hinf := influence_toNetwork_leaf (hfix 4) (hfix 0) splitStarterNet
      splitStarterOut_injective hlaw T fOut ℓ (splitFairEdge (jLeaf ℓ))
    have hvec : (fun u : Fin 4 => fOut (threeStateToSetoid u.succ) - fOut ⊥) = h₀ :=
      funext h0_eq
    rw [hvec] at hinf
    have hterm_eq : ∀ v : Fin 4,
        influence (splitStarterBias p x)
          (fun η => if splitStarterNet.termPartition splitStarterOut η =
              threeStateToSetoid v.succ then 1 else 0) (splitFairEdge (jLeaf ℓ)) =
        splitStarterNet.termLaw splitStarterOut
            (Function.update (splitStarterBias p x) (splitFairEdge (jLeaf ℓ)) 1)
            (threeStateToSetoid v.succ) -
          splitStarterNet.termLaw splitStarterOut
            (Function.update (splitStarterBias p x) (splitFairEdge (jLeaf ℓ)) 0)
            (threeStateToSetoid v.succ) := fun v => by
      have hind : (fun η => if splitStarterNet.termPartition splitStarterOut η =
          threeStateToSetoid v.succ then (1 : ℝ) else 0) =
          ({η | splitStarterNet.termPartition splitStarterOut η =
            threeStateToSetoid v.succ} : Set _).indicator 1 := by
        funext η; simp [Set.indicator_apply]
      rw [hind, Network.termLaw_apply, Network.termLaw_apply, bernProb_def, bernProb_def]
      have h1 := bernExp_update_bias_eq (splitStarterBias p x)
        (({η | splitStarterNet.termPartition splitStarterOut η =
          threeStateToSetoid v.succ} : Set _).indicator 1) (splitFairEdge (jLeaf ℓ)) 1
      have h0 := bernExp_update_bias_eq (splitStarterBias p x)
        (({η | splitStarterNet.termPartition splitStarterOut η =
          threeStateToSetoid v.succ} : Set _).indicator 1) (splitFairEdge (jLeaf ℓ)) 0
      linarith
    simp_rw [hterm_eq] at hinf
    have hstep1 := hjLeaf ℓ
    have hstep2 : (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ)) ≤
        (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          (hNorm (leafTest a b T h₀ ℓ) / (9 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hleaf ℓ) (by norm_num)) (by positivity)
    exact hstep2.trans (hstep1.trans hinf.symm.le)
  -- Sum over all `N` selected leaves and relate `N ^ (851 / 2500)` to `m ^ (851 / 2500)`.
  have hsum_ge : (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) ≤
      ∑ e ∈ S, influence pT ({ω | GT.conn ω t0 t1}.indicator 1) e := by
    have hSsum : (N : ℝ) * ((1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ))) ≤
        ∑ e ∈ S, influence pT ({ω | GT.conn ω t0 t1}.indicator 1) e := by
      rw [sum_map]
      calc (N : ℝ) * _
          = ∑ _ℓ : T.Leaf, ((1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
              ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ))) := by
            rw [sum_const, card_univ, RecTree.card_leaf, hTN, nsmul_eq_mul]
        _ ≤ ∑ ℓ : T.Leaf, influence pT ({ω | GT.conn ω t0 t1}.indicator 1) (sel ℓ) :=
            sum_le_sum fun ℓ _ => hinfl_leaf ℓ
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) = (N : ℝ) ^ (851 / 2500 : ℝ) := by
      have hNp : (0 : ℝ) < (N : ℝ) := by positivity
      rw [mul_comm, ← Real.rpow_add_one hNp.ne']
      congr 1; norm_num
    have hm_le : (m : ℝ) ^ (851 / 2500 : ℝ) ≤ 4 * (N : ℝ) ^ (851 / 2500 : ℝ) := by
      have hm10 : (m : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hm_lt.le
      calc (m : ℝ) ^ (851 / 2500 : ℝ)
          ≤ (10 * (N : ℝ)) ^ (851 / 2500 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm10 (by norm_num)
        _ = (10 : ℝ) ^ (851 / 2500 : ℝ) * (N : ℝ) ^ (851 / 2500 : ℝ) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ 4 * (N : ℝ) ^ (851 / 2500 : ℝ) :=
            mul_le_mul_of_nonneg_right ten_rpow_le_four (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hconst : (10 : ℝ) ^ (-8 : ℤ) * 4 ≤
        (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          ((2 / 100 : ℝ) / (9 / 2 : ℝ)) := by norm_num
    have hcomb : (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) ≤
        (N : ℝ) * ((1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
          ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ))) := by
      have hrearr : (N : ℝ) * ((1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
            ((2 / 100 : ℝ) * (N : ℝ) ^ (-(1649 / 2500 : ℝ)) / (9 / 2 : ℝ))) =
          ((1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) *
            ((2 / 100 : ℝ) / (9 / 2 : ℝ))) * (N : ℝ) ^ (851 / 2500 : ℝ) := by
        rw [← hNpow]; ring
      rw [hrearr]
      calc (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ)
          ≤ (10 : ℝ) ^ (-8 : ℤ) * (4 * (N : ℝ) ^ (851 / 2500 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = ((10 : ℝ) ^ (-8 : ℤ) * 4) * (N : ℝ) ^ (851 / 2500 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact hcomb.trans hSsum
  have hpos : 0 < ∑ e ∈ S, influence pT ({ω | GT.conn ω t0 t1}.indicator 1) e := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlt : 0 < (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) := by positivity
    exact hlt.trans_le hsum_ge
  -- Pin unselected edges, contract open pins, delete closed pins, restrict to component of `t0`.
  obtain ⟨V', E', hFV', hDV', hFE', hDE', G', a', b', hBond', hConn', hCard', hInfl'⟩ :=
    exists_connected_fair_bondNetwork_of_pinning GT (RecTree.isBond_toNetwork isBond_splitStarterNet
      splitStarterOut T) pT (RecTree.isBias_treeBias hbiasS T) t0 t1 S hSfair hpos
  exact ⟨V', E', hFV', hDV', hFE', hDE', G', a', b', hBond', hConn',
    hCard'.trans_le (hScard.trans_le hN_le), hsum_ge.trans hInfl'⟩

/-- Connected fair bond networks with at most `m` edges and total influence at least
`10⁻⁸ m^(851/2500)`, with both index types presented as finite ordinals. -/
theorem exists_bondNetwork_sum_influence_ge (m : ℕ) (hm : 1 ≤ m) :
    ∃ (k j : ℕ) (G : Network (Fin k) (Fin j)) (a b : Fin k), G.IsBond ∧ j ≤ m ∧
      (∀ x y, G.conn (fun _ => true) x y) ∧
      (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) ≤
        ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e := by
  obtain ⟨V, E, _, _, _, _, G, a, b, hG, hconn, hcard, hinf⟩ :=
    exists_bondNetwork_sum_influence_ge_aux m hm
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let H := (G.map v).comp e.symm
  have hc (ω : Fin (Fintype.card E) → Bool) (x y : V) :
      H.conn ω (v x) (v y) ↔ G.conn (ω ∘ e) x y := by
    have h := (G.map v).conn_comp e.symm (ω ∘ e)
    rw [show (ω ∘ e) ∘ e.symm = ω from funext fun i => by simp, Network.conn_map] at h
    change ((G.map v).comp e.symm).conn ω (v x) (v y) ↔ _
    rw [h, Setoid.map_equiv_eq_comap_symm, Setoid.comap_rel]
    simp only [Equiv.symm_apply_apply]
  refine ⟨_, _, H, v a, v b, Network.isBond_comp (Network.isBond_map hG v) e.symm,
    hcard, ?_, hinf.trans_eq ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := v.surjective x
    obtain ⟨y, rfl⟩ := v.surjective y
    exact (hc _ x y).2 (hconn x y)
  · let A : (E → Bool) → ℝ := {ω | G.conn ω a b}.indicator 1
    have hA : ({ω | H.conn ω (v a) (v b)}.indicator 1 : _ → ℝ) = fun ω => A (ω ∘ e) := by
      funext ω
      simp only [hc, A]
      rfl
    rw [hA, ← Equiv.sum_comp e.symm]
    exact sum_congr rfl fun i _ => (influence_comp_equiv e.symm (fun _ => 1 / 2) A i).symm

end Percolation.Influence.LowerBound

namespace Percolation

/-- The ten-copy construction gives the lower bound for all budgets. -/
theorem bondInfluenceLowerBound : BondInfluenceLowerBound :=
  Influence.LowerBound.exists_bondNetwork_sum_influence_ge

/-- Every power-law upper bound for fair bond influences has exponent at least `851 / 2500`. -/
theorem FairInfluenceBound.le_exponent {C γ : ℝ}
    (h : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) : (851 / 2500 : ℝ) ≤ γ := by
  by_contra! hlt
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (851 / 2500 - γ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hm1⟩ :=
    ((ht.eventually_gt_atTop (10 ^ 8 * C)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨k, j, G, a, b, hG, hj, -, hge⟩ := bondInfluenceLowerBound m hm1
  have hR : randomEdges (fun _ : Fin j => (1 / 2 : ℝ)) = univ := by
    ext e; simp [mem_randomEdges]
  have hu := h k j G (fun _ => 1 / 2) hG (fun _ => .inr (.inl rfl)) a b m hm1
    (by rw [hR, card_univ, Fintype.card_fin]; exact hj)
  rw [hR] at hu
  have hp : (0 : ℝ) < m := by exact_mod_cast hm1
  have hk := hge.trans hu
  rw [show (851 / 2500 : ℝ) = (851 / 2500 - γ) + γ by ring, Real.rpow_add hp, ← mul_assoc] at hk
  have hle := le_of_mul_le_mul_right hk (Real.rpow_pos_of_pos hp γ)
  rw [zpow_neg, zpow_ofNat, inv_mul_le_iff₀ (by positivity)] at hle
  exact hm.not_ge hle

end Percolation
