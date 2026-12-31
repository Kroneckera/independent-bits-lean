/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.BiasPaths
public import Percolation.Tools.Topology.CompactComponents
public import Percolation.Undecidability.Defs

/-!
# Coordinate faces of the law spaces

Outline: `GUIDE.md` §10.9. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.4. Source: the results `paths` and `components` on coordinate faces of the sets of
terminal-partition laws.

Let `Z` be a set of partitions of the terminals. The **coordinate face** of a set of laws is the
set of its laws that vanish on `Z`.

* A set of laws is **bias-stable** (`IsBiasStable`) if each of its laws is the law of a network
  whose laws at all biases belong to the set. The laws of networks with hyperedges of at most `k`
  members (`rankLaws`), of hyperedge networks (`hyperLaws`) and of bond networks without edges
  between hidden vertices (`hubLaws`) are bias-stable.
* **Paths** (`IsBiasStable.exists_joinedIn_pointMass`): inside its coordinate face, every law of
  a bias-stable set is joined by a path to a point mass `Pi.single π 1` with `π ∉ Z`. The
  probability of an event is affine in the bias of one coordinate
  (`BernoulliCube.bernExp_update_bias_eq_endpoints`), so moving one bias at a time to the endpoint
  `0` or `1` where the probability of the event does not increase, along a segment, keeps the
  probability below its initial value (`BernoulliCube.exists_joinedIn_ite`). At the end every bias
  is `0` or `1`, and the law is a point mass (`Percolation.Network.termLaw_ite`).
* **Components** (`IsBiasStable.exists_pointMass_mem_connectedComponentIn`): inside the coordinate
  face of the closure, every law lies in the connected component of such a point mass. Otherwise
  open sets `U ∋ μ` and `V` separate the compact face, `V` containing all its point masses
  (`IsCompact.exists_isOpen_of_disjoint_connectedComponentIn`); laws of the closure on which `Z`
  has a small probability lie in `U ∪ V` (`IsCompact.exists_gt_forall_lt_imp_mem`); and a path of
  laws of networks, from a law near `μ` in `U` to a point mass in `V`, on which `Z` keeps a small
  probability, would be a connected set meeting both.

This is shorter than the source, which bounds the probability of `Z` along the path by
`√ε` with a martingale and passes to Hausdorff limits of the paths.
-/

@[expose] public section

open BernoulliCube Function Set PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*}

/-! ### Paths of one network -/

/-- **Paths of one network.** If a set `Z` of partitions has probability at most `ε` under the
law of a network, this law is joined to a point mass by a path of laws of the same network under
which `Z` has probability at most `ε`. -/
theorem Network.exists_joinedIn_termLaw [Finite T] {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) (t : T → V) (Z : Set (Setoid T)) {p : E → ℝ} (hp : IsBias p) {ε : ℝ}
    (hε : lawProb (G.termLaw t p) Z ≤ ε) :
    ∃ ω : E → Bool, JoinedIn (G.termLaw t '' {q | IsBias q ∧ lawProb (G.termLaw t q) Z ≤ ε})
      (G.termLaw t p) (Pi.single (G.termPartition t ω) 1) := by
  simp only [lawProb_termLaw, bernProb_def] at hε ⊢
  obtain ⟨ω, hω⟩ := exists_joinedIn_ite hp hε
  refine ⟨ω, ?_⟩
  rw [← G.termLaw_ite t ω]
  exact hω.map (G.continuous_termLaw t).continuousOn

/-! ### Bias-stable sets of laws -/

/-- A set of laws is **bias-stable** if each of its laws is the law of a network on `T ⊕ Fin h`
whose laws at all biases belong to the set: the set is a union of images of cubes of biases. -/
def IsBiasStable (S : Set (Setoid T → ℝ)) : Prop :=
  ∀ μ ∈ S, ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    IsBias p ∧ μ = G.termLaw Sum.inl p ∧ ∀ q, IsBias q → G.termLaw Sum.inl q ∈ S

/-- Unfolding of `IsBiasStable`. -/
theorem isBiasStable_iff {S : Set (Setoid T → ℝ)} :
    IsBiasStable S ↔ ∀ μ ∈ S, ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      IsBias p ∧ μ = G.termLaw Sum.inl p ∧ ∀ q, IsBias q → G.termLaw Sum.inl q ∈ S :=
  Iff.rfl

/-- The laws of networks with hyperedges of at most `k` members are bias-stable. -/
theorem isBiasStable_rankLaws (T : Type*) (k : ℕ) : IsBiasStable (rankLaws T k) :=
  fun _ ⟨h, m, G, p, hG, hp, hμ⟩ => ⟨h, m, G, p, hp, hμ, fun q hq => ⟨h, m, G, q, hG, hq, rfl⟩⟩

/-- The laws of hyperedge networks are bias-stable. -/
theorem isBiasStable_hyperLaws (T : Type*) : IsBiasStable (hyperLaws T) :=
  fun _ ⟨h, m, G, p, hp, hμ⟩ => ⟨h, m, G, p, hp, hμ, fun q hq => ⟨h, m, G, q, hq, rfl⟩⟩

/-- The laws of bond networks without edges between hidden vertices are bias-stable. -/
theorem isBiasStable_hubLaws (T : Type*) : IsBiasStable (hubLaws T) :=
  fun _ ⟨h, m, G, p, hG, hhub, hp, hμ⟩ =>
    ⟨h, m, G, p, hp, hμ, fun q hq => ⟨h, m, G, q, hG, hhub, hq, rfl⟩⟩

namespace IsBiasStable

variable {S : Set (Setoid T → ℝ)}

/-- The laws of a bias-stable set are nonnegative. -/
theorem nonneg (hS : IsBiasStable S) {μ : Setoid T → ℝ} (hμ : μ ∈ S) (π : Setoid T) :
    0 ≤ μ π := by
  obtain ⟨_, _, G, p, hp, rfl, -⟩ := hS μ hμ
  exact G.termLaw_nonneg Sum.inl hp π

/-- The laws of the closure of a bias-stable set are nonnegative. -/
theorem nonneg_of_mem_closure (hS : IsBiasStable S) {μ : Setoid T → ℝ} (hμ : μ ∈ closure S)
    (π : Setoid T) : 0 ≤ μ π :=
  closure_minimal (fun _ hν => hS.nonneg hν π) (isClosed_le continuous_const (continuous_apply π))
    hμ

/-- The laws of a bias-stable set are laws of hyperedge networks. -/
theorem subset_hyperLaws (hS : IsBiasStable S) : S ⊆ hyperLaws T := fun μ hμ =>
  let ⟨h, m, G, p, hp, hμ, _⟩ := hS μ hμ
  ⟨h, m, G, p, hp, hμ⟩

variable [Finite T]

/-- **Paths of small probability.** If a set `Z` of partitions has probability at most `ε` under
a law of a bias-stable set `S`, this law is joined to a point mass by a path of laws of `S` under
which `Z` has probability at most `ε`. -/
theorem exists_joinedIn (hS : IsBiasStable S) {Z : Set (Setoid T)} {μ : Setoid T → ℝ}
    (hμ : μ ∈ S) {ε : ℝ} (hε : lawProb μ Z ≤ ε) :
    ∃ π, JoinedIn {ν | ν ∈ S ∧ lawProb ν Z ≤ ε} μ (Pi.single π 1) := by
  obtain ⟨_, _, G, p, hp, rfl, hG⟩ := hS μ hμ
  obtain ⟨ω, hω⟩ := G.exists_joinedIn_termLaw Sum.inl Z hp hε
  exact ⟨_, hω.mono (image_subset_iff.2 fun q hq => ⟨hG q hq.1, hq.2⟩)⟩

/-- **Coordinate faces are joined to point masses.** Inside its coordinate face (the laws that
vanish on a set `Z` of partitions), every law of a bias-stable set is joined by a path to a point
mass at a partition outside `Z`. -/
theorem exists_joinedIn_pointMass (hS : IsBiasStable S) {Z : Set (Setoid T)}
    {μ : Setoid T → ℝ} (hμ : μ ∈ S) (hZ : ∀ π ∈ Z, μ π = 0) :
    ∃ π ∉ Z, JoinedIn {ν | ν ∈ S ∧ ∀ σ ∈ Z, ν σ = 0} μ (Pi.single π 1) := by
  have key : ∀ ν ∈ S, lawProb ν Z ≤ 0 ↔ ∀ σ ∈ Z, ν σ = 0 := fun ν hν => by
    rw [← lawProb_eq_zero_iff (hS.nonneg hν), le_antisymm_iff,
      and_iff_left (lawProb_nonneg (hS.nonneg hν) Z)]
  obtain ⟨π, hπ⟩ := hS.exists_joinedIn hμ ((key μ hμ).2 hZ)
  have hπ' : JoinedIn {ν | ν ∈ S ∧ ∀ σ ∈ Z, ν σ = 0} μ (Pi.single π 1) :=
    hπ.mono fun ν hν => ⟨hν.1, (key ν hν.1).1 hν.2⟩
  refine ⟨π, fun hπZ => ?_, hπ'⟩
  simpa using hπ'.mem.2.2 π hπZ

/-- **Coordinate faces of the closure.** Inside the coordinate face of the closure of a
bias-stable set (the laws of the closure that vanish on a set `Z` of partitions), every law lies
in the connected component of a point mass at a partition outside `Z`. -/
theorem exists_pointMass_mem_connectedComponentIn (hS : IsBiasStable S) {Z : Set (Setoid T)}
    {μ : Setoid T → ℝ} (hμ : μ ∈ closure S) (hZ : ∀ π ∈ Z, μ π = 0) :
    ∃ π ∉ Z, Pi.single π 1 ∈
      connectedComponentIn {ν | ν ∈ closure S ∧ ∀ σ ∈ Z, ν σ = 0} μ := by
  set F := {ν | ν ∈ closure S ∧ ∀ σ ∈ Z, ν σ = 0} with hF
  have hK := isCompact_closure_of_subset_hyperLaws hS.subset_hyperLaws
  have hFc : IsCompact F := by
    refine hK.of_isClosed_subset (isClosed_closure.inter
      (?_ : IsClosed {ν : Setoid T → ℝ | ∀ σ ∈ Z, ν σ = 0})) fun ν hν => hν.1
    simp only [ofPred_forall]
    exact isClosed_biInter fun σ _ => isClosed_eq (continuous_apply σ) continuous_const
  have hzero : ∀ ν ∈ closure S, lawProb ν Z ≤ 0 → ν ∈ F := fun ν hν h0 =>
    ⟨hν, (lawProb_eq_zero_iff (hS.nonneg_of_mem_closure hν)).1
      (le_antisymm h0 (lawProb_nonneg (hS.nonneg_of_mem_closure hν) Z))⟩
  by_contra hcon
  push Not at hcon
  -- separate `μ` from the point masses of the face
  set D := {ν | ν ∈ F ∧ ∃ π ∉ Z, ν = Pi.single π 1}
  have hD : D.Finite := (finite_range fun π : Setoid T => (Pi.single π 1 : Setoid T → ℝ)).subset
    fun ν ⟨_, π, _, h⟩ => ⟨π, h.symm⟩
  have hdisj : Disjoint D (connectedComponentIn F μ) :=
    disjoint_left.2 fun ν ⟨_, π, hπ, h⟩ hC => hcon π hπ (h ▸ hC)
  obtain ⟨U, V, hU, hV, hUV, hFUV, hμU, hDV⟩ :=
    hFc.exists_isOpen_of_disjoint_connectedComponentIn ⟨hμ, hZ⟩ hD (fun ν hν => hν.1) hdisj
  -- laws of the closure under which `Z` has a small probability lie in `U ∪ V`
  obtain ⟨ε, hε, hεW⟩ := hK.exists_gt_forall_lt_imp_mem (hU.union hV)
    (continuous_lawProb Z).continuousOn fun ν hν h0 => hFUV (hzero ν hν h0)
  -- a law of `S` near `μ`
  have hμ0 : lawProb μ Z = 0 := (lawProb_eq_zero_iff (hS.nonneg_of_mem_closure hμ)).2 hZ
  obtain ⟨ν, ⟨hνU, hνε⟩, hνS⟩ := mem_closure_iff.1 hμ _
    (hU.inter (isOpen_lt (continuous_lawProb Z) continuous_const))
    ⟨hμU, show lawProb μ Z < min ε (1 / 2) by rw [hμ0]; positivity⟩
  have hνε' : lawProb ν Z < min ε (1 / 2) := hνε
  -- a path of laws of `S` from `ν` to a point mass in `V`
  obtain ⟨π, hpath⟩ := hS.exists_joinedIn hνS le_rfl
  have hπ := hpath.mem.2
  have hπZ : π ∉ Z := fun hπZ => by
    have h1 := hπ.2
    rw [lawProb_single, indicator_of_mem hπZ, Pi.one_apply] at h1
    linarith [min_le_right ε (1 / 2)]
  have hδV : Pi.single π 1 ∈ V := hDV ⟨⟨subset_closure hπ.1, fun σ hσ =>
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hσ hπZ) 1⟩, π, hπZ, rfl⟩
  obtain ⟨γ, hγ⟩ := hpath
  have hsub : range γ ⊆ U ∪ V := by
    rintro _ ⟨s, rfl⟩
    exact hεW _ (subset_closure (hγ s).1) ((hγ s).2.trans_lt (hνε'.trans_le (min_le_left _ _)))
  rcases (isConnected_range γ.continuous).isPreconnected.subset_or_subset hU hV hUV hsub with
    h | h
  · exact disjoint_left.1 hUV (h ⟨1, γ.target⟩) hδV
  · exact disjoint_left.1 hUV hνU (h ⟨0, γ.source⟩)

end IsBiasStable

end Percolation
