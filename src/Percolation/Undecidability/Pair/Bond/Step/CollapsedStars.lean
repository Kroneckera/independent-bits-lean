/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Chart
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Marginals
public import Percolation.Undecidability.Pair.Bond.Stars.TwoStars
public import Percolation.Law.AttachLeaves

/-!
# Decomposing the collapsed family into independent stars

The old labels and centres remain after suppressing the two internal vertices of each arm.
The laws below retain any specified set of centres. See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

/-- Placing a star amounts to drawing its bonds between the images of the endpoints. -/
theorem lawMap_starCenterLaw_eq_termLaw {I V : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] (f : Option I → V) (t : I → ℝ) :
    lawMap f (starCenterLaw t) =
      (Network.ofBonds fun i : I => s(f (some i), f none)).termLaw id t := by
  let N := Network.ofBonds fun i : I => s((none : Option I), some i)
  have hm : N.map f = Network.ofBonds fun i : I => s(f (some i), f none) := by
    refine Network.ext (funext fun i => ?_)
    rw [Network.members_map]
    simp only [N, Network.ofBonds, Sym2.toFinset_mk_eq, Finset.image_insert,
      Finset.image_singleton, Finset.pair_comm]
  rw [← hm, ← termLaw_starNetwork_eq_starCenterLaw, Network.termLaw_eq_pushMass,
    Network.termLaw_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass]
  congr 1
  funext ω
  simp only [Function.comp_apply, Network.termPartition, Network.conn_map, Setoid.comap_id, N]

/-- Extending the arm rates by zero along an embedding adds only isolated vertices. -/
theorem lawMap_starCenterLaw_of_zero_extension {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (k : I ↪ J) (t : I → ℝ) (u : J → ℝ)
    (hk : ∀ i, u (k i) = t i) (hu : ∀ j, j ∉ Set.range k → u j = 0) :
    lawMap (Option.map k) (starCenterLaw t) = starCenterLaw u := by
  rw [← (show u ∘ k = t from funext hk), starCenterLaw_eq_pushMass, starCenterLaw_eq_pushMass,
    lawMap_eq_pushMass, pushMass_pushMass]
  funext π
  rw [← bernProb_eq_pushMass, ← bernProb_eq_pushMass, bernProb_def, bernProb_def]
  symm
  refine bernExp_of_forall_eq_zero k hu fun ω hω => ?_
  have hset : (Finset.univ.filter fun i => ω (k i) = true).image k =
      Finset.univ.filter fun j => ω j = true := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      obtain ⟨i, rfl⟩ : j ∈ Set.range k := by_contra fun hn => by rw [hω j hn] at hj; cases hj
      exact ⟨i, hj, rfl⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.comp_apply, Setoid.map_block,
    Set.image_insert_eq, Option.map_none, ← Finset.coe_image, ← hset, Finset.image_image,
    Pi.one_apply]
  rfl

end Percolation

namespace Percolation.BondPair.StepGeom

variable (G : StepGeom)

/-- The centre and arms as labels in the kept network. -/
def place (w : G.Center) : Option (G.Arm w) ↪ G.KStruct where
  toFun := Option.elim' (.inr w) (fun i => .inl (G.armEmb w i))
  inj' := by
    rintro (_ | i) (_ | j) <;> simp [Option.elim']

/-- The two centres and all distinguished labels. -/
def pairPlace (i : Fin G.h) (j : Fin G.l) : Fin 2 ⊕ G.A ↪ G.KStruct where
  toFun := Sum.elim (fun s => .inr (![Sum.inl i, .inr j] s)) (fun x => .inl (G.embA x))
  inj' := by
    rintro (a | x) (b | y)
    · fin_cases a <;> fin_cases b <;> simp
    all_goals simp

/-- Rates on the arms with the given centre. -/
def armRate (q : G.PPath → ℝ) (w : G.Center) (i : G.Arm w) : ℝ := q ⟨w, i⟩

/-- The collapsed network with a specified set of stars. -/
noncomputable def stars (q : G.PPath → ℝ) (S : Set G.Center) : Setoid G.KStruct → ℝ :=
  (collapsedPathsNet G.endB G.endW).edgeLaw id q {a | a.1 ∈ S}

/-- The background and all stars except the listed centres. -/
noncomputable def without (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (S : Set G.Center) :=
  lawJoin μ (G.stars q Sᶜ)

/-- A single fibre of the path index is a star on the corresponding arms. -/
theorem stars_singleton (q : G.PPath → ℝ) (w : G.Center) :
    G.stars q {w} = lawMap (G.place w) (starCenterLaw (G.armRate q w)) := by
  have hf (a : G.PPath) : a.1 ∈ ({w} : Set G.Center) ↔ ∃ i : G.Arm w, Sigma.mk w i = a := by
    rcases a with ⟨v, i⟩
    constructor
    · intro h
      obtain rfl : v = w := h
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact (congrArg Sigma.fst hj).symm
  rw [stars, Network.edgeLaw_eq_comp _ _ _ (Sigma.mk w) sigma_mk_injective hf,
    lawMap_starCenterLaw_eq_termLaw]
  rfl

/-- Disjoint families of centres use disjoint sets of bonds. -/
theorem stars_union (q : G.PPath → ℝ) {S T : Set G.Center} (hd : Disjoint S T) :
    G.stars q (S ∪ T) = lawJoin (G.stars q S) (G.stars q T) :=
  Network.edgeLaw_split _ id _ (fun _ => Iff.rfl)
    (fun _ hs ht => Set.disjoint_left.mp hd hs ht) (fun v hv => (hv ⟨v, rfl⟩).elim)

/-- Add back an arbitrary family of omitted stars. -/
theorem without_join_stars (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (S : Set G.Center) :
    G.without μ q ∅ = lawJoin (G.without μ q S) (G.stars q S) := by
  rw [without, without, Set.compl_empty, ← Set.compl_union_self S,
    G.stars_union q disjoint_compl_left, lawJoin_assoc]

/-- Adding the missing star gives the full law. -/
theorem without_singleton (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (w : G.Center) :
    G.without μ q ∅ = lawJoin (G.without μ q {w})
      (lawMap (G.place w) (starCenterLaw (G.armRate q w))) := by
  rw [G.without_join_stars μ q {w}, stars_singleton]

/-- Restore the stars of a selected pair. -/
theorem without_pair (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (i : Fin G.h) (j : Fin G.l) :
    G.without μ q ∅ = lawJoin (G.without μ q {.inl i, .inr j})
      (lawJoin (lawMap (G.place (.inl i)) (starCenterLaw (G.armRate q (.inl i))))
        (lawMap (G.place (.inr j)) (starCenterLaw (G.armRate q (.inr j))))) := by
  have hd : Disjoint ({.inl i} : Set G.Center) {.inr j} := by simp
  rw [G.without_join_stars μ q {.inl i, .inr j}, ← stars_singleton, ← stars_singleton,
    ← G.stars_union q hd, Set.singleton_union]

/-- Tracing to kept labels replaces three successive bonds by one bond. -/
theorem trace_paths (μ : Setoid G.KStruct → ℝ) (r : G.PPath → Fin 3 → ℝ) :
    lawComap Sum.inl (addPrivatePaths G.endB G.endW r μ) =
      G.without μ (fun a => r a 0 * r a 1 * r a 2) ∅ := by
  rw [lawComap_inl_addPrivatePaths, without, Set.compl_empty]
  exact congrArg (lawJoin μ) (Network.edgeLaw_univ _ _ _).symm

/-- With arbitrary centres omitted the remaining network is still a bond network. -/
theorem without_mem_bondLaws {μ : Setoid G.KStruct → ℝ} (hμ : μ ∈ bondLaws G.KStruct)
    {q : G.PPath → ℝ} (hq : IsBias q) (S : Set G.Center) :
    G.without μ q S ∈ bondLaws G.KStruct :=
  lawJoin_mem_bondLaws hμ (Network.edgeLaw_mem_bondLaws _ id _
    (isBond_collapsedPathsNet G.endB G.endW) hq _)

/-- The trace on a centre and its arms separates the star from the old law. -/
theorem trace_singleton (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (w : G.Center) :
    lawComap (G.place w) (G.without μ q ∅) =
      lawJoin (lawComap (G.place w) (G.without μ q {w})) (starCenterLaw (G.armRate q w)) := by
  rw [G.without_singleton μ q w, lawJoin_comm, lawComap_lawJoin_lawMap (G.place w).injective,
    lawJoin_comm]

private theorem place_eq_pairPlace (i : Fin G.h) (j : Fin G.l) (s : Fin 2) {w : G.Center}
    (hs : ![Sum.inl i, Sum.inr j] s = w) (t : G.Arm w → ℝ) (u : G.A → ℝ)
    (hu : ∀ x, u (G.family.arm w x) = t x)
    (h0 : ∀ a, a ∉ Set.range (G.family.arm w) → u a = 0) :
    lawMap (G.place w) (starCenterLaw t) = lawMap (G.pairPlace i j)
      (lawMap (Option.elim' (.inl s) Sum.inr) (starCenterLaw u)) := by
  rw [← lawMap_starCenterLaw_of_zero_extension (G.family.arm w) t u hu h0,
    ← lawMap_comp, ← lawMap_comp]
  congr 1
  funext x
  cases x with
  | none => exact congrArg Sum.inr hs.symm
  | some x => rfl

/-- The trace on a pair adds two full stars with zero rates on the missing labels. -/
theorem trace_pair (μ : Setoid G.KStruct → ℝ) (q : G.PPath → ℝ) (i : Fin G.h) (j : Fin G.l) :
    lawComap (G.pairPlace i j) (G.without μ q ∅) =
      lawJoin (lawComap (G.pairPlace i j) (G.without μ q {.inl i, .inr j}))
        (lawJoin (lawMap (Option.elim' (.inl (0 : Fin 2)) Sum.inr)
          (starCenterLaw (extB (G.armRate q (.inl i)))))
          (lawMap (Option.elim' (.inl (1 : Fin 2)) Sum.inr)
            (starCenterLaw (extT G.C (G.armRate q (.inr j)))))) := by
  have hB := G.place_eq_pairPlace i j 0 (w := .inl i) rfl (G.armRate q (.inl i))
    (extB (G.armRate q (.inl i))) (fun _ => rfl) (by
      rintro (_ | b) hb
      · rfl
      · exact (hb ⟨b, rfl⟩).elim)
  have hT := G.place_eq_pairPlace i j 1 (w := .inr j) rfl (G.armRate q (.inr j))
    (extT G.C (G.armRate q (.inr j))) (extT_embT G.C _) (by
      rintro (_ | b) hb
      · exact (hb ⟨none, rfl⟩).elim
      · exact extT_of_notMem _ _ fun h => hb ⟨some ⟨b, h⟩, rfl⟩)
  rw [G.without_pair μ q i j, hB, hT, ← lawMap_lawJoin, lawJoin_comm,
    lawComap_lawJoin_lawMap (G.pairPlace i j).injective, lawJoin_comm]

/-- When the initial law has no centres, each omitted centre stays isolated. -/
theorem without_isolated {μ : Setoid (Fin G.n) → ℝ} (hμ : μ ∈ bondLaws (Fin G.n))
    {q : G.PPath → ℝ} (hq : IsBias q) {S : Set G.Center} {w : G.Center} (hw : w ∈ S)
    {π : Setoid G.KStruct} (hp : G.without (lawMap Sum.inl μ) q S π ≠ 0)
    (x : G.KStruct) (hx : π (.inr w) x) : x = .inr w := by
  let f := (Subtype.val : {z : G.KStruct // z ≠ .inr w} → G.KStruct)
  let g : Fin G.n → {z : G.KStruct // z ≠ .inr w} := fun i => ⟨.inl i, Sum.inl_ne_inr⟩
  have he := (collapsedPathsNet G.endB G.endW).edgeLaw_eq_lawMap id q Function.injective_id
    (f := f) Subtype.val_injective (S := {a | a.1 ∈ Sᶜ}) (by
      intro z hz a ha hza
      rcases (mem_collapsedPathsNet _ _ _ _).mp hza with h | h
      · exact hz ⟨g _, h.symm⟩
      · have hne : G.endW a ≠ .inr w := fun h' => ha ((Sum.inr.inj h').symm ▸ hw)
        exact hz ⟨⟨_, hne⟩, h.symm⟩)
  have hν := G.without_mem_bondLaws (lawMap_mem_bondLaws Sum.inl hμ) hq S
  have hnn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν)
  by_contra hne
  apply hp
  refine (lawProb_eq_zero_iff hnn (A := {σ | σ (.inr w) x})).mp ?_ π hx
  change lawProb (lawJoin (lawMap (f ∘ g) μ) (G.stars q Sᶜ)) _ = 0
  rw [stars, he, lawMap_comp, ← lawMap_lawJoin, lawProb_lawMap]
  refine (congrArg (lawProb _) (Set.eq_empty_of_forall_notMem ?_)).trans (lawProb_empty _)
  exact fun σ h => hne ((σ.map_rel_iff_eq_of_notMem_range (by simp [f])).mp h).symm

end Percolation.BondPair.StepGeom
