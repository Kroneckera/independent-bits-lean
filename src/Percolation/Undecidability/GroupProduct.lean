/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Percolation.Law.TransformClasses
public import Percolation.Undecidability.Defs

/-!
# Independent groups of terminals

Outline: `GUIDE.md` §10.4. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorems 6.3 and 6.4.

Colour the terminals by `g : T → G`. The partition `Setoid.ofFibers g σ` joins no two colours and
restricts to `σ γ` on the class of `γ`; every partition that joins no two colours is of this form
for exactly one family `σ` (`Setoid.ofFibers_eq_iff`, `Setoid.ofFibers_injective`).

* `lawProb_groupProduct_forall`: under `groupProduct g ν` the restrictions to the colour classes
  are independent with the laws `ν γ`; hence the restrictions to finitely many classes
  (`lawProb_groupProduct_forall_mem`) and to one class (`lawProb_groupProduct_comap`,
  `lawComap_groupProduct`), the total mass (`sum_groupProduct`) and the vanishing of the leakage
  (`leakage_groupProduct`).
* `Network.termLaw_ofFibers`: the disjoint union of networks on the colour classes
  (`Network.ofFibers`) has the law `groupProduct` of their laws.
* `jointLaw f ν`: the law on `T` under which disjoint sets of terminals, the images of injective
  maps `f γ : S γ → T`, carry independent partitions with the laws `ν γ` (`lawProb_jointLaw_forall`,
  `lawComap_jointLaw`), and no other terminals are joined (`lawProb_jointLaw_eq_zero`).

Classes of laws that are given by networks of some kind are closed under `groupProduct`, traces and
images, hence under `jointLaw`: see `Hub/Laws` and `Site/Laws`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The law of independent partitions of the colour classes -/

section GroupProduct

variable {T G : Type*} [Fintype G] {g : T → G} (ν : (γ : G) → Setoid {i // g i = γ} → ℝ)

/-- The mass of `Setoid.ofFibers g σ` under `groupProduct g ν` is the product of the masses of the
parts. -/
@[simp]
theorem groupProduct_ofFibers (σ : (γ : G) → Setoid {i // g i = γ}) :
    groupProduct g ν (Setoid.ofFibers g σ) = ∏ γ, ν γ (σ γ) := by
  rw [groupProduct_apply, ite_eq_left fun i j h => (Setoid.ofFibers_rel.1 h).1]
  simp only [Setoid.comap_ofFibers]

/-- A partition joining two colours has mass zero under `groupProduct`. -/
theorem groupProduct_eq_zero_of_join {π : Setoid T} {i j : T} (hij : π i j) (hne : g i ≠ g j) :
    groupProduct g ν π = 0 := by
  rw [groupProduct_apply, ite_eq_right fun h => hne (h i j hij)]

variable [Finite T]

/-- **Independence of the groups**: under `groupProduct g ν` the restrictions to the colour
classes are independent with the laws `ν γ`. -/
theorem lawProb_groupProduct_forall (E : (γ : G) → Set (Setoid {i // g i = γ})) :
    lawProb (groupProduct g ν) {π | ∀ γ, π.comap Subtype.val ∈ E γ} =
      ∏ γ, lawProb (ν γ) (E γ) := by
  classical
  simp only [lawProb_def, Fintype.prod_sum]
  refine (Fintype.sum_of_injective _ Setoid.ofFibers_injective _ _ (fun π hπ => ?_)
    fun σ => ?_).symm
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, π i j ∧ g i ≠ g j := by
      by_contra! h
      exact hπ ⟨_, Setoid.ofFibers_comap_eq h⟩
    rw [Set.indicator_apply, groupProduct_eq_zero_of_join ν hij hne, ite_self]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Setoid.comap_ofFibers,
      groupProduct_ofFibers, Fintype.prod_ite_zero]

variable {ν}

/-- The restrictions to the classes of a finite set of colours are independent with the laws of
the classes, when all classes carry laws of total mass one. -/
theorem lawProb_groupProduct_forall_mem (hν : ∀ γ, ∑ σ, ν γ σ = 1) (S : Finset G)
    (E : (γ : G) → Set (Setoid {i // g i = γ})) :
    lawProb (groupProduct g ν) {π | ∀ γ ∈ S, π.comap Subtype.val ∈ E γ} =
      ∏ γ ∈ S, lawProb (ν γ) (E γ) := by
  classical
  have h := lawProb_groupProduct_forall ν fun γ => if γ ∈ S then E γ else Set.univ
  simp only [Set.mem_ite_univ_right, apply_ite (lawProb (ν _)), lawProb_univ, hν,
    prod_ite_mem, univ_inter] at h
  exact h

/-- The restriction to a colour class has the law of that class, when all classes carry laws of
total mass one. -/
theorem lawProb_groupProduct_comap (hν : ∀ γ, ∑ σ, ν γ σ = 1) (γ : G)
    (A : Set (Setoid {i // g i = γ})) :
    lawProb (groupProduct g ν) {π | π.comap Subtype.val ∈ A} = lawProb (ν γ) A := by
  classical
  simpa using lawProb_groupProduct_forall_mem hν {γ} (Function.update (fun _ => Set.univ) γ A)

/-- **The marginals of `groupProduct`**: the trace on a colour class is the law of the class. -/
theorem lawComap_groupProduct (hν : ∀ γ, ∑ σ, ν γ σ = 1) (γ : G) :
    lawComap (Subtype.val : {i // g i = γ} → T) (groupProduct g ν) = ν γ := by
  funext σ
  rw [lawComap_apply_eq_lawProb]
  simpa [lawProb_singleton] using lawProb_groupProduct_comap hν γ {σ}

/-- `groupProduct` of laws of total mass one has total mass one. -/
theorem sum_groupProduct (hν : ∀ γ, ∑ σ, ν γ σ = 1) : ∑ π, groupProduct g ν π = 1 := by
  simpa [lawProb_univ, hν] using lawProb_groupProduct_forall ν fun _ => Set.univ

variable (ν)

/-- An event all of whose partitions have a block meeting two colour classes has probability
zero under `groupProduct`. -/
theorem lawProb_groupProduct_eq_zero {A : Set (Setoid T)}
    (hA : ∀ π ∈ A, ∃ i j, π i j ∧ g i ≠ g j) : lawProb (groupProduct g ν) A = 0 :=
  sum_eq_zero fun π _ => Set.indicator_apply_eq_zero.2 fun hπ =>
    let ⟨_, _, hij, hne⟩ := hA π hπ
    groupProduct_eq_zero_of_join ν hij hne

/-- No block of `groupProduct` meets two colour classes. -/
theorem leakage_groupProduct : leakage g (groupProduct g ν) = 0 :=
  lawProb_groupProduct_eq_zero ν fun _ h => h

omit [Finite T] in
/-- The product of the laws of the colour classes is continuous in the laws. -/
theorem continuous_groupProduct :
    Continuous fun ν : (γ : G) → Setoid {i // g i = γ} → ℝ => groupProduct g ν := by
  classical
  refine continuous_pi fun π => ?_
  simp only [groupProduct_apply]
  split_ifs
  · fun_prop
  · exact continuous_const

end GroupProduct

/-! ### Disjoint unions of networks on the colour classes -/

section Fibers

variable {T G : Type*} (g : T → G)

/-- **The law of independent partitions of the colour classes** is `groupProduct`: if the partition
of the class of `γ` reads the block `γ` of the coordinates of the cube, the partition
`Setoid.ofFibers` has the law `groupProduct` of the laws of the parts. -/
theorem bernProb_ofFibers_eq [Fintype G] [DecidableEq G] {β : G → Type*} [∀ γ, Fintype (β γ)]
    [∀ γ, DecidableEq (β γ)]
    (q : (Σ γ, β γ) → ℝ) (R : (γ : G) → (β γ → Bool) → Setoid {i // g i = γ}) (π : Setoid T) :
    bernProb q {z | Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π} =
      groupProduct g (fun γ σ => bernProb (fun b => q ⟨γ, b⟩) {y | R γ y = σ}) π := by
  classical
  have hiff : ∀ z : (Σ γ, β γ) → Bool,
      Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π ↔
        (∀ i j, π i j → g i = g j) ∧ ∀ γ, R γ (fun b => z ⟨γ, b⟩) = π.comap Subtype.val := by
    intro z
    rw [Setoid.ofFibers_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun γ => (h2 γ).symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun γ => (h2 γ).symm⟩⟩
  have hpt : ∀ z : (Σ γ, β γ) → Bool,
      (if Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π then (1 : ℝ) else 0) =
        if ∀ i j, π i j → g i = g j then
          ∏ γ, if R γ (fun b => z ⟨γ, b⟩) = π.comap Subtype.val then (1 : ℝ) else 0
        else 0 := by
    intro z
    by_cases hC : ∀ i j, π i j → g i = g j
    · simp only [hiff z, and_iff_right hC, ite_eq_left hC]
      rw [Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
    · have hno : ¬ (Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π) :=
        fun h => hC ((hiff z).1 h).1
      rw [ite_eq_right hno, ite_eq_right hC]
  have hmain : bernProb q {z | Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π} =
      bernExp q (fun z => if Setoid.ofFibers g (fun γ => R γ fun b => z ⟨γ, b⟩) = π then
        (1 : ℝ) else 0) :=
    (bernExp_ite_one q _).symm
  rw [groupProduct_apply, hmain, bernExp_congr q hpt]
  by_cases hC : ∀ i j, π i j → g i = g j
  · simp only [ite_eq_left hC]
    refine (bernExp_prod_sigma q (fun γ y => if R γ y = π.comap Subtype.val then
      (1 : ℝ) else 0)).trans ?_
    exact Finset.prod_congr rfl fun γ _ => bernExp_ite_one _ _
  · simp only [ite_eq_right hC, bernExp_const]

variable {K E : G → Type*}

/-- The disjoint union of networks on the colour classes of the terminals: the terminals of colour
`γ` and the hidden vertices `K γ` carry the hyperedges of the network `N γ`. -/
def Network.ofFibers (N : (γ : G) → Network ({i // g i = γ} ⊕ K γ) (E γ)) :
    Network (T ⊕ Σ γ, K γ) (Σ γ, E γ) where
  members e := ((N e.1).members e.2).map
    ((Function.Embedding.subtype _).sumMap (Function.Embedding.sigmaMk e.1))

variable {g} (N : (γ : G) → Network ({i // g i = γ} ⊕ K γ) (E γ)) (z : (Σ γ, E γ) → Bool)

/-- The cluster of a vertex of the class of `γ` in the disjoint union is its cluster in the network
`N γ`. -/
theorem Network.conn_ofFibers_iff {γ : G} (a : {i // g i = γ} ⊕ K γ) (y : T ⊕ Σ γ, K γ) :
    (Network.ofFibers g N).conn z (Sum.map Subtype.val (Sigma.mk γ) a) y ↔
      ∃ b, Sum.map Subtype.val (Sigma.mk γ) b = y ∧ (N γ).conn (fun e => z ⟨γ, e⟩) a b := by
  constructor
  · intro h
    rw [Network.conn_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨a, rfl, ((N γ).conn _).refl' a⟩
    | tail _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      obtain ⟨⟨γ', e⟩, he, hb, hy⟩ := hxy
      obtain ⟨b', hb', hbb'⟩ := Finset.mem_map.1 hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hy
      obtain rfl : γ' = γ := by
        rcases b' with ⟨i, hi⟩ | k <;> rcases b with ⟨j, hj⟩ | l
        · cases hbb'
          exact hi.symm.trans hj
        · cases hbb'
        · cases hbb'
        · cases hbb'
          rfl
      obtain rfl : b' = b := ((Function.Embedding.subtype _).sumMap
        (Function.Embedding.sigmaMk γ')).injective hbb'
      exact ⟨c, rfl, ((N γ').conn _).trans' hab (Network.conn_of_mem_members he hb' hc)⟩
  · rintro ⟨b, rfl, hab⟩
    rw [Network.conn_iff_reflTransGen] at hab ⊢
    refine hab.lift _ fun x y ⟨e, he, hx, hy⟩ => ⟨⟨γ, e⟩, he, ?_, ?_⟩
    · exact Finset.mem_map_of_mem _ hx
    · exact Finset.mem_map_of_mem _ hy

/-- The disjoint union of networks on the colour classes joins no two colours, and restricts to the
partitions of the networks. -/
theorem Network.termPartition_ofFibers :
    (Network.ofFibers g N).termPartition Sum.inl z =
      Setoid.ofFibers g fun γ => (N γ).termPartition Sum.inl fun e => z ⟨γ, e⟩ := by
  refine (Setoid.ofFibers_eq_iff.2 ⟨fun i j h => ?_, fun γ => Setoid.ext fun i j => ?_⟩).symm
  · obtain ⟨b, hb, -⟩ := (Network.conn_ofFibers_iff N z (.inl ⟨i, rfl⟩) _).1 h
    rcases b with ⟨k, hk⟩ | k
    · cases hb
      exact hk.symm
    · cases hb
  · refine (Network.conn_ofFibers_iff N z (.inl i) _).trans ⟨?_, fun h => ⟨.inl j, rfl, h⟩⟩
    rintro ⟨b | b, hb, h⟩
    · obtain rfl : b = j := Subtype.ext (Sum.inl_injective hb)
      exact h
    · cases hb

/-- **The law of a disjoint union of networks** on the colour classes is `groupProduct` of the laws
of the networks. -/
theorem Network.termLaw_ofFibers [Fintype G] [DecidableEq G] [∀ γ, Fintype (E γ)]
    [∀ γ, DecidableEq (E γ)] (p : (Σ γ, E γ) → ℝ) :
    (Network.ofFibers g N).termLaw Sum.inl p =
      groupProduct g fun γ => (N γ).termLaw Sum.inl fun e => p ⟨γ, e⟩ := by
  funext π
  simp only [Network.termLaw_apply, Network.termPartition_ofFibers]
  exact bernProb_ofFibers_eq g p (fun γ => (N γ).termPartition Sum.inl) π

end Fibers

/-! ### Independent laws on disjoint sets of terminals -/

section Joint

variable {T G : Type*} [Fintype G] {S : G → Type*} [∀ γ, Finite (S γ)]

/-- The law on `T` that carries independent partitions with the laws `ν γ` on the images of the maps
`f γ : S γ → T`, and joins no other terminals. -/
noncomputable def jointLaw (f : (γ : G) → S γ → T) (ν : (γ : G) → Setoid (S γ) → ℝ) :
    Setoid T → ℝ :=
  lawMap (fun p : Σ γ, S γ => f p.1 p.2)
    (groupProduct Sigma.fst fun γ => lawComap (Equiv.sigmaSubtype γ) (ν γ))

variable [Finite T] {f : (γ : G) → S γ → T} (ν : (γ : G) → Setoid (S γ) → ℝ)

variable (hf : Function.Injective fun p : Σ γ, S γ => f p.1 p.2)
include hf

/-- Two different terminals that do not lie in the image of one of the maps `f γ` are joined with
probability zero under `jointLaw f ν`. -/
theorem lawProb_jointLaw_eq_zero {A : Set (Setoid T)} (hA : ∀ π ∈ A, ∃ i j, π i j ∧ i ≠ j ∧
    ∀ γ, i ∈ Set.range (f γ) → j ∉ Set.range (f γ)) : lawProb (jointLaw f ν) A = 0 := by
  rw [jointLaw, lawProb_lawMap]
  refine lawProb_groupProduct_eq_zero _ fun σ hσ => ?_
  obtain ⟨i, j, hij, hne, h⟩ := hA _ hσ
  have hmem {i j : T} (hij : σ.map (fun p : Σ γ, S γ => f p.1 p.2) i j) (hne : i ≠ j) :
      ∃ p : Σ γ, S γ, f p.1 p.2 = i := by
    by_contra hi
    exact hne ((Setoid.map_rel_iff_eq_of_notMem_range σ hi).1 hij)
  obtain ⟨p, rfl⟩ := hmem hij hne
  obtain ⟨q, rfl⟩ := hmem (Setoid.symm' _ hij) hne.symm
  refine ⟨p, q, (Setoid.map_rel_map_iff σ hf).1 hij, fun hpq => ?_⟩
  obtain ⟨γ, a⟩ := p
  obtain ⟨γ', b⟩ := q
  obtain rfl : γ = γ' := hpq
  exact h γ ⟨a, rfl⟩ ⟨b, rfl⟩

/-- **Independence**: under `jointLaw f ν` the traces along the maps `f γ` are independent with the
laws `ν γ`. -/
theorem lawProb_jointLaw_forall (A : (γ : G) → Set (Setoid (S γ))) :
    lawProb (jointLaw f ν) {π | ∀ γ, π.comap (f γ) ∈ A γ} = ∏ γ, lawProb (ν γ) (A γ) := by
  have h : {π : Setoid T | ∀ γ, π.comap (f γ) ∈ A γ} =
      {π | π.comap (fun p : Σ γ, S γ => f p.1 p.2) ∈
        {σ : Setoid (Σ γ, S γ) | ∀ γ, σ.comap Subtype.val ∈
          {τ : Setoid {p : Σ γ, S γ // p.1 = γ} | τ.comap (Equiv.sigmaSubtype γ).symm ∈ A γ}}} :=
    rfl
  rw [h, ← lawProb_lawComap, jointLaw, lawComap_lawMap hf, lawProb_groupProduct_forall]
  refine Finset.prod_congr rfl fun γ _ => ?_
  rw [← lawProb_lawComap, ← lawComap_comp, Equiv.self_comp_symm, lawComap_id]

variable {ν} (hν : ∀ γ, ∑ σ, ν γ σ = 1)
include hν

/-- The traces along finitely many maps `f γ` are independent. -/
theorem lawProb_jointLaw_forall_mem (R : Finset G) (A : (γ : G) → Set (Setoid (S γ))) :
    lawProb (jointLaw f ν) {π | ∀ γ ∈ R, π.comap (f γ) ∈ A γ} = ∏ γ ∈ R, lawProb (ν γ) (A γ) := by
  classical
  have h := lawProb_jointLaw_forall ν hf fun γ => if γ ∈ R then A γ else Set.univ
  simp only [Set.mem_ite_univ_right, apply_ite (lawProb (ν _)), lawProb_univ, hν, prod_ite_mem,
    univ_inter] at h
  exact h

/-- **The marginals**: the trace of `jointLaw f ν` along `f γ` is `ν γ`. -/
theorem lawComap_jointLaw (γ : G) : lawComap (f γ) (jointLaw f ν) = ν γ := by
  classical
  funext σ
  simpa [lawComap_apply_eq_lawProb, lawProb_singleton] using
    lawProb_jointLaw_forall_mem hf hν {γ} (Function.update (fun _ => Set.univ) γ {σ})

/-- The traces along two different maps are independent. -/
theorem lawProb_jointLaw_inter {γ γ' : G} (h : γ ≠ γ') (A : Set (Setoid (S γ)))
    (A' : Set (Setoid (S γ'))) :
    lawProb (jointLaw f ν) ({π | π.comap (f γ) ∈ A} ∩ {π | π.comap (f γ') ∈ A'}) =
      lawProb (ν γ) A * lawProb (ν γ') A' := by
  classical
  simpa [prod_pair h, Function.update_of_ne h, Set.inter_def] using
    lawProb_jointLaw_forall_mem hf hν {γ, γ'}
      (Function.update (Function.update (fun _ => Set.univ) γ A) γ' A')

omit hf in
/-- The total mass of `jointLaw f ν`. -/
theorem sum_jointLaw : ∑ π, jointLaw f ν π = 1 := by
  rw [jointLaw, sum_lawMap, sum_groupProduct fun γ => (sum_lawComap _ _).trans (hν γ)]

end Joint

end Percolation
