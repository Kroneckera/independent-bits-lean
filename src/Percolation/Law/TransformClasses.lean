/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.Law.HyperedgeLaw
public import Percolation.Law.Transform

/-!
# Network realizations of the transforms, and closure of the law classes

Outline: `GUIDE.md` §3.5.

The transforms of `Percolation.Law.Transform` are realized by operations on networks, and the law
classes are closed under them.

* The law of a network is the push-forward of the Bernoulli weights (`Network.termLaw_eq_pushMass`).
  Moving the terminals along `f` gives `lawMap f` (`Network.lawMap_termLaw`); a new edge between the
  terminal `i` and a new vertex that takes over the role of `i` gives `lawThin i q`
  (`Network.thin`, `Network.termLaw_thin`); a network with one hyperedge gives `hyperedgeLaw`
  (`Network.single`, `Network.termLaw_single`).
* The classes `bondLaws`, `rankLaws k`, `boundedBondLaws h m` and `bondClosure` are closed under
  `lawMap`, `lawComap`, `lawJoin` and `lawThin`, with the counts of hidden vertices and edges for
  `boundedBondLaws`, and contain the hyperedge laws of the right sizes.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T T' T'' : Type*}

/-! ### Laws of networks -/

namespace Network

variable {V A E : Type*} [Fintype E] [DecidableEq E]

/-- The law of the terminal partition is the push-forward of the Bernoulli weights. -/
theorem termLaw_eq_pushMass (G : Network V E) (t : T → V) (p : E → ℝ) :
    G.termLaw t p = pushMass (G.termPartition t) (bernWeight p) :=
  funext fun π => bernProb_eq_pushMass p _ π

/-- The push-forward of the law of a network along `g` is the law of `g` of its terminal
partition. -/
theorem sum_ite_termLaw [Finite T] {κ : Type*} [DecidableEq κ] (G : Network V E) (t : T → V)
    (p : E → ℝ) (g : Setoid T → κ) (k : κ) :
    (∑ σ, if g σ = k then G.termLaw t p σ else 0) =
      bernProb p {ω | g (G.termPartition t ω) = k} := by
  rw [← pushMass_eq_sum_ite, termLaw_eq_pushMass, pushMass_pushMass, bernProb_eq_pushMass]
  rfl

/-! #### One more hyperedge -/

/-- One open hyperedge joins its members. -/
private theorem conn_unit_true (H : Network V Unit) :
    H.conn (fun _ => true) = Setoid.block (H.members () : Set V) := by
  simp [conn_eq_iSup]

/-- **Conditioning on one more hyperedge** `H`, open with probability `q`. -/
theorem termLaw_union_unit (G : Network V E) (H : Network V Unit) (t : T → V) (p : E → ℝ)
    (q : ℝ) (π : Setoid T) :
    (G.union H).termLaw t (Sum.elim p fun _ => q) π =
      q * bernProb p {ω | (G.conn ω ⊔ Setoid.block (H.members () : Set V)).comap t = π} +
        (1 - q) * G.termLaw t p π := by
  rw [termLaw_apply, bernProb_def, bernExp_sumElim, termLaw_apply, bernProb_def, bernProb_def,
    ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add]
  refine bernExp_congr p fun ω => ?_
  rw [bernExp_unique]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, termPartition, conn_union,
    Sum.elim_inl, Sum.elim_inr, conn_unit_true, conn_false, sup_bot_eq]

/-- Hyperedges without members change nothing. -/
theorem termLaw_union_of_empty {E' : Type*} [Fintype E'] [DecidableEq E'] (G : Network V E)
    (H : Network V E') (hH : ∀ e, H.members e = ∅) (t : T → V) (p : E → ℝ) (p' : E' → ℝ) :
    (G.union H).termLaw t (Sum.elim p p') = G.termLaw t p := by
  have hbot : ∀ ω, H.conn ω = ⊥ := fun ω => by simp [conn_eq_iSup, hH]
  funext π
  simp only [termLaw_apply, bernProb_def]
  rw [← bernExp_comp_inl p p']
  refine bernExp_congr _ fun ω => ?_
  simp only [termPartition, conn_union, hbot, sup_bot_eq]
  rfl

/-- **Moving the terminals.** The image of the law of a network along `f : T → T'` is the law of the
network in which the terminal vertices have been moved along `f`. -/
theorem lawMap_termLaw [Finite T] [DecidableEq T'] [DecidableEq A] (G : Network (T ⊕ A) E)
    (f : T → T') (p : E → ℝ) :
    lawMap f (G.termLaw Sum.inl p) = (G.map (Sum.map f id)).termLaw Sum.inl p := by
  rw [termLaw_eq_pushMass, termLaw_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass]
  congr 1
  funext ω
  simp only [Function.comp_apply, termPartition, conn_map, Setoid.comap_inl_map_sumMap]

/-- **Counting normal form.** The law of a bond network with the terminals `T`, the hidden vertices
`A`, and the edges `E` lies in `boundedBondLaws T |A| |E|`. -/
theorem termLaw_mem_boundedBondLaws [Fintype A] (G : Network (T ⊕ A) E) (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) :
    G.termLaw Sum.inl p ∈ boundedBondLaws T (Fintype.card A) (Fintype.card E) := by
  classical
  let eA := Fintype.equivFin A
  let eE := Fintype.equivFin E
  have hg : (Sum.map id eA : T ⊕ A → T ⊕ Fin _).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, eA.injective⟩
  refine ⟨(G.map (Sum.map id eA)).comp eE.symm, p ∘ eE.symm, isBond_comp (isBond_map hG _) _,
    fun _ => hp _, ?_⟩
  rw [termLaw_comp]
  exact (G.termLaw_map hg Sum.inl p).symm

/-- The law of a network with the terminals `T`, finitely many hidden vertices, and hyperedges of
at most `k` members lies in `rankLaws T k`. -/
theorem termLaw_inl_mem_rankLaws [Finite A] {k : ℕ} (G : Network (T ⊕ A) E)
    (hG : ∀ e, (G.members e).card ≤ k) {p : E → ℝ} (hp : IsBias p) :
    G.termLaw Sum.inl p ∈ rankLaws T k := by
  classical
  have := Fintype.ofFinite A
  let eA := Fintype.equivFin A
  let eE := Fintype.equivFin E
  have hg : (Sum.map id eA : T ⊕ A → T ⊕ Fin _).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, eA.injective⟩
  refine ⟨_, _, (G.map (Sum.map id eA)).comp eE.symm, p ∘ eE.symm,
    fun e => card_image_le.trans (hG _), fun _ => hp _, ?_⟩
  rw [termLaw_comp]
  exact (G.termLaw_map hg Sum.inl p).symm

/-- The law of a finite network with arbitrary terminals and hyperedges of at most `k ≥ 2` members
lies in `rankLaws T k`. -/
theorem termLaw_mem_rankLaws [Finite T] [Finite V] {k : ℕ} (hk : 2 ≤ k) (G : Network V E)
    (hG : ∀ e, (G.members e).card ≤ k) (t : T → V) {p : E → ℝ} (hp : IsBias p) :
    G.termLaw t p ∈ rankLaws T k := by
  classical
  have := Fintype.ofFinite T
  rw [← G.termLaw_pend t p]
  refine (G.pend t).termLaw_inl_mem_rankLaws (Sum.forall.2 ⟨fun e => ?_, fun s => ?_⟩)
    (hp.sumElim fun _ => ⟨zero_le_one, le_rfl⟩)
  · simpa using hG e
  · simpa using hk

/-! #### Thinning a network -/

section Thin

variable [DecidableEq T]

/-- The vertex map of `Network.thin`: the vertex of the terminal `i` becomes the new hidden vertex
`.inr (.inr ())`, and the other vertices keep their places. -/
def thinMap (i : T) : T ⊕ A → T ⊕ (A ⊕ Unit) :=
  Sum.elim (fun x => if x = i then .inr (.inr ()) else .inl x) fun a => .inr (.inl a)

/-- The vertex of `i` goes to the new hidden vertex. -/
@[simp]
theorem thinMap_inl_self (i : T) : thinMap (A := A) i (.inl i) = .inr (.inr ()) := by
  simp [thinMap]

/-- The vertices of the other terminals stay. -/
theorem thinMap_inl_of_ne {i x : T} (h : x ≠ i) : thinMap (A := A) i (.inl x) = .inl x := by
  simp [thinMap, h]

/-- The hidden vertices stay hidden. -/
@[simp]
theorem thinMap_inr (i : T) (a : A) : thinMap i (.inr a) = .inr (.inl a) :=
  rfl

/-- The vertex map of `Network.thin` is injective. -/
theorem thinMap_injective (i : T) : (thinMap (A := A) i).Injective := by
  rintro (x | a) (y | b) h
  · by_cases hx : x = i <;> by_cases hy : y = i
    · rw [hx, hy]
    · rw [hx, thinMap_inl_self, thinMap_inl_of_ne hy] at h
      simp at h
    · rw [hy, thinMap_inl_self, thinMap_inl_of_ne hx] at h
      simp at h
    · rw [thinMap_inl_of_ne hx, thinMap_inl_of_ne hy] at h
      rw [Sum.inl_injective h]
  · by_cases hx : x = i
    · rw [hx, thinMap_inl_self, thinMap_inr] at h
      simp at h
    · rw [thinMap_inl_of_ne hx, thinMap_inr] at h
      simp at h
  · by_cases hy : y = i
    · rw [hy, thinMap_inl_self, thinMap_inr] at h
      simp at h
    · rw [thinMap_inl_of_ne hy, thinMap_inr] at h
      simp at h
  · simpa using h

/-- The preimage of a terminal vertex under `thinMap i`. -/
theorem thinMap_eq_inl {i x : T} {u : T ⊕ A} : thinMap i u = .inl x ↔ u = .inl x ∧ x ≠ i := by
  rcases u with y | a
  · by_cases hy : y = i
    · subst hy
      simp only [thinMap_inl_self, reduceCtorEq, Sum.inl.injEq, false_iff, not_and, not_not]
      exact Eq.symm
    · simp only [thinMap_inl_of_ne hy, Sum.inl.injEq, iff_self_and]
      exact fun h => h ▸ hy
  · simp

/-- **The new edge closed**: the terminal `i` is cut off. -/
theorem comap_inl_map_thinMap (C : Setoid (T ⊕ A)) (i : T) :
    (C.map (thinMap i)).comap Sum.inl = detach i (C.comap Sum.inl) := by
  have hker : Setoid.ker (thinMap (A := A) i) ≤ C := fun u v h => by
    rw [thinMap_injective i h]
  ext x y
  have h := congrFun₂ (Setoid.coe_map_of_ker_le C _ hker) (.inl x) (.inl y)
  simp only [Pi.sup_apply, sup_Prop_eq, Relation.Map, thinMap_eq_inl] at h
  rw [Setoid.comap_rel, h, detach_rel, Setoid.comap_rel]
  constructor
  · rintro (⟨a, b, hab, ⟨rfl, hx⟩, ⟨rfl, hy⟩⟩ | hxy)
    · exact ⟨hab, .inr ⟨hx, hy⟩⟩
    · obtain rfl := Sum.inl_injective hxy
      exact ⟨C.refl' _, .inl rfl⟩
  · rintro ⟨hxy, rfl | ⟨hx, hy⟩⟩
    · exact .inr rfl
    · exact .inl ⟨_, _, hxy, ⟨rfl, hx⟩, ⟨rfl, hy⟩⟩

/-- **The new edge open**: nothing changes on the terminals. -/
theorem comap_inl_map_thinMap_sup (C : Setoid (T ⊕ A)) (i : T) :
    (C.map (thinMap i) ⊔ Setoid.block {.inl i, .inr (.inr ())}).comap Sum.inl =
      C.comap Sum.inl := by
  let ψ : T ⊕ (A ⊕ Unit) → T ⊕ A := Sum.elim .inl (Sum.elim .inr fun _ => .inl i)
  have hψ : Function.LeftInverse ψ (thinMap i) := by
    rintro (x | a)
    · by_cases hx : x = i
      · subst hx
        rw [thinMap_inl_self]
        rfl
      · rw [thinMap_inl_of_ne hx]
        rfl
    · rfl
  set S := C.map (thinMap i) ⊔ Setoid.block {.inl i, .inr (.inr ())}
  have heq : S = C.comap ψ := by
    refine le_antisymm (sup_le (Setoid.map_le_comap_of_inverse hψ C)
      (Setoid.block_le_iff.2 ?_)) fun u v huv => ?_
    · have h : ∀ u ∈ ({.inl i, .inr (.inr ())} : Set (T ⊕ (A ⊕ Unit))), ψ u = .inl i := by
        rintro u (rfl | rfl) <;> rfl
      intro u hu v hv
      change C (ψ u) (ψ v)
      rw [h u hu, h v hv]
    · have hu : ∀ w, S w (thinMap i (ψ w)) := by
        rintro (x | a | ⟨⟩)
        · by_cases hx : x = i
          · subst hx
            change S (.inl x) (thinMap x (.inl x))
            rw [thinMap_inl_self]
            exact (le_sup_right : _ ≤ S) (.inr ⟨.inl rfl, .inr rfl⟩)
          · change S _ (thinMap i (.inl x))
            rw [thinMap_inl_of_ne hx]
        · exact S.refl' _
        · change S _ (thinMap i (.inl i))
          rw [thinMap_inl_self]
      exact S.trans' (hu u) (S.trans' ((le_sup_left : _ ≤ S) (Setoid.le_comap_map huv))
        (S.symm' (hu v)))
  rw [heq]
  rfl

variable [DecidableEq A]

/-- The network `G` in which the terminal `i` has been moved to the end of a new edge with the label
`.inr ()`: the old vertex of `i` becomes the hidden vertex `.inr (.inr ())`. -/
def thin (G : Network (T ⊕ A) E) (i : T) : Network (T ⊕ (A ⊕ Unit)) (E ⊕ Unit) :=
  (G.map (thinMap i)).union ⟨fun _ => {.inl i, .inr (.inr ())}⟩

omit [Fintype E] [DecidableEq E] in
/-- Thinning keeps bond networks. -/
theorem isBond_thin {G : Network (T ⊕ A) E} (hG : G.IsBond) (i : T) : (G.thin i).IsBond :=
  isBond_union (isBond_map hG _) fun _ => card_le_two

/-- **Thinning a network thins its law.** -/
theorem termLaw_thin [Finite T] (G : Network (T ⊕ A) E) (i : T) (p : E → ℝ) (q : ℝ) :
    (G.thin i).termLaw Sum.inl (Sum.elim p fun _ => q) = lawThin i q (G.termLaw Sum.inl p) := by
  funext π
  rw [thin, termLaw_union_unit, lawThin_apply, sum_ite_termLaw, termLaw_apply, termLaw_apply]
  simp only [conn_map, termPartition, Finset.coe_pair, comap_inl_map_thinMap_sup,
    comap_inl_map_thinMap]

end Thin

/-- The network of one hyperedge with the members `S`, labelled by `.inr ()`. -/
def single (S : Finset T) : Network (T ⊕ Empty) (Empty ⊕ Unit) :=
  (⟨Empty.elim⟩ : Network (T ⊕ Empty) Empty).union ⟨fun _ => S.map .inl⟩

/-- The law of one hyperedge. -/
theorem termLaw_single (S : Finset T) (q : ℝ) :
    (single S).termLaw Sum.inl (Sum.elim Empty.elim fun _ => q) = hyperedgeLaw S q := by
  funext π
  have hbot : ∀ ω : Empty → Bool, (⟨Empty.elim⟩ : Network (T ⊕ Empty) Empty).conn ω = ⊥ :=
    fun ω => by simp [conn_eq_iSup]
  have h1 : (Setoid.block ((S.map .inl : Finset (T ⊕ Empty)) : Set (T ⊕ Empty))).comap Sum.inl =
      Setoid.block (S : Set T) := by
    ext x y
    simp [Setoid.comap_rel, Setoid.block_rel]
  have h0 : (⊥ : Setoid (T ⊕ Empty)).comap Sum.inl = ⊥ := by
    ext x y
    simp
  have hc : ∀ c : Setoid T, bernProb (Empty.elim : Empty → ℝ) {_ω | c = π} =
      if c = π then 1 else 0 := fun c => by
    by_cases h : c = π <;> simp [h, bernProb_univ, bernProb_empty]
  rw [single, termLaw_union_unit, hyperedgeLaw_apply, termLaw_apply]
  simp only [hbot, bot_sup_eq, h1, termPartition, h0, hc]

end Network

/-! ### The classes are closed under the transforms -/

section Classes

variable [Finite T]

omit [Finite T] in
/-- The law of a bond network with `h` hidden vertices and `m` edges is the law of a bond
network. -/
theorem boundedBondLaws_subset_bondLaws (h m : ℕ) : boundedBondLaws T h m ⊆ bondLaws T :=
  fun _ ⟨G, p, hG, hp, hν⟩ => ⟨h, m, G, p, hG, hp, hν⟩

omit [Finite T] in
/-- **More hidden vertices and edges allow more laws.** -/
theorem boundedBondLaws_mono {h m h' m' : ℕ} (hh : h ≤ h') (hm : m ≤ m') :
    boundedBondLaws T h m ⊆ boundedBondLaws T h' m' := by
  classical
  rintro _ ⟨G, p, hG, hp, rfl⟩
  let G' := (G.map (Sum.map id (Sum.inl : Fin h → Fin h ⊕ Fin (h' - h)))).union
    (⟨fun _ => ∅⟩ : Network (T ⊕ (Fin h ⊕ Fin (h' - h))) (Fin (m' - m)))
  have hlaw : G'.termLaw Sum.inl (Sum.elim p fun _ => 0) = G.termLaw Sum.inl p := by
    rw [Network.termLaw_union_of_empty _ _ fun _ => rfl]
    exact G.termLaw_map (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩)
      Sum.inl p
  have := G'.termLaw_mem_boundedBondLaws
    (Network.isBond_union (Network.isBond_map hG _) fun _ => by simp)
    (hp.sumElim fun _ => ⟨le_rfl, zero_le_one⟩)
  rw [hlaw] at this
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel' hh,
    Nat.add_sub_cancel' hm] using this

/-- The image of the law of a bond network with `h` hidden vertices and `m` edges is such a law. -/
theorem lawMap_mem_boundedBondLaws (f : T → T') {h m : ℕ} {μ : Setoid T → ℝ}
    (hμ : μ ∈ boundedBondLaws T h m) : lawMap f μ ∈ boundedBondLaws T' h m := by
  classical
  obtain ⟨G, p, hG, hp, rfl⟩ := hμ
  exact ⟨G.map (Sum.map f id), p, Network.isBond_map hG _, hp, G.lawMap_termLaw f p⟩

/-- The image of the law of a bond network is the law of a bond network. -/
theorem lawMap_mem_bondLaws (f : T → T') {μ : Setoid T → ℝ} (hμ : μ ∈ bondLaws T) :
    lawMap f μ ∈ bondLaws T' := by
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  exact boundedBondLaws_subset_bondLaws h m (lawMap_mem_boundedBondLaws f ⟨G, p, hG, hp, rfl⟩)

/-- The image of a law with hyperedges of at most `k` members is such a law. -/
theorem lawMap_mem_rankLaws (f : T → T') {k : ℕ} {μ : Setoid T → ℝ}
    (hμ : μ ∈ rankLaws T k) : lawMap f μ ∈ rankLaws T' k := by
  classical
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  exact ⟨h, m, G.map (Sum.map f id), p, fun e => card_image_le.trans (hG e), hp,
    G.lawMap_termLaw f p⟩

/-- The image of the law of a hyperedge network is the law of a hyperedge network. -/
theorem lawMap_mem_hyperLaws (f : T → T') {μ : Setoid T → ℝ}
    (hμ : μ ∈ hyperLaws T) : lawMap f μ ∈ hyperLaws T' := by
  classical
  obtain ⟨h, m, G, p, hp, rfl⟩ := hμ
  exact ⟨h, m, G.map (Sum.map f id), p, hp, G.lawMap_termLaw f p⟩

/-- **The closed law space is closed under images.** -/
theorem lawMap_mem_bondClosure (f : T → T') {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondClosure T) : lawMap f μ ∈ bondClosure T' :=
  map_mem_closure (continuous_lawMap f) hμ fun _ h => lawMap_mem_bondLaws f h

/-- The trace of a law with hyperedges of at most `k ≥ 2` members is such a law. -/
theorem lawComap_mem_rankLaws [Finite T'] (f : T' → T) {k : ℕ} (hk : 2 ≤ k)
    {μ : Setoid T → ℝ} (hμ : μ ∈ rankLaws T k) : lawComap f μ ∈ rankLaws T' k := by
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  rw [Network.lawComap_termLaw]
  exact Network.termLaw_mem_rankLaws hk G hG _ hp

/-- The join of two laws with hyperedges of at most `k` members is such a law. -/
theorem lawJoin_mem_rankLaws {k : ℕ} {μ ν : Setoid T → ℝ} (hμ : μ ∈ rankLaws T k)
    (hν : ν ∈ rankLaws T k) : lawJoin μ ν ∈ rankLaws T k := by
  classical
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  obtain ⟨h', m', H, q, hH, hq, rfl⟩ := hν
  rw [← Network.termLaw_glue]
  exact (G.glue H).termLaw_inl_mem_rankLaws
    (Sum.forall.2 ⟨fun e => card_image_le.trans (hG e), fun e => card_image_le.trans (hH e)⟩)
    (hp.sumElim hq)

/-- **Counting version of the join**: the hidden vertices and the edges add up. -/
theorem lawJoin_mem_boundedBondLaws {h m h' m' : ℕ} {μ ν : Setoid T → ℝ}
    (hμ : μ ∈ boundedBondLaws T h m) (hν : ν ∈ boundedBondLaws T h' m') :
    lawJoin μ ν ∈ boundedBondLaws T (h + h') (m + m') := by
  classical
  obtain ⟨G, p, hG, hp, rfl⟩ := hμ
  obtain ⟨H, q, hH, hq, rfl⟩ := hν
  rw [← Network.termLaw_glue]
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    (G.glue H).termLaw_mem_boundedBondLaws (Network.isBond_glue hG hH) (hp.sumElim hq)

omit [Finite T] in
/-- The law of one hyperedge with at most `k` members lies in `rankLaws T k`. -/
theorem hyperedgeLaw_mem_rankLaws (S : Finset T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {k : ℕ}
    (hS : S.card ≤ k) : hyperedgeLaw S q ∈ rankLaws T k := by
  rw [← Network.termLaw_single]
  exact (Network.single S).termLaw_inl_mem_rankLaws
    (Sum.forall.2 ⟨fun e => e.elim, fun _ => by simpa [Network.single] using hS⟩)
    (IsBias.sumElim (fun e => e.elim) fun _ => hq)

omit [Finite T] in
/-- The law of one edge is the law of a bond network without hidden vertices and with one edge. -/
theorem hyperedgeLaw_mem_boundedBondLaws (S : Finset T) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hS : S.card ≤ 2) : hyperedgeLaw S q ∈ boundedBondLaws T 0 1 := by
  rw [← Network.termLaw_single]
  simpa using (Network.single S).termLaw_mem_boundedBondLaws
    (Sum.forall.2 ⟨fun e => e.elim, fun _ => by simpa [Network.single] using hS⟩)
    (IsBias.sumElim (fun e => e.elim) fun _ => hq)

omit [Finite T] in
/-- The law of one edge is the law of a bond network. -/
theorem hyperedgeLaw_mem_bondLaws (S : Finset T) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hS : S.card ≤ 2) : hyperedgeLaw S q ∈ bondLaws T :=
  boundedBondLaws_subset_bondLaws 0 1 (hyperedgeLaw_mem_boundedBondLaws S hq hS)

/-- **Counting version of thinning**: one more hidden vertex and one more edge. -/
theorem lawThin_mem_boundedBondLaws (i : T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {h m : ℕ}
    {μ : Setoid T → ℝ} (hμ : μ ∈ boundedBondLaws T h m) :
    lawThin i q μ ∈ boundedBondLaws T (h + 1) (m + 1) := by
  classical
  obtain ⟨G, p, hG, hp, rfl⟩ := hμ
  rw [← G.termLaw_thin i p q]
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
    (G.thin i).termLaw_mem_boundedBondLaws (Network.isBond_thin hG i) (hp.sumElim fun _ => hq)

/-- Thinning keeps the laws of bond networks. -/
theorem lawThin_mem_bondLaws (i : T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondLaws T) : lawThin i q μ ∈ bondLaws T := by
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  exact boundedBondLaws_subset_bondLaws _ _
    (lawThin_mem_boundedBondLaws i hq ⟨G, p, hG, hp, rfl⟩)

/-- Thinning keeps the laws with hyperedges of at most `k ≥ 2` members. -/
theorem lawThin_mem_rankLaws (i : T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {k : ℕ} (hk : 2 ≤ k)
    {μ : Setoid T → ℝ} (hμ : μ ∈ rankLaws T k) : lawThin i q μ ∈ rankLaws T k := by
  classical
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  rw [← G.termLaw_thin i p q]
  exact (G.thin i).termLaw_inl_mem_rankLaws
    (Sum.forall.2 ⟨fun e => card_image_le.trans (hG e), fun _ => card_le_two.trans hk⟩)
    (hp.sumElim fun _ => hq)

/-- **The closed law space is closed under thinning.** -/
theorem lawThin_mem_bondClosure (i : T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondClosure T) : lawThin i q μ ∈ bondClosure T :=
  map_mem_closure ((continuous_lawThin i).comp (Continuous.prodMk_right q)) hμ
    fun _ h => lawThin_mem_bondLaws i hq h

end Classes

end Percolation
