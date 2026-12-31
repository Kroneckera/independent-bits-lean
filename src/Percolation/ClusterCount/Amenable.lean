/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Cayley
public import Percolation.Network.Countable

/-!
# Generators maximize the connection probability: infinite groups

Outline: `GUIDE.md` §12.8.

Let `Γ` be a countable additive group in which every finite set `K` has almost invariant finite
sets: for every `ε > 0` there is a finite set `Λ ≠ ∅` such that `v + K ⊆ Λ` for all but at most
`ε |Λ|` points `v` of `Λ`. Let `φ` be an injective endomorphism that fixes every step except `s i`.
Then the strict gap between `s i` and `φ (s i)` of finite groups holds in the infinite Cayley
network. The biases are arbitrary numbers in `[0, 1)`, and that of the step `s i` is positive;
infinite clusters may exist.

The proof applies the comparison inside `Λ` (`Network.log_mul_meanSeparated_sub_add_le`). The mean
number of clusters in `Λ` is the sum over `v ∈ Λ` of the mean reciprocal size of the cluster of `v`
in `Λ` (`Network.meanInvCard`), which decreases when the set grows. So it is compared with the
values at `0` in finite sets, for the steps `s` and for the steps `φ ∘ s`, and no limit of the mean
number of clusters is needed.

* `Network.meanInvCard_le_of_hom`: the mean reciprocal cluster size decreases along injective
  homomorphisms of networks.
* `Network.connProb_cayley_add_le`: the strict gap
  `P(0 ↔ s i) ≥ P(0 ↔ φ (s i)) + (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

/-! ### The mean reciprocal size of a cluster -/

section MeanInvCard

variable {V V' E E' : Type*} [Fintype V] [Fintype V'] [Fintype E] [DecidableEq E] [Fintype E']
  [DecidableEq E']

/-- The mean reciprocal size of the open cluster of `v`. -/
noncomputable def meanInvCard (G : Network V E) (p : E → ℝ) (v : V) : ℝ :=
  bernExp p fun ω => ((#(G.cluster ω {v}) : ℝ))⁻¹

/-- Unfolding of `Network.meanInvCard`. -/
theorem meanInvCard_def (G : Network V E) (p : E → ℝ) (v : V) :
    G.meanInvCard p v = bernExp p fun ω => ((#(G.cluster ω {v}) : ℝ))⁻¹ :=
  rfl

/-- The mean number of clusters is the sum over the vertices of the mean reciprocal sizes of their
clusters. -/
theorem meanClusters_eq_sum_meanInvCard (G : Network V E) (p : E → ℝ) :
    G.meanClusters p = ∑ v, G.meanInvCard p v := by
  simp only [meanClusters, meanInvCard, numClusters_eq_sum_inv_card_cluster]
  exact bernExp_finset_sum p univ fun v ω => ((#(G.cluster ω {v}) : ℝ))⁻¹

/-- The mean reciprocal size of a cluster is nonnegative. -/
theorem meanInvCard_nonneg (G : Network V E) {p : E → ℝ} (hp : IsBias p) (v : V) :
    0 ≤ G.meanInvCard p v :=
  bernExp_nonneg hp fun _ => inv_nonneg.2 (Nat.cast_nonneg _)

/-- The mean reciprocal size of a cluster is at most one. -/
theorem meanInvCard_le_one (G : Network V E) {p : E → ℝ} (hp : IsBias p) (v : V) :
    G.meanInvCard p v ≤ 1 :=
  (bernExp_mono hp fun ω => inv_le_one_of_one_le₀
    (by exact_mod_cast G.card_cluster_singleton_pos ω v)).trans_eq (bernExp_const p 1)

/-- **The mean reciprocal size of a cluster decreases when the network grows**: for a homomorphism
of networks that is injective on vertices and on hyperedges. -/
theorem meanInvCard_le_of_hom {G : Network V E} {G' : Network V' E'} (f : V ↪ V') (g : E ↪ E')
    (h : ∀ e, ∀ v ∈ G.members e, f v ∈ G'.members (g e)) {p : E' → ℝ} (hp : IsBias p) (v : V) :
    G'.meanInvCard p (f v) ≤ G.meanInvCard (p ∘ g) v := by
  rw [meanInvCard_def G, ← show _ = bernExp (p ∘ g) _ from bernExp_comp_embedding g p
    fun ω => ((#(G.cluster ω {v}) : ℝ))⁻¹]
  refine bernExp_mono hp fun ω => ?_
  have hsub : (G.cluster (fun e => ω (g e)) {v}).map f ⊆ G'.cluster ω {f v} := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
    exact mem_cluster_singleton.2 (conn_of_hom f g h (mem_cluster_singleton.1 hu))
  have hcard := card_le_card hsub
  rw [card_map] at hcard
  have hpos := G.card_cluster_singleton_pos (fun e => ω (g e)) v
  gcongr

end MeanInvCard

variable {V V' Γ Γ' ι : Type*} [DecidableEq Γ] [AddGroup Γ] [DecidableEq Γ'] [AddGroup Γ']

/-- A map between finite parts of two Cayley networks that carries the bonds of the step `s j` to
bonds of the step `s' j` is a homomorphism. -/
theorem mem_members_cayleyOn_map [Fintype V] [Fintype V'] {x : V ↪ Γ} {x' : V' ↪ Γ'} {s : ι → Γ}
    {s' : ι → Γ'} (f : V ↪ V') (h : ∀ v w j, x w = x v + s j → x' (f w) = x' (f v) + s' j)
    (e : V × ι) {u : V} (hu : u ∈ (cayleyOn x s).members e) :
    f u ∈ (cayleyOn x' s').members (f.prodMap (.refl ι) e) := by
  rw [mem_members_cayleyOn] at hu ⊢
  exact hu.imp (congrArg f) (h e.1 u e.2)

/-! ### Comparison of finite parts of a Cayley network -/

section Windows

variable (s : ι → Γ) (q : ι → unitInterval)

/-- The part of the Cayley network inside the finite set `K`. -/
private abbrev on (K : Finset Γ) (s : ι → Γ) : Network K (K × ι) :=
  cayleyOn (.subtype (· ∈ K)) s

/-- The biases `q` form a bias vector on the bonds. -/
private theorem isBias_snd {W : Type*} (q : ι → unitInterval) :
    IsBias fun e : W × ι => (q e.2 : ℝ) :=
  fun e => (q e.2).property

/-- Translation by `v` carries the finite part at `K`, with the steps `s`, into the finite part at
`Λ ⊇ v + φ K`, with the steps `φ ∘ s`. -/
private def shift {K Λ : Finset Γ} (φ : Γ →+ Γ) (hφ : Function.Injective φ) (v : Γ)
    (h : ∀ k ∈ K, v + φ k ∈ Λ) : K ↪ Λ where
  toFun k := ⟨v + φ k, h k k.property⟩
  inj' _ _ hkl := Subtype.ext (hφ (add_left_cancel (congrArg Subtype.val hkl)))

omit [DecidableEq Γ] in
/-- The value of the translation. -/
private theorem coe_shift {K Λ : Finset Γ} (φ : Γ →+ Γ) (hφ : Function.Injective φ) (v : Γ)
    (h : ∀ k ∈ K, v + φ k ∈ Λ) (k : K) : (shift φ hφ v h k : Γ) = v + φ k :=
  rfl

omit [DecidableEq Γ] in
/-- The translation is a homomorphism. -/
private theorem shift_step {K Λ : Finset Γ} {φ : Γ →+ Γ} (hφ : Function.Injective φ) {v : Γ}
    (h : ∀ k ∈ K, v + φ k ∈ Λ) {s : ι → Γ} (a b : K) (j : ι) (hab : (b : Γ) = a + s j) :
    (shift φ hφ v h b : Γ) = shift φ hφ v h a + (φ ∘ s) j := by
  rw [coe_shift, coe_shift, hab, map_add, add_assoc, Function.comp_apply]

/-- If `v + φ K ⊆ Λ`, the mean reciprocal size of the cluster of `v` in `Λ`, with the steps
`φ ∘ s`, is at most that of the cluster of `0` in `K`, with the steps `s`. -/
private theorem meanInvCard_shift_le [Fintype ι] [DecidableEq ι] {K Λ : Finset Γ} (h0 : (0 : Γ) ∈ K)
    {φ : Γ →+ Γ} (hφ : Function.Injective φ) (v : Λ) (h : ∀ k ∈ K, (v : Γ) + φ k ∈ Λ) :
    (on Λ (φ ∘ s)).meanInvCard (fun e => (q e.2 : ℝ)) v ≤
      (on K s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h0⟩ := by
  have hv : shift φ hφ v h ⟨0, h0⟩ = v := Subtype.ext (by simp [coe_shift])
  have := meanInvCard_le_of_hom (G := on K s) (G' := on Λ (φ ∘ s)) (shift φ hφ v h)
    ((shift φ hφ v h).prodMap (.refl ι))
    (fun e u hu => mem_members_cayleyOn_map _ (fun a b j => shift_step hφ h a b j) e hu)
    (isBias_snd q) ⟨0, h0⟩
  rwa [hv] at this

/-- If `v + K ⊆ Λ`, the connection probability of `v` and `v + z` in `Λ` is at least that of `0` and
`z` in `K`. -/
private theorem connProb_shift_ge [Finite ι] {K Λ : Finset Γ} (h0 : (0 : Γ) ∈ K) {z : Γ}
    (hz : z ∈ K) (v w : Λ) (h : ∀ k ∈ K, (v : Γ) + k ∈ Λ) (hw : (w : Γ) = v + z) :
    (on K s).connProb (fun e => q e.2) ⟨0, h0⟩ ⟨z, hz⟩ ≤
      (on Λ s).connProb (fun e => q e.2) v w := by
  have hinj : Function.Injective (AddMonoidHom.id Γ) := Function.injective_id
  have h' : ∀ k ∈ K, (v : Γ) + AddMonoidHom.id Γ k ∈ Λ := h
  have hv : shift _ hinj v h' ⟨0, h0⟩ = v := Subtype.ext (by simp [coe_shift])
  have hw' : shift _ hinj v h' ⟨z, hz⟩ = w := Subtype.ext (by simp [coe_shift, hw])
  have := connProb_le_connProb_of_hom (G := on K s) (G' := on Λ s) (shift _ hinj v h')
    ((shift _ hinj v h').prodMap (.refl ι)).injective
    (fun e u hu => mem_members_cayleyOn_map _ (fun a b j => shift_step hinj h' a b j) e hu)
    (fun e => q e.2) ⟨0, h0⟩ ⟨z, hz⟩
  rwa [hv, hw'] at this

/-- The connection probability inside `Λ` is at most that in the whole Cayley network. -/
private theorem connProb_on_le [Countable Γ] [Finite ι] {Λ : Finset Γ} {z : Γ} (v w : Λ)
    (hw : (w : Γ) = v + z) :
    (on Λ s).connProb (fun e => q e.2) v w ≤ (cayley s).connProb (fun e => q e.2) 0 z := by
  have h := connProb_le_connProb_of_hom (G := on Λ s) (G' := cayley s) ((↑) : Λ → Γ)
    (g := Prod.map (↑) id) (Subtype.val_injective.prodMap Function.injective_id)
    (fun e u hu => by
      rw [members_cayley, mem_insert, mem_singleton]
      exact (mem_members_cayleyOn.1 hu).imp (congrArg _) id)
    (fun e => q e.2) v w
  refine h.trans_eq ?_
  rw [hw, ← connProb_cayley_add_left s q v 0 z, add_zero]

/-- The connection probabilities inside finite sets approximate the connection probability. -/
private theorem exists_connProb_on_gt [Countable Γ] [Finite ι] (z : Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset Γ, ∀ K', K ⊆ K' → ∃ (h0 : (0 : Γ) ∈ K') (hz : z ∈ K'),
      (cayley s).connProb (fun e => q e.2) 0 z - δ <
        (on K' s).connProb (fun e => q e.2) ⟨0, h0⟩ ⟨z, hz⟩ := by
  classical
  obtain ⟨F, hF⟩ := ((tendsto_connProb_comp (cayley s) (fun e => q e.2) 0 z).eventually
    (lt_mem_nhds (sub_lt_self _ hδ))).exists
  refine ⟨insert 0 (insert z (F.biUnion (cayley s).members)), fun K' hK' => ?_⟩
  have h0 : (0 : Γ) ∈ K' := hK' (by simp)
  have hz : z ∈ K' := hK' (by simp)
  have hFK : ∀ e ∈ F, ∀ u ∈ (cayley s).members e, u ∈ K' := fun e he u hu =>
    hK' (mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.2 ⟨e, he, hu⟩)))
  refine ⟨h0, hz, hF.trans_le ?_⟩
  let f : Γ → K' := fun u => if h : u ∈ K' then ⟨u, h⟩ else ⟨0, h0⟩
  have hf : ∀ u (h : u ∈ K'), f u = ⟨u, h⟩ := fun u h => dite_eq_left h
  have hfst : ∀ e : F, (e : Γ × ι).1 ∈ K' := fun e => hFK e e.property _ (by simp)
  let g : F → K' × ι := fun e => (⟨(e : Γ × ι).1, hfst e⟩, (e : Γ × ι).2)
  have hg : Function.Injective g := fun e e' h => by
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have := connProb_le_connProb_of_hom (G := (cayley s).comp ((↑) : F → Γ × ι)) (G' := on K' s) f hg
    (fun e u hu => by
      have hu' : u ∈ (cayley s).members (e : Γ × ι) := hu
      rw [hf u (hFK e e.property u hu'), mem_members_cayleyOn]
      simpa [g, Subtype.ext_iff] using hu')
    (fun e => q e.2) 0 z
  rwa [hf 0 h0, hf z hz] at this

/-! ### The comparison in an almost invariant set -/

/-- If all but `ε |Λ|` points of `Λ` have the property `P`, then at least `(1 - ε) |Λ|` points have
it. -/
private theorem one_sub_mul_card_le {α : Type*} {Λ : Finset α} {P : Λ → Prop} [DecidablePred P]
    {ε : ℝ} (hε : (#{v : Λ | ¬P v} : ℝ) ≤ ε * #Λ) : (1 - ε) * #Λ ≤ #{v : Λ | P v} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset Λ)) P
  rw [card_univ, Fintype.card_coe] at h
  have h' : (#{v : Λ | P v} : ℝ) + #{v : Λ | ¬P v} = #Λ := by exact_mod_cast h
  linarith

/-- A sum over `Λ` of terms at most `1`, which are at most `c` outside an exceptional set of at most
`ε |Λ|` points, is at most `(c + ε) |Λ|`. -/
private theorem sum_le_of_exceptional {α : Type*} {Λ : Finset α} {P : Λ → Prop} [DecidablePred P]
    {f : Λ → ℝ} {c ε : ℝ} (hc : 0 ≤ c) (hf : ∀ v, f v ≤ 1) (hP : ∀ v, P v → f v ≤ c)
    (hε : (#{v : Λ | ¬P v} : ℝ) ≤ ε * #Λ) : ∑ v, f v ≤ (c + ε) * #Λ := by
  calc ∑ v, f v ≤ ∑ v : Λ, (c + if ¬P v then 1 else 0) := sum_le_sum fun v _ => by
        by_cases hv : P v
        · simpa [hv] using hP v hv
        · simpa [hv] using (hf v).trans (le_add_of_nonneg_left hc)
    _ = c * #Λ + #{v : Λ | ¬P v} := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, sum_boole,
          mul_comm]
    _ ≤ (c + ε) * #Λ := by linarith

variable [Fintype ι] [DecidableEq ι]

/-- The mean number of separated pairs in `Λ`, when the point `v + z` lies in `Λ`: the vertex `v`
contributes the probability that `v` and `v + z` are not joined. -/
private theorem sum_bernProb_not_conn {Λ : Finset Γ} {z : Γ} {v w : Λ} (hw : (w : Γ) = v + z) :
    ∑ u : Λ with ((u : Λ) : Γ) = v + z,
        bernProb (fun e : Λ × ι => (q e.2 : ℝ)) {ω | ¬(on Λ s).conn ω v u} =
      1 - (on Λ s).connProb (fun e => q e.2) v w := by
  have h : ({u : Λ | ((u : Λ) : Γ) = v + z} : Finset Λ) = {w} := by
    ext u
    rw [mem_filter_univ, mem_singleton, ← hw]
    exact Subtype.ext_iff.symm
  rw [h, sum_singleton, connProb_eq_bernProb, ← bernProb_compl, Set.compl_ofPred]

/-- **Many separated pairs.** If `v + z ∈ Λ` for all but `ε |Λ|` points `v` of `Λ`, then the mean
number of separated pairs with the displacement `z` is at least `(1 - ε) |Λ| P(0 ≁ z)`. -/
private theorem mul_le_meanSeparated [Countable Γ] {Λ : Finset Γ} {P : Λ → Prop} [DecidablePred P]
    {ε : ℝ} (hε : (#{v : Λ | ¬P v} : ℝ) ≤ ε * #Λ) {z : Γ} (hz : ∀ v, P v → (v : Γ) + z ∈ Λ) :
    (1 - ε) * #Λ * (1 - (cayley s).connProb (fun e => q e.2) 0 z) ≤
      meanSeparated (.subtype (· ∈ Λ)) s (fun j => (q j : ℝ)) z := by
  calc _ ≤ #{v : Λ | P v} * (1 - (cayley s).connProb (fun e => q e.2) 0 z) :=
        mul_le_mul_of_nonneg_right (one_sub_mul_card_le hε) (sub_nonneg.2 (connProb_le_one _ _ _ _))
    _ = ∑ v : Λ with P v, (1 - (cayley s).connProb (fun e => q e.2) 0 z) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v : Λ with P v, ∑ w : Λ with ((w : Λ) : Γ) = v + z,
          bernProb (fun e : Λ × ι => (q e.2 : ℝ)) {ω | ¬(on Λ s).conn ω v w} :=
        sum_le_sum fun v hv => by
          rw [sum_bernProb_not_conn s q (w := ⟨_, hz v (mem_filter.1 hv).2⟩) rfl]
          exact sub_le_sub_left (connProb_on_le s q _ _ rfl) 1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
        sum_nonneg fun w _ => bernProb_nonneg (isBias_snd q) _

/-- **Few separated pairs.** If `v + K ⊆ Λ` for all but `ε |Λ|` points `v` of `Λ`, then the mean
number of separated pairs with the displacement `z ∈ K` is at most `(P(0 ≁ z in K) + ε) |Λ|`. -/
private theorem meanSeparated_le {K Λ : Finset Γ} (h0 : (0 : Γ) ∈ K) {z : Γ} (hz : z ∈ K)
    {P : Λ → Prop} [DecidablePred P] {ε : ℝ} (hε : (#{v : Λ | ¬P v} : ℝ) ≤ ε * #Λ)
    (hK : ∀ v, P v → ∀ k ∈ K, (v : Γ) + k ∈ Λ) :
    meanSeparated (.subtype (· ∈ Λ)) s (fun j => (q j : ℝ)) z ≤
      (1 - (on K s).connProb (fun e => q e.2) ⟨0, h0⟩ ⟨z, hz⟩ + ε) * #Λ := by
  refine sum_le_of_exceptional (P := P) (sub_nonneg.2 (connProb_le_one _ _ _ _)) (fun v => ?_)
    (fun v hv => ?_) hε
  · by_cases hv : (v : Γ) + z ∈ Λ
    · exact (sum_bernProb_not_conn s q (w := ⟨_, hv⟩) rfl).trans_le
        (sub_le_self _ (connProb_nonneg _ _ _ _))
    · refine (sum_eq_zero fun w hw => absurd w.property ?_).trans_le zero_le_one
      rwa [show (w : Γ) = v + z from (mem_filter.1 hw).2]
  · refine (sum_bernProb_not_conn s q (w := ⟨_, hK v hv _ hz⟩) rfl).trans_le ?_
    exact sub_le_sub_left (connProb_shift_ge s q h0 hz _ _ (hK v hv) rfl) 1

/-- The mean number of clusters in `Λ` is at least `κ |Λ|`, if `κ` is a lower bound of the mean
reciprocal cluster sizes of `0` in finite sets: translate `Λ` so that `v ∈ Λ` goes to `0`. -/
private theorem mul_card_le_meanClusters {κ : ℝ} (hκ : ∀ (K : Finset Γ) (h : (0 : Γ) ∈ K),
      κ ≤ (on K s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h⟩) (Λ : Finset Γ) :
    κ * #Λ ≤ (on Λ s).meanClusters fun e => (q e.2 : ℝ) := by
  rw [meanClusters_eq_sum_meanInvCard, mul_comm, ← nsmul_eq_mul, ← Fintype.card_coe Λ, ← card_univ]
  refine card_nsmul_le_sum _ _ _ fun v _ => ?_
  have hv0 : (0 : Γ) ∈ Λ.image (-(v : Γ) + ·) := mem_image.2 ⟨v, v.property, neg_add_cancel _⟩
  refine (hκ _ hv0).trans ?_
  let f : Λ ↪ Λ.image (-(v : Γ) + ·) :=
    ⟨fun w => ⟨-(v : Γ) + w, mem_image_of_mem _ w.property⟩, fun a b hab =>
      Subtype.ext (add_left_cancel (congrArg Subtype.val hab))⟩
  have hf : f v = ⟨0, hv0⟩ := Subtype.ext (neg_add_cancel _)
  have := meanInvCard_le_of_hom (G := on Λ s) (G' := on (Λ.image (-(v : Γ) + ·)) s) f
    (f.prodMap (.refl ι)) (fun e u hu => mem_members_cayleyOn_map f (fun a b j hab => by
      change -(v : Γ) + b = -(v : Γ) + a + s j
      rw [show (b : Γ) = a + s j from hab, add_assoc]) e hu) (isBias_snd q) v
  rwa [hf] at this

variable [Countable Γ]

/-- **The comparison in an almost invariant set.** Let `K` contain `0` and `y = φ (s i)`, let
`v + z ∈ Λ` for `z = s i`, for `z ∈ K` and for `z ∈ φ K`, for all but `ε |Λ|` points `v` of `Λ`, and
let `κ` be a lower bound of the mean reciprocal cluster sizes of `0` in finite sets. -/
private theorem comparison_of_almost_invariant {i : ι} {φ : Γ →+ Γ} (hφ : Function.Injective φ)
    (hfix : ∀ j ≠ i, φ (s j) = s j) (h₁ : φ (s i) ≠ s i) (h₂ : φ (s i) ≠ -s i)
    (hq : ∀ j, (q j : ℝ) < 1) {K Λ : Finset Γ} (h0 : (0 : Γ) ∈ K) (hy : φ (s i) ∈ K)
    (hΛ : Λ.Nonempty) {ε κ : ℝ}
    (hε : (#{v : Λ | ¬∀ z ∈ insert (s i) (K ∪ K.image φ), (v : Γ) + z ∈ Λ} : ℝ) ≤ ε * #Λ)
    (hκ : ∀ (K' : Finset Γ) (h : (0 : Γ) ∈ K'),
      κ ≤ (on K' s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h⟩) :
    -Real.log (1 - q i) * ((1 - ε) * (1 - (cayley s).connProb (fun e => q e.2) 0 (s i)) -
        (1 - (on K s).connProb (fun e => q e.2) ⟨0, h0⟩ ⟨φ (s i), hy⟩ + ε) +
        (1 - ε) * (q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4)) ≤
      (on K s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h0⟩ + ε - κ := by
  classical
  set P : Λ → Prop := fun v => ∀ z ∈ insert (s i) (K ∪ K.image φ), (v : Γ) + z ∈ Λ
  have hs : s i ≠ 0 := fun h => h₁ (by rw [h, map_zero])
  have hPs : ∀ v, P v → (v : Γ) + s i ∈ Λ := fun v hv => hv _ (mem_insert_self _ _)
  have hPK : ∀ v, P v → ∀ k ∈ K, (v : Γ) + k ∈ Λ := fun v hv k hk =>
    hv k (mem_insert_of_mem (mem_union_left _ hk))
  have hPφ : ∀ v, P v → ∀ k ∈ K, (v : Γ) + φ k ∈ Λ := fun v hv k hk =>
    hv _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem φ hk)))
  have hcount : ∀ z, (∀ v, P v → (v : Γ) + z ∈ Λ) →
      (1 - ε) * #Λ ≤ #{v : Λ | ∃ w : Λ, (w : Γ) = v + z} := fun z hz =>
    (one_sub_mul_card_le hε).trans (Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2
      ⟨mem_univ v, ⟨_, hz v (mem_filter.1 hv).2⟩, rfl⟩))
  have hupd : Function.update s i (φ (s i)) = φ ∘ s := by
    rw [Function.update_eq_iff]
    exact ⟨rfl, fun j hj => (hfix j hj).symm⟩
  -- the comparison inside `Λ`, and the bounds of its four terms
  have key := log_mul_meanSeparated_sub_add_le (.subtype (· ∈ Λ)) hs
    ((map_ne_zero_iff φ hφ).2 hs) h₁ h₂ (p := fun j => (q j : ℝ)) (fun j => (q j).property.1) hq
    (hcount _ hPs) (hcount _ fun v hv => hPK v hv _ hy)
  rw [hupd] at key
  have hD₁ := mul_le_meanSeparated s q hε hPs
  have hD₂ := meanSeparated_le s q h0 hy hε hPK
  have hF₀ := mul_card_le_meanClusters s q hκ Λ
  have hF₁ : (on Λ (φ ∘ s)).meanClusters (fun e => (q e.2 : ℝ)) ≤
      ((on K s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h0⟩ + ε) * #Λ := by
    rw [meanClusters_eq_sum_meanInvCard]
    exact sum_le_of_exceptional (P := P) (meanInvCard_nonneg _ (isBias_snd q) _)
      (fun v => meanInvCard_le_one _ (isBias_snd q) v)
      (fun v hv => meanInvCard_shift_le s q h0 hφ v (hPφ v hv)) hε
  have hlog : 0 ≤ -Real.log (1 - q i) := neg_nonneg.2
    (Real.log_nonpos (sub_nonneg.2 (q i).property.2) (sub_le_self _ (q i).property.1))
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 hΛ.card_pos : (0 : ℝ) < #Λ)
  calc _ = -Real.log (1 - q i) *
      ((1 - ε) * #Λ * (1 - (cayley s).connProb (fun e => q e.2) 0 (s i)) -
        (1 - (on K s).connProb (fun e => q e.2) ⟨0, h0⟩ ⟨φ (s i), hy⟩ + ε) * #Λ +
        (1 - ε) * #Λ * (q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_sub hD₁ hD₂) _) hlog
    _ ≤ _ := key
    _ ≤ _ := sub_le_sub hF₁ hF₀
    _ = _ := (sub_mul _ _ _).symm

omit [DecidableEq ι] in
/-- **The strict gap in an infinite group.** Let every finite set `K` have, for every `ε > 0`, a
finite set `Λ ≠ ∅` such that `v + K ⊆ Λ` for all but at most `ε |Λ|` points `v` of `Λ`. Let the
bonds `{g, g + s j}` be open independently with the probabilities `q j < 1`, and let `q i > 0`. If
the injective endomorphism `φ` fixes every step except `s i`, and `φ (s i) ≠ ± s i`, then

`P(0 ↔ s i) ≥ P(0 ↔ φ (s i)) + (q i / (1 - q i)) ∏ j, (1 - q j) ^ 4`.

Infinite open clusters are allowed. -/
theorem connProb_cayley_add_le
    (hΓ : ∀ (K : Finset Γ) (ε : ℝ), 0 < ε → ∃ Λ : Finset Γ, Λ.Nonempty ∧
      (#{v ∈ Λ | ¬∀ z ∈ K, v + z ∈ Λ} : ℝ) ≤ ε * #Λ)
    {i : ι} {φ : Γ →+ Γ} (hφ : Function.Injective φ) (hfix : ∀ j ≠ i, φ (s j) = s j)
    (h₁ : φ (s i) ≠ s i) (h₂ : φ (s i) ≠ -s i) (hq : ∀ j, q j < 1) (hi : 0 < q i) :
    (cayley s).connProb (fun e => q e.2) 0 (φ (s i)) +
        q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4 ≤
      (cayley s).connProb (fun e => q e.2) 0 (s i) := by
  classical
  have hq' : ∀ j, (q j : ℝ) < 1 := hq
  set τy := (cayley s).connProb (fun e => q e.2) 0 (φ (s i))
  set τi := (cayley s).connProb (fun e => q e.2) 0 (s i)
  set gap : ℝ := q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4
  set ρ : ℝ := -Real.log (1 - q i)
  have hρ : 0 < ρ := neg_pos.2 (Real.log_neg (sub_pos.2 (hq' i))
    (sub_lt_self _ (show (0 : ℝ) < q i from hi)))
  -- the infimum of the mean reciprocal cluster sizes of `0` over the finite sets
  let F : {K : Finset Γ // (0 : Γ) ∈ K} → ℝ := fun K =>
    (on K.val s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, K.property⟩
  have hbdd : BddBelow (Set.range F) :=
    ⟨0, Set.forall_mem_range.2 fun K => meanInvCard_nonneg _ (isBias_snd q) _⟩
  have : Nonempty {K : Finset Γ // (0 : Γ) ∈ K} := ⟨⟨{0}, mem_singleton_self 0⟩⟩
  have key : ∀ δ : ℝ, 0 < δ →
      ρ * ((1 - δ) * (1 - τi) - (1 - (τy - δ) + δ) + (1 - δ) * gap) ≤ 2 * δ := fun δ hδ => by
    obtain ⟨⟨K₁, hK₁0⟩, hK₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ K, F K) hδ)
    obtain ⟨K₂, hK₂⟩ := exists_connProb_on_gt s q (φ (s i)) hδ
    obtain ⟨h0, hy, hτ⟩ := hK₂ (K₁ ∪ K₂) subset_union_right
    obtain ⟨Λ, hΛ, hε⟩ := hΓ (insert (s i) ((K₁ ∪ K₂) ∪ (K₁ ∪ K₂).image φ)) δ hδ
    have hε' : (#{v : Λ | ¬∀ z ∈ insert (s i) ((K₁ ∪ K₂) ∪ (K₁ ∪ K₂).image φ),
        (v : Γ) + z ∈ Λ} : ℝ) ≤ δ * #Λ := by
      refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun v hv => ?_)
        Subtype.val_injective.injOn)) hε
      exact mem_filter.2 ⟨v.property, (mem_filter.1 hv).2⟩
    have h := comparison_of_almost_invariant s q hφ hfix h₁ h₂ hq' h0 hy hΛ hε'
      (κ := ⨅ K, F K) fun K' h => ciInf_le hbdd ⟨K', h⟩
    -- the larger set `K₁ ∪ K₂` has the smaller mean reciprocal cluster size
    have hmono : (on (K₁ ∪ K₂) s).meanInvCard (fun e => (q e.2 : ℝ)) ⟨0, h0⟩ ≤ F ⟨K₁, hK₁0⟩ := by
      have h' : ∀ k ∈ K₁, (0 : Γ) + AddMonoidHom.id Γ k ∈ K₁ ∪ K₂ := fun k hk => by
        simpa using Or.inl hk
      exact meanInvCard_shift_le s q hK₁0 (φ := AddMonoidHom.id Γ) Function.injective_id
        ⟨0, h0⟩ h'
    have hle : ρ * ((1 - δ) * (1 - τi) - (1 - (τy - δ) + δ) + (1 - δ) * gap) ≤
        ρ * ((1 - δ) * (1 - τi) - (1 - (on (K₁ ∪ K₂) s).connProb (fun e => q e.2) ⟨0, h0⟩
          ⟨φ (s i), hy⟩ + δ) + (1 - δ) * gap) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
    linarith
  -- let `δ` tend to zero
  have hcont : Continuous fun δ : ℝ =>
      2 * δ - ρ * ((1 - δ) * (1 - τi) - (1 - (τy - δ) + δ) + (1 - δ) * gap) := by fun_prop
  have hlim := ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ (hδ : δ ∈ Set.Ioi 0) => sub_nonneg.2 (key δ hδ))
  simp only [sub_zero, add_zero, one_mul, mul_zero, zero_sub, Left.nonneg_neg_iff] at hlim
  have h := nonpos_of_mul_nonpos_right hlim hρ
  linarith

end Windows

end Percolation.Network
