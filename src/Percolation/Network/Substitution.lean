/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import BernoulliCube.Product
public import Percolation.Network.Operations

/-!
# Substitution: networks in the place of edges

Source: *Monotone Functions of Independent Bits*, the chapter on the influences of a connection.

Let the hyperedges of `G` have the labels `E ⊕ K`, where the edge `k : K` has the two ends `x k` and
`y k`. In `G.substitute x y H u v` the edge `k` is replaced by its own copy of the network `H k`,
whose marked vertices `u k` and `v k` become the ends `x k` and `y k`. The hyperedges `E` stay.

* `Network.conn_substitute_inl`: the partition of the old vertices is that of `G`, if the edge `k`
  is declared open when `u k` and `v k` are joined in its copy.
* `Network.bernExp_substitute`: hence the old vertices see the network `G` in which the edge `k` is
  open with the probability that `u k` and `v k` are joined in `H k`.
* `Network.influence_substitute`: the influence of the edge `f` of the copy `k` on the connection of
  two old vertices is the influence of `k` in `G` times the influence of `f` on the connection of
  `u k` and `v k` in `H k`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V W E F K : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq K]

/-- The place of the vertex `w` of a copy: the marked vertices `u` and `v` become the old vertices
`x` and `y`, and the other ones are new vertices of the copy `k`. -/
def substVertex (x y : K → V) (u v : K → W) (k : K) (w : W) : V ⊕ K × W :=
  if w = u k then .inl (x k) else if w = v k then .inl (y k) else .inr (k, w)

/-- **Substitution.** The network in which the edge `k` between `x k` and `y k` is replaced by a
copy of the network `H k`, whose marked vertices `u k` and `v k` become `x k` and `y k`. The
hyperedges `E` of `G` stay. (The vertices `.inr (k, u k)` and `.inr (k, v k)` are isolated.) -/
def substitute (G : Network V (E ⊕ K)) (x y : K → V) (H : K → Network W F) (u v : K → W) :
    Network (V ⊕ K × W) (E ⊕ K × F) where
  members := Sum.elim (fun e => (G.members (.inl e)).image .inl)
    fun f => ((H f.1).members f.2).image (substVertex x y u v f.1)

variable (G : Network V (E ⊕ K)) (x y : K → V) (H : K → Network W F) (u v : K → W)

/-- The hyperedges that stay. -/
@[simp]
theorem members_substitute_inl (e : E) :
    (G.substitute x y H u v).members (.inl e) = (G.members (.inl e)).image .inl :=
  rfl

/-- The hyperedges of the copies. -/
@[simp]
theorem members_substitute_inr (k : K) (f : F) :
    (G.substitute x y H u v).members (.inr (k, f)) =
      ((H k).members f).image (substVertex x y u v k) :=
  rfl

variable {G x y H u v}

/-- Bond networks in the places of the edges of a bond network give a bond network. -/
theorem isBond_substitute (hG : G.IsBond) (hH : ∀ k, (H k).IsBond) :
    (G.substitute x y H u v).IsBond :=
  Sum.forall.2 ⟨fun _ => card_image_le.trans (hG _), fun f => card_image_le.trans (hH f.1 f.2)⟩

open Classical in
/-- **The old vertices after a substitution**: they are joined as in `G`, if the edge `k` counts as
open when the marked vertices are joined in its copy. -/
theorem conn_substitute_inl (hG : ∀ k, G.members (.inr k) = {x k, y k}) (huv : ∀ k, u k ≠ v k)
    (ω : E ⊕ K × F → Bool) :
    ((G.substitute x y H u v).conn ω).comap Sum.inl =
      G.conn (Sum.elim (fun e => ω (.inl e))
        fun k => decide ((H k).conn (fun f => ω (.inr (k, f))) (u k) (v k))) := by
  set D := fun k => (H k).conn (fun f => ω (.inr (k, f)))
  set C := G.conn (Sum.elim (fun e => ω (.inl e)) fun k => decide (D k (u k) (v k))) with hC
  set N := (G.substitute x y H u v).conn ω with hN
  refine le_antisymm (fun a b hab => ?_) (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
  · -- a label that is constant on the clusters of the new network
    let lab (k : K) (w : W) : Quotient C ⊕ Σ k, Quotient (D k) :=
      if D k w (u k) then .inl ⟦x k⟧ else if D k w (v k) then .inl ⟦y k⟧ else .inr ⟨k, ⟦w⟧⟩
    let ℓ : V ⊕ K × W → Quotient C ⊕ Σ k, Quotient (D k) :=
      Sum.elim (fun a => .inl ⟦a⟧) fun w => lab w.1 w.2
    have hlab (k : K) {w w' : W} (h : D k w w') : lab k w = lab k w' := by
      have h1 (z : W) : D k w z ↔ D k w' z :=
        ⟨fun hz => (D k).trans' ((D k).symm' h) hz, fun hz => (D k).trans' h hz⟩
      simp only [lab, h1, (Quotient.sound h : (⟦w⟧ : Quotient (D k)) = ⟦w'⟧)]
    have hℓ (k : K) (w : W) : ℓ (substVertex x y u v k w) = lab k w := by
      unfold substVertex
      split_ifs with h1 h2
      · simp [ℓ, lab, h1]
      · by_cases h : D k (v k) (u k)
        · have hxy : C (x k) (y k) :=
            .rel _ _ ⟨.inr k, decide_eq_true ((D k).symm' h), by simp [hG], by simp [hG]⟩
          simpa [ℓ, lab, h2, h] using Quotient.sound (C.symm' hxy)
        · simp [ℓ, lab, h2, h]
      · rfl
    have hle : N ≤ Setoid.ker ℓ := by
      refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
      rw [Setoid.ker_def]
      rcases e with e | ⟨k, f⟩
      · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
        obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
        exact congrArg Sum.inl (Quotient.sound (.rel _ _ ⟨.inl e, he, ha', hb'⟩ : C a' b'))
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
        obtain ⟨w', hw', rfl⟩ := mem_image.1 hb
        rw [hℓ, hℓ]
        exact hlab k (.rel _ _ ⟨f, he, hw, hw'⟩)
    exact Quotient.exact (Sum.inl_injective (hle hab))
  · rcases e with e | k
    · exact .rel _ _ ⟨.inl e, he, mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
    · have hle : D k ≤ N.comap (substVertex x y u v k) :=
        Setoid.eqvGen_le fun w w' ⟨f, hf, hw, hw'⟩ =>
          .rel _ _ ⟨.inr (k, f), hf, mem_image_of_mem _ hw, mem_image_of_mem _ hw'⟩
      have hxy : N (.inl (x k)) (.inl (y k)) := by
        have h := hle (of_decide_eq_true he)
        rwa [Setoid.comap_rel, substVertex, substVertex, ite_eq_left rfl,
          ite_eq_right (huv k).symm, ite_eq_left rfl] at h
      rw [hG, mem_insert, mem_singleton] at ha hb
      rw [Setoid.comap_rel]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [N.refl' _, hxy, N.symm' hxy, N.refl' _]

variable [Fintype E] [DecidableEq E] [Fintype K] [Fintype F] [DecidableEq F]

/-- **The law after a substitution.** The old vertices of `G.substitute x y H u v` see the network
`G` in which the edge `k` is open with the probability that `u k` and `v k` are joined in `H k`. -/
theorem bernExp_substitute (hG : ∀ k, G.members (.inr k) = {x k, y k}) (huv : ∀ k, u k ≠ v k)
    (p : E ⊕ K × F → ℝ) (Φ : Setoid V → ℝ) :
    bernExp p (fun ω => Φ (((G.substitute x y H u v).conn ω).comap Sum.inl)) =
      bernExp (Sum.elim (fun e => p (.inl e))
        fun k => bernProb (fun f => p (.inr (k, f))) {η | (H k).conn η (u k) (v k)})
          fun ω => Φ (G.conn ω) := by
  classical
  let D : E ⊕ K → Set (E ⊕ K × F) :=
    Sum.elim (fun e => {.inl e}) fun k => Set.range fun f => .inr (k, f)
  have hD : Pairwise (Function.onFun Disjoint D) := by
    rintro (e | k) (e' | k') h <;>
      simp only [Function.onFun, D, Sum.elim_inl, Sum.elim_inr, Set.disjoint_left] <;> aesop
  have key := bernExp_comp_of_dependsOn p (fun ω => Sum.elim (fun e => ω (.inl e))
    fun k => decide ((H k).conn (fun f => ω (.inr (k, f))) (u k) (v k))) hD (by
      rintro (e | k) ω ω' h
      · exact h _ rfl
      · exact congrArg (fun η => decide ((H k).conn η (u k) (v k)))
          (funext fun f => h _ ⟨f, rfl⟩)) fun ω => Φ (G.conn ω)
  simp only [conn_substitute_inl hG huv]
  rw [key]
  congr 1
  funext i
  rcases i with e | k
  · exact (bernExp_ite_one p fun ω => ω (.inl e) = true).symm.trans (bernExp_bit p (.inl e))
  · simp only [Sum.elim_inr, decide_eq_true_eq]
    exact bernProb_comp_embedding
      ⟨fun f => .inr (k, f), fun f f' h => (Prod.ext_iff.1 (Sum.inr_injective h)).2⟩ p
      {η | (H k).conn η (u k) (v k)}

/-- The connection of two old vertices after a substitution has the probability that it has in `G`,
if the edge `k` is open with the probability that `u k` and `v k` are joined in `H k`. -/
theorem bernProb_conn_substitute (hG : ∀ k, G.members (.inr k) = {x k, y k})
    (huv : ∀ k, u k ≠ v k) (p : E ⊕ K × F → ℝ) (a b : V) :
    bernProb p {ω | (G.substitute x y H u v).conn ω (.inl a) (.inl b)} =
      bernProb (Sum.elim (fun e => p (.inl e))
        fun k => bernProb (fun f => p (.inr (k, f))) {η | (H k).conn η (u k) (v k)})
          {ω | G.conn ω a b} :=
  bernExp_substitute hG huv p fun π => {π : Setoid V | π a b}.indicator 1 π

/-- **Influences multiply under substitution.** The influence of the edge `f` of the copy `k` on the
connection of the old vertices `a` and `b` is the influence of the edge `k` in `G` times the
influence of `f` on the connection of the marked vertices of `H k`. -/
theorem influence_substitute (hG : ∀ k, G.members (.inr k) = {x k, y k}) (huv : ∀ k, u k ≠ v k)
    (p : E ⊕ K × F → ℝ) (a b : V) (k : K) (f : F) :
    influence p ({ω | (G.substitute x y H u v).conn ω (.inl a) (.inl b)}.indicator 1)
        (.inr (k, f)) =
      influence (Sum.elim (fun e => p (.inl e))
          fun k => bernProb (fun f => p (.inr (k, f))) {η | (H k).conn η (u k) (v k)})
        ({ω | G.conn ω a b}.indicator 1) (.inr k) *
      influence (fun f => p (.inr (k, f))) ({η | (H k).conn η (u k) (v k)}.indicator 1) f := by
  set q : K → F → ℝ := fun k f => p (.inr (k, f)) with hq
  set P : E ⊕ K → ℝ := Sum.elim (fun e => p (.inl e))
    fun k => bernProb (q k) {η | (H k).conn η (u k) (v k)} with hP
  -- changing the bias of `f` in the copy `k` changes only the bias of `k` in `G`
  have key (t : ℝ) : bernExp (Function.update p (.inr (k, f)) t)
      ({ω | (G.substitute x y H u v).conn ω (.inl a) (.inl b)}.indicator 1) =
      bernExp (Function.update P (.inr k)
        (bernProb (Function.update (q k) f t) {η | (H k).conn η (u k) (v k)}))
        ({ω | G.conn ω a b}.indicator 1) := by
    refine (bernProb_conn_substitute hG huv _ a b).trans ?_
    rw [bernProb_def]
    congr 1
    funext i
    rcases i with e | k'
    · simp [hP]
    · rcases eq_or_ne k' k with rfl | hk
      · rw [Function.update_self, Sum.elim_inr]
        congr 1
        funext f'
        rcases eq_or_ne f' f with rfl | hf
        · simp
        · rw [Function.update_of_ne hf, Function.update_of_ne (by simpa using hf)]
      · rw [Function.update_of_ne (by simpa using hk), hP, Sum.elim_inr, Sum.elim_inr]
        congr 1
        funext f'
        rw [Function.update_of_ne (by simp [hk])]
  have hf (t : ℝ) := bernExp_update_bias_eq (q k)
    ({η | (H k).conn η (u k) (v k)}.indicator 1) f t
  simp only [bernExp_update_bias_eq, bernProb_def, hf] at key
  linear_combination key 1 - key 0

end Percolation.Network
