/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.PortObs
public import BernoulliCube.Conditioning
public import BernoulliCube.Influence
public import Percolation.Network.Deletion

/-!
# Observable events of a port triple

Indicators distinguish the three pair connections, pure pairs, the union of guard events and the
marks that reach a different port. Guard and split means condition on the ordinary observations.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

section SingleEdge

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- A vertex `x` hits `G.members e` in configuration `ω` iff `G.members e` meets `G.cluster ω {x}`.
-/
theorem not_disjoint_members_cluster_iff (ω : E → Bool) (e : E) (x : V) :
    ¬Disjoint (G.members e) (G.cluster ω {x}) ↔ ∃ w ∈ G.members e, G.conn ω x w := by
  classical
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨w, hwe, hwc⟩
    exact ⟨w, hwe, G.mem_cluster_singleton.1 hwc⟩
  · rintro ⟨w, hwe, hxw⟩
    exact ⟨w, hwe, G.mem_cluster_singleton.2 hxw⟩

/-- **Single-edge opening connectivity**: opening hyperedge `e` in configuration `ω` connects `x`
and `y` iff they are already connected in `ω` or both of their `ω`-clusters meet `G.members e`. -/
theorem conn_update_true_iff [DecidableEq E] (ω : E → Bool) (e : E) (x y : V) :
    G.conn (Function.update ω e true) x y ↔
      G.conn ω x y ∨
        (¬Disjoint (G.members e) (G.cluster ω {x}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {y})) := by
  rw [G.conn_update_true_eq_sup, Setoid.sup_block_iff, not_disjoint_members_cluster_iff,
    not_disjoint_members_cluster_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun _ => and_congr Iff.rfl (Setoid.comm' _)

/-- Deleting edges touching a disjoint cluster `G.cluster ω U` does not change connectivity
within `G.cluster ω B`. -/
theorem conn_avoid_iff_of_disjoint_cluster [DecidableEq V] (ω : E → Bool) {U B : Finset V}
    (hdisj : Disjoint U (G.cluster ω B)) {x : V} (hx : x ∈ G.cluster ω B) (y : V) :
    G.conn (G.avoid (G.cluster ω U) ω) x y ↔ G.conn ω x y := by
  exact G.conn_avoid_iff_of_subset_cluster (Finset.Subset.refl (G.cluster ω U))
    (Finset.disjoint_left.mp (G.disjoint_cluster_iff.mpr hdisj).symm hx)

end SingleEdge

variable {V E : Type*}

open scoped Classical in
/-- Indicator that some pair of the triple `(u₁, u₂, u₃)` is connected (`R_i`). -/
noncomputable def indTripleSome (G : Network V E) (u₁ u₂ u₃ : V) (ω : E → Bool) : ℝ :=
  if G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃ then 1 else 0

open scoped Classical in
/-- Indicator of the guard `u₁ ∼ u₂` (`G_i`). -/
noncomputable def indTripleGuard (G : Network V E) (u₁ u₂ : V) (ω : E → Bool) : ℝ :=
  if G.conn ω u₁ u₂ then 1 else 0

open scoped Classical in
/-- Indicator of the pure pair omitting `u₂` (`u₁ ∼ u₃ ∧ u₁ ≁ u₂`, `X_2`). -/
noncomputable def indTriplePure2 (G : Network V E) (u₁ u₂ u₃ : V) (ω : E → Bool) : ℝ :=
  if G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂ then 1 else 0

open scoped Classical in
/-- Indicator of the pure pair omitting `u₃` (`u₁ ∼ u₂ ∧ u₁ ≁ u₃`, `X_3`). -/
noncomputable def indTriplePure3 (G : Network V E) (u₁ u₂ u₃ : V) (ω : E → Bool) : ℝ :=
  if G.conn ω u₁ u₂ ∧ ¬G.conn ω u₁ u₃ then 1 else 0

open scoped Classical in
/-- Indicator of a split triple (`R_i = 1` without all three connected). -/
noncomputable def indTripleSplit (G : Network V E) (u₁ u₂ u₃ : V) (ω : E → Bool) : ℝ :=
  if (G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃) ∧
      ¬(G.conn ω u₁ u₂ ∧ G.conn ω u₁ u₃) then 1 else 0

open scoped Classical in
/-- A new connection at a triple whose mark is touched is the union of two cluster hits. -/
theorem indTripleSome_open_sub [Fintype V] [DecidableEq E] (G : Network V E) (e : E)
    (u₁ u₂ u₃ : V) (ω : E → Bool) (hm1 : ¬Disjoint (G.members e) (G.cluster ω {u₁})) :
    let sep3 := ¬(G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃)
    let hit (v : V) := ¬Disjoint (G.members e) (G.cluster ω {v})
    indTripleSome G u₁ u₂ u₃ (Function.update ω e true) - indTripleSome G u₁ u₂ u₃ ω =
      (if sep3 ∧ hit u₂ then 1 else 0) + (if sep3 ∧ hit u₃ then 1 else 0) -
        (if sep3 ∧ hit u₂ ∧ hit u₃ then 1 else 0) := by
  intro sep3 hit
  change hit u₁ at hm1
  unfold indTripleSome
  by_cases hs : sep3
  · have h12 : ¬G.conn ω u₁ u₂ := fun h => hs (.inl h)
    have h13 : ¬G.conn ω u₁ u₃ := fun h => hs (.inr (.inl h))
    have h23 : ¬G.conn ω u₂ u₃ := fun h => hs (.inr (.inr h))
    have h12' : G.conn (Function.update ω e true) u₁ u₂ ↔ hit u₂ := by
      rw [conn_update_true_iff G]; simp [h12, hm1, hit]
    have h13' : G.conn (Function.update ω e true) u₁ u₃ ↔ hit u₃ := by
      rw [conn_update_true_iff G]; simp [h13, hm1, hit]
    have h23' : G.conn (Function.update ω e true) u₂ u₃ ↔ hit u₂ ∧ hit u₃ := by
      rw [conn_update_true_iff G]; simp [h23, hit]
    by_cases hu2 : hit u₂ <;> by_cases hu3 : hit u₃ <;>
      simp [hs, h12, h13, h23, h12', h13', h23', hu2, hu3]
  · have hsome : G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃ := by
      dsimp only [sep3] at hs; push Not at hs; exact hs
    have hle : ω ≤ Function.update ω e true := fun f => by
      by_cases hf : f = e
      · subst hf; simp
      · simp [Function.update_of_ne hf]
    have hsome' : G.conn (Function.update ω e true) u₁ u₂ ∨
        G.conn (Function.update ω e true) u₁ u₃ ∨
        G.conn (Function.update ω e true) u₂ u₃ :=
      hsome.elim (fun a => .inl (G.conn_mono hle a))
        (fun a => a.elim (fun c => .inr (.inl (G.conn_mono hle c)))
          (fun c => .inr (.inr (G.conn_mono hle c))))
    simp [hs, hsome, hsome']

variable {m : ℕ} {T : Type*} [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

/-- Guard indicator `G_i(ω) = 1_{B_i ∼ A_i}`. -/
noncomputable def indGuard (i : Fin m) (ω : E → Bool) : ℝ :=
  indTripleGuard G (f (pt.B i)) (f (pt.A i)) ω

/-- Some-pair indicator `R_i(ω)` for port triple `i`. -/
noncomputable def indSome (i : Fin m) (ω : E → Bool) : ℝ :=
  indTripleSome G (f (pt.B i)) (f (pt.A i)) (f (pt.C i)) ω

/-- Split-triple indicator for port `i`. -/
noncomputable def indSplit (i : Fin m) (ω : E → Bool) : ℝ :=
  indTripleSplit G (f (pt.B i)) (f (pt.A i)) (f (pt.C i)) ω

/-- Pure pair omitting the socket of port `i`. -/
noncomputable def indPure2 (i : Fin m) (ω : E → Bool) : ℝ :=
  indTriplePure2 G (f (pt.B i)) (f (pt.A i)) (f (pt.C i)) ω

/-- Pure pair omitting the witness of port `i`. -/
noncomputable def indPure3 (i : Fin m) (ω : E → Bool) : ℝ :=
  indTriplePure3 G (f (pt.B i)) (f (pt.A i)) (f (pt.C i)) ω

open scoped Classical in
/-- Hit indicator `I_i(ω)`: `B_i` reaches `A_i` or another mark `B_k` (`k ≠ i`). -/
noncomputable def indHit (i : Fin m) (ω : E → Bool) : ℝ :=
  if G.conn ω (f (pt.B i)) (f (pt.A i)) ∨
      ∃ k : Fin m, k ≠ i ∧ G.conn ω (f (pt.B i)) (f (pt.B k)) then 1 else 0

open scoped Classical in
/-- Union of hit indicators `J'(ω) = ⋁_i I_i(ω)`. -/
noncomputable def indJ' (ω : E → Bool) : ℝ :=
  if ∃ i : Fin m, G.conn ω (f (pt.B i)) (f (pt.A i)) ∨
      ∃ k : Fin m, k ≠ i ∧ G.conn ω (f (pt.B i)) (f (pt.B k)) then 1 else 0

open scoped Classical in
/-- Union of guard indicators `J(ω) = ⋁_i G_i(ω)`. -/
noncomputable def indJ (ω : E → Bool) : ℝ :=
  if ∃ i : Fin m, G.conn ω (f (pt.B i)) (f (pt.A i)) then 1 else 0

/-- Conditional guard mean `m_i(S, v) = E[G_i | S, v]`. -/
noncomputable def guardMean (S : Finset E) (v : E → Bool) (i : Fin m) : ℝ :=
  condOn p S (indGuard pt G f i) v

/-- Conditional split mean `E[split_i | S, v]`. -/
noncomputable def splitMean (S : Finset E) (v : E → Bool) (i : Fin m) : ℝ :=
  condOn p S (indSplit pt G f i) v

/-- Pinning the queried bit to true evaluates the observable on the open branch. -/
theorem bernExp_open_branch (p : E → ℝ) (e : E) (f : (E → Bool) → ℝ) :
    bernExp (Function.update p e 1) f = bernExp p fun ω => f (Function.update ω e true) := by
  rw [bernExp_split _ f e, Function.update_self, one_mul, sub_self, zero_mul, add_zero,
    bernExp_update_bias]

omit [Fintype E] [DecidableEq E] in
/-- Every `indGuard` is monotone and `[0, 1]`-valued. -/
theorem monotone_indGuard (i : Fin m) : Monotone (indGuard pt G f i) := fun ω₁ ω₂ hω => by
  unfold indGuard indTripleGuard
  by_cases h : G.conn ω₁ (f (pt.B i)) (f (pt.A i))
  · rw [ite_eq_left h, ite_eq_left (G.conn_mono hω h)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] in
/-- Every guard is unit-interval valued. -/
theorem indGuard_mem_Icc (i : Fin m) (ω : E → Bool) :
    indGuard pt G f i ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold indGuard indTripleGuard; split_ifs <;> norm_num

end Percolation.SiteTrigger
