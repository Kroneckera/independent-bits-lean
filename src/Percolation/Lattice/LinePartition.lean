/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import BernoulliCube.Product
public import Percolation.Lattice.Line
public import Percolation.Lattice.PartitionLaw
public import Percolation.Law.Basic

/-!
# Marked points on the line

Mark `m + 1` sites `a 0, …, a m` of the line `ℤ`, some of which may coincide, and let `σ` list them
from left to right. Neighbouring marked points are connected independently of each other, with the
probabilities `p ^ g k`, where `g k` is the distance of the points number `k` and `k + 1` in this
list. So the law of the partition of the marked points is the law of the path network with the edges
`{σ k, σ (k + 1)}` (`Lattice.partitionLaw_line`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- The path network on the points `0, …, m` that visits them in the order `σ 0, …, σ m`. -/
def pathNetwork {m : ℕ} (σ : Fin (m + 1) → Fin (m + 1)) : Network (Fin (m + 1)) (Fin m) where
  members k := {σ k.castSucc, σ k.succ}

/-- The ends of an edge of the path network. -/
@[simp]
theorem members_pathNetwork {m : ℕ} (σ : Fin (m + 1) → Fin (m + 1)) (k : Fin m) :
    (pathNetwork σ).members k = {σ k.castSucc, σ k.succ} :=
  rfl

/-- If all edges of the path network between the places `i ≤ j` are open, then the points at these
places are connected. -/
theorem conn_pathNetwork {m : ℕ} (σ : Fin (m + 1) → Fin (m + 1)) {b : Fin m → Bool} {i j : ℕ}
    (hij : i ≤ j) (hj : j < m + 1)
    (hb : ∀ k (hk : k < m), i ≤ k → k < j → b ⟨k, hk⟩ = true) :
    (pathNetwork σ).conn b (σ ⟨i, by omega⟩) (σ ⟨j, hj⟩) := by
  induction j, hij using Nat.le_induction with
  | base => exact ((pathNetwork σ).conn b).refl' _
  | succ j hij ih =>
    refine ((pathNetwork σ).conn b).trans'
      (ih (by omega) fun k hk h₁ h₂ => hb k hk h₁ (by omega)) ?_
    exact (pathNetwork σ).conn_of_mem_members (e := ⟨j, by omega⟩) (hb j (by omega) hij (by omega))
      (by simp) (by simp)

namespace Lattice

/-- The site of the line with the coordinate `k`. -/
private def pt (k : ℤ) : Site 1 := fun _ => k

/-- A site of the line is given by its coordinate. -/
private theorem pt_apply_zero (x : Site 1) : pt (x 0) = x :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-- **Connections on the line**: two sites `x ≤ y` are connected if and only if all bonds between
them are open. -/
theorem conn_line_iff {ω : Bond 1 → Bool} {x y : Site 1} (hxy : x 0 ≤ y 0) :
    (network 1).conn ω x y ↔ ∀ k : ℤ, x 0 ≤ k → k < y 0 → ω (fun _ => k, 0) = true := by
  constructor
  · intro h k hxk hky
    by_contra hω
    -- the half-line to the left of the closed bond is a union of clusters
    have h₁ := (network 1).mem_of_conn (W := {v : Site 1 | v 0 ≤ k}) (ω := ω) ?_ h hxk
    · exact absurd h₁ (not_le.2 hky)
    · rintro ⟨v, i⟩ he a ha hak b hb
      obtain rfl := Subsingleton.elim i 0
      have hv : v 0 ≠ k := fun hv => hω <| by
        rwa [show (fun _ => k : Site 1) = v from hv ▸ pt_apply_zero v]
      rw [members_network, Finset.mem_insert, Finset.mem_singleton] at ha hb
      dsimp only at ha hb
      rw [Set.mem_ofPred_eq] at hak ⊢
      have hs : (v + step 0 : Site 1) 0 = v 0 + 1 := by simp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  · intro h
    -- walk from `x` to `y`
    have key (n : ℕ) (hn : x 0 + n ≤ y 0) : (network 1).conn ω x (pt (x 0 + n)) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, add_zero, pt_apply_zero]
      | succ n ih =>
        push_cast at hn
        refine ((network 1).conn ω).trans' (ih (by omega)) ?_
        refine (network 1).conn_of_mem_members (e := (pt (x 0 + n), 0))
          (h (x 0 + n) (by omega) (by omega)) (by simp [members_network]) ?_
        have : pt (x 0 + (n + 1 : ℕ)) = pt (x 0 + n) + step 0 := funext fun i => by
          rw [Subsingleton.elim i 0]
          simp [pt, add_assoc]
        rw [this]
        simp [members_network]
    have := key (y 0 - x 0).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel, pt_apply_zero] at this

variable {m : ℕ}

/-- The bonds between the places `k` and `k + 1` in the list of the marked points. -/
private def gapBonds (a : Fin (m + 1) → Site 1) (σ : Fin (m + 1) → Fin (m + 1)) (k : Fin m) :
    Finset (Bond 1) :=
  (Finset.Ico (a (σ k.castSucc) 0) (a (σ k.succ) 0)).image fun c => (fun _ => c, 0)

/-- Membership in `gapBonds`. -/
private theorem mem_gapBonds {a : Fin (m + 1) → Site 1} {σ : Fin (m + 1) → Fin (m + 1)}
    {k : Fin m} {c : ℤ} : ((fun _ => c, 0) : Bond 1) ∈ gapBonds a σ k ↔
      a (σ k.castSucc) 0 ≤ c ∧ c < a (σ k.succ) 0 := by
  simp only [gapBonds, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, and_true]
  exact ⟨fun ⟨c', h, hc⟩ => (congrFun hc 0 : c' = c) ▸ h, fun h => ⟨c, h, rfl⟩⟩

/-- In every configuration the partition of the marked points is that of the path network, whose
edges are open when all bonds between neighbouring marked points are open. -/
private theorem termPartition_line (a : Fin (m + 1) → Site 1) {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : Monotone fun k => a (σ k) 0) (ω : Bond 1 → Bool) :
    (network 1).termPartition a ω = (pathNetwork σ).termPartition id
      fun k => decide (∀ e ∈ gapBonds a σ k, ω e = true) := by
  set b : Fin m → Bool := fun k => decide (∀ e ∈ gapBonds a σ k, ω e = true)
  apply le_antisymm
  · -- connected marked points are connected in the path network
    have key (i j : Fin (m + 1)) (hij : i ≤ j) (h : (network 1).conn ω (a (σ i)) (a (σ j))) :
        (pathNetwork σ).conn b (σ i) (σ j) := by
      refine conn_pathNetwork σ (i := i) (j := j) hij j.isLt fun k hk hik hkj =>
        decide_eq_true fun e he => ?_
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_Ico] at hc
      refine (conn_line_iff (hσ hij)).1 h c ((hσ (a := i) ?_).trans hc.1)
        (hc.2.trans_le (hσ (b := j) ?_))
      · exact Fin.le_def.2 hik
      · exact Fin.le_def.2 hkj
    intro s t hst
    have hst' : (network 1).conn ω (a (σ (σ.symm s))) (a (σ (σ.symm t))) := by simpa using hst
    rcases le_total (σ.symm s) (σ.symm t) with h | h
    · simpa using key _ _ h hst'
    · simpa using ((pathNetwork σ).conn b).symm' (key _ _ h (((network 1).conn ω).symm' hst'))
  · -- an open edge of the path network connects marked points
    intro s t hst
    refine Setoid.eqvGen_le (s := ((network 1).conn ω).comap a) ?_ hst
    have hedge (k : Fin m) (hk : b k = true) :
        (network 1).conn ω (a (σ k.castSucc)) (a (σ k.succ)) :=
      (conn_line_iff (hσ k.castSucc_lt_succ.le)).2 fun c h₁ h₂ =>
        of_decide_eq_true hk _ (mem_gapBonds.2 ⟨h₁, h₂⟩)
    rintro x y ⟨k, hk, hx, hy⟩
    simp only [members_pathNetwork, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [Setoid.comap_rel]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ((network 1).conn ω).refl' _
    · exact hedge k hk
    · exact ((network 1).conn ω).symm' (hedge k hk)
    · exact ((network 1).conn ω).refl' _

/-- **Marked points on the line.** Let `σ` list the marked points `a 0, …, a m` of the line from
left to right. The law of their partition at the bias `p` is the law of the path network that visits
the points in this order, whose edge number `k` is open with probability `p ^ g`, where `g` is the
distance of the points number `k` and `k + 1`. -/
theorem partitionLaw_line (p : unitInterval) (a : Fin (m + 1) → Site 1)
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : Monotone fun k => a (σ k) 0) :
    partitionLaw p a = (pathNetwork σ).termLaw id
      fun k => (p : ℝ) ^ (a (σ k.succ) 0 - a (σ k.castSucc) 0).toNat := by
  classical
  funext π
  -- the bonds that matter
  let F : Finset (Bond 1) := univ.biUnion (gapBonds a σ)
  let z : (F → Bool) → Fin m → Bool := fun x k =>
    decide (∀ e : F, (e : Bond 1) ∈ gapBonds a σ k → x e = true)
  have hz (ω : Bond 1 → Bool) (k : Fin m) :
      z (F.restrict ω) k = decide (∀ e ∈ gapBonds a σ k, ω e = true) :=
    decide_eq_decide.2
      ⟨fun h e he => h ⟨e, mem_biUnion.2 ⟨k, mem_univ k, he⟩⟩ he, fun h e he => h e he⟩
  have hD : Pairwise (Function.onFun Disjoint fun k : Fin m =>
      {e : F | (e : Bond 1) ∈ gapBonds a σ k}) := by
    -- the bonds of an earlier gap lie to the left of those of a later one
    have hlt {k l : Fin m} (hkl : k < l) (e : Bond 1) (hk : e ∈ gapBonds a σ k) :
        e ∉ gapBonds a σ l := fun hl => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      have h₁ := (mem_gapBonds.1 hk).2
      have h₂ := (mem_gapBonds.1 hl).1
      have h₃ := hσ (a := k.succ) (b := l.castSucc) (Fin.succ_le_castSucc_iff.2 hkl)
      exact absurd (h₁.trans_le (h₃.trans h₂)) (lt_irrefl c)
    refine fun k l hkl => Set.disjoint_left.2 fun e hk hl => ?_
    rcases hkl.lt_or_gt with h | h
    · exact hlt h e hk hl
    · exact hlt h e hl hk
  have hdep (k : Fin m) : DependsOn (fun x => z x k) {e : F | (e : Bond 1) ∈ gapBonds a σ k} :=
    fun x y h => by
      simp only [z, decide_eq_decide]
      exact forall₂_congr fun e he => by rw [h e he]
  have hcard (k : Fin m) : bernProb (fun _ : F => (p : ℝ)) {x | z x k = true} =
      (p : ℝ) ^ (a (σ k.succ) 0 - a (σ k.castSucc) 0).toNat := by
    have hpre : F.restrict ⁻¹' {x | z x k = true} = {ω | ∀ e ∈ gapBonds a σ k, ω e = true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hz, decide_eq_true_eq]
    rw [← bernMeasure_real_restrict_preimage (fun _ => p) F, hpre, bernMeasure_forall_mem,
      prod_const, gapBonds, card_image_of_injective _ fun c c' h => ?_, Int.card_Ico]
    exact congrFun (congrArg Prod.fst h) 0
  have hevent : {ω | (network 1).termPartition a ω = π} =
      F.restrict ⁻¹' {x | (pathNetwork σ).termPartition id (z x) = π} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, termPartition_line a hσ ω]
    rw [show z (F.restrict ω) = _ from funext (hz ω)]
  rw [partitionLaw_apply, law_def, hevent, bernMeasure_real_restrict_preimage (fun _ => p) F]
  have h := bernExp_comp_of_dependsOn (fun _ : F => (p : ℝ)) z hD hdep
    ({b | (pathNetwork σ).termPartition id b = π}.indicator 1)
  simp only [hcard] at h
  exact h

end Lattice

end Percolation
