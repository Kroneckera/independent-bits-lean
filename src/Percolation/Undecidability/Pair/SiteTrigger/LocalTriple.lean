/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.Indicators
public import BernoulliCube.Biases
public import BernoulliCube.Pinned
public import Percolation.Elimination.Transfer
public import Percolation.Network.Deletion
public import Mathlib.Tactic.LinearCombination

/-!
# The local triple jump inequality

We bound the squared change of the probability of a first connection by pure-pair and guard
energies. The algebra uses the unnormalized masses of the disjoint clusters. A second estimate
compares a union hit with the mark under exploration. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

section LocalTriple

variable {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]

/-- `{0, 1}` indicator monotonicity from implication. -/
private lemma ind_le_ind {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h hp]
  · by_cases hq : Q <;> simp [hp, hq]

open scoped Classical in
/-- Local BHK negative correlation of one isolated terminal `u` with the pair `{u₁, w}` in a
triple `{u₁, u, w}`: `(-Δ q_u) * z0 ≤ (z0 + x0) * dh_u`. -/
private theorem localTriple_neg_corr (G : Network V E) {p0 : E → ℝ} (hp0 : IsBias p0) {e : E}
    (u₁ u w : V)
    (hmeet : ∀ ω, bernWeight p0 ω ≠ 0 → ¬Disjoint (G.members e) (G.cluster ω {u₁})) :
    let sep3 (ω : E → Bool) : Prop := ¬(G.conn ω u₁ u ∨ G.conn ω u₁ w ∨ G.conn ω u w)
    let hit (v : V) (ω : E → Bool) : Prop := ¬Disjoint (G.members e) (G.cluster ω {v})
    let z0 := bernExp p0 fun ω => if sep3 ω then (1 : ℝ) else 0
    let z1 := bernExp (Function.update p0 e 1) fun ω => if sep3 ω then (1 : ℝ) else 0
    let x0 := bernExp p0 fun ω => if G.conn ω u₁ w ∧ ¬G.conn ω u₁ u then (1 : ℝ) else 0
    let x1 := bernExp (Function.update p0 e 1) fun ω =>
      if G.conn ω u₁ w ∧ ¬G.conn ω u₁ u then (1 : ℝ) else 0
    let dhu := bernExp p0 fun ω => if sep3 ω ∧ hit u ω then (1 : ℝ) else 0
    ((z0 + x0) - (z1 + x1)) * z0 ≤ (z0 + x0) * dhu := by
  dsimp only
  let sep3 (ω : E → Bool) : Prop := ¬(G.conn ω u₁ u ∨ G.conn ω u₁ w ∨ G.conn ω u w)
  let hit (v : V) (ω : E → Bool) : Prop := ¬Disjoint (G.members e) (G.cluster ω {v})
  set z0 := bernExp p0 fun ω => if sep3 ω then (1 : ℝ) else 0
  set z1 := bernExp (Function.update p0 e 1) fun ω => if sep3 ω then (1 : ℝ) else 0
  set x0 := bernExp p0 fun ω => if G.conn ω u₁ w ∧ ¬G.conn ω u₁ u then (1 : ℝ) else 0
  set x1 := bernExp (Function.update p0 e 1) fun ω =>
    if G.conn ω u₁ w ∧ ¬G.conn ω u₁ u then (1 : ℝ) else 0
  set dhu := bernExp p0 fun ω => if sep3 ω ∧ hit u ω then (1 : ℝ) else 0
  have hdisj_iff : ∀ ω, Disjoint {u} (G.cluster ω {u₁, w}) ↔
      ¬G.conn ω u₁ u ∧ ¬G.conn ω w u := fun ω => by
    simp only [Finset.disjoint_singleton_left, G.mem_cluster, mem_insert, mem_singleton,
      not_exists, not_and]
    exact ⟨fun h => ⟨h u₁ (.inl rfl), h w (.inr rfl)⟩,
           fun ⟨h1, h2⟩ v hv => hv.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
  have hsep3_iff : ∀ ω, sep3 ω ↔ Disjoint {u} (G.cluster ω {u₁, w}) ∧ ¬G.conn ω u₁ w := fun ω => by
    rw [hdisj_iff ω]; dsimp only [sep3]
    constructor
    · intro h
      exact ⟨⟨fun a => h (.inl a), fun a => h (.inr (.inr ((G.conn ω).symm' a)))⟩,
             fun a => h (.inr (.inl a))⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ (a | a | a)
      · exact h1 a
      · exact h3 a
      · exact h2 ((G.conn ω).symm' a)
  have hdisj_split : ∀ ω, Disjoint {u} (G.cluster ω {u₁, w}) ↔
      sep3 ω ∨ (G.conn ω u₁ w ∧ ¬G.conn ω u₁ u) := fun ω => by
    rw [hsep3_iff ω]
    constructor
    · intro hd
      by_cases h1w : G.conn ω u₁ w
      · exact .inr ⟨h1w, (hdisj_iff ω |>.1 hd).1⟩
      · exact .inl ⟨hd, h1w⟩
    · rintro (⟨hd, _⟩ | ⟨h1w, hn1u⟩)
      · exact hd
      · exact (hdisj_iff ω).2 ⟨hn1u, fun hwu => hn1u ((G.conn ω).trans' h1w hwu)⟩
  let hitF : Finset V → ℝ := fun C => if ¬Disjoint (G.members e) C then 1 else 0
  let noConn1w : Finset V → ℝ := fun C =>
    bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ w then 1 else 0
  have hhitF_mono : Monotone hitF := fun C₁ C₂ hC =>
    ind_le_ind fun h1 hd2 => h1 (Disjoint.mono_right hC hd2)
  have hnoConn_mono : Monotone noConn1w := fun C₁ C₂ hC =>
    bernExp_mono hp0 fun ω =>
      ind_le_ind fun h1 h2 => h1 (G.conn_mono (G.avoid_anti hC ω) h2)
  have havoid_eq : G.avoidProb p0 {u} {u₁, w} = z0 + x0 := by
    rw [Network.avoidProb_apply]; dsimp only [z0, x0]; rw [← bernExp_add]
    refine bernExp_congr p0 fun ω => ?_
    have hsp := hdisj_split ω
    by_cases h1 : sep3 ω
    · have h2 : ¬(G.conn ω u₁ w ∧ ¬G.conn ω u₁ u) := fun ⟨hw, _⟩ => ((hsep3_iff ω).1 h1).2 hw
      have hd : Disjoint {u} (G.cluster ω {u₁, w}) := hsp.2 (.inl h1)
      simp only [hd, h1, h2, ↓reduceIte, add_zero]
    · by_cases h2 : G.conn ω u₁ w ∧ ¬G.conn ω u₁ u
      · have hd : Disjoint {u} (G.cluster ω {u₁, w}) := hsp.2 (.inr h2)
        rw [ite_eq_left hd, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hd : ¬Disjoint {u} (G.cluster ω {u₁, w}) := fun h => (hsp.1 h).elim h1 h2
        simp only [hd, h1, h2, ↓reduceIte, add_zero]
  have hnoConn_rw : G.rootedWeight p0 {u} {u₁, w} noConn1w = z0 := by
    have hf := G.rootedWeight_mul_fresh p0 {u} {u₁, w} (fun _ => 1)
      (fun _ ω => if ¬G.conn ω u₁ w then (1 : ℝ) else 0)
    simp only [one_mul] at hf
    change G.rootedWeight p0 {u} {u₁, w} (fun C =>
      bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ w then (1 : ℝ) else 0) = z0
    rw [hf]
    refine bernExp_congr p0 fun ω => ?_
    by_cases hd : Disjoint {u} (G.cluster ω {u₁, w})
    · have hu1B : u₁ ∈ G.cluster ω {u₁, w} :=
        G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
      have h1 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B w
      by_cases hc : G.conn ω u₁ w
      · have hs : ¬sep3 ω := fun h => ((hsep3_iff ω).1 h).2 hc
        simp only [hd, h1, hc, hs, not_true_eq_false, ↓reduceIte]
      · have hs : sep3 ω := (hsep3_iff ω).2 ⟨hd, hc⟩
        simp only [hd, h1, hc, hs, not_false_eq_true, ↓reduceIte]
    · have hn : ¬sep3 ω := fun h => hd ((hsep3_iff ω).1 h).1
      simp only [hd, hn, ↓reduceIte]
  have hprod_rw : G.rootedWeight p0 {u} {u₁, w} (fun C => hitF C * noConn1w C) = dhu := by
    have hf := G.rootedWeight_mul_fresh p0 {u} {u₁, w} hitF
      (fun _ ω => if ¬G.conn ω u₁ w then (1 : ℝ) else 0)
    change G.rootedWeight p0 {u} {u₁, w} (fun C => hitF C *
      bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ w then (1 : ℝ) else 0) = dhu
    rw [hf]
    refine bernExp_congr p0 fun ω => ?_
    by_cases hd : Disjoint {u} (G.cluster ω {u₁, w})
    · have hu1B : u₁ ∈ G.cluster ω {u₁, w} :=
        G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
      have h1 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B w
      dsimp only [hitF, hit]
      by_cases hc : G.conn ω u₁ w
      · have hs : ¬sep3 ω := fun h => ((hsep3_iff ω).1 h).2 hc
        simp only [hd, h1, hc, hs, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
      · have hs : sep3 ω := (hsep3_iff ω).2 ⟨hd, hc⟩
        by_cases hhit : ¬Disjoint (G.members e) (G.cluster ω {u})
        · simp only [hd, h1, hc, hs, hhit, not_false_eq_true, and_self, ↓reduceIte, mul_one]
        · simp only [hd, h1, hc, hs, hhit, not_false_eq_true, and_false, ↓reduceIte, zero_mul]
    · have hn : ¬sep3 ω := fun h => hd ((hsep3_iff ω).1 h).1
      simp only [hd, hn, false_and, ↓reduceIte]
  have hhit_rw : G.rootedWeight p0 {u} {u₁, w} hitF = (z0 + x0) - (z1 + x1) := by
    have hq1_eq : z1 + x1 = bernExp p0 fun ω =>
        if Disjoint {u} (G.cluster ω {u₁, w}) ∧ ¬hit u ω then (1 : ℝ) else 0 := by
      dsimp only [z1, x1]
      rw [bernExp_open_branch p0 e, bernExp_open_branch p0 e, ← bernExp_add]
      refine bernExp_congr_of_pinned fun ω h0 h1 => ?_
      have hw : bernWeight p0 ω ≠ 0 := bernWeight_ne_zero_iff.mpr fun i => ⟨h0 i, h1 i⟩
      have hm1 : hit u₁ ω := hmeet ω hw
      set ω' := Function.update ω e true
      have hiff_upd : Disjoint {u} (G.cluster ω' {u₁, w}) ↔
          Disjoint {u} (G.cluster ω {u₁, w}) ∧ ¬hit u ω := by
        rw [hdisj_iff ω', hdisj_iff ω, conn_update_true_iff G, conn_update_true_iff G]
        dsimp only [hit] at hm1 ⊢
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨fun a => h1 (.inl a), fun a => h2 (.inl a)⟩, fun hu => h1 (.inr ⟨hm1, hu⟩)⟩
        · rintro ⟨⟨h1, h2⟩, hnu⟩
          exact ⟨fun h => h.elim h1 (fun ⟨_, hu⟩ => hnu hu),
                 fun h => h.elim h2 (fun ⟨_, hu⟩ => hnu hu)⟩
      have hsp' := hdisj_split ω'
      by_cases hd' : Disjoint {u} (G.cluster ω' {u₁, w})
      · have h1 := hiff_upd.1 hd'
        rcases hsp'.1 hd' with hsep' | hpure'
        · have hnp : ¬(G.conn ω' u₁ w ∧ ¬G.conn ω' u₁ u) :=
            fun ⟨hw', _⟩ => ((hsep3_iff ω').1 hsep').2 hw'
          rw [ite_eq_left hsep', ite_eq_right hnp, ite_eq_left h1, add_zero]
        · have hns : ¬sep3 ω' := fun hs => ((hsep3_iff ω').1 hs).2 hpure'.1
          rw [ite_eq_right hns, ite_eq_left hpure', ite_eq_left h1, zero_add]
      · have hn1 : ¬(Disjoint {u} (G.cluster ω {u₁, w}) ∧ ¬hit u ω) := fun h => hd' (hiff_upd.2 h)
        have hns : ¬sep3 ω' := fun hs => hd' (hsp'.2 (.inl hs))
        have hnp : ¬(G.conn ω' u₁ w ∧ ¬G.conn ω' u₁ u) := fun hp => hd' (hsp'.2 (.inr hp))
        simp only [hn1, hns, hnp, ↓reduceIte, add_zero]
    rw [← havoid_eq, Network.avoidProb_apply, hq1_eq, Network.rootedWeight_apply, ← bernExp_sub]
    refine bernExp_congr p0 fun ω => ?_
    dsimp only [hitF, hit]
    by_cases hd : Disjoint {u} (G.cluster ω {u₁, w}) <;>
      by_cases hh : ¬Disjoint (G.members e) (G.cluster ω {u}) <;> simp [hh]
  have hbhk := G.rootedWeight_mul_le hp0 {u} {u₁, w} hhitF_mono hnoConn_mono
  rw [hhit_rw, hnoConn_rw, havoid_eq, hprod_rw] at hbhk
  exact hbhk

open scoped Classical in
/-- Local BHK double-hit `db * z0 ≤ dh2 * (dh3 + x2_0)`. -/
private theorem localTriple_double_hit (G : Network V E) {p0 : E → ℝ} (hp0 : IsBias p0) (e : E)
    (u₁ u₂ u₃ : V) :
    let sep3 (ω : E → Bool) : Prop := ¬(G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃)
    let hit (v : V) (ω : E → Bool) : Prop := ¬Disjoint (G.members e) (G.cluster ω {v})
    let z0 := bernExp p0 fun ω => if sep3 ω then (1 : ℝ) else 0
    let x2 := bernExp p0 fun ω => if G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂ then (1 : ℝ) else 0
    let dh2 := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω then (1 : ℝ) else 0
    let dh3 := bernExp p0 fun ω => if sep3 ω ∧ hit u₃ ω then (1 : ℝ) else 0
    let db := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω ∧ hit u₃ ω then (1 : ℝ) else 0
    0 < z0 → db * z0 ≤ dh2 * (dh3 + x2) := by
  dsimp only
  intro hz0
  let sep3 (ω : E → Bool) : Prop := ¬(G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃)
  let hit (v : V) (ω : E → Bool) : Prop := ¬Disjoint (G.members e) (G.cluster ω {v})
  set z0 := bernExp p0 fun ω => if sep3 ω then (1 : ℝ) else 0
  set x2 := bernExp p0 fun ω => if G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂ then (1 : ℝ) else 0
  set dh2 := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω then (1 : ℝ) else 0
  set dh3 := bernExp p0 fun ω => if sep3 ω ∧ hit u₃ ω then (1 : ℝ) else 0
  set db := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω ∧ hit u₃ ω then (1 : ℝ) else 0
  have hdisj2 : ∀ ω, Disjoint {u₂} (G.cluster ω {u₁, u₃}) ↔
      sep3 ω ∨ (G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂) := fun ω => by
    have hdisj_iff : Disjoint {u₂} (G.cluster ω {u₁, u₃}) ↔
        ¬G.conn ω u₁ u₂ ∧ ¬G.conn ω u₃ u₂ := by
      simp only [Finset.disjoint_singleton_left, G.mem_cluster, mem_insert, mem_singleton,
        not_exists, not_and]
      exact ⟨fun h => ⟨h u₁ (.inl rfl), h u₃ (.inr rfl)⟩,
             fun ⟨h1, h2⟩ v hv => hv.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
    rw [hdisj_iff]; dsimp only [sep3]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h13 : G.conn ω u₁ u₃
      · exact .inr ⟨h13, h1⟩
      · exact .inl fun h => h.elim h1 (fun h' => h'.elim h13 (fun h23 => h2 ((G.conn ω).symm' h23)))
    · rintro (hs | ⟨h13, hn12⟩)
      · exact ⟨fun h => hs (.inl h), fun h => hs (.inr (.inr ((G.conn ω).symm' h)))⟩
      · exact ⟨hn12, fun h32 => hn12 ((G.conn ω).trans' h13 h32)⟩
  let hitF2 : Finset V → ℝ := fun C => if ¬Disjoint (G.members e) C then 1 else 0
  let hit3Or13 : Finset V → ℝ := fun C =>
    bernExp p0 fun ω =>
      if G.conn (G.avoid C ω) u₁ u₃ ∨
          ¬Disjoint (G.members e) (G.cluster (G.avoid C ω) {u₃}) then 1 else 0
  let noHit3Or13 : Finset V → ℝ := fun C => 1 - hit3Or13 C
  let noConn13 : Finset V → ℝ := fun C =>
    bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ u₃ then 1 else 0
  have hhitF2_mono : Monotone hitF2 := fun C₁ C₂ hC =>
    ind_le_ind fun h1 hd2 => h1 (Disjoint.mono_right hC hd2)
  have hnoHit3_mono : Monotone noHit3Or13 := fun C₁ C₂ hC =>
    sub_le_sub_left (bernExp_mono hp0 fun ω => ind_le_ind fun h1 =>
      h1.elim (fun hc => .inl (G.conn_mono (G.avoid_anti hC ω) hc))
        (fun hh => .inr fun hd =>
          hh (Disjoint.mono_right (G.cluster_mono (G.avoid_anti hC ω) {u₃}) hd))) 1
  have hnoConn_mono : Monotone noConn13 := fun C₁ C₂ hC =>
    bernExp_mono hp0 fun ω => ind_le_ind fun h1 h2 => h1 (G.conn_mono (G.avoid_anti hC ω) h2)
  have havoid2 : G.avoidProb p0 {u₂} {u₁, u₃} = z0 + x2 := by
    rw [Network.avoidProb_apply]; dsimp only [z0, x2]; rw [← bernExp_add]
    refine bernExp_congr p0 fun ω => ?_
    have hsp := hdisj2 ω
    by_cases h1 : sep3 ω
    · have h2 : ¬(G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂) := fun ⟨h13, _⟩ => h1 (.inr (.inl h13))
      have hd : Disjoint {u₂} (G.cluster ω {u₁, u₃}) := hsp.2 (.inl h1)
      simp only [hd, h1, h2, ↓reduceIte, add_zero]
    · by_cases h2 : G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂
      · have hd : Disjoint {u₂} (G.cluster ω {u₁, u₃}) := hsp.2 (.inr h2)
        rw [ite_eq_left hd, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hd : ¬Disjoint {u₂} (G.cluster ω {u₁, u₃}) := fun h => (hsp.1 h).elim h1 h2
        simp only [hd, h1, h2, ↓reduceIte, add_zero]
  have hbhk1 := G.rootedWeight_mul_le hp0 {u₂} {u₁, u₃} hhitF2_mono hnoHit3_mono
  have hrw_no : G.rootedWeight p0 {u₂} {u₁, u₃} noHit3Or13 =
      G.avoidProb p0 {u₂} {u₁, u₃} - G.rootedWeight p0 {u₂} {u₁, u₃} hit3Or13 := by
    have h1 := Network.rootedWeight_sub G p0 {u₂} {u₁, u₃} (fun _ => 1) hit3Or13
    have h2 : G.rootedWeight p0 {u₂} {u₁, u₃} (fun _ => 1) = G.avoidProb p0 {u₂} {u₁, u₃} := rfl
    rw [h2] at h1; exact h1
  have hrw_mul : G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * noHit3Or13 C) =
      G.rootedWeight p0 {u₂} {u₁, u₃} hitF2 -
        G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * hit3Or13 C) := by
    have : (fun C => hitF2 C * noHit3Or13 C) = fun C => hitF2 C - hitF2 C * hit3Or13 C :=
      funext fun C => by dsimp only [noHit3Or13]; ring
    rw [this, Network.rootedWeight_sub]
  rw [hrw_no, hrw_mul] at hbhk1
  have hcov_ineq : (z0 + x2) * G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * hit3Or13 C) ≤
      G.rootedWeight p0 {u₂} {u₁, u₃} hitF2 * G.rootedWeight p0 {u₂} {u₁, u₃} hit3Or13 := by
    rw [← havoid2]; linarith
  have hhit3_val : G.rootedWeight p0 {u₂} {u₁, u₃} hit3Or13 = dh3 + x2 := by
    have hf := G.rootedWeight_mul_fresh p0 {u₂} {u₁, u₃} (fun _ => 1)
      (fun _ ω => if G.conn ω u₁ u₃ ∨ ¬Disjoint (G.members e) (G.cluster ω {u₃})
        then (1 : ℝ) else 0)
    simp only [one_mul] at hf
    change G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => bernExp p0 fun ω =>
      if G.conn (G.avoid C ω) u₁ u₃ ∨
        ¬Disjoint (G.members e) (G.cluster (G.avoid C ω) {u₃}) then (1 : ℝ) else 0) = dh3 + x2
    rw [hf]; dsimp only [dh3, x2, hit]; rw [← bernExp_add]
    refine bernExp_congr p0 fun ω => ?_
    by_cases hd : Disjoint {u₂} (G.cluster ω {u₁, u₃})
    · have hu1B : u₁ ∈ G.cluster ω {u₁, u₃} :=
        G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
      have hc13 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B u₃
      have hcl3 := G.cluster_avoid_cluster {u₃} _ ω
        ((G.disjoint_cluster_comm.mp hd).mono_left (by simp))
      rcases (hdisj2 ω).1 hd with hsep | ⟨h13, hn12⟩
      · have h13 : ¬G.conn ω u₁ u₃ := fun h => hsep (.inr (.inl h))
        have hnp : ¬(G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂) := fun ⟨h, _⟩ => h13 h
        by_cases hh3 : ¬Disjoint (G.members e) (G.cluster ω {u₃})
        · rw [ite_eq_left hd, ite_eq_left (Or.inr (hcl3.symm ▸ hh3)),
          ite_eq_left ⟨hsep, hh3⟩, ite_eq_right hnp, add_zero]
        · rw [ite_eq_left hd, ite_eq_right (fun h => h.elim (fun h1 => h13 (hc13.1 h1))
            (fun h2 => hh3 (hcl3 ▸ h2))), ite_eq_right (fun h => hh3 h.2),
              ite_eq_right hnp, add_zero]
      · have hns : ¬sep3 ω := fun hs => hs (.inr (.inl h13))
        rw [ite_eq_left hd, ite_eq_left (Or.inl (hc13.2 h13)), ite_eq_right (fun h => hns h.1),
          ite_eq_left ⟨h13, hn12⟩, zero_add]
    · have hns : ¬sep3 ω := fun hs => hd ((hdisj2 ω).2 (.inl hs))
      have hnp : ¬(G.conn ω u₁ u₃ ∧ ¬G.conn ω u₁ u₂) := fun hp => hd ((hdisj2 ω).2 (.inr hp))
      simp only [hd, hns, hnp, false_and, ↓reduceIte, add_zero]
  have hdb_ge : db ≤ G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * hit3Or13 C) := by
    have hf := G.rootedWeight_mul_fresh p0 {u₂} {u₁, u₃} hitF2
      (fun _ ω => if G.conn ω u₁ u₃ ∨ ¬Disjoint (G.members e) (G.cluster ω {u₃})
        then (1 : ℝ) else 0)
    change db ≤ G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * bernExp p0 fun ω =>
      if G.conn (G.avoid C ω) u₁ u₃ ∨
        ¬Disjoint (G.members e) (G.cluster (G.avoid C ω) {u₃}) then (1 : ℝ) else 0)
    rw [hf]
    refine bernExp_mono hp0 fun ω => ?_
    by_cases hd : Disjoint {u₂} (G.cluster ω {u₁, u₃})
    · have hu1B : u₁ ∈ G.cluster ω {u₁, u₃} :=
        G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
      have hc13 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B u₃
      have hcl3 := G.cluster_avoid_cluster {u₃} _ ω
        ((G.disjoint_cluster_comm.mp hd).mono_left (by simp))
      dsimp only [hitF2, hit]
      by_cases hsep : sep3 ω
      · by_cases h2 : ¬Disjoint (G.members e) (G.cluster ω {u₂})
        · by_cases h3 : ¬Disjoint (G.members e) (G.cluster ω {u₃})
          · rw [ite_eq_left ⟨hsep, h2, h3⟩, ite_eq_left hd, ite_eq_left h2,
              ite_eq_left (Or.inr (hcl3.symm ▸ h3)), mul_one]
          · rw [ite_eq_right (fun h => h3 h.2.2), ite_eq_left hd, ite_eq_left h2, one_mul]
            split_ifs <;> norm_num
        · rw [ite_eq_right (fun h => h2 h.2.1), ite_eq_left hd, ite_eq_right h2, zero_mul]
      · simp only [hd, hsep, false_and, ↓reduceIte]
        exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · have hns : ¬sep3 ω := fun hs => hd ((hdisj2 ω).2 (.inl hs))
      simp only [hd, hns, false_and, ↓reduceIte, le_refl]
  have hhitF2_le : G.rootedWeight p0 {u₂} {u₁, u₃} hitF2 * z0 ≤ (z0 + x2) * dh2 := by
    have hbhk2 := G.rootedWeight_mul_le hp0 {u₂} {u₁, u₃} hhitF2_mono hnoConn_mono
    have hrw1 : G.rootedWeight p0 {u₂} {u₁, u₃} noConn13 = z0 := by
      have hf := G.rootedWeight_mul_fresh p0 {u₂} {u₁, u₃} (fun _ => 1)
        (fun _ ω => if ¬G.conn ω u₁ u₃ then (1 : ℝ) else 0)
      simp only [one_mul] at hf
      change G.rootedWeight p0 {u₂} {u₁, u₃} (fun C =>
        bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ u₃ then (1 : ℝ) else 0) = z0
      rw [hf]; refine bernExp_congr p0 fun ω => ?_
      by_cases hd : Disjoint {u₂} (G.cluster ω {u₁, u₃})
      · have hu1B : u₁ ∈ G.cluster ω {u₁, u₃} :=
          G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
        have hc13 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B u₃
        rcases (hdisj2 ω).1 hd with hsep | ⟨h13, _⟩
        · have h13 : ¬G.conn ω u₁ u₃ := fun h => hsep (.inr (.inl h))
          simp only [hd, hc13, hsep, h13, not_false_eq_true, ↓reduceIte]
        · have hns : ¬sep3 ω := fun hs => hs (.inr (.inl h13))
          simp only [hd, hc13, hns, h13, not_true_eq_false, ↓reduceIte]
      · have hns : ¬sep3 ω := fun hs => hd ((hdisj2 ω).2 (.inl hs))
        simp only [hd, hns, ↓reduceIte]
    have hrw2 : G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * noConn13 C) = dh2 := by
      have hf := G.rootedWeight_mul_fresh p0 {u₂} {u₁, u₃} hitF2
        (fun _ ω => if ¬G.conn ω u₁ u₃ then (1 : ℝ) else 0)
      change G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C *
        bernExp p0 fun ω => if ¬G.conn (G.avoid C ω) u₁ u₃ then (1 : ℝ) else 0) = dh2
      rw [hf]; refine bernExp_congr p0 fun ω => ?_
      by_cases hd : Disjoint {u₂} (G.cluster ω {u₁, u₃})
      · have hu1B : u₁ ∈ G.cluster ω {u₁, u₃} :=
          G.mem_cluster.2 ⟨u₁, mem_insert_self _ _, (G.conn ω).refl' u₁⟩
        have hc13 := conn_avoid_iff_of_disjoint_cluster G ω hd hu1B u₃
        dsimp only [hitF2, hit]
        rcases (hdisj2 ω).1 hd with hsep | ⟨h13, _⟩
        · have h13 : ¬G.conn ω u₁ u₃ := fun h => hsep (.inr (.inl h))
          by_cases h2 : ¬Disjoint (G.members e) (G.cluster ω {u₂})
          · simp only [hd, hc13, hsep, h13, h2, not_false_eq_true, and_self, ↓reduceIte, mul_one]
          · simp only [hd, hc13, hsep, h13, h2, not_false_eq_true, and_false, ↓reduceIte, zero_mul]
        · have hns : ¬sep3 ω := fun hs => hs (.inr (.inl h13))
          simp only [hd, hc13, hns, h13, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
      · have hns : ¬sep3 ω := fun hs => hd ((hdisj2 ω).2 (.inl hs))
        simp only [hd, hns, false_and, ↓reduceIte]
    rw [hrw1, havoid2, hrw2] at hbhk2
    exact hbhk2
  have hx2_nn : 0 ≤ x2 := bernExp_nonneg hp0 fun _ => by split_ifs <;> norm_num
  have hdh3_nn : 0 ≤ dh3 := bernExp_nonneg hp0 fun _ => by split_ifs <;> norm_num
  have hq2_pos : 0 < z0 + x2 := by linarith
  have hmul : (z0 + x2) * (db * z0) ≤ (z0 + x2) * (dh2 * (dh3 + x2)) := by
    calc (z0 + x2) * (db * z0)
        = (z0 + x2) * db * z0 := by ring
      _ ≤ (z0 + x2) * G.rootedWeight p0 {u₂} {u₁, u₃} (fun C => hitF2 C * hit3Or13 C) * z0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb_ge hq2_pos.le) hz0.le
      _ ≤ G.rootedWeight p0 {u₂} {u₁, u₃} hitF2 * (dh3 + x2) * z0 := by
          rw [← hhit3_val]; exact mul_le_mul_of_nonneg_right hcov_ineq hz0.le
      _ = (G.rootedWeight p0 {u₂} {u₁, u₃} hitF2 * z0) * (dh3 + x2) := by ring
      _ ≤ ((z0 + x2) * dh2) * (dh3 + x2) :=
          mul_le_mul_of_nonneg_right hhitF2_le (add_nonneg hdh3_nn hx2_nn)
      _ = (z0 + x2) * (dh2 * (dh3 + x2)) := by ring
  exact le_of_mul_le_mul_left hmul hq2_pos

/-- For one pure pair, the loss of separated mass controls both the increment
and the contribution of the pair before the query. -/
private lemma purePair_mass {q d a z w x y u : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (ha : 0 ≤ a) (had : a ≤ d) (hd : d = z - w)
    (hu : u = y - x) (hp : (z + x - (w + y)) * z ≤ (z + x) * a) :
    z * (d - a) ≤ z * u + x * a ∧ w * x ≤ z * (q * y + (1 - q) * x) := by
  have jump : z * (d - a) ≤ z * u + x * a := by
    linear_combination hp + z * hd - z * hu
  have before : w * x ≤ z * x := mul_le_mul_of_nonneg_right (sub_nonneg.mp
    (hd ▸ ha.trans had : 0 ≤ z - w)) hx
  have after : w * x ≤ z * y := by
    have hgap := mul_nonneg hz (sub_nonneg.mpr had)
    have hprod := mul_le_mul_of_nonneg_left had hx
    linear_combination jump + hprod + hgap + z * hu + x * hd
  refine ⟨jump, ?_⟩
  linear_combination q * after + (1 - q) * before

/-- The displacement of the separated mass is paid for by the two pure-pair increments. -/
private lemma separated_mass_sq {d z w x y u v τ : ℝ} (hd : 0 ≤ d) (hz : 0 < z)
    (hz' : z ≤ 1) (hw : τ ≤ w) (ht : 0 < τ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : w * (x + y) ≤ z * (τ ^ 2 / 8))
    (hj : d * w ≤ z * (u + v) + d * (2 * x + y)) :
    d ^ 2 ≤ 8 / τ ^ 2 * (u ^ 2 + v ^ 2) := by
  have hsmall : 2 * x + y ≤ τ / 2 := by
    apply le_of_mul_le_mul_left _ ht
    have htotal := mul_le_mul_of_nonneg_right hw (add_nonneg hx hy)
    have hscale := mul_le_mul_of_nonneg_right hz' (show 0 ≤ τ ^ 2 / 8 by positivity)
    linear_combination 2 * htotal + 2 * hs + 2 * hscale + mul_nonneg ht.le hy +
      (1 / 4) * sq_nonneg τ
  have hpaid : d * τ ≤ 2 * (z * (u + v)) := by
    linear_combination 2 * d * hw + 2 * hj + 2 * d * hsmall
  have hsum : 0 ≤ u + v := nonneg_of_mul_nonneg_right
    (by linear_combination hpaid / 2 + (mul_nonneg hd ht.le) / 2 : 0 ≤ z * (u + v)) hz
  have hbound : d * τ ≤ 2 * (u + v) := hpaid.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hsum hz') zero_le_two)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht), ← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hd ht.le) hbound 2).trans ?_
  linear_combination 4 * sq_nonneg (u - v)

/-- Pure real-number algebra closing the `z1 ≥ τ` branch of `localTriple_delta_R_sq_le_base`. -/
private lemma localTriple_alg {q τ z0 z1 dR dX2 dX3 x2_0 x2_1 x3_0 x3_1 dh2 dh3 db xpar : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 < τ)
    (hd_pos : 0 < z0) (hd_le1 : z0 ≤ 1) (hz1 : τ ≤ z1)
    (hx2_nn : 0 ≤ x2_0) (hx3_nn : 0 ≤ x3_0)
    (hdh2_nn : 0 ≤ dh2) (hdh3_nn : 0 ≤ dh3) (hdb_le2 : db ≤ dh2) (hdb_le3 : db ≤ dh3)
    (hdR_eq : dR = dh2 + dh3 - db) (hdR_sub : dR = z0 - z1)
    (hdX2 : dX2 = x2_1 - x2_0) (hdX3 : dX3 = x3_1 - x3_0)
    (hq2 : ((z0 + x2_0) - (z1 + x2_1)) * z0 ≤ (z0 + x2_0) * dh2)
    (hq3 : ((z0 + x3_0) - (z1 + x3_1)) * z0 ≤ (z0 + x3_0) * dh3)
    (hdb_le : db * z0 ≤ dh2 * (dh3 + x2_0))
    (hxpar_eq : xpar = (q * x2_1 + (1 - q) * x2_0) + (q * x3_1 + (1 - q) * x3_0))
    (hsplit : xpar ≤ τ ^ 2 / 8) :
    dR ^ 2 ≤ (8 / τ ^ 2) * (dX2 ^ 2 + dX3 ^ 2) := by
  have h2 : dh2 ≤ dR := by linear_combination hdb_le3 - hdR_eq
  have h3 : dh3 ≤ dR := by linear_combination hdb_le2 - hdR_eq
  have hd := hdh2_nn.trans h2
  obtain ⟨jump2, pure2⟩ := purePair_mass hq0 hq1 hd_pos.le hx2_nn hdh2_nn h2 hdR_sub hdX2 hq2
  obtain ⟨jump3, pure3⟩ := purePair_mass hq0 hq1 hd_pos.le hx3_nn hdh3_nn h3 hdR_sub hdX3 hq3
  have hsplit' : z1 * (x2_0 + x3_0) ≤ z0 * (τ ^ 2 / 8) := by
    rw [mul_add]
    refine (add_le_add pure2 pure3).trans ?_
    rw [← mul_add, ← hxpar_eq]
    exact mul_le_mul_of_nonneg_left hsplit hd_pos.le
  apply separated_mass_sq hd hd_pos hd_le1 hz1 hτ0 hx2_nn hx3_nn hsplit'
  have overlap := hdb_le.trans (mul_le_mul h2 (add_le_add_left h3 x2_0)
    (add_nonneg hdh3_nn hx2_nn) hd)
  have loss2 := mul_le_mul_of_nonneg_left h2 hx2_nn
  have loss3 := mul_le_mul_of_nonneg_left h3 hx3_nn
  linear_combination jump2 + jump3 + overlap + loss2 + loss3 - z0 * hdR_eq + dR * hdR_sub

private lemma jump_of_guard_deficit {τ q d g : ℝ} (ht : 0 < τ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hstep : τ / 2 ≤ (1 - q) * g) :
    d ^ 2 ≤ 4 / τ ^ 2 * g ^ 2 := by
  have hg : 0 ≤ g := nonneg_of_mul_nonneg_right
    ((half_pos ht).le.trans hstep) (by
      refine lt_of_le_of_ne (sub_nonneg.mpr hq.2) ?_
      intro h
      rw [← h, zero_mul] at hstep
      exact (half_pos ht).not_ge hstep)
  have hle := hstep.trans (mul_le_of_le_one_left hg (sub_le_self _ hq.1))
  have hsq := pow_le_pow_left₀ (half_pos ht).le hle 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht)]
  exact (mul_le_of_le_one_left (sq_nonneg τ) (pow_le_one₀ hd.1 hd.2)).trans
    (by linear_combination 4 * hsq)

open scoped Classical in
/-- **Core local triple jump inequality** at a single edge `e` with `p0 e = 0`,
`p1 = Function.update p0 e 1`, and `p_par = Function.update p0 e q` (`q ∈ [0, 1]`), where `e` meets
`G.cluster ω {u₁}` on the support of `p0`. -/
theorem localTriple_delta_R_sq_le_base (G : Network V E) {p0 : E → ℝ} (hp0 : IsBias p0) {e : E}
    (hp0e : p0 e = 0) {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 32)
    (u₁ u₂ u₃ : V)
    (hmeet : ∀ ω, bernWeight p0 ω ≠ 0 → ¬Disjoint (G.members e) (G.cluster ω {u₁}))
    (hord : bernExp (Function.update p0 e 1) (indTripleGuard G u₁ u₂) < 1 - 2 * τ)
    (hsplit : bernExp (Function.update p0 e q) (indTripleSplit G u₁ u₂ u₃) ≤ τ ^ 2 / 8) :
    let p1 := Function.update p0 e 1
    let dR := bernExp p1 (indTripleSome G u₁ u₂ u₃) - bernExp p0 (indTripleSome G u₁ u₂ u₃)
    let dX2 := bernExp p1 (indTriplePure2 G u₁ u₂ u₃) - bernExp p0 (indTriplePure2 G u₁ u₂ u₃)
    let dX3 := bernExp p1 (indTriplePure3 G u₁ u₂ u₃) - bernExp p0 (indTriplePure3 G u₁ u₂ u₃)
    let dRG := bernExp p1 (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) -
      bernExp p0 (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω)
    dR ^ 2 ≤ (8 / τ ^ 2) * (dX2 ^ 2 + dX3 ^ 2) + (4 / τ ^ 2) * dRG ^ 2 := by
  dsimp only
  set p1 := Function.update p0 e 1
  set p_par := Function.update p0 e q
  have hp1 : IsBias p1 := fun f => by
    dsimp [p1]; by_cases h : f = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hp0 f
  have hppar : IsBias p_par := fun f => by
    dsimp [p_par]; by_cases h : f = e
    · subst h; simp [hq0, hq1]
    · rw [Function.update_of_ne h]; exact hp0 f
  set R0 := bernExp p0 (indTripleSome G u₁ u₂ u₃)
  set R1 := bernExp p1 (indTripleSome G u₁ u₂ u₃)
  set z0 := 1 - R0
  set z1 := 1 - R1
  set x2_0 := bernExp p0 (indTriplePure2 G u₁ u₂ u₃)
  set x2_1 := bernExp p1 (indTriplePure2 G u₁ u₂ u₃)
  set x3_0 := bernExp p0 (indTriplePure3 G u₁ u₂ u₃)
  set x3_1 := bernExp p1 (indTriplePure3 G u₁ u₂ u₃)
  set dR := R1 - R0
  set dX2 := x2_1 - x2_0
  set dX3 := x3_1 - x3_0
  set dRG := bernExp p1 (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) -
    bernExp p0 (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω)
  have hR0_mem : R0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernExp_nonneg hp0 fun _ => by unfold indTripleSome; split_ifs <;> norm_num,
     (bernExp_mono hp0 fun _ => by unfold indTripleSome; split_ifs <;> norm_num).trans_eq
       (bernExp_const p0 1)⟩
  have hR1_mem : R1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernExp_nonneg hp1 fun _ => by unfold indTripleSome; split_ifs <;> norm_num,
     (bernExp_mono hp1 fun _ => by unfold indTripleSome; split_ifs <;> norm_num).trans_eq
       (bernExp_const p1 1)⟩
  have hR_mono : R0 ≤ R1 := by
    rw [show R1 = bernExp p0 fun ω => indTripleSome G u₁ u₂ u₃ (Function.update ω e true) from
      bernExp_open_branch p0 e _]
    refine bernExp_mono hp0 fun ω => ?_
    unfold indTripleSome
    have hle : ω ≤ Function.update ω e true := fun f => by
      by_cases h : f = e
      · subst h; simp
      · simp [Function.update_of_ne h]
    exact ind_le_ind fun h1 => h1.elim (fun a => .inl (G.conn_mono hle a))
      (fun a => a.elim (fun b => .inr (.inl (G.conn_mono hle b)))
        (fun b => .inr (.inr (G.conn_mono hle b))))
  have hdR_nn : 0 ≤ dR := sub_nonneg.2 hR_mono
  have hdR_le1 : dR ≤ 1 := by linarith [hR0_mem.1, hR1_mem.2]
  by_cases hz1 : z1 < τ
  · have hRG_par : bernExp p_par (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) ≤
        τ ^ 2 / 8 := by
      refine (bernExp_mono hppar fun ω => ?_).trans hsplit
      unfold indTripleSome indTripleGuard indTripleSplit
      by_cases h12 : G.conn ω u₁ u₂ <;> by_cases h13 : G.conn ω u₁ u₃ <;>
        by_cases h23 : G.conn ω u₂ u₃ <;> simp [h12, h13, h23]
    have hRG_1 : τ < bernExp p1
      (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) := by
      rw [bernExp_sub]; linarith
    have hpar_RG := bernExp_update_bias_eq_endpoints p0
      (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) e q
    rw [show Function.update p0 e 0 = p0 from Function.update_eq_self_iff.mpr hp0e.symm] at hpar_RG
    have hstep : τ / 2 ≤ (1 - q) * dRG := by
      have hτ_half : τ ^ 2 / 8 ≤ τ / 2 := by nlinarith only [hτ0, hτ]
      have hEq : (1 - q) * dRG =
          bernExp p1 (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) -
          bernExp p_par (fun ω => indTripleSome G u₁ u₂ u₃ ω - indTripleGuard G u₁ u₂ ω) := by
        dsimp only [dRG, p_par, p1]; rw [hpar_RG]; ring
      linarith
    exact (jump_of_guard_deficit hτ0 ⟨hq0, hq1⟩ ⟨hdR_nn, hdR_le1⟩ hstep).trans
      (le_add_of_nonneg_left (by positivity))
  · push Not at hz1
    have hd_pos : 0 < z0 := lt_of_lt_of_le hτ0 (by linarith)
    have hd_le1 : z0 ≤ 1 := by linarith [hR0_mem.1]
    let sep3 (ω : E → Bool) : Prop := ¬(G.conn ω u₁ u₂ ∨ G.conn ω u₁ u₃ ∨ G.conn ω u₂ u₃)
    let hit (v : V) (ω : E → Bool) : Prop := ¬Disjoint (G.members e) (G.cluster ω {v})
    have hz (p : E → ℝ) : 1 - bernExp p (indTripleSome G u₁ u₂ u₃) =
        bernExp p fun ω => if sep3 ω then (1 : ℝ) else 0 := by
      conv_lhs => rw [← bernExp_const p 1, ← bernExp_sub]
      refine bernExp_congr p fun ω => ?_
      unfold indTripleSome; dsimp only [sep3]; split_ifs <;> norm_num
    have hz0_eq : z0 = _ := hz p0
    have hz1_eq : z1 = _ := hz p1
    set dh2 := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω then (1 : ℝ) else 0
    set dh3 := bernExp p0 fun ω => if sep3 ω ∧ hit u₃ ω then (1 : ℝ) else 0
    set db := bernExp p0 fun ω => if sep3 ω ∧ hit u₂ ω ∧ hit u₃ ω then (1 : ℝ) else 0
    have hdh : dR = dh2 + dh3 - db := by
      have h1 : dR = bernExp p0 fun ω =>
          indTripleSome G u₁ u₂ u₃ (Function.update ω e true) - indTripleSome G u₁ u₂ u₃ ω := by
        dsimp only [dR, R1, R0]; rw [bernExp_open_branch p0 e, ← bernExp_sub]
      rw [h1]; dsimp only [dh2, dh3, db]; rw [← bernExp_add, ← bernExp_sub]
      refine bernExp_congr_of_pinned fun ω h0 h1 => ?_
      have hw : bernWeight p0 ω ≠ 0 := bernWeight_ne_zero_iff.mpr fun i => ⟨h0 i, h1 i⟩
      exact indTripleSome_open_sub G e u₁ u₂ u₃ ω (hmeet ω hw)
    have hq2 : ((z0 + x2_0) - (z1 + x2_1)) * z0 ≤ (z0 + x2_0) * dh2 := by
      have hraw := localTriple_neg_corr G hp0 u₁ u₂ u₃ hmeet
      dsimp only at hraw
      rw [hz0_eq, hz1_eq]
      exact hraw
    have hq3 : ((z0 + x3_0) - (z1 + x3_1)) * z0 ≤ (z0 + x3_0) * dh3 := by
      have hraw := localTriple_neg_corr G hp0 u₁ u₃ u₂ hmeet
      dsimp only at hraw
      have hsep_sw (ω) : ¬(G.conn ω u₁ u₃ ∨ G.conn ω u₁ u₂ ∨ G.conn ω u₃ u₂) ↔ sep3 ω := by
        dsimp only [sep3]; constructor
        · rintro h (a | a | a)
          · exact h (.inr (.inl a))
          · exact h (.inl a)
          · exact h (.inr (.inr ((G.conn ω).symm' a)))
        · rintro h (a | a | a)
          · exact h (.inr (.inl a))
          · exact h (.inl a)
          · exact h (.inr (.inr ((G.conn ω).symm' a)))
      have h1 : (bernExp p0 fun ω => if ¬(G.conn ω u₁ u₃ ∨ G.conn ω u₁ u₂ ∨ G.conn ω u₃ u₂)
          then (1 : ℝ) else 0) = z0 := by
        rw [hz0_eq]; exact bernExp_congr p0 fun ω => by simp only [hsep_sw ω]
      have h2' : (bernExp p1 fun ω => if ¬(G.conn ω u₁ u₃ ∨ G.conn ω u₁ u₂ ∨ G.conn ω u₃ u₂)
          then (1 : ℝ) else 0) = z1 := by
        rw [hz1_eq]; exact bernExp_congr p1 fun ω => by simp only [hsep_sw ω]
      have h3' : (bernExp p0 fun ω => if ¬(G.conn ω u₁ u₃ ∨ G.conn ω u₁ u₂ ∨ G.conn ω u₃ u₂) ∧
          ¬Disjoint (G.members e) (G.cluster ω {u₃}) then (1 : ℝ) else 0) = dh3 :=
        bernExp_congr p0 fun ω => by dsimp only [hit]; simp only [hsep_sw ω]
      change ((_ + x3_0) - (_ + x3_1)) * _ ≤ (_ + x3_0) * _ at hraw
      rw [h1, h2', h3'] at hraw
      exact hraw
    have hdb_le : db * z0 ≤ dh2 * (dh3 + x2_0) := by
      have hraw' := localTriple_double_hit G hp0 e u₁ u₂ u₃ (by
        change 0 < bernExp p0 fun ω => if sep3 ω then (1 : ℝ) else 0
        rw [← hz0_eq]; exact hd_pos)
      dsimp only at hraw'
      rw [hz0_eq]
      exact hraw'
    have hsum_le_split : bernExp p_par (indTriplePure2 G u₁ u₂ u₃) +
        bernExp p_par (indTriplePure3 G u₁ u₂ u₃) ≤ τ ^ 2 / 8 := by
      rw [← bernExp_add]
      refine (bernExp_mono hppar fun ω => ?_).trans hsplit
      unfold indTriplePure2 indTriplePure3 indTripleSplit
      by_cases h12 : G.conn ω u₁ u₂ <;> by_cases h13 : G.conn ω u₁ u₃ <;>
        by_cases h23 : G.conn ω u₂ u₃ <;> simp [h12, h13, h23]
    have hxpar_eq : bernExp p_par (indTriplePure2 G u₁ u₂ u₃) +
        bernExp p_par (indTriplePure3 G u₁ u₂ u₃) =
        (q * x2_1 + (1 - q) * x2_0) + (q * x3_1 + (1 - q) * x3_0) := by
      dsimp only [p_par, p1, x2_0, x2_1, x3_0, x3_1]
      rw [bernExp_update_bias_eq_endpoints, bernExp_update_bias_eq_endpoints p0
        (indTriplePure3 G u₁ u₂ u₃),
          show Function.update p0 e 0 = p0 from
            Function.update_eq_self_iff.mpr hp0e.symm,
        add_comm ((1 - q) * _), add_comm ((1 - q) * _)]
    have hmain := localTriple_alg hq0 hq1 hτ0 hd_pos hd_le1 hz1
      (bernExp_nonneg hp0 fun _ => by unfold indTriplePure2; split_ifs <;> norm_num)
      (bernExp_nonneg hp0 fun _ => by unfold indTriplePure3; split_ifs <;> norm_num)
      (bernExp_nonneg hp0 fun _ => by split_ifs <;> norm_num)
      (bernExp_nonneg hp0 fun _ => by split_ifs <;> norm_num)
      (bernExp_mono hp0 fun ω => ind_le_ind fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
      (bernExp_mono hp0 fun ω => ind_le_ind fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
      hdh (by dsimp only [dR, z0, z1]; ring) rfl rfl hq2 hq3 hdb_le hxpar_eq hsum_le_split
    have hnn : 0 ≤ (4 / τ ^ 2) * dRG ^ 2 := by positivity
    linarith

end LocalTriple

section GuardProduct

variable {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]

omit [Fintype E] in
open scoped Classical in
/-- Pointwise jump bound `0 ≤ Δ J' ≤ Δ I_i`: at an edge `e` meeting
`G.cluster ω {B i}`, any new connection in `J' = ⋁_j I_j` must already produce a new connection
in `I_i`. -/
theorem delta_J'_le_delta_I {m : ℕ} (G : Network V E) (B A : Fin m → V) {e : E} (i : Fin m)
    {ω : E → Bool} (hmeet : ¬Disjoint (G.members e) (G.cluster ω {B i})) :
    let I (j : Fin m) (ω' : E → Bool) : Prop :=
      G.conn ω' (B j) (A j) ∨ ∃ k : Fin m, k ≠ j ∧ G.conn ω' (B j) (B k)
    let J' (ω' : E → Bool) : Prop := ∃ j : Fin m, I j ω'
    ((if J' (Function.update ω e true) then (1 : ℝ) else 0) - (if J' ω then 1 else 0)) ≤
      ((if I i (Function.update ω e true) then (1 : ℝ) else 0) - (if I i ω then 1 else 0)) := by
  dsimp only
  set ω' := Function.update ω e true
  have hle : ω ≤ ω' := fun f => by
    by_cases h : f = e
    · subst h; simp [ω']
    · simp [ω', Function.update_of_ne h]
  let I (j : Fin m) (σ : E → Bool) : Prop :=
    G.conn σ (B j) (A j) ∨ ∃ k : Fin m, k ≠ j ∧ G.conn σ (B j) (B k)
  let J' (σ : E → Bool) : Prop := ∃ j : Fin m, I j σ
  have hI_mono : ∀ j, I j ω → I j ω' := fun j hj =>
    hj.elim (fun h => .inl (G.conn_mono hle h))
      (fun ⟨k, hk, h⟩ => .inr ⟨k, hk, G.conn_mono hle h⟩)
  by_cases hJw : J' ω
  · have hJw' : J' ω' := by obtain ⟨j, hj⟩ := hJw; exact ⟨j, hI_mono j hj⟩
    by_cases hIi : I i ω
    · have hIi' : I i ω' := hI_mono i hIi
      change (if J' ω' then (1 : ℝ) else 0) - (if J' ω then 1 else 0) ≤
        (if I i ω' then 1 else 0) - (if I i ω then 1 else 0)
      simp only [hJw, hJw', hIi, hIi', ↓reduceIte, sub_self, le_refl]
    · change (if J' ω' then (1 : ℝ) else 0) - (if J' ω then 1 else 0) ≤
        (if I i ω' then 1 else 0) - (if I i ω then 1 else 0)
      by_cases hIi' : I i ω' <;> simp only [hJw, hJw', hIi, hIi', ↓reduceIte] <;> norm_num
  · have hIi : ¬I i ω := fun h => hJw ⟨i, h⟩
    by_cases hJw' : J' ω'
    · have hIi' : I i ω' := by
        obtain ⟨j, hj⟩ := hJw'
        rcases hj with hBA | ⟨k, hkj, hBB⟩
        · have hnot : ¬G.conn ω (B j) (A j) := fun h => hJw ⟨j, .inl h⟩
          have hpair := ((conn_update_true_iff G ω e (B j) (A j)).1 hBA).resolve_left hnot
          by_cases hji : j = i
          · subst hji; exact .inl hBA
          · exact .inr ⟨j, hji, (conn_update_true_iff G ω e (B i) (B j)).2 (.inr ⟨hmeet, hpair.1⟩)⟩
        · have hnot : ¬G.conn ω (B j) (B k) := fun h => hJw ⟨j, .inr ⟨k, hkj, h⟩⟩
          have hpair := ((conn_update_true_iff G ω e (B j) (B k)).1 hBB).resolve_left hnot
          by_cases hji : j = i
          · subst hji; exact .inr ⟨k, hkj, hBB⟩
          · exact .inr ⟨j, hji, (conn_update_true_iff G ω e (B i) (B j)).2 (.inr ⟨hmeet, hpair.1⟩)⟩
      change (if J' ω' then (1 : ℝ) else 0) - (if J' ω then 1 else 0) ≤
        (if I i ω' then 1 else 0) - (if I i ω then 1 else 0)
      simp only [hJw, hJw', hIi, hIi', ↓reduceIte, le_refl]
    · have hIi' : ¬I i ω' := fun h => hJw' ⟨i, h⟩
      change (if J' ω' then (1 : ℝ) else 0) - (if J' ω then 1 else 0) ≤
        (if I i ω' then 1 else 0) - (if I i ω then 1 else 0)
      simp only [hJw, hJw', hIi, hIi', ↓reduceIte, le_refl]

end GuardProduct

end Percolation.SiteTrigger
