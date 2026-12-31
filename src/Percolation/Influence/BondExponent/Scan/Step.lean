/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scan.Defs

/-!
# Invariants of the loop-skipping scan

The tail sees only unread coordinates. Starting from an initial class, the full scan reaches
exactly the component, with one discovery per new class for bonds. For fixed labels the
scanned length is continuous in the marks. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

open Clock

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

namespace Scan

variable (G : Network V E) (eqv : Setoid V)

/-- No edge is read twice. -/
theorem run_fresh (ω : E → Bool) (n k : ℕ) (S : Finset V) (D : Finset E) :
    ∀ e ∈ D, e ∉ (run G eqv ω n k S D).queried := by
  classical
  induction n generalizing k S D with
  | zero => simp [run]
  | succ n ih =>
    cases k with
    | zero => simp [run]
    | succ k =>
      rw [run]
      cases h : nextEdge G S D with
      | none => simp
      | some i =>
        intro e he
        have hne : e ≠ i := fun h' => (nextEdge_some G h).1 (h' ▸ he)
        dsimp only
        split
        · exact fun hm => ih k (scanExpand G eqv S i) (insert i D) e (mem_insert_of_mem he)
            ((mem_insert.mp hm).resolve_left hne)
        · exact fun hm => ih (k + 1) S (insert i D) e (mem_insert_of_mem he)
            ((mem_insert.mp hm).resolve_left hne)

/-- Changes to previously inspected bits cannot affect the continuation. -/
theorem run_congr {ω ω' : E → Bool} (n k : ℕ) (S : Finset V) {D : Finset E}
    (h : ∀ e ∉ D, ω e = ω' e) : run G eqv ω n k S D = run G eqv ω' n k S D := by
  classical
  induction n generalizing k S D with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [run, run]
      cases hd : nextEdge G S D with
      | none => rfl
      | some e =>
        have hi := fun k S => ih k S (D := insert e D)
          (fun i hi => h i (fun hm => hi (mem_insert_of_mem hm)))
        simp only [h e (nextEdge_some G hd).1, hi]

private def Saturated (R : Setoid V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y, R x y → y ∈ S

open Classical in
omit [DecidableEq E] [Fintype E] in
private theorem classCard_expand {G : Network V E} (hG : G.IsBond) {S : Finset V}
    (hs : Saturated eqv S) {e : E} (hi : ∃ x ∈ G.members e, x ∈ S)
    (ho : ∃ y ∈ G.members e, y ∉ S) :
    scanEqvClassCard eqv (scanExpand G eqv S e) = scanEqvClassCard eqv S + 1 := by
  obtain ⟨x, hx, hxs⟩ := hi
  obtain ⟨y, hy, hys⟩ := ho
  have hn : x ≠ y := fun h => hys (h ▸ hxs)
  have hset : ({q : Quotient eqv | q.out ∈ scanExpand G eqv S e} : Finset _) =
      insert (Quotient.mk eqv y) ({q : Quotient eqv | q.out ∈ S} : Finset _) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_scanExpand, mem_insert]
    constructor
    · rintro (h | ⟨z, hz, hzq⟩)
      · exact .inr h
      rcases hG.eq_or_eq_of_mem hx hy hn hz with rfl | rfl
      · exact .inr (hs _ hxs _ hzq)
      · exact .inl (q.out_eq.symm.trans (Quotient.sound (eqv.symm' hzq)))
    · rintro (rfl | h)
      · exact .inr ⟨y, hy, eqv.symm' (Quotient.mk_out y)⟩
      · exact .inl h
  unfold scanEqvClassCard
  rw [hset, card_insert_of_notMem]
  exact fun h => hys (hs _ (mem_filter.mp h).2 y (Quotient.mk_out y))

private structure Valid (ω : E → Bool) (v : V) (S : Finset V) (D : Finset E) : Prop where
  seed : v ∈ S
  sat : Saturated eqv S
  connected : ∀ x ∈ S, (eqv ⊔ G.conn ω) v x
  done : ∀ e ∈ D, ω e = true → G.members e ⊆ S

variable {G eqv} {ω : E → Bool} {v : V} {S : Finset V} {D : Finset E}

omit [Fintype V] [Fintype E] in
private theorem Valid.miss (h : Valid G eqv ω v S D) {e : E} (he : ω e ≠ true) :
    Valid G eqv ω v S (insert e D) := by
  refine ⟨h.seed, h.sat, h.connected, fun i hi hi' => ?_⟩
  exact h.done i ((mem_insert.mp hi).resolve_left fun h' => he (h' ▸ hi')) hi'

open Classical in
omit [Fintype E] in
private theorem Valid.hit (h : Valid G eqv ω v S D) {e : E} (he : ω e = true)
    (hi : ∃ u ∈ G.members e, u ∈ S) : Valid G eqv ω v (scanExpand G eqv S e) (insert e D) := by
  have hsub : S ⊆ scanExpand G eqv S e := fun _ hx => (mem_scanExpand ..).2 (.inl hx)
  refine ⟨hsub h.seed, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [mem_scanExpand] at hx ⊢
    rcases hx with hx | ⟨u, hu, hux⟩
    · exact .inl (h.sat x hx y hy)
    · exact .inr ⟨u, hu, eqv.trans' hux hy⟩
  · intro x hx
    rcases (mem_scanExpand ..).mp hx with hx | ⟨z, hz, hzx⟩
    · exact h.connected _ hx
    obtain ⟨u, hu, hus⟩ := hi
    let P := eqv ⊔ G.conn ω
    exact P.trans' (h.connected u hus) (P.trans'
      ((le_sup_right : G.conn ω ≤ P) (Network.conn_of_mem_members he hu hz))
      ((le_sup_left : eqv ≤ P) hzx))
  · intro i hi hi'
    rcases mem_insert.mp hi with rfl | hd
    · exact fun x hx => (mem_scanExpand ..).2 (.inr ⟨x, hx, eqv.refl' _⟩)
    · exact (h.done i hd hi').trans hsub

open Classical in
omit [DecidableEq E] [Fintype E] in
private theorem Valid.final (h : Valid G eqv ω v S D)
    (hstop : ∀ e ∉ D, (∃ x ∈ G.members e, x ∈ S) → G.members e ⊆ S) :
    S = univ.filter fun w => (eqv ⊔ G.conn ω) v w := by
  let R := Setoid.ker fun x => x ∈ S
  have hs : eqv ≤ R := fun x y hxy => Setoid.ker_def.mpr (propext
    ⟨fun hx => h.sat _ hx _ hxy, fun hy => h.sat _ hy _ (eqv.symm' hxy)⟩)
  have ho : G.conn ω ≤ R := by
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨e, he, hx, hy⟩
    have ha : (∃ x ∈ G.members e, x ∈ S) → G.members e ⊆ S := by
      by_cases hd : e ∈ D
      · exact fun _ => h.done _ hd he
      · exact hstop _ hd
    exact Setoid.ker_def.mpr (propext ⟨fun h' => ha ⟨x, hx, h'⟩ hy, fun h' => ha ⟨y, hy, h'⟩ hx⟩)
  ext x
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact ⟨h.connected _, fun hv => (Setoid.ker_def.mp (sup_le hs ho hv)).mp h.seed⟩

open Classical in
private theorem full_run (hG : G.IsBond) (h : Valid G eqv ω v S D) (n k : ℕ)
    (hn : Fintype.card E ≤ n + D.card) (hk : n ≤ k) :
    let z := run G eqv ω n k S D
    z.reached = univ.filter (fun w => (eqv ⊔ G.conn ω) v w) ∧
      z.hits + scanEqvClassCard eqv S = scanEqvClassCard eqv z.reached := by
  induction n generalizing k S D with
  | zero =>
    have hd : D = univ := eq_univ_of_card _
      (le_antisymm (card_le_univ _) (by simpa only [zero_add] using hn))
    exact ⟨h.final (fun e he => (he (hd.symm ▸ mem_univ e)).elim), Nat.zero_add _⟩
  | succ n ih =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero n hk).elim
    | succ k =>
      rw [run]
      cases hd : nextEdge G S D with
      | none => exact ⟨h.final (fun _ => nextEdge_none G hd), Nat.zero_add _⟩
      | some e =>
        obtain ⟨he, hi, ho⟩ := nextEdge_some G hd
        have hn' : Fintype.card E ≤ n + (insert e D).card := by
          rw [card_insert_of_notMem he, ← Nat.add_assoc, Nat.add_right_comm]
          exact hn
        dsimp only
        split
        · rename_i he'
          obtain ⟨hr, hc⟩ := ih (h.hit he' hi) k hn' (Nat.le_of_succ_le_succ hk)
          refine ⟨hr, ?_⟩
          rw [classCard_expand eqv hG h.sat hi ho] at hc
          exact (Nat.add_right_comm _ 1 _).trans ((Nat.add_assoc ..).trans hc)
        · rename_i he'
          exact ih (h.miss he') (k + 1) hn' (Nat.le_of_succ_le hk)

open Classical in
/-- A full scan from `v` reaches the contracted component and reads exactly its rank
many occupied edges. -/
theorem search_full (hG : G.IsBond) (eqv : Setoid V) (ω : E → Bool) (v : V) :
    let z := search G eqv ω v (Fintype.card E)
    let C := univ.filter fun w => (eqv ⊔ G.conn ω) v w
    z.reached = C ∧ z.hits = scanEqvClassCard eqv C - 1 := by
  let S := univ.filter fun w => eqv v w
  have hs (x : V) : x ∈ S ↔ eqv v x := by simp [S]
  have h : Valid G eqv ω v S ∅ := by
    refine ⟨(hs v).2 (eqv.refl' _), ?_, ?_, by simp⟩
    · exact fun x hx y hy => (hs y).2 (eqv.trans' ((hs x).1 hx) hy)
    · exact fun x hx => (le_sup_left : eqv ≤ eqv ⊔ G.conn ω) ((hs x).1 hx)
  have hcard : scanEqvClassCard eqv S = 1 := by
    refine card_eq_one.mpr ⟨Quotient.mk eqv v, ?_⟩
    ext q
    rw [mem_filter, and_iff_right (mem_univ _), hs, mem_singleton, ← Quotient.eq, q.out_eq]
    exact eq_comm
  obtain ⟨hr, hc⟩ := full_run hG h (Fintype.card E) (Fintype.card E) (Nat.le_add_right ..) le_rfl
  rw [hcard, hr] at hc
  exact ⟨hr, (Nat.eq_sub_of_add_eq hc)⟩

omit [Fintype E] in
private theorem continuous_minMark (e : E) {m : ℕ} (π : Fin m → E) :
    Continuous fun s : Fin m → ℝ => wordMinMark e (List.ofFn fun i => (π i, s i)) := by
  induction m with
  | zero => simp [wordMinMark, continuous_const]
  | succ m ih =>
    have hc : Continuous fun s : Fin (m + 1) → ℝ =>
        wordMinMark e (List.ofFn fun i : Fin m => (π i.succ, s i.succ)) :=
      (ih fun i => π i.succ).comp (continuous_pi fun i => continuous_apply i.succ)
    by_cases h : π 0 = e
    · simpa only [wordMinMark, List.ofFn_succ, List.filter_cons, h, decide_true, ↓reduceIte,
        List.foldr_cons, Function.comp_apply] using (continuous_apply 0).min hc
    · simpa only [wordMinMark, List.ofFn_succ, List.filter_cons, decide_eq_true_eq, h,
        ↓reduceIte] using hc

omit [Fintype E] in
/-- With labels fixed, clipping and taking the first mark preserve continuity. -/
theorem continuous_length (r : E → ℝ) {m : ℕ} (π : Fin m → E) (Q : Finset E) :
    Continuous fun s : Fin m → ℝ => length r (List.ofFn fun i => (π i, s i)) Q :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    (continuous_const.max (continuous_minMark e π))

end Scan

variable (G : Network V E) (eqv : Setoid V) (r : E → ℝ) {m : ℕ} (π : Fin m → E) (v : V)

/-- Measurability of the length for fixed edge labels. -/
theorem measurable_bondScanRate : Measurable fun s : Fin m → ℝ => bondScanRate G eqv r π s v :=
  (Scan.continuous_length r π _).measurable

/-- Joint measurability in the thinning parameter and the marks. -/
theorem measurable_bondScanLikelihood : Measurable fun p : ℝ × (Fin m → ℝ) =>
    bondScanLikelihood G eqv r π p.2 v p.1 :=
  (Real.measurable_exp.comp (measurable_fst.mul
    ((measurable_bondScanRate G eqv r π v).comp measurable_snd))).mul
      ((measurable_const.sub measurable_fst).pow_const _)

end Percolation.Influence.BondExponent
