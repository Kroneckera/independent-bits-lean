/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Inside
public import Percolation.Network.OpenPath

/-!
# The last visit of a path to a finite set

An open path from `x` to `y` visits a finite set `R ∋ x` of vertices for a last time. The parts of
the path before and after this visit use different bonds, and the second part has no other vertex in
`R`. The van den Berg–Kesten inequality makes a bound for the connection probability of this.

* `Network.IsBond.exists_mem_box_of_conn`: the two parts are disjoint connections, in a bond
  network.
* `Network.IsBond.connProb_le_sum_lastVisit`: `P(x ↔ y)` is at most the sum over `z ∈ R` of
  `P(x ↔ z)` times the probability that `z` is connected to `y` without the other vertices of `R`.
  The first step of a connection inside a set of vertices (`Network.connProbIn_le_sum_mul`) gives a
  bound for the second factor.
-/

public section

open BernoulliCube MeasureTheory

namespace Percolation.Network

variable {V E : Type*} {G : Network V E} {R : Set V} {x y : V}

/-- **The last visit.** In a bond network let `x ∈ R` be connected to `y`. Then for some `z ∈ R` the
connection from `x` to `z` and the connection from `z` to `y` without the other vertices of `R`
occur disjointly. -/
theorem IsBond.exists_mem_box_of_conn (hG : G.IsBond) {ω : E → Bool} (h : G.conn ω x y)
    (hx : x ∈ R) : ∃ z ∈ R,
      ω ∈ box {ω | G.conn ω x z} {ω | G.conn (G.inside (R \ {z})ᶜ ω) z y} := by
  classical
  obtain ⟨n, v, e, rfl, rfl, he, hv⟩ := exists_path_of_conn h
  -- `m` is the time of the last visit
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest (fun k => v k ∈ R) n := ⟨_, rfl⟩
  have hmn : m ≤ n := hm ▸ Nat.findGreatest_le n
  have hmR : v m ∈ R := hm ▸ Nat.findGreatest_spec (P := fun k => v k ∈ R) n.zero_le hx
  have hlast : ∀ k, m < k → k ≤ n → v k ∉ R := fun k hk hkn =>
    Nat.findGreatest_is_greatest (hm ▸ hk) hkn
  have hW : ∀ k, m ≤ k → k ≤ n → v k ∈ (R \ {v m})ᶜ := fun k hk hkn hR => by
    rcases hk.eq_or_lt with rfl | hk
    exacts [hR.2 rfl, hlast k hk hkn hR.1]
  refine ⟨v m, hmR, ({k : Fin n | (k : ℕ) < m} : Finset (Fin n)).image e,
    ({k : Fin n | m ≤ k} : Finset (Fin n)).image e, ?_, fun ω' hω' => ?_, fun ω' hω' => ?_⟩
  · rw [Finset.disjoint_image he, Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_filter_univ] at hk hk'
    omega
  · have key : ∀ b ≤ m, G.conn ω' (v 0) (v b) := fun b => by
      induction b with
      | zero => exact fun _ => (G.conn ω').refl' _
      | succ b ih =>
        intro hb
        have hbn : b < n := (Nat.lt_of_succ_le hb).trans_le hmn
        refine (G.conn ω').trans' (ih (by omega))
          (conn_of_mem_members (e := e ⟨b, hbn⟩) ?_ (hv ⟨b, hbn⟩).2.1 (hv ⟨b, hbn⟩).2.2)
        rw [hω' _ (Finset.mem_image_of_mem e (by simpa using Nat.lt_of_succ_le hb))]
        exact (hv ⟨b, hbn⟩).1
    exact key m le_rfl
  · have key : ∀ b, m ≤ b → b ≤ n → G.conn (G.inside (R \ {v m})ᶜ ω') (v m) (v b) := fun b hb => by
      induction b, hb using Nat.le_induction with
      | base => exact fun _ => (G.conn _).refl' _
      | succ b hb ih =>
        intro hbn
        refine (G.conn _).trans' (ih (by omega)) ?_
        obtain ⟨hω, h₁, h₂⟩ := hv ⟨b, hbn⟩
        by_cases hne : v b = v (b + 1)
        · exact hne ▸ (G.conn _).refl' _
        refine conn_of_mem_members (e := e ⟨b, hbn⟩) (inside_eq_true.2 ⟨?_, fun w hw => ?_⟩) h₁ h₂
        · rw [hω' _ (Finset.mem_image_of_mem e (by simpa using hb))]
          exact hω
        · -- the ends of the bond are the only members
          rcases hG.eq_or_eq_of_mem h₁ h₂ hne hw with rfl | rfl
          exacts [hW b hb (by omega), hW (b + 1) (by omega) hbn]
    exact key n hmn le_rfl

/-- **The last visit to a finite set.** In a bond network, `P(x ↔ y)` is at most the sum over the
vertices `z` of a finite set `R ∋ x` of `P(x ↔ z)` times the probability that `z` is connected to
`y` without the other vertices of `R`. -/
theorem IsBond.connProb_le_sum_lastVisit [Countable E] (hG : G.IsBond) (p : E → unitInterval)
    (R : Finset V) (hx : x ∈ R) : G.connProb p x y ≤
      ∑ z ∈ R, G.connProb p x z * G.connProbIn p ((R : Set V) \ {z})ᶜ z y := by
  have hsub : {ω | G.conn ω x y} ⊆ ⋃ z ∈ R,
      box {ω | G.conn ω x z} {ω | G.conn (G.inside ((R : Set V) \ {z})ᶜ ω) z y} := fun ω h => by
    obtain ⟨z, hz, hbox⟩ := hG.exists_mem_box_of_conn (R := R) h hx
    exact Set.mem_biUnion (x := z) hz hbox
  calc G.connProb p x y ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun z _ => bernMeasure_box_le_mul p _ _

end Percolation.Network
