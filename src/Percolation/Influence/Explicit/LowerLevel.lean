/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Concentration
public import BernoulliCube.ProbeRule.Tilt
public import Percolation.Influence.SizeTest

/-!
# The cluster of an atom at a lower level

Outline: `GUIDE.md` §11.4. Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.3.
Source: the thinned-arm influence bound, §5, eq. (16).

Let `Y_z` be the mass of the cluster of the atom `z`, a vertex or a hyperedge
(`Network.atomMass`, `0` for a closed hyperedge), with vertex masses `w ≥ 0` and hyperedge masses
`ν ≥ 1`. Explore the cluster of `z` stopped at mass `D`. Either its first `K` probes are made with
fewer than `D` of them open (Chernoff), or it ends within `K` probes, and then they decide whether
`a ≤ Y_z < D`, so the likelihood ratio of the levels `l ≤ p` applies:
`P_l(a ≤ Y_z < D) ≤ e ^ D (1 - l + l / e) ^ K + √(γ ^ K P_p(a ≤ Y_z < D))`,
`γ = 1 + (p - l) ^ 2 / (p (1 - p))` (`Network.bernProb_atomMass_mem_Ico_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
  {w : V → ℝ} {ν : E → ℝ}

/-- **The cluster of an atom at a lower level** (thinned-arm source, eq. (16)). For `a > 0`,
`0 < l ≤ p < 1` and `K : ℕ`, with `γ = 1 + (p - l) ^ 2 / (p (1 - p))`,
`P_l(a ≤ Y_z < D) ≤ e ^ D (1 - l + l / e) ^ K + √(γ ^ K P_p(a ≤ Y_z < D))`. -/
theorem bernProb_atomMass_mem_Ico_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e) {a D l p : ℝ}
    (ha : 0 < a) (hl0 : 0 < l) (hlp : l ≤ p) (hp1 : p < 1) (K : ℕ) (z : V ⊕ E) :
    bernProb (fun _ => l) {ω | a ≤ G.atomMass w ν ω z ∧ G.atomMass w ν ω z < D} ≤
      Real.exp D * (1 - l + l / Real.exp 1) ^ K +
        Real.sqrt ((1 + (p - l) ^ 2 / (p * (1 - p))) ^ K *
          bernProb (fun _ => p) {ω | a ≤ G.atomMass w ν ω z ∧ G.atomMass w ν ω z < D}) := by
  set r := G.exploreRule (atomRoots z).1 (atomRoots z).2 (massStop w ν D)
  set B := {ω | a ≤ G.atomMass w ν ω z ∧ G.atomMass w ν ω z < D}
  -- the event on the runs that end within `K` probes
  set A := {ω | r.next (r.history K ω) = none ∧ ω ∈ B}
  have hν0 : ∀ e, 0 ≤ ν e := fun e => zero_le_one.trans (hν e)
  have hlow : IsLowerBias (fun _ : E => l) fun _ => p := .const hl0.le hlp hp1
  have hsub : B ⊆ A ∪ {ω | r.probeCount K ω = K ∧ (r.openCount K ω : ℝ) < D} := fun ω hω => by
    by_cases hn : r.next (r.history K ω) = none
    · exact .inl ⟨hn, hω⟩
    · refine .inr ⟨(r.length_history_le K ω).antisymm (not_lt.1 (mt r.next_history_eq_none hn)), ?_⟩
      rw [← card_openEdges_history]
      exact G.card_openEdges_lt_of_exploreNext_ne_none hw hν (ha.trans_le hω.1 |>.trans hω.2) hn
  -- the first `K` probes decide `A`
  have key : ∀ x y, r.history K x = r.history K y → x ∈ A → y ∈ A := fun x y h ⟨hn, hx⟩ => by
    have hn' : r.next (r.history K y) = none := h ▸ hn
    have hfull : r.history (Fintype.card E) x = r.history (Fintype.card E) y := by
      rw [r.history_card_eq_of_next_eq_none hn, r.history_card_eq_of_next_eq_none hn', h]
    exact ⟨hn', (G.le_atomMass_iff_of_history_eq hw hν0 (hx.1.trans hx.2.le) z hfull).1 hx.1,
      not_le.1 (mt (G.le_atomMass_iff_of_history_eq hw hν0 le_rfl z hfull).2 (not_le.2 hx.2))⟩
  have hρ : 0 ≤ (p - l) ^ 2 / (p * (1 - p)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (hl0.le.trans hlp) (sub_nonneg.2 hp1.le))
  calc bernProb (fun _ => l) B
      ≤ bernProb (fun _ => l) A +
          bernProb (fun _ => l) {ω | r.probeCount K ω = K ∧ (r.openCount K ω : ℝ) < D} :=
        (bernProb_mono hlow.isBias_left hsub).trans (bernProb_union_le hlow.isBias_left _ _)
    _ ≤ Real.sqrt ((1 + (p - l) ^ 2 / (p * (1 - p))) ^ K * bernProb (fun _ => p) B) +
          Real.exp D * (1 - l + l / Real.exp 1) ^ K := by
        refine add_le_add ((r.bernProb_le_sqrt_pow_mul hlow K hρ (fun _ _ => le_rfl)
          fun x y h => ⟨key x y h, key y x h.symm⟩).trans (Real.sqrt_le_sqrt ?_))
          (r.bernProb_openCount_lt_le hlow.isBias_left (hlp.trans hp1.le) (fun _ _ => le_rfl) K D)
        exact mul_le_mul_of_nonneg_left (bernProb_mono hlow.isBias_right fun _ h => h.2)
          (pow_nonneg (by linarith) K)
    _ = _ := add_comm _ _

end Percolation.Network
