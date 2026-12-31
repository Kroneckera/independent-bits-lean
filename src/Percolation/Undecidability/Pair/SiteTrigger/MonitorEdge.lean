/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TwoAnchor
public import Percolation.Undecidability.Contact.AdjustRates

/-!
# Pair readings of a monitor edge

A fresh monitor reads its edge rate and the socket connection probabilities. Conversely,
the two-anchor inequality bounds a mark's leak from the monitored pair readings. We also
bound the error in an event probability when changing edge rates. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

/-- Changing the biases changes any event probability by at most their total variation
summed over coordinates. -/
theorem abs_bernProb_sub_bernProb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : IsBias p) (hq : IsBias q) (S : Set (ι → Bool)) :
    |bernProb p S - bernProb q S| ≤ ∑ i, |p i - q i| := by
  classical
  let f := fun ω => 2 * S.indicator (1 : (ι → Bool) → ℝ) ω - 1
  have hf : ∀ ω, |f ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ S <;> norm_num [f, h]
  have he (r : ι → ℝ) : bernExp r f = 2 * bernProb r S - 1 := by
    rw [bernProb_def, ← bernExp_const_mul, ← bernExp_const r 1, ← bernExp_sub]
  have h := ContactExperiment.abs_bernExp_sub_bernExp_le hp hq hf
  rw [he, he, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos zero_lt_two] at h
  exact le_of_mul_le_mul_left h zero_lt_two

/-- If the monitor has positive contrast, the two-anchor defect bounds the mass on which
`B` reaches `v` without reaching `A`. -/
theorem monitor_leak_le_of_twoAnchor {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (siteLaws T)) (B A z v : T) {δ : ℝ}
    (hX : 0 < connProb μ z B - connProb μ z A * connProb μ B A)
    (hM : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
      δ * (connProb μ z B - connProb μ z A * connProb μ B A)) :
    lawProb μ {π | π B v ∧ ¬π B A} ≤ δ := by
  rw [siteLaws_eq_hyperLaws] at hμ
  have hfi := closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have hd : 0 ≤ 1 - connProb μ B A := sub_nonneg.mpr
    (lawProb_le_one (nonneg_of_mem_closure hfi) (sum_eq_one_of_mem_closure hfi) _)
  have h := (le_max_right _ _).trans ((max_le_twoAnchor_rhs hfi B A z v).trans
    ((le_add_of_nonneg_right (mul_nonneg hd (twoAnchorDiagBlock_nonneg hfi B A z v))).trans
      (twoAnchor_defect_ineq hμ B A z v)))
  rw [twoAnchorY_def, connProb_comm μ v A, twoAnchorX_def, mul_comm (connProb μ B A),
    twoAnchorDelta_def, show {π : Setoid T | π v B ∧ ¬π B A} = {π | π B v ∧ ¬π B A} by
      ext π; exact and_congr_left' (Setoid.comm' π)] at h
  exact le_of_mul_le_mul_right (h.trans hM) hX

namespace SiteStars

/-- A monitor on `{z, B, A}` is the only edge at `z`. If every other edge through `B`
also contains `A`, its readings away from `z, B` are scaled copies of those at `A`. -/
theorem monitorEdge_exact {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Network V E) (p : E → ℝ) (e_z : E) (z B A : V)
    (hmem : G.members e_z = {z, B, A})
    (hz_iso : ∀ e ≠ e_z, z ∉ G.members e)
    (hBA_edge : ∀ e ≠ e_z, B ∈ G.members e → A ∈ G.members e)
    (hzB : z ≠ B) (hzA : z ≠ A) :
    bernProb p {ω | G.conn ω z B} = p e_z ∧
    bernProb p {ω | G.conn ω z A} = p e_z ∧
    (∀ v : V, v ≠ z → v ≠ B →
      bernProb p {ω | G.conn ω z v} = p e_z * bernProb p {ω | G.conn ω A v}) := by
  classical
  have closed (ω : E → Bool) (v : V) (h : ω e_z = false) (hc : G.conn ω z v) : v = z := by
    refine G.mem_of_conn (W := {z}) ?_ hc rfl
    rintro e he a ha (rfl : a = z) b _
    exact (hz_iso e (fun heq => by rw [heq, h] at he; contradiction) ha).elim
  have direct (v : V) (hv : z ≠ v) (hm : v ∈ G.members e_z) :
      bernProb p {ω | G.conn ω z v} = p e_z := by
    rw [← bernProb_eq_true p e_z]
    congr 1
    ext ω
    exact ⟨fun hc => Bool.eq_true_of_not_eq_false fun h => hv (closed ω v h hc).symm,
      fun he => Network.conn_of_mem_members (e := e_z) he (by simp [hmem]) hm⟩
  refine ⟨direct B hzB (by simp [hmem]), direct A hzA (by simp [hmem]), ?_⟩
  intro v hvz hvB
  have same (ω : E → Bool) :
      G.conn (Function.update ω e_z true) A v ↔ G.conn (Function.update ω e_z false) A v := by
    let ω₀ := Function.update ω e_z false
    let S : Set V := {x | x = z ∨ x = B ∨ G.conn ω₀ A x}
    have hA : A ∈ S := .inr (.inr (Setoid.refl' _ _))
    constructor
    · intro hc
      have hv : v ∈ S := by
        refine G.mem_of_conn ?_ hc hA
        intro e he a ha haS b hb
        by_cases hez : e = e_z
        · rw [hez, hmem, mem_insert, mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact hA
        have he₀ : ω₀ e = true := by simpa [ω₀, hez] using he
        rcases haS with rfl | rfl | hac
        · exact (hz_iso e hez ha).elim
        · exact .inr (.inr (Network.conn_of_mem_members he₀ (hBA_edge e hez ha) hb))
        · exact .inr (.inr ((G.conn ω₀).trans' hac (Network.conn_of_mem_members he₀ ha hb)))
      exact (hv.resolve_left hvz).resolve_left hvB
    · intro hc
      exact G.conn_mono (show Function.update ω e_z false ≤ Function.update ω e_z true from
        fun e => by by_cases he : e = e_z <;> simp [he]) hc
  have hits (ω : E → Bool) :
      G.conn (Function.update ω e_z true) z v ↔ G.conn (Function.update ω e_z false) A v := by
    have hz : G.conn (Function.update ω e_z true) z A :=
      Network.conn_of_mem_members (e := e_z) (by simp) (by simp [hmem]) (by simp [hmem])
    rw [← same]
    exact ⟨fun h => (G.conn _).trans' ((G.conn _).symm' hz) h, (G.conn _).trans' hz⟩
  have misses (ω : E → Bool) : ¬G.conn (Function.update ω e_z false) z v :=
    fun hc => hvz (closed _ _ (by simp) hc)
  rw [bernProb_def, bernProb_def, bernExp_split p _ e_z,
    bernExp_split p ({ω | G.conn ω A v}.indicator 1) e_z]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hits, misses, same,
    ite_false, bernExp_const]
  ring

end SiteStars

end Percolation
