/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import Percolation.Influence.HyperedgeClock.Arms.PretrialCount

/-!
# Total interior probability of the first-port histories

Force the contact and one fresh neighbour open. The old state of the contact is known,
so recording just one bit suffices to reconstruct the word. At fair rates this costs a
factor of two, cancelled by the expected fraction of occupied coordinates.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset Function ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {arm : Bool} {γ : ArmState (PortLabel V E) V E}

private theorem force_charge (h : IsPretrial G a b arm γ) :
    ∃ f, ∀ ω, γ.Interior ω → Charged G (if arm then b else a) γ
      (update (update ω f true) γ.label.edge true) := by
  have hc := h.compatible 0
  have he : γ.label.edge ∈ γ.closed := hc.edge
  by_cases ht : γ.seed = (if arm then b else a)
  · refine ⟨γ.label.edge, fun ω hi => ⟨update_self .., ?_, Or.inl ht⟩⟩
    rwa [update_idem, update_idem, update_eq_self_iff.mpr (hi.2 _ he).symm]
  obtain ⟨f, hf, hm⟩ := h.exists_fresh ht
  have hne : f ≠ γ.label.edge := fun hfi => hf (hfi.symm ▸ hc.closed he)
  refine ⟨f, fun ω hi => ⟨update_self .., ?_, Or.inr ⟨f, hne, ?_, hm⟩⟩⟩
  · have he' : update ω f true γ.label.edge = false := by
      rw [update_of_ne hne.symm, hi.2 _ he]
    rw [update_idem, update_eq_self_iff.mpr he'.symm]
    have keep {e} (he : e ∈ γ.revealed) : update ω f true e = ω e :=
      update_of_ne (show e ≠ f from fun hef => hf (hef ▸ he)) ..
    exact ⟨fun e he => (keep (hc.positive he)).trans (hi.1 e he),
      fun e he => (keep (hc.closed he)).trans (hi.2 e he)⟩
  · rw [update_of_ne hne, update_self]

private theorem interior_prob_le_twice_charged (h : IsPretrial G a b arm γ) :
    bernProb (fun _ => 1 / 2) {ω | γ.Interior ω} ≤
      2 * bernProb (fun _ => 1 / 2) {ω | Charged G (if arm then b else a) γ ω} := by
  classical
  obtain ⟨f, hf⟩ := force_charge h
  let A : Finset (E → Bool) := {ω | γ.Interior ω}
  let B : Finset (E → Bool) := {ω | Charged G (if arm then b else a) γ ω}
  let push (ω : E → Bool) := (ω f, update (update ω f true) γ.label.edge true)
  have hmap : Set.MapsTo push ↑A ↑((univ : Finset Bool) ×ˢ B) := by
    intro ω hω
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hf ω (mem_filter.mp hω).2⟩⟩
  have hinj : Set.InjOn push ↑A := by
    intro x hx y hy hxy
    have he : γ.label.edge ∈ γ.closed := (h.compatible 0).edge
    funext e
    by_cases hi : e = γ.label.edge
    · subst e
      exact ((mem_filter.mp hx).2.2 _ he).trans ((mem_filter.mp hy).2.2 _ he).symm
    by_cases hfe : e = f
    · subst e; exact congrArg Prod.fst hxy
    simpa only [push, update_of_ne hi, update_of_ne hfe] using congrFun (congrArg Prod.snd hxy) e
  have hcard := card_le_card_of_injOn push hmap hinj
  rw [card_product, card_univ, Fintype.card_bool] at hcard
  rw [bernProb_half, bernProb_half, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem mean_open_count :
    bernExp (fun _ : E => 1 / 2) (fun ω => (#{e | ω e = true} : ℝ)) = Fintype.card E / 2 := by
  have h (ω : E → Bool) : (#{e | ω e = true} : ℝ) = ∑ e, bitInd (ω e) := by
    rw [natCast_card_filter]
    exact sum_congr rfl fun e _ => by cases ω e <;> simp
  simp only [h, bernExp_finset_sum, bernExp_bit, sum_const, card_univ, nsmul_eq_mul, mul_one_div]

/-- The sum of the initial interior probabilities is at most three per hyperedge, on each
arm. Only histories with a successful witness are counted. -/
theorem sum_pretrial_interiorProb_le (G : Network V E) (a b : V) (arm : Bool) :
    open scoped Classical in
    ∑ γ : ArmState (PortLabel V E) V E with IsPretrial G a b arm γ,
      γ.interiorProb ⟨⊥, fun _ => Real.log 2⟩ ≤ 3 * (Fintype.card E : ℝ) := by
  classical
  let S := univ.filter (IsPretrial G a b arm)
  let P := Charged G (if arm then b else a)
  have hp : IsBias (fun _ : E => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  have hcount (ω : E → Bool) : (∑ γ ∈ S, if P γ ω then (1 : ℝ) else 0) ≤
      3 * (#{e | ω e = true} : ℝ) := by
    rw [sum_boole]
    exact_mod_cast card_charged_le (G := G) (a := a) (b := b) (arm := arm) (ω := ω)
      (S.filter fun γ => P γ ω) fun _ h =>
        ⟨(mem_filter.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩
  have h := bernExp_mono hp hcount
  rw [bernExp_finset_sum, bernExp_const_mul, mean_open_count] at h
  simp only [bernExp_ite_one] at h
  simp only [ArmState.interiorProb, rateBias_const_log_two]
  refine (sum_le_sum fun _ hγ => interior_prob_le_twice_charged (mem_filter.mp hγ).2).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

end Percolation.Influence.HyperedgeClock
