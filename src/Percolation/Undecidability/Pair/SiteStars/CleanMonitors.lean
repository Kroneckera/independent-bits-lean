/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanNetwork
public import Percolation.Undecidability.Pair.SiteTrigger.MonitorEdge
public import BernoulliCube.Pinned

/-!
# Exact readings of the clean monitors

We apply the single monitor identity to half-ports, the common switch and the tags. We also
define the intermediate biases that turn off the monitors and switch. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- All monitor residuals vanish identically in `cleanStarNet`. -/
lemma cleanStar_monitors_zero [Finite T] [DecidableEq T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBias sd p₀ ε)
    (∀ i : Fin (2 * h),
      StarData.MonitorResAt μ (sd.halfB i) (sd.halfA i) (sd.halfZ i)
        (ε ^ 60) 0 sd.nonMonSet) ∧
    StarData.MonitorResAt μ sd.U (sd.AM ⟨0, hp.h_pos⟩) sd.w
      (ε ^ 60) 0 sd.nonMonSet ∧
    (∀ a : Fin lL,
      StarData.MonitorResAt μ (sd.tagL a) sd.c (sd.monL a)
        (ε ^ 60) 0 sd.nonMonSet) ∧
    (∀ b : Fin lR,
      StarData.MonitorResAt μ (sd.tagR b) sd.d (sd.monR b)
        (ε ^ 60) 0 sd.nonMonSet) := by
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set p' := cleanStarBias sd p₀ ε
  have hnot_inl : ∀ (e₀ : E₀) (s : StarSlot h lL lR),
      (Sum.inr s : V₀ ⊕ StarSlot h lL lR) ∉ G'.members (.inl e₀) := fun e₀ s hm => by
    simp [G', cleanStarNet] at hm
  have mkMon : ∀ (sZ sB sA : StarSlot h lL lR) (s_ez : CleanStarSite h lL lR),
      p' (.inr s_ez) = ε ^ 60 →
      G'.members (.inr s_ez) = {.inr sZ, .inr sB, .inr sA} →
      (∀ s ≠ s_ez, .inr sZ ∉ cleanStarMembers hp.h_pos sd f₀ s) →
      (∀ s ≠ s_ez, .inr sB ∈ cleanStarMembers hp.h_pos sd f₀ s →
        .inr sA ∈ cleanStarMembers hp.h_pos sd f₀ s) →
      sZ ≠ sB → sZ ≠ sA →
      (∀ v ∈ sd.nonMonSet, f' v ≠ .inr sZ) →
      StarData.MonitorResAt (G'.termLaw f' p') (sd.loc sB) (sd.loc sA) (sd.loc sZ)
        (ε ^ 60) 0 sd.nonMonSet := by
    intro sZ sB sA s_ez hpe hmem hz_iso hBA hsZB hsZA hvZ
    obtain ⟨h1, h2, h3⟩ := monitorEdge_exact G' p' (.inr s_ez) (.inr sZ) (.inr sB) (.inr sA)
      hmem
      (fun e hne => match e with
        | .inl e₀ => hnot_inl e₀ sZ
        | .inr s => hz_iso s (fun h => hne (congrArg Sum.inr h)))
      (fun e hne hm => match e with
        | .inl e₀ => absurd hm (hnot_inl e₀ sB)
        | .inr s => hBA s (fun h => hne (congrArg Sum.inr h)) hm)
      (fun h => hsZB (Sum.inr.inj h)) (fun h => hsZA (Sum.inr.inj h))
    rw [hpe] at h1 h2 h3
    refine ⟨?_, ?_, fun v hv hvA hvB' => ?_⟩
    · simp only [connProb_termLaw, f', cleanStarEmb_loc, h1, sub_self, abs_zero, le_refl]
    · simp only [connProb_termLaw, f', cleanStarEmb_loc, h2, sub_self, abs_zero, le_refl]
    · simp only [connProb_termLaw, f', cleanStarEmb_loc]
      rw [h3 (cleanStarEmb sd f₀ v) (hvZ v hv)
        ((cleanStarEmb_nonMon_props sd f₀ hv).2.2.2.2.2 sB hvB'), sub_self, abs_zero]
  refine ⟨fun i => ?_, ?_, fun a => ?_, fun b => ?_⟩
  · unfold StarData.halfB StarData.halfA StarData.halfZ
    split_ifs with hi
    · set j : Fin h := ⟨i.val, hi⟩
      refine mkMon (.monM j) (.markM j) (.sockM j) (.monM j) rfl rfl ?_ ?_ (by simp) (by simp)
        (fun v hv => (cleanStarEmb_nonMon_props sd f₀ hv).1 j)
      · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm
        cases s <;> simp at hm
        · split_ifs at hm
        · exact hne (congrArg CleanStarSite.monM hm.symm)
      · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm ⊢
        cases s <;> simp only [reduceCtorEq, or_self, and_false, exists_false,
          or_false, false_or, StarSlot.markM.injEq, StarSlot.sockM.injEq] at hm ⊢
        · rcases hm with h1 | h2
          · split_ifs at h1
          · exact .inr h2
        · exact absurd (congrArg CleanStarSite.monM hm.symm) hne
    · set j : Fin h := ⟨i.val - h, by omega⟩
      refine mkMon (.monH j) (.markH j) (.sockH j) (.monH j) rfl rfl ?_ ?_ (by simp) (by simp)
        (fun v hv => (cleanStarEmb_nonMon_props sd f₀ hv).2.1 j)
      · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm
        cases s <;> simp at hm
        · split_ifs at hm
        · exact hne (congrArg CleanStarSite.monH hm.symm)
      · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm ⊢
        cases s <;> simp only [reduceCtorEq, or_self, and_false, exists_false,
          or_false, false_or, StarSlot.markH.injEq, StarSlot.sockH.injEq] at hm ⊢
        · split_ifs at hm
        · exact hm
        · exact absurd (congrArg CleanStarSite.monH hm.symm) hne
  · refine mkMon .switchW .switchU (.sockM ⟨0, hp.h_pos⟩) .monSwitch rfl rfl ?_ ?_
      (by simp) (by simp) (fun v hv => (cleanStarEmb_nonMon_props sd f₀ hv).2.2.1)
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm
      cases s <;> simp at hm
      · split_ifs at hm
      · exact hne rfl
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm ⊢
      cases s <;> simp only [reduceCtorEq, or_self, and_false, exists_false,
          or_false, false_or, StarSlot.sockM.injEq, exists_eq', or_true] at hm ⊢
      · split_ifs at hm
  · refine mkMon (.monL a) (.tagL a) .rootC (.monL a) rfl rfl ?_ ?_ (by simp) (by simp)
      (fun v hv => (cleanStarEmb_nonMon_props sd f₀ hv).2.2.2.1 a)
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm
      cases s <;> simp at hm
      · split_ifs at hm
      · exact hne (congrArg CleanStarSite.monL hm.symm)
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm ⊢
      cases s <;> simp only [reduceCtorEq, or_self, and_false, exists_false,
          or_false, false_or, StarSlot.tagL.injEq, exists_eq_right', or_true] at hm ⊢
      · rcases hm with h1 | h2
        · split_ifs at h1
        · simp [sd.setL_side a _ h2]
  · refine mkMon (.monR b) (.tagR b) .rootD (.monR b) rfl rfl ?_ ?_ (by simp) (by simp)
      (fun v hv => (cleanStarEmb_nonMon_props sd f₀ hv).2.2.2.2.1 b)
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm
      cases s <;> simp at hm
      · split_ifs at hm
      · exact hne (congrArg CleanStarSite.monR hm.symm)
    · intro s hne hm; rw [inr_mem_cleanStarMembers_iff] at hm ⊢
      cases s <;> simp only [reduceCtorEq, or_self, and_false, exists_false,
          or_false, false_or, StarSlot.tagR.injEq, exists_eq_right', or_true] at hm ⊢
      · rcases hm with h1 | h2
        · split_ifs at h1
        · simp [sd.setR_side b _ h2]

/-- Bias vector with all monitors turned off. -/
def cleanStarBiasNoMon (sd : StarData h lL lR T) (p₀ : E₀ → ℝ) (ε : ℝ) :
    E₀ ⊕ CleanStarSite h lL lR → ℝ
  | .inl e => p₀ e
  | .inr (.armM j) => (sd.arm j).rateX
  | .inr (.armH j) => (sd.arm j).rateY
  | .inr .switch => ε ^ 10
  | .inr (.monM _) => 0
  | .inr (.monH _) => 0
  | .inr .monSwitch => 0
  | .inr (.monL _) => 0
  | .inr (.monR _) => 0

/-- Bias vector with switch and all monitors turned off. -/
def cleanStarBiasClean (sd : StarData h lL lR T) (p₀ : E₀ → ℝ) :
    E₀ ⊕ CleanStarSite h lL lR → ℝ
  | .inl e => p₀ e
  | .inr (.armM j) => (sd.arm j).rateX
  | .inr (.armH j) => (sd.arm j).rateY
  | .inr .switch => 0
  | .inr (.monM _) => 0
  | .inr (.monH _) => 0
  | .inr .monSwitch => 0
  | .inr (.monL _) => 0
  | .inr (.monR _) => 0

/-- Bias vector with all added sites turned off. -/
def cleanStarBiasBase (p₀ : E₀ → ℝ) :
    E₀ ⊕ CleanStarSite h lL lR → ℝ
  | .inl e => p₀ e
  | .inr _ => 0

/-- The half-arm site corresponding to `i : Fin (2 * h)`. -/
def halfSite (i : Fin (2 * h)) : CleanStarSite h lL lR :=
  if hi : i.val < h then .armM ⟨i.val, hi⟩ else .armH ⟨i.val - h, by omega⟩

/-- Distinct half-ports use distinct clean sites. -/
lemma halfSite_injective :
    Function.Injective (halfSite (h := h) (lL := lL) (lR := lR)) := by
  intro i j hEq
  unfold halfSite at hEq
  by_cases hi : i.val < h <;> by_cases hj : j.val < h
  · simp only [dite_eq_left hi, dite_eq_left hj] at hEq
    exact Fin.ext (congrArg (Fin.val : Fin h → ℕ) (CleanStarSite.armM.inj hEq))
  · simp only [dite_eq_left hi, dite_eq_right hj] at hEq; cases hEq
  · simp only [dite_eq_right hi, dite_eq_left hj] at hEq; cases hEq
  · simp only [dite_eq_right hi, dite_eq_right hj] at hEq
    have h2 := congrArg (Fin.val : Fin h → ℕ) (CleanStarSite.armH.inj hEq)
    exact Fin.ext (by dsimp at h2; omega)

/-- Predicate that a vertex `v` is isolated in `G` under configuration `ω`. -/
lemma conn_eq_self_of_notMem_open {V E : Type*} (G : Network V E) (ω : E → Bool) (x : V)
    (hiso : ∀ e, ω e = true → x ∉ G.members e) {y : V} (hc : G.conn ω x y) : y = x := by
  refine G.mem_of_conn (W := {x}) ?_ hc rfl
  rintro e he a ha (rfl : a = x) b _
  exact (hiso e he ha).elim

end Percolation.SiteStars
