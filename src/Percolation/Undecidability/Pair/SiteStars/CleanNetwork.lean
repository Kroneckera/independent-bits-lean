/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Defs

/-!
# The network of the two probes

The new slots and the old vertices form a disjoint sum. We describe the half-edges, switch and
monitors and characterize their incidences. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

section CleanStar

variable {h lL lR : ℕ} {T V₀ E₀ : Type*}

/-- The independent added sites of the clean two-star network. -/
inductive CleanStarSite (h lL lR : ℕ) : Type
  | armM (j : Fin h)
  | armH (j : Fin h)
  | switch
  | monM (j : Fin h)
  | monH (j : Fin h)
  | monSwitch
  | monL (a : Fin lL)
  | monR (b : Fin lR)
deriving DecidableEq

/-- `Fintype` instance for `CleanStarSite h lL lR`. -/
def cleanStarSiteEquiv (h lL lR : ℕ) :
    CleanStarSite h lL lR ≃
      (Fin h ⊕ Fin h) ⊕ (Unit ⊕ Unit) ⊕ ((Fin h ⊕ Fin h) ⊕ (Fin lL ⊕ Fin lR)) where
  toFun
    | .armM j => .inl (.inl j)
    | .armH j => .inl (.inr j)
    | .switch => .inr (.inl (.inl ()))
    | .monSwitch => .inr (.inl (.inr ()))
    | .monM j => .inr (.inr (.inl (.inl j)))
    | .monH j => .inr (.inr (.inl (.inr j)))
    | .monL a => .inr (.inr (.inr (.inl a)))
    | .monR b => .inr (.inr (.inr (.inr b)))
  invFun
    | .inl (.inl j) => .armM j
    | .inl (.inr j) => .armH j
    | .inr (.inl (.inl ())) => .switch
    | .inr (.inl (.inr ())) => .monSwitch
    | .inr (.inr (.inl (.inl j))) => .monM j
    | .inr (.inr (.inl (.inr j))) => .monH j
    | .inr (.inr (.inr (.inl a))) => .monL a
    | .inr (.inr (.inr (.inr b))) => .monR b
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with (j | j) | ((⟨⟩ | ⟨⟩) | ((j | j) | (a | b))) <;> rfl

/-- The clean sites form a finite type. -/
instance (h lL lR : ℕ) : Fintype (CleanStarSite h lL lR) :=
  Fintype.ofEquiv _ (cleanStarSiteEquiv h lL lR).symm

/-- `Fintype` instance for `StarSlot h lL lR`. -/
def starSlotEquiv (h lL lR : ℕ) :
    StarSlot h lL lR ≃
      ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
        ((Fin h ⊕ (Fin h ⊕ Fin h)) ⊕ ((Fin h ⊕ Fin h) ⊕ ((Fin h ⊕ Fin h) ⊕ (Fin h ⊕ Fin h)))) ⊕
        ((Fin lL ⊕ Fin lL) ⊕ (Fin lR ⊕ Fin lR)) where
  toFun
    | .rootC => .inl (.inl (.inl ()))
    | .rootD => .inl (.inl (.inr ()))
    | .switchU => .inl (.inr (.inl ()))
    | .switchW => .inl (.inr (.inr ()))
    | .mid j => .inr (.inl (.inl (.inl j)))
    | .markM j => .inr (.inl (.inl (.inr (.inl j))))
    | .sockM j => .inr (.inl (.inl (.inr (.inr j))))
    | .witM j => .inr (.inl (.inr (.inl (.inl j))))
    | .monM j => .inr (.inl (.inr (.inl (.inr j))))
    | .markH j => .inr (.inl (.inr (.inr (.inl (.inl j)))))
    | .sockH j => .inr (.inl (.inr (.inr (.inl (.inr j)))))
    | .witH j => .inr (.inl (.inr (.inr (.inr (.inl j)))))
    | .monH j => .inr (.inl (.inr (.inr (.inr (.inr j)))))
    | .tagL a => .inr (.inr (.inl (.inl a)))
    | .monL a => .inr (.inr (.inl (.inr a)))
    | .tagR b => .inr (.inr (.inr (.inl b)))
    | .monR b => .inr (.inr (.inr (.inr b)))
  invFun
    | .inl (.inl (.inl ())) => .rootC
    | .inl (.inl (.inr ())) => .rootD
    | .inl (.inr (.inl ())) => .switchU
    | .inl (.inr (.inr ())) => .switchW
    | .inr (.inl (.inl (.inl j))) => .mid j
    | .inr (.inl (.inl (.inr (.inl j)))) => .markM j
    | .inr (.inl (.inl (.inr (.inr j)))) => .sockM j
    | .inr (.inl (.inr (.inl (.inl j)))) => .witM j
    | .inr (.inl (.inr (.inl (.inr j)))) => .monM j
    | .inr (.inl (.inr (.inr (.inl (.inl j))))) => .markH j
    | .inr (.inl (.inr (.inr (.inl (.inr j))))) => .sockH j
    | .inr (.inl (.inr (.inr (.inr (.inl j))))) => .witH j
    | .inr (.inl (.inr (.inr (.inr (.inr j))))) => .monH j
    | .inr (.inr (.inl (.inl a))) => .tagL a
    | .inr (.inr (.inl (.inr a))) => .monL a
    | .inr (.inr (.inr (.inl b))) => .tagR b
    | .inr (.inr (.inr (.inr b))) => .monR b
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) |
      (((j | (j | j)) | ((j | j) | ((j | j) | (j | j)))) | ((a | a) | (b | b))) <;> rfl

/-- The star slots form a finite type. -/
instance (h lL lR : ℕ) : Fintype (StarSlot h lL lR) :=
  Fintype.ofEquiv _ (starSlotEquiv h lL lR).symm

/-- Member set of each added site in the clean two-star network over `V₀ ⊕ StarSlot h lL lR`. -/
def cleanStarMembers [DecidableEq V₀] (hh : 0 < h) (sd : StarData h lL lR T) (f₀ : T → V₀) :
    CleanStarSite h lL lR → Finset (V₀ ⊕ StarSlot h lL lR)
  | .armM j =>
      let rootSlot : StarSlot h lL lR := if (sd.arm j).side then .rootD else .rootC
      {.inr rootSlot, .inr (.mid j), .inr (.markM j), .inr (.sockM j), .inr (.witM j)} ∪
        ((univ.filter fun a : Fin lL => j ∈ sd.setL a).image fun a => .inr (.tagL a)) ∪
        ((univ.filter fun b : Fin lR => j ∈ sd.setR b).image fun b => .inr (.tagR b))
  | .armH j =>
      {.inr (.mid j), .inl (f₀ (sd.arm j).endpt),
        .inr (.markH j), .inr (.sockH j), .inr (.witH j)}
  | .switch =>
      {.inr .switchU} ∪ (univ.image fun j => .inr (.sockM j)) ∪
        (univ.image fun j => .inr (.sockH j))
  | .monM j => {.inr (.monM j), .inr (.markM j), .inr (.sockM j)}
  | .monH j => {.inr (.monH j), .inr (.markH j), .inr (.sockH j)}
  | .monSwitch => {.inr .switchW, .inr .switchU, .inr (.sockM ⟨0, hh⟩)}
  | .monL a => {.inr (.monL a), .inr (.tagL a), .inr .rootC}
  | .monR b => {.inr (.monR b), .inr (.tagR b), .inr .rootD}

/-- The clean two-star extension of any base network `G₀ : Network V₀ E₀`. -/
def cleanStarNet [DecidableEq V₀] (hh : 0 < h) (sd : StarData h lL lR T)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) :
    Network (V₀ ⊕ StarSlot h lL lR) (E₀ ⊕ CleanStarSite h lL lR) where
  members
    | .inl e => (G₀.members e).image Sum.inl
    | .inr s => cleanStarMembers hh sd f₀ s

/-- Terminal map for the clean two-star network: sends `sd.loc s` to `.inr s` and every other
terminal `t` (including all of `sd.V` and any ambient terminals outside `range sd.loc`) to
`.inl (f₀ t)`. -/
noncomputable def cleanStarEmb (sd : StarData h lL lR T) (f₀ : T → V₀) (t : T) :
    V₀ ⊕ StarSlot h lL lR :=
  letI := Classical.dec
  if hmem : ∃ s : StarSlot h lL lR, sd.loc s = t then .inr hmem.choose else .inl (f₀ t)

/-- The embedding sends a slot to the corresponding new vertex. -/
@[simp]
theorem cleanStarEmb_loc (sd : StarData h lL lR T) (f₀ : T → V₀) (s : StarSlot h lL lR) :
    cleanStarEmb sd f₀ (sd.loc s) = .inr s := by
  classical
  unfold cleanStarEmb
  have hmem : ∃ s' : StarSlot h lL lR, sd.loc s' = sd.loc s := ⟨s, rfl⟩
  rw [dite_eq_left hmem]
  exact congrArg Sum.inr (sd.loc_injective hmem.choose_spec)

/-- Away from the slots, the embedding agrees with the base embedding. -/
theorem cleanStarEmb_of_notMem_range (sd : StarData h lL lR T) (f₀ : T → V₀) {t : T}
    (ht : ∀ s, sd.loc s ≠ t) : cleanStarEmb sd f₀ t = .inl (f₀ t) := by
  classical
  unfold cleanStarEmb
  have hnot : ¬∃ s : StarSlot h lL lR, sd.loc s = t := fun ⟨s, hs⟩ => ht s hs
  rw [dite_eq_right hnot]

/-- Old endpoints retain their base embeddings. -/
theorem cleanStarEmb_of_mem_V (sd : StarData h lL lR T) (f₀ : T → V₀) {t : T} (ht : t ∈ sd.V) :
    cleanStarEmb sd f₀ t = .inl (f₀ t) :=
  cleanStarEmb_of_notMem_range sd f₀ fun s hEq => sd.loc_notMem_V s (hEq ▸ ht)

/-- Bias vector for the clean two-star extension. -/
def cleanStarBias (sd : StarData h lL lR T) (p₀ : E₀ → ℝ) (ε : ℝ) :
    E₀ ⊕ CleanStarSite h lL lR → ℝ
  | .inl e => p₀ e
  | .inr (.armM j) => (sd.arm j).rateX
  | .inr (.armH j) => (sd.arm j).rateY
  | .inr .switch => ε ^ 10
  | .inr (.monM _) => ε ^ 60
  | .inr (.monH _) => ε ^ 60
  | .inr .monSwitch => ε ^ 60
  | .inr (.monL _) => ε ^ 60
  | .inr (.monR _) => ε ^ 60

end CleanStar

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- Fast membership characterization for `.inr s` inside `cleanStarMembers`. -/
lemma inr_mem_cleanStarMembers_iff [DecidableEq V₀] (hh : 0 < h)
    (sd : StarData h lL lR T) (f₀ : T → V₀) (e : CleanStarSite h lL lR) (s : StarSlot h lL lR) :
    (Sum.inr s : V₀ ⊕ StarSlot h lL lR) ∈ cleanStarMembers hh sd f₀ e ↔
      match e with
      | .armM j =>
          s = (if (sd.arm j).side then .rootD else .rootC) ∨ s = .mid j ∨
          s = .markM j ∨ s = .sockM j ∨ s = .witM j ∨
          (∃ a, j ∈ sd.setL a ∧ s = .tagL a) ∨ (∃ b, j ∈ sd.setR b ∧ s = .tagR b)
      | .armH j => s = .mid j ∨ s = .markH j ∨ s = .sockH j ∨ s = .witH j
      | .switch => s = .switchU ∨ (∃ j, s = .sockM j) ∨ (∃ j, s = .sockH j)
      | .monM j => s = .monM j ∨ s = .markM j ∨ s = .sockM j
      | .monH j => s = .monH j ∨ s = .markH j ∨ s = .sockH j
      | .monSwitch => s = .switchW ∨ s = .switchU ∨ s = .sockM ⟨0, hh⟩
      | .monL a => s = .monL a ∨ s = .tagL a ∨ s = .rootC
      | .monR b => s = .monR b ∨ s = .tagR b ∨ s = .rootD := by
  cases e with
  | armM j =>
    simp only [cleanStarMembers, mem_union, mem_insert, mem_singleton, mem_image, mem_filter,
      mem_univ, true_and, Sum.inr.injEq, eq_comm (a := s), or_assoc]
  | armH j =>
    simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
  | switch =>
    simp only [cleanStarMembers, mem_union, mem_singleton, mem_image, mem_univ, true_and,
      Sum.inr.injEq, eq_comm (a := s), or_assoc]
  | monM j => simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq]
  | monH j => simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq]
  | monSwitch => simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq]
  | monL a => simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq]
  | monR b => simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inr.injEq]

/-- Fast membership characterization for `.inl v` inside `cleanStarMembers`. -/
lemma inl_mem_cleanStarMembers_iff [DecidableEq V₀] (hh : 0 < h)
    (sd : StarData h lL lR T) (f₀ : T → V₀) (e : CleanStarSite h lL lR) (v : V₀) :
    (Sum.inl v : V₀ ⊕ StarSlot h lL lR) ∈ cleanStarMembers hh sd f₀ e ↔
      match e with
      | .armH j => v = f₀ (sd.arm j).endpt
      | _ => False := by
  cases e with
  | armM j =>
    simp only [cleanStarMembers, mem_union, mem_insert, mem_singleton, mem_image, mem_filter,
      mem_univ, true_and, reduceCtorEq, and_false, exists_false, or_self]
  | armH j =>
    simp only [cleanStarMembers, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq,
      false_or, or_false]
  | switch =>
    simp only [cleanStarMembers, mem_union, mem_singleton, mem_image, mem_univ, true_and,
      reduceCtorEq, or_self, exists_false]
  | monM j => simp only [cleanStarMembers, mem_insert, mem_singleton, reduceCtorEq, or_self]
  | monH j => simp only [cleanStarMembers, mem_insert, mem_singleton, reduceCtorEq, or_self]
  | monSwitch => simp only [cleanStarMembers, mem_insert, mem_singleton, reduceCtorEq, or_self]
  | monL a => simp only [cleanStarMembers, mem_insert, mem_singleton, reduceCtorEq, or_self]
  | monR b => simp only [cleanStarMembers, mem_insert, mem_singleton, reduceCtorEq, or_self]

/-- No non-monitor terminal maps to a monitor slot under `cleanStarEmb`, and `cleanStarEmb` is
injective on `sd.nonMonSet` at every fresh slot. -/
lemma cleanStarEmb_nonMon_props [DecidableEq T] (sd : StarData h lL lR T) (f₀ : T → V₀)
    {v : T} (hv : v ∈ sd.nonMonSet) :
    (∀ j : Fin h, cleanStarEmb sd f₀ v ≠ .inr (.monM j)) ∧
    (∀ j : Fin h, cleanStarEmb sd f₀ v ≠ .inr (.monH j)) ∧
    (cleanStarEmb sd f₀ v ≠ .inr .switchW) ∧
    (∀ a : Fin lL, cleanStarEmb sd f₀ v ≠ .inr (.monL a)) ∧
    (∀ b : Fin lR, cleanStarEmb sd f₀ v ≠ .inr (.monR b)) ∧
    (∀ s : StarSlot h lL lR, v ≠ sd.loc s → cleanStarEmb sd f₀ v ≠ .inr s) := by
  have hloc : ∀ s₀ : StarSlot h lL lR,
      (∀ j, s₀ ≠ .monM j) → (∀ j, s₀ ≠ .monH j) → s₀ ≠ .switchW →
      (∀ a, s₀ ≠ .monL a) → (∀ b, s₀ ≠ .monR b) →
      (∀ j, cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr (.monM j)) ∧
      (∀ j, cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr (.monH j)) ∧
      (cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr .switchW) ∧
      (∀ a, cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr (.monL a)) ∧
      (∀ b, cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr (.monR b)) ∧
      (∀ s, sd.loc s₀ ≠ sd.loc s → cleanStarEmb sd f₀ (sd.loc s₀) ≠ .inr s) :=
    fun s₀ h1 h2 h3 h4 h5 => by
      simp only [cleanStarEmb_loc, ne_eq, Sum.inr.injEq]
      exact ⟨h1, h2, h3, h4, h5, fun s hne hEq => hne (congrArg sd.loc hEq)⟩
  simp only [StarData.nonMonSet, StarData.probeL, StarData.extSet, mem_union, mem_insert,
    mem_singleton, mem_image, mem_univ, true_and] at hv
  rcases hv with ((((((((((hV | hcd) | ⟨j, hj⟩) | hvU) | ⟨j, hj⟩) | ⟨j, hj⟩) |
    ⟨j, hj⟩) | ⟨j, hj⟩) | ⟨j, hj⟩) | ⟨j, hj⟩) | ⟨a, ha⟩) | ⟨b, hb⟩
  · rw [cleanStarEmb_of_mem_V sd f₀ hV]; simp
  · rcases hcd with hvc | hvd
    · rw [hvc]; exact hloc .rootC (by simp) (by simp) (by simp) (by simp) (by simp)
    · rw [hvd]; exact hloc .rootD (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.mid j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hvU]; exact hloc .switchU (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.markM j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.sockM j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.witM j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.markH j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.sockH j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hj]; exact hloc (.witH j) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← ha]; exact hloc (.tagL a) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [← hb]; exact hloc (.tagR b) (by simp) (by simp) (by simp) (by simp) (by simp)

end Percolation.SiteStars
