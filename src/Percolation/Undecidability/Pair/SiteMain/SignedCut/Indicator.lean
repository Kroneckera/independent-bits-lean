/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.SignedCut.Interpolation

/-!
# Signed cut indicators on partitions with no anchor leak

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact indicator characterization under `NoAnchorLeak` -/

/-- Port `x` is active in `π : Setoid (coreV n)` iff its mark `B_x` connects to its socket `A_x`.
-/
def portActiveInV {n : ℕ} (hn : siteMainOverhead ≤ n) (π : Setoid (coreV n)) (x : Port18) : Prop :=
  π (coreBInV hn x) (coreAInV hn x)

/-- No inactive port's mark or socket connects to any other port's mark or socket. -/
def NoAnchorLeak {n : ℕ} (hn : siteMainOverhead ≤ n) (π : Setoid (coreV n)) : Prop :=
  ∀ x : Port18, ¬portActiveInV hn π x →
    ∀ y : Port18, y ≠ x →
      ¬π (coreBInV hn x) (coreBInV hn y) ∧
      ¬π (coreBInV hn x) (coreAInV hn y) ∧
      ¬π (coreAInV hn x) (coreBInV hn y) ∧
      ¬π (coreAInV hn x) (coreAInV hn y)

/-- The exact cut-and-guard event on `coreV n` specified by `role`. -/
def roleMatchesCut {n : ℕ} (hn : siteMainOverhead ≤ n) (role : Port18 → PortRole)
    (π : Setoid (coreV n)) : Prop :=
  (∀ x, (role x = .red ∨ role x = .blue) → portActiveInV hn π x) ∧
  (∀ x, role x = .off → ¬portActiveInV hn π x) ∧
  (∀ x y, role x = .red → role y = .blue → ¬π (coreBInV hn x) (coreBInV hn y))

open scoped Classical in
/-- Under `NoAnchorLeak π`, `signedCutVal role π` is the exact `{0, 1}` indicator of
`roleMatchesCut role π`. -/
theorem signedCutVal_eq_indicator {n : ℕ} (hn : siteMainOverhead ≤ n)
    (role : Port18 → PortRole) {π : Setoid (coreV n)} (hno : NoAnchorLeak hn π) :
    signedCutVal hn role π = if roleMatchesCut hn role π then 1 else 0 := by
  classical
  have hmem_mand : ∀ (x : Port18) (k : ArmKind),
      armUsedByRole (role x) k = true → k.isOptional = false → (x, k) ∈ mandPairs role := by
    intro x k hu ho
    simp only [mandPairs, activePairs, mem_filter, mem_univ, true_and, hu, ho]
  -- Case 1: some required-active port `x₀` is actually inactive -> optional arm cancels in pairs
  by_cases hact : ∀ x, (role x = .red ∨ role x = .blue) → portActiveInV hn π x
  · -- Case 2: some `.off` port is actually active -> every `W` fails `noLRConn`
    by_cases hoff : ∀ x, role x = .off → ¬portActiveInV hn π x
    · -- Case 3: all required-active ports active and all `.off` ports inactive
      have honly : ∀ W ∈ (optPairs role).powerset, W ≠ ∅ → ¬noLRConn hn π (mandPairs role ∪ W) := by
        intro W hW hne hconn
        obtain ⟨p, hpW⟩ := Finset.ne_empty_iff_nonempty.1 hne
        have hpO := mem_powerset.1 hW hpW
        simp only [optPairs, activePairs, mem_filter, mem_univ, true_and] at hpO
        cases hr : role p.1 <;> cases hk : p.2
        all_goals
          rw [hr, hk] at hpO
          simp only [armUsedByRole, ArmKind.isOptional, and_self, Bool.false_eq_true,
            and_false, false_and] at hpO
        · -- `role p.1 = .red`, `p.2 = .sockOptBlue`
          have hm : (p.1, ArmKind.markRed) ∈ mandPairs role :=
            hmem_mand p.1 .markRed (by rw [hr]; rfl) rfl
          exact hconn (p.1, .markRed) (mem_union_left _ hm) p (mem_union_right _ hpW) rfl
            (by rw [hk]; rfl) (by rw [hk]; exact hact p.1 (.inl hr))
        · -- `role p.1 = .blue`, `p.2 = .sockOptRed`
          have hm : (p.1, ArmKind.markBlue) ∈ mandPairs role :=
            hmem_mand p.1 .markBlue (by rw [hr]; rfl) rfl
          exact hconn p (mem_union_right _ hpW) (p.1, .markBlue) (mem_union_left _ hm)
            (by rw [hk]; rfl) rfl (by rw [hk]; exact π.symm' (hact p.1 (.inr hr)))
      have hempty_iff : noLRConn hn π (mandPairs role ∪ ∅) ↔
          ∀ x y, role x = .red → role y = .blue → ¬π (coreBInV hn x) (coreBInV hn y) := by
        rw [union_empty]
        constructor
        · intro h x y hx hy
          have h1 : (x, ArmKind.markRed) ∈ mandPairs role :=
            hmem_mand x .markRed (by rw [hx]; rfl) rfl
          have h2 : (y, ArmKind.markBlue) ∈ mandPairs role :=
            hmem_mand y .markBlue (by rw [hy]; rfl) rfl
          exact h _ h1 _ h2 rfl rfl
        · intro h p₁ hp₁ p₂ hp₂ hs1 hs2 hconn
          simp only [mandPairs, activePairs, mem_filter, mem_univ, true_and] at hp₁ hp₂
          cases hr1 : role p₁.1 <;> cases hk1 : p₁.2
          all_goals
            rw [hr1, hk1] at hp₁; rw [hk1] at hs1
            simp only [armUsedByRole, ArmKind.isOptional, ArmKind.side, Bool.false_eq_true,
              Bool.true_eq_false, and_self, and_false, false_and] at hp₁ hs1
          · -- `p₁ = (x, .markRed)` (`role = .red`, `B_x`)
            cases hr2 : role p₂.1 <;> cases hk2 : p₂.2
            all_goals
              rw [hr2, hk2] at hp₂; rw [hk2] at hs2
              simp only [armUsedByRole, ArmKind.isOptional, ArmKind.side, Bool.false_eq_true,
                Bool.true_eq_false, and_self, and_false, false_and] at hp₂ hs2
            · rw [hk1, hk2] at hconn
              exact h p₁.1 p₂.1 hr1 hr2 hconn
            · rw [hk1, hk2] at hconn
              have hinact := hoff p₂.1 hr2
              have hne : p₁.1 ≠ p₂.1 := fun heq => by rw [heq, hr2] at hr1; cases hr1
              exact (hno p₂.1 hinact p₁.1 hne).1 (π.symm' hconn)
          · -- `p₁ = (x, .sockMandRed)` (`role = .off`, `A_x`)
            have hinact := hoff p₁.1 hr1
            cases hr2 : role p₂.1 <;> cases hk2 : p₂.2
            all_goals
              rw [hr2, hk2] at hp₂; rw [hk2] at hs2
              simp only [armUsedByRole, ArmKind.isOptional, ArmKind.side, Bool.false_eq_true,
                Bool.true_eq_false, and_self, and_false, false_and] at hp₂ hs2
            · rw [hk1, hk2] at hconn
              have hne : p₂.1 ≠ p₁.1 := fun heq => by rw [heq, hr1] at hr2; cases hr2
              exact (hno p₁.1 hinact p₂.1 hne).2.2.1 hconn
            · rw [hk1, hk2] at hconn
              by_cases hEq : p₂.1 = p₁.1
              · rw [hEq] at hconn; exact hinact (π.symm' hconn)
              · exact (hno p₁.1 hinact p₂.1 hEq).2.2.1 hconn
      unfold signedCutVal
      rw [sum_eq_single ∅ (fun W hW hne => by simp [honly W hW hne])
        (fun h => absurd (empty_mem_powerset _) h)]
      simp only [card_empty, pow_zero]
      have hmatch : roleMatchesCut hn role π ↔ noLRConn hn π (mandPairs role ∪ ∅) := by
        unfold roleMatchesCut; rw [hempty_iff]; exact ⟨fun h => h.2.2, fun h => ⟨hact, hoff, h⟩⟩
      by_cases hm : roleMatchesCut hn role π
      · rw [ite_eq_left hm, ite_eq_left (hmatch.1 hm)]
      · rw [ite_eq_right hm, ite_eq_right (mt hmatch.2 hm)]
    · push Not at hoff
      obtain ⟨x₀, hrx₀, hactx₀⟩ := hoff
      have hfail : ∀ W, ¬noLRConn hn π (mandPairs role ∪ W) := fun W hconn => by
        have h1 : (x₀, ArmKind.sockMandRed) ∈ mandPairs role :=
          hmem_mand x₀ .sockMandRed (by rw [hrx₀]; rfl) rfl
        have h2 : (x₀, ArmKind.markBlue) ∈ mandPairs role :=
          hmem_mand x₀ .markBlue (by rw [hrx₀]; rfl) rfl
        exact hconn _ (mem_union_left _ h1) _ (mem_union_left _ h2) rfl rfl (π.symm' hactx₀)
      have hnot : ¬roleMatchesCut hn role π := fun h => h.2.1 x₀ hrx₀ hactx₀
      rw [ite_eq_right hnot]
      unfold signedCutVal
      exact sum_eq_zero fun W _ => ite_eq_right (hfail W)
  · push Not at hact
    obtain ⟨x₀, hrx₀, hinact⟩ := hact
    have hnot : ¬roleMatchesCut hn role π := fun h => hinact (h.1 x₀ hrx₀)
    rw [ite_eq_right hnot]
    let p₀ : Port18 × ArmKind := (x₀, match role x₀ with | .red => .sockOptBlue | _ => .sockOptRed)
    have hp₀_opt : p₀ ∈ optPairs role := by
      rcases hrx₀ with hr | hb
      · simp only [p₀, optPairs, activePairs, mem_filter, mem_univ, true_and]
        rw [hr]; exact ⟨rfl, rfl⟩
      · simp only [p₀, optPairs, activePairs, mem_filter, mem_univ, true_and]
        rw [hb]; exact ⟨rfl, rfl⟩
    have hp₀_notMand : p₀ ∉ mandPairs role :=
      Finset.disjoint_right.1 (disjoint_mandPairs_optPairs role) hp₀_opt
    have hp₀_endpt : armEndptInV hn p₀.1 p₀.2 = coreAInV hn x₀ := by
      rcases hrx₀ with hr | hb
      · simp [p₀, hr]
      · simp [p₀, hb]
    have hp₀_iso : ∀ q ∈ activePairs role, q ≠ p₀ →
        ¬π (armEndptInV hn p₀.1 p₀.2) (armEndptInV hn q.1 q.2) := by
      intro q hq hne
      rw [hp₀_endpt]
      by_cases hx : q.1 = x₀
      · -- Only other active arm at `x₀` is the mark (`B_{x₀}`), separated from `A_{x₀}`
        simp only [activePairs, mem_filter, mem_univ, true_and] at hq
        rcases hrx₀ with hr | hb
        · rw [hx, hr] at hq
          cases hq2 : q.2 <;> simp only [hq2, armUsedByRole, Bool.false_eq_true] at hq
          · rw [hx]; exact fun hc => hinact (π.symm' hc)
          · exact absurd (Prod.ext hx (by simp [p₀, hr, hq2])) hne
        · rw [hx, hb] at hq
          cases hq2 : q.2 <;> simp only [hq2, armUsedByRole, Bool.false_eq_true] at hq
          · rw [hx]; exact fun hc => hinact (π.symm' hc)
          · exact absurd (Prod.ext hx (by simp [p₀, hb, hq2])) hne
      · cases hq2 : q.2
        · exact (hno x₀ hinact q.1 hx).2.2.1
        · exact (hno x₀ hinact q.1 hx).2.2.1
        · exact (hno x₀ hinact q.1 hx).2.2.2
        · exact (hno x₀ hinact q.1 hx).2.2.2
        · exact (hno x₀ hinact q.1 hx).2.2.2
    have hinv : ∀ W ∈ (optPairs role).powerset, p₀ ∉ W →
        (noLRConn hn π (mandPairs role ∪ insert p₀ W) ↔ noLRConn hn π (mandPairs role ∪ W)) := by
      intro W hW _
      have hsub : mandPairs role ∪ W ⊆ activePairs role :=
        union_subset (filter_subset _ _) ((mem_powerset.1 hW).trans (filter_subset _ _))
      constructor
      · intro h q₁ hq₁ q₂ hq₂ hs1 hs2
        exact h q₁ (by simp only [mem_union, mem_insert] at hq₁ ⊢; tauto)
          q₂ (by simp only [mem_union, mem_insert] at hq₂ ⊢; tauto) hs1 hs2
      · intro h q₁ hq₁ q₂ hq₂ hs1 hs2
        have hq₁' : q₁ = p₀ ∨ q₁ ∈ mandPairs role ∪ W := by
          simp only [mem_union, mem_insert] at hq₁ ⊢; tauto
        have hq₂' : q₂ = p₀ ∨ q₂ ∈ mandPairs role ∪ W := by
          simp only [mem_union, mem_insert] at hq₂ ⊢; tauto
        rcases hq₁' with rfl | h1 <;> rcases hq₂' with rfl | h2
        · rw [hs1] at hs2; cases hs2
        · exact hp₀_iso q₂ (hsub h2) (fun heq => by rw [heq, hs1] at hs2; cases hs2)
        · exact fun hc => hp₀_iso q₁ (hsub h1)
            (fun heq => by rw [heq, hs2] at hs1; cases hs1) (π.symm' hc)
        · exact h q₁ h1 q₂ h2 hs1 hs2
    -- Split `(optPairs role).powerset` into `p₀ ∉ W` and `p₀ ∈ W`; pairs cancel
    unfold signedCutVal
    rw [← sum_filter_add_sum_filter_not (optPairs role).powerset (fun W => p₀ ∉ W)]
    have hpair : ∑ W ∈ (optPairs role).powerset.filter (fun W => ¬p₀ ∉ W),
        (if noLRConn hn π (mandPairs role ∪ W) then (-1 : ℝ) ^ W.card else 0) =
      -(∑ W ∈ (optPairs role).powerset.filter (fun W => p₀ ∉ W),
        (if noLRConn hn π (mandPairs role ∪ W) then (-1 : ℝ) ^ W.card else 0)) := by
      rw [← sum_neg_distrib]
      refine Finset.sum_bij (fun W _ => W.erase p₀) (fun W hW => ?_)
        (fun W₁ hW₁ W₂ hW₂ hEq => ?_) (fun W hW => ?_) (fun W hW => ?_)
      · simp only [mem_filter, mem_powerset, not_not] at hW ⊢
        exact ⟨(erase_subset _ _).trans hW.1, notMem_erase _ _⟩
      · simp only [mem_filter, mem_powerset, not_not] at hW₁ hW₂
        rw [← insert_erase hW₁.2, ← insert_erase hW₂.2, hEq]
      · simp only [mem_filter, mem_powerset, not_not] at hW ⊢
        refine ⟨insert p₀ W, ⟨insert_subset hp₀_opt hW.1, mem_insert_self _ _⟩,
          erase_insert hW.2⟩
      · simp only [mem_filter, mem_powerset, not_not] at hW
        have hW' : W.erase p₀ ∈ (optPairs role).powerset :=
          mem_powerset.2 ((erase_subset _ _).trans hW.1)
        have hW_eq : W = insert p₀ (W.erase p₀) := (insert_erase hW.2).symm
        have hcard : W.card = (W.erase p₀).card + 1 := by
          conv_lhs => rw [hW_eq]
          rw [card_insert_of_notMem (notMem_erase _ _)]
        have hiff := hinv (W.erase p₀) hW' (notMem_erase _ _)
        rw [← hW_eq] at hiff
        by_cases hc : noLRConn hn π (mandPairs role ∪ W.erase p₀)
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc, hcard, pow_succ]; ring
        · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc, neg_zero]
    rw [hpair, add_neg_cancel]

end Percolation.SiteMain
