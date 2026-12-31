/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanTags

/-!
# Exact reading of the two stars

Partitioning by the old configuration and the two half-words gives an independent arm selection.
The alternating tag reading normalizes the cost of muting the selected root halves. See
`GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- Deterministic 2-coloring characterization of `c ∼ d` in `cleanStarNet` when switch and all
monitors are off and excluded root halves are off. -/
private lemma cleanStar_root_conn_iff [DecidableEq V₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀)
    (a : Fin lL) (b : Fin lR) (ω₀ : E₀ → Bool) (ωA : Fin h ⊕ Fin h → Bool)
    (hL : ∀ j ∈ sd.setL a, ωA (.inl j) = false) (hR : ∀ j ∈ sd.setR b, ωA (.inl j) = false) :
    let ω : E₀ ⊕ CleanStarSite h lL lR → Bool := Sum.elim ω₀ fun s =>
      match s with | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false
    (cleanStarNet hh sd G₀ f₀).conn ω (.inr .rootC) (.inr .rootD) ↔
      ¬sd.starNoConnEvent ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b
        (fun j => ωA (.inl j) && ωA (.inr j)) := by
  classical
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set ω : E₀ ⊕ CleanStarSite h lL lR → Bool := Sum.elim ω₀ fun s =>
    match s with | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false
  constructor
  · intro hc hno
    let inLeftV (v : V₀) : Bool := decide (∃ j₁ : Fin h,
      (sd.arm j₁).side = false ∧ ωA (.inl j₁) = true ∧ ωA (.inr j₁) = true ∧
      G₀.conn ω₀ (f₀ (sd.arm j₁).endpt) v)
    let col : V₀ ⊕ StarSlot h lL lR → Bool := fun x => match x with
      | .inl v => inLeftV v
      | .inr .rootC => true
      | .inr (.tagL _) => true
      | .inr (.mid j) =>
          if ωA (.inl j) = true then decide ((sd.arm j).side = false)
          else if ωA (.inr j) = true then inLeftV (f₀ (sd.arm j).endpt) else false
      | .inr (.markM j) => decide ((sd.arm j).side = false)
      | .inr (.sockM j) => decide ((sd.arm j).side = false)
      | .inr (.witM j) => decide ((sd.arm j).side = false)
      | .inr (.markH j) => inLeftV (f₀ (sd.arm j).endpt)
      | .inr (.sockH j) => inLeftV (f₀ (sd.arm j).endpt)
      | .inr (.witH j) => inLeftV (f₀ (sd.arm j).endpt)
      | .inr _ => false
    have hle : G'.conn ω ≤ Setoid.ker col := Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => by
      change col x = col y
      rcases e with e₀ | s
      · simp only [G', cleanStarNet, mem_image] at hx hy
        obtain ⟨vx, hvx, rfl⟩ := hx; obtain ⟨vy, hvy, rfl⟩ := hy
        have hxy : G₀.conn ω₀ vx vy := Network.conn_of_mem_members he hvx hvy
        simp only [col, inLeftV, decide_eq_decide]
        exact ⟨fun ⟨j₁, hs, h1, h2, h0⟩ => ⟨j₁, hs, h1, h2, (G₀.conn ω₀).trans' h0 hxy⟩,
          fun ⟨j₁, hs, h1, h2, h0⟩ =>
            ⟨j₁, hs, h1, h2, (G₀.conn ω₀).trans' h0 ((G₀.conn ω₀).symm' hxy)⟩⟩
      · cases s with
        | armM j =>
          have hj : ωA (.inl j) = true := he
          have hmem_col : ∀ w ∈ G'.members (.inr (.armM j)),
              col w = decide ((sd.arm j).side = false) := by
            intro w hw
            rcases w with v₀ | sl
            · rw [show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
                inl_mem_cleanStarMembers_iff] at hw
              exact False.elim hw
            · rw [show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
                inr_mem_cleanStarMembers_iff] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
              · cases hs : (sd.arm j).side <;> simp [col]
              · simp [col, hj]
              · simp [col]
              · simp [col]
              · simp [col]
              · simp [col, sd.setL_side a' j ha']
              · simp [col, sd.setR_side b' j hb']
          rw [hmem_col x hx, hmem_col y hy]
        | armH j =>
          have hjH : ωA (.inr j) = true := he
          have hmem_col : ∀ w ∈ G'.members (.inr (.armH j)),
              col w = inLeftV (f₀ (sd.arm j).endpt) := by
            intro w hw
            rcases w with v₀ | sl
            · rw [show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
                inl_mem_cleanStarMembers_iff] at hw
              exact congrArg inLeftV hw
            · rw [show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
                inr_mem_cleanStarMembers_iff] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · dsimp only [col]
                by_cases hjM : ωA (.inl j) = true
                · rw [ite_eq_left hjM]
                  cases hs : (sd.arm j).side
                  · simp only [decide_true]; symm
                    simp only [inLeftV, decide_eq_true_eq]
                    exact ⟨j, hs, hjM, hjH, Setoid.refl' _ _⟩
                  · simp only [Bool.true_eq_false, decide_false]; symm
                    simp only [inLeftV, decide_eq_false_iff_not, not_exists, not_and]
                    intro j₁ hs₁ hM₁ hH₁ hconn
                    have hj1_not : j₁ ∉ sd.setL a := fun hm => by
                      rw [hL j₁ hm] at hM₁; cases hM₁
                    have hj_not : j ∉ sd.setR b := fun hm => by
                      rw [hR j hm] at hjM; cases hjM
                    exact hno j₁ j hs₁ hs hj1_not hj_not (by simp [hM₁, hH₁]) (by simp [hjM, hjH])
                      hconn
                · rw [ite_eq_right hjM, ite_eq_left hjH]
              · rfl
              · rfl
              · rfl
          rw [hmem_col x hx, hmem_col y hy]
        | switch => exact absurd he Bool.false_ne_true
        | monM _ => exact absurd he Bool.false_ne_true
        | monH _ => exact absurd he Bool.false_ne_true
        | monSwitch => exact absurd he Bool.false_ne_true
        | monL _ => exact absurd he Bool.false_ne_true
        | monR _ => exact absurd he Bool.false_ne_true
    have hEq := hle hc
    change col (.inr .rootC) = col (.inr .rootD) at hEq
    simp [col] at hEq
  · intro hnot
    unfold StarData.starNoConnEvent at hnot
    push Not at hnot
    obtain ⟨j₁, j₂, hs₁, hs₂, _, _, hsel₁, hsel₂, hconn⟩ := hnot
    simp only [Bool.and_eq_true] at hsel₁ hsel₂
    obtain ⟨hM1, hH1⟩ := hsel₁
    obtain ⟨hM2, hH2⟩ := hsel₂
    have h1 : G'.conn ω (.inr .rootC) (.inr (.mid j₁)) :=
      Network.conn_of_mem_members (G := G') (ω := ω) (e := .inr (.armM j₁)) hM1
        (by rw [show G'.members (.inr (.armM j₁)) = cleanStarMembers hh sd f₀ (.armM j₁) from rfl,
              inr_mem_cleanStarMembers_iff]; left; simp [hs₁])
        (by rw [show G'.members (.inr (.armM j₁)) = cleanStarMembers hh sd f₀ (.armM j₁) from rfl,
              inr_mem_cleanStarMembers_iff]; exact .inr (.inl rfl))
    have h2 : G'.conn ω (.inr (.mid j₁)) (.inl (f₀ (sd.arm j₁).endpt)) :=
      Network.conn_of_mem_members (G := G') (ω := ω) (e := .inr (.armH j₁)) hH1
        (by rw [show G'.members (.inr (.armH j₁)) = cleanStarMembers hh sd f₀ (.armH j₁) from rfl,
              inr_mem_cleanStarMembers_iff]; exact .inl rfl)
        (by rw [show G'.members (.inr (.armH j₁)) = cleanStarMembers hh sd f₀ (.armH j₁) from rfl,
              inl_mem_cleanStarMembers_iff])
    have h3 : G'.conn ω (.inl (f₀ (sd.arm j₁).endpt)) (.inl (f₀ (sd.arm j₂).endpt)) := by
      have hlift : G₀.conn ω₀ ≤ (G'.conn ω).comap Sum.inl :=
        Setoid.eqvGen_le fun u v ⟨e₀, he₀, hu, hv⟩ =>
          Network.conn_of_mem_members (G := G') (ω := ω) (e := .inl e₀) he₀
            (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
      exact hlift hconn
    have h4 : G'.conn ω (.inl (f₀ (sd.arm j₂).endpt)) (.inr (.mid j₂)) :=
      Network.conn_of_mem_members (G := G') (ω := ω) (e := .inr (.armH j₂)) hH2
        (by rw [show G'.members (.inr (.armH j₂)) = cleanStarMembers hh sd f₀ (.armH j₂) from rfl,
              inl_mem_cleanStarMembers_iff])
        (by rw [show G'.members (.inr (.armH j₂)) = cleanStarMembers hh sd f₀ (.armH j₂) from rfl,
              inr_mem_cleanStarMembers_iff]; exact .inl rfl)
    have h5 : G'.conn ω (.inr (.mid j₂)) (.inr .rootD) :=
      Network.conn_of_mem_members (G := G') (ω := ω) (e := .inr (.armM j₂)) hM2
        (by rw [show G'.members (.inr (.armM j₂)) = cleanStarMembers hh sd f₀ (.armM j₂) from rfl,
              inr_mem_cleanStarMembers_iff]; exact .inr (.inl rfl))
        (by rw [show G'.members (.inr (.armM j₂)) = cleanStarMembers hh sd f₀ (.armM j₂) from rfl,
              inr_mem_cleanStarMembers_iff]; left; simp [hs₂])
    exact (G'.conn ω).trans' h1 ((G'.conn ω).trans' h2
      ((G'.conn ω).trans' h3 ((G'.conn ω).trans' h4 h5)))

open Classical in
/-- Inclusion-exclusion numerator for `starReading` under `cleanStarBiasClean`. -/
private lemma cleanStar_reading_num_eq [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) (a : Fin lL) (b : Fin lR) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let pC := cleanStarBiasClean sd p₀
    connProb (G'.termLaw f' pC) sd.c sd.d - connProb (G'.termLaw f' pC) (sd.tagL a) sd.d -
    connProb (G'.termLaw f' pC) sd.c (sd.tagR b) +
    connProb (G'.termLaw f' pC) (sd.tagL a) (sd.tagR b) =
    bernExp pC (fun ω =>
      if (∀ j ∈ sd.setL a ∪ sd.setR b, ω (.inr (.armM j)) = false) ∧
          G'.conn ω (.inr .rootC) (.inr .rootD)
      then 1 else 0) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pC := cleanStarBiasClean sd p₀
  simp only [connProb_termLaw, bernProb_def, ← bernExp_sub, ← bernExp_add]
  refine bernExp_congr_of_pinned fun ω h0 _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, f',
    StarData.c, StarData.d, StarData.tagL, StarData.tagR, cleanStarEmb_loc]
  by_cases hL : ∃ j ∈ sd.setL a, ω (.inr (.armM j)) = true
  · obtain ⟨j, hj, ht⟩ := hL
    have hTa : G'.conn ω (.inr (.tagL a)) (.inr .rootC) :=
      Network.conn_of_mem_members ht
        (by rw [show G'.members (.inr (.armM j)) =
              cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl, inr_mem_cleanStarMembers_iff]
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, hj, rfl⟩))))))
        (by rw [show G'.members (.inr (.armM j)) =
              cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl, inr_mem_cleanStarMembers_iff]
            left; simp [sd.setL_side a j hj])
    have e1 : G'.conn ω (.inr (.tagL a)) (.inr .rootD) ↔
        G'.conn ω (.inr .rootC) (.inr .rootD) :=
      ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hTa) h, fun h => (G'.conn ω).trans' hTa h⟩
    have e2 : G'.conn ω (.inr (.tagL a)) (.inr (.tagR b)) ↔
        G'.conn ω (.inr .rootC) (.inr (.tagR b)) :=
      ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hTa) h, fun h => (G'.conn ω).trans' hTa h⟩
    have hnf : ¬∀ j ∈ sd.setL a ∪ sd.setR b, ω (.inr (.armM j)) = false := fun hall => by
      have := hall j (mem_union_left _ hj); rw [ht] at this; cases this
    simp only [e1, e2, sub_self, zero_sub, neg_add_cancel]
    symm; exact ite_eq_right fun h => hnf h.1
  · by_cases hR : ∃ j ∈ sd.setR b, ω (.inr (.armM j)) = true
    · obtain ⟨j, hj, ht⟩ := hR
      have hTb : G'.conn ω (.inr (.tagR b)) (.inr .rootD) :=
        Network.conn_of_mem_members ht
          (by rw [show G'.members (.inr (.armM j)) =
                cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl, inr_mem_cleanStarMembers_iff]
              exact .inr (.inr (.inr (.inr (.inr (.inr ⟨b, hj, rfl⟩))))))
          (by rw [show G'.members (.inr (.armM j)) =
                cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl, inr_mem_cleanStarMembers_iff]
              left; simp [sd.setR_side b j hj])
      have e1 : G'.conn ω (.inr .rootC) (.inr (.tagR b)) ↔
          G'.conn ω (.inr .rootC) (.inr .rootD) :=
        ⟨fun h => (G'.conn ω).trans' h hTb, fun h => (G'.conn ω).trans' h ((G'.conn ω).symm' hTb)⟩
      have e2 : G'.conn ω (.inr (.tagL a)) (.inr (.tagR b)) ↔
          G'.conn ω (.inr (.tagL a)) (.inr .rootD) :=
        ⟨fun h => (G'.conn ω).trans' h hTb, fun h => (G'.conn ω).trans' h ((G'.conn ω).symm' hTb)⟩
      have hnf : ¬∀ j ∈ sd.setL a ∪ sd.setR b, ω (.inr (.armM j)) = false := fun hall => by
        have := hall j (mem_union_right _ hj); rw [ht] at this; cases this
      simp only [e1, e2]
      have hlhs : (if G'.conn ω (.inr .rootC) (.inr .rootD) then (1 : ℝ) else 0) -
          (if G'.conn ω (.inr (.tagL a)) (.inr .rootD) then 1 else 0) -
          (if G'.conn ω (.inr .rootC) (.inr .rootD) then 1 else 0) +
          (if G'.conn ω (.inr (.tagL a)) (.inr .rootD) then 1 else 0) = 0 := by ring
      rw [hlhs]
      symm; exact ite_eq_right fun h => hnf h.1
    · have hallL : ∀ j ∈ sd.setL a, ω (.inr (.armM j)) = false := fun j hj =>
        Bool.eq_false_iff.2 fun ht => hL ⟨j, hj, ht⟩
      have hallR : ∀ j ∈ sd.setR b, ω (.inr (.armM j)) = false := fun j hj =>
        Bool.eq_false_iff.2 fun ht => hR ⟨j, hj, ht⟩
      have hall : ∀ j ∈ sd.setL a ∪ sd.setR b, ω (.inr (.armM j)) = false := fun j hj =>
        (mem_union.1 hj).elim (hallL j) (hallR j)
      have hisoL := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.1 a hallL
      have hisoR := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.2 b hallR
      have hn1 : ¬G'.conn ω (.inr (.tagL a)) (.inr .rootD) := fun hc => by
        have := conn_eq_self_of_notMem_open G' ω _ (by simpa [f', StarData.tagL] using hisoL) hc
        cases this
      have hn2 : ¬G'.conn ω (.inr .rootC) (.inr (.tagR b)) := fun hc => by
        have := conn_eq_self_of_notMem_open G' ω _ (by simpa [f', StarData.tagR] using hisoR)
          ((G'.conn ω).symm' hc)
        cases this
      have hn3 : ¬G'.conn ω (.inr (.tagL a)) (.inr (.tagR b)) := fun hc => by
        have := conn_eq_self_of_notMem_open G' ω _ (by simpa [f', StarData.tagL] using hisoL) hc
        cases this
      simp only [hn1, hn2, hn3, ↓reduceIte, sub_zero, add_zero]
      by_cases hc : G'.conn ω (.inr .rootC) (.inr .rootD)
      · rw [ite_eq_left hc, ite_eq_left ⟨hall, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]

/-- Factor `bernExp (cleanStarBiasClean sd p₀)` into `E₀` and `Fin h ⊕ Fin h`. -/
private lemma cleanStar_bernExp_factor [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) (p₀ : E₀ → ℝ)
    (F : (E₀ ⊕ CleanStarSite h lL lR → Bool) → ℝ) :
    bernExp (cleanStarBiasClean sd p₀) F =
      bernExp p₀ fun ω₀ =>
        bernExp (Sum.elim (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY)) fun ωA =>
          F (Sum.elim ω₀ fun s => match s with
            | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false) := by
  set pC := cleanStarBiasClean sd p₀
  let rateArm : Fin h ⊕ Fin h → ℝ :=
    Sum.elim (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY)
  let pS : CleanStarSite h lL lR → ℝ := fun s => pC (.inr s)
  have hpC_eq : pC = Sum.elim p₀ pS := funext fun e => by cases e <;> rfl
  rw [hpC_eq, bernExp_sumElim]
  refine bernExp_congr p₀ fun ω₀ => ?_
  let eqv := cleanStarSiteEquiv h lL lR
  let q0 : (Unit ⊕ Unit) ⊕ ((Fin h ⊕ Fin h) ⊕ (Fin lL ⊕ Fin lR)) → ℝ := fun _ => 0
  have hpS_eq : pS = (Sum.elim rateArm q0) ∘ eqv := funext fun s => by cases s <;> rfl
  rw [bernExp, ← Equiv.sum_comp (Equiv.arrowCongr eqv (Equiv.refl Bool)).symm]
  have hEq : (∑ x : ((Fin h ⊕ Fin h) ⊕ (Unit ⊕ Unit) ⊕
        ((Fin h ⊕ Fin h) ⊕ (Fin lL ⊕ Fin lR)) → Bool),
      bernWeight pS ((Equiv.arrowCongr eqv (Equiv.refl Bool)).symm x) *
        F (Sum.elim ω₀ ((Equiv.arrowCongr eqv (Equiv.refl Bool)).symm x))) =
      bernExp (Sum.elim rateArm q0) fun x => F (Sum.elim ω₀ fun s => x (eqv s)) := by
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [bernWeight, bernWeight, hpS_eq]
    exact Fintype.prod_equiv eqv _ _ fun s => rfl
  rw [hEq, bernExp_sumElim]
  refine bernExp_congr rateArm fun ωA => ?_
  rw [bernExp_congr_of_pinned (p := q0)
    (g := fun _ => F (Sum.elim ω₀ fun s => match s with
      | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false))
    fun ωZ h0Z _ => congrArg F (funext fun e => by
      rcases e with e₀ | s
      · rfl
      · cases s <;> simp [eqv, cleanStarSiteEquiv, h0Z _ rfl]), bernExp_const]

/-- Exact `starReading` identity under `cleanStarBiasClean`. -/
lemma cleanStar_clean_reading [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) (a : Fin lL) (b : Fin lR) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    sd.starReading (G'.termLaw f' (cleanStarBiasClean sd p₀)) a b =
      bernExp p₀ (fun ω₀ => sd.starNoConnProb
        ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set D := (∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) * ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (hp.denom_ge_half a b)
  let rateArm : Fin h ⊕ Fin h → ℝ :=
    Sum.elim (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY)
  rw [StarData.starReading, cleanStar_reading_num_eq sd hp G₀ f₀ p₀ a b,
    cleanStar_bernExp_factor sd p₀]
  have hinner : ∀ ω₀ : E₀ → Bool,
      bernExp rateArm (fun ωA =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, ωA (.inl j) = false) ∧
            G'.conn (Sum.elim ω₀ fun s => match s with
              | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false)
              (.inr .rootC) (.inr .rootD)
        then 1 else 0) =
      D * (1 - sd.starNoConnProb ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b) := by
    intro ω₀
    set π₀ : Setoid sd.V := (G₀.conn ω₀).comap fun v : sd.V => f₀ v.val
    let F_sel : (Fin h → Bool) → ℝ := fun sel => if ¬sd.starNoConnEvent π₀ a b sel then 1 else 0
    have hF_indep : ∀ sel₁ sel₂ : Fin h → Bool,
        (∀ j ∉ sd.setL a ∪ sd.setR b, sel₁ j = sel₂ j) → F_sel sel₁ = F_sel sel₂ := by
      intro sel₁ sel₂ hEq
      have hiff : sd.starNoConnEvent π₀ a b sel₁ ↔ sd.starNoConnEvent π₀ a b sel₂ := by
        unfold StarData.starNoConnEvent
        refine forall_congr' fun j₁ => forall_congr' fun j₂ =>
          imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun hj₁ => imp_congr_right fun hj₂ => ?_
        have h1 : j₁ ∉ sd.setL a ∪ sd.setR b := by
          rw [mem_union]; push Not; refine ⟨hj₁, fun hR => ?_⟩
          have := sd.setR_side b j₁ hR; simp_all
        have h2 : j₂ ∉ sd.setL a ∪ sd.setR b := by
          rw [mem_union]; push Not; refine ⟨fun hL => ?_, hj₂⟩
          have := sd.setL_side a j₂ hL; simp_all
        rw [hEq j₁ h1, hEq j₂ h2]
      simp [F_sel, hiff]
    have hcongr : bernExp rateArm (fun ωA =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, ωA (.inl j) = false) ∧
            G'.conn (Sum.elim ω₀ fun s => match s with
              | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false)
              (.inr .rootC) (.inr .rootD)
        then 1 else 0) =
        bernExp rateArm (fun ωA =>
          if ∀ j ∈ sd.setL a ∪ sd.setR b, ωA (.inl j) = false then
            F_sel (fun j => ωA (.inl j) && ωA (.inr j)) else 0) := by
      refine bernExp_congr rateArm fun ωA => ?_
      by_cases hS : ∀ j ∈ sd.setL a ∪ sd.setR b, ωA (.inl j) = false
      · have hL : ∀ j ∈ sd.setL a, ωA (.inl j) = false := fun j hj => hS j (mem_union_left _ hj)
        have hR : ∀ j ∈ sd.setR b, ωA (.inl j) = false := fun j hj => hS j (mem_union_right _ hj)
        have hiff := cleanStar_root_conn_iff hp.h_pos sd G₀ f₀ a b ω₀ ωA hL hR
        rw [ite_eq_left hS]
        by_cases hc : ¬sd.starNoConnEvent π₀ a b (fun j => ωA (.inl j) && ωA (.inr j))
        · rw [ite_eq_left ⟨hS, hiff.2 hc⟩]
          simp only [F_sel, ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc (hiff.1 h.2))]
          simp only [F_sel, ite_eq_right hc]
      · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1)]
    rw [hcongr]
    have harm := bernExp_armSel_eq (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY)
      (sd.setL a ∪ sd.setR b) F_sel hF_indep
    have hdisj : Disjoint (sd.setL a) (sd.setR b) :=
      Finset.disjoint_left.2 fun j hjL hjR => by
        have h1 := sd.setL_side a j hjL; have h2 := sd.setR_side b j hjR
        rw [h1] at h2; exact Bool.false_ne_true h2
    rw [prod_union hdisj] at harm
    rw [harm]
    congr 1
    unfold StarData.starNoConnProb
    rw [bernProb_def]
    have h1 : bernExp (fun j => (sd.arm j).rateX * (sd.arm j).rateY) F_sel +
        bernExp (fun j => (sd.arm j).rateX * (sd.arm j).rateY)
          ({sel | sd.starNoConnEvent π₀ a b sel}.indicator 1) = 1 := by
      rw [← bernExp_add]
      calc bernExp _ _ = bernExp _ (fun _ => 1) := bernExp_congr _ fun sel => by
              by_cases h : sd.starNoConnEvent π₀ a b sel <;> simp [F_sel, h]
        _ = 1 := bernExp_const _ 1
    linarith only [h1]
  have hnum_final : bernExp p₀ (fun ω₀ => bernExp rateArm fun ωA =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, ωA (.inl j) = false) ∧
            G'.conn (Sum.elim ω₀ fun s => match s with
              | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false)
              (.inr .rootC) (.inr .rootD)
        then 1 else 0) =
      D * (1 - bernExp p₀ (fun ω₀ => sd.starNoConnProb
        ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b)) := by
    calc _ = bernExp p₀ (fun ω₀ => D * (1 - sd.starNoConnProb
              ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b)) := bernExp_congr p₀ hinner
      _ = D * bernExp p₀ (fun ω₀ => 1 - sd.starNoConnProb
              ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b) := bernExp_const_mul ..
      _ = D * (1 - bernExp p₀ (fun ω₀ => sd.starNoConnProb
              ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b)) := by
          rw [bernExp_sub, bernExp_const]
  have hcongr_num : (bernExp p₀ fun ω₀ => bernExp rateArm fun ωA =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b,
              (Sum.elim ω₀ fun (s : CleanStarSite h lL lR) => match s with
                | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false)
                (.inr (.armM j)) = false) ∧
            G'.conn (Sum.elim ω₀ fun (s : CleanStarSite h lL lR) => match s with
              | .armM j => ωA (.inl j) | .armH j => ωA (.inr j) | _ => false)
              (.inr .rootC) (.inr .rootD)
        then 1 else 0) =
      D * (1 - bernExp p₀ (fun ω₀ => sd.starNoConnProb
        ((G₀.conn ω₀).comap fun v : sd.V => f₀ v.val) a b)) :=
    (bernExp_congr p₀ fun ω₀ => bernExp_congr rateArm fun ωA =>
      if_congr (and_congr (forall₂_congr fun j _ => by rfl) Iff.rfl) rfl rfl).trans hnum_final
  rw [hcongr_num, mul_div_cancel_left₀ _ hD_pos.ne']
  ring

end Percolation.SiteStars
