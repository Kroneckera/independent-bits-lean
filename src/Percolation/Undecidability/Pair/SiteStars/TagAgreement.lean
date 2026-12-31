/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.MonitorSets
public import Percolation.Undecidability.Pair.SiteStars.FourView

/-!
# Agreement of tags with active arms

We compare a tag with the union of its active root halves. The full-tag tests bound the
probability that a root has a spurious connection in the all-off view. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

/-- In any contact experiment `ce`, the conditional expectation of a function of the guard vector
`y.fst` alone equals its expectation under the product Bernoulli law `bernExp t`. -/
lemma ce_condExp_guards {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) (z : ce.Env) (H : (Fin m → Bool) → ℝ) :
    ce.condExp (fun y => H y.fst) z = bernExp t H := by
  let guards := fun σ => (ce.obs z σ).fst
  let D := fun i => {u : ce.SiteIdx z | u.fst = i}
  have hd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have hdep : ∀ i, DependsOn (fun σ => guards σ i) (D i) := by
    intro i u v hu
    exact decide_eq_decide.mpr (exists_congr fun s => by rw [hu ⟨i, s⟩ rfl])
  have hrate (i) : bernProb (ce.siteBias z) {σ | guards σ i = true} = t i := by
    let e : Fin (ce.numSites z i) ↪ ce.SiteIdx z :=
      ⟨fun s => ⟨i, s⟩, fun _ _ h => by simpa using h⟩
    have he : {σ | guards σ i = true} = {σ | σ ∘ e ∈ {u | ∀ s ∈ univ, u s = false}}ᶜ := by
      ext σ
      simp [guards, ContactExperiment.obs, e]
      rfl
    rw [he, bernProb_compl, bernProb_comp_embedding, bernProb_forall_mem_false]
    change 1 - ∏ s, (1 - ce.siteP z i s) = t i
    rw [ce.prod_one_sub_siteP, sub_sub_cancel]
  exact (bernExp_comp_of_dependsOn _ guards hd hdep H).trans (by rw [funext hrate])

/-- The unconditional guard word has independent coordinates at the nominal rates. -/
lemma ce_exp_guards {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) (H : (Fin m → Bool) → ℝ) :
    ce.exp (fun y => H y.fst) = bernExp t H := by
  rw [ContactExperiment.exp,
    show ce.condExp (fun y => H y.fst) = fun _ => bernExp t H from
      funext fun z => ce_condExp_guards ce z H,
    ContactExperiment.envExp_const]

/-- Pushforward contraction for total-variation distance on finite types. -/
lemma tv_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (μ ν : α → ℝ) :
    (1 / 2 : ℝ) * ∑ b : β,
        |(∑ a ∈ univ.filter (fun a => φ a = b), μ a) -
         (∑ a ∈ univ.filter (fun a => φ a = b), ν a)| ≤
      (1 / 2 : ℝ) * ∑ a : α, |μ a - ν a| := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |(∑ a ∈ univ.filter (fun a => φ a = b), μ a) -
          (∑ a ∈ univ.filter (fun a => φ a = b), ν a)|
      ≤ ∑ b : β, ∑ a ∈ univ.filter (fun a => φ a = b), |μ a - ν a| :=
        sum_le_sum fun b _ => by rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |μ a - ν a| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- Deterministic two-star characterization: when both roots `c, d` are isolated in `π₀` and all
arms in `setL a ∪ setR b` are inactive, `c` and `d` connect in `mergedExtConn sd π₀ active` if
and only if `starNoConnEvent` fails. -/
lemma mergedExtConn_roots_iff_not_starNoConn [DecidableEq T]
    (sd : StarData h lL lR T) (π₀ : Setoid sd.extSet)
    (hisoC : ∀ v : sd.extSet, v.val ≠ sd.c →
      ¬π₀ ⟨sd.c, by unfold StarData.extSet; simp⟩ v)
    (hisoD : ∀ v : sd.extSet, v.val ≠ sd.d →
      ¬π₀ ⟨sd.d, by unfold StarData.extSet; simp⟩ v)
    (a : Fin lL) (b : Fin lR) (active : Fin h → Bool)
    (hL : ∀ j ∈ sd.setL a, active j = false)
    (hR : ∀ j ∈ sd.setR b, active j = false) :
    mergedExtConn sd π₀ active
        ⟨sd.c, by unfold StarData.extSet; simp⟩
        ⟨sd.d, by unfold StarData.extSet; simp⟩ ↔
      ¬sd.starNoConnEvent
        (π₀.comap fun v : sd.V => ⟨v.val, mem_union_left _ v.property⟩) a b active := by
  classical
  set ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
  set ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
  let eOf (j : Fin h) : sd.extSet :=
    ⟨(sd.arm j).endpt, mem_union_left _ (sd.arm_endpt_mem j)⟩
  have hcd : sd.c ≠ sd.d := fun h => by cases sd.loc_injective h
  have hec_ne_ed : ec ≠ ed := fun h => hcd (congrArg Subtype.val h)
  have hend_ne_c : ∀ j, (sd.arm j).endpt ≠ sd.c := fun j h =>
    sd.loc_notMem_V .rootC (by change sd.c ∈ sd.V; rw [← h]; exact sd.arm_endpt_mem j)
  have hend_ne_d : ∀ j, (sd.arm j).endpt ≠ sd.d := fun j h =>
    sd.loc_notMem_V .rootD (by change sd.d ∈ sd.V; rw [← h]; exact sd.arm_endpt_mem j)
  constructor
  · intro hconn hno
    let col : sd.extSet → Bool := fun v =>
      decide (v = ec ∨ ∃ j₁ : Fin h, (sd.arm j₁).side = false ∧ active j₁ = true ∧
        π₀ (eOf j₁) v)
    have hcol_ed : col ed = false := by
      dsimp [col]
      rw [decide_eq_false_iff_not]; push Not
      refine ⟨hec_ne_ed.symm, fun j₁ _ _ hπ => ?_⟩
      exact hisoD (eOf j₁) (hend_ne_d j₁) (π₀.symm' hπ)
    have hle : mergedExtConn sd π₀ active ≤ Setoid.ker col := by
      refine Setoid.eqvGen_le fun u v huv => ?_
      change col u = col v
      rcases huv with hπ | ⟨j, hact, hpair⟩
      · have hdir : ∀ x y : sd.extSet, π₀ x y →
            (x = ec ∨ ∃ j₁, (sd.arm j₁).side = false ∧ active j₁ = true ∧ π₀ (eOf j₁) x) →
            (y = ec ∨ ∃ j₁, (sd.arm j₁).side = false ∧ active j₁ = true ∧ π₀ (eOf j₁) y) :=
          fun x y hxy hx => by
            rcases hx with rfl | ⟨j₁, hs₁, ha₁, h₁⟩
            · left; exact Subtype.ext (by_contra fun hne => hisoC y hne hxy)
            · right; exact ⟨j₁, hs₁, ha₁, π₀.trans' h₁ hxy⟩
        exact decide_eq_decide.2 ⟨hdir u v hπ, hdir v u (π₀.symm' hπ)⟩
      · have hpair_dir : ∀ x y : sd.extSet,
            x.val = sd.armRoot j → y.val = (sd.arm j).endpt → col x = col y := fun x y hx hy => by
          have hy_eq : y = eOf j := Subtype.ext hy
          subst hy_eq
          cases hs : (sd.arm j).side
          · have hx_eq : x = ec :=
              Subtype.ext (show x.val = sd.c by simpa [StarData.armRoot, hs] using hx)
            subst hx_eq
            have h1 : col ec = true := by dsimp [col]; simp
            have h2 : col (eOf j) = true := by
              dsimp [col]; rw [decide_eq_true_iff]
              right; exact ⟨j, hs, hact, π₀.refl' _⟩
            rw [h1, h2]
          · have hx_eq : x = ed :=
              Subtype.ext (show x.val = sd.d by simpa [StarData.armRoot, hs] using hx)
            subst hx_eq
            have h2 : col (eOf j) = false := by
              dsimp [col]; rw [decide_eq_false_iff_not]; push Not
              refine ⟨fun hEq => hend_ne_c j (congrArg Subtype.val hEq),
                fun j₁ hs₁ ha₁ hπ₁ => ?_⟩
              have hj₁L : j₁ ∉ sd.setL a := fun hm =>
                Bool.false_ne_true ((hL j₁ hm).symm.trans ha₁)
              have hjR : j ∉ sd.setR b := fun hm =>
                Bool.false_ne_true ((hR j hm).symm.trans hact)
              exact hno j₁ j hs₁ hs hj₁L hjR ha₁ hact hπ₁
            rw [hcol_ed, h2]
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hpair_dir u v h1 h2
        · exact (hpair_dir v u h2 h1).symm
    have heq : col ec = col ed := hle hconn
    have hcol_ec : col ec = true := by dsimp [col]; simp
    rw [hcol_ec, hcol_ed] at heq
    exact Bool.false_ne_true heq.symm
  · intro hnot
    unfold StarData.starNoConnEvent at hnot
    push Not at hnot
    obtain ⟨j₁, j₂, hs₁, hs₂, _, _, ha₁, ha₂, hπ⟩ := hnot
    have h1 : mergedExtConn sd π₀ active ec (eOf j₁) :=
      Relation.EqvGen.rel _ _ (.inr ⟨j₁, ha₁, .inl ⟨by simp [ec, StarData.armRoot, hs₁], rfl⟩⟩)
    have h2 : mergedExtConn sd π₀ active (eOf j₁) (eOf j₂) :=
      Relation.EqvGen.rel _ _ (.inl hπ)
    have h3 : mergedExtConn sd π₀ active (eOf j₂) ed :=
      Relation.EqvGen.rel _ _ (.inr ⟨j₂, ha₂, .inr ⟨rfl, by simp [ed, StarData.armRoot, hs₂]⟩⟩)
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

/-- Per-arm mark-to-target miss bound used by `tag_agreement_general`. -/
private lemma tag_arm_miss_le [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ}
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60)
    (j : Fin h) (v : T) (hv : v ∈ sd.nonMonSet) (hvA : v ≠ sd.AM j) (hvB : v ≠ sd.BM j)
    (hBv : |connProb (G.termLaw f p) (sd.BM j) v - (sd.arm j).rateX| ≤ ε ^ 6) :
    bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧ ¬G.conn ω (f (sd.BM j)) (f v)} ≤
      3 * ε ^ 6 := by
  classical
  set μ := G.termLaw f p
  have he40 : ε ^ 40 ≤ ε ^ 6 := hp.eps_pow_le (by norm_num)
  have he60 : 4 * ε ^ 60 ≤ ε ^ 6 := by
    have h60 : ε ^ 60 = ε ^ 54 * ε ^ 6 := by rw [← pow_add]
    have h54 : ε ^ 54 ≤ ε := by
      simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 54 by norm_num)
    have hN : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hp.N_ge_100])
    have he_small : ε ≤ 1 / 1000000 := by
      have h1 := hp.mul_N4_eps_le; nlinarith only [h1, hN, hp.eps_pos]
    rw [h60]; nlinarith only [h54, he_small, pow_nonneg hp.eps_pos.le 6]
  have hid : bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
        ¬G.conn ω (f (sd.BM j)) (f v)} =
      connProb μ (sd.BM j) (sd.AM j) - connProb μ (sd.BM j) v +
      bernProb p {ω | G.conn ω (f (sd.BM j)) (f v) ∧
        ¬G.conn ω (f (sd.BM j)) (f (sd.AM j))} := by
    rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def, bernProb_def,
      bernProb_def, ← bernExp_sub, ← bernExp_add]
    refine bernExp_congr p fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : G.conn ω (f (sd.BM j)) (f (sd.AM j)) <;>
      by_cases h2 : G.conn ω (f (sd.BM j)) (f v) <;> simp [h1, h2]
  have hBA := (abs_le.1 (by
    simpa only [StarData.halfB_idxM, StarData.halfA_idxM, StarData.halfRate_idxM] using
      (htests.cal_triple (sd.idxM j)).1)).2
  have hBvL := (abs_le.1 hBv).1
  have hlk : bernProb p {ω | G.conn ω (f (sd.BM j)) (f v) ∧
      ¬G.conn ω (f (sd.BM j)) (f (sd.AM j))} ≤ 4 * ε ^ 60 := by
    simpa only [StarData.halfB_idxM, StarData.halfA_idxM] using
      hleak_half (sd.idxM j) v hv (by simpa only [StarData.halfA_idxM] using hvA)
        (by simpa only [StarData.halfB_idxM] using hvB)
  linarith only [hid, hBA, hBvL, hlk, he40, he60]

/-- Unified tag-agreement bound: for any tag `tag` anchored at `root` covering subset
`S : Finset (Fin h)`, the event `tag ∼ root` agrees with the union `∃ j ∈ S, BM j ∼ AM j` except
on probability at most `2 * N * ε ^ 6`. -/
lemma tag_agreement_general [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60)
    (tag root : T) (S : Finset (Fin h))
    (htag_mem : tag ∈ sd.nonMonSet) (hroot_mem : root ∈ sd.nonMonSet)
    (hS_root : ∀ j ∈ S, sd.armRoot j = root)
    (htag_ne : ∀ j ∈ S, tag ≠ sd.AM j ∧ tag ≠ sd.BM j)
    (hroot_ne : ∀ j ∈ S, root ≠ sd.AM j ∧ root ≠ sd.BM j)
    (hTC : |connProb (G.termLaw f p) tag root - (1 - ∏ j ∈ S, (1 - (sd.arm j).rateX))| ≤ ε ^ 6)
    (hTM : ∀ j ∈ S, |connProb (G.termLaw f p) tag (sd.BM j) - (sd.arm j).rateX| ≤ ε ^ 6) :
    let U (ω : E → Bool) : Prop := ∃ j ∈ S, G.conn ω (f (sd.BM j)) (f (sd.AM j))
    bernProb p {ω | ¬(G.conn ω (f tag) (f root) ↔ U ω)} ≤ 2 * (N : ℝ) * ε ^ 6 := by
  classical
  dsimp only
  set μ := G.termLaw f p
  set pm := sd.toPortMonitorData
  set U : (E → Bool) → Prop := fun ω => ∃ j ∈ S, G.conn ω (f (sd.BM j)) (f (sd.AM j))
  have hmiss_v := tag_arm_miss_le sd hp G f htests hleak_half
  -- Direction 1: `Pr(U ∧ ¬(tag ∼ root)) ≤ 6 * h * ε ^ 6`
  have hdir1 : bernProb p {ω | U ω ∧ ¬G.conn ω (f tag) (f root)} ≤ 6 * (h : ℝ) * ε ^ 6 := by
    have hpw : ∀ ω : E → Bool,
        ({ω | U ω ∧ ¬G.conn ω (f tag) (f root)}.indicator (1 : (E → Bool) → ℝ)) ω ≤
        ∑ j ∈ S, (({ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
            ¬G.conn ω (f (sd.BM j)) (f tag)}.indicator (1 : (E → Bool) → ℝ)) ω +
          ({ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
            ¬G.conn ω (f (sd.BM j)) (f root)}.indicator (1 : (E → Bool) → ℝ)) ω) := fun ω => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have hnn : ∀ j ∈ S, (0 : ℝ) ≤
          (if G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧ ¬G.conn ω (f (sd.BM j)) (f tag)
            then 1 else 0) +
          (if G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧ ¬G.conn ω (f (sd.BM j)) (f root)
            then 1 else 0) :=
        fun j _ => by split_ifs <;> norm_num
      by_cases hU : U ω ∧ ¬G.conn ω (f tag) (f root)
      · rw [ite_eq_left hU]
        obtain ⟨⟨j, hjS, hMA⟩, hnot⟩ := hU
        have h1 : (1 : ℝ) ≤
            (if G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧ ¬G.conn ω (f (sd.BM j)) (f tag)
              then 1 else 0) +
            (if G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧ ¬G.conn ω (f (sd.BM j)) (f root)
              then 1 else 0) := by
          by_cases hT : G.conn ω (f (sd.BM j)) (f tag)
          · have hR : ¬G.conn ω (f (sd.BM j)) (f root) := fun hR =>
              hnot ((G.conn ω).trans' ((G.conn ω).symm' hT) hR)
            simp [hMA, hT, hR]
          · simp [hMA, hT]; split_ifs <;> norm_num
        exact h1.trans (single_le_sum hnn hjS)
      · rw [ite_eq_right hU]; exact sum_nonneg hnn
    have hsum_bern : bernExp p (fun ω => ∑ j ∈ S,
          (({ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
              ¬G.conn ω (f (sd.BM j)) (f tag)}.indicator (1 : (E → Bool) → ℝ)) ω +
            ({ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
              ¬G.conn ω (f (sd.BM j)) (f root)}.indicator (1 : (E → Bool) → ℝ)) ω)) =
        ∑ j ∈ S, (bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
            ¬G.conn ω (f (sd.BM j)) (f tag)} +
          bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
            ¬G.conn ω (f (sd.BM j)) (f root)}) := by
      simp only [bernExp, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [bernProb_def, bernProb_def, ← bernExp_add]; rfl
    calc bernProb p {ω | U ω ∧ ¬G.conn ω (f tag) (f root)}
        ≤ ∑ j ∈ S, (bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
              ¬G.conn ω (f (sd.BM j)) (f tag)} +
            bernProb p {ω | G.conn ω (f (sd.BM j)) (f (sd.AM j)) ∧
              ¬G.conn ω (f (sd.BM j)) (f root)}) := by
          rw [bernProb_def, ← hsum_bern]; exact bernExp_mono hp_bias hpw
      _ ≤ ∑ _j ∈ S, (3 * ε ^ 6 + 3 * ε ^ 6) := sum_le_sum fun j hj => add_le_add
          (hmiss_v j tag htag_mem (htag_ne j hj).1 (htag_ne j hj).2
            (by
              have hsymm : connProb μ (sd.BM j) tag = connProb μ tag (sd.BM j) := by
                simp only [μ, connProb_termLaw]
                congr 1; ext ω; exact ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
              rw [hsymm]; exact hTM j hj))
          (hmiss_v j root hroot_mem (hroot_ne j hj).1 (hroot_ne j hj).2
            (by rw [← hS_root j hj]; exact (htests.arm_tests j).1))
      _ = (S.card : ℝ) * (6 * ε ^ 6) := by simp; ring
      _ ≤ (h : ℝ) * (6 * ε ^ 6) := by
          have hc : (S.card : ℝ) ≤ h := by
            exact_mod_cast (card_le_univ S).trans (by simp)
          exact mul_le_mul_of_nonneg_right hc (by positivity [hp.eps_pos])
      _ = 6 * (h : ℝ) * ε ^ 6 := by ring
  -- Direction 2: lower bound `Pr(U)` via `ce` and `hTV`
  have hU_ge : 1 - ∏ j ∈ S, (1 - (sd.arm j).rateX) - 2 * ε ^ 6 ≤ bernProb p {ω | U ω} := by
    let φ : PortObs (2 * h) sd.probeL → ℝ :=
      fun y => if ∃ i ∈ S.image sd.idxM, y.fst i = true then 1 else 0
    have hU_eq : bernProb p {ω | U ω} = bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω)) := by
      rw [bernProb_def]
      refine bernExp_congr p fun ω => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, φ]
      have hiff : U ω ↔ ∃ i ∈ S.image sd.idxM, (pm.toPortTriple.obs G f ω).fst i = true := by
        constructor
        · rintro ⟨j, hjS, hc⟩
          refine ⟨sd.idxM j, mem_image_of_mem _ hjS, ?_⟩
          simpa [PortTriple.obs, pm, StarData.toPortMonitorData] using hc
        · rintro ⟨i, hi, ht⟩
          obtain ⟨j, hjS, rfl⟩ := mem_image.1 hi
          refine ⟨j, hjS, ?_⟩
          simpa [PortTriple.obs, pm, StarData.toPortMonitorData] using ht
      simp only [hiff]
    have hce_eq : ce.exp φ = 1 - ∏ j ∈ S, (1 - (sd.arm j).rateX) := by
      have h1 := ce_exp_guards ce
        (fun g => if ∃ i ∈ S.image sd.idxM, g i = true then (1 : ℝ) else 0)
      have h2 : bernExp sd.halfRate
            (fun g => if ∃ i ∈ S.image sd.idxM, g i = true then (1 : ℝ) else 0) =
          1 - ∏ i ∈ S.image sd.idxM, (1 - sd.halfRate i) := by
        rw [← bernExp_exists_true sd.halfRate (S.image sd.idxM)]
        refine bernExp_congr _ fun g => ?_
        by_cases hg : ∃ i ∈ S.image sd.idxM, g i = true
        · simp only [hg, ↓reduceIte]
        · simp only [hg, ↓reduceIte]
      change ce.exp φ = _
      rw [h1, h2, prod_image (g := sd.idxM) (fun j₁ _ j₂ _ hEq =>
        Fin.ext (by simpa [StarData.idxM] using congrArg Fin.val hEq))]
      simp only [StarData.halfRate_idxM]
    have hdiff : |bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω)) - ce.exp φ| ≤ 2 * ε ^ 6 :=
      (SiteTrigger.abs_exp_obs_sub_ce_exp_le pm.toPortTriple G f p ce (φ := φ)
        (fun y => by dsimp [φ]; split_ifs <;> constructor <;> norm_num)).trans hTV
    rw [← hU_eq, hce_eq] at hdiff
    linarith only [(abs_le.1 hdiff).1]
  -- Combine directions
  have hdir2 : bernProb p {ω | G.conn ω (f tag) (f root) ∧ ¬U ω} ≤
      (3 + 6 * (h : ℝ)) * ε ^ 6 := by
    have hid : bernProb p {ω | G.conn ω (f tag) (f root) ∧ ¬U ω} =
        connProb μ tag root - bernProb p {ω | U ω} +
        bernProb p {ω | U ω ∧ ¬G.conn ω (f tag) (f root)} := by
      rw [connProb_termLaw, bernProb_def, bernProb_def, bernProb_def, bernProb_def,
        ← bernExp_sub, ← bernExp_add]
      refine bernExp_congr p fun ω => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases h1 : G.conn ω (f tag) (f root) <;> by_cases h2 : U ω <;> simp [h1, h2]
    have hTC_up := (abs_le.1 hTC).2
    linarith only [hid, hTC_up, hU_ge, hdir1]
  have htot : bernProb p {ω | ¬(G.conn ω (f tag) (f root) ↔ U ω)} =
      bernProb p {ω | U ω ∧ ¬G.conn ω (f tag) (f root)} +
      bernProb p {ω | G.conn ω (f tag) (f root) ∧ ¬U ω} := by
    rw [bernProb_def, bernProb_def, bernProb_def, ← bernExp_add]
    refine bernExp_congr p fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : G.conn ω (f tag) (f root) <;> by_cases h2 : U ω <;> simp [h1, h2]
  have hcoef : (3 : ℝ) + 12 * (h : ℝ) ≤ 2 * (N : ℝ) := by
    have h9 := hp.nine_h_le_N
    have h100 := hp.N_ge_100
    linarith only [h9, h100]
  have hmul : (3 + 12 * (h : ℝ)) * ε ^ 6 ≤ 2 * (N : ℝ) * ε ^ 6 :=
    mul_le_mul_of_nonneg_right hcoef (pow_nonneg hp.eps_pos.le 6)
  linarith only [htot, hdir1, hdir2, hmul]

open Classical in
/-- Single-vertex all-off root isolation bound in `ce` (`≤ 6 N ε ^ 6`). -/
private lemma allOff_single_root_v_bound [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (root : sd.extSet) (tag : T) (S : Finset (Fin h))
    (hft : ∀ v : sd.extSet, v.val ≠ root.val →
      |connProb (G.termLaw f p) root.val v.val - connProb (G.termLaw f p) tag v.val| ≤ ε ^ 6)
    (hlk : ∀ v : sd.extSet, v.val ≠ root.val →
      bernProb p {ω | G.conn ω (f tag) (f v.val) ∧ ¬G.conn ω (f tag) (f root.val)} ≤ 4 * ε ^ 60)
    (htag : bernProb p {ω | ¬(G.conn ω (f tag) (f root.val) ↔
      ∃ j ∈ S, G.conn ω (f (sd.BM j)) (f (sd.AM j)))} ≤ 2 * (N : ℝ) * ε ^ 6)
    (v : sd.extSet) (hv : v.val ≠ root.val) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun w : sd.extSet => .inl ⟨w.val, mem_union_left _ w.property⟩
    ce.envExp (fun z =>
      if extOf (ce.obs z (fun _ => false)) root v then (1 : ℝ) else 0) ≤
      6 * (N : ℝ) * ε ^ 6 := by
  dsimp only
  set μ := G.termLaw f p
  set pm := sd.toPortMonitorData
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun w : sd.extSet => .inl ⟨w.val, mem_union_left _ w.property⟩
  have he60 : 4 * ε ^ 60 ≤ ε ^ 6 := by
    have h60 : ε ^ 60 = ε ^ 54 * ε ^ 6 := by rw [← pow_add]
    have h54 : ε ^ 54 ≤ ε := by
      simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 54 by norm_num)
    have hN : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hp.N_ge_100])
    have he_small : ε ≤ 1 / 1000000 := by
      have h1 := hp.mul_N4_eps_le; nlinarith only [h1, hN, hp.eps_pos]
    rw [h60]; nlinarith only [h54, he_small, pow_nonneg hp.eps_pos.le 6]
  have hG1 : bernProb p {ω | G.conn ω (f root.val) (f v.val) ∧
      ¬G.conn ω (f tag) (f root.val)} ≤ 2 * ε ^ 6 := by
    have hle : bernProb p {ω | G.conn ω (f root.val) (f v.val) ∧
          ¬G.conn ω (f tag) (f root.val)} ≤
        connProb μ root.val v.val - connProb μ tag v.val +
        bernProb p {ω | G.conn ω (f tag) (f v.val) ∧ ¬G.conn ω (f tag) (f root.val)} := by
      rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def, bernProb_def,
        bernProb_def, ← bernExp_sub, ← bernExp_add]
      refine bernExp_mono hp_bias fun ω => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases hTR : G.conn ω (f tag) (f root.val)
      · have hiff : G.conn ω (f root.val) (f v.val) ↔ G.conn ω (f tag) (f v.val) :=
          ⟨fun h => (G.conn ω).trans' hTR h,
            fun h => (G.conn ω).trans' ((G.conn ω).symm' hTR) h⟩
        simp [hTR, hiff]
      · by_cases h1 : G.conn ω (f root.val) (f v.val) <;>
          by_cases h2 : G.conn ω (f tag) (f v.val) <;> simp [hTR, h1, h2]
    have h1 := (abs_le.1 (hft v hv)).2
    have h2 := hlk v hv
    linarith only [hle, h1, h2, he60]
  let φ : PortObs (2 * h) sd.probeL → ℝ := fun y =>
    if extOf y root v ∧ ∀ i : Fin (2 * h), y.fst i = false then 1 else 0
  have hG2 : bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω)) ≤
      (2 * (N : ℝ) + 2) * ε ^ 6 := by
    have hpw : ∀ ω : E → Bool,
        φ (pm.toPortTriple.obs G f ω) ≤
        ({ω | G.conn ω (f root.val) (f v.val) ∧ ¬G.conn ω (f tag) (f root.val)}.indicator
          (1 : (E → Bool) → ℝ)) ω +
        ({ω | ¬(G.conn ω (f tag) (f root.val) ↔
          ∃ j ∈ S, G.conn ω (f (sd.BM j)) (f (sd.AM j)))}.indicator
          (1 : (E → Bool) → ℝ)) ω := fun ω => by
      simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases hφ : extOf (pm.toPortTriple.obs G f ω) root v ∧
          ∀ i : Fin (2 * h), (pm.toPortTriple.obs G f ω).fst i = false
      · rw [ite_eq_left hφ]
        have hrv : G.conn ω (f root.val) (f v.val) := hφ.1
        have hnoU : ¬∃ j ∈ S, G.conn ω (f (sd.BM j)) (f (sd.AM j)) := by
          rintro ⟨j, _, hj⟩
          have h0 := hφ.2 (sd.idxM j)
          have ht : (pm.toPortTriple.obs G f ω).fst (sd.idxM j) = true := by
            simpa [PortTriple.obs, pm, StarData.toPortMonitorData] using hj
          rw [ht] at h0; exact Bool.false_ne_true h0.symm
        by_cases hTR : G.conn ω (f tag) (f root.val)
        · simp [hTR, hnoU]
        · simp [hrv, hTR, hnoU]
      · rw [ite_eq_right hφ]; split_ifs <;> norm_num
    have hsum := bernExp_mono hp_bias hpw
    rw [bernExp_add, ← bernProb_def, ← bernProb_def] at hsum
    linarith only [hsum, hG1, htag]
  have hce_le : ce.exp φ ≤ 3 * (N : ℝ) * ε ^ 6 := by
    have hd : |bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω)) - ce.exp φ| ≤ 2 * ε ^ 6 :=
      (SiteTrigger.abs_exp_obs_sub_ce_exp_le pm.toPortTriple G f p ce (φ := φ)
        (fun y => by dsimp [φ]; split_ifs <;> constructor <;> norm_num)).trans hTV
    have h100 := hp.N_ge_100
    have h4le : (4 : ℝ) * ε ^ 6 ≤ (N : ℝ) * ε ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith only [h100]) (pow_nonneg hp.eps_pos.le 6)
    linarith only [(abs_le.1 hd).1, hG2, h4le]
  set P0 := ∏ i : Fin (2 * h), (1 - sd.halfRate i)
  have hP0 : 1 / 2 ≤ P0 := hp.prod_one_sub_halfRate_ge_half univ
  have hfac_eq : P0 * ce.envExp (fun z =>
      if extOf (ce.obs z (fun _ => false)) root v then (1 : ℝ) else 0) = ce.exp φ := by
    rw [← ce.envExp_const_mul]
    refine congrArg ce.envExp (funext fun z => ?_)
    have h1 := bernExp_muteSet_factor ce z univ
      (fun σ => if extOf (ce.obs z σ) root v then (1 : ℝ) else 0)
    have hmute_eq : ∀ σ : ce.SiteIdx z → Bool,
        (fun u : ce.SiteIdx z =>
          if u.fst ∈ (univ : Finset (Fin (2 * h))) then false else σ u) = fun _ => false :=
      fun _ => funext fun u => by simp
    rw [show (fun (σ : ce.SiteIdx z → Bool) => if extOf (ce.obs z (fun u =>
            if u.fst ∈ (univ : Finset (Fin (2 * h))) then false else σ u)) root v
          then (1 : ℝ) else 0) =
        fun _ => if extOf (ce.obs z (fun _ => false)) root v then (1 : ℝ) else 0 from
      funext fun σ => by rw [hmute_eq σ]] at h1
    rw [bernExp_const] at h1
    refine h1.trans (bernExp_congr _ fun σ => ?_)
    dsimp only [φ]
    by_cases hall : ∀ i : Fin (2 * h), (ce.obs z σ).fst i = false
    · rw [ite_eq_left (fun i _ => hall i)]
      by_cases hc : extOf (ce.obs z σ) root v
      · rw [ite_eq_left hc, ite_eq_left ⟨hc, hall⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1)]
    · rw [ite_eq_right (fun h => hall fun i => h i (mem_univ i)),
        ite_eq_right (fun h => hall h.2)]
  have hnn : 0 ≤ ce.envExp (fun z =>
      if extOf (ce.obs z (fun _ => false)) root v then (1 : ℝ) else 0) :=
    ce.envExp_nonneg fun z => by split_ifs <;> norm_num
  nlinarith only [hce_le, hfac_eq, hP0, hnn]

open Classical in
/-- All-off root isolation in `ce`: with all half-ports off, both roots `c` and `d` are
isolated from the rest of `sd.extSet` except on environment probability at most `12 N² ε ^ 6`. -/
lemma allOff_root_iso_bound [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60)
    (hleak_tagL : ∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      bernProb p {ω | G.conn ω (f (sd.tagL a)) (f v) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c)} ≤ 4 * ε ^ 60)
    (hleak_tagR : ∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      bernProb p {ω | G.conn ω (f (sd.tagR b)) (f v) ∧
        ¬G.conn ω (f (sd.tagR b)) (f sd.d)} ≤ 4 * ε ^ 60) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    let ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
    let ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
    ce.envExp (fun z =>
      if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
         (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
      then (0 : ℝ) else 1) ≤ 12 * (N : ℝ) ^ 2 * ε ^ 6 := by
  dsimp only
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
  set ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
  have htagL_full : bernProb p {ω | ¬(G.conn ω (f (sd.tagL sd.fullL)) (f sd.c) ↔
      ∃ j ∈ sd.setL sd.fullL, G.conn ω (f (sd.BM j)) (f (sd.AM j)))} ≤ 2 * (N : ℝ) * ε ^ 6 :=
    tag_agreement_general sd hp G f hp_bias htests ce hTV hleak_half
      (sd.tagL sd.fullL) sd.c (sd.setL sd.fullL) (tagL_mem_nonMonSet sd sd.fullL)
      (probeL_subset_nonMonSet sd (mem_union_left _ ec.property))
      (fun j hj => by simp [StarData.armRoot, sd.setL_side sd.fullL j hj])
      (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
        (fun h => by cases sd.loc_injective h)⟩)
      (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
        (fun h => by cases sd.loc_injective h)⟩)
      (htests.tagL_tests sd.fullL).1 (htests.tagL_tests sd.fullL).2
  have htagR_full : bernProb p {ω | ¬(G.conn ω (f (sd.tagR sd.fullR)) (f sd.d) ↔
      ∃ j ∈ sd.setR sd.fullR, G.conn ω (f (sd.BM j)) (f (sd.AM j)))} ≤ 2 * (N : ℝ) * ε ^ 6 :=
    tag_agreement_general sd hp G f hp_bias htests ce hTV hleak_half
      (sd.tagR sd.fullR) sd.d (sd.setR sd.fullR) (tagR_mem_nonMonSet sd sd.fullR)
      (probeL_subset_nonMonSet sd (mem_union_left _ ed.property))
      (fun j hj => by simp [StarData.armRoot, sd.setR_side sd.fullR j hj])
      (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
        (fun h => by cases sd.loc_injective h)⟩)
      (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
        (fun h => by cases sd.loc_injective h)⟩)
      (htests.tagR_tests sd.fullR).1 (htests.tagR_tests sd.fullR).2
  have hv_ne_tagL : ∀ v : sd.extSet, v.val ≠ sd.tagL sd.fullL := fun v hEq => by
    have hv := v.property; unfold StarData.extSet at hv
    simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with hV | hC | hD
    · exact sd.loc_notMem_V (.tagL sd.fullL)
        (by change sd.tagL sd.fullL ∈ sd.V; rw [← hEq]; exact hV)
    · cases sd.loc_injective (hC.symm.trans hEq)
    · cases sd.loc_injective (hD.symm.trans hEq)
  have hv_ne_tagR : ∀ v : sd.extSet, v.val ≠ sd.tagR sd.fullR := fun v hEq => by
    have hv := v.property; unfold StarData.extSet at hv
    simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with hV | hC | hD
    · exact sd.loc_notMem_V (.tagR sd.fullR)
        (by change sd.tagR sd.fullR ∈ sd.V; rw [← hEq]; exact hV)
    · cases sd.loc_injective (hC.symm.trans hEq)
    · cases sd.loc_injective (hD.symm.trans hEq)
  have hC_v : ∀ v : sd.extSet, v.val ≠ sd.c →
      ce.envExp (fun z => if extOf (ce.obs z (fun _ => false)) ec v then (1 : ℝ) else 0) ≤
        6 * (N : ℝ) * ε ^ 6 :=
    allOff_single_root_v_bound sd hp G f hp_bias ce hTV ec (sd.tagL sd.fullL) (sd.setL sd.fullL)
      (fun v hv => htests.full_tag_L v.val v.property hv)
      (fun v hv => hleak_tagL sd.fullL v.val
        (probeL_subset_nonMonSet sd (mem_union_left _ v.property)) hv (hv_ne_tagL v))
      htagL_full
  have hD_v : ∀ v : sd.extSet, v.val ≠ sd.d →
      ce.envExp (fun z => if extOf (ce.obs z (fun _ => false)) ed v then (1 : ℝ) else 0) ≤
        6 * (N : ℝ) * ε ^ 6 :=
    allOff_single_root_v_bound sd hp G f hp_bias ce hTV ed (sd.tagR sd.fullR) (sd.setR sd.fullR)
      (fun v hv => htests.full_tag_R v.val v.property hv)
      (fun v hv => hleak_tagR sd.fullR v.val
        (probeL_subset_nonMonSet sd (mem_union_left _ v.property)) hv (hv_ne_tagR v))
      htagR_full
  -- Union bound over `v : sd.extSet`
  have hpw : ∀ z : ce.Env,
      (if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
          (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
        then (0 : ℝ) else 1) ≤
      ∑ v : sd.extSet,
        ((if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then (1 : ℝ) else 0) +
         (if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v
          then (1 : ℝ) else 0)) := fun z => by
    have hnn : ∀ v : sd.extSet, (0 : ℝ) ≤
        (if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then 1 else 0) +
        (if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then 1 else 0) :=
      fun v => by split_ifs <;> norm_num
    by_cases hiso : (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
        (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
    · rw [ite_eq_left hiso]; exact sum_nonneg fun v _ => hnn v
    · rw [ite_eq_right hiso]; push Not at hiso
      by_cases hC : ∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v
      · obtain ⟨v, hv, hconn⟩ := hiso hC
        have hv1 : (1 : ℝ) ≤
            (if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then 1 else 0) +
            (if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then 1 else 0) := by
          simp [hv, hconn]; split_ifs <;> norm_num
        exact hv1.trans (single_le_sum (fun v' _ => hnn v') (mem_univ v))
      · push Not at hC; obtain ⟨v, hv, hconn⟩ := hC
        have hv1 : (1 : ℝ) ≤
            (if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then 1 else 0) +
            (if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then 1 else 0) := by
          simp [hv, hconn]; split_ifs <;> norm_num
        exact hv1.trans (single_le_sum (fun v' _ => hnn v') (mem_univ v))
  have hsum_env : ce.envExp (fun z => ∑ v : sd.extSet,
        ((if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then (1 : ℝ) else 0) +
         (if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then (1 : ℝ) else 0))) =
      ∑ v : sd.extSet,
        (ce.envExp (fun z =>
            if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then (1 : ℝ) else 0) +
         ce.envExp (fun z =>
            if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then (1 : ℝ) else 0)) := by
    simp only [ContactExperiment.envExp_apply, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [mul_add, sum_add_distrib]
  calc ce.envExp _
      ≤ ∑ v : sd.extSet,
          (ce.envExp (fun z =>
              if v.val ≠ sd.c ∧ extOf (ce.obs z (fun _ => false)) ec v then (1 : ℝ) else 0) +
           ce.envExp (fun z =>
              if v.val ≠ sd.d ∧ extOf (ce.obs z (fun _ => false)) ed v then (1 : ℝ) else 0)) := by
        rw [← hsum_env]; exact ce.envExp_mono hpw
    _ ≤ ∑ _v : sd.extSet, (6 * (N : ℝ) * ε ^ 6 + 6 * (N : ℝ) * ε ^ 6) := sum_le_sum fun v _ =>
        add_le_add
          (by by_cases hv : v.val ≠ sd.c
              · simpa [hv] using hC_v v hv
              · simp only [hv, false_and, ↓reduceIte, ce.envExp_const]
                exact mul_nonneg (by positivity) (pow_nonneg hp.eps_pos.le 6))
          (by by_cases hv : v.val ≠ sd.d
              · simpa [hv] using hD_v v hv
              · simp only [hv, false_and, ↓reduceIte, ce.envExp_const]
                exact mul_nonneg (by positivity) (pow_nonneg hp.eps_pos.le 6))
    _ = (sd.extSet.card : ℝ) * (12 * (N : ℝ) * ε ^ 6) := by simp; ring
    _ ≤ (N : ℝ) * (12 * (N : ℝ) * ε ^ 6) :=
        mul_le_mul_of_nonneg_right hp.extSet_card_le_N (by positivity [hp.eps_pos])
    _ = 12 * (N : ℝ) ^ 2 * ε ^ 6 := by ring

end Percolation.SiteStars
