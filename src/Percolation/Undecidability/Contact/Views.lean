/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.Experiment

/-!
# Active words and induced views

See `GUIDE.md` §10. Contract the open sites of each active port to its mark. The resulting
direct graph gives the same connectivity. The law conditioned on a guard pattern factors into
the active word laws.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

namespace ContactExperiment

variable {m : ℕ} {L : Type*} {t : Fin m → ℝ} (ce : ContactExperiment m L t)

/-- The site configuration on view `S : Finset (Fin m)` with active site sets `W`. -/
def viewConfig (z : ce.Env) (S : Finset (Fin m))
    (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) : ce.SiteIdx z → Bool :=
  fun u => decide (u.1 ∈ S ∧ u.2 ∈ W u.1)

/-- The observation on view `S` with site sets `W`. -/
def viewObs (z : ce.Env) (S : Finset (Fin m))
    (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) : PortObs m L :=
  ce.obs z (ce.viewConfig z S W)

/-- The direct contact graph on `L ⊕ Fin m` determined by environment `z` and site sets `W`:
two vertices in `L` are adjacent as in `ce.graph z`; a vertex `l ∈ L` is adjacent to port `i` if
it touches some site in `W i`; two distinct ports `i, j` are adjacent if some site in `W i` touches
some site in `W j`. -/
def contactGraph (z : ce.Env) (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) :
    SimpleGraph (L ⊕ Fin m) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl l₁, .inl l₂ => (ce.graph z).Adj (.inl l₁) (.inl l₂)
    | .inl l, .inr i => ∃ s ∈ W i, (ce.graph z).Adj (.inl l) (.inr ⟨i, s⟩)
    | .inr i, .inr j => i ≠ j ∧ ∃ s₁ ∈ W i, ∃ s₂ ∈ W j,
        (ce.graph z).Adj (.inr ⟨i, s₁⟩) (.inr ⟨j, s₂⟩)
    | _, _ => False

/-- **Induced-subgraph characterization**: under view `S`, connectivity in `ce.viewObs z S W` is
identical to site connectivity in `ce.contactGraph z W` with exactly `L` and `S` open (so inactive
marks `i ∉ S` are isolated). -/
theorem viewObs_rel_iff (z : ce.Env) (S : Finset (Fin m))
    (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) (x y : L ⊕ Fin m) :
    (ce.viewObs z S W).2 x y ↔
      siteConn (ce.contactGraph z W) (Sum.elim (fun _ => true) (fun i => decide (i ∈ S))) x y := by
  set openV : L ⊕ Fin m → Bool := Sum.elim (fun _ => true) (fun i => decide (i ∈ S))
  set openF : (L ⊕ Fin m) ⊕ ce.SiteIdx z → Bool :=
    Sum.elim (fun _ => true) (ce.viewConfig z S W)
  let proj : (L ⊕ Fin m) ⊕ ce.SiteIdx z → L ⊕ Fin m := Sum.elim id (fun u => .inr u.1)
  constructor
  · intro h
    -- show `siteConn (ce.fullGraph z) openF ≤ (siteConn (ce.contactGraph z W) openV).comap proj`
    have hle : siteConn (ce.fullGraph z) openF ≤
        (siteConn (ce.contactGraph z W) openV).comap proj := by
      refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
      change siteConn (ce.contactGraph z W) openV (proj a) (proj b)
      have hStep : ∀ u v : (L ⊕ Fin m) ⊕ ce.SiteIdx z,
          openF u = true → openF v = true →
          (match u, v with
            | .inl (.inl l₁), .inl (.inl l₂) => (ce.graph z).Adj (.inl l₁) (.inl l₂)
            | .inl (.inl l), .inr s => (ce.graph z).Adj (.inl l) (.inr s)
            | .inl (.inr i), .inr s => s.1 = i
            | .inr s₁, .inr s₂ => (ce.graph z).Adj (.inr s₁) (.inr s₂)
            | _, _ => False) →
          siteConn (ce.contactGraph z W) openV (proj u) (proj v) := by
        intro u v hu hv hrel
        match u, v with
        | .inl (.inl l₁), .inl (.inl l₂) =>
          exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
            ⟨fun he => (ce.graph z).ne_of_adj hrel (congrArg Sum.inl (Sum.inl.inj he)),
              .inl hrel⟩, rfl, rfl⟩
        | .inl (.inl l₁), .inr s₂ =>
          obtain ⟨hs2S, hs2W⟩ : s₂.1 ∈ S ∧ s₂.2 ∈ W s₂.1 := by
            simpa [openF, viewConfig] using hv
          exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
            ⟨by simp [proj], .inl ⟨s₂.2, hs2W, hrel⟩⟩, rfl, by simp [proj, openV, hs2S]⟩
        | .inl (.inr i), .inr s₂ =>
          dsimp only at hrel
          simp only [proj, Sum.elim_inl, Sum.elim_inr, id_eq, hrel]
          exact Setoid.refl' _ _
        | .inr s₁, .inr s₂ =>
          obtain ⟨hs1S, hs1W⟩ : s₁.1 ∈ S ∧ s₁.2 ∈ W s₁.1 := by
            simpa [openF, viewConfig] using hu
          obtain ⟨hs2S, hs2W⟩ : s₂.1 ∈ S ∧ s₂.2 ∈ W s₂.1 := by
            simpa [openF, viewConfig] using hv
          by_cases hEq : s₁.1 = s₂.1
          · simp only [proj, Sum.elim_inr, hEq]
            exact Setoid.refl' _ _
          · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
              ⟨fun h => hEq (Sum.inr.inj h), .inl ⟨hEq, s₁.2, hs1W, s₂.2, hs2W, hrel⟩⟩,
              by simp [proj, openV, hs1S], by simp [proj, openV, hs2S]⟩
        | .inl (.inl _), .inl (.inr _) => exact hrel.elim
        | .inl (.inr _), .inl (.inl _) => exact hrel.elim
        | .inl (.inr _), .inl (.inr _) => exact hrel.elim
        | .inr _, .inl (.inl _) => exact hrel.elim
        | .inr _, .inl (.inr _) => exact hrel.elim
      obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hab
      · exact hStep a b ha hb hrel
      · exact Setoid.symm' _ (hStep b a hb ha hrel)
    exact hle h
  · intro h
    -- lift each edge of `contactGraph z W` with open endpoints to a path in `fullGraph z`
    have hle : siteConn (ce.contactGraph z W) openV ≤
        (siteConn (ce.fullGraph z) openF).comap Sum.inl := by
      refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
      change siteConn (ce.fullGraph z) openF (.inl a) (.inl b)
      have hmark : ∀ (i : Fin m) (s : Fin (ce.numSites z i)),
          i ∈ S → s ∈ W i →
          siteConn (ce.fullGraph z) openF (.inl (.inr i)) (.inr ⟨i, s⟩) := fun i s hi hs =>
        .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl,
          by simp [openF, viewConfig, hi, hs]⟩
      have hStep : ∀ u v : L ⊕ Fin m,
          openV u = true → openV v = true →
          (match u, v with
            | .inl l₁, .inl l₂ => (ce.graph z).Adj (.inl l₁) (.inl l₂)
            | .inl l, .inr i => ∃ s ∈ W i, (ce.graph z).Adj (.inl l) (.inr ⟨i, s⟩)
            | .inr i, .inr j => i ≠ j ∧ ∃ s₁ ∈ W i, ∃ s₂ ∈ W j,
                (ce.graph z).Adj (.inr ⟨i, s₁⟩) (.inr ⟨j, s₂⟩)
            | _, _ => False) →
          siteConn (ce.fullGraph z) openF (.inl u) (.inl v) := by
        intro u v hu hv hrel
        match u, v with
        | .inl l₁, .inl l₂ =>
          exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
            ⟨fun h => (ce.graph z).ne_of_adj hrel (congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))),
              .inl hrel⟩, rfl, rfl⟩
        | .inl l₁, .inr j =>
          obtain ⟨s, hsW, hadj⟩ := hrel
          have hjS : j ∈ S := by simpa [openV] using hv
          have e1 : siteConn (ce.fullGraph z) openF (.inl (.inl l₁)) (.inr ⟨j, s⟩) :=
            .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl hadj⟩, rfl,
              by simp [openF, viewConfig, hjS, hsW]⟩
          exact Setoid.trans' _ e1 (Setoid.symm' _ (hmark j s hjS hsW))
        | .inr _, .inl _ => exact hrel.elim
        | .inr i, .inr j =>
          obtain ⟨hij, s₁, hs1W, s₂, hs2W, hadj⟩ := hrel
          have hiS : i ∈ S := by simpa [openV] using hu
          have hjS : j ∈ S := by simpa [openV] using hv
          have e1 := hmark i s₁ hiS hs1W
          have e2 : siteConn (ce.fullGraph z) openF (.inr ⟨i, s₁⟩) (.inr ⟨j, s₂⟩) :=
            .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
              ⟨fun h => (ce.graph z).ne_of_adj hadj (congrArg Sum.inr (Sum.inr.inj h)),
                .inl hadj⟩,
              by simp [openF, viewConfig, hiS, hs1W], by simp [openF, viewConfig, hjS, hs2W]⟩
          have e3 := Setoid.symm' _ (hmark j s₂ hjS hs2W)
          exact Setoid.trans' _ e1 (Setoid.trans' _ e2 e3)
      obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hab
      · exact hStep a b ha hb hrel
      · exact Setoid.symm' _ (hStep b a hb ha hrel)
    exact hle h

/-! ### Factorization on a guard pattern into independent active words -/

/-- The probability weight of site-set `W` at port `i` in environment `z`. -/
def wordWeight (z : ce.Env) (i : Fin m) (W : Finset (Fin (ce.numSites z i))) : ℝ :=
  bernWeight (ce.siteP z i) fun s => decide (s ∈ W)

/-- `wordWeight` is nonnegative. -/
theorem wordWeight_nonneg (z : ce.Env) (i : Fin m) (W : Finset (Fin (ce.numSites z i))) :
    0 ≤ ce.wordWeight z i W :=
  bernWeight_nonneg (ce.siteP_mem z i) _

/-- The empty site set at port `i` has probability `1 - t i`. -/
theorem wordWeight_empty (z : ce.Env) (i : Fin m) : ce.wordWeight z i ∅ = 1 - t i := by
  simp only [wordWeight, bernWeight, notMem_empty, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ce.prod_one_sub_siteP z i

/-- The weights of all site sets at port `i` sum to `1`. -/
theorem sum_wordWeight (z : ce.Env) (i : Fin m) :
    ∑ W : Finset (Fin (ce.numSites z i)), ce.wordWeight z i W = 1 := by
  let e : (Fin (ce.numSites z i) → Bool) ≃ Finset (Fin (ce.numSites z i)) :=
    openSetEquiv (Fin (ce.numSites z i))
  rw [← Equiv.sum_comp e]
  have h : ∀ σ : Fin (ce.numSites z i) → Bool,
      ce.wordWeight z i (e σ) = bernWeight (ce.siteP z i) σ := fun σ => by
    unfold wordWeight
    congr 1; funext s
    simp [e, openSetEquiv]
  simp only [h, sum_bernWeight]

/-- The weights of all nonempty site sets at port `i` sum to `t i`. -/
theorem sum_wordWeight_nonempty (z : ce.Env) (i : Fin m) :
    ∑ W : Finset (Fin (ce.numSites z i)) with W.Nonempty, ce.wordWeight z i W = t i := by
  have h := sum_filter_add_sum_filter_not univ Finset.Nonempty (ce.wordWeight z i)
  simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton,
    sum_wordWeight, wordWeight_empty] at h
  linarith

/-- Normalized active-word probability at port `i` in environment `z`. -/
noncomputable def activeWordProb (z : ce.Env) (i : Fin m)
    (W : Finset (Fin (ce.numSites z i))) : ℝ :=
  if W.Nonempty then ce.wordWeight z i W / t i else 0

/-- `activeWordProb` is nonnegative when `0 ≤ t i`. -/
theorem activeWordProb_nonneg (z : ce.Env) (i : Fin m) (ht : 0 ≤ t i)
    (W : Finset (Fin (ce.numSites z i))) : 0 ≤ ce.activeWordProb z i W := by
  unfold activeWordProb
  split_ifs
  · exact div_nonneg (ce.wordWeight_nonneg z i W) ht
  · exact le_rfl

/-- `activeWordProb` sums to `1` when `0 < t i`. -/
theorem sum_activeWordProb (z : ce.Env) (i : Fin m) (ht : 0 < t i) :
    ∑ W : Finset (Fin (ce.numSites z i)), ce.activeWordProb z i W = 1 := by
  unfold activeWordProb
  rw [← sum_filter, ← sum_div, sum_wordWeight_nonempty, div_self ht.ne']

/-- Conditional expectation of `f(Y*)` in environment `z` given exact guard pattern `S`, averaged
over independent active words at all ports (with inactive ports muted by `viewObs z S`). -/
noncomputable def condPatternExp (S : Finset (Fin m)) (f : PortObs m L → ℝ) (z : ce.Env) : ℝ :=
  ∑ W : (i : Fin m) → Finset (Fin (ce.numSites z i)),
    (∏ i, ce.activeWordProb z i (W i)) * f (ce.viewObs z S W)

/-- Under product weights, a coordinatewise image has the product of its marginal weights. -/
theorem sum_prod_comp_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (i : ι) → X i → ℝ) (g : (i : ι) → X i → Y i) (f : ((i : ι) → Y i) → ℝ) :
    ∑ x : (i : ι) → X i, (∏ i, p i (x i)) * f (fun i => g i (x i)) =
      ∑ y : (i : ι) → Y i, (∏ i, ∑ u, if g i u = y i then p i u else 0) * f y := by
  simp_rw [Fintype.prod_sum (fun i u => if g i u = _ then p i u else 0), sum_mul]
  rw [sum_comm (s := (univ : Finset ((i : ι) → Y i)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun i => g i (x i))]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ := not_forall.1 (mt funext hy)
    rw [prod_eq_zero (mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · exact fun h => (h (mem_univ _)).elim

private lemma condExp_pattern_words (S : Finset (Fin m)) (f : PortObs m L → ℝ) (z : ce.Env) :
    ce.condExp (fun y => if y.1 = (fun i => decide (i ∈ S)) then f y else 0) z =
      ∑ W : (i : Fin m) → Finset (Fin (ce.numSites z i)),
        (∏ i, ce.wordWeight z i (W i)) *
          (if ∀ i, (W i).Nonempty ↔ i ∈ S then f (ce.viewObs z S W) else 0) := by
  let eqv0 : (ce.SiteIdx z → Bool) ≃ ((i : Fin m) → Fin (ce.numSites z i) → Bool) :=
    { toFun := fun σ i s => σ ⟨i, s⟩
      invFun := fun τ u => τ u.1 u.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqv : (ce.SiteIdx z → Bool) ≃ ((i : Fin m) → Finset (Fin (ce.numSites z i))) :=
    eqv0.trans (Equiv.piCongrRight fun i => openSetEquiv _)
  have hwt (σ : ce.SiteIdx z → Bool) :
      bernWeight (ce.siteBias z) σ = ∏ i : Fin m, ce.wordWeight z i (eqv σ i) := by
    rw [bernWeight, Fintype.prod_sigma]
    refine prod_congr rfl fun i _ => ?_
    unfold wordWeight bernWeight
    refine prod_congr rfl fun s _ => ?_
    have hm : s ∈ eqv σ i ↔ σ ⟨i, s⟩ = true := by
      change s ∈ univ.filter (fun s => σ ⟨i, s⟩ = true) ↔ _
      simp
    simp [siteBias, hm]
  have hguard (σ : ce.SiteIdx z → Bool) :
      (ce.obs z σ).1 = (fun i => decide (i ∈ S)) ↔ ∀ i, (eqv σ i).Nonempty ↔ i ∈ S := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    have hne : (eqv σ i).Nonempty ↔ ∃ s, σ ⟨i, s⟩ = true := by
      change (univ.filter fun s => σ ⟨i, s⟩ = true).Nonempty ↔ _
      simp [Finset.Nonempty]
    simp only [obs, decide_eq_decide, hne]
  have hobs (σ : ce.SiteIdx z → Bool) (hS : ∀ i, (eqv σ i).Nonempty ↔ i ∈ S) :
      ce.obs z σ = ce.viewObs z S (eqv σ) := by
    unfold viewObs
    congr 1; funext ⟨i, s⟩
    have hm : s ∈ eqv σ i ↔ σ ⟨i, s⟩ = true := by
      change s ∈ univ.filter (fun s => σ ⟨i, s⟩ = true) ↔ _
      simp
    unfold viewConfig
    by_cases hs : σ ⟨i, s⟩ = true
    · have hi : i ∈ S := (hS i).1 ⟨s, hm.2 hs⟩
      simp [hs, hi, hm.2 hs]
    · have hnm : s ∉ eqv σ i := fun h => hs (hm.1 h)
      simp [Bool.eq_false_iff.2 hs, hnm]
  rw [condExp, bernExp]
  rw [← Equiv.sum_comp eqv]
  refine sum_congr rfl fun σ _ => ?_
  rw [hwt σ]
  congr 1
  by_cases h : ∀ i, (eqv σ i).Nonempty ↔ i ∈ S
  · have h' : (ce.obs z σ).1 = fun i => decide (i ∈ S) := (hguard σ).2 h
    rw [ite_eq_left_iff.2 (fun hn => absurd h' hn),
      ite_eq_left_iff.2 (fun hn => absurd h hn), hobs σ h]
  · have h' : ¬((ce.obs z σ).1 = fun i => decide (i ∈ S)) := fun h1 => h ((hguard σ).1 h1)
    rw [ite_eq_right_iff.2 (fun hp => absurd hp h'),
      ite_eq_right_iff.2 (fun hp => absurd hp h)]

private lemma maskedWord_mass (ht : ∀ i, 0 < t i) (S : Finset (Fin m)) (z : ce.Env)
    (i : Fin m) (V : Finset (Fin (ce.numSites z i))) :
    (if i ∈ S then t i else 1 - t i) *
        (∑ w, if (if i ∈ S then w else ∅) = V then ce.activeWordProb z i w else 0) =
      if V.Nonempty ↔ i ∈ S then ce.wordWeight z i V else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sum_ite_eq', mem_univ, iff_true, activeWordProb]
    split_ifs
    · exact mul_div_cancel₀ _ (ht i).ne'
    · exact mul_zero _
  · by_cases hv : V = ∅
    · simp [hi, hv, ce.sum_activeWordProb z i (ht i), wordWeight_empty]
    · simp [hi, Ne.symm hv, hv]

/-- **Factorization of conditional expectations on a guard pattern**: in every environment `z`,
`E[1_{guards = S} f(Y*) | Z = z] = patternProb t S * condPatternExp S f z` whenever `0 < t i` for
every port `i`. -/
theorem condExp_pattern_eq (ht : ∀ i, 0 < t i) (S : Finset (Fin m)) (f : PortObs m L → ℝ)
    (z : ce.Env) :
    ce.condExp (fun y => if y.1 = (fun i => decide (i ∈ S)) then f y else 0) z =
      patternProb t S * ce.condPatternExp S f z := by
  let mask := fun (i : Fin m) (w : Finset (Fin (ce.numSites z i))) => if i ∈ S then w else ∅
  have hmask (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) :
      ce.viewObs z S W = ce.viewObs z S (fun i => mask i (W i)) := by
    unfold viewObs viewConfig
    congr 1; funext ⟨i, s⟩
    by_cases hi : i ∈ S <;> simp [mask, hi]
  have hweight : patternProb t S = ∏ i, if i ∈ S then t i else 1 - t i := by
    simp [prod_ite, patternProb, compl_eq_univ_sdiff, filter_notMem_eq_sdiff]
  rw [condExp_pattern_words, condPatternExp]
  conv_rhs =>
    arg 2; arg 2; ext W; rw [hmask W]
  rw [sum_prod_comp_marginal (ce.activeWordProb z) mask (fun W => f (ce.viewObs z S W)),
    hweight, mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  simp only [mask, maskedWord_mass ce ht]
  by_cases h : ∀ i, (W i).Nonempty ↔ i ∈ S
  · rw [ite_eq_left h, prod_congr rfl (fun i _ => ite_eq_left (h i))]
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨i, hi⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]

/-- A site is visible if its port is in the view and its word contains the site. -/
theorem viewConfig_apply (z : ce.Env) (S : Finset (Fin m))
    (W : (i : Fin m) → Finset (Fin (ce.numSites z i))) (u : ce.SiteIdx z) :
    ce.viewConfig z S W u = decide (u.1 ∈ S ∧ u.2 ∈ W u.1) := rfl

/-- The active word distribution discards the empty word. -/
@[simp] theorem activeWordProb_empty (z : ce.Env) (i : Fin m) :
    ce.activeWordProb z i ∅ = 0 := by simp [activeWordProb]

/-- On a nonempty word the guard rate is the normalizing factor. -/
theorem activeWordProb_of_nonempty (z : ce.Env) (i : Fin m)
    {W : Finset (Fin (ce.numSites z i))} (hW : W.Nonempty) :
    ce.activeWordProb z i W = ce.wordWeight z i W / t i := ite_eq_left hW

end ContactExperiment

end Percolation
