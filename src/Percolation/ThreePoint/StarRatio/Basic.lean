/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.StarRatio.Algebra
public import Percolation.ThreePoint.StarRatio.Edge
public import Percolation.ThreePoint.Statements

/-!
# The star ratio of three terminals

Outline: `GUIDE.md` §7.5. Source: the proof that the star ratio of three terminals in bond
percolation is at most `3 / 2`.

For three vertices `a, b, c` of a bond network let `s = P(abc)`, `o = P(a|b|c)` and
`Π = P(a ∼ b) P(a ∼ c) P(b ∼ c)`. This file proves `s ^ 2 (2 - o) ≤ (9 / 4) Π`
(`Network.sq_bernProb_conn_conn_mul_le`), and the same on the closed law space `bondClosure (Fin 3)`
(`starRatio_of_mem_bondClosure`, which is `Percolation.StarRatio`). In particular
`s ≤ (3 / 2) √Π` (`top_le_of_mem_bondClosure`), so the star-ratio constant `C₃`, the supremum of
`s / √Π` over `bondClosure (Fin 3)` with `Π > 0` (`starRatioConst`), is at most `3 / 2`
(`starRatioConst_le_three_halves`).

* `Network.edge_decomposition` (in `ThreePoint/StarRatio/Edge`): **§1, `edge`**, the change of the
  masses when a vertex `w` is joined to a terminal.
* `exists_extremal_shift`: on a compact set, the largest shift `τ` with
  `(s - τ) ^ 2 (1 + |P| - 2 (s - τ)) ≥ C Π` is attained; there the inequality is an equality that
  every other point respects. This replaces the implicit function `F` of the source.
* `Network.sq_termLaw_top_mul_le`: take a network with the fewest edges with two ends that
  violates the bound with some `C > 9 / 4`. At the extremal point every edge probability lies in
  `(0, 1)` (otherwise erase or contract the edge). Along an edge at the terminal opposite to the
  largest connection probability the first and second order conditions
  (`StarRatio.first_second_order`) and `edge` contradict `StarRatio.false_of_slopes`.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

/-! ### The star ratio in the masses of a law -/

/-- For a law of total mass one, `2 - o = 1 + |P| - 2 s`. -/
theorem two_sub_bot_eq {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) :
    2 - μ ⊥ = 1 + ∑ l, (μ ⊤ + μ (alone l)) - 2 * μ ⊤ := by
  have hs := sum_setoid_fin_three μ
  rw [hμ, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three]
  linarith

namespace Network

variable {V E T : Type*}

/-! ### Two terminals at one vertex -/

/-- **Two terminals at one vertex.** If two terminals coincide, the star ratio holds (even with
the constant `2`). -/
theorem starRatio_of_not_injective [Fintype E] [DecidableEq E] (G : Network V E) {t : Fin 3 → V}
    (ht : ¬Function.Injective t) (p : E → ℝ) :
    G.termLaw t p ⊤ ^ 2 * (2 - G.termLaw t p ⊥) ≤
      9 / 4 * ∏ l, (G.termLaw t p ⊤ + G.termLaw t p (alone l)) := by
  simp only [Function.Injective, not_forall] at ht
  obtain ⟨i, j, hT, hne⟩ := ht
  have key : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨k, hik, hjk⟩ := key i j hne
  -- every partition joins `i` and `j`, so a partition that does not join them has mass zero
  have hzero : ∀ π : Setoid (Fin 3), ¬π i j → G.termLaw t p π = 0 := by
    intro π hπ
    have hempty : {ω | G.termPartition t ω = π} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hπ (by rw [← h, termPartition_apply, hT])
    rw [termLaw_apply, hempty, bernProb_empty]
  have h0 : G.termLaw t p ⊥ = 0 := hzero ⊥ hne
  have hi : G.termLaw t p (alone i) = 0 :=
    hzero _ fun h => (alone_rel.1 h).elim hne fun h' => h'.1 rfl
  have hj : G.termLaw t p (alone j) = 0 :=
    hzero _ fun h => (alone_rel.1 h).elim hne fun h' => h'.2 rfl
  have htot := G.sum_termLaw_eq_one t p
  rw [sum_setoid_fin_three_of_ne (G.termLaw t p) hne hik hjk, h0, hi, hj] at htot
  have hsum : G.termLaw t p ⊤ + G.termLaw t p (alone k) = 1 := by linarith only [htot]
  rw [Fin.prod_univ_three_of_ne hne hik hjk, hi, hj, hsum, h0]
  linarith only [sq_nonneg (G.termLaw t p ⊤)]

end Network

/-! ### The extremal shift -/

/-- **The extremal shift**, which replaces the implicit function of §§2–3. Let `σ`, `P`, `Q` be
continuous, with `0 ≤ σ ≤ 1` and `σ ^ 3 ≤ Q` on a compact set `B`, and let
`σ ^ 2 (1 + P - 2 σ) > C Q` at a point of `B`. Then some `x ∈ B` and `0 < τ < σ x` satisfy
`(σ x - τ) ^ 2 (1 + P x - 2 (σ x - τ)) = C Q x`, and every `y ∈ B` with `σ y > τ` satisfies the
opposite inequality `≤`: `τ` is the largest shift for which the cubic inequality has a solution. -/
theorem exists_extremal_shift {X : Type*} [TopologicalSpace X] {B : Set X} (hB : IsCompact B)
    {σ P Q : X → ℝ} (hσ : Continuous σ) (hP : Continuous P) (hQ : Continuous Q) {C : ℝ}
    (hC : 0 < C) (hσ0 : ∀ x ∈ B, 0 ≤ σ x) (hσ1 : ∀ x ∈ B, σ x ≤ 1)
    (hσQ : ∀ x ∈ B, σ x ^ 3 ≤ Q x) {x₀ : X} (hx₀ : x₀ ∈ B)
    (h₀ : C * Q x₀ < σ x₀ ^ 2 * (1 + P x₀ - 2 * σ x₀)) :
    ∃ x ∈ B, ∃ τ, 0 < τ ∧ τ < σ x ∧ (σ x - τ) ^ 2 * (1 + P x - 2 * (σ x - τ)) = C * Q x ∧
      ∀ y ∈ B, τ < σ y → (σ y - τ) ^ 2 * (1 + P y - 2 * (σ y - τ)) ≤ C * Q y := by
  obtain ⟨K, hK⟩ : ∃ K : Set (X × ℝ), K = (B ×ˢ Set.Icc (0 : ℝ) 1) ∩
      {p | p.2 ≤ σ p.1 ∧ C * Q p.1 ≤ (σ p.1 - p.2) ^ 2 * (1 + P p.1 - 2 * (σ p.1 - p.2))} :=
    ⟨_, rfl⟩
  have hZ : IsClosed {p : X × ℝ | p.2 ≤ σ p.1 ∧
      C * Q p.1 ≤ (σ p.1 - p.2) ^ 2 * (1 + P p.1 - 2 * (σ p.1 - p.2))} := by
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_snd (hσ.comp continuous_fst)).inter
      (isClosed_le (continuous_const.mul (hQ.comp continuous_fst)) (by fun_prop))
  have hKc : IsCompact K := by
    rw [hK]
    exact (hB.prod isCompact_Icc).inter_right hZ
  have hx₀K : (x₀, (0 : ℝ)) ∈ K := by
    rw [hK]
    refine ⟨⟨hx₀, le_rfl, zero_le_one⟩, hσ0 x₀ hx₀, ?_⟩
    change C * Q x₀ ≤ (σ x₀ - 0) ^ 2 * (1 + P x₀ - 2 * (σ x₀ - 0))
    rw [sub_zero]
    exact h₀.le
  -- a point of `K` with a larger shift, if the cubic inequality is strict there
  have pert : ∀ y ∈ B, ∀ t : ℝ, 0 ≤ t → t < σ y →
      C * Q y < (σ y - t) ^ 2 * (1 + P y - 2 * (σ y - t)) →
      ∃ t' : ℝ, t < t' ∧ (y, t') ∈ K := by
    intro y hy t ht0 hts hlt
    have hc : Continuous fun s : ℝ => (σ y - s) ^ 2 * (1 + P y - 2 * (σ y - s)) := by
      fun_prop
    have hev : ∀ᶠ s in 𝓝 t, C * Q y < (σ y - s) ^ 2 * (1 + P y - 2 * (σ y - s)) :=
      (hc.tendsto t).eventually (lt_mem_nhds hlt)
    have hev' : ∀ᶠ s in 𝓝[>] t,
        C * Q y < (σ y - s) ^ 2 * (1 + P y - 2 * (σ y - s)) ∧ s < σ y :=
      nhdsWithin_le_nhds (hev.and (gt_mem_nhds hts))
    obtain ⟨t', ⟨hCQ, ht'σ⟩, ht'⟩ := (hev'.and eventually_mem_nhdsWithin).exists
    have h1 : t' ≤ 1 := by linarith [hσ1 y hy]
    refine ⟨t', ht', ?_⟩
    rw [hK]
    exact ⟨⟨hy, le_trans ht0 ht'.le, h1⟩, ht'σ.le, hCQ.le⟩
  obtain ⟨⟨x, τ⟩, hmem, hmax⟩ := hKc.exists_isMaxOn ⟨_, hx₀K⟩ continuous_snd.continuousOn
  have hmax' : ∀ q ∈ K, q.2 ≤ τ := fun q hq => isMaxOn_iff.1 hmax q hq
  rw [hK] at hmem
  obtain ⟨⟨hx, hτI⟩, hτσ, hCQ⟩ := hmem
  have hτσ' : τ ≤ σ x := hτσ
  have hCQ' : C * Q x ≤ (σ x - τ) ^ 2 * (1 + P x - 2 * (σ x - τ)) := hCQ
  have hτ0 : 0 ≤ τ := hτI.1
  have hσx₀ : 0 < σ x₀ := by
    refine lt_of_le_of_ne (hσ0 x₀ hx₀) fun h0 => ?_
    have hQ0 : 0 ≤ Q x₀ := le_trans (pow_nonneg (hσ0 x₀ hx₀) 3) (hσQ x₀ hx₀)
    rw [← h0] at h₀
    linarith [mul_nonneg hC.le hQ0]
  have hτpos : 0 < τ := by
    obtain ⟨t', ht', hK'⟩ := pert x₀ hx₀ 0 le_rfl hσx₀ (by simpa only [sub_zero] using h₀)
    exact lt_of_lt_of_le ht' (hmax' _ hK')
  -- at `τ = σ x` the cubic vanishes, but `C Q x ≥ C σ x ^ 3 > 0`
  have hτlt : τ < σ x := by
    refine lt_of_le_of_ne hτσ' fun h => ?_
    have hσxpos : 0 < σ x := h ▸ hτpos
    have h1 := mul_le_mul_of_nonneg_left (hσQ x hx) hC.le
    have h2 := mul_pos hC (pow_pos hσxpos 3)
    rw [← h, sub_self] at hCQ'
    linarith
  have heq : (σ x - τ) ^ 2 * (1 + P x - 2 * (σ x - τ)) = C * Q x := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hCQ'
    obtain ⟨t', ht', hK'⟩ := pert x hx τ hτ0 hτlt hlt
    exact lt_irrefl τ (lt_of_lt_of_le ht' (hmax' _ hK'))
  have hlast : ∀ y ∈ B, τ < σ y → (σ y - τ) ^ 2 * (1 + P y - 2 * (σ y - τ)) ≤ C * Q y := by
    intro y hy hτy
    refine not_lt.1 fun hlt => ?_
    obtain ⟨t', ht', hK'⟩ := pert y hy τ hτ0 hτy hlt
    exact lt_irrefl τ (lt_of_lt_of_le ht' (hmax' _ hK'))
  exact ⟨x, hx, τ, hτpos, hτlt, heq, hlast⟩

/-! ### The minimal counterexample -/

namespace Network

variable {V E : Type*}

/-- The number of hyperedges with at least two members. -/
private def properCount [Fintype E] (G : Network V E) : ℕ :=
  (univ.filter fun e => 1 < (G.members e).card).card

/-- Erasing an edge with two members lowers `properCount`. -/
private theorem properCount_erase_lt [Fintype E] [DecidableEq E] (G : Network V E) {e : E}
    (he : 1 < (G.members e).card) :
    properCount (G.erase e) < properCount G := by
  unfold properCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨e, ?_, ?_⟩
    · simpa using he
    · simp
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    by_cases hfe : f = e
    · subst hfe
      simp at hf
    · rwa [members_erase_of_ne G hfe] at hf

/-- Identifying vertices does not raise `properCount`. -/
private theorem properCount_map_le [DecidableEq V] [Fintype E] (G : Network V E) (f : V → V) :
    properCount (G.map f) ≤ properCount G := by
  unfold properCount
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  have h : ((G.map f).members e).card ≤ (G.members e).card := Finset.card_image_le
  exact ⟨he.1, lt_of_lt_of_le he.2 h⟩

/-- In a bond network, a vertex that lies on a hyperedge with another vertex lies on an edge with
two ends. -/
private theorem exists_edge_at [DecidableEq V] {G : Network V E} (hG : G.IsBond) {x : V}
    (h : ¬∀ e, x ∈ G.members e → G.members e = {x}) :
    ∃ e w, w ≠ x ∧ G.members e = {x, w} := by
  obtain ⟨e, he⟩ := not_forall.1 h
  obtain ⟨hx, hne⟩ := not_imp.1 he
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ G.members e, w ≠ x := by
    by_contra hcon
    refine hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun w hw => ?_⟩)
    by_contra hwx
    exact hcon ⟨w, hw, hwx⟩
  have hsub : ({x, w} : Finset V) ⊆ G.members e := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hx
    · rw [Finset.mem_singleton.1 hv]
      exact hw
  refine ⟨e, w, hwx, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [Finset.card_pair hwx.symm]
  exact hG e

/-- A violated star ratio is violated with some constant `C > 9 / 4`. -/
private theorem exists_const_lt {s o Q : ℝ} (hQ : 0 ≤ Q) (h : 9 / 4 * Q < s ^ 2 * (2 - o)) :
    ∃ C, 9 / 4 < C ∧ C * Q < s ^ 2 * (2 - o) := by
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (Q + 1) = s ^ 2 * (2 - o) - 9 / 4 * Q :=
    ⟨(s ^ 2 * (2 - o) - 9 / 4 * Q) / (Q + 1), div_pos (by linarith) (by linarith),
      div_mul_cancel₀ _ (by linarith)⟩
  refine ⟨9 / 4 + δ, by linarith, ?_⟩
  have e : (9 / 4 + δ) * Q = 9 / 4 * Q + δ * (Q + 1) - δ := by ring
  rw [e, hδQ]
  linarith

/-- `s ^ 3 ≤ Π` for a law with nonnegative masses. -/
private theorem pow_three_le_prod {μ : Setoid (Fin 3) → ℝ} (hμ : ∀ π, 0 ≤ μ π) :
    μ ⊤ ^ 3 ≤ ∏ l, (μ ⊤ + μ (alone l)) := by
  rw [Fin.prod_univ_three]
  have h0 : 0 ≤ μ ⊤ := hμ ⊤
  have h1 : μ ⊤ ≤ μ ⊤ + μ (alone 0) := le_add_of_nonneg_right (hμ _)
  have h2 : μ ⊤ ≤ μ ⊤ + μ (alone 1) := le_add_of_nonneg_right (hμ _)
  have h3 : μ ⊤ ≤ μ ⊤ + μ (alone 2) := le_add_of_nonneg_right (hμ _)
  have h12 : μ ⊤ * μ ⊤ ≤ (μ ⊤ + μ (alone 0)) * (μ ⊤ + μ (alone 1)) :=
    mul_le_mul h1 h2 h0 (add_nonneg h0 (hμ _))
  calc μ ⊤ ^ 3 = μ ⊤ * μ ⊤ * μ ⊤ := by ring
    _ ≤ (μ ⊤ + μ (alone 0)) * (μ ⊤ + μ (alone 1)) * (μ ⊤ + μ (alone 2)) :=
      mul_le_mul h12 h3 h0 (mul_nonneg (add_nonneg h0 (hμ _)) (add_nonneg h0 (hμ _)))

/-- **The edge at the extremal point.** Let `τ` be the extremal shift of `exists_extremal_shift`
at the law of `G`, let the terminal opposite to the largest connection probability be `i`, and let
the edge `e = {t i, w}` have a probability in `(0, 1)`. Then the first and second order conditions
along `e` and `edge_decomposition` contradict `StarRatio.false_of_slopes`, unless erasing `e` does
not change the law. -/
private theorem false_of_edge [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {t : Fin 3 → V} {p : E → ℝ} (hp : IsBias p) {τ C : ℝ} (hC : 9 / 4 < C)
    (hτ : 0 < τ) (hτs : τ < G.termLaw t p ⊤)
    (heq : (G.termLaw t p ⊤ - τ) ^ 2 * (1 + ∑ l, (G.termLaw t p ⊤ + G.termLaw t p (alone l)) -
      2 * (G.termLaw t p ⊤ - τ)) = C * ∏ l, (G.termLaw t p ⊤ + G.termLaw t p (alone l)))
    (hmax : ∀ q : E → ℝ, IsBias q → τ < G.termLaw t q ⊤ →
      (G.termLaw t q ⊤ - τ) ^ 2 * (1 + ∑ l, (G.termLaw t q ⊤ + G.termLaw t q (alone l)) -
        2 * (G.termLaw t q ⊤ - τ)) ≤ C * ∏ l, (G.termLaw t q ⊤ + G.termLaw t q (alone l)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ l, G.termLaw t p (alone l) ≤ G.termLaw t p (alone i)) {e : E} {w : V}
    (he : G.members e = {t i, w}) (hq0 : 0 < p e) (hq1 : p e < 1)
    (herase : (G.erase e).termLaw t p ≠ G.termLaw t p) : False := by
  set ρ := G.termLaw t p with hρ
  have hρ0 : ∀ π, 0 ≤ ρ π := G.termLaw_nonneg t hp
  -- the laws `μ₀` with `e` erased and `μ₁` with `e` contracted, and `edge` for them
  obtain ⟨y₁, y₂, y₃, z₁, z₂, hy₁, hy₂, hy₃, hz₁, hz₂, hβ, hγ, hδ, hds, hc₁, hc₂⟩ :=
    (G.erase e).edge_decomposition hp t hij hik hjk w
  rw [connProb_fin_three _ hij hik hjk, connProb_fin_three _ hij hik hjk] at hβ
  rw [connProb_fin_three _ hik hij hjk.symm, connProb_fin_three _ hik hij hjk.symm] at hγ
  rw [connProb_fin_three _ hjk hij.symm hik.symm, connProb_fin_three _ hjk hij.symm hik.symm] at hδ
  have hρq : ∀ π, ρ π = (1 - p e) * (G.erase e).termLaw t p π +
      p e * ((G.erase e).map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p π :=
    fun π => G.termLaw_eq_erase_add_contract t p he π
  have hupd : ∀ η π, G.termLaw t (Function.update p e (p e + η)) π =
      (1 - (p e + η)) * (G.erase e).termLaw t p π +
        (p e + η) * ((G.erase e).map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p π :=
    fun η π => G.termLaw_update t p he (p e + η) π
  have hs₀ := (G.erase e).sum_termLaw_eq_one t p
  have hs₁ := ((G.erase e).map (contractTo (t i) w)).sum_termLaw_eq_one (contractTo (t i) w ∘ t) p
  rw [sum_setoid_fin_three_of_ne _ hij hik hjk] at hs₀ hs₁
  generalize hμ₀ : (G.erase e).termLaw t p = μ₀ at hβ hγ hδ hds hc₁ hc₂ hρq hupd hs₀
  generalize ((G.erase e).map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p = μ₁
    at hβ hγ hδ hds hρq hupd hs₁
  -- the slopes of the five masses
  have dtop : μ₁ ⊤ - μ₀ ⊤ = y₁ + y₂ + y₃ := by linarith only [hds]
  have dk : μ₁ (alone k) - μ₀ (alone k) = z₁ - y₁ := by linarith only [hβ, hds]
  have dj : μ₁ (alone j) - μ₀ (alone j) = z₂ - y₂ := by linarith only [hγ, hds]
  have di : μ₁ (alone i) - μ₀ (alone i) = -y₃ := by linarith only [hδ, hds]
  have dbot : μ₁ ⊥ - μ₀ ⊥ = -(z₁ + z₂) := by linarith only [hs₀, hs₁, dtop, dk, dj, di]
  have hρd : ∀ π, ρ π = μ₀ π + p e * (μ₁ π - μ₀ π) := fun π => by rw [hρq]; ring
  have hud : ∀ η π, G.termLaw t (Function.update p e (p e + η)) π =
      ρ π + η * (μ₁ π - μ₀ π) := fun η π => by rw [hupd, hρd]; ring
  -- a degenerate edge does not change the law
  rcases eq_or_lt_of_le (add_nonneg (add_nonneg (add_nonneg hz₁ hy₂) hy₃)
    (add_nonneg (add_nonneg hz₂ hy₁) hy₃)) with hzero | hpos
  · have hl : ∀ l, l = i ∨ l = j ∨ l = k := fun l => by
      have hl := mem_univ l
      rw [Fin.univ_three_eq_of_ne hij hik hjk] at hl
      simpa using hl
    have hd : ∀ π, μ₁ π - μ₀ π = 0 := fun π => by
      rcases setoid_fin_three_cases π with rfl | rfl | ⟨l, rfl⟩
      · linarith only [dbot, hzero, hz₁, hz₂, hy₁, hy₂, hy₃]
      · linarith only [dtop, hzero, hz₁, hz₂, hy₁, hy₂, hy₃]
      · rcases hl l with rfl | rfl | rfl <;>
          linarith only [di, dj, dk, hzero, hz₁, hz₂, hy₁, hy₂, hy₃]
    refine herase (funext fun π => ?_)
    rw [hμ₀, hρd, hd]
    ring
  -- the cubic along the edge has a local minimum at `p e`
  rw [Fin.sum_univ_three_of_ne hij hik hjk, Fin.prod_univ_three_of_ne hij hik hjk] at heq
  obtain ⟨h1, h2⟩ := StarRatio.first_second_order (ds := y₁ + y₂ + y₃) (dxa := -y₃)
    (dxb := z₂ - y₂) (dxc := z₁ - y₁) heq (by
      have hc1 : Tendsto (fun η : ℝ => p e + η) (𝓝 0) (𝓝 (p e)) :=
        (by fun_prop : Continuous fun η : ℝ => p e + η).tendsto' 0 _ (by simp)
      have hc2 : Tendsto (fun η : ℝ => ρ ⊤ + η * (y₁ + y₂ + y₃)) (𝓝 0) (𝓝 (ρ ⊤)) :=
        (by fun_prop : Continuous fun η : ℝ => ρ ⊤ + η * (y₁ + y₂ + y₃)).tendsto' 0 _ (by simp)
      filter_upwards [hc1.eventually (Icc_mem_nhds hq0 hq1), hc2.eventually (lt_mem_nhds hτs)]
        with η hη1 hη2
      have hm := hmax _ (hp.update e hη1) (by rw [hud, dtop]; exact hη2)
      simp only [hud] at hm
      rw [Fin.sum_univ_three_of_ne hij hik hjk, Fin.prod_univ_three_of_ne hij hik hjk, dtop, di, dj,
        dk] at hm
      exact hm)
  -- `edge` at the extremal point
  have hob : ρ ⊥ + ρ (alone j) = μ₀ ⊥ + μ₀ (alone j) - p e * (z₁ + y₂) := by
    rw [hρd ⊥, hρd (alone j), dbot, dj]
    ring
  have hoc : ρ ⊥ + ρ (alone k) = μ₀ ⊥ + μ₀ (alone k) - p e * (z₂ + y₁) := by
    rw [hρd ⊥, hρd (alone k), dbot, dk]
    ring
  have hxb : ρ (alone j) = μ₀ (alone j) + p e * (z₂ - y₂) := by rw [hρd, dj]
  have hxc : ρ (alone k) = μ₀ (alone k) + p e * (z₁ - y₁) := by rw [hρd, dk]
  have hedge := StarRatio.edge_at hy₁ hy₂ hz₁ hz₂ hq0.le hob hoc hxb hxc
    (add_nonneg (hρ0 _) (hρ0 _)) (add_nonneg (hρ0 _) (hρ0 _)) hc₁ hc₂
  have hsρ := sum_setoid_fin_three_of_ne ρ hij hik hjk
  rw [G.sum_termLaw_eq_one t p] at hsρ
  refine StarRatio.false_of_slopes (s := ρ ⊤) (o := ρ ⊥) (xa := ρ (alone i))
    (xb := ρ (alone j)) (xc := ρ (alone k)) (τ := τ) (C := C) (dβ := y₁ + y₂ + y₃ + (z₁ - y₁))
    (dγ := y₁ + y₂ + y₃ + (z₂ - y₂)) (dδ := y₁ + y₂ + y₃ + -y₃) (ds := y₁ + y₂ + y₃) (hρ0 _)
    (hρ0 _) (hρ0 _) (by linarith only [hsρ]) hτ hτs (hi j) (hi k) hC (by linarith only [heq])
    (by linarith only [hy₂, hy₃, hz₁]) (by linarith only [hy₁, hy₃, hz₂])
    (by linarith only [hy₁, hy₂]) (by linarith only [hpos]) (by linarith only [hz₂, hy₁])
    (by linarith only [hz₁, hy₂]) (by linarith only [hedge]) h1 h2

/-- **The step of the minimal counterexample.** If every bond network with fewer edges with two
ends satisfies the star ratio, so does `G`. -/
private theorem starRatio_step [Finite V] [Fintype E] [DecidableEq E] {G : Network V E}
    (hG : G.IsBond)
    (ih : ∀ G' : Network V E, G'.IsBond → properCount G' < properCount G →
      ∀ (t : Fin 3 → V) (p : E → ℝ), IsBias p →
        G'.termLaw t p ⊤ ^ 2 * (2 - G'.termLaw t p ⊥) ≤
          9 / 4 * ∏ l, (G'.termLaw t p ⊤ + G'.termLaw t p (alone l)))
    (t : Fin 3 → V) {p : E → ℝ} (hp : IsBias p) :
    G.termLaw t p ⊤ ^ 2 * (2 - G.termLaw t p ⊥) ≤
      9 / 4 * ∏ l, (G.termLaw t p ⊤ + G.termLaw t p (alone l)) := by
  classical
  by_cases ht : Function.Injective t
  swap
  · exact G.starRatio_of_not_injective ht p
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC, hCv⟩ := exists_const_lt
    (prod_nonneg fun l _ => add_nonneg (G.termLaw_nonneg t hp _) (G.termLaw_nonneg t hp _)) hlt
  -- the extremal shift
  have hc := continuous_pi_iff.1 (G.continuous_termLaw t)
  obtain ⟨p', hp', τ, hτ, hτs, heq, hmax⟩ := exists_extremal_shift isCompact_setOf_isBias
    (σ := fun q => G.termLaw t q ⊤) (P := fun q => ∑ l, (G.termLaw t q ⊤ + G.termLaw t q (alone l)))
    (Q := fun q => ∏ l, (G.termLaw t q ⊤ + G.termLaw t q (alone l))) (hc ⊤)
    (continuous_finsetSum _ fun l _ => (hc ⊤).add (hc _))
    (continuous_finsetProd _ fun l _ => (hc ⊤).add (hc _))
    (by linarith only [hC]) (fun q hq => G.termLaw_nonneg t hq ⊤)
    (fun q hq => G.termLaw_le_one t hq ⊤)
    (fun q hq => pow_three_le_prod (G.termLaw_nonneg t hq)) hp
    (by rw [← two_sub_bot_eq (G.sum_termLaw_eq_one t p)]; exact hCv)
  set ρ := G.termLaw t p' with hρ
  have hρ0 : ∀ π, 0 ≤ ρ π := G.termLaw_nonneg t hp'
  -- a smaller network with the same law contradicts the extremal point
  have hsmall : ∀ (G' : Network V E) (t' : Fin 3 → V), G'.IsBond → properCount G' < properCount G →
      G'.termLaw t' p' = ρ → False := by
    intro G' t' hG' hlt' hlaw
    have h := ih G' hG' hlt' t' p' hp'
    rw [hlaw, Fin.prod_univ_three] at h
    have hs := sum_setoid_fin_three_of_ne ρ (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide)
    rw [G.sum_termLaw_eq_one t p'] at hs
    have hlt := StarRatio.shifted_cubic_lt (hρ0 _) (hρ0 _) (hρ0 _) (by linarith only [hs]) hC hτ
      hτs.le h
    rw [Fin.sum_univ_three, Fin.prod_univ_three] at heq
    linarith only [hlt, heq]
  -- all edges with two ends have probabilities in `(0, 1)`
  have hint : ∀ e, 1 < (G.members e).card → 0 < p' e ∧ p' e < 1 := by
    intro e he
    obtain ⟨x, w, -, hxw⟩ := card_eq_two.1 (le_antisymm (hG e) he)
    refine ⟨lt_of_le_of_ne (hp' e).1 fun h0 => ?_, lt_of_le_of_ne (hp' e).2 fun h1 => ?_⟩
    · refine hsmall (G.erase e) t (hG.erase e) (properCount_erase_lt G he) (funext fun π => ?_)
      rw [hρ, G.termLaw_eq_erase_add_contract t p' hxw, ← h0]
      ring
    · refine hsmall ((G.erase e).map (contractTo x w)) (contractTo x w ∘ t)
        (isBond_map (hG.erase e) _) ((properCount_map_le _ _).trans_lt (properCount_erase_lt G he))
        (funext fun π => ?_)
      rw [hρ, G.termLaw_eq_erase_add_contract t p' hxw, h1]
      ring
  -- the terminal `i` opposite to the largest connection probability, and an edge at `t i`
  obtain ⟨i, hi⟩ := Finite.exists_max fun l => ρ (alone l)
  obtain ⟨j, k, hij, hik, hjk⟩ := Fin.exists_ne_ne_ne i
  have hs0 : 0 < ρ ⊤ := hτ.trans hτs
  obtain ⟨e, w, hw, he⟩ : ∃ e w, w ≠ t i ∧ G.members e = {t i, w} := by
    refine exists_edge_at hG fun h => hs0.ne' ?_
    rw [hρ, termLaw_apply, ← bernProb_empty p']
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro htop
    have hc : G.termPartition t ω i j := by rw [htop]; exact Setoid.top_def ▸ trivial
    exact hij (ht ((G.conn_iff_eq_of_forall_members h ω).1 hc))
  have hep : 1 < (G.members e).card := by rw [he, card_pair hw.symm]; norm_num
  obtain ⟨hq0, hq1⟩ := hint e hep
  exact false_of_edge hp' hC hτ hτs heq (fun q hq => hmax q hq) hij hik hjk hi he hq0 hq1
    fun h => hsmall (G.erase e) t (hG.erase e) (properCount_erase_lt G hep) h

/-- **The star ratio for bond networks**, in the masses of the law: with `s = P(⊤)`,
`o = P(⊥)` and `x_l = P(alone l)`, one has `s ^ 2 (2 - o) ≤ (9 / 4) ∏ₗ (s + x_l)`. -/
theorem sq_termLaw_top_mul_le [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)
    (hG : G.IsBond) (t : Fin 3 → V) {p : E → ℝ}
    (hp : IsBias p) :
    G.termLaw t p ⊤ ^ 2 * (2 - G.termLaw t p ⊥) ≤
      9 / 4 * ∏ l, (G.termLaw t p ⊤ + G.termLaw t p (alone l)) := by
  generalize hn : properCount G = n
  induction n using Nat.strong_induction_on generalizing G t p with
  | _ n ih =>
    exact starRatio_step hG (fun G' hG' hlt t' p' hp' => ih _ (hn ▸ hlt) G' hG' t' hp' rfl) t hp

end Network

/-! ### The star ratio -/

/-- **Star ratio** on the closed law space of bond percolation with three terminals:
`P(abc) ^ 2 (2 - P(a|b|c)) ≤ (9 / 4) P(ab) P(ac) P(bc)`. -/
theorem starRatio_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    μ ⊤ ^ 2 * (2 - μ ⊥) ≤ 9 / 4 * (connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) := by
  refine bondClosure_subset_of_forall_termLaw_mem (S := {ν | ν ⊤ ^ 2 * (2 - ν ⊥) ≤
    9 / 4 * (connProb ν 0 1 * connProb ν 0 2 * connProb ν 1 2)}) (isClosed_le (by fun_prop)
      (continuous_const.mul (((continuous_connProb 0 1).mul (continuous_connProb 0 2)).mul
        (continuous_connProb 1 2)))) (fun n m G p hG hp => ?_) hμ
  change _ ≤ _
  rw [prod_connProb_eq]
  exact G.sq_termLaw_top_mul_le hG Sum.inl hp

/-- **Star ratio** for three vertices of a bond network:
`P(abc) ^ 2 (2 - P(a|b|c)) ≤ (9 / 4) P(a ∼ b) P(a ∼ c) P(b ∼ c)`. -/
theorem Network.sq_bernProb_conn_conn_mul_le {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω a c} ^ 2 *
        (2 - bernProb p {ω | ¬G.conn ω a b ∧ ¬G.conn ω a c ∧ ¬G.conn ω b c}) ≤
      9 / 4 * (bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω a c} *
        bernProb p {ω | G.conn ω b c}) := by
  classical
  have := Fintype.ofFinite V
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have key := G.sq_termLaw_top_mul_le hG ![a, b, c] hp
  rw [← prod_connProb_eq, connProb_termLaw, connProb_termLaw, connProb_termLaw,
    termLaw_fin_three_top _ _ _ h01 h02 h12, termLaw_fin_three_bot _ _ _ h01 h02 h12] at key
  exact key

/-- The star ratio is at most `3 / 2`: `P(abc) ≤ (3 / 2) √(P(ab) P(ac) P(bc))` on the closed law
space of bond percolation with three terminals. -/
theorem top_le_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    μ ⊤ ≤ 3 / 2 * √(connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) := by
  have h := starRatio_of_mem_bondClosure hμ
  have hb1 : μ ⊥ ≤ 1 := lawProb_singleton μ ⊥ ▸ (lawProb_mem_Icc_of_mem_bondClosure hμ {⊥}).2
  have h2 : μ ⊤ ^ 2 * 1 ≤ μ ⊤ ^ 2 * (2 - μ ⊥) :=
    mul_le_mul_of_nonneg_left (by linarith only [hb1]) (sq_nonneg _)
  have hsq : μ ⊤ ^ 2 ≤ 9 / 4 * (connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) := by
    linarith only [h, h2]
  have hprod : 0 ≤ connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 := by
    linarith only [hsq, sq_nonneg (μ ⊤)]
  have hr := Real.sq_sqrt hprod
  have key2 : μ ⊤ ^ 2 ≤ (3 / 2 * √(connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2)) ^ 2 := by
    rw [mul_pow, hr]
    linarith only [hsq]
  exact le_of_sq_le_sq key2 (by positivity)

/-! ### The star-ratio constant -/

/-- The **star-ratio constant** `C₃` (catalog Theorem 3.7, part 4): the supremum of
`P(abc) / √(P(ab) P(ac) P(bc))` over the laws of the closed law space `bondClosure (Fin 3)` with
`P(ab) P(ac) P(bc) > 0`. The star ratio gives `C₃ ≤ 3 / 2` (`starRatioConst_le_three_halves`);
the exact value is not known. -/
noncomputable def starRatioConst : ℝ :=
  ⨆ μ : {μ : Setoid (Fin 3) → ℝ // μ ∈ bondClosure (Fin 3) ∧
      0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2},
    μ.val ⊤ / √(connProb μ.val 0 1 * connProb μ.val 0 2 * connProb μ.val 1 2)

/-- Unfolding of `starRatioConst`. -/
theorem starRatioConst_def : starRatioConst =
    ⨆ μ : {μ : Setoid (Fin 3) → ℝ // μ ∈ bondClosure (Fin 3) ∧
        0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2},
      μ.val ⊤ / √(connProb μ.val 0 1 * connProb μ.val 0 2 * connProb μ.val 1 2) :=
  rfl

/-- The ratio of every law of `bondClosure (Fin 3)` with positive connection probabilities is at
most `3 / 2`. -/
theorem top_div_sqrt_le_three_halves {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (hP : 0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) :
    μ ⊤ / √(connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) ≤ 3 / 2 :=
  (div_le_iff₀ (Real.sqrt_pos.2 hP)).2 (top_le_of_mem_bondClosure hμ)

/-- **The star-ratio constant is at most `3 / 2`**, by the star ratio `s ^ 2 (2 - o) ≤ (9 / 4) Π`
and `o ≤ 1`. -/
theorem starRatioConst_le_three_halves : starRatioConst ≤ 3 / 2 :=
  Real.iSup_le (fun μ => top_div_sqrt_le_three_halves μ.property.1 μ.property.2) (by norm_num)

/-- Every law of `bondClosure (Fin 3)` with positive connection probabilities has ratio at most
the star-ratio constant. -/
theorem top_div_sqrt_le_starRatioConst {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (hP : 0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) :
    μ ⊤ / √(connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) ≤ starRatioConst := by
  refine le_ciSup (f := fun μ : {μ : Setoid (Fin 3) → ℝ // μ ∈ bondClosure (Fin 3) ∧
      0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2} =>
    μ.val ⊤ / √(connProb μ.val 0 1 * connProb μ.val 0 2 * connProb μ.val 1 2)) ?_ ⟨μ, hμ, hP⟩
  exact ⟨3 / 2, by
    rintro _ ⟨ν, rfl⟩
    exact top_div_sqrt_le_three_halves ν.property.1 ν.property.2⟩

/-- **Star ratio**: the statement `StarRatio`, which is `starRatio_of_mem_bondClosure`. -/
theorem starRatio : StarRatio := fun hμ => starRatio_of_mem_bondClosure hμ

end Percolation
