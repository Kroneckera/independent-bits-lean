/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.RootCovariance.FirstVariation

/-!
# The root covariance with the constant three

Outline: `GUIDE.md` §7.4. Source: the proof of the root covariance bound with the constant three;
its random threshold tree and rare leaf are replaced by an induction over the edges at the roots.

For three vertices `a`, `b`, `c` of a bond network let `p = P(a ∼ b)`, `q = P(a ∼ c)`,
`r = P(b ∼ c)`,
`s = P(a ∼ b, a ∼ c)`, `δ = r - s = P(b ∼ c, a ≁ b)`, and `v = s - p q`, the covariance of the
events `a ∼ b` and `a ∼ c`. Then `v² ≤ 3 p q δ` (`Network.bernCov_sq_le_three_mul`, which proves the
statement `RootCovariance`). The bound is multiplicative in `p` and `q` and incomparable with the
entropy bound `v ≤ 4 δ log (1 / δ)`; it is also the tool for the boundary laws and the six-edge laws
of three terminals (`mem_boundedBondLaws_zero_two`, `mem_boundedBondLaws_three_six`).

*Proof.* Read a set of roots `B` as one contracted vertex. Fix `h ∈ (0, 1)` and `Q`. The seed is
`h (2 + h) s ≤ (1 - h²) p Q + 3 h² r` for `p = P(a ∼ B) ≤ h` and every `Q` at least the probability
`g` that `a ∼ c` off `B`. Every term is affine in the probability of an edge at `B`.

* If `P(a ∼ B) = h`, the seed follows from the deletion of `B` and the first variation
  (`Network.seed_of_eq`).
* Otherwise induct over the edges at `B` (`Network.le_seed_of_le`): erase an edge, or add its
  members to the roots. If both values of `P(a ∼ B)` are at most `h`, average. If not, the law is a
  mixture of the erased edge and of the edge with the probability at which `P(a ∼ B) = h`.

For `B = {b}` and `Q = q` the seed says `(1 - h)² p q - 2 h (1 - h) v + 3 h² δ ≥ 0` for
`h ∈ [p, 1)`; the choice `h = v / (v + 3 δ)` gives the bound (`sq_le_three_mul_of_seed`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The algebra of the conclusion -/

/-- **Optimizing the seed.** If `0 ≤ v ≤ q (1 - p)` and
`(1 - h)² p q - 2 h (1 - h) v + 3 h² δ ≥ 0` for every `h ∈ [p, 1)` with `h > 0`, then
`v² ≤ 3 p q δ`. -/
theorem sq_le_three_mul_of_seed {p q v δ : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (hvq : v ≤ q * (1 - p)) (hδ : 0 ≤ δ)
    (H : ∀ h, p ≤ h → 0 < h → h < 1 →
      0 ≤ (1 - h) ^ 2 * (p * q) - 2 * h * (1 - h) * v + 3 * h ^ 2 * δ) :
    v ^ 2 ≤ 3 * p * q * δ := by
  by_cases hcase : v * (1 - p) ≤ 3 * δ * p
  · -- the seed is not needed: `v² ≤ v q (1 - p) ≤ 3 p q δ`
    calc v ^ 2 = v * v := sq v
      _ ≤ v * (q * (1 - p)) := mul_le_mul_of_nonneg_left hvq hv
      _ = q * (v * (1 - p)) := by ring
      _ ≤ q * (3 * δ * p) := mul_le_mul_of_nonneg_left hcase hq
      _ = 3 * p * q * δ := by ring
  push Not at hcase
  have hvpos : 0 < v := by
    refine hv.lt_of_ne fun h => ?_
    rw [← h, zero_mul] at hcase
    exact hcase.not_ge (mul_nonneg (mul_nonneg (by norm_num) hδ) hp)
  rcases hδ.lt_or_eq with hδpos | hδ0
  · -- `h = v / (v + 3 δ)`
    have hD : 0 < v + 3 * δ := by linarith
    have hh1 : v / (v + 3 * δ) < 1 := (div_lt_one hD).2 (by linarith)
    have hph : p ≤ v / (v + 3 * δ) := by
      rw [le_div_iff₀ hD]
      linarith [mul_add p v (3 * δ), mul_sub v 1 p]
    have hfe : (1 - v / (v + 3 * δ)) ^ 2 * (p * q) -
        2 * (v / (v + 3 * δ)) * (1 - v / (v + 3 * δ)) * v + 3 * (v / (v + 3 * δ)) ^ 2 * δ =
        3 * δ * (3 * δ * (p * q) - v ^ 2) / (v + 3 * δ) ^ 2 := by
      field_simp
      ring
    have H' := H _ hph (div_pos hvpos hD) hh1
    rw [hfe] at H'
    have h3 : 0 ≤ 3 * δ * (3 * δ * (p * q) - v ^ 2) := by
      have := mul_nonneg H' (sq_nonneg (v + 3 * δ))
      rwa [div_mul_cancel₀ _ (pow_pos hD 2).ne'] at this
    have h4 := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 3 * δ)).1 h3
    linarith
  · -- `δ = 0`: the seed for `h` close to `1` forces `v = 0`
    subst hδ0
    have hA : 0 < p * q + 2 * v := by positivity
    have hk1 : (p * q + v) / (p * q + 2 * v) < 1 := (div_lt_one hA).2 (by linarith)
    have hk : p * q < (p * q + v) / (p * q + 2 * v) * (p * q + 2 * v) := by
      rw [div_mul_cancel₀ _ hA.ne']
      linarith
    have hh1 : max p ((p * q + v) / (p * q + 2 * v)) < 1 := max_lt hp1 hk1
    have hkh := le_max_right p ((p * q + v) / (p * q + 2 * v))
    have hh0 : 0 < max p ((p * q + v) / (p * q + 2 * v)) :=
      (div_pos (by positivity) hA).trans_le hkh
    have hlt := hk.trans_le (mul_le_mul_of_nonneg_right hkh hA.le)
    have H' := H _ (le_max_left _ _) hh0 hh1
    have hneg : (1 - max p ((p * q + v) / (p * q + 2 * v))) *
        ((1 - max p ((p * q + v) / (p * q + 2 * v))) * (p * q) -
          2 * max p ((p * q + v) / (p * q + 2 * v)) * v) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- One step of the induction: averaging two instances of the seed. -/
private theorem seed_average {α β γ Q t s₀ s₁ r₀ r₁ x₀ x₁ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : α * s₀ ≤ β * x₀ * Q + γ * r₀) (h₁ : α * s₁ ≤ β * x₁ * Q + γ * r₁) :
    α * ((1 - t) * s₀ + t * s₁) ≤
      β * ((1 - t) * x₀ + t * x₁) * Q + γ * ((1 - t) * r₀ + t * r₁) := by
  linear_combination mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 ht₁) +
    mul_le_mul_of_nonneg_left h₁ ht₀

/-- One step of the induction: the mixture of the erased edge and of the edge with probability `t'`
at which `P(a ∼ B) = h`, for `t ≤ t'`. -/
private theorem seed_mixture {α β γ Q h g t t' s₀ s₁ r₀ r₁ x₀ x₁ : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hgQ : g ≤ Q) (ht₀ : 0 ≤ t) (htt' : t ≤ t') (ht' : 0 < t')
    (hx : (1 - t') * x₀ + t' * x₁ = h) (h₀ : α * s₀ ≤ β * x₀ * Q + γ * r₀)
    (h₁ : α * ((1 - t') * s₀ + t' * s₁) ≤ β * h * g + γ * ((1 - t') * r₀ + t' * r₁)) :
    α * ((1 - t) * s₀ + t * s₁) ≤
      β * ((1 - t) * x₀ + t * x₁) * Q + γ * ((1 - t) * r₀ + t * r₁) := by
  obtain ⟨l, rfl⟩ : ∃ l, t = l * t' := ⟨t / t', (div_mul_cancel₀ t ht'.ne').symm⟩
  have hl0 : 0 ≤ l := nonneg_of_mul_nonneg_left ht₀ ht'
  have hl1 : l ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) ht'
  have hS : (1 - l * t') * s₀ + l * t' * s₁ = (1 - l) * s₀ + l * ((1 - t') * s₀ + t' * s₁) := by
    ring
  have hR : (1 - l * t') * r₀ + l * t' * r₁ = (1 - l) * r₀ + l * ((1 - t') * r₀ + t' * r₁) := by
    ring
  have hX : (1 - l * t') * x₀ + l * t' * x₁ = (1 - l) * x₀ + l * h := by
    rw [← hx]
    ring
  rw [hS, hR, hX]
  have a1 := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hl1)
  have a2 := mul_le_mul_of_nonneg_left h₁ hl0
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgQ (mul_nonneg hβ hh)) hl0
  linear_combination a1 + a2 + a3

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Peeling an edge at the roots -/

/-- The connection off `B` decreases when an edge at `B` is erased and its members are added to
`B`. -/
theorem bernProb_cluster_avoid_erase_le {p : E → ℝ} (hp : IsBias p) {e : E} (B : Finset V)
    (a c : V) :
    bernProb p {ω | a ∈ (G.erase e).cluster ((G.erase e).avoid (B ∪ G.members e) ω) {c}} ≤
      bernProb p {ω | a ∈ (G.erase e).cluster ((G.erase e).avoid B ω) {c}} := by
  refine bernProb_mono hp fun ω hω => ?_
  exact (G.erase e).cluster_mono
    ((G.erase e).avoid_anti (Finset.subset_union_left (s₂ := G.members e)) ω) {c} hω

/-! ### The seed -/

/-- **The seed at `P(a ∼ B) = h`**, from the deletion of `B` and the first variation:
`h (2 + h) s ≤ (1 - h²) h g + 3 h² r`. -/
private theorem seed_of_eq (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (B : Finset V) (a c : V)
    {h : ℝ} (hh : 0 ≤ h) (hpB : bernProb p {ω | a ∈ G.cluster ω B} = h) :
    h * (2 + h) * bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ≤
      (1 - h ^ 2) * h * bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}} +
        3 * h ^ 2 * bernProb p {ω | c ∈ G.cluster ω B} := by
  have hFV := G.sq_mul_le_firstVariation hG hp B a c
  have hDel := G.one_sub_mul_sub_le_deletion hG hp B a c
  have hu : bernProb p {ω | a ∉ G.cluster ω B} = 1 - h := by
    rw [← hpB, ← bernProb_compl]
    rfl
  rw [hu] at hFV
  rw [hpB, G.bernProb_mem_or_eq B a c p] at hDel
  rw [G.bernProb_mem_eq B a c p]
  -- `h (FV) + h (1 + h) (deletion)`
  nlinarith [mul_le_mul_of_nonneg_left hFV hh,
    mul_le_mul_of_nonneg_left hDel (by positivity : 0 ≤ h * (1 + h))]

/-- **The seed by induction over the edges at the roots.** Let `α s ≤ β h g + γ r` hold for all bond
networks and roots with `P(a ∼ B) = h < 1`, where `β, γ ≥ 0`. Then `α s ≤ β P(a ∼ B) Q + γ r`
whenever `P(a ∼ B) ≤ h` and `Q` is at least the probability `g` that `a ∼ c` off `B`. -/
private theorem le_seed_of_le {a c : V} {α β γ h : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (hh1 : h < 1)
    (H : ∀ (G : Network V E) (p : E → ℝ) (B : Finset V), G.IsBond → IsBias p →
      bernProb p {ω | a ∈ G.cluster ω B} = h →
      α * bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ≤
        β * h * bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}} +
          γ * bernProb p {ω | c ∈ G.cluster ω B})
    (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (B : Finset V) {Q : ℝ}
    (hQ : bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}} ≤ Q)
    (hpB : bernProb p {ω | a ∈ G.cluster ω B} ≤ h) :
    α * bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ≤
      β * bernProb p {ω | a ∈ G.cluster ω B} * Q + γ * bernProb p {ω | c ∈ G.cluster ω B} := by
  induction G, B using induction_rootSet generalizing Q with
  | base G B hB =>
    -- no hyperedge meets `B`: the cluster of `B` is `B`, and `a ∉ B`
    have hcl : ∀ ω, G.cluster ω B = B := fun ω =>
      subset_antisymm (G.cluster_subset subset_rfl fun e _ he => absurd (hB e) he)
        (G.subset_cluster ω B)
    have ha : a ∉ B := fun haB => by
      have h1 : bernProb p {ω | a ∈ G.cluster ω B} = 1 := by
        simp only [hcl, haB, Set.ofPred_true, bernProb_univ]
      linarith
    simp only [hcl, ha, false_and, Set.ofPred_false, bernProb_empty, mul_zero, zero_mul, zero_add]
    exact mul_nonneg hγ (bernProb_nonneg hp _)
  | step G B e he ih₀ ih₁ =>
  -- the probabilities of the events of `C_B` are affine in the bias of `e`
  have hx := G.bernProb_cluster_peel p he fun S => a ∈ S
  have hsc := G.bernProb_cluster_peel p he fun S => a ∈ S ∧ c ∈ S
  have hr := G.bernProb_cluster_peel p he fun S => c ∈ S
  rw [hx, hsc, hr]
  rw [hx] at hpB
  -- the connection off `B`
  have hg : bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}} =
      bernProb p {ω | a ∈ (G.erase e).cluster ((G.erase e).avoid B ω) {c}} := by
    simpa using G.bernProb_cluster_avoid_update p he a c (p e)
  rw [hg] at hQ
  have hg₁ := G.bernProb_cluster_avoid_erase_le hp (e := e) B a c
  have hx01 : bernProb p {ω | a ∈ (G.erase e).cluster ω B} ≤
      bernProb p {ω | a ∈ (G.erase e).cluster ω (B ∪ G.members e)} :=
    bernProb_mono hp fun ω h => (G.erase e).cluster_mono_right ω subset_union_left h
  have ht0 := (hp e).1
  have ht1 := (hp e).2
  have hx0h : bernProb p {ω | a ∈ (G.erase e).cluster ω B} ≤ h :=
    calc _ = (1 - p e) * bernProb p {ω | a ∈ (G.erase e).cluster ω B} +
          p e * bernProb p {ω | a ∈ (G.erase e).cluster ω B} := by ring
      _ ≤ _ := by gcongr
      _ ≤ h := hpB
  have IH₀ := ih₀ (hG.erase e) hQ hx0h
  by_cases hx1h : bernProb p {ω | a ∈ (G.erase e).cluster ω (B ∪ G.members e)} ≤ h
  · exact seed_average ht0 ht1 IH₀ (ih₁ (hG.erase e) (hg₁.trans hQ) hx1h)
  -- the mixture of the erased edge and of the edge at the bias `t'` with `P(a ∼ B) = h`
  push Not at hx1h
  set x₀ := bernProb p {ω | a ∈ (G.erase e).cluster ω B}
  set x₁ := bernProb p {ω | a ∈ (G.erase e).cluster ω (B ∪ G.members e)}
  have hd : 0 < x₁ - x₀ := by linarith
  set t' := (h - x₀) / (x₁ - x₀) with ht'
  have ht'0 : 0 ≤ t' := div_nonneg (by linarith) hd.le
  have ht'1 : t' ≤ 1 := (div_le_one hd).2 (by linarith)
  have ht'd : t' * (x₁ - x₀) = h - x₀ := div_mul_cancel₀ _ hd.ne'
  have hxt' : (1 - t') * x₀ + t' * x₁ = h := by linear_combination ht'd
  have htt' : p e ≤ t' := by
    rw [ht', le_div_iff₀ hd]
    linear_combination hpB
  rcases ht'0.eq_or_lt with ht'eq | ht'pos
  · have he0 : p e = 0 := le_antisymm (htt'.trans ht'eq.symm.le) ht0
    simp only [he0, sub_zero, one_mul, zero_mul, add_zero]
    exact IH₀
  have hp' : IsBias (Function.update p e t') := hp.update e ⟨ht'0, ht'1⟩
  have hx' := G.bernProb_cluster_update p he (fun S => a ∈ S) t'
  have hsc' := G.bernProb_cluster_update p he (fun S => a ∈ S ∧ c ∈ S) t'
  have hr' := G.bernProb_cluster_update p he (fun S => c ∈ S) t'
  have hH := H G (Function.update p e t') B hG hp' (hx'.trans hxt')
  rw [hsc', hr', G.bernProb_cluster_avoid_update p he a c t'] at hH
  exact seed_mixture hβ hh hQ ht0 htt' ht'pos hxt' IH₀ hH

/-- **The seed.** In a bond network let `p = P(a ∼ B) ≤ h < 1`, `s = P(a ∼ B, c ∼ B)`,
`r = P(c ∼ B)`, and let `Q` be at least the probability that `a ∼ c` after the hyperedges at `B`
have been deleted. Then `h (2 + h) s ≤ (1 - h²) p Q + 3 h² r`. -/
theorem seed_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (B : Finset V) (a c : V) {h Q : ℝ}
    (hh : 0 ≤ h) (hh1 : h < 1) (hQ : bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}} ≤ Q)
    (hpB : bernProb p {ω | a ∈ G.cluster ω B} ≤ h) :
    h * (2 + h) * bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ≤
      (1 - h ^ 2) * bernProb p {ω | a ∈ G.cluster ω B} * Q +
        3 * h ^ 2 * bernProb p {ω | c ∈ G.cluster ω B} :=
  G.le_seed_of_le (by nlinarith) (by positivity) hh hh1
    (fun G' p' B' hG' hp' hpB' => G'.seed_of_eq hG' hp' B' a c hh hpB') hG hp B hQ hpB

end Network

/-! ### The root covariance -/

/-- **The root covariance with the constant three.** For three vertices of a bond network,
`v² ≤ 3 p q δ`, where `v` is the covariance of the events `a ∼ b` and `a ∼ c`, `p = P(a ∼ b)`,
`q = P(a ∼ c)`, and `δ = P(b ∼ c, a ≁ b)`. -/
theorem Network.bernCov_sq_le_three_mul {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ^ 2 ≤
      3 * bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω a c} *
        bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
  classical
  have := Fintype.ofFinite V
  -- the events of the cluster of `b`
  have hab : {ω | a ∈ G.cluster ω {b}} = {ω | G.conn ω a b} := by
    ext ω
    simp [(G.conn ω).comm']
  have habc : {ω | a ∈ G.cluster ω {b} ∧ c ∈ G.cluster ω {b}} =
      {ω | G.conn ω a b} ∩ {ω | G.conn ω a c} := by
    ext ω
    simp only [mem_cluster, mem_singleton, exists_eq_left, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(G.conn ω).symm' h₁, (G.conn ω).trans' ((G.conn ω).symm' h₁) h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨(G.conn ω).symm' h₁, (G.conn ω).trans' ((G.conn ω).symm' h₁) h₂⟩⟩
  have hbc : {ω | c ∈ G.cluster ω {b}} = {ω | G.conn ω b c} := by
    ext ω
    simp
  -- `r = s + δ`
  have hr : bernProb p {ω | G.conn ω b c} = bernProb p ({ω | G.conn ω a b} ∩ {ω | G.conn ω a c}) +
      bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
    rw [← bernProb_inter_add_bernProb_diff p {ω | G.conn ω b c} {ω | G.conn ω a b}]
    congr 2
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, (G.conn ω).trans' h₂ h₁⟩,
      fun ⟨h₁, h₂⟩ => ⟨(G.conn ω).trans' ((G.conn ω).symm' h₁) h₂, h₁⟩⟩
  -- the covariance
  have hv : bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      bernProb p ({ω | G.conn ω a b} ∩ {ω | G.conn ω a c}) -
        bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω a c} := by
    rw [bernCov, ← bernExp_indicator_mul_indicator]
    rfl
  have hup := G.isUpperSet_setOf_conn
  have hv0 := bernCov_nonneg hp (hup a b).monotone_indicator_one (hup a c).monotone_indicator_one
  rw [hv] at hv0 ⊢
  set P := bernProb p {ω | G.conn ω a b}
  set q := bernProb p {ω | G.conn ω a c}
  set s := bernProb p ({ω | G.conn ω a b} ∩ {ω | G.conn ω a c})
  set δ := bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}
  have hP0 : 0 ≤ P := bernProb_nonneg hp _
  have hP1 : P ≤ 1 := bernProb_le_one hp _
  have hq0 : 0 ≤ q := bernProb_nonneg hp _
  have hδ0 : 0 ≤ δ := bernProb_nonneg hp _
  have hsq : s ≤ q := bernProb_mono hp Set.inter_subset_right
  rcases hP1.lt_or_eq with hP1 | hP1
  · refine sq_le_three_mul_of_seed hP0 hP1 hq0 hv0 (by nlinarith) hδ0 fun h hPh hh0 hh1 => ?_
    -- the seed for the root `b` and `Q = q`
    have hQ : bernProb p {ω | a ∈ G.cluster (G.avoid {b} ω) {c}} ≤ q :=
      bernProb_mono hp fun ω hω => by
        have := G.cluster_mono (G.avoid_le {b} ω) {c} hω
        simpa [(G.conn ω).comm'] using this
    have hseed := G.seed_le hG hp {b} a c hh0.le hh1 hQ (by rw [hab]; exact hPh)
    rw [hab, habc, hbc, hr] at hseed
    nlinarith [hseed]
  · -- `P = 1`: then `v = 0`
    have hv' : s - P * q = 0 := by
      rw [hP1] at hv0 ⊢
      linarith
    rw [hv', sq, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP0) hq0) hδ0

end Percolation
