/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.Exponential
public import Percolation.ThreePoint.Entropy.Constant

/-!
# The entropy bound with the constant two

For a law of three terminals in the closed law space of bond percolation let `v` be the covariance
of the events `0 ∼ 1` and `0 ∼ 2`, let `δ` be the probability that `1` and `2` are joined and `0` is
alone, and `q = P(0 ∼ 1)`. Then `v ≤ 2 δ log (e (q + δ) / δ)`, and `q + δ` is the probability that
`1` is joined to `0` or to `2` (`Network.bernProb_mem_cluster_pair`).

* `Network.bernCov_conn_le_two_mul_log`: the bound for finite bond networks.
* `Percolation.rootCov_le_two_mul_log`: the bound on the closed law space.
* `Percolation.rootCov_le_two_negMulLog_add`: the weaker bound `2 δ log (1 / δ) + 2 δ`.
* `Percolation.entropySlope_le_two`: the entropy constant is at most `2`.

The proof adds an edge between the root `a` and the vertex `c`, which is closed with probability
`1 / e`. This divides `δ` by `e`, does not make `v / δ` smaller, and gives `c` a contact rate of at
least `1`. In the new network the term of `c` in the exponential inequality
`Network.sum_contactRate_mul_exp_le` is the bound.
-/

@[expose] public section

open BernoulliCube Filter Finset Real
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **One more edge at the root.** Add an edge between `a` and `c` with the probability `x`. In the
events `a ∼ b`, `a ∼ c` and `b ∼ {a, c}` an open new edge replaces the root `a` by the roots `a`
and `c`. -/
private theorem bernProb_union_pair (p : E → ℝ) (a c : V) (x : ℝ) {U : Finset V} (ha : a ∈ U)
    (P : Finset V → Prop) :
    bernProb (Sum.elim p fun _ : Unit => x)
        {ω | P ((G.union ⟨fun _ : Unit => {a, c}⟩).cluster ω U)} =
      (1 - x) * bernProb p {ω | P (G.cluster ω U)} +
        x * bernProb p {ω | P (G.cluster ω (U ∪ {a, c}))} := by
  have hP : ∀ W : Finset V, bernProb (Sum.elim p fun _ : Unit => x)
      {ω | P (((G.union ⟨fun _ : Unit => {a, c}⟩).erase (.inr ())).cluster ω W)} =
      bernProb p {ω | P (G.cluster ω W)} := fun W => by
    have h : ∀ ω : E ⊕ Unit → Bool,
        ((G.union ⟨fun _ : Unit => {a, c}⟩).erase (.inr ())).cluster ω W =
          G.cluster (ω ∘ Sum.inl) W := fun ω => by
      refine cluster_congr (conn_congr fun y z => ?_) W
      rw [joins_iff, joins_iff, Sum.exists]
      simp
    simp only [h]
    exact bernProb_comp_embedding ⟨Sum.inl, Sum.inl_injective⟩ (Sum.elim p fun _ : Unit => x)
      {ω | P (G.cluster ω W)}
  rw [(G.union ⟨fun _ : Unit => {a, c}⟩).bernProb_cluster_peel _ (e := .inr ())
    (not_disjoint_iff.2 ⟨a, mem_insert_self a {c}, ha⟩) P, hP, hP]
  simp

omit [DecidableEq V] in
/-- The covariance of `a ∼ b` and `a ∼ c` in terms of the cluster of `a`. -/
private theorem bernCov_conn_eq_cluster (p : E → ℝ) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      bernProb p {ω | b ∈ G.cluster ω {a} ∧ c ∈ G.cluster ω {a}} -
        bernProb p {ω | b ∈ G.cluster ω {a}} * bernProb p {ω | c ∈ G.cluster ω {a}} := by
  simp only [mem_cluster_singleton]
  exact bernCov_indicator_one p _ _

omit [Fintype V] [DecidableEq V] in
/-- The entropy bound with the constant two, for a network without surely open edges. -/
private theorem mul_exp_le_of_lt_one [Finite V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (hp₁ : ∀ e, p e < 1) (a b c : V) (hδ : 0 < bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) :
    bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        exp (bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) /
          (2 * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b})) ≤
      exp 1 * (bernProb p {ω | G.conn ω a b} + bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  have := Fintype.ofFinite V
  have hab : a ≠ b := by
    rintro rfl
    refine hδ.ne' ((congrArg _ (Set.eq_empty_of_forall_notMem fun ω h => ?_)).trans
      (bernProb_empty p))
    exact h.2 ((G.conn ω).refl' a)
  -- the new edge is closed with probability `y = 1 / e`
  obtain ⟨y, hy⟩ : ∃ y, y = exp (-1) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ exp_pos _
  have hy1 : y < 1 := by rw [hy, exp_lt_one_iff]; norm_num
  obtain ⟨H, hH⟩ : ∃ H, H = G.union (⟨fun _ : Unit => {a, c}⟩ : Network V Unit) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = Sum.elim p fun _ : Unit => 1 - y := ⟨_, rfl⟩
  have hHG : H.IsBond := hH ▸ isBond_union hG fun _ => card_le_two
  have hb' : IsBias p' := hp' ▸ hp.sumElim fun _ => ⟨sub_nonneg.2 hy1.le, sub_le_self 1 hy0.le⟩
  have hb₁ : ∀ e, p' e < 1 := by
    rw [hp']
    rintro (e | e)
    · exact hp₁ e
    · exact sub_lt_self 1 hy0
  have key : ∀ {U : Finset V}, a ∈ U → ∀ P : Finset V → Prop,
      bernProb p' {ω | P (H.cluster ω U)} = y * bernProb p {ω | P (G.cluster ω U)} +
        (1 - y) * bernProb p {ω | P (G.cluster ω (U ∪ {a, c}))} := fun ha P => by
    rw [hp', hH, G.bernProb_union_pair p a c (1 - y) ha P, sub_sub_cancel]
  have hU₁ : ({a} : Finset V) ∪ {a, c} = {a, c} := by ext; simp
  have hU₂ : ({a, c} : Finset V) ∪ {a, c} = {a, c} := union_self _
  have hc : ∀ ω, c ∈ G.cluster ω {a, c} := fun ω => G.subset_cluster ω _ (by simp)
  -- the probabilities in the new network
  have hq := key (mem_singleton_self a) fun K => b ∈ K
  have hr := key (mem_singleton_self a) fun K => c ∈ K
  have hs := key (mem_singleton_self a) fun K => b ∈ K ∧ c ∈ K
  have hT := key (mem_insert_self a {c}) fun K => b ∈ K
  simp only [hU₁, hU₂, hc, and_true, Set.ofPred_true, bernProb_univ, mul_one] at hq hr hs hT
  have hT₀ := G.bernProb_mem_cluster_pair p a b c
  have hT₁ := H.bernProb_mem_cluster_pair p' a b c
  have hv := G.bernCov_conn_eq_cluster p a b c
  have hv' := H.bernCov_conn_eq_cluster p' a b c
  have hrle : bernProb p {ω | c ∈ G.cluster ω {a}} ≤ 1 := bernProb_le_one hp _
  have hq0 : 0 ≤ bernProb p' {ω | b ∈ H.cluster ω {a}} := bernProb_nonneg hb' _
  have hq1 : bernProb p' {ω | b ∈ H.cluster ω {a}} ≤ 1 := bernProb_le_one hb' _
  have hexp := H.sum_contactRate_mul_exp_le hHG hb' hb₁ hab
  have hcompl : bernProb p' {ω | ¬H.conn ω a b} = 1 - bernProb p' {ω | b ∈ H.cluster ω {a}} := by
    rw [← bernProb_compl]
    exact congrArg _ (Set.ext fun ω => not_congr mem_cluster_singleton.symm)
  have hqG : bernProb p {ω | G.conn ω a b} = bernProb p {ω | b ∈ G.cluster ω {a}} :=
    congrArg _ (Set.ext fun ω => mem_cluster_singleton.symm)
  have hqH : bernProb p' {ω | H.conn ω a b} = bernProb p' {ω | b ∈ H.cluster ω {a}} :=
    congrArg _ (Set.ext fun ω => mem_cluster_singleton.symm)
  -- the contact rate of `c` is at least one
  have hcontact : 1 ≤ H.contactRate p' a c := by
    have h := single_le_sum (s := {e | a ∈ H.members e ∧ c ∈ H.members e})
      (f := fun e => -log (1 - p' e)) (fun e _ => neg_nonneg.2
        (log_nonpos (sub_pos.2 (hb₁ e)).le (sub_le_self 1 (hb' e).1)))
      (a := Sum.inr ()) (by simp [hH])
    refine le_trans ?_ h
    simp [hp', hy]
  rw [hcompl, hqH] at hexp
  rw [hqG]
  set δ := bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}
  set δ' := bernProb p' {ω | H.conn ω b c ∧ ¬H.conn ω a b}
  set v := bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1)
  set v' := bernCov p' ({ω | H.conn ω a b}.indicator 1) ({ω | H.conn ω a c}.indicator 1)
  set q := bernProb p {ω | b ∈ G.cluster ω {a}}
  set q' := bernProb p' {ω | b ∈ H.cluster ω {a}}
  set r := bernProb p {ω | c ∈ G.cluster ω {a}}
  set r' := bernProb p' {ω | c ∈ H.cluster ω {a}}
  have hδ' : δ' = y * δ := by linear_combination hT - hT₁ - hq + y * hT₀
  have hq' : q' ≤ q + δ := by
    have := mul_nonneg hy0.le hδ.le
    linarith
  have hv'v : y * v ≤ v' := by
    have h1 : v' = y * v + (1 - y) * y * δ * (1 - r) := by
      rw [hv', hv, hs, hr, hq, hT₀]
      ring
    have h2 : 0 ≤ (1 - y) * y * δ * (1 - r) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hy1.le) hy0.le) hδ.le) (sub_nonneg.2 hrle)
    linarith
  have hδ'0 : 0 < δ' := hδ' ▸ mul_pos hy0 hδ
  -- keep only the term of `c`
  have hterm : δ' * exp ((v' / δ' - q') / 2) ≤ negMulLog (1 - q') := by
    refine le_trans ?_ hexp
    refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (H.contactRate_nonneg hb' hb₁ a i)
      (mul_nonneg (bernProb_nonneg hb' _) (exp_pos _).le)) (mem_univ c))
    exact le_mul_of_one_le_left (mul_nonneg hδ'0.le (exp_pos _).le) hcontact
  have hψ := negMulLog_one_sub_le_mul_exp hq0 hq1
  have h1 : δ' * exp (v' / δ' / 2) ≤ q' := by
    refine le_of_mul_le_mul_right ?_ (exp_pos (-q' / 2))
    refine le_trans (le_of_eq ?_) (hterm.trans hψ)
    rw [mul_assoc, ← exp_add]
    ring_nf
  have h2 : v / (2 * δ) ≤ v' / δ' / 2 := by
    rw [hδ', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hv'v (mul_nonneg zero_le_two hδ.le)
    linarith
  have h3 : y * δ * exp (v / (2 * δ)) ≤ q + δ :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 h2) (mul_pos hy0 hδ).le).trans
      (le_of_eq_of_le (by rw [hδ']) (h1.trans hq'))
  have hye : exp 1 * y = 1 := by rw [hy, ← exp_add, add_neg_cancel, exp_zero]
  calc δ * exp (v / (2 * δ)) = exp 1 * (y * δ * exp (v / (2 * δ))) := by
        rw [mul_assoc, ← mul_assoc (exp 1), hye, one_mul]
    _ ≤ exp 1 * (q + δ) := mul_le_mul_of_nonneg_left h3 (exp_pos 1).le

omit [Fintype V] [DecidableEq V] in
/-- **The entropy bound with the constant two.** In a finite bond network let `v` be the covariance
of `a ∼ b` and `a ∼ c`, `δ = P(b ∼ c, a ≁ b)` and `q = P(a ∼ b)`. Then
`v ≤ 2 δ log (e (q + δ) / δ)`. For `δ = 0` this says `v ≤ 0`. -/
theorem bernCov_conn_le_two_mul_log [Finite V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      2 * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        log (exp 1 * (bernProb p {ω | G.conn ω a b} +
          bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) /
            bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  rcases (bernProb_nonneg hp {ω | G.conn ω b c ∧ ¬G.conn ω a b}).eq_or_lt with h0 | hδ
  · have h := G.bernCov_conn_le_four_negMulLog hp hG a b c
    rw [← h0] at h ⊢
    simpa using h
  -- the biases `t * p` with `t < 1`, and the limit `t → 1`
  have hcont : ∀ A : Set (E → Bool), Continuous fun t : ℝ => bernProb (fun e => t * p e) A :=
    fun A => (continuous_bernProb A).comp (by fun_prop)
  have hone : (fun e => 1 * p e) = p := funext fun e => one_mul _
  have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        exp (bernCov (fun e => t * p e) ({ω | G.conn ω a b}.indicator 1)
          ({ω | G.conn ω a c}.indicator 1) /
          (2 * bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b})) ≤
      exp 1 * (bernProb (fun e => t * p e) {ω | G.conn ω a b} +
        bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
    have h1 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
        0 < bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b} :=
      ((hcont _).tendsto' 1 _ (by rw [hone])).mono_left nhdsWithin_le_nhds |>.eventually_const_lt hδ
    filter_upwards [h1, Ioo_mem_nhdsLT zero_lt_one] with t ht h01
    have hle : ∀ e, t * p e ≤ t := fun e => mul_le_of_le_one_right h01.1.le (hp e).2
    exact G.mul_exp_le_of_lt_one hG
      (fun e => ⟨mul_nonneg h01.1.le (hp e).1, (hle e).trans h01.2.le⟩)
      (fun e => (hle e).trans_lt h01.2) a b c ht
  have hcov : Continuous fun t : ℝ => bernCov (fun e => t * p e)
      ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) := by
    simp only [bernCov_indicator_one]
    exact (hcont _).sub ((hcont _).mul (hcont _))
  have hlim : ContinuousAt (fun t : ℝ =>
      bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        exp (bernCov (fun e => t * p e) ({ω | G.conn ω a b}.indicator 1)
          ({ω | G.conn ω a c}.indicator 1) /
          (2 * bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b}))) 1 := by
    refine (hcont _).continuousAt.mul (continuous_exp.continuousAt.comp
      (hcov.continuousAt.div (continuous_const.mul (hcont _)).continuousAt ?_))
    rw [hone]
    exact (mul_pos two_pos hδ).ne'
  have hlim' : Continuous fun t : ℝ => exp 1 * (bernProb (fun e => t * p e) {ω | G.conn ω a b} +
      bernProb (fun e => t * p e) {ω | G.conn ω b c ∧ ¬G.conn ω a b}) :=
    continuous_const.mul ((hcont _).add (hcont _))
  have h := le_of_tendsto_of_tendsto (hlim.tendsto.mono_left nhdsWithin_le_nhds)
    ((hlim'.tendsto 1).mono_left nhdsWithin_le_nhds) hev
  rw [hone] at h
  rw [mul_comm, ← le_div_iff₀ hδ] at h
  have h' := (le_log_iff_exp_le ((exp_pos _).trans_le h)).2 h
  rwa [div_le_iff₀' (mul_pos two_pos hδ)] at h'

end Network

/-! ### The closed law space -/

/-- `P(i ∼ j)` and the mass of `alone i` add up to at most one. -/
private theorem connProb_add_alone_le_one {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    connProb μ i j + μ (alone i) ≤ 1 := by
  have h0 : ∀ σ, 0 ≤ μ σ := nonneg_of_mem_bondClosure hμ
  have h1 := (sum_setoid_fin_three_of_ne μ hij hik hjk).symm.trans
    (sum_eq_one_of_mem_bondClosure hμ)
  rw [connProb_fin_three μ hij hik hjk]
  linarith [h0 ⊥, h0 (alone j)]

/-- **The entropy bound with the constant two** on the closed law space: let `v` be the root
covariance at the root `i`, `δ` the mass of `alone i`, and `q = P(i ∼ j)`. Then
`v ≤ 2 δ log (e (q + δ) / δ)`. For `δ = 0` this says `v ≤ 0`. -/
theorem rootCov_le_two_mul_log {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov μ i j k ≤
      2 * μ (alone i) * log (exp 1 * (connProb μ i j + μ (alone i)) / μ (alone i)) := by
  have hc0 : 0 ≤ connProb μ i j := lawProb_nonneg (fun σ => nonneg_of_mem_bondClosure hμ σ) _
  rcases (nonneg_of_mem_bondClosure hμ (alone i)).eq_or_lt with h0 | hδ
  · have h := rootCov_le_four_negMulLog hμ hij hik hjk
    rw [← h0] at h ⊢
    simpa using h
  have hα : Continuous fun ν : Setoid (Fin 3) → ℝ => ν (alone i) := continuous_apply _
  refine ContinuousWithinAt.closure_le (s := bondLaws (Fin 3)) (g := fun ν => 2 * ν (alone i) *
    log (exp 1 * (connProb ν i j + ν (alone i)) / ν (alone i))) hμ
    (continuous_rootCov i j k).continuousWithinAt ?_ ?_
  · refine ContinuousAt.continuousWithinAt ((continuous_const.mul hα).continuousAt.mul
      (ContinuousAt.log ?_ ?_))
    · exact (continuous_const.mul ((continuous_connProb i j).add hα)).continuousAt.div
        hα.continuousAt hδ.ne'
    · positivity
  · rintro ν ⟨n, m, G, p, hG, hp, rfl⟩
    classical
    rw [rootCov_termLaw G _ p hij hik hjk, termLaw_alone G _ p hij hik hjk, connProb_termLaw]
    exact G.bernCov_conn_le_two_mul_log hG hp _ _ _

/-- The entropy bound `v ≤ 2 δ log (1 / δ) + 2 δ` on the closed law space. -/
theorem rootCov_le_two_negMulLog_add {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov μ i j k ≤ 2 * negMulLog (μ (alone i)) + 2 * μ (alone i) := by
  have hc0 : 0 ≤ connProb μ i j := lawProb_nonneg (fun σ => nonneg_of_mem_bondClosure hμ σ) _
  refine (rootCov_le_two_mul_log hμ hij hik hjk).trans ?_
  rcases (nonneg_of_mem_bondClosure hμ (alone i)).eq_or_lt with h0 | hδ
  · rw [← h0]
    simp
  have hs : 0 < connProb μ i j + μ (alone i) := by positivity
  have hlog : log (connProb μ i j + μ (alone i)) ≤ 0 :=
    log_nonpos hs.le (connProb_add_alone_le_one hμ hij hik hjk)
  rw [log_div (mul_pos (exp_pos 1) hs).ne' hδ.ne', log_mul (exp_pos 1).ne' hs.ne', log_exp,
    negMulLog]
  have := mul_nonneg hδ.le (neg_nonneg.2 hlog)
  linarith

/-- **`Λ ≤ 2`**: the entropy constant of bond percolation is at most two. -/
theorem entropySlope_le_two : entropySlope ≤ 2 := by
  have hlim : Tendsto (fun δ : ℝ => 2 + 2 / log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 + 0)) := by
    refine tendsto_const_nhds.add (Tendsto.const_div_atTop ?_ 2)
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto tendsto_entropyEnvelope hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  have hL : 0 < log (1 / δ) := log_pos (one_lt_one_div hδ.1 hδ.2)
  rw [div_le_iff₀ (mul_pos hδ.1 hL)]
  have e : (2 + 2 / log (1 / δ)) * (δ * log (1 / δ)) = 2 * negMulLog δ + 2 * δ := by
    have := hL.ne'
    have hn : negMulLog δ = δ * log (1 / δ) := by rw [negMulLog, one_div, log_inv]; ring
    rw [hn]
    field_simp
  rw [e, entropyEnvelope_def]
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨μ, ⟨hμ, rfl⟩, rfl⟩
    exact rootCov_le_two_negMulLog_add hμ (by decide) (by decide) (by decide)
  · have := negMulLog_nonneg hδ.1.le hδ.2.le
    linarith [hδ.1]

end Percolation
