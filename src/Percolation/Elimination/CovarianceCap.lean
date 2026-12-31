/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Tactic.LinearCombination
public import Percolation.Elimination.Transfer

/-!
# The covariance cap for two connection events

Outline: `GUIDE.md` §5.3.

Let the hyperedges of a finite network be open independently with probabilities `p`, and let `a`,
`b`, `c`, `d` be four vertices, not necessarily distinct. The covariance of the events `a ∼ b` and
`c ∼ d` is at most

`P(a ∼ b, c ∼ d, a ∼ c) * P(a ≁ b, c ≁ d)`.

Equivalently, the two events are negatively correlated given that the four vertices do not all lie
in one open cluster.

The proof uses conditional association of the cluster of `a` (`Network.rootedWeight_mul_le`) three
times: given `a ≁ {c, d}`, given `a ≁ d` and given `a ≁ c`.

* `Network.rootedWeight_mul_neg_response_conn`: given `a ≁ {c, d}` and `C_a`, the conditional
  probability of `c ∼ d` is its probability in the fresh exterior of `C_a`, which is an antitone
  function of `C_a`.
* `Network.covariance_cap`: the bound above. The four connections of `a` to `b`, `c`, `d` and of `c`
  to `d` have ten possible patterns, and the bound is an inequality for their probabilities.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-- One step of the cap algebra: the mixed product `x * y` is bounded by `v * l₁`. -/
private theorem mul_le_mul_of_cap_pair {x u₁ l₁ l₀ v y : ℝ} (hx : 0 ≤ x) (hu₁ : 0 ≤ u₁) (hv : 0 ≤ v)
    (hl₁ : 0 ≤ l₁) (h1 : x * l₀ ≤ u₁ * l₁) (h2 : (x + u₁) * y ≤ v * (l₁ + l₀)) :
    x * y ≤ v * l₁ := by
  rcases (add_nonneg hx hu₁).eq_or_lt with hs | hs
  · have hx0 : x = 0 := by linarith
    rw [hx0, zero_mul]
    exact mul_nonneg hv hl₁
  · refine le_of_mul_le_mul_left ?_ hs
    linear_combination x * h2 + v * h1

/-- **The algebra of the covariance cap.** The ten variables are the probabilities of the patterns
of `a ∼ b`, `a ∼ c`, `a ∼ d` and `c ∼ d`. In `t` and `r` the vertices `a`, `c`, `d` are joined, in
`x`, `u₁`, `l₁`, `l₀` the vertex `a` is joined to neither `c` nor `d`, in `uc` and `yc` it is joined
to `c` only, and in `ud` and `yd` to `d` only. The patterns `t`, `x`, `u₁`, `uc`, `ud` have
`a ∼ b`, and the patterns `t`, `x`, `l₁`, `r` have `c ∼ d`. The hypotheses `h1`, `h2`, `h3` are the
three instances of conditional association. -/
private theorem cap_algebra {x u₁ uc ud l₁ l₀ yc yd r t : ℝ} (hx : 0 ≤ x) (hu₁ : 0 ≤ u₁)
    (huc : 0 ≤ uc) (hud : 0 ≤ ud) (hl₁ : 0 ≤ l₁) (hr : 0 ≤ r) (h1 : x * l₀ ≤ u₁ * l₁)
    (h2 : (x + u₁) * yc ≤ uc * (l₁ + l₀)) (h3 : (x + u₁) * yd ≤ ud * (l₁ + l₀))
    (hone : t + x + (u₁ + uc + ud) + (l₁ + r) + (l₀ + yc + yd) = 1) :
    t + x ≤ t * (l₀ + yc + yd) + (t + x + (u₁ + uc + ud)) * (t + x + (l₁ + r)) := by
  have hyc : x * yc ≤ uc * l₁ := mul_le_mul_of_cap_pair hx hu₁ huc hl₁ h1 h2
  have hyd : x * yd ≤ ud * l₁ := mul_le_mul_of_cap_pair hx hu₁ hud hl₁ h1 h3
  have hU : (u₁ + uc + ud) * l₁ ≤ (u₁ + uc + ud) * (l₁ + r) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (add_nonneg (add_nonneg hu₁ huc) hud)
  have hxZ : x * (l₀ + yc + yd) ≤ (u₁ + uc + ud) * (l₁ + r) := by
    linear_combination h1 + hyc + hyd + hU
  linear_combination hxZ - (t + x) * hone

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

open Classical in
/-- **The fresh exterior of the cluster of `a`.** On the event that `a` is joined neither to `c` nor
to `d`, the indicator of `c ∼ d` may be replaced by the probability of `c ∼ d` after the hyperedges
at `C_a` have been deleted. The identity is stated with a minus sign because the negative of this
probability is a monotone function of `C_a`. -/
theorem rootedWeight_mul_neg_response_conn (p : E → ℝ) (a c d : V) (φ : Finset V → ℝ) :
    G.rootedWeight p {a} {c, d}
        (fun S => φ S * -G.response p {c} (fun S => if d ∈ S then 1 else 0) S) =
      -bernExp p fun ω => if ¬G.conn ω a c ∧ ¬G.conn ω a d then
        φ (G.cluster ω {a}) * (if G.conn ω c d then 1 else 0) else 0 := by
  have h := G.bernExp_two_clusters_response p {c} {a} (fun S => if d ∈ S then 0 else φ S)
    fun S => if d ∈ S then 1 else 0
  calc G.rootedWeight p {a} {c, d}
        (fun S => φ S * -G.response p {c} (fun S => if d ∈ S then 1 else 0) S)
      = -G.rootedWeight p {a} {c, d}
          (fun S => φ S * G.response p {c} (fun S => if d ∈ S then 1 else 0) S) := by
        simp only [rootedWeight_apply, ← bernExp_neg, mul_neg, neg_ite, neg_zero]
    _ = _ := by
        -- both sides vanish unless `a ≁ c` and `a ≁ d`
        simp only [disjoint_singleton_left, mem_cluster, mem_singleton, exists_eq_left, ite_mul,
          zero_mul, ite_not] at h
        simp only [rootedWeight_apply, disjoint_singleton_cluster_pair_iff, ite_and, ite_not, h]

/-! ### Two connections given a separation -/

omit [DecidableEq V] [Fintype V] in
/-- Given `a ≁ d`, the events `a ∼ b` and `a ∼ c` are positively correlated. -/
theorem bernProb_conn_mul_le [Finite V] {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | ¬G.conn ω a d ∧ G.conn ω a b} *
        bernProb p {ω | ¬G.conn ω a d ∧ G.conn ω a c} ≤
      bernProb p {ω | ¬G.conn ω a d} *
        bernProb p {ω | ¬G.conn ω a d ∧ G.conn ω a b ∧ G.conn ω a c} := by
  classical
  have := Fintype.ofFinite V
  have hd : ∀ ω, Disjoint {a} (G.cluster ω {d}) ↔ ¬G.conn ω a d := fun ω => by
    simpa only [pair_eq_singleton, and_self] using
      G.disjoint_singleton_cluster_pair_iff (ω := ω) (a := a) (c := d) (d := d)
  have h := G.rootedWeight_mul_le hp {a} {d} (monotone_ite_mem b) (monotone_ite_mem c)
  simpa only [avoidProb_apply, rootedWeight_apply, hd, mem_cluster, mem_singleton, exists_eq_left,
    ite_mul, one_mul, zero_mul, ← ite_and, bernExp_ite_one] using h

omit [DecidableEq V] [Fintype V] in
/-- Given that `a` is joined neither to `c` nor to `d`, the events `a ∼ b` and `c ∼ d` are
negatively correlated. -/
theorem bernProb_conn_conn_le [Finite V] {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | ¬G.conn ω a c ∧ ¬G.conn ω a d} *
        bernProb p {ω | (¬G.conn ω a c ∧ ¬G.conn ω a d) ∧ G.conn ω a b ∧ G.conn ω c d} ≤
      bernProb p {ω | (¬G.conn ω a c ∧ ¬G.conn ω a d) ∧ G.conn ω a b} *
        bernProb p {ω | (¬G.conn ω a c ∧ ¬G.conn ω a d) ∧ G.conn ω c d} := by
  classical
  have := Fintype.ofFinite V
  have h := G.rootedWeight_mul_le hp {a} {c, d} (monotone_ite_mem b)
    (g := fun S => -G.response p {c} (fun S => if d ∈ S then 1 else 0) S)
    fun _ _ hS => neg_le_neg (G.response_antitone hp {c} (monotone_ite_mem d) hS)
  have h1 := G.rootedWeight_mul_neg_response_conn p a c d fun _ => 1
  simp only [one_mul] at h1
  rw [G.rootedWeight_mul_neg_response_conn, h1, mul_neg, mul_neg, neg_le_neg_iff] at h
  simpa only [avoidProb_apply, rootedWeight_apply, disjoint_singleton_cluster_pair_iff,
    mem_cluster, mem_singleton, exists_eq_left, ite_mul, one_mul, zero_mul, ← ite_and,
    bernExp_ite_one] using h

/-! ### The cap -/

omit [DecidableEq V] [Fintype V] in
/-- **Covariance cap.** The covariance of the events `a ∼ b` and `c ∼ d` is at most the probability
that `a`, `b`, `c`, `d` all lie in one cluster times the probability that neither event occurs. This
holds on every finite hyperedge network, for all bias vectors in `[0, 1]^E` and all four
vertices. -/
theorem covariance_cap [Finite V] {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      bernProb p {ω | G.conn ω a b ∧ G.conn ω c d ∧ G.conn ω a c} *
        bernProb p {ω | ¬G.conn ω a b ∧ ¬G.conn ω c d} := by
  classical
  -- `X ω` is the pattern of `a ∼ b`, `a ∼ c`, `a ∼ d`, `c ∼ d`, and `m k` is the probability of `k`
  let X : (E → Bool) → Bool × Bool × Bool × Bool := fun ω =>
    (decide (G.conn ω a b), decide (G.conn ω a c), decide (G.conn ω a d), decide (G.conn ω c d))
  let m : Bool × Bool × Bool × Bool → ℝ := fun k => bernProb p {ω | X ω = k}
  have hm0 : ∀ k, 0 ≤ m k := fun _ => bernProb_nonneg hp _
  -- transitivity excludes three kinds of patterns
  have hnull : ∀ {α κ δ γ}, (∀ ω, (G.conn ω a c ↔ κ = true) → (G.conn ω a d ↔ δ = true) →
      (G.conn ω c d ↔ γ = true) → False) → m (α, κ, δ, γ) = 0 := fun {α κ δ γ} h => by
    have hempty : {ω | X ω = (α, κ, δ, γ)} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
      simp only [X, Set.mem_ofPred_eq, Prod.mk.injEq] at hω
      obtain ⟨-, rfl, rfl, rfl⟩ := hω
      exact h ω decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm
    rw [show m _ = _ from congrArg (bernProb p) hempty, bernProb_empty]
  have n1 : ∀ α, m (α, true, true, false) = 0 := fun _ => hnull fun ω hac had hcd =>
    Bool.false_ne_true (hcd.1 ((G.conn ω).trans' ((G.conn ω).symm' (hac.2 rfl)) (had.2 rfl)))
  have n2 : ∀ α, m (α, true, false, true) = 0 := fun _ => hnull fun ω hac had hcd =>
    Bool.false_ne_true (had.1 ((G.conn ω).trans' (hac.2 rfl) (hcd.2 rfl)))
  have n3 : ∀ α, m (α, false, true, true) = 0 := fun _ => hnull fun ω hac had hcd =>
    Bool.false_ne_true (hac.1 ((G.conn ω).trans' (had.2 rfl) ((G.conn ω).symm' (hcd.2 rfl))))
  -- the probability of an event that is decided by the pattern is a sum of values of `m`
  let P : (Bool → Bool → Bool → Bool → Bool) → ℝ := fun g => bernProb p {ω |
    g (decide (G.conn ω a b)) (decide (G.conn ω a c)) (decide (G.conn ω a d))
      (decide (G.conn ω c d)) = true}
  have hP : ∀ g, P g = ∑ α, ∑ κ, ∑ δ, ∑ γ, bif g α κ δ γ then m (α, κ, δ, γ) else 0 := fun g => by
    have h : P g = ∑ k, (if g k.1 k.2.1 k.2.2.1 k.2.2.2 then 1 else 0) * m k := by
      simp only [m, P, ← bernExp_ite_one, ← bernExp_const_mul]
      rw [← bernExp_finset_sum]
      exact bernExp_congr p fun ω => by simp [X]
    simpa only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Bool.cond_eq_ite] using h
  have hone : P (fun _ _ _ _ => true) = 1 := by simp [P]
  -- the three instances of conditional association
  obtain ⟨i1, i2, i3⟩ :
      P (fun _ κ δ _ => !κ && !δ) * P (fun α κ δ γ => (!κ && !δ) && (α && γ)) ≤
          P (fun α κ δ _ => (!κ && !δ) && α) * P (fun _ κ δ γ => (!κ && !δ) && γ) ∧
        P (fun α _ δ _ => !δ && α) * P (fun _ κ δ _ => !δ && κ) ≤
          P (fun _ _ δ _ => !δ) * P (fun α κ δ _ => !δ && (α && κ)) ∧
        P (fun α κ _ _ => !κ && α) * P (fun _ κ δ _ => !κ && δ) ≤
          P (fun _ κ _ _ => !κ) * P (fun α κ δ _ => !κ && (α && δ)) := by
    simpa only [P, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] using
      ⟨G.bernProb_conn_conn_le hp a b c d, G.bernProb_conn_mul_le hp a b c d,
        G.bernProb_conn_mul_le hp a b d c⟩
  suffices h : P (fun α _ _ γ => α && γ) - P (fun α _ _ _ => α) * P (fun _ _ _ γ => γ) ≤
      P (fun α κ _ γ => α && (γ && κ)) * P (fun α _ _ γ => !α && !γ) by
    rw [bernCov, ← bernProb_def, ← bernProb_def]
    refine (congrArg (· - _) (bernExp_indicator_mul_indicator p _ _)).trans_le ?_
    simpa only [P, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Set.ofPred_and] using h
  simp only [hP, Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.cond_true, Bool.cond_false, n1, n2, n3, add_zero, zero_add] at hone i1 i2 i3 ⊢
  have key := cap_algebra (x := m (true, false, false, true)) (u₁ := m (true, false, false, false))
    (uc := m (true, true, false, false)) (ud := m (true, false, true, false))
    (l₁ := m (false, false, false, true)) (l₀ := m (false, false, false, false))
    (yc := m (false, true, false, false)) (yd := m (false, false, true, false))
    (r := m (false, true, true, true)) (t := m (true, true, true, true)) (hm0 _) (hm0 _) (hm0 _)
    (hm0 _) (hm0 _) (hm0 _) (by linear_combination i1) (by linear_combination i2)
    (by linear_combination i3) (by linear_combination hone)
  linear_combination key

end Network

end Percolation
