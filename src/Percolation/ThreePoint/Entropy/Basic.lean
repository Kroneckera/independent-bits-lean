/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import Percolation.Network.Executable
public import Percolation.ThreePoint.Entropy.RootSet

/-!
# Entropy bounds for the root covariance

Outline: `GUIDE.md` §7.6. Source: the entropy bound for three-terminal laws of bond percolation,
§§2–4.

Let `a`, `b`, `c` be vertices of a finite bond network. Write `q = P(a ∼ b)`, `v` for the covariance
of the events `a ∼ b` and `a ∼ c`, `δ = P(b ∼ c, a ≁ b)`, and `t` for the probability that `b ∼ c`
after all edges at `a` have been deleted.

* `Network.bernCov_conn_le_entropy`: `v ≤ δ (q + c₁ log (t / δ) + c₂ log (1 - q))` for `c₂ > 2` and
  `c₁ ≥ c₂ + 1 / (c₂ - 2)`. With `log 0 = 0` the bound holds also for `δ = 0`, where it says
  `v ≤ 0`.
* `Network.bernCov_conn_le_four_mul_log`: the case `c₂ = 3`, `c₁ = 4`, as `0 ≤ v ≤ 4 δ log (t / δ)`
  (the network part of the headline `EntropyBound`), and `Network.bernCov_conn_le_four_negMulLog`,
  in the form `v ≤ 4 δ log (1 / δ)`.
* `rootCov_nonneg`, `rootCov_le_four_negMulLog`: `0 ≤ v ≤ 4 δ log (1 / δ)` on the closed law space
  `bondClosure (Fin 3)`, for every choice of the root among the three terminals.
* `hyperedge_bernProb_eq_zero_bernCov_eq`: the bound fails for hyperedges; one fair hyperedge on
  three vertices has `δ = 0` and `v = 1 / 4`.

The bound is the nonnegativity of the entropy potential of the root set `U = {b}`
(`Network.rootSetPotential_nonneg`, in `ThreePoint/Entropy/RootSet`).
-/

@[expose] public section

open BernoulliCube Finset Real
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Connection events -/

section ConnEvents

variable {p : E → ℝ} {a b c : V}

omit [DecidableEq V] in
/-- The root `a` is separated from `{b}` with probability `1 - P(a ∼ b)`. -/
private theorem bernProb_not_mem_cluster_singleton :
    bernProb p {ω | a ∉ G.cluster ω {b}} = 1 - bernProb p {ω | G.conn ω a b} := by
  rw [← bernProb_compl]
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_cluster_singleton_comm]

omit [DecidableEq V] in
/-- The defect of `{b}` is the event `b ∼ c`, `a ≁ b`. -/
private theorem bernProb_defect_eq_conn :
    bernProb p {ω | a ∉ G.cluster ω {b} ∧ c ∈ G.cluster ω {b}} =
      bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_cluster_singleton_comm]
  rw [(G.conn ω).comm' (x := c) (y := b)]
  exact and_comm

/-- The probability of `c ∼ b` after the edges at `a` are deleted, in the connection form. -/
private theorem bernProb_deleted_eq_conn :
    bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) {b}} =
      bernProb p {ω | G.conn (G.avoid {a} ω) b c} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_cluster_singleton_comm]
  exact (G.conn (G.avoid {a} ω)).comm'

/-- `P(b ∼ {a, c}) = P(a ∼ b) + P(b ∼ c, a ≁ b)`. -/
theorem bernProb_mem_cluster_pair (p : E → ℝ) (a b c : V) :
    bernProb p {ω | b ∈ G.cluster ω {a, c}} =
      bernProb p {ω | b ∈ G.cluster ω {a}} + bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
  have hd : Disjoint {ω | b ∈ G.cluster ω {a}} {ω | G.conn ω b c ∧ ¬G.conn ω a b} :=
    Set.disjoint_left.2 fun ω h1 h2 => h2.2 (mem_cluster_singleton.1 h1)
  rw [← bernProb_union_disjoint p hd]
  congr 1
  ext ω
  have h : G.conn ω c b ↔ G.conn ω b c := (G.conn ω).comm'
  simp only [Set.mem_ofPred_eq, Set.mem_union, insert_eq, mem_cluster_union, mem_cluster_singleton,
    h]
  tauto

end ConnEvents

/-! ### The entropy bounds for networks -/

section Bounds

variable {p : E → ℝ} (hp : IsBias p)
include hp

omit hp in
/-- The covariance in terms of the potential of the root set `{b}`: it is
`q δ + (σ - (1 - u) y)` with the numbers of `Network.rootSetPotential`. -/
theorem bernCov_conn_eq (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} +
        (bernProb p {ω | a ∈ G.cluster ω {b} ∧ c ∈ G.cluster ω {b}} -
          (1 - bernProb p {ω | a ∉ G.cluster ω {b}}) *
            bernProb p {ω | c ∈ G.cluster ω (insert a {b})}) := by
  have hInter : {ω | G.conn ω a b} ∩ {ω | G.conn ω a c} =
      {ω | a ∈ G.cluster ω {b} ∧ c ∈ G.cluster ω {b}} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cluster_singleton_comm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (G.conn ω).trans' ((G.conn ω).symm' h2) h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (G.conn ω).trans' h1 ((G.conn ω).symm' h2)⟩
  have hδ : {ω | G.conn ω c b ∧ ¬G.conn ω a c} = {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
    ext ω
    have hcb : G.conn ω c b ↔ G.conn ω b c := (G.conn ω).comm'
    simp only [Set.mem_ofPred_eq, hcb]
    exact and_congr_right fun h =>
      not_congr ⟨fun h' => (G.conn ω).trans' h' (hcb.2 h), fun h' => (G.conn ω).trans' h' h⟩
  have hc : bernProb p {ω | c ∈ G.cluster ω (insert a {b})} =
      bernProb p {ω | G.conn ω a c} + bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
    rw [← hδ, G.bernProb_mem_cluster_pair p a c b]
    simp only [mem_cluster_singleton]
  rw [bernCov_indicator_one, hInter, hc, G.bernProb_not_mem_cluster_singleton]
  ring

omit [Fintype V] in
/-- **Entropy bound with the deleted root.** In a bond network, the covariance of `a ∼ b` and
`a ∼ c` is at most `δ (q + c₁ log (t / δ) + c₂ log (1 - q))` for `c₂ > 2` and
`c₁ ≥ c₂ + 1 / (c₂ - 2)`, where `q = P(a ∼ b)`, `δ = P(b ∼ c, a ≁ b)`, and `t` is the probability of
`b ∼ c` after the edges at `a` have been deleted. For `δ = 0` the bound says that the covariance is
at most `0`. -/
theorem bernCov_conn_le_entropy [Finite V] (hG : G.IsBond) (a b c : V) {c₁ c₂ : ℝ} (hc₂ : 2 < c₂)
    (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
        (bernProb p {ω | G.conn ω a b} +
          c₁ * log (bernProb p {ω | G.conn (G.avoid {a} ω) b c} /
            bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) +
          c₂ * log (1 - bernProb p {ω | G.conn ω a b})) := by
  have := Fintype.ofFinite V
  by_cases hab : a = b
  · subst hab
    have hu : {ω | G.conn ω a a} = (Set.univ : Set (E → Bool)) :=
      Set.eq_univ_of_forall fun ω => (G.conn ω).refl' a
    have hv : bernCov p ({ω | G.conn ω a a}.indicator 1) ({ω | G.conn ω a c}.indicator 1) = 0 := by
      rw [hu, Set.indicator_univ]
      exact bernCov_const_left p 1 _
    have hset : {ω | G.conn ω a c ∧ ¬G.conn ω a a} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun _ => (G.conn ω).refl' a
    rw [hv, hset, bernProb_empty, zero_mul]
  · have ha : a ∉ ({b} : Finset V) := by simpa using hab
    have hpot := G.rootSetPotential_nonneg hp hG hc₂ hc₁ (a := a) (c := c) ha
    rw [rootSetPotential_def, entropyPotential_def, G.bernProb_not_mem_cluster_singleton,
      G.bernProb_defect_eq_conn, G.bernProb_deleted_eq_conn] at hpot
    rw [G.bernCov_conn_eq a b c, G.bernProb_not_mem_cluster_singleton]
    linarith

omit [DecidableEq V] [Fintype V] in
/-- **Entropy bound** `v ≤ 4 δ log (1 / δ)` for the covariance `v` of `a ∼ b` and `a ∼ c` in a bond
network, with `δ = P(b ∼ c, a ≁ b)`. -/
theorem bernCov_conn_le_four_negMulLog [Finite V] (hG : G.IsBond) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  have := Fintype.ofFinite V
  have hent := G.bernCov_conn_le_entropy hp hG a b c (c₁ := 4) (c₂ := 3) (by norm_num)
    (by norm_num)
  rcases (bernProb_nonneg hp {ω | G.conn ω b c ∧ ¬G.conn ω a b}).eq_or_lt with h0 | hD
  · rw [← h0, zero_mul] at hent
    rw [← h0, Real.negMulLog_zero, mul_zero]
    exact hent
  · have hcompl : bernProb p {ω | ¬G.conn ω a b} = 1 - bernProb p {ω | G.conn ω a b} :=
      bernProb_compl p {ω | G.conn ω a b}
    have hD1 : bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} ≤
        1 - bernProb p {ω | G.conn ω a b} :=
      (bernProb_mono (A := {ω | G.conn ω b c ∧ ¬G.conn ω a b}) hp fun _ h => h.2).trans hcompl.le
    have hT : bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} ≤
        bernProb p {ω | G.conn (G.avoid {a} ω) b c} := by
      rw [← G.bernProb_deleted_eq_conn, ← G.bernProb_defect_eq_conn]
      exact G.bernProb_defect_le_deleted hp (a := a) (c := c) {b}
    have hTpos := hD.trans_le hT
    have hT1 : bernProb p {ω | G.conn (G.avoid {a} ω) b c} ≤ 1 := bernProb_le_one hp _
    have hlogT : Real.log (bernProb p {ω | G.conn (G.avoid {a} ω) b c} /
        bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) ≤
        -Real.log (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
      rw [Real.log_div hTpos.ne' hD.ne']
      have := Real.log_nonpos hTpos.le hT1
      linarith
    have hq0 := bernProb_nonneg hp {ω | G.conn ω a b}
    have hlog1q : Real.log (1 - bernProb p {ω | G.conn ω a b}) ≤
        -bernProb p {ω | G.conn ω a b} := by
      have := Real.log_le_sub_one_of_pos (x := 1 - bernProb p {ω | G.conn ω a b})
        (by linarith)
      linarith
    have hX : bernProb p {ω | G.conn ω a b} +
        4 * Real.log (bernProb p {ω | G.conn (G.avoid {a} ω) b c} /
          bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) +
        3 * Real.log (1 - bernProb p {ω | G.conn ω a b}) ≤
        -4 * Real.log (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hX hD.le
    unfold Real.negMulLog
    linarith

omit [DecidableEq V] [Fintype V] in
/-- **Harris' inequality** for two connection events. -/
theorem bernCov_conn_nonneg (a b c d : V) :
    0 ≤ bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) := by
  refine bernCov_nonneg hp ?_ ?_
  · exact (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
  · exact (G.isUpperSet_setOf_conn _ _).monotone_indicator_one

omit [Fintype V] in
/-- **Entropy bound with the deleted root** `0 ≤ v ≤ 4 δ log (t / δ)` for the covariance `v` of
`a ∼ b` and `a ∼ c` in a bond network, where `δ = P(b ∼ c, a ≁ b)` and `t` is the probability of
`b ∼ c` after the edges at `a` have been deleted; for `δ = 0` it says `v = 0`. It is the case
`c₂ = 3`, `c₁ = 4` of `bernCov_conn_le_entropy`, since `q + 3 log (1 - q) ≤ 0` when `δ > 0`. -/
theorem bernCov_conn_le_four_mul_log [Finite V] (hG : G.IsBond) (a b c : V) :
    0 ≤ bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ∧
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
        4 * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} *
          Real.log (bernProb p {ω | G.conn (G.avoid {a} ω) b c} /
            bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}) := by
  classical
  refine ⟨G.bernCov_conn_nonneg hp a b a c, ?_⟩
  have hent := G.bernCov_conn_le_entropy hp hG a b c (c₁ := 4) (c₂ := 3) (by norm_num)
    (by norm_num)
  have hcompl : bernProb p {ω | ¬G.conn ω a b} = 1 - bernProb p {ω | G.conn ω a b} :=
    bernProb_compl p {ω | G.conn ω a b}
  have hD1 : bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} ≤
      1 - bernProb p {ω | G.conn ω a b} :=
    (bernProb_mono (A := {ω | G.conn ω b c ∧ ¬G.conn ω a b}) hp fun _ h => h.2).trans hcompl.le
  have hq0 := bernProb_nonneg hp {ω | G.conn ω a b}
  set δ := bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}
  set q := bernProb p {ω | G.conn ω a b}
  set L := Real.log (bernProb p {ω | G.conn (G.avoid {a} ω) b c} / δ)
  rcases (show 0 ≤ δ from bernProb_nonneg hp _).eq_or_lt with h0 | hD
  · rw [← h0] at hent ⊢
    simpa using hent
  · have hlog1q : Real.log (1 - q) ≤ -q := by
      have := Real.log_le_sub_one_of_pos (x := 1 - q) (by linarith)
      linarith
    have h3 : δ * (q + 3 * Real.log (1 - q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
    have hexp : δ * (q + 4 * L + 3 * Real.log (1 - q)) =
        δ * (q + 3 * Real.log (1 - q)) + 4 * δ * L := by ring
    linarith

end Bounds

end Network

/-! ### Limits of laws -/

/-- **Harris' inequality** on the closed law space: the root covariance is nonnegative. -/
theorem rootCov_nonneg {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 0 ≤ rootCov μ i j k := by
  refine bondClosure_subset_of_forall_termLaw_mem (S := {μ | 0 ≤ rootCov μ i j k})
    (isClosed_le continuous_const (continuous_rootCov i j k)) (fun n m G p hG hp => ?_) hμ
  classical
  rw [Set.mem_ofPred_eq, rootCov_termLaw G _ p hij hik hjk]
  exact G.bernCov_conn_nonneg hp _ _ _ _

/-- **Entropy bound on the closed law space**: `v ≤ 4 δ log (1 / δ)`, where `v` is the root
covariance at the root `i` and `δ` the mass of `alone i`. -/
theorem rootCov_le_four_negMulLog {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov μ i j k ≤ 4 * negMulLog (μ (alone i)) := by
  refine bondClosure_subset_of_forall_termLaw_mem
    (S := {μ | rootCov μ i j k ≤ 4 * negMulLog (μ (alone i))})
    (isClosed_le (continuous_rootCov i j k)
      (continuous_const.mul (continuous_negMulLog.comp (continuous_apply _))))
    (fun n m G p hG hp => ?_) hμ
  classical
  rw [Set.mem_ofPred_eq, rootCov_termLaw G _ p hij hik hjk, termLaw_alone G _ p hij hik hjk]
  exact G.bernCov_conn_le_four_negMulLog hp hG _ _ _

/-! ### The entropy bound fails for hyperedges -/

/-- **The entropy bound fails for hyperedges**: one fair hyperedge that contains the vertices
`0, 1, 2` has `δ = P(1 ∼ 2, 0 ≁ 1) = 0`, while the covariance of `0 ∼ 1` and `0 ∼ 2` is `1 / 4`.
For bond networks `δ = 0` forces the covariance to vanish (`Network.bernCov_conn_le_four_mul_log`).
-/
theorem hyperedge_bernProb_eq_zero_bernCov_eq :
    let G : Network (Fin 3) Unit := ⟨fun _ => univ⟩
    bernProb (fun _ => (1 / 2 : ℝ)) {ω | G.conn ω 1 2 ∧ ¬G.conn ω 0 1} = 0 ∧
      bernCov (fun _ => (1 / 2 : ℝ)) ({ω | G.conn ω 0 1}.indicator 1)
        ({ω | G.conn ω 0 2}.indicator 1) = 1 / 4 := by
  intro G
  refine ⟨?_, ?_⟩
  · rw [bernProb_half]
    have h : #{x : Unit → Bool | x ∈ {ω | G.conn ω 1 2 ∧ ¬G.conn ω 0 1}} = 0 := by decide
    rw [h]
    norm_num
  · rw [bernCov_indicator_one]
    change bernProb _ {ω | G.conn ω 0 1 ∧ G.conn ω 0 2} -
      bernProb _ {ω | G.conn ω 0 1} * bernProb _ {ω | G.conn ω 0 2} = _
    rw [bernProb_half, bernProb_half, bernProb_half]
    have h₁ : #{x : Unit → Bool | x ∈ {ω | G.conn ω 0 1 ∧ G.conn ω 0 2}} = 1 := by decide
    have h₂ : #{x : Unit → Bool | x ∈ {ω | G.conn ω 0 1}} = 1 := by decide
    have h₃ : #{x : Unit → Bool | x ∈ {ω | G.conn ω 0 2}} = 1 := by decide
    rw [h₁, h₂, h₃, Fintype.card_unit]
    norm_num

end Percolation
