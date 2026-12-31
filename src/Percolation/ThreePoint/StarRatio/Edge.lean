/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.CovarianceCap
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.Defs

/-!
# The star ratio: joining a terminal to a vertex

Outline: `GUIDE.md` §7.5. Source: the proof that the star ratio of three terminals in bond
percolation is at most `3 / 2`, §1.

Let `H` be a network with three terminals `t i`, `t j`, `t k`, and join `t i` to a vertex `w`
(`Network.edge_decomposition`). The probabilities of `i ∼ j`, `i ∼ k`, `j ∼ k` and of `⊤` grow by
`z₁ + y₂ + y₃`, `z₂ + y₁ + y₃`, `y₁ + y₂` and `y₁ + y₂ + y₃`, where
`y₁ = P(i ∼ j, k ∼ w, i ≁ k)`, `y₂ = P(i ∼ k, j ∼ w, i ≁ j)`, `y₃ = P(j ∼ k ∼ w, i ≁ j)`, and `z₁`,
`z₂` are the probabilities that `i, j, k` are separated and `w` is joined to `j`, `k`. Moreover
`y₁ (o + x_k) ≤ (z₂ + y₁) x_k` (`Network.join_claim`): given that `t k` is joined neither to `t i`
nor to `t j`, the events `k ∼ w` and `i ∼ j` are negatively correlated.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The identities (1) of §1, for one configuration

For an equivalence relation `r` (the clusters of the network without the new edge) and points
`a, b, c, w`, write `r' = r ⊔ block {a, w}` (the clusters after `a` and `w` are joined) and
`Y₁ = {a ∼ b, c ∼ w, a ≁ c}`, `Y₂ = {a ∼ c, b ∼ w, a ≁ b}`, `Y₃ = {b ∼ c ∼ w, a ≁ b}`,
`Z₁ = {b ∼ w, a|b|c}`, `Z₂ = {c ∼ w, a|b|c}`. Each identity splits an event into disjoint
pieces, written with indicators. -/

section JoinIdentities

variable {α : Type*} (r : Setoid α) (a b c w : α)

/-- Ground consequences of the equivalence axioms for three points `a, b, c`. -/
private theorem three_point_facts {α : Type*} (r : Setoid α) (a b c : α) :
    (r a b ↔ r b a) ∧ (r a c ↔ r c a) ∧ (r b c ↔ r c b) ∧
      (r a b → r b c → r a c) ∧ (r a b → r a c → r b c) ∧ (r a c → r b c → r a b) :=
  ⟨⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩,
    fun h1 h2 => r.trans' h1 h2, fun h1 h2 => r.trans' (r.symm' h1) h2,
    fun h1 h2 => r.trans' h1 (r.symm' h2)⟩

/-- Ground consequences of the equivalence axioms for four points `a, b, c, w`. -/
private theorem four_point_facts {α : Type*} (r : Setoid α) (a b c w : α) :
    r a a ∧ r b b ∧ r c c ∧ r w w ∧
      (r a b ↔ r b a) ∧ (r a c ↔ r c a) ∧ (r a w ↔ r w a) ∧
      (r b c ↔ r c b) ∧ (r b w ↔ r w b) ∧ (r c w ↔ r w c) ∧
      (r a b → r b c → r a c) ∧ (r a b → r a c → r b c) ∧ (r a c → r b c → r a b) ∧
      (r a b → r b w → r a w) ∧ (r a b → r a w → r b w) ∧
      (r a w → r b w → r a b) ∧ (r a c → r c w → r a w) ∧
      (r a c → r a w → r c w) ∧ (r a w → r c w → r a c) ∧
      (r b c → r c w → r b w) ∧ (r b c → r b w → r c w) ∧ (r b w → r c w → r b c) :=
  ⟨r.refl' a, r.refl' b, r.refl' c, r.refl' w,
    ⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩,
    ⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩, ⟨r.symm', r.symm'⟩,
    fun h1 h2 => r.trans' h1 h2, fun h1 h2 => r.trans' (r.symm' h1) h2,
    fun h1 h2 => r.trans' h1 (r.symm' h2),
    fun h1 h2 => r.trans' h1 h2, fun h1 h2 => r.trans' (r.symm' h1) h2,
    fun h1 h2 => r.trans' h1 (r.symm' h2),
    fun h1 h2 => r.trans' h1 h2, fun h1 h2 => r.trans' (r.symm' h1) h2,
    fun h1 h2 => r.trans' h1 (r.symm' h2),
    fun h1 h2 => r.trans' h1 h2, fun h1 h2 => r.trans' (r.symm' h1) h2,
    fun h1 h2 => r.trans' h1 (r.symm' h2)⟩

open Classical in
/-- `a ∼ b` after the join: the new cases are `Z₁`, `Y₂`, `Y₃`. -/
private theorem join_ite_ab :
    (if (r ⊔ Setoid.block {a, w}) a b then 1 else 0 : ℝ) =
      (if r a b then 1 else 0) + (if r b w ∧ ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) +
        (if r a c ∧ r b w ∧ ¬r a b then 1 else 0) + (if r b c ∧ r c w ∧ ¬r a b then 1 else 0) := by
  have s : r w b ↔ r b w := ⟨r.symm', r.symm'⟩
  have t : r b c → r a c → r a b := fun h h' => r.trans' h' (r.symm' h)
  have t' : r a b → r b c → r a c := fun h h' => r.trans' h h'
  have t'' : r b w → r c w → r b c := fun h h' => r.trans' h (r.symm' h')
  have t''' : r b c → r c w → r b w := fun h h' => r.trans' h h'
  have t4 : r b c → r b w → r c w := fun h h' => r.trans' (r.symm' h) h'
  simp only [Setoid.sup_block_pair_iff', s, r.refl' a, true_and]
  by_cases h1 : r a b
  · simp [h1]
  · by_cases h2 : r a c
    · by_cases h3 : r b c <;> simp_all
    · by_cases h3 : r b w <;> by_cases h4 : r b c <;> simp_all

open Classical in
/-- `a ∼ c` after the join: the new cases are `Z₂`, `Y₁`, `Y₃`. -/
private theorem join_ite_ac :
    (if (r ⊔ Setoid.block {a, w}) a c then 1 else 0 : ℝ) =
      (if r a c then 1 else 0) + (if r c w ∧ ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) +
        (if r a b ∧ r c w ∧ ¬r a c then 1 else 0) + (if r b c ∧ r c w ∧ ¬r a b then 1 else 0) := by
  have s : r w c ↔ r c w := ⟨r.symm', r.symm'⟩
  have t : r a c → r b c → r a b := fun h h' => r.trans' h (r.symm' h')
  simp only [Setoid.sup_block_pair_iff', s, r.refl' a, true_and]
  by_cases h1 : r a c
  · by_cases h2 : r b c <;> by_cases h3 : r a b <;> simp_all
  · by_cases h2 : r a b <;> by_cases h3 : r b c <;> by_cases h4 : r c w <;> simp_all

open Classical in
/-- `b ∼ c` after the join: the new cases are `Y₁`, `Y₂`. -/
private theorem join_ite_bc :
    (if (r ⊔ Setoid.block {a, w}) b c then 1 else 0 : ℝ) =
      (if r b c then 1 else 0) + (if r a b ∧ r c w ∧ ¬r a c then 1 else 0) +
        (if r a c ∧ r b w ∧ ¬r a b then 1 else 0) := by
  have s : r b a ↔ r a b := ⟨r.symm', r.symm'⟩
  have s' : r w c ↔ r c w := ⟨r.symm', r.symm'⟩
  have t : r a b → r b c → r a c := fun h h' => r.trans' h h'
  have t' : r a c → r b c → r a b := fun h h' => r.trans' h (r.symm' h')
  have t5 : r a b → r a c → r b c := fun h h' => r.trans' (r.symm' h) h'
  simp only [Setoid.sup_block_pair_iff', s, s']
  by_cases h1 : r b c
  · by_cases h2 : r a b <;> by_cases h3 : r a c <;> simp_all
  · by_cases h2 : r a b
    · by_cases h3 : r a c <;> by_cases h4 : r c w <;> simp_all
    · by_cases h3 : r a c <;> simp_all

open Classical in
/-- `abc` after the join: the new cases are `Y₁`, `Y₂`, `Y₃`. -/
private theorem join_ite_top :
    (if (r ⊔ Setoid.block {a, w}) a b ∧ (r ⊔ Setoid.block {a, w}) a c then 1 else 0 : ℝ) =
      (if r a b ∧ r a c then 1 else 0) + (if r a b ∧ r c w ∧ ¬r a c then 1 else 0) +
        (if r a c ∧ r b w ∧ ¬r a b then 1 else 0) + (if r b c ∧ r c w ∧ ¬r a b then 1 else 0) := by
  have s : r w b ↔ r b w := ⟨r.symm', r.symm'⟩
  have s' : r w c ↔ r c w := ⟨r.symm', r.symm'⟩
  have t : r a c → r b c → r a b := fun h h' => r.trans' h (r.symm' h')
  have t' : r b w → r c w → r b c := fun h h' => r.trans' h (r.symm' h')
  have t'' : r b c → r c w → r b w := fun h h' => r.trans' h h'
  simp only [Setoid.sup_block_pair_iff', s, s', r.refl' a, true_and]
  by_cases h1 : r a b
  · by_cases h2 : r a c <;> simp_all
  · by_cases h2 : r a c
    · by_cases h3 : r b c <;> simp_all
    · by_cases h3 : r b w <;> by_cases h4 : r c w <;> simp_all

open Classical in
/-- `c ≁ a, b` is `a|b|c` or `ab|c`. -/
private theorem ite_sep_c :
    (if ¬r a c ∧ ¬r b c then 1 else 0 : ℝ) =
      (if ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) + (if r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) := by
  rcases three_point_facts r a b c with ⟨f1, f2, f3, f4, f5, f6⟩
  split_ifs <;> first | (exfalso; grind) | norm_num

open Classical in
/-- `b ≁ a, c` is `a|b|c` or `ac|b`. -/
private theorem ite_sep_b :
    (if ¬r a b ∧ ¬r c b then 1 else 0 : ℝ) =
      (if ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) + (if r a c ∧ ¬r a b ∧ ¬r c b then 1 else 0) := by
  rcases three_point_facts r a b c with ⟨f1, f2, f3, f4, f5, f6⟩
  by_cases h1 : r a b <;> by_cases h2 : r a c <;> by_cases h3 : r b c <;> grind

open Classical in
/-- `c ∼ w`, `c ≁ a, b` is `Z₂` or `Y₁`. -/
private theorem ite_cw :
    (if r c w ∧ ¬r a c ∧ ¬r b c then 1 else 0 : ℝ) =
      (if r c w ∧ ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) +
        (if r a b ∧ r c w ∧ ¬r a c then 1 else 0) := by
  rcases four_point_facts r a b c w with
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22⟩
  split_ifs <;> first | (exfalso; grind) | norm_num

open Classical in
/-- `b ∼ w`, `b ≁ a, c` is `Z₁` or `Y₂`. -/
private theorem ite_bw :
    (if r b w ∧ ¬r a b ∧ ¬r c b then 1 else 0 : ℝ) =
      (if r b w ∧ ¬r a b ∧ ¬r a c ∧ ¬r b c then 1 else 0) +
        (if r a c ∧ r b w ∧ ¬r a b then 1 else 0) := by
  rcases four_point_facts r a b c w with
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22⟩
  split_ifs <;> grind

end JoinIdentities

namespace Network

variable {V E : Type*}

/-- **The claim of §1.** For vertices `a, b, c, w`: `y₁ (o + x_c) ≤ (z₂ + y₁) x_c`, where
`y₁ = P(a ∼ b, c ∼ w, a ≁ c)`, `o + x_c = P(c ≁ a, c ≁ b)`, `z₂ + y₁ = P(c ∼ w, c ≁ a, c ≁ b)` and
`x_c = P(a ∼ b, c ≁ a, c ≁ b)`. Given that `c` is joined neither to `a` nor to `b`, the events
`c ∼ w` and `a ∼ b` are negatively correlated (`Network.bernProb_conn_conn_le`). -/
theorem join_claim [Finite V] [Fintype E] [DecidableEq E] (H : Network V E) {p : E → ℝ}
    (hp : IsBias p) (a b c w : V) :
    bernProb p {ω | H.conn ω a b ∧ H.conn ω c w ∧ ¬H.conn ω a c} *
        bernProb p {ω | ¬H.conn ω a c ∧ ¬H.conn ω b c} ≤
      bernProb p {ω | H.conn ω c w ∧ ¬H.conn ω a c ∧ ¬H.conn ω b c} *
        bernProb p {ω | H.conn ω a b ∧ ¬H.conn ω a c ∧ ¬H.conn ω b c} := by
  have h := H.bernProb_conn_conn_le hp c w a b
  have hc : ∀ ω, (¬H.conn ω c a ∧ ¬H.conn ω c b) ↔ ¬H.conn ω a c ∧ ¬H.conn ω b c := fun ω =>
    and_congr (not_congr (H.conn ω).comm') (not_congr (H.conn ω).comm')
  have h1 : ∀ ω, ((¬H.conn ω a c ∧ ¬H.conn ω b c) ∧ H.conn ω c w ∧ H.conn ω a b) ↔
      H.conn ω a b ∧ H.conn ω c w ∧ ¬H.conn ω a c := fun ω =>
    ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h3, h2, h1⟩ =>
      ⟨⟨h1, fun hb => h1 ((H.conn ω).trans' h3 hb)⟩, h2, h3⟩⟩
  have h2 : ∀ ω, ((¬H.conn ω a c ∧ ¬H.conn ω b c) ∧ H.conn ω c w) ↔
      H.conn ω c w ∧ ¬H.conn ω a c ∧ ¬H.conn ω b c := fun ω => and_comm
  have h3 : ∀ ω, ((¬H.conn ω a c ∧ ¬H.conn ω b c) ∧ H.conn ω a b) ↔
      H.conn ω a b ∧ ¬H.conn ω a c ∧ ¬H.conn ω b c := fun ω => and_comm
  simp only [hc, h1, h2, h3] at h
  rwa [mul_comm]

/-- The probability of an event whose indicator is written as `f`. -/
private theorem bernProb_eq_bernExp [Fintype E] [DecidableEq E] {p : E → ℝ} {P : (E → Bool) → Prop}
    {inst : DecidablePred P} {f : (E → Bool) → ℝ} (h : ∀ ω, (if P ω then 1 else 0 : ℝ) = f ω) :
    bernProb p {ω | P ω} = bernExp p f := by
  rw [← bernExp_ite_one]
  exact bernExp_congr p h

/-- **§1: the identities (1) and the claim.** Joining the terminal `t i` to a vertex `w` raises
the probabilities of `i ∼ j`, `i ∼ k`, `j ∼ k` and of `⊤` by `z₁ + y₂ + y₃`, `z₂ + y₁ + y₃`,
`y₁ + y₂` and `y₁ + y₂ + y₃`, where `y₁ = P(i ∼ j, k ∼ w, i ≁ k)`, `y₂ = P(i ∼ k, j ∼ w, i ≁ j)`,
`y₃ = P(j ∼ k ∼ w, i ≁ j)`, and `z₁`, `z₂` are the probabilities that `i, j, k` are separated and
`w` is joined to `j`, `k`. Moreover `y₁ (o + x_k) ≤ (z₂ + y₁) x_k` and
`y₂ (o + x_j) ≤ (z₁ + y₂) x_j`. -/
theorem edge_decomposition [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : Network V E) {p : E → ℝ} (hp : IsBias p) (t : Fin 3 → V)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : V) :
    ∃ y₁ y₂ y₃ z₁ z₂ : ℝ, 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ y₃ ∧ 0 ≤ z₁ ∧ 0 ≤ z₂ ∧
      connProb ((H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p) i j =
        connProb (H.termLaw t p) i j + (z₁ + y₂ + y₃) ∧
      connProb ((H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p) i k =
        connProb (H.termLaw t p) i k + (z₂ + y₁ + y₃) ∧
      connProb ((H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p) j k =
        connProb (H.termLaw t p) j k + (y₁ + y₂) ∧
      (H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p ⊤ =
        H.termLaw t p ⊤ + (y₁ + y₂ + y₃) ∧
      y₁ * (H.termLaw t p ⊥ + H.termLaw t p (alone k)) ≤ (z₂ + y₁) * H.termLaw t p (alone k) ∧
      y₂ * (H.termLaw t p ⊥ + H.termLaw t p (alone j)) ≤ (z₁ + y₂) * H.termLaw t p (alone j) := by
  classical
  -- the masses of the two laws as events of the clusters `H.conn ω`
  have hμa : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c → b ≠ c → H.termLaw t p (alone c) = bernProb p
      {ω | H.conn ω (t a) (t b) ∧ ¬H.conn ω (t a) (t c) ∧ ¬H.conn ω (t b) (t c)} :=
    fun hab hac hbc => by
      rw [termLaw_alone H t p hac.symm hbc.symm hab]
      refine congrArg (bernProb p) (Set.ext fun ω => ?_)
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, (h₂ <| (H.conn ω).symm' ·),
        (h₂ <| (H.conn ω).symm' <| (H.conn ω).trans' h₁ ·)⟩,
          fun ⟨h₁, h₂, _⟩ => ⟨h₁, (h₂ <| (H.conn ω).symm' ·)⟩⟩
  have hμt := termLaw_fin_three_top H t p hij hik hjk
  have hμb := termLaw_fin_three_bot H t p hij hik hjk
  have hμk := hμa hij hik hjk
  have hμj := hμa hik hij hjk.symm
  have hν : ∀ ω u v, (H.map (contractTo (t i) w)).conn ω ((contractTo (t i) w ∘ t) u)
      ((contractTo (t i) w ∘ t) v) ↔ (H.conn ω ⊔ Setoid.block {t i, w}) (t u) (t v) :=
    fun ω u v => by
      rw [← termPartition_apply, termPartition_map_contractTo]
      exact Iff.rfl
  have hνc : ∀ u v : Fin 3,
      connProb ((H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p) u v =
        bernProb p {ω | (H.conn ω ⊔ Setoid.block {t i, w}) (t u) (t v)} := fun u v => by
    simp only [connProb_termLaw, hν]
  have hνt : (H.map (contractTo (t i) w)).termLaw (contractTo (t i) w ∘ t) p ⊤ =
      bernProb p {ω | (H.conn ω ⊔ Setoid.block {t i, w}) (t i) (t j) ∧
        (H.conn ω ⊔ Setoid.block {t i, w}) (t i) (t k)} := by
    simp only [termLaw_fin_three_top _ _ _ hij hik hjk, hν]
  refine ⟨bernProb p {ω | H.conn ω (t i) (t j) ∧ H.conn ω (t k) w ∧ ¬H.conn ω (t i) (t k)},
    bernProb p {ω | H.conn ω (t i) (t k) ∧ H.conn ω (t j) w ∧ ¬H.conn ω (t i) (t j)},
    bernProb p {ω | H.conn ω (t j) (t k) ∧ H.conn ω (t k) w ∧ ¬H.conn ω (t i) (t j)},
    bernProb p {ω | H.conn ω (t j) w ∧ ¬H.conn ω (t i) (t j) ∧ ¬H.conn ω (t i) (t k) ∧
      ¬H.conn ω (t j) (t k)},
    bernProb p {ω | H.conn ω (t k) w ∧ ¬H.conn ω (t i) (t j) ∧ ¬H.conn ω (t i) (t k) ∧
      ¬H.conn ω (t j) (t k)},
    bernProb_nonneg hp _, bernProb_nonneg hp _, bernProb_nonneg hp _, bernProb_nonneg hp _,
    bernProb_nonneg hp _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hνc, connProb_termLaw,
      bernProb_eq_bernExp fun ω => join_ite_ab (H.conn ω) (t i) (t j) (t k) w]
    simp only [bernExp_add, bernExp_ite_one]
    ring
  · rw [hνc, connProb_termLaw,
      bernProb_eq_bernExp fun ω => join_ite_ac (H.conn ω) (t i) (t j) (t k) w]
    simp only [bernExp_add, bernExp_ite_one]
    ring
  · rw [hνc, connProb_termLaw,
      bernProb_eq_bernExp fun ω => join_ite_bc (H.conn ω) (t i) (t j) (t k) w]
    simp only [bernExp_add, bernExp_ite_one]
    ring
  · rw [hνt, hμt, bernProb_eq_bernExp fun ω => join_ite_top (H.conn ω) (t i) (t j) (t k) w]
    simp only [bernExp_add, bernExp_ite_one]
    ring
  · have h := H.join_claim hp (t i) (t j) (t k) w
    rw [bernProb_eq_bernExp fun ω => ite_sep_c (H.conn ω) (t i) (t j) (t k),
      bernProb_eq_bernExp fun ω => ite_cw (H.conn ω) (t i) (t j) (t k) w] at h
    simp only [bernExp_add, bernExp_ite_one] at h
    rw [hμb, hμk]
    linarith
  · have h := H.join_claim hp (t i) (t k) (t j) w
    rw [bernProb_eq_bernExp fun ω => ite_sep_b (H.conn ω) (t i) (t j) (t k),
      bernProb_eq_bernExp fun ω => ite_bw (H.conn ω) (t i) (t j) (t k) w] at h
    simp only [bernExp_add, bernExp_ite_one] at h
    rw [hμb, hμj]
    linarith

end Network

end Percolation
