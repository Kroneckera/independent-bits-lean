/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.Tools.Analysis.NegMulLog

/-!
# Covariance of two connection events and entropy

Outline: `GUIDE.md` §7.6.

Let `a`, `b`, `c`, `d` be vertices of a finite bond network, `v` the covariance of the events
`a ∼ b` and `c ∼ d`, and, for `x ∈ {a, b}` and `y ∈ {c, d}` with the complementary vertices `x'` and
`y'`, let `δ_xy` be the probability that `x ∼ y`, `x ≁ x'` and `x ≁ y'`.

* `Network.bernCov_conn_conn_le_entropy`: `v ≤ (65 / 64) ∑ δ_xy log (1 / δ_xy)`. The vertices need
  not be distinct.

The proof applies the symmetric three-point bound `Network.bernCov_conn_le_sym`,
`Γ ≤ 4 η log (1 / η) - (u + w) η`, to the network `Network.rootStar` with a new root joined to `x'`
and `y'` by two sure edges (`Network.rootStar_conn_some`, `Network.rootStar_conn_none`). The
covariance `Γ` of the two root events of the extension is compared with `v` by an exact identity
between events (`Network.bernCov_le_pair`); averaging over the four pairs cancels the linear terms
and gives `v ≤ H + (δ_ac δ_bd + δ_ad δ_bc) / 2`. The scalar lemma `two_pair_scalar` turns this into
the constant `65 / 64`.

The source is the proof of the two-pair covariance entropy bound, §§2–5.
-/

@[expose] public section

open BernoulliCube Real Set

namespace Percolation

/-! ### The scalar part -/

/-- `a (1 - a) ≤ δ log (1 / δ)` when `1 / 8 ≤ δ ≤ 1` and `a + δ ≤ 1`. -/
private theorem mul_one_sub_le_negMulLog_of_add_le {a δ : ℝ} (hδ8 : 1 / 8 ≤ δ)
    (hδ1 : δ ≤ 1) (hab : a + δ ≤ 1) : a * (1 - a) ≤ negMulLog δ := by
  rcases le_total δ (1 / 2) with hd | hd
  · have := quarter_le_negMulLog hδ8 hd
    nlinarith [sq_nonneg (a - 1 / 2)]
  · have h1 := mul_one_sub_le_negMulLog (by linarith : (0 : ℝ) ≤ δ) hδ1
    have h2 : a * (1 - a) ≤ δ * (1 - δ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (1 - δ) - a by linarith)
        (show (0 : ℝ) ≤ δ - a by linarith)]
    linarith

/-- The bound `v ≤ δ log (1 / δ)` for one defect `δ ≥ 1 / 8` with `v ≤ α (1 - β)` and
`v ≤ β (1 - α)`. -/
private theorem le_negMulLog_of_pair {v α β δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hvα : v ≤ α * (1 - β)) (hvβ : v ≤ β * (1 - α)) (hαδ : α + δ ≤ 1)
    (hβδ : β + δ ≤ 1) (hδ8 : 1 / 8 ≤ δ) : v ≤ negMulLog δ := by
  have hδ1 : δ ≤ 1 := by linarith
  rcases le_total α β with h | h
  · calc v ≤ α * (1 - β) := hvα
      _ ≤ α * (1 - α) := mul_le_mul_of_nonneg_left (by linarith) hα
      _ ≤ negMulLog δ := mul_one_sub_le_negMulLog_of_add_le hδ8 hδ1 hαδ
  · calc v ≤ β * (1 - α) := hvβ
      _ ≤ β * (1 - β) := mul_le_mul_of_nonneg_left (by linarith) hβ
      _ ≤ negMulLog δ := mul_one_sub_le_negMulLog_of_add_le hδ8 hδ1 hβδ

/-- **The scalar conversion to the constant `65 / 64`.** Let `v ≤ α (1 - β)`, `v ≤ β (1 - α)` and
`v ≤ H + (δ₁ δ₄ + δ₂ δ₃) / 2`, where `H` is the sum of `δᵢ log (1 / δᵢ)` and every `δᵢ` lies in
`[0, 1 - max α β]`. Then `v ≤ (65 / 64) H`. -/
private theorem two_pair_scalar {v α β δ₁ δ₂ δ₃ δ₄ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hvα : v ≤ α * (1 - β)) (hvβ : v ≤ β * (1 - α))
    (hδ : ∀ δ ∈ ({δ₁, δ₂, δ₃, δ₄} : Set ℝ), 0 ≤ δ ∧ α + δ ≤ 1 ∧ β + δ ≤ 1)
    (hv : v ≤ negMulLog δ₁ + negMulLog δ₂ + negMulLog δ₃ + negMulLog δ₄ +
      (δ₁ * δ₄ + δ₂ * δ₃) / 2) :
    v ≤ 65 / 64 * (negMulLog δ₁ + negMulLog δ₂ + negMulLog δ₃ + negMulLog δ₄) := by
  obtain ⟨h1, h1a, h1b⟩ := hδ δ₁ (by simp)
  obtain ⟨h2, h2a, h2b⟩ := hδ δ₂ (by simp)
  obtain ⟨h3, h3a, h3b⟩ := hδ δ₃ (by simp)
  obtain ⟨h4, h4a, h4b⟩ := hδ δ₄ (by simp)
  have n1 := Real.negMulLog_nonneg h1 (by linarith)
  have n2 := Real.negMulLog_nonneg h2 (by linarith)
  have n3 := Real.negMulLog_nonneg h3 (by linarith)
  have n4 := Real.negMulLog_nonneg h4 (by linarith)
  by_cases hbig : 1 / 8 ≤ δ₁ ∨ 1 / 8 ≤ δ₂ ∨ 1 / 8 ≤ δ₃ ∨ 1 / 8 ≤ δ₄
  · rcases hbig with h | h | h | h
    · linarith [le_negMulLog_of_pair hα hβ hvα hvβ h1a h1b h]
    · linarith [le_negMulLog_of_pair hα hβ hvα hvβ h2a h2b h]
    · linarith [le_negMulLog_of_pair hα hβ hvα hvβ h3a h3b h]
    · linarith [le_negMulLog_of_pair hα hβ hvα hvβ h4a h4b h]
  · simp only [not_or, not_le] at hbig
    obtain ⟨c1, c2, c3, c4⟩ := hbig
    linarith [mul_le_mul_of_nonneg_left c4.le h1, mul_le_mul_of_nonneg_right c1.le h4,
      mul_le_mul_of_nonneg_left c3.le h2, mul_le_mul_of_nonneg_right c2.le h3,
      two_mul_le_negMulLog h1 c1.le, two_mul_le_negMulLog h2 c2.le,
      two_mul_le_negMulLog h3 c3.le, two_mul_le_negMulLog h4 c4.le]

namespace Network

variable {V E : Type*} [DecidableEq V] [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### The root-star extension -/

/-- The two edges `{none, x}` (label `false`) and `{none, y}` (label `true`) on `Option V`. -/
def starPair (x y : V) : Network (Option V) Bool where
  members b := if b then {none, some y} else {none, some x}

/-- The network `G` with a new vertex `none` joined to `x` and to `y` by the two new edges
`.inr false` and `.inr true`. -/
def rootStar (x y : V) : Network (Option V) (E ⊕ Bool) :=
  (G.map some).union (starPair x y)

omit [Finite V] [Fintype E] [DecidableEq E] in
/-- The extension of a bond network is a bond network. -/
theorem IsBond.rootStar {G : Network V E} (hG : G.IsBond) (x y : V) : (G.rootStar x y).IsBond := by
  refine isBond_union (isBond_map hG some) fun b => ?_
  cases b <;> exact Finset.card_le_two

omit [Finite V] in
/-- The open cluster of the two new edges of `starPair x y` is the block `{none, x, y}`. -/
private theorem starPair_conn_true (x y : V) :
    (starPair x y).conn (fun _ => true) =
      Setoid.block ({none, some x, some y} : Set (Option V)) := by
  have h : ({none, some x} : Set (Option V)) ∪ {none, some y} = {none, some x, some y} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [conn_eq_iSup, ← h, ← Setoid.block_sup_block_of_nonempty_inter ⟨none, by simp, by simp⟩]
  simp [iSup_bool_eq, starPair, sup_comm]

/-- After contraction along `some`, the point `some v` is not joined to `none`. -/
private theorem not_map_some_none {α : Type*} (r : Setoid α) (v : α) :
    ¬r.map some (some v) none := fun h =>
  Option.some_ne_none v ((r.map_rel_iff_eq_of_notMem_range_right (by simp)).1 h)

/-- The partition `r` contracted along `some` joins `some v` to one of `none`, `some x`, `some y`
exactly when it joins `v` to `x` or to `y`. -/
private theorem map_some_block {α : Type*} (r : Setoid α) (x y v : α) :
    (∃ c ∈ ({none, some x, some y} : Set (Option α)), (r.map some) (some v) c) ↔
      r v x ∨ r v y := by
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact absurd h (not_map_some_none r v)
    · exact Or.inl ((r.map_rel_map_iff (Option.some_injective α)).1 h)
    · exact Or.inr ((r.map_rel_map_iff (Option.some_injective α)).1 h)
  · rintro (h | h)
    · exact ⟨some x, by simp, (r.map_rel_map_iff (Option.some_injective α)).2 h⟩
    · exact ⟨some y, by simp, (r.map_rel_map_iff (Option.some_injective α)).2 h⟩

omit [Finite V] [Fintype E] [DecidableEq E] in
/-- With the new edges open, two old vertices are joined in the extension when they are joined in
`G` or both are joined to `{x, y}`. -/
theorem rootStar_conn_some (x y : V) (ω : E → Bool) (v w : V) :
    (G.rootStar x y).conn (Sum.elim ω fun _ => true) (some v) (some w) ↔
      G.conn ω v w ∨ ((G.conn ω v x ∨ G.conn ω v y) ∧ (G.conn ω w x ∨ G.conn ω w y)) := by
  have hsplit : (G.rootStar x y).conn (Sum.elim ω fun _ => true) =
      (G.conn ω).map some ⊔ Setoid.block ({none, some x, some y} : Set (Option V)) := by
    rw [rootStar, conn_union, conn_map]
    change (G.conn ω).map some ⊔ (starPair x y).conn (fun _ => true) = _
    rw [starPair_conn_true]
  rw [hsplit, Setoid.sup_block_iff, Setoid.map_rel_map_iff _ (Option.some_injective V),
    map_some_block]
  simp only [((G.conn ω).map some).comm' (y := some w), map_some_block]

omit [Finite V] [Fintype E] [DecidableEq E] in
/-- With the new edges open, an old vertex is joined to the new one when it is joined to `x` or to
`y`. -/
theorem rootStar_conn_none (x y : V) (ω : E → Bool) (v : V) :
    (G.rootStar x y).conn (Sum.elim ω fun _ => true) none (some v) ↔
      G.conn ω v x ∨ G.conn ω v y := by
  have hsplit : (G.rootStar x y).conn (Sum.elim ω fun _ => true) =
      (G.conn ω).map some ⊔ Setoid.block ({none, some x, some y} : Set (Option V)) := by
    rw [rootStar, conn_union, conn_map]
    change (G.conn ω).map some ⊔ (starPair x y).conn (fun _ => true) = _
    rw [starPair_conn_true]
  have hnone : ∃ c ∈ ({none, some x, some y} : Set (Option V)), (G.conn ω).map some none c :=
    ⟨none, by simp, Setoid.refl' _ _⟩
  rw [hsplit, Setoid.sup_block_iff]
  simp only [((G.conn ω).map some).comm' (y := some v), map_some_block]
  constructor
  · rintro (h | h)
    · exact absurd h (not_map_some_none (G.conn ω) v)
    · exact h.2
  · intro h
    exact Or.inr ⟨hnone, h⟩

/-! ### The symmetric three-point bound -/

variable {p : E → ℝ}

/-- The scalar step of the symmetric bound: the entropy bound at the defect `η` with the
probability `u` of `z ∼ x` gives `Γ ≤ 4 η log (1 / η) - 2 u η`. -/
private theorem entropy_sym_scalar {Γ η u t : ℝ} (hη : 0 ≤ η) (hu : 0 ≤ u) (hηu : η ≤ 1 - u)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : Γ ≤ η * (u + 4 * Real.log (t / η) + 3 * Real.log (1 - u))) :
    Γ ≤ 4 * Real.negMulLog η - 2 * u * η := by
  rcases hη.eq_or_lt with rfl | hpos
  · simpa using h
  · have hη1 : η ≤ 1 := by linarith
    have hlogt : Real.log (t / η) ≤ -Real.log η := by
      rcases ht0.eq_or_lt with rfl | htpos
      · rw [zero_div, Real.log_zero]
        linarith [Real.log_nonpos hpos.le hη1]
      · rw [Real.log_div htpos.ne' hpos.ne']
        linarith [Real.log_nonpos htpos.le ht1]
    have hlogu : Real.log (1 - u) ≤ -u := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - u by linarith)]
    have key : η * (u + 4 * Real.log (t / η) + 3 * Real.log (1 - u)) ≤
        η * (4 * -Real.log η - 2 * u) := by
      refine mul_le_mul_of_nonneg_left ?_ hη
      linarith
    have hneg : Real.negMulLog η = -η * Real.log η := rfl
    rw [hneg]
    linarith

omit [DecidableEq V] in
/-- **Symmetric three-point bound.** The covariance of `z ∼ x` and `z ∼ y` in a bond network is at
most `4 η log (1 / η) - (P(z ∼ x) + P(z ∼ y)) η`, where `η = P(x ∼ y, z ≁ x)`. -/
theorem bernCov_conn_le_sym (hG : G.IsBond) (hp : IsBias p) (z x y : V) :
    bernCov p ({ω | G.conn ω z x}.indicator 1) ({ω | G.conn ω z y}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω z x}) -
        (bernProb p {ω | G.conn ω z x} + bernProb p {ω | G.conn ω z y}) *
          bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω z x} := by
  classical
  have h1 := G.bernCov_conn_le_entropy hp hG z x y (c₁ := 4) (c₂ := 3) (by norm_num) (by norm_num)
  have h2 := G.bernCov_conn_le_entropy hp hG z y x (c₁ := 4) (c₂ := 3) (by norm_num) (by norm_num)
  have hA : {ω | G.conn ω y x ∧ ¬G.conn ω z y} = {ω | G.conn ω x y ∧ ¬G.conn ω z x} := by
    ext ω
    exact ⟨fun ⟨hyx, hzy⟩ => ⟨(G.conn ω).symm' hyx, fun hzx =>
        hzy ((G.conn ω).trans' hzx ((G.conn ω).symm' hyx))⟩,
      fun ⟨hxy, hzx⟩ => ⟨(G.conn ω).symm' hxy, fun hzy =>
        hzx ((G.conn ω).trans' hzy ((G.conn ω).symm' hxy))⟩⟩
  have hB : {ω | G.conn (G.avoid {z} ω) y x} = {ω | G.conn (G.avoid {z} ω) x y} := by
    ext ω
    exact ⟨fun h => (G.conn _).symm' h, fun h => (G.conn _).symm' h⟩
  rw [hA, hB, ← bernCov_comm p ({ω | G.conn ω z x}.indicator 1)
    ({ω | G.conn ω z y}.indicator 1)] at h2
  have hηu : bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω z x} ≤
      1 - bernProb p {ω | G.conn ω z x} := by
    rw [← bernProb_compl p {ω | G.conn ω z x}]
    exact bernProb_mono hp fun ω hω => hω.2
  have hηv : bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω z x} ≤
      1 - bernProb p {ω | G.conn ω z y} := by
    rw [← bernProb_compl p {ω | G.conn ω z y}, ← hA]
    exact bernProb_mono hp fun ω hω => hω.2
  have s1 := entropy_sym_scalar (bernProb_nonneg hp _) (bernProb_nonneg hp _) hηu
    (bernProb_nonneg hp _) (bernProb_le_one hp _) h1
  have s2 := entropy_sym_scalar (bernProb_nonneg hp _) (bernProb_nonneg hp _) hηv
    (bernProb_nonneg hp _) (bernProb_le_one hp _) h2
  linarith

/-! ### One cross pair -/

open Classical in
omit [DecidableEq V] [Finite V] in
/-- Three exact decompositions of the root events of the extension, for one partition `r` of the
vertices: `x ∼ x' ∨ x ∼ y'` splits by `x ∼ x'` and `x ∼ y`. -/
private theorem indicator_decomp_left (r : Setoid V) (x x' y y' : V) :
    (if r x x' ∨ r x y' then (1 : ℝ) else 0) = (if r x x' then 1 else 0) +
      (if r x y' ∧ ¬r x x' ∧ ¬r x y then 1 else 0) +
        (if r x y ∧ r x y' ∧ ¬r x x' then 1 else 0) := by
  by_cases h1 : r x x' <;> by_cases h2 : r x y' <;> by_cases h3 : r x y <;> simp [h1, h2, h3]

open Classical in
omit [DecidableEq V] [Finite V] in
/-- The same decomposition for the second root event: `y ∼ y' ∨ x' ∼ y` splits by `y ∼ y'` and
`x' ∼ x`. -/
private theorem indicator_decomp_right (r : Setoid V) (x x' y y' : V) :
    (if r y y' ∨ r x' y then (1 : ℝ) else 0) = (if r y y' then 1 else 0) +
      (if r x' y ∧ ¬r x' x ∧ ¬r x' y' then 1 else 0) +
        (if r x' x ∧ r x' y ∧ ¬r x' y' then 1 else 0) := by
  have ha : r y y' → r x' y → r x' y' := fun h h' => r.trans' h' h
  have hb : r x' y' → r x' y → r y y' := fun h h' => r.trans' (r.symm' h') h
  by_cases h1 : r y y' <;> by_cases h2 : r x' y <;> by_cases h3 : r x' y' <;>
    by_cases h4 : r x' x <;> simp_all

/-- Boolean form of the decomposition in `indicator_decomp_inter`: with the six atoms
`a = r x x'`, `b = r x y'`, `c = r x y`, `d = r y y'`, `e = r x' y`, `f = r x' y'`, the twelve
transitivity constraints make the identity a finite check. -/
private theorem indicator_inter_bool : ∀ a b c d e f : Bool,
    (a = true → e = true → c = true) → (a = true → c = true → e = true) →
    (e = true → c = true → a = true) → (a = true → f = true → b = true) →
    (a = true → b = true → f = true) → (f = true → b = true → a = true) →
    (c = true → d = true → b = true) → (c = true → b = true → d = true) →
    (b = true → d = true → c = true) → (e = true → d = true → f = true) →
    (e = true → f = true → d = true) → (f = true → d = true → e = true) →
    (if (a || b) && (d || e) then 1 else 0 : ℕ) =
      (if a && d then 1 else 0) + (if c && (b && !a) then 1 else 0) +
        (if a && (e && !f) then 1 else 0) +
          (if (b && (!a && !c)) && (e && (!a && !f)) then 1 else 0) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp

open Classical in
omit [DecidableEq V] [Finite V] in
/-- The intersection of the two root events of the extension, for one partition `r`. -/
private theorem indicator_decomp_inter (r : Setoid V) (x x' y y' : V) :
    (if (r x x' ∨ r x y') ∧ (r y y' ∨ r x' y) then (1 : ℝ) else 0) =
      (if r x x' ∧ r y y' then 1 else 0) + (if r x y ∧ r x y' ∧ ¬r x x' then 1 else 0) +
        (if r x' x ∧ r x' y ∧ ¬r x' y' then 1 else 0) +
          (if (r x y' ∧ ¬r x x' ∧ ¬r x y) ∧ (r x' y ∧ ¬r x' x ∧ ¬r x' y') then 1 else 0) := by
  have hfa : r x' x = r x x' := propext ⟨fun h => r.symm' h, fun h => r.symm' h⟩
  have t1 : r x x' → r x' y → r x y := fun h1 h2 => r.trans' h1 h2
  have t2 : r x x' → r x y → r x' y := fun h1 h2 => r.trans' (r.symm' h1) h2
  have t3 : r x' y → r x y → r x x' := fun h1 h2 => r.trans' h2 (r.symm' h1)
  have t4 : r x x' → r x' y' → r x y' := fun h1 h2 => r.trans' h1 h2
  have t5 : r x x' → r x y' → r x' y' := fun h1 h2 => r.trans' (r.symm' h1) h2
  have t6 : r x' y' → r x y' → r x x' := fun h1 h2 => r.trans' h2 (r.symm' h1)
  have t7 : r x y → r y y' → r x y' := fun h1 h2 => r.trans' h1 h2
  have t8 : r x y → r x y' → r y y' := fun h1 h2 => r.trans' (r.symm' h1) h2
  have t9 : r x y' → r y y' → r x y := fun h1 h2 => r.trans' h1 (r.symm' h2)
  have t10 : r x' y → r y y' → r x' y' := fun h1 h2 => r.trans' h1 h2
  have t11 : r x' y → r x' y' → r y y' := fun h1 h2 => r.trans' (r.symm' h1) h2
  have t12 : r x' y' → r y y' → r x' y := fun h1 h2 => r.trans' h1 (r.symm' h2)
  rw [hfa]
  have key := indicator_inter_bool (decide (r x x')) (decide (r x y')) (decide (r x y))
    (decide (r y y')) (decide (r x' y)) (decide (r x' y'))
    (by simp only [decide_eq_true_eq]; exact t1) (by simp only [decide_eq_true_eq]; exact t2)
    (by simp only [decide_eq_true_eq]; exact t3) (by simp only [decide_eq_true_eq]; exact t4)
    (by simp only [decide_eq_true_eq]; exact t5) (by simp only [decide_eq_true_eq]; exact t6)
    (by simp only [decide_eq_true_eq]; exact t7) (by simp only [decide_eq_true_eq]; exact t8)
    (by simp only [decide_eq_true_eq]; exact t9) (by simp only [decide_eq_true_eq]; exact t10)
    (by simp only [decide_eq_true_eq]; exact t11) (by simp only [decide_eq_true_eq]; exact t12)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at key
  exact_mod_cast key

/-- The probability of an event split into three disjoint summands, given the pointwise
decomposition of its indicator. -/
private theorem bernProb_ite_decomp3 {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (P Q R S : (ι → Bool) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    [DecidablePred S]
    (h : ∀ ω, (if P ω then (1 : ℝ) else 0) =
      (if Q ω then 1 else 0) + (if R ω then 1 else 0) + (if S ω then 1 else 0)) :
    bernProb q {ω | P ω} = bernProb q {ω | Q ω} + bernProb q {ω | R ω} + bernProb q {ω | S ω} := by
  rw [← bernExp_ite_one q P, ← bernExp_ite_one q Q, ← bernExp_ite_one q R,
    ← bernExp_ite_one q S, ← bernExp_add, ← bernExp_add]
  exact bernExp_congr q h

/-- The probability of an event split into four summands, given the pointwise decomposition of
its indicator. -/
private theorem bernProb_ite_decomp4 {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (P Q R S T : (ι → Bool) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    [DecidablePred S] [DecidablePred T]
    (h : ∀ ω, (if P ω then (1 : ℝ) else 0) = (if Q ω then 1 else 0) + (if R ω then 1 else 0) +
      (if S ω then 1 else 0) + (if T ω then 1 else 0)) :
    bernProb q {ω | P ω} = bernProb q {ω | Q ω} + bernProb q {ω | R ω} +
      bernProb q {ω | S ω} + bernProb q {ω | T ω} := by
  rw [← bernExp_ite_one q P, ← bernExp_ite_one q Q, ← bernExp_ite_one q R,
    ← bernExp_ite_one q S, ← bernExp_ite_one q T, ← bernExp_add, ← bernExp_add, ← bernExp_add]
  exact bernExp_congr q h

/-- The scalar step of the pair bound: the covariance `c - a b` is at most the entropy-type
terms once the four probabilities of the decomposition are inserted. -/
private theorem pair_core {a b c e z r t k η N : ℝ} (hη : 0 ≤ η) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hk : 0 ≤ k) (hU : a + e + r ≤ 1) (hV : b + z + t ≤ 1)
    (hG : c + r + t + k - (a + e + r) * (b + z + t) ≤
      4 * N - (a + e + r + (b + z + t)) * η) :
    c - a * b ≤ 4 * N - (a + b) * η + a * z + b * e + e * z := by
  linarith [mul_nonneg hr (sub_nonneg.2 hV), mul_nonneg ht (sub_nonneg.2 hU),
    mul_nonneg hr ht, mul_nonneg hη (add_nonneg (add_nonneg he hr) (add_nonneg hz ht))]

/-- An event of the extension by two sure coordinates, read on the old coordinates, has the
probability of its restriction. -/
private theorem bernProb_sumElim_one_congr {A : Set ((E ⊕ Bool) → Bool)} {B : Set (E → Bool)}
    (h : ∀ ω : E → Bool, Sum.elim ω (fun _ => true) ∈ A ↔ ω ∈ B) :
    bernProb (Sum.elim p fun _ : Bool => (1 : ℝ)) A = bernProb p B := by
  rw [bernProb_sumElim_one]
  congr 1
  ext ω
  exact h ω

omit [DecidableEq V] in
/-- **The bound for one cross pair** `(x, y)`, with the complementary vertices `x'` and `y'`
(inequality (4.1) of the source). Here `v` is the covariance of `x ∼ x'` and `y ∼ y'`,
`α = P(x ∼ x')`, `β = P(y ∼ y')`, and `η x x' y y' = P(x ∼ y, x ≁ x', x ≁ y')`. -/
theorem bernCov_le_pair (hG : G.IsBond) (hp : IsBias p) (x x' y y' : V) :
    let η : V → V → V → V → ℝ := fun x x' y y' =>
      bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'}
    let α := bernProb p {ω | G.conn ω x x'}
    let β := bernProb p {ω | G.conn ω y y'}
    bernCov p ({ω | G.conn ω x x'}.indicator 1) ({ω | G.conn ω y y'}.indicator 1) ≤
      4 * negMulLog (η x x' y y') - (α + β) * η x x' y y' + α * η x' x y y' +
        β * η x x' y' y + η x x' y' y * η x' x y y' := by
  classical
  dsimp only
  have hq : IsBias (fun _ : Bool => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
  have key := Network.bernCov_conn_le_sym (G.rootStar x' y') (hG.rootStar x' y')
    (hp.sumElim hq) none (some x) (some y)
  rw [bernCov_indicator_one] at key
  have e1 : ∀ ω, G.conn ω y x' ↔ G.conn ω x' y := fun ω =>
    ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
  have tU : bernProb (Sum.elim p fun _ : Bool => (1 : ℝ))
      {ω | (G.rootStar x' y').conn ω none (some x)} =
      bernProb p {ω | G.conn ω x x' ∨ G.conn ω x y'} :=
    bernProb_sumElim_one_congr fun ω => by simp only [Set.mem_ofPred_eq, rootStar_conn_none]
  have tV : bernProb (Sum.elim p fun _ : Bool => (1 : ℝ))
      {ω | (G.rootStar x' y').conn ω none (some y)} =
      bernProb p {ω | G.conn ω y y' ∨ G.conn ω x' y} :=
    bernProb_sumElim_one_congr fun ω => by
      simp only [Set.mem_ofPred_eq, rootStar_conn_none, e1]
      exact or_comm
  have tUV : bernProb (Sum.elim p fun _ : Bool => (1 : ℝ))
      ({ω | (G.rootStar x' y').conn ω none (some x)} ∩
        {ω | (G.rootStar x' y').conn ω none (some y)}) =
      bernProb p {ω | (G.conn ω x x' ∨ G.conn ω x y') ∧
        (G.conn ω y y' ∨ G.conn ω x' y)} :=
    bernProb_sumElim_one_congr fun ω => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, rootStar_conn_none, e1]
      exact and_congr_right fun _ => or_comm
  have tη : bernProb (Sum.elim p fun _ : Bool => (1 : ℝ))
      {ω | (G.rootStar x' y').conn ω (some x) (some y) ∧
        ¬(G.rootStar x' y').conn ω none (some x)} =
      bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'} :=
    bernProb_sumElim_one_congr fun ω => by
      simp only [Set.mem_ofPred_eq, rootStar_conn_some, rootStar_conn_none, not_or]
      tauto
  rw [tU, tV, tUV, tη] at key
  have hcap : bernProb p ({ω | G.conn ω x x'} ∩ {ω | G.conn ω y y'}) =
      bernProb p {ω | G.conn ω x x' ∧ G.conn ω y y'} := rfl
  rw [bernCov_indicator_one, hcap]
  have d1 : bernProb p {ω | G.conn ω x x' ∨ G.conn ω x y'} =
      bernProb p {ω | G.conn ω x x'} +
        bernProb p {ω | G.conn ω x y' ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y} +
        bernProb p {ω | G.conn ω x y ∧ G.conn ω x y' ∧ ¬G.conn ω x x'} :=
    bernProb_ite_decomp3 p _ _ _ _ fun ω => indicator_decomp_left (G.conn ω) x x' y y'
  have d2 : bernProb p {ω | G.conn ω y y' ∨ G.conn ω x' y} =
      bernProb p {ω | G.conn ω y y'} +
        bernProb p {ω | G.conn ω x' y ∧ ¬G.conn ω x' x ∧ ¬G.conn ω x' y'} +
        bernProb p {ω | G.conn ω x' x ∧ G.conn ω x' y ∧ ¬G.conn ω x' y'} :=
    bernProb_ite_decomp3 p _ _ _ _ fun ω => indicator_decomp_right (G.conn ω) x x' y y'
  have d3 : bernProb p
      {ω | (G.conn ω x x' ∨ G.conn ω x y') ∧ (G.conn ω y y' ∨ G.conn ω x' y)} =
      bernProb p {ω | G.conn ω x x' ∧ G.conn ω y y'} +
        bernProb p {ω | G.conn ω x y ∧ G.conn ω x y' ∧ ¬G.conn ω x x'} +
        bernProb p {ω | G.conn ω x' x ∧ G.conn ω x' y ∧ ¬G.conn ω x' y'} +
        bernProb p {ω | (G.conn ω x y' ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y) ∧
          (G.conn ω x' y ∧ ¬G.conn ω x' x ∧ ¬G.conn ω x' y')} :=
    bernProb_ite_decomp4 p _ _ _ _ _ fun ω => indicator_decomp_inter (G.conn ω) x x' y y'
  rw [d3, d1, d2] at key
  exact pair_core (bernProb_nonneg hp _) (bernProb_nonneg hp _) (bernProb_nonneg hp _)
    (bernProb_nonneg hp {ω | G.conn ω x y ∧ G.conn ω x y' ∧ ¬G.conn ω x x'})
    (bernProb_nonneg hp {ω | G.conn ω x' x ∧ G.conn ω x' y ∧ ¬G.conn ω x' y'})
    (bernProb_nonneg hp {ω | (G.conn ω x y' ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y) ∧
      (G.conn ω x' y ∧ ¬G.conn ω x' x ∧ ¬G.conn ω x' y')})
    (by rw [← d1]; exact bernProb_le_one hp _) (by rw [← d2]; exact bernProb_le_one hp _)
    (by linarith [key])

omit [DecidableEq V] [Finite V] in
/-- The defect event of a cross pair lies in `{x ≁ x'}`. -/
private theorem defect_le_left (hp : IsBias p) (x x' y y' : V) :
    bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'} +
      bernProb p {ω | G.conn ω x x'} ≤ 1 := by
  have h1 : bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'} ≤
      bernProb p {ω | ¬G.conn ω x x'} :=
    bernProb_mono hp fun ω h => h.2.1
  have h2 : bernProb p {ω | ¬G.conn ω x x'} = 1 - bernProb p {ω | G.conn ω x x'} :=
    bernProb_compl p {ω | G.conn ω x x'}
  linarith

omit [DecidableEq V] [Finite V] in
/-- The defect event of a cross pair lies in `{y ≁ y'}`, by transitivity. -/
private theorem defect_le_right (hp : IsBias p) (x x' y y' : V) :
    bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'} +
      bernProb p {ω | G.conn ω y y'} ≤ 1 := by
  have h1 : bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'} ≤
      bernProb p {ω | ¬G.conn ω y y'} :=
    bernProb_mono hp fun ω h => by
      intro hyy
      exact h.2.2 ((G.conn ω).trans' h.1 hyy)
  have h2 : bernProb p {ω | ¬G.conn ω y y'} = 1 - bernProb p {ω | G.conn ω y y'} :=
    bernProb_compl p {ω | G.conn ω y y'}
  linarith

omit [DecidableEq V] in
/-- **Covariance of two connection events and entropy.** In a bond network the covariance of
`a ∼ b` and `c ∼ d` is at most `65 / 64` times the sum of `δ log (1 / δ)` over the probabilities
`δ` that one of `a`, `b` is joined to one of `c`, `d` and to neither of the two other vertices. The
vertices need not be distinct. -/
theorem bernCov_conn_conn_le_entropy (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    let η : V → V → V → V → ℝ := fun x x' y y' =>
      bernProb p {ω | G.conn ω x y ∧ ¬G.conn ω x x' ∧ ¬G.conn ω x y'}
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      65 / 64 * (negMulLog (η a b c d) + negMulLog (η a b d c) + negMulLog (η b a c d) +
        negMulLog (η b a d c)) := by
  classical
  dsimp only
  have hcomm : ∀ u w : V, {ω | G.conn ω u w} = {ω | G.conn ω w u} := fun u w => by
    ext ω
    exact ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩
  have h1 := G.bernCov_le_pair hG hp a b c d
  have h2 := G.bernCov_le_pair hG hp a b d c
  have h3 := G.bernCov_le_pair hG hp b a c d
  have h4 := G.bernCov_le_pair hG hp b a d c
  dsimp only at h1 h2 h3 h4
  rw [hcomm d c] at h2
  rw [hcomm b a] at h3
  rw [hcomm b a, hcomm d c] at h4
  rw [bernCov_indicator_one] at h1 h2 h3 h4
  have D1L := defect_le_left G hp a b c d
  have D1R := defect_le_right G hp a b c d
  have D2L := defect_le_left G hp a b d c
  have D2R := defect_le_right G hp a b d c
  have D3L := defect_le_left G hp b a c d
  have D3R := defect_le_right G hp b a c d
  have D4L := defect_le_left G hp b a d c
  have D4R := defect_le_right G hp b a d c
  rw [hcomm d c] at D2R D4R
  rw [hcomm b a] at D3L D4L
  have hAB1 : bernProb p ({ω | G.conn ω a b} ∩ {ω | G.conn ω c d}) ≤
      bernProb p {ω | G.conn ω a b} :=
    bernProb_mono hp Set.inter_subset_left
  have hAB2 : bernProb p ({ω | G.conn ω a b} ∩ {ω | G.conn ω c d}) ≤
      bernProb p {ω | G.conn ω c d} :=
    bernProb_mono hp Set.inter_subset_right
  rw [bernCov_indicator_one]
  refine two_pair_scalar (α := bernProb p {ω | G.conn ω a b})
    (β := bernProb p {ω | G.conn ω c d}) (bernProb_nonneg hp _) (bernProb_nonneg hp _)
    ?_ ?_ ?_ ?_ <;> try linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro δ (rfl | rfl | rfl | rfl) <;> exact ⟨bernProb_nonneg hp _, by linarith, by linarith⟩

end Network

end Percolation
