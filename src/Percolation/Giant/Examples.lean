/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ClosedCount
public import BernoulliCube.Variance
public import Percolation.Giant.PartitionMass

/-!
# The fair star: a lower bound for the masses of the largest clusters

Outline: `GUIDE.md` §8.4. Source: the fair-star lower bounds of the top-`k` masses (the star law
and the envelope).

* `Network.star ι`: the star with the center `none` and the leaves `some i`, one edge per leaf.
* `Network.star_topMass`: with equal weights `1 / (M + 1)` on the `M + 1` vertices,
  `S_k = 1 - (Q - k + 1)₊ / (M + 1)` for `k ≥ 1`, where `Q` is the number of closed edges.
* `Network.star_le_bernCov_topMass`: for the fair star with `M ≥ 2 k - 1` leaves,
  `E L_{k+1} ≤ 1 / (M + 1)` and `Var S_k ≥ M / (16 (M + 1)²)`.
* `Network.exists_star_le_bernCov_topMass`: the envelope: for `k ≥ 1` and `0 < t ≤ 1 / (k + 1)`
  the fair star with `max {2 k, ⌈1 / t⌉}` vertices has `E L_{k+1} ≤ t` and `Var S_k ≥ t / 64`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

/-! ### The fair star -/

/-- The star with the center `none` and the leaves `some i`: the edge `i` joins `none` and
`some i`. -/
def star (ι : Type*) [DecidableEq ι] : Network (Option ι) ι :=
  ⟨fun i => {none, some i}⟩

/-- The members of the edge `i` of the star. -/
@[simp]
theorem members_star {ι : Type*} [DecidableEq ι] (i : ι) :
    (star ι).members i = {none, some i} :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The clusters of the star: the center together with the leaves of the open edges, and single
leaves. -/
theorem star_conn_iff (ω : ι → Bool) {x y : Option ι} :
    (star ι).conn ω x y ↔
      x = y ∨ (∀ i, x = some i → ω i = true) ∧ (∀ i, y = some i → ω i = true) := by
  have hstep : ∀ {a b : Option ι}, (star ι).Joins ω a b →
      a = b ∨ (∀ i, a = some i → ω i = true) ∧ (∀ i, b = some i → ω i = true) := by
    rintro a b ⟨e, he, ha, hb⟩
    simp only [members_star, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hC : ∀ i, some e = some i → ω i = true := fun i h => by
      cases Option.some_injective _ h
      exact he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨(fun i h => by cases h), hC⟩
    · exact Or.inr ⟨hC, (fun i h => by cases h)⟩
    · exact Or.inl rfl
  have htrans : ∀ {a b c : Option ι},
      (a = b ∨ (∀ i, a = some i → ω i = true) ∧ (∀ i, b = some i → ω i = true)) →
      (b = c ∨ (∀ i, b = some i → ω i = true) ∧ (∀ i, c = some i → ω i = true)) →
      (a = c ∨ (∀ i, a = some i → ω i = true) ∧ (∀ i, c = some i → ω i = true)) := by
    rintro a b c (hab | ⟨hA, hB⟩) (hbc | ⟨hB', hC⟩)
    · exact Or.inl (hab.trans hbc)
    · subst hab
      exact Or.inr ⟨hB', hC⟩
    · subst hbc
      exact Or.inr ⟨hA, hB⟩
    · exact Or.inr ⟨hA, hC⟩
  constructor
  · intro h
    rw [Network.conn_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact htrans ih (hstep hbc)
  · rintro (rfl | ⟨hx, hy⟩)
    · exact ((star ι).conn ω).refl' _
    · have hxn : ∀ {z : Option ι}, (∀ i, z = some i → ω i = true) →
          Relation.ReflTransGen ((star ι).Joins ω) z none := by
        intro z hz
        cases z with
        | none => exact Relation.ReflTransGen.refl
        | some i =>
          exact Relation.ReflTransGen.single
            (show (star ι).Joins ω (some i) none from ⟨i, hz i rfl, by simp, by simp⟩)
      have hx' : (star ι).conn ω x none := (Network.conn_iff_reflTransGen _).2 (hxn hx)
      have hy' : (star ι).conn ω y none := (Network.conn_iff_reflTransGen _).2 (hxn hy)
      exact ((star ι).conn ω).trans' hx' (((star ι).conn ω).symm' hy')

/-- **The top masses of the star**: with equal weights `1 / (M + 1)` on its `M + 1` vertices,
`S_k = 1 - (Q - k + 1)₊ / (M + 1)` for `k ≥ 1`, where `Q` is the number of closed edges. -/
theorem star_topMass (ω : ι → Bool) {k : ℕ} (hk : 1 ≤ k) :
    ((star ι).conn ω).topMass (fun _ => 1 / (Fintype.card ι + 1 : ℝ)) k =
      1 - ((#{i | ω i = false} + 1 - k : ℕ) : ℝ) / (Fintype.card ι + 1) := by
  classical
  set r := (star ι).conn ω
  -- the center and the leaves of the closed edges represent the clusters
  set W : Finset (Option ι) := insertNone {i | ω i = false} with hW
  have hWcard : #W = #{i | ω i = false} + 1 := card_insertNone _
  have hnone {x : Option ι} (hx : x ∈ W) (h : ∀ i, x = some i → ω i = true) : x = none := by
    cases x with
    | none => rfl
    | some i => simp [hW, h i rfl] at hx
  have hrW {x y : Option ι} (hx : x ∈ W) (hy : y ∈ W) (h : r x y) : x = y := by
    rcases (star_conn_iff ω).1 h with h | ⟨h1, h2⟩
    exacts [h, (hnone hx h1).trans (hnone hy h2).symm]
  have hWr {v : Option ι} (hv : v ∉ W) : r none v := by
    refine (star_conn_iff ω).2 (.inr ⟨fun i h => (Option.some_ne_none i h.symm).elim, ?_⟩)
    rintro i rfl
    simpa [hW] using hv
  -- the mass of `U` is one minus the weight of the vertices whose clusters do not meet `U`
  have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hmass (U : Finset (Option ι)) : r.mass (fun _ => 1 / (Fintype.card ι + 1 : ℝ)) U =
      1 - (#{v | ¬∃ u ∈ U, r u v} : ℝ) / (Fintype.card ι + 1) := by
    have h := card_filter_add_card_filter_not (s := univ) fun v => ∃ u ∈ U, r u v
    rw [card_univ, Fintype.card_option] at h
    have h' : (#{v | ∃ u ∈ U, r u v} : ℝ) + #{v | ¬∃ u ∈ U, r u v} = Fintype.card ι + 1 := by
      exact_mod_cast h
    rw [Setoid.mass_def, sum_const, nsmul_eq_mul, eq_sub_iff_add_eq, mul_one_div, ← add_div, h',
      div_self hN.ne']
  refine le_antisymm (Setoid.topMass_le_iff.2 fun U hU => ?_) ?_
  · -- `U` meets the clusters of at most `#U` points of `W`
    have h1 : #{w ∈ W | ∃ u ∈ U, r u w} ≤ #U := by
      choose! f hf using fun w (hw : w ∈ W.filter fun w => ∃ u ∈ U, r u w) => (mem_filter.1 hw).2
      exact card_le_card_of_injOn f (fun w hw => (hf w hw).1) fun w hw w' hw' h =>
        hrW (mem_filter.1 hw).1 (mem_filter.1 hw').1
          (r.trans' (r.symm' (hf w hw).2) (h ▸ (hf w' hw').2))
    have h2 := card_filter_add_card_filter_not (s := W) fun w => ∃ u ∈ U, r u w
    have h3 : #{w ∈ W | ¬∃ u ∈ U, r u w} ≤ #{v | ¬∃ u ∈ U, r u v} :=
      card_le_card (filter_subset_filter _ (subset_univ W))
    rw [hmass]
    gcongr
    omega
  · -- the center and `k - 1` points of `W`, or all of `W`
    obtain ⟨U, hU, hUW, hUcard⟩ := exists_subsuperset_card_eq (s := {none}) (t := W)
      (n := min k #W) (by simp [hW]) (by rw [card_singleton]; omega) (min_le_right _ _)
    refine le_trans ?_ (Setoid.mass_le_topMass (hUcard.trans_le (min_le_left _ _)))
    have h : ({v | ¬∃ u ∈ U, r u v} : Finset (Option ι)) ⊆ W \ U := fun v hv => by
      have hv := (mem_filter.1 hv).2
      refine mem_sdiff.2 ⟨?_, fun hvU => hv ⟨v, hvU, r.refl' v⟩⟩
      by_contra hvW
      exact hv ⟨none, singleton_subset_iff.1 hU, hWr hvW⟩
    have h' := card_le_card h
    rw [card_sdiff_of_subset hUW, hUcard] at h'
    rw [hmass]
    gcongr
    omega

/-- The `(k + 1)`-th mass of the star is at most `1 / (M + 1)`. -/
theorem star_nthMass_le (ω : ι → Bool) {k : ℕ} (hk : 1 ≤ k) :
    ((star ι).conn ω).nthMass (fun _ => 1 / (Fintype.card ι + 1 : ℝ)) (k + 1) ≤
      1 / (Fintype.card ι + 1) := by
  rw [Setoid.nthMass_succ, star_topMass ω (by omega : 1 ≤ k + 1), star_topMass ω hk]
  generalize #{i | ω i = false} = Q
  have hab : Q + 1 - k ≤ Q + 1 - (k + 1) + 1 := by omega
  have hr := (Nat.cast_le (α := ℝ)).2 hab
  rw [Nat.cast_add, Nat.cast_one] at hr
  have key : (1 - ((Q + 1 - (k + 1) : ℕ) : ℝ) / (Fintype.card ι + 1 : ℝ)) -
      (1 - ((Q + 1 - k : ℕ) : ℝ) / (Fintype.card ι + 1 : ℝ)) =
      (((Q + 1 - k : ℕ) : ℝ) - ((Q + 1 - (k + 1) : ℕ) : ℝ)) /
        (Fintype.card ι + 1 : ℝ) := by
    ring
  rw [key]
  gcongr
  linarith

/-- **Variance of the fair star**: with `M ≥ 2 k - 1` leaves, `Var S_k ≥ M / (16 (M + 1)²)`. -/
theorem star_le_bernCov_topMass {k : ℕ} (hk : 1 ≤ k) (hM : 2 * k ≤ Fintype.card ι + 1) :
    (Fintype.card ι : ℝ) / (16 * (Fintype.card ι + 1) ^ 2) ≤
      bernCov (fun _ => 1 / 2)
        (fun ω => ((star ι).conn ω).topMass (fun _ => 1 / (Fintype.card ι + 1 : ℝ)) k)
        (fun ω => ((star ι).conn ω).topMass (fun _ => 1 / (Fintype.card ι + 1 : ℝ)) k) := by
  have hp : IsBias (fun _ : ι => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  set M : ℝ := (Fintype.card ι : ℝ)
  set D : (ι → Bool) → ℝ := fun ω => ((#{i | ω i = false} + 1 - k : ℕ) : ℝ)
  have hS : (fun ω => ((star ι).conn ω).topMass (fun _ => 1 / (M + 1)) k) =
      fun ω => (fun _ => (1 : ℝ)) ω + -(1 / (M + 1)) * D ω :=
    funext fun ω => by rw [star_topMass ω hk]; ring
  rw [hS, bernCov_affine, bernCov_const_left, bernCov_const_left, bernCov_const_right]
  have hM0 : 0 < M := by
    have : 0 < Fintype.card ι := by omega
    exact Nat.cast_pos.2 this
  have hCS := bernCov_sq_le_mul hp D fun ω => (#{i | ω i = false} : ℝ)
  have hQ : bernCov (fun _ => 1 / 2) (fun ω : ι → Bool => (#{i | ω i = false} : ℝ))
      (fun ω => (#{i | ω i = false} : ℝ)) = M / 4 := by
    rw [bernCov_card_closed, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hQ] at hCS
  have h1 : (M / 8) ^ 2 ≤ bernCov (fun _ => 1 / 2) D (fun ω => (#{i | ω i = false} : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_eight_le_bernCov_card_closed hM) 2
  have hDD : M / 16 ≤ bernCov (fun _ => 1 / 2) D D := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < M / 4)
    linarith
  have hN : 0 < M + 1 := by positivity
  calc M / (16 * (M + 1) ^ 2) = (1 / (M + 1)) ^ 2 * (M / 16) := by field_simp
    _ ≤ (1 / (M + 1)) ^ 2 * bernCov (fun _ => 1 / 2) D D := by gcongr
    _ = 0 + -(1 / (M + 1)) * 0 + -(1 / (M + 1)) * 0 +
          -(1 / (M + 1)) * -(1 / (M + 1)) * bernCov (fun _ => 1 / 2) D D := by ring

/-- **The variance of `S_k` can have the order of `E L_{k+1}`**: for `k ≥ 1` and
`0 < t ≤ 1 / (k + 1)`, the fair star with `max {2 k, ⌈1 / t⌉}` vertices has `E L_{k+1} ≤ t` and
`Var S_k ≥ t / 64`. -/
theorem exists_star_le_bernCov_topMass {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (hkt : (k + 1) * t ≤ 1) : ∃ M : ℕ,
    bernExp (fun _ => 1 / 2)
        (fun ω => ((star (Fin M)).conn ω).nthMass (fun _ => 1 / (M + 1 : ℝ)) (k + 1)) ≤ t ∧
      t / 64 ≤ bernCov (fun _ => 1 / 2)
        (fun ω => ((star (Fin M)).conn ω).topMass (fun _ => 1 / (M + 1 : ℝ)) k)
        (fun ω => ((star (Fin M)).conn ω).topMass (fun _ => 1 / (M + 1 : ℝ)) k) := by
  have ht1 : t ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ k + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2t : 2 * t ≤ (k + 1) * t := mul_le_mul_of_nonneg_right h2 ht.le
    linarith
  set N := max (2 * k) ⌈1 / t⌉₊ with hN
  have hN2 : 2 ≤ N := le_max_of_le_left (by omega)
  have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  have hNt : (N : ℝ) * t ≤ 2 := by
    rw [hN, Nat.cast_max, max_mul_of_nonneg _ _ ht.le, max_le_iff]
    constructor
    · have h := mul_le_mul_of_nonneg_left hkt zero_le_two
      push_cast at h ⊢
      linarith
    · have := Nat.ceil_lt_add_one (one_div_pos.2 ht).le
      have h2 : (⌈1 / t⌉₊ : ℝ) * t < (1 / t + 1) * t := mul_lt_mul_of_pos_right this ht
      rw [add_mul, one_div_mul_cancel ht.ne'] at h2
      linarith
  have htN : 1 ≤ (N : ℝ) * t := by
    have h1 : 1 / t ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ ht] at h1
    exact h1
  have hp : IsBias (fun _ : Fin (N - 1) => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  refine ⟨N - 1, ?_, ?_⟩
  · have h := fun ω => star_nthMass_le (ι := Fin (N - 1)) ω hk
    simp only [Fintype.card_fin] at h
    calc _ ≤ bernExp (fun _ => 1 / 2) (fun _ => 1 / (((N - 1 : ℕ) : ℝ) + 1)) := bernExp_mono hp h
      _ = 1 / (((N - 1 : ℕ) : ℝ) + 1) := bernExp_const _ _
      _ ≤ t := by
        rw [hcast, div_le_iff₀ (by positivity), mul_comm]
        exact htN
  · have h := star_le_bernCov_topMass (ι := Fin (N - 1)) hk (by simp only [Fintype.card_fin]; omega)
    simp only [Fintype.card_fin] at h
    refine le_trans ?_ h
    rw [hcast, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    calc t * (16 * (N : ℝ) ^ 2) = 16 * N * ((N : ℝ) * t) := by ring
      _ ≤ 16 * N * 2 := by gcongr
      _ ≤ (N - 1) * 64 := by linarith

end Percolation.Network
