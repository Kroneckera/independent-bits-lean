/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.EfronStein
public import Percolation.Giant.Merger
public import Percolation.Network.SpanningForest

/-!
# The largest clusters in forests and networks of bounded cycle rank

Outline: `GUIDE.md` §8.4.

Let `G` be a bond network in which every component has cycle rank at most `b`, and let `w ≥ 0` be
a weight with total `W`. Then
`Var S_k ≤ E [L_{k+1} ((1 + b / 2) W - L₁)]` for every bias vector
(`Network.IsBond.bernCov_topMass_le_of_cycleRank_le`); for a probability weight this is
`Var S_k ≤ E [L_{k+1} (1 - L₁ + b / 2)]`, and for a forest `Var S_k ≤ E L_{k+1}`.

The proof applies the Efron–Stein inequality with the closed edges
(`BernoulliCube.bernCov_self_le_sum_closed`). Opening a closed edge between clusters of masses
`x` and `y` raises `S_k` by `Δ` with `0 ≤ Δ ≤ min {x, y, L_{k+1}}`, so `Δ² ≤ L_{k+1} Δ`, and the
rest is a deterministic bound for one configuration (`Network.IsBond.sum_le_of_cycleRank_le`): the
increments of the closed edges add up to at most `(1 + b / 2) W - L₁`. In each component choose a
root cluster, the largest cluster in its own component. Every other cluster takes a closed edge to
another cluster (`Network.IsBond.exists_closed_forest`); these edges are charged to the
clusters and give at most `W - L₁`. The other closed edges between different clusters are at most
`b` per component, and each is charged half the mass of its component.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] {G : Network V E}

/-! ### The deterministic bound for one configuration -/

open Classical in
/-- The mass of the cluster of a member of an open hyperedge `e`: the weight of the vertices
whose cluster meets `e`. -/
theorem mass_conn_eq_sum_not_disjoint (w : V → ℝ) {ω : E → Bool} {e : E} (he : ω e = true)
    {x : V} (hx : x ∈ G.members e) : (G.conn ω).mass w {x} =
      ∑ v with ¬Disjoint (G.members e) (G.cluster ω {v}), w v := by
  classical
  rw [Setoid.mass_def]
  simp only [Finset.mem_singleton, exists_eq_left]
  refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
  rw [not_disjoint_iff]
  constructor
  · exact fun h => ⟨x, hx, mem_cluster_singleton.2 ((G.conn ω).symm' h)⟩
  · rintro ⟨y, hy, hyc⟩
    exact (G.conn ω).trans' (conn_of_mem_members he hx hy)
      ((G.conn ω).symm' (mem_cluster_singleton.1 hyc))

open Classical in
/-- **Charging the hyperedges to their components.** If every component meets at most `b`
hyperedges of `Y`, then charging every hyperedge of `Y` the weight of its component costs at most
`b` times the total weight. -/
theorem sum_sum_not_disjoint_le {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {Y : Finset E} {b : ℕ}
    (hY : ∀ v, #(Y.filter fun e => ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})) ≤ b) :
    ∑ e ∈ Y, ∑ v with ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v}), w v ≤
      b * ∑ v, w v := by
  have h : ∑ e ∈ Y, ∑ v with ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v}), w v =
      ∑ v, (#(Y.filter fun e => ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})) : ℝ) *
        w v := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [h, mul_sum]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hY v) (hw v)

variable [Fintype E]

/-- **Closed edges in a network of bounded cycle rank.** Let every component of a bond network
have cycle rank at most `b`, and let `c e` be at most the smaller mass of two different clusters
joined by the closed edge `e`, and at most `0` if `e` is closed inside one cluster. Then the sum of
`c` over the closed edges is at most `(1 + b / 2) W - L₁`, where `W` is the total weight. -/
theorem IsBond.sum_le_of_cycleRank_le (hG : G.IsBond) {b : ℕ} (hb : ∀ v, G.cycleRank v ≤ b)
    (ω : E → Bool) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {c : E → ℝ}
    (hc : ∀ e, ω e = false → ∀ x ∈ G.members e, ∀ y ∈ G.members e, ¬G.conn ω x y →
      c e ≤ min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y}))
    (hc₀ : ∀ e, ω e = false → (∀ x ∈ G.members e, ∀ y ∈ G.members e, G.conn ω x y) → c e ≤ 0) :
    ∑ e with ω e = false, c e ≤ (1 + b / 2) * ∑ v, w v - (G.conn ω).nthMass w 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Setoid.nthMass_one, le_antisymm ((Setoid.topMass_le_sum hw 1).trans_eq (by simp))
      (Setoid.topMass_nonneg 1), univ_eq_empty (α := V), sum_empty, mul_zero, sub_zero]
    exact sum_nonpos fun e he => hc₀ e (mem_filter.1 he).2 fun x => isEmptyElim x
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [univ_eq_empty (α := E), filter_empty, sum_empty, Setoid.nthMass_one]
    have h : (0 : ℝ) ≤ b / 2 * ∑ v, w v :=
      mul_nonneg (by positivity) (sum_nonneg fun v _ => hw v)
    linarith [Setoid.topMass_le_sum (r := G.conn ω) hw 1]
  set r := G.conn ω with hr
  -- the clusters outside the largest one take different closed edges
  obtain ⟨z, hz⟩ := Setoid.exists_mass_singleton_eq_nthMass_one (r := r) hw
  obtain ⟨R, φ, hzR, hinj, hR, hb'⟩ := hG.exists_closed_forest ω z
  have hA : ∑ e ∈ R.image φ, c e ≤ ∑ v, w v - r.nthMass w 1 := by
    rw [sum_image hinj]
    calc ∑ a ∈ R, c (φ a) ≤ ∑ a ∈ R, r.mass w {a.out} := sum_le_sum fun a ha => by
          obtain ⟨hcl, x, hx, y, hy, rfl, hxy⟩ := hR a ha
          rw [Setoid.mass_singleton_congr (Quotient.mk_out (s := r) x)]
          exact (hc _ hcl x hx y hy hxy).trans (min_le_left _ _)
      _ ≤ ∑ a ∈ univ.erase (Quotient.mk r z), r.mass w {a.out} :=
          sum_le_sum_of_subset_of_nonneg
            (fun a ha => mem_erase.2 ⟨fun h => hzR (h ▸ ha), mem_univ a⟩)
            fun a _ _ => Setoid.mass_nonneg hw _
      _ = ∑ v, w v - r.nthMass w 1 := by
          rw [sum_erase_eq_sub (mem_univ _), Setoid.sum_mass_out, ← hz,
            Setoid.mass_singleton_congr (Quotient.mk_out (s := r) z)]
  -- each of the other closed edges between different clusters pays half the mass of its component
  set Y : Finset E := {e | (ω e = false ∧ ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬r x y) ∧
    e ∉ R.image φ} with hY
  have hB : ∑ e ∈ Y, c e ≤ b / 2 * ∑ v, w v := by
    have hD (v : V) :
        #(Y.filter fun e => ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})) ≤ b := by
      rw [hY, filter_filter]
      simpa only [and_assoc] using (hb' v).trans (hb v)
    calc ∑ e ∈ Y, c e
        ≤ ∑ e ∈ Y, (∑ v with ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v}), w v) / 2 :=
          sum_le_sum fun e he => by
            obtain ⟨hcl, x, hx, y, hy, hxy⟩ := (mem_filter.1 he).2.1
            have hm := Setoid.mass_singleton_add_le hw
              (G.conn_mono fun e => Bool.le_true (ω e)) hxy (conn_of_mem_members rfl hx hy)
            rw [mass_conn_eq_sum_not_disjoint w (ω := fun _ => true) rfl hx] at hm
            linarith [hc e hcl x hx y hy hxy, min_le_left (r.mass w {x}) (r.mass w {y}),
              min_le_right (r.mass w {x}) (r.mass w {y})]
      _ ≤ b / 2 * ∑ v, w v := by
          rw [← sum_div, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (sum_sum_not_disjoint_le (G := G) hw hD) zero_le_two
  -- the remaining closed edges are closed inside one cluster
  have hsplit : ∑ e with ω e = false, c e ≤ ∑ e ∈ R.image φ, c e + ∑ e ∈ Y, c e := by
    rw [← sum_union (disjoint_left.2 fun e he heY => (mem_filter.1 heY).2.2 he)]
    have hsub : R.image φ ∪ Y ⊆ ({e | ω e = false} : Finset E) := union_subset
      (fun e he => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 he
        exact mem_filter.2 ⟨mem_univ _, (hR a ha).1⟩)
      fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1.1⟩
    rw [← sum_sdiff hsub, add_le_iff_nonpos_left]
    refine sum_nonpos fun e he => ?_
    obtain ⟨he, hn⟩ := mem_sdiff.1 he
    have hcl := (mem_filter.1 he).2
    rw [mem_union, not_or] at hn
    refine hc₀ e hcl fun x hx y hy => ?_
    by_contra hxy
    exact hn.2 (mem_filter.2 ⟨mem_univ _, ⟨hcl, x, hx, y, hy, hxy⟩, hn.1⟩)
  linarith

/-! ### Opening one closed edge -/

variable [DecidableEq E] {w : V → ℝ}

omit [Fintype E] in
/-- Opening a hyperedge does not lower `S_k`. -/
theorem topMass_le_topMass_update_true (hw : ∀ v, 0 ≤ w v) (ω : E → Bool) (e : E) (k : ℕ) :
    (G.conn ω).topMass w k ≤ (G.conn (Function.update ω e true)).topMass w k := by
  refine Setoid.topMass_mono hw (G.conn_mono fun i => ?_) le_rfl
  rcases eq_or_ne i e with rfl | h
  · simp
  · rw [Function.update_of_ne h]

omit [Fintype E] in
/-- **Merger bound**: opening a closed edge of a bond network that joins clusters of masses `x`
and `y` raises `S_k` by at most `min {x, y, L_{k+1}}`. -/
theorem IsBond.topMass_update_true_le (hG : G.IsBond) (hw : ∀ v, 0 ≤ w v) {ω : E → Bool} {e : E}
    {x y : V} (hx : x ∈ G.members e) (hy : y ∈ G.members e) (hxy : ¬G.conn ω x y) (k : ℕ) :
    (G.conn (Function.update ω e true)).topMass w k ≤ (G.conn ω).topMass w k +
      min (min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y})) ((G.conn ω).nthMass w (k + 1)) := by
  rw [hG.conn_update_true hx hy hxy]
  exact Setoid.topMass_sup_block_le hw k

/-! ### The variance of the top masses -/

/-- The Efron–Stein sum of `S_k` at one configuration of a bond network of cycle rank at most `b`
is at most `L_{k+1} ((1 + b / 2) W - L₁)`. -/
theorem IsBond.sum_ite_sq_le (hG : G.IsBond) {b : ℕ} (hb : ∀ v, G.cycleRank v ≤ b) {p : E → ℝ}
    (hp : IsBias p) (hw : ∀ v, 0 ≤ w v) (k : ℕ) (ω : E → Bool) :
    ∑ e, (if ω e then 0 else
      p e * ((G.conn (Function.update ω e true)).topMass w k - (G.conn ω).topMass w k) ^ 2) ≤
      (G.conn ω).nthMass w (k + 1) * ((1 + b / 2) * ∑ v, w v - (G.conn ω).nthMass w 1) := by
  set L := (G.conn ω).nthMass w (k + 1)
  set Δ : E → ℝ := fun e =>
    (G.conn (Function.update ω e true)).topMass w k - (G.conn ω).topMass w k with hΔ
  have hL : 0 ≤ L := Setoid.nthMass_nonneg hw _
  have hΔ0 : ∀ e, 0 ≤ Δ e := fun e => sub_nonneg.2 (topMass_le_topMass_update_true hw ω e k)
  have hΔrel : ∀ e, (∀ x ∈ G.members e, ∀ y ∈ G.members e, G.conn ω x y) → Δ e = 0 :=
    fun e h => by simp only [hΔ, G.conn_update_true_of_conn h, sub_self]
  have hΔL : ∀ e, Δ e ≤ L := fun e => by
    by_cases h : ∀ x ∈ G.members e, ∀ y ∈ G.members e, G.conn ω x y
    · rw [hΔrel e h]
      exact hL
    · push Not at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      have := hG.topMass_update_true_le hw hx hy hxy k
      have := min_le_right (min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y})) L
      simp only [hΔ]
      linarith
  have hsum := hG.sum_le_of_cycleRank_le hb ω hw (c := Δ)
    (fun e _ x hx y hy hxy => by
      have := hG.topMass_update_true_le hw hx hy hxy k
      have := min_le_left (min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y})) L
      simp only [hΔ]
      linarith)
    fun e _ h => (hΔrel e h).le
  calc ∑ e, (if ω e then 0 else p e * Δ e ^ 2) ≤ ∑ e with ω e = false, L * Δ e := by
        rw [sum_filter]
        refine sum_le_sum fun e _ => ?_
        cases h : ω e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc p e * Δ e ^ 2 ≤ 1 * Δ e ^ 2 :=
                mul_le_mul_of_nonneg_right (hp e).2 (sq_nonneg _)
            _ = Δ e * Δ e := by ring
            _ ≤ L * Δ e := mul_le_mul_of_nonneg_right (hΔL e) (hΔ0 e)
        · simp
    _ = L * ∑ e with ω e = false, Δ e := by rw [mul_sum]
    _ ≤ L * ((1 + b / 2) * ∑ v, w v - (G.conn ω).nthMass w 1) :=
        mul_le_mul_of_nonneg_left hsum hL

/-- **Variance of the top masses in a network of bounded cycle rank**: if every component of a
bond network has cycle rank at most `b`, then `Var S_k ≤ E [L_{k+1} ((1 + b / 2) W - L₁)]`, where
`W` is the total weight. -/
theorem IsBond.bernCov_topMass_le_of_cycleRank_le (hG : G.IsBond) {b : ℕ}
    (hb : ∀ v, G.cycleRank v ≤ b) {p : E → ℝ} (hp : IsBias p) (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      bernExp p fun ω =>
        (G.conn ω).nthMass w (k + 1) * ((1 + b / 2) * ∑ v, w v - (G.conn ω).nthMass w 1) := by
  refine (bernCov_self_le_sum_closed hp _).trans ?_
  rw [← bernExp_finset_sum]
  exact bernExp_mono hp fun ω => hG.sum_ite_sq_le hb hp hw k ω

/-- **Variance of the top masses in a network of bounded cycle rank**, for a probability weight:
`Var S_k ≤ E [L_{k+1} (1 - L₁ + b / 2)]`. -/
theorem IsBond.bernCov_topMass_le_of_cycleRank_le_of_isProbWeight (hG : G.IsBond) {b : ℕ}
    (hb : ∀ v, G.cycleRank v ≤ b) {p : E → ℝ} (hp : IsBias p) (hw : IsProbWeight w) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      bernExp p fun ω =>
        (G.conn ω).nthMass w (k + 1) * (1 - (G.conn ω).nthMass w 1 + b / 2) := by
  refine (hG.bernCov_topMass_le_of_cycleRank_le hb hp hw.nonneg k).trans_eq
    (bernExp_congr p fun ω => ?_)
  rw [hw.sum_eq_one]
  ring

/-- **Variance of the top masses in a forest**: `Var S_k ≤ E L_{k+1}`. -/
theorem IsBond.bernCov_topMass_le_bernExp_nthMass (hG : G.IsBond) (hb : ∀ v, G.cycleRank v = 0)
    {p : E → ℝ} (hp : IsBias p) (hw : IsProbWeight w) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      bernExp p fun ω => (G.conn ω).nthMass w (k + 1) := by
  refine (hG.bernCov_topMass_le_of_cycleRank_le_of_isProbWeight (b := 0) (fun v => (hb v).le) hp hw
    k).trans (bernExp_mono hp fun ω => ?_)
  refine mul_le_of_le_one_right (Setoid.nthMass_nonneg hw.nonneg _) ?_
  rw [Nat.cast_zero, zero_div, add_zero]
  exact sub_le_self _ (Setoid.nthMass_nonneg hw.nonneg 1)

end Percolation.Network
