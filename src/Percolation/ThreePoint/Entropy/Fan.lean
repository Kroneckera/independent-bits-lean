/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Laws.Series

/-!
# The fan

The fan consists of a path with the vertices `v₀, …, v_{m+1}` and of one more vertex, the root,
which is joined to every vertex of the path by an edge, a *spoke*. As a network with three terminals
(`Network.fan m`) it has the root as the terminal `0` and the two ends of the path as the terminals
`1` and `2`. It is a gadget made of ordinary edges in which the state that joins `1` to `2` without
the root is much rarer than the surplus of the other states.

* `Network.termLaw_fan_succ_of_bias`: a longer fan arises from a shorter one by a series
  composition with one edge of the path and one spoke.
* `Network.termLaw_fan_alone_zero`, `Network.le_surplus_termLaw_fan`: **the fan with fair edges**.
  If the path has `n = m + 2` vertices, the probability `x` that the two ends are joined to each
  other and not to the root is `2 / 4 ^ n`, and
  `μ ⊤ * μ ⊥ - μ (alone 1) * μ (alone 2) ≥ (n / 3 - 1) * x` for the law `μ` of the partition of the
  terminals.

The source is the chapter on the bunk bed in the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Network

/-! ### The network -/

/-- The vertices of the path of the fan: its first vertex is the terminal `1`, its last vertex is
the terminal `2`, and the `m` vertices between them are hidden. -/
def fanVertex (m : ℕ) : Fin (m + 2) → Fin 3 ⊕ Fin m :=
  Fin.cases (.inl 1) (Fin.lastCases (.inl 2) .inr)

/-- The first vertex of the path. -/
@[simp]
theorem fanVertex_zero (m : ℕ) : fanVertex m 0 = .inl 1 :=
  rfl

/-- The hidden vertices of the path. -/
@[simp]
theorem fanVertex_succ_castSucc {m : ℕ} (i : Fin m) : fanVertex m i.castSucc.succ = .inr i := by
  simp [fanVertex]

/-- The hidden vertices of a longer path. -/
theorem fanVertex_castSucc_succ {m : ℕ} (i : Fin (m + 1)) :
    fanVertex (m + 1) i.succ.castSucc = .inr i := by
  rw [← Fin.succ_castSucc, fanVertex_succ_castSucc]

/-- The last vertex of the path. -/
@[simp]
theorem fanVertex_last (m : ℕ) : fanVertex m (Fin.last (m + 1)) = .inl 2 := by
  rw [← Fin.succ_last, fanVertex, Fin.cases_succ]
  exact Fin.lastCases_last

/-- The vertices of the path are different. -/
theorem fanVertex_injective (m : ℕ) : Function.Injective (fanVertex m) := by
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => induction j using Fin.lastCases <;> simp
  | succ i =>
    induction j using Fin.cases with
    | zero => induction i using Fin.lastCases <;> simp
    | succ j =>
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- The root is not on the path. -/
theorem fanVertex_ne_root {m : ℕ} (i : Fin (m + 2)) : fanVertex m i ≠ .inl 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ i => induction i using Fin.lastCases <;> simp

/-- **The fan** over a path with `m + 2` vertices: the spoke `.inl i` joins the root to the vertex
`i` of the path, and `.inr i` is the edge of the path between the vertices `i` and `i + 1`. -/
def fan (m : ℕ) : Network (Fin 3 ⊕ Fin m) (Fin (m + 2) ⊕ Fin (m + 1)) where
  members := Sum.elim (fun i => {.inl 0, fanVertex m i})
    fun i => {fanVertex m i.castSucc, fanVertex m i.succ}

/-- The ends of a spoke. -/
@[simp]
theorem members_fan_inl (m : ℕ) (i : Fin (m + 2)) :
    (fan m).members (.inl i) = {.inl 0, fanVertex m i} :=
  rfl

/-- The ends of an edge of the path. -/
@[simp]
theorem members_fan_inr (m : ℕ) (i : Fin (m + 1)) :
    (fan m).members (.inr i) = {fanVertex m i.castSucc, fanVertex m i.succ} :=
  rfl

/-- The fan is a bond network. -/
theorem isBond_fan (m : ℕ) : (fan m).IsBond :=
  Sum.forall.2 ⟨fun _ => card_le_two, fun _ => card_le_two⟩

/-! ### Adding one vertex to the path -/

/-- The vertices `0, 1, 3` of `Fin 4` are the terminals of the longer fan, and `2` is the last
vertex of the shorter one, which becomes hidden. -/
private def seriesVertex (m : ℕ) : Fin 4 ⊕ (Fin m ⊕ (Empty ⊕ Empty)) → Fin 3 ⊕ Fin (m + 1) :=
  Sum.elim ![.inl 0, .inl 1, .inr (Fin.last m), .inl 2]
    (Sum.elim (fun i => .inr i.castSucc) (Sum.elim Empty.elim Empty.elim))

private theorem seriesVertex_injective (m : ℕ) : Function.Injective (seriesVertex m) := by
  have h : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i => i.castSucc_lt_last.ne
  rintro (i | i | i | i) (j | j | j | j) hij
  · fin_cases i <;> fin_cases j <;> simp_all [seriesVertex]
  · fin_cases i <;> simp_all [seriesVertex, eq_comm]
  · exact j.elim
  · exact j.elim
  · fin_cases j <;> simp_all [seriesVertex]
  · simp_all [seriesVertex]
  all_goals first | exact i.elim | exact j.elim

/-- A vertex of the path of the shorter fan is a vertex of the path of the longer one. -/
private theorem seriesVertex_fanVertex (m : ℕ) (i : Fin (m + 2)) :
    seriesVertex m (Sum.map ![0, 1, 2] .inl (fanVertex m i)) =
      fanVertex (m + 1) i.castSucc := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [fanVertex_castSucc_succ, Fin.succ_last, fanVertex_last]
      rfl
    | cast i =>
      rw [fanVertex_castSucc_succ, fanVertex_succ_castSucc]
      rfl

/-- The edges of the shorter fan, the new edge of the path and the new spoke. -/
private def seriesEdge (m : ℕ) : (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ ((Empty ⊕ Unit) ⊕ (Empty ⊕ Unit)) →
    Fin (m + 3) ⊕ Fin (m + 2) :=
  Sum.elim (Sum.map Fin.castSucc Fin.castSucc)
    (Sum.elim (Sum.elim Empty.elim fun _ => .inr (Fin.last _))
      (Sum.elim Empty.elim fun _ => .inl (Fin.last _)))

private theorem seriesEdge_bijective (m : ℕ) : Function.Bijective (seriesEdge m) := by
  have hs : Function.Surjective (seriesEdge m) := by
    rintro (i | i)
    · induction i using Fin.lastCases with
      | last => exact ⟨.inr (.inr (.inr ())), rfl⟩
      | cast i => exact ⟨.inl (.inl i), rfl⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨.inr (.inl (.inr ())), rfl⟩
      | cast i => exact ⟨.inl (.inr i), rfl⟩
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hs, ?_⟩
  simp
  omega

/-- **One more vertex on the path.** Let the spokes be open with the probabilities `b i` and the
edges of the path with the probabilities `a i`. The law of the fan with one more vertex is the
series composition of the law of the fan with the last edge of the path and the last spoke. -/
theorem termLaw_fan_succ_of_bias (m : ℕ) (b : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ) :
    (fan (m + 1)).termLaw Sum.inl (Sum.elim b a) =
      lawSeries ((fan m).termLaw Sum.inl (Sum.elim (b ∘ Fin.castSucc) (a ∘ Fin.castSucc)))
        (twoEdgeLaw (a (Fin.last _)) (b (Fin.last _))) := by
  rw [lawSeries, twoEdgeLaw, ← termLaw_single, ← termLaw_single, ← termLaw_glue, lawMap_termLaw,
    lawMap_termLaw, ← termLaw_glue, lawComap_termLaw, ← termLaw_map _ (seriesVertex_injective m),
    ← termLaw_comp (fan (m + 1)) (Equiv.ofBijective _ (seriesEdge_bijective m))]
  have h1 : (Sum.inl : Fin 3 → Fin 3 ⊕ Fin (m + 1)) =
      seriesVertex m ∘ Sum.inl ∘ (![0, 1, 3] : Fin 3 → Fin 4) := by
    funext i
    fin_cases i <;> rfl
  rw [← h1]
  congr 1
  · refine Network.ext (funext ?_)
    rintro ((i | i) | ((i | i) | (i | i)))
    · simp [seriesEdge, glue, ← seriesVertex_fanVertex]
      rfl
    · simp [seriesEdge, glue, seriesVertex_fanVertex]
    · exact i.elim
    · have h : fanVertex (m + 1) (Fin.last (m + 1)).castSucc = .inr (Fin.last m) := by
        rw [← Fin.succ_last, fanVertex_castSucc_succ]
      simp [seriesEdge, glue, single, h]
      rfl
    · exact i.elim
    · simp [seriesEdge, glue, single]
      rfl
  · funext x
    rcases x with (i | i) | ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl, i.elim, rfl]

/-- One more vertex on the path, when all spokes are open with probability `b` and all edges of the
path with probability `a`. -/
theorem termLaw_fan_succ (m : ℕ) (a b : ℝ) :
    (fan (m + 1)).termLaw Sum.inl (Sum.elim (fun _ => b) fun _ => a) =
      lawSeries ((fan m).termLaw Sum.inl (Sum.elim (fun _ => b) fun _ => a)) (twoEdgeLaw a b) :=
  termLaw_fan_succ_of_bias m (fun _ => b) fun _ => a

/-- The fan over a path with two vertices is a triangle. -/
theorem termLaw_fan_zero (b : Fin 2 → ℝ) (a : Fin 1 → ℝ) :
    (fan 0).termLaw Sum.inl (Sum.elim b a) =
      lawJoin (hyperedgeLaw {0, 1} (b 0)) (twoEdgeLaw (a 0) (b 1)) := by
  let g : Fin 3 ⊕ (Empty ⊕ (Empty ⊕ Empty)) → Fin 3 ⊕ Fin 0 :=
    Sum.map id (Sum.elim Empty.elim (Sum.elim Empty.elim Empty.elim))
  have hg : Function.Injective g :=
    Sum.map_injective.2 ⟨Function.injective_id, Function.injective_of_subsingleton _⟩
  let e : (Empty ⊕ Unit) ⊕ ((Empty ⊕ Unit) ⊕ (Empty ⊕ Unit)) → Fin 2 ⊕ Fin 1 :=
    Sum.elim (Sum.elim Empty.elim fun _ => .inl 0)
      (Sum.elim (Sum.elim Empty.elim fun _ => .inr 0) (Sum.elim Empty.elim fun _ => .inl 1))
  have he : Function.Bijective e := by decide
  rw [twoEdgeLaw, ← termLaw_single, ← termLaw_single, ← termLaw_single, ← termLaw_glue,
    ← termLaw_glue, ← termLaw_map _ hg, ← termLaw_comp (fan 0) (Equiv.ofBijective _ he)]
  have h1 : (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 0) = g ∘ Sum.inl := rfl
  rw [← h1]
  congr 1
  · refine Network.ext (funext ?_)
    rintro ((i | i) | ((i | i) | (i | i)))
    exacts [i.elim, rfl, i.elim, rfl, i.elim, rfl]
  · funext x
    rcases x with (i | i) | ((i | i) | (i | i))
    exacts [i.elim, rfl, i.elim, rfl, i.elim, rfl]

/-- **The triangle**: its defect, the probabilities of the two connections with the root, and the
covariance of these connections. The edges `{0, 1}`, `{0, 2}`, `{1, 2}` are open with the
probabilities `b₀`, `b₁`, `a`. -/
theorem lawJoin_hyperedgeLaw_twoEdgeLaw (a b₀ b₁ : ℝ) :
    let μ := lawJoin (hyperedgeLaw ({0, 1} : Finset (Fin 3)) b₀) (twoEdgeLaw a b₁)
    μ (alone 0) = a * (1 - b₀) * (1 - b₁) ∧ connProb μ 0 1 = b₀ + (1 - b₀) * (a * b₁) ∧
      connProb μ 0 2 = b₁ + (1 - b₁) * (a * b₀) ∧
        rootCov μ 0 1 2 = b₀ * b₁ + a * (b₀ * (1 - b₁) + b₁ * (1 - b₀)) -
          (b₀ + (1 - b₀) * (a * b₁)) * (b₁ + (1 - b₁) * (a * b₀)) := by
  intro μ
  have hsum : ∑ π, μ π = 1 := by rw [sum_lawJoin, sum_hyperedgeLaw, sum_twoEdgeLaw, one_mul]
  obtain ⟨hb, h0, h1, h2, -⟩ := twoEdgeLaw_masses a b₁
  have hE : ∀ π : Setoid (Fin 3), hyperedgeLaw {0, 1} b₀ π =
      b₀ * (if alone 2 = π then 1 else 0) + (1 - b₀) * if ⊥ = π then 1 else 0 := fun π => by
    rw [hyperedgeLaw_apply, coe_pair, block_pair_fin_three (k := 2) (by decide) (by decide)
      (by decide)]
  have hne := fun i : Fin 3 => (alone_fin_three_ne_bot i).symm
  have mb : μ ⊥ = (1 - b₀) * ((1 - a) * (1 - b₁)) := by
    simp [μ, lawJoin_apply_bot, hb, hE, alone_fin_three_ne_bot]
  have m0 : μ (alone 0) = a * (1 - b₀) * (1 - b₁) := by
    simp only [μ, lawJoin_fin_three_alone, hb, h0, hE]
    simp [alone_fin_three_ne_bot, hne, alone_fin_three_injective.eq_iff]
    ring
  have m1 : μ (alone 1) = (1 - a) * (1 - b₀) * b₁ := by
    simp only [μ, lawJoin_fin_three_alone, hb, h1, hE]
    simp [alone_fin_three_ne_bot, hne, alone_fin_three_injective.eq_iff]
    ring
  have m2 : μ (alone 2) = (1 - a) * (1 - b₁) * b₀ := by
    simp only [μ, lawJoin_fin_three_alone, hb, h2, hE]
    simp [alone_fin_three_ne_bot, hne]
    ring
  rw [sum_setoid_fin_three, Fin.sum_univ_three, mb, m0, m1, m2] at hsum
  have mt : μ ⊤ = b₀ * b₁ + a * (b₀ * (1 - b₁) + b₁ * (1 - b₀)) := by linear_combination hsum
  have p1 : connProb μ 0 1 = b₀ + (1 - b₀) * (a * b₁) := by
    rw [connProb_zero_one, mt, m2]
    ring
  have p2 : connProb μ 0 2 = b₁ + (1 - b₁) * (a * b₀) := by
    rw [connProb_zero_two, mt, m1]
    ring
  exact ⟨m0, p1, p2, by rw [rootCov_def, p1, p2, mt]⟩

/-! ### Fair edges -/

/-- The surplus of the states of a gadget in terms of the root covariance. -/
theorem top_mul_bot_sub_eq {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) :
    μ ⊤ * μ ⊥ - μ (alone 1) * μ (alone 2) = rootCov μ 0 1 2 - μ ⊤ * μ (alone 0) := by
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hμ
  rw [rootCov_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  linear_combination μ ⊤ * hμ

/-- The law of the terminals of the fan with fair edges: the defect, the connection probability of
one end, and the covariance of the two connections with the root. -/
private theorem fan_bounds (m : ℕ) :
    (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 0) = 2 / 4 ^ (m + 2) ∧
      connProb ((fan m).termLaw Sum.inl fun _ => 1 / 2) 0 2 ≤ 2 / 3 ∧
        ((m : ℝ) + 2) / 3 * (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 0) ≤
          rootCov ((fan m).termLaw Sum.inl fun _ => 1 / 2) 0 1 2 := by
  have hconst : ∀ m : ℕ, (fun _ => 1 / 2 : Fin (m + 2) ⊕ Fin (m + 1) → ℝ) =
      Sum.elim (fun _ => 1 / 2) fun _ => 1 / 2 := fun m => (Sum.elim_lam_const_lam_const _).symm
  rw [hconst m]
  induction m with
  | zero =>
    obtain ⟨h0, -, h2, hv⟩ := lawJoin_hyperedgeLaw_twoEdgeLaw (1 / 2) (1 / 2) (1 / 2)
    rw [termLaw_fan_zero, h0, h2, hv]
    norm_num
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hsum := (fan m).sum_termLaw_eq_one Sum.inl (Sum.elim (fun _ => 1 / 2) fun _ => 1 / 2)
    have hδ : 0 ≤ (fan m).termLaw Sum.inl (Sum.elim (fun _ => 1 / 2) fun _ => 1 / 2) (alone 0) := by
      rw [ih1]
      positivity
    rw [termLaw_fan_succ, lawSeries_alone_zero, connProb_lawSeries_zero_two hsum,
      rootCov_lawSeries hsum (sum_twoEdgeLaw _ _), connProb_twoEdgeLaw_zero_two,
      twoEdgeLaw_alone_zero, connProb_twoEdgeLaw_zero_one, rootCov_twoEdgeLaw]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih1]
      field_simp
      ring
    · linarith
    · push_cast
      nlinarith [mul_nonneg hδ (sub_nonneg.2 ih2)]

/-- **The defect of the fan with fair edges.** The two ends of a path with `m + 2` vertices are
joined to each other and not to the root with probability `2 / 4 ^ (m + 2)`: all edges of the path
are open and all spokes are closed. -/
theorem termLaw_fan_alone_zero (m : ℕ) :
    (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 0) = 2 / 4 ^ (m + 2) :=
  (fan_bounds m).1

/-- **The surplus of the fan with fair edges.** Over a path with `n = m + 2` vertices it is at least
`n / 3 - 1` times the defect. -/
theorem le_surplus_termLaw_fan (m : ℕ) :
    (((m + 2 : ℕ) : ℝ) / 3 - 1) * (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 0) ≤
      (fan m).termLaw Sum.inl (fun _ => 1 / 2) ⊤ * (fan m).termLaw Sum.inl (fun _ => 1 / 2) ⊥ -
        (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 1) *
          (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 2) := by
  have hp : IsBias fun _ : Fin (m + 2) ⊕ Fin (m + 1) => (1 / 2 : ℝ) := fun _ => by norm_num
  have h := (fan_bounds m).2.2
  have h1 := mul_le_mul_of_nonneg_right ((fan m).termLaw_le_one Sum.inl hp ⊤)
    ((fan m).termLaw_nonneg Sum.inl hp (alone 0))
  rw [top_mul_bot_sub_eq ((fan m).sum_termLaw_eq_one Sum.inl _)]
  push_cast
  linarith

end Percolation.Network
