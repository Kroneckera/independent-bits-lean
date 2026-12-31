/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Fresh
public import BernoulliCube.Influence
public import Mathlib.Analysis.MeanInequalities
public import Percolation.Network.Cluster

/-!
# The total influence in series-parallel networks

`Network.IsSeriesParallel G a b F` says that the hyperedges in `F` form a series-parallel network
with the beginning `a` and the end `b`: a single edge between `a` and `b`, or two smaller
series-parallel networks in series or in parallel that have no other vertex in common.

`Network.IsSeriesParallel.sum_influence_le`: in a series-parallel network with `m` fair edges and
any other biases let `P = P(a ↔ b)`. Then the influences of the fair edges on `a ↔ b` sum to at most
`(4 P (1 - P)) ^ (2 / 3) m ^ (1 / 3) ≤ m ^ (1 / 3)`.

The proof is an induction over the construction. In series the connection probabilities `x`, `y` of
the parts are multiplied, and the sums `Σ₁`, `Σ₂` of the influences give `y Σ₁ + x Σ₂`; Hölder's
inequality with the exponents `3 / 2` and `3` and the identity
`1 - ξ² η² - η (1 - ξ²) - ξ (1 - η²) = (1 - ξ) (1 - η) (1 - ξ η)` give the bound. In parallel the
same holds for the probabilities of no connection.

Source: the chapter on influences of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The inequality for one step -/

/-- Hölder's inequality for two terms with the exponents `3 / 2` and `3`. -/
private theorem add_rpow_mul_rpow_le {a b m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hn : 0 ≤ n) : a ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ) + b ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) ≤
      (a + b) ^ (2 / 3 : ℝ) * (m + n) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq
    (f := ![a ^ (2 / 3 : ℝ), b ^ (2 / 3 : ℝ)]) (g := ![m ^ (1 / 3 : ℝ), n ^ (1 / 3 : ℝ)])
    (fun i _ => by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
    fun i _ => by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _
  have e1 {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x := by
    rw [← Real.rpow_mul hx]
    norm_num
  have e2 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = x := by
    rw [← Real.rpow_mul hx]
    norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1 ha, e1 hb, e2 hm,
    e2 hn] at h
  rwa [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at h

/-- **One step of the induction**: if `S₁ ≤ (4 x (1 - x)) ^ (2 / 3) m ^ (1 / 3)` and
`S₂ ≤ (4 y (1 - y)) ^ (2 / 3) n ^ (1 / 3)`, then
`y S₁ + x S₂ ≤ (4 x y (1 - x y)) ^ (2 / 3) (m + n) ^ (1 / 3)`. -/
private theorem mul_add_mul_le_rpow {x y m n S₁ S₂ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h₁ : S₁ ≤ (4 * x * (1 - x)) ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ))
    (h₂ : S₂ ≤ (4 * y * (1 - y)) ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ)) :
    y * S₁ + x * S₂ ≤ (4 * (x * y) * (1 - x * y)) ^ (2 / 3 : ℝ) * (m + n) ^ (1 / 3 : ℝ) := by
  obtain ⟨ξ, hξ0, rfl⟩ : ∃ ξ, 0 ≤ ξ ∧ ξ ^ 2 = x := ⟨√x, Real.sqrt_nonneg x, Real.sq_sqrt hx0⟩
  obtain ⟨η, hη0, rfl⟩ : ∃ η, 0 ≤ η ∧ η ^ 2 = y := ⟨√y, Real.sqrt_nonneg y, Real.sq_sqrt hy0⟩
  have hξ1 : ξ ≤ 1 := (pow_le_one_iff_of_nonneg hξ0 two_ne_zero).1 hx1
  have hη1 : η ≤ 1 := (pow_le_one_iff_of_nonneg hη0 two_ne_zero).1 hy1
  have hx' : 0 ≤ 4 * ξ ^ 2 * (1 - ξ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.2 hx1)
  have hy' : 0 ≤ 4 * η ^ 2 * (1 - η ^ 2) := mul_nonneg (by positivity) (sub_nonneg.2 hy1)
  have hcube {t : ℝ} (ht : 0 ≤ t) : (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, ← Real.rpow_natCast]
    norm_num
  have hpull {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
      (t ^ 3 * z) ^ (2 / 3 : ℝ) = t ^ 2 * z ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg ht 3) hz, hcube ht]
  calc η ^ 2 * S₁ + ξ ^ 2 * S₂
      ≤ η ^ 2 * ((4 * ξ ^ 2 * (1 - ξ ^ 2)) ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) +
          ξ ^ 2 * ((4 * η ^ 2 * (1 - η ^ 2)) ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ)) := by gcongr
    _ = (η ^ 3 * (4 * ξ ^ 2 * (1 - ξ ^ 2))) ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ) +
          (ξ ^ 3 * (4 * η ^ 2 * (1 - η ^ 2))) ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) := by
        rw [hpull hη0 hx', hpull hξ0 hy', ← mul_assoc, ← mul_assoc]
    _ ≤ (η ^ 3 * (4 * ξ ^ 2 * (1 - ξ ^ 2)) + ξ ^ 3 * (4 * η ^ 2 * (1 - η ^ 2))) ^ (2 / 3 : ℝ) *
          (m + n) ^ (1 / 3 : ℝ) :=
        add_rpow_mul_rpow_le (mul_nonneg (pow_nonneg hη0 3) hx')
          (mul_nonneg (pow_nonneg hξ0 3) hy') hm hn
    _ ≤ (4 * (ξ ^ 2 * η ^ 2) * (1 - ξ ^ 2 * η ^ 2)) ^ (2 / 3 : ℝ) * (m + n) ^ (1 / 3 : ℝ) := by
        gcongr
        have hξη : 0 ≤ (1 - ξ) * (1 - η) * (1 - ξ * η) :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 hξ1) (sub_nonneg.2 hη1))
            (sub_nonneg.2 ((mul_le_mul hξ1 hη1 hη0 zero_le_one).trans_eq (one_mul 1)))
        have h4 : 0 ≤ 4 * (ξ ^ 2 * η ^ 2) := by positivity
        linear_combination mul_nonneg h4 hξη

/-! ### Independent factors -/

section Bits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f g : (ι → Bool) → ℝ} {s t : Finset ι}

/-- The sum of the influences on a product of two independent factors, over the bits with the
property `q`. -/
private theorem sum_influence_mul_of_dependsOn (hst : Disjoint s t) (hf : DependsOn f s)
    (hg : DependsOn g t) (q : ι → Prop) [DecidablePred q] :
    ∑ i ∈ s ∪ t with q i, influence p (fun x => f x * g x) i =
      bernExp p g * ∑ i ∈ s with q i, influence p f i +
        bernExp p f * ∑ i ∈ t with q i, influence p g i := by
  rw [filter_union, sum_union (disjoint_filter_filter hst), mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi =>
    influence_mul_of_dependsOn p (disjoint_coe.2 hst) hf hg (mem_filter.1 hi).1)
      (sum_congr rfl fun i hi => ?_)
  simp only [mul_comm (f _)]
  exact influence_mul_of_dependsOn p (disjoint_coe.2 hst.symm) hg hf (mem_filter.1 hi).1

end Bits

/-! ### Series-parallel networks -/

namespace Network

variable {V E : Type*} (G : Network V E)

/-- **Series-parallel networks.** The hyperedges in `F` form a series-parallel network with the
beginning `a` and the end `b`: a single edge between two different vertices `a` and `b`; or two
smaller series-parallel networks in series, where the end of the first is the beginning of the
second; or two smaller ones in parallel, with the same beginning and the same end. The two smaller
networks have no other vertex in common. -/
inductive IsSeriesParallel [DecidableEq V] [DecidableEq E] : V → V → Finset E → Prop
  /-- A single edge. -/
  | edge {a b : V} {e : E} (hab : a ≠ b) (he : G.members e = {a, b}) : IsSeriesParallel a b {e}
  /-- Two networks in series. -/
  | series {a b c : V} {F₁ F₂ : Finset E} (h₁ : IsSeriesParallel a c F₁)
      (h₂ : IsSeriesParallel c b F₂) (hF : Disjoint F₁ F₂)
      (hV : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂, ∀ v ∈ G.members e₁, v ∈ G.members e₂ → v = c) :
      IsSeriesParallel a b (F₁ ∪ F₂)
  /-- Two networks in parallel. -/
  | parallel {a b : V} {F₁ F₂ : Finset E} (h₁ : IsSeriesParallel a b F₁)
      (h₂ : IsSeriesParallel a b F₂) (hF : Disjoint F₁ F₂)
      (hV : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂, ∀ v ∈ G.members e₁, v ∈ G.members e₂ → v = a ∨ v = b) :
      IsSeriesParallel a b (F₁ ∪ F₂)

variable [DecidableEq V] [DecidableEq E] {G} {a b c : V} {F F₁ F₂ : Finset E} {ω : E → Bool}

/-- The configuration in which the hyperedges outside `F` are closed. -/
private def maskOn (F : Finset E) (ω : E → Bool) : E → Bool := fun e => decide (e ∈ F) && ω e

omit [DecidableEq V] in
private theorem maskOn_eq_true {e : E} : maskOn F ω e = true ↔ e ∈ F ∧ ω e = true := by
  simp [maskOn]

omit [DecidableEq V] in
private theorem maskOn_mono (h : F₁ ⊆ F) : maskOn F₁ ω ≤ maskOn F ω := fun _ =>
  Bool.le_iff_imp.2 fun he => maskOn_eq_true.2 ⟨h (maskOn_eq_true.1 he).1, (maskOn_eq_true.1 he).2⟩

/-- The two ends of a series-parallel network are different, and each of them lies on an edge. -/
private theorem IsSeriesParallel.ends (h : G.IsSeriesParallel a b F) :
    a ≠ b ∧ (∃ e ∈ F, a ∈ G.members e) ∧ ∃ e ∈ F, b ∈ G.members e := by
  induction h with
  | edge hab he => exact ⟨hab, ⟨_, mem_singleton_self _, by simp [he]⟩, _, mem_singleton_self _,
      by simp [he]⟩
  | series _ _ _ hV ih₁ ih₂ =>
    obtain ⟨hac, ⟨e₁, he₁, ha⟩, -⟩ := ih₁
    obtain ⟨-, -, e₂, he₂, hb⟩ := ih₂
    refine ⟨?_, ⟨e₁, mem_union_left _ he₁, ha⟩, e₂, mem_union_right _ he₂, hb⟩
    rintro rfl
    exact hac (hV e₁ he₁ e₂ he₂ _ ha hb)
  | parallel _ _ _ _ ih₁ _ =>
    obtain ⟨hab, ⟨e₁, he₁, ha⟩, e₂, he₂, hb⟩ := ih₁
    exact ⟨hab, ⟨e₁, mem_union_left _ he₁, ha⟩, e₂, mem_union_left _ he₂, hb⟩

omit [DecidableEq V] in
/-- A vertex that is joined in `F` to another one lies on a hyperedge of `F`. -/
private theorem exists_mem_of_conn_maskOn {x y : V} (h : G.conn (maskOn F ω) x y) (hxy : x ≠ y) :
    ∃ e ∈ F, y ∈ G.members e := by
  obtain ⟨u, -, e, he, -, hy⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1
    (G.conn_iff_reflTransGen.1 h) |>.resolve_left hxy.symm
  exact ⟨e, (maskOn_eq_true.1 he).1, hy⟩

/-- In series the ends are joined exactly when both parts are connected. -/
private theorem conn_series_iff (h₁ : G.IsSeriesParallel a c F₁) (h₂ : G.IsSeriesParallel c b F₂)
    (hV : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂, ∀ v ∈ G.members e₁, v ∈ G.members e₂ → v = c) :
    G.conn (maskOn (F₁ ∪ F₂) ω) a b ↔ G.conn (maskOn F₁ ω) a c ∧ G.conn (maskOn F₂ ω) c b := by
  -- if a part does not join its end `z` to `c`, the cluster of `z` in this part is closed
  have key : ∀ {z y : V} {F F' : Finset E}, (∀ e₁ ∈ F, ∀ e₂ ∈ F', ∀ v ∈ G.members e₁,
      v ∈ G.members e₂ → v = c) → (∃ e ∈ F, z ∈ G.members e) → (∃ e ∈ F', y ∈ G.members e) →
      G.conn (maskOn (F ∪ F') ω) z y → G.conn (maskOn F ω) z c := by
    intro z y F F' hV hz hy h
    by_contra hzc
    -- the cluster of `z` meets only hyperedges of the part
    have hin : ∀ v, G.conn (maskOn F ω) z v → ∀ e ∈ F', v ∉ G.members e := fun v hv e he hve => by
      obtain ⟨e₁, he₁, hv₁⟩ : ∃ e ∈ F, v ∈ G.members e := by
        rcases eq_or_ne z v with rfl | hne
        exacts [hz, exists_mem_of_conn_maskOn hv hne]
      exact hzc (hV e₁ he₁ e he v hv₁ hve ▸ hv)
    have hyW : G.conn (maskOn F ω) z y := G.mem_of_conn (W := {v | G.conn (maskOn F ω) z v})
      (fun e he u hu huW v hv => by
        obtain ⟨heF, heω⟩ := maskOn_eq_true.1 he
        rcases mem_union.1 heF with heF | heF
        · exact Setoid.trans' _ huW (conn_of_mem_members (maskOn_eq_true.2 ⟨heF, heω⟩) hu hv)
        · exact absurd hu (hin u huW e heF)) h (Setoid.refl' (G.conn (maskOn F ω)) z)
    obtain ⟨e, he, hye⟩ := hy
    exact hin y hyW e he hye
  constructor
  · intro h
    refine ⟨key hV h₁.ends.2.1 h₂.ends.2.2 h, Setoid.symm' _ (key (y := a)
      (fun e₁ he₁ e₂ he₂ v hv₁ hv₂ => hV e₂ he₂ e₁ he₁ v hv₂ hv₁) h₂.ends.2.2 h₁.ends.2.1 ?_)⟩
    rw [union_comm]
    exact Setoid.symm' _ h
  · rintro ⟨h, h'⟩
    exact Setoid.trans' _ (G.conn_mono (maskOn_mono subset_union_left) h)
      (G.conn_mono (maskOn_mono subset_union_right) h')

/-- In parallel the ends are joined exactly when one of the parts is connected. -/
private theorem conn_parallel_iff
    (h₁ : G.IsSeriesParallel a b F₁) (h₂ : G.IsSeriesParallel a b F₂)
    (hV : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂, ∀ v ∈ G.members e₁, v ∈ G.members e₂ → v = a ∨ v = b) :
    G.conn (maskOn (F₁ ∪ F₂) ω) a b ↔ G.conn (maskOn F₁ ω) a b ∨ G.conn (maskOn F₂ ω) a b := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => G.conn_mono (maskOn_mono subset_union_left) h)
    fun h => G.conn_mono (maskOn_mono subset_union_right) h⟩
  by_contra! hno
  -- a step from the cluster of `a` in one part along a hyperedge of the other part
  have key : ∀ {F F' : Finset E}, (∀ e₁ ∈ F, ∀ e₂ ∈ F', ∀ v ∈ G.members e₁,
      v ∈ G.members e₂ → v = a ∨ v = b) → ¬G.conn (maskOn F' ω) a b →
      ∀ e ∈ F, ω e = true → ∀ u ∈ G.members e, G.conn (maskOn F' ω) a u →
        ∀ v ∈ G.members e, G.conn (maskOn F ω) a v := by
    intro F F' hV hno e he heω u hu hau v hv
    obtain rfl : a = u := by
      by_contra hne
      obtain ⟨e', he', hu'⟩ := exists_mem_of_conn_maskOn hau hne
      rcases hV e he e' he' u hu hu' with rfl | rfl
      exacts [hne rfl, hno hau]
    exact conn_of_mem_members (maskOn_eq_true.2 ⟨he, heω⟩) hu hv
  have hb : b ∈ {v | G.conn (maskOn F₁ ω) a v ∨ G.conn (maskOn F₂ ω) a v} :=
    G.mem_of_conn (fun e he u hu huW v hv => by
      obtain ⟨heF, heω⟩ := maskOn_eq_true.1 he
      rcases mem_union.1 heF with heF | heF
      · exact .inl (huW.elim (fun h => Setoid.trans' _ h
          (conn_of_mem_members (maskOn_eq_true.2 ⟨heF, heω⟩) hu hv))
          fun h => key hV hno.2 e heF heω u hu h v hv)
      · exact .inr (huW.elim (fun h => key (fun e₁ he₁ e₂ he₂ v hv₁ hv₂ =>
          hV e₂ he₂ e₁ he₁ v hv₂ hv₁) hno.1 e heF heω u hu h v hv)
          fun h => Setoid.trans' _ h
            (conn_of_mem_members (maskOn_eq_true.2 ⟨heF, heω⟩) hu hv))) h
      (.inl (Setoid.refl' (G.conn (maskOn F₁ ω)) a))
  exact hb.elim hno.1 hno.2

open Classical in
/-- The indicator of the event that `F` joins `a` and `b`. -/
private noncomputable def partInd (G : Network V E) (F : Finset E) (a b : V) (ω : E → Bool) : ℝ :=
  if G.conn (maskOn F ω) a b then 1 else 0

omit [DecidableEq V] in
private theorem partInd_of_conn (h : G.conn (maskOn F ω) a b) : G.partInd F a b ω = 1 :=
  ite_eq_left h

omit [DecidableEq V] in
private theorem partInd_of_not_conn (h : ¬G.conn (maskOn F ω) a b) : G.partInd F a b ω = 0 :=
  ite_eq_right h

omit [DecidableEq V] in
private theorem partInd_mem_Icc (ω : E → Bool) : 0 ≤ G.partInd F a b ω ∧ G.partInd F a b ω ≤ 1 := by
  by_cases h : G.conn (maskOn F ω) a b
  · rw [partInd_of_conn h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [partInd_of_not_conn h]
    exact ⟨le_rfl, zero_le_one⟩

omit [DecidableEq V] in
private theorem dependsOn_partInd : DependsOn (G.partInd F a b) F := fun ω ω' h => by
  have h : maskOn F ω = maskOn F ω' := funext fun e => by
    by_cases he : e ∈ F
    · simp [maskOn, h e he]
    · simp [maskOn, he]
  unfold partInd
  rw [h]

/-- The bound for the hyperedges of `F`, by induction over the construction. -/
private theorem IsSeriesParallel.sum_influence_partInd_le [Fintype E] {p : E → ℝ} (hp : IsBias p)
    (h : G.IsSeriesParallel a b F) :
    ∑ e ∈ F with p e = 1 / 2, influence p (G.partInd F a b) e ≤
      (4 * bernExp p (G.partInd F a b) * (1 - bernExp p (G.partInd F a b))) ^ (2 / 3 : ℝ) *
        (#{e ∈ F | p e = 1 / 2} : ℝ) ^ (1 / 3 : ℝ) := by
  have hE (F : Finset E) (a b : V) :
      0 ≤ bernExp p (G.partInd F a b) ∧ bernExp p (G.partInd F a b) ≤ 1 :=
    ⟨bernExp_nonneg hp fun ω => (partInd_mem_Icc ω).1,
      (bernExp_mono hp fun ω => (partInd_mem_Icc ω).2).trans_eq (bernExp_const p 1)⟩
  induction h with
  | @edge a b e hab he =>
    -- the single edge joins its ends exactly when it is open
    have hf (ω : E → Bool) : G.partInd {e} a b ω = if ω e = true then 1 else 0 := by
      by_cases h : ω e = true
      · rw [ite_eq_left h, partInd_of_conn (conn_of_mem_members
          (maskOn_eq_true.2 ⟨mem_singleton_self e, h⟩) (by simp [he]) (by simp [he]))]
      · rw [ite_eq_right h, partInd_of_not_conn fun h' => ?_]
        obtain ⟨u, -, e', he', -⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1
          (G.conn_iff_reflTransGen.1 h') |>.resolve_left hab.symm
        obtain ⟨h1, h2⟩ := maskOn_eq_true.1 he'
        exact h (mem_singleton.1 h1 ▸ h2)
    have hinf : influence p (G.partInd {e} a b) e = 1 := by
      simp only [influence_eq_sub, hf, Function.update_self, ite_true, Bool.false_eq_true,
        ite_false, bernExp_const, sub_zero]
    by_cases hpe : p e = 1 / 2
    · have hE1 : bernExp p (G.partInd {e} a b) = 1 / 2 := by
        have h := bernProb_forall_mem p {e}
        rw [prod_singleton, ← bernExp_ite_one] at h
        rw [← hpe, ← h]
        exact bernExp_congr p fun ω => (hf ω).trans (if_congr (by simp) rfl rfl)
      rw [filter_singleton, ite_eq_left hpe, sum_singleton, hinf, hE1, card_singleton,
        Nat.cast_one, Real.one_rpow, mul_one]
      norm_num
    · rw [filter_singleton, ite_eq_right hpe, sum_empty]
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_four (hE _ _ _).1)
        (sub_nonneg.2 (hE _ _ _).2)) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | @series a b c F₁ F₂ h₁ h₂ hF hV ih₁ ih₂ =>
    have hf : G.partInd (F₁ ∪ F₂) a b = fun ω => G.partInd F₁ a c ω * G.partInd F₂ c b ω := by
      funext ω
      have hiff := conn_series_iff (ω := ω) h₁ h₂ hV
      by_cases hc : G.conn (maskOn (F₁ ∪ F₂) ω) a b
      · rw [partInd_of_conn hc, partInd_of_conn (hiff.1 hc).1, partInd_of_conn (hiff.1 hc).2,
          one_mul]
      · rw [partInd_of_not_conn hc]
        rcases not_and_or.1 (mt hiff.2 hc) with h | h
        · rw [partInd_of_not_conn h, zero_mul]
        · rw [partInd_of_not_conn h, mul_zero]
    rw [hf, sum_influence_mul_of_dependsOn hF dependsOn_partInd dependsOn_partInd,
      bernExp_mul_of_dependsOn p (disjoint_coe.2 hF) dependsOn_partInd dependsOn_partInd,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hF), Nat.cast_add]
    exact mul_add_mul_le_rpow (hE _ _ _).1 (hE _ _ _).2 (hE _ _ _).1 (hE _ _ _).2
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ih₁ ih₂
  | @parallel a b F₁ F₂ h₁ h₂ hF hV ih₁ ih₂ =>
    -- the complements are multiplied
    have hf : (fun ω => 1 - G.partInd (F₁ ∪ F₂) a b ω) =
        fun ω => (1 - G.partInd F₁ a b ω) * (1 - G.partInd F₂ a b ω) := by
      funext ω
      have hiff := conn_parallel_iff (ω := ω) h₁ h₂ hV
      by_cases hc : G.conn (maskOn (F₁ ∪ F₂) ω) a b
      · rw [partInd_of_conn hc, sub_self]
        rcases hiff.1 hc with h | h
        · rw [partInd_of_conn h, sub_self, zero_mul]
        · rw [partInd_of_conn h, sub_self, mul_zero]
      · obtain ⟨h, h'⟩ := not_or.1 (mt hiff.2 hc)
        rw [partInd_of_not_conn hc, partInd_of_not_conn h, partInd_of_not_conn h', sub_zero,
          one_mul]
    have hd (F : Finset E) : DependsOn (fun ω => 1 - G.partInd F a b ω) (F : Set E) :=
      fun ω ω' h => congrArg (1 - ·) (dependsOn_partInd h)
    have hneg (F : Finset E) (e : E) : influence p (fun ω => 1 - G.partInd F a b ω) e =
        -influence p (G.partInd F a b) e := by
      simp only [influence_eq_sub, bernExp_sub]
      ring
    have hexp (F : Finset E) : bernExp p (fun ω => 1 - G.partInd F a b ω) =
        1 - bernExp p (G.partInd F a b) := by
      rw [bernExp_sub, bernExp_const]
    have hsum := sum_influence_mul_of_dependsOn (p := p) hF (hd F₁) (hd F₂) (p · = 1 / 2)
    have hprod := bernExp_mul_of_dependsOn p (disjoint_coe.2 hF) (hd F₁) (hd F₂)
    rw [← hf] at hsum hprod
    simp only [hneg, hexp, sum_neg_distrib, mul_neg, ← neg_add, neg_inj] at hsum hprod
    have hcompl (x : ℝ) : 4 * x * (1 - x) = 4 * (1 - x) * (1 - (1 - x)) := by ring
    rw [hcompl] at ih₁ ih₂ ⊢
    rw [hsum, hprod, filter_union, card_union_of_disjoint (disjoint_filter_filter hF),
      Nat.cast_add]
    exact mul_add_mul_le_rpow (sub_nonneg.2 (hE _ _ _).2) (sub_le_self _ (hE _ _ _).1)
      (sub_nonneg.2 (hE _ _ _).2) (sub_le_self _ (hE _ _ _).1) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) ih₁ ih₂

/-- **The total influence in a series-parallel network**: if `G` is series-parallel with the ends
`a` and `b`, `m` of its edges are fair, and `P = P(a ↔ b)`, then the influences of the fair edges on
`a ↔ b` sum to at most `(4 P (1 - P)) ^ (2 / 3) m ^ (1 / 3)`. The other edges may have any
probabilities. -/
theorem IsSeriesParallel.sum_influence_le [Fintype E] {p : E → ℝ} (hp : IsBias p)
    (h : G.IsSeriesParallel a b univ) :
    ∑ e with p e = 1 / 2, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
      (4 * bernProb p {ω | G.conn ω a b} * (1 - bernProb p {ω | G.conn ω a b})) ^ (2 / 3 : ℝ) *
        (#{e | p e = 1 / 2} : ℝ) ^ (1 / 3 : ℝ) := by
  have hf : G.partInd univ a b = {ω | G.conn ω a b}.indicator 1 := by
    funext ω
    have hω : maskOn univ ω = ω := funext fun e => by simp [maskOn]
    by_cases h : G.conn ω a b
    · rw [partInd_of_conn (by rwa [hω]), Set.indicator_of_mem (by exact h), Pi.one_apply]
    · rw [partInd_of_not_conn (by rwa [hω]), Set.indicator_of_notMem (by exact h)]
  have := h.sum_influence_partInd_le hp
  rwa [hf] at this

/-- The influences of the `m` fair edges of a series-parallel network on the connection of its ends
sum to at most `m ^ (1 / 3)`. -/
theorem IsSeriesParallel.sum_influence_le_rpow [Fintype E] {p : E → ℝ} (hp : IsBias p)
    (h : G.IsSeriesParallel a b univ) :
    ∑ e with p e = 1 / 2, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
      (#{e | p e = 1 / 2} : ℝ) ^ (1 / 3 : ℝ) := by
  refine (h.sum_influence_le hp).trans (mul_le_of_le_one_left
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_le_one ?_ ?_ (by norm_num)))
  · exact mul_nonneg (mul_nonneg zero_le_four (bernProb_nonneg hp _))
      (sub_nonneg.2 (bernProb_le_one hp _))
  · linear_combination sq_nonneg (2 * bernProb p {ω | G.conn ω a b} - 1)

end Network

end Percolation
