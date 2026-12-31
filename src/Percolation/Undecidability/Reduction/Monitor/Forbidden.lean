/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Reduction.Monitor.Polynomial
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# The forbidden event after gluing

A newly forbidden partition requires an isolated root in the second triple.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

namespace Monitor

/-- **The forbidden event forces the second fan onto `alone 0`.** If the restriction to `Fin n` of
the glued partition lies in `anchorForbiddenEvent a b` while `π₀` does not, then `σ₂ = alone 0`. -/
private theorem forbidden_sigma2 {n : ℕ} {a b u1 u2 : Fin n}
    (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hu12 : u1 ≠ u2)
    (π₀ : Setoid (Fin n)) (σ1 σ2 : Setoid (Fin 3))
    (hE : ((π₀.map Fin.castSucc ⊔
        σ1.map (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1))) ⊔
        σ2.map (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1))).comap
          Fin.castSucc ∈ anchorForbiddenEvent a b)
    (hπ : π₀ ∉ anchorForbiddenEvent a b) : σ2 = alone 0 := by
  classical
  simp only [mem_anchorForbiddenEvent, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hE hπ
  obtain ⟨hR, hsub, x, y, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hxy, hRxy⟩ := hE
  set m1 : Fin 3 → Fin (n + 1) := ![a.castSucc, u1.castSucc, Fin.last n] with hm1
  set m2 : Fin 3 → Fin (n + 1) := ![a.castSucc, u2.castSucc, Fin.last n] with hm2
  set Jn : Setoid (Fin (n + 1)) := (π₀.map Fin.castSucc ⊔ σ1.map m1) ⊔ σ2.map m2 with hJn
  have hle0 : π₀.map Fin.castSucc ≤ Jn := le_sup_left.trans le_sup_left
  have hle2 : σ2.map m2 ≤ Jn := le_sup_right
  have hJn0 : ∀ u v, π₀ u v → Jn u.castSucc v.castSucc := fun u v h =>
    Setoid.le_def.1 hle0 ((Setoid.gc_map_comap (f := Fin.castSucc)).le_u_l π₀ h)
  have hJn2 : ∀ i j, σ2 i j → Jn (m2 i) (m2 j) := fun i j h =>
    Setoid.le_def.1 hle2 ((Setoid.gc_map_comap (f := m2)).le_u_l σ2 h)
  -- a Prop-valued function constant on the generators is constant on the join
  have hker : ∀ g : Fin (n + 1) → Prop, (∀ u v, π₀ u v → g u.castSucc = g v.castSucc) →
      (∀ i j, σ1 i j → g (m1 i) = g (m1 j)) → (∀ i j, σ2 i j → g (m2 i) = g (m2 j)) →
      ∀ u v, Jn u v → g u = g v := by
    intro g h0 h1 h2
    have hle : Jn ≤ Setoid.ker g := by
      refine sup_le (sup_le ?_ ?_) ?_
      · exact Setoid.gc_map_comap.l_le fun u v h => h0 u v h
      · exact Setoid.gc_map_comap.l_le fun i j h => h1 i j h
      · exact Setoid.gc_map_comap.l_le fun i j h => h2 i j h
    exact fun u v huv => Setoid.le_def.1 hle huv
  -- Step A: `{a, b}` is a block of `π₀`
  have hA : π₀ a b := by
    by_contra hab0
    have hab0' : ¬ π₀ b a := fun h => hab0 (π₀.symm' h)
    let g : Fin (n + 1) → Prop := fun w => ∃ z : Fin n, w = z.castSucc ∧ π₀ b z
    have hgc : ∀ u : Fin n, g u.castSucc = π₀ b u := fun u => propext
      ⟨fun ⟨z, hz, hbz⟩ => by
        obtain rfl : u = z := Fin.castSucc_injective n hz
        exact hbz,
       fun h => ⟨u, rfl, h⟩⟩
    have hgl : ¬ g (Fin.last n) := fun ⟨z, hz, _⟩ => (Fin.castSucc_lt_last z).ne hz.symm
    have hu1 : ¬ π₀ b u1 := fun h => by
      rcases hsub u1 (Jn.trans' hR (hJn0 b u1 h)) with e | e
      · exact hau1 e.symm
      · exact hbu1 e.symm
    have hu2 : ¬ π₀ b u2 := fun h => by
      rcases hsub u2 (Jn.trans' hR (hJn0 b u2 h)) with e | e
      · exact hau2 e.symm
      · exact hbu2 e.symm
    have hn1 : ∀ i, ¬ g (m1 i) := by
      intro i
      fin_cases i
      · change ¬ g a.castSucc
        rw [hgc a]
        exact hab0'
      · change ¬ g u1.castSucc
        rw [hgc u1]
        exact hu1
      · exact hgl
    have hn2 : ∀ i, ¬ g (m2 i) := by
      intro i
      fin_cases i
      · change ¬ g a.castSucc
        rw [hgc a]
        exact hab0'
      · change ¬ g u2.castSucc
        rw [hgc u2]
        exact hu2
      · exact hgl
    have h0 : ∀ u v, π₀ u v → g u.castSucc = g v.castSucc := fun u v h => by
      rw [hgc u, hgc v]
      exact propext ⟨fun h' => π₀.trans' h' h, fun h' => π₀.trans' h' (π₀.symm' h)⟩
    have hinv := hker g h0 (fun i j _ => (eq_false (hn1 i)).trans (eq_false (hn1 j)).symm)
      (fun i j _ => (eq_false (hn2 i)).trans (eq_false (hn2 j)).symm)
    have hgb : g b.castSucc := ⟨b, rfl, π₀.refl' b⟩
    have hga : g a.castSucc := by
      rw [hinv a.castSucc b.castSucc hR]
      exact hgb
    rw [hgc a] at hga
    exact hab0' hga
  -- Step B: the class of `a` in `π₀` is `{a, b}`
  have hB : ∀ z, π₀ a z → z = a ∨ z = b := fun z h => hsub z (hJn0 a z h)
  -- Step C: outside `{a, b}` the partition `π₀` has no nontrivial class
  have hsing : ∀ z w, z ≠ a → z ≠ b → π₀ z w → w = z := by
    intro z w hza hzb hzw
    by_contra hwz
    by_cases hwa : w = a
    · rw [hwa] at hzw
      rcases hB z (π₀.symm' hzw) with e | e
      · exact hza e
      · exact hzb e
    by_cases hwb : w = b
    · rw [hwb] at hzw
      rcases hB z (π₀.trans' hA (π₀.symm' hzw)) with e | e
      · exact hza e
      · exact hzb e
    exact hπ ⟨hA, hB, z, w, ⟨hza, hzb⟩, ⟨hwa, hwb⟩, fun h => hwz h.symm, hzw⟩
  -- Step D: a point outside `{a, b, u₁, u₂}` is alone in the join
  have hsingD : ∀ z, z ≠ a → z ≠ b → z ≠ u1 → z ≠ u2 → ∀ w, Jn z.castSucc w.castSucc → w = z := by
    intro z hza hzb hzu1 hzu2 w hzw
    let g : Fin (n + 1) → Prop := fun v => v = z.castSucc
    have h0 : ∀ u v, π₀ u v → g u.castSucc = g v.castSucc := by
      intro u v huv
      apply propext
      simp only [g, Fin.castSucc_inj]
      constructor
      · intro hu
        rw [hu] at huv
        exact hsing z v hza hzb huv
      · intro hv
        rw [hv] at huv
        exact hsing z u hza hzb (π₀.symm' huv)
    have hz1 : ∀ i, ¬ g (m1 i) := by
      intro i
      fin_cases i
      · exact fun h => hza (Fin.castSucc_injective _ h).symm
      · exact fun h => hzu1 (Fin.castSucc_injective _ h).symm
      · exact fun h => (Fin.castSucc_lt_last z).ne h.symm
    have hz2 : ∀ i, ¬ g (m2 i) := by
      intro i
      fin_cases i
      · exact fun h => hza (Fin.castSucc_injective _ h).symm
      · exact fun h => hzu2 (Fin.castSucc_injective _ h).symm
      · exact fun h => (Fin.castSucc_lt_last z).ne h.symm
    have hinv := hker g h0 (fun i j _ => (eq_false (hz1 i)).trans (eq_false (hz1 j)).symm)
      (fun i j _ => (eq_false (hz2 i)).trans (eq_false (hz2 j)).symm)
    have hgw : g w.castSucc := by
      rw [← hinv z.castSucc w.castSucc hzw]
    exact Fin.castSucc_injective n hgw
  -- the two points of the non-trivial pair are `u₁` and `u₂`
  have hxu : x = u1 ∨ x = u2 := by
    by_contra hcon
    exact hxy (hsingD x hx1 hx2 (fun h => hcon (Or.inl h)) (fun h => hcon (Or.inr h)) y
      hRxy).symm
  have hyu : y = u1 ∨ y = u2 := by
    by_contra hcon
    exact hxy (hsingD y hy1 hy2 (fun h => hcon (Or.inl h)) (fun h => hcon (Or.inr h)) x
      (Jn.symm' hRxy))
  have hu12R : Jn u1.castSucc u2.castSucc := by
    rcases hxu with h | h <;> rcases hyu with h' | h'
    · exact absurd (h.trans h'.symm) hxy
    · exact h ▸ h' ▸ hRxy
    · exact Jn.symm' (h ▸ h' ▸ hRxy)
    · exact absurd (h.trans h'.symm) hxy
  -- Step E: `u₂` is joined to `last` in `σ₂`
  have hσ01 : ¬ σ2 0 1 := fun h => by
    rcases hsub u2 (hJn2 0 1 h) with e | e
    · exact hau2 e.symm
    · exact hbu2 e.symm
  have hσ12 : σ2 1 2 := by
    by_contra hσ
    let g : Fin (n + 1) → Prop := fun v => v = u2.castSucc
    have h0 : ∀ u v, π₀ u v → g u.castSucc = g v.castSucc := by
      intro u v huv
      apply propext
      simp only [g, Fin.castSucc_inj]
      constructor
      · intro hu
        rw [hu] at huv
        exact hsing u2 v (Ne.symm hau2) (Ne.symm hbu2) huv
      · intro hv
        rw [hv] at huv
        exact hsing u2 u (Ne.symm hau2) (Ne.symm hbu2) (π₀.symm' huv)
    have hn1 : ∀ i, ¬ g (m1 i) := by
      intro i
      fin_cases i
      · exact fun h => hau2 (Fin.castSucc_injective _ h)
      · exact fun h => hu12 (Fin.castSucc_injective _ h)
      · exact fun h => (Fin.castSucc_lt_last u2).ne h.symm
    have hn20 : ¬ g (m2 0) := fun h => hau2 (Fin.castSucc_injective _ h)
    have hn22 : ¬ g (m2 2) := fun h => (Fin.castSucc_lt_last u2).ne h.symm
    have hinv := hker g h0 (fun i j _ => (eq_false (hn1 i)).trans (eq_false (hn1 j)).symm)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd hij hσ01
          | exact absurd (σ2.symm' hij) hσ01
          | exact absurd hij hσ
          | exact absurd (σ2.symm' hij) hσ
          | exact (eq_false hn20).trans (eq_false hn22).symm
          | exact (eq_false hn22).trans (eq_false hn20).symm)
    have hgu : g u1.castSucc := by
      rw [hinv u1.castSucc u2.castSucc hu12R]
    exact hu12 (Fin.castSucc_injective _ hgu)
  exact (setoid_fin_three_eq_alone_iff (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide)).2 ⟨hσ12, hσ01⟩


/-- The mean of a function of the glued partition, as a sum over the three independent pieces. -/
private theorem lawComap_glue {n : ℕ} (μ₀ : Setoid (Fin n) → ℝ) (μ1 μ2 : Setoid (Fin 3) → ℝ)
    (m1 m2 : Fin 3 → Fin (n + 1)) (φ : Setoid (Fin n) → ℝ) :
    ∑ π, lawComap Fin.castSucc (lawJoin (lawJoin (lawMap Fin.castSucc μ₀) (lawMap m1 μ1))
        (lawMap m2 μ2)) π * φ π =
      ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 *
        φ (((π₀.map Fin.castSucc ⊔ σ1.map m1) ⊔ σ2.map m2).comap Fin.castSucc))) := by
  rw [sum_lawComap_mul, sum_lawJoin_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_lawJoin_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_lawMap_mul]
  refine Finset.sum_congr rfl fun π₀ _ => ?_
  rw [sum_lawMap_mul m1 μ1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ1 _ => ?_
  simp only [← Finset.mul_sum]
  rw [sum_lawMap_mul m2 μ2]

/-- **The forbidden-event probability of the glued law is at most `μ₂ (alone 0)`.** -/
theorem lawProb_glue_le {n : ℕ} {a b u1 u2 : Fin n}
    (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hu12 : u1 ≠ u2)
    {μ₀ : Setoid (Fin n) → ℝ} (hμ₀ : μ₀ ∈ bondLaws (Fin n))
    (hZ0 : μ₀ ∈ zeroFace (anchorForbiddenEvent a b))
    {μ1 μ2 : Setoid (Fin 3) → ℝ} (hμ1 : μ1 ∈ bondLaws (Fin 3)) (hμ2 : μ2 ∈ bondLaws (Fin 3)) :
    lawProb (lawComap Fin.castSucc (lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
        (lawMap (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ1))
        (lawMap (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ2)))
      (anchorForbiddenEvent a b) ≤ μ2 (alone 0) := by
  classical
  obtain ⟨hμ0n, hμ0s⟩ := bondClosure_subset_simplex (subset_closure hμ₀)
  obtain ⟨hμ1n, hμ1s⟩ := bondClosure_subset_simplex (subset_closure hμ1)
  obtain ⟨hμ2n, hμ2s⟩ := bondClosure_subset_simplex (subset_closure hμ2)
  set E := anchorForbiddenEvent a b with hE_def
  set m1 : Fin 3 → Fin (n + 1) := ![a.castSucc, u1.castSucc, Fin.last n] with hm1
  set m2 : Fin 3 → Fin (n + 1) := ![a.castSucc, u2.castSucc, Fin.last n] with hm2
  set φ : Setoid (Fin n) → ℝ := fun π => if π ∈ E then 1 else 0 with hφ
  have hφ' : ∀ π, φ π = if π ∈ E then (1 : ℝ) else 0 := fun π => rfl
  have hlaw : lawProb (lawComap Fin.castSucc (lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
        (lawMap m1 μ1)) (lawMap m2 μ2))) E =
      ∑ π, lawComap Fin.castSucc (lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
        (lawMap m1 μ1)) (lawMap m2 μ2)) π * φ π := by
    rw [lawProb_def]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : π ∈ E
    · simp [hφ', h]
    · simp [hφ', h]
  rw [hlaw, lawComap_glue μ₀ μ1 μ2 m1 m2 φ]
  -- pointwise bound from the structure of the forbidden event
  have hbd : ∀ (π₀ : Setoid (Fin n)) (σ1 σ2 : Setoid (Fin 3)),
      φ (((π₀.map Fin.castSucc ⊔ σ1.map m1) ⊔ σ2.map m2).comap Fin.castSucc) ≤
        (if π₀ ∈ E then (1 : ℝ) else 0) + (if σ2 = alone 0 then (1 : ℝ) else 0) := by
    intro π₀ σ1 σ2
    rw [hφ']
    by_cases h1 : π₀ ∈ E
    · rw [ite_eq_left h1]
      split_ifs <;> norm_num
    · rw [ite_eq_right h1, zero_add]
      by_cases hR : (((π₀.map Fin.castSucc ⊔ σ1.map m1) ⊔ σ2.map m2).comap Fin.castSucc) ∈ E
      · have hs := forbidden_sigma2 hau1 hau2 hbu1 hbu2 hu12 π₀ σ1 σ2 hR h1
        rw [ite_eq_left hR, ite_eq_left hs]
      · rw [ite_eq_right hR]
        split_ifs <;> norm_num
  have hzero : ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 *
      (if π₀ ∈ E then (1 : ℝ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun π₀ _ => ?_
    by_cases h : π₀ ∈ E
    · have hz : μ₀ π₀ = 0 := hZ0 π₀ h
      simp [ite_eq_left h, hz]
    · simp [ite_eq_right h]
  have hthird : ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 *
      (if σ2 = alone 0 then (1 : ℝ) else 0))) = μ2 (alone 0) := by
    have h1 : ∀ (π₀ : Setoid (Fin n)) (σ1 : Setoid (Fin 3)),
        ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 * (if σ2 = alone 0 then (1 : ℝ) else 0))) =
          μ₀ π₀ * μ1 σ1 * μ2 (alone 0) := by
      intro π₀ σ1
      rw [Finset.sum_eq_single (alone 0)]
      · rw [ite_eq_left rfl]
        ring
      · intro σ2 _ hne
        rw [ite_eq_right hne]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [h1]
    have h2 : ∑ π₀, ∑ σ1, μ₀ π₀ * μ1 σ1 = 1 := by
      rw [← Finset.sum_mul_sum, hμ0s, hμ1s, one_mul]
    calc ∑ π₀, ∑ σ1, μ₀ π₀ * μ1 σ1 * μ2 (alone 0)
        = (∑ π₀, ∑ σ1, μ₀ π₀ * μ1 σ1) * μ2 (alone 0) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun π₀ _ => by rw [Finset.sum_mul]
      _ = μ2 (alone 0) := by rw [h2, one_mul]
  calc ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 * φ
          (((π₀.map Fin.castSucc ⊔ σ1.map m1) ⊔ σ2.map m2).comap Fin.castSucc)))
      ≤ ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 * ((if π₀ ∈ E then (1 : ℝ) else 0) +
          (if σ2 = alone 0 then (1 : ℝ) else 0)))) :=
        Finset.sum_le_sum fun π₀ _ => Finset.sum_le_sum fun σ1 _ => Finset.sum_le_sum fun σ2 _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbd π₀ σ1 σ2) (hμ2n σ2)) (hμ1n σ1)) (hμ0n π₀)
    _ = ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 * (if π₀ ∈ E then (1 : ℝ) else 0))) +
          ∑ π₀, ∑ σ1, ∑ σ2, μ₀ π₀ * (μ1 σ1 * (μ2 σ2 *
            (if σ2 = alone 0 then (1 : ℝ) else 0))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun π₀ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ1 _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ2 _ => ?_
        ring
    _ = μ2 (alone 0) := by rw [hzero, hthird, zero_add]

end Monitor

end Percolation
