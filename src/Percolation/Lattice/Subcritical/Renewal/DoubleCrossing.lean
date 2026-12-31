/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Slabs
public import Percolation.Lattice.Subcritical.Renewal.Travel
public import Percolation.Sharpness.Exploration

/-!
# Clusters that cross many slabs twice

Outline: `GUIDE.md` §12.12.

Let `r` be a height and suppose that `exp (a r(y)) τ(0, y) ≤ 1` for all `y`. A connection from the
lowest to the highest layer of a slab of thickness `L` has probability at most `exp (-a (L - 2))`.
If two different components of the cluster of `0` cross each of `j` slabs, then `2 j` such
connections occur disjointly, which costs `exp (-2 j a (L - 2))`: about twice as much as the tilt
`exp (a r(v))` gains on a cluster that crosses the slabs once.

`Height.clusterMass_isDouble_le` makes this precise. The union bound over the positions of the
connections is `Lattice.law_iUnion_boxAll_le`: the lowest points of the `2 j` components, in the
order of a walk through the cluster, have travel at most twice the number of its sites, and the
highest point of a component is close to its lowest point when the slab contains few sites of the
cluster.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice.Height

variable {d : ℕ} {r : Height d} {p : unitInterval} {L Q : ℕ} {A : Finset (Bond d)}

/-- The event that `u` is connected to the site `w` at distance at most `Q`, whose height is larger
by at least `L - 2`. -/
def crossEvent (r : Height d) (L Q : ℕ) (k : Site d × Site d) : Set (Bond d → Bool) :=
  {ω | supNorm (k.2 - k.1) ≤ Q ∧ (L : ℝ) - 2 ≤ r (k.2 - k.1) ∧ (network d).conn ω k.1 k.2}

/-- The crossings that start at one site have total probability at most
`(2 Q + 1) ^ d exp (-a (L - 2))`. -/
theorem tsum_law_crossEvent_le {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ y, Real.exp (a * r y) * twoPoint p 0 y ≤ 1) (L Q : ℕ) (u : Site d) :
    ∑' k : {k : Site d × Site d // k.1 = u}, law d p (r.crossEvent L Q k) ≤
      ENNReal.ofReal ((2 * Q + 1) ^ d * Real.exp (-(a * (L - 2)))) := by
  classical
  let e : Site d ≃ {k : Site d × Site d // k.1 = u} :=
    { toFun := fun y => ⟨(u, u + y), rfl⟩
      invFun := fun k => k.val.2 - u
      left_inv := fun y => by simp
      right_inv := by
        rintro ⟨⟨x, w⟩, rfl⟩
        simp }
  have hterm : ∀ y : Site d, law d p (r.crossEvent L Q (e y)) ≤
      if y ∈ box d Q then ENNReal.ofReal (Real.exp (-(a * (L - 2)))) else 0 := fun y => by
    by_cases hy : supNorm y ≤ Q ∧ (L : ℝ) - 2 ≤ r y
    · have hsub : r.crossEvent L Q (e y) ⊆ {ω | (network d).conn ω u (u + y)} := fun ω hω => hω.2.2
      rw [ite_eq_left (mem_box.2 hy.1)]
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal, ← twoPoint_def, twoPoint_eq_zero_sub, add_sub_cancel_left]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (le_div_iff₀' (Real.exp_pos _)).2 (h1 y)
      rw [one_div, ← Real.exp_neg] at h
      exact h.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hy.2 ha)))
    · have hempty : r.crossEvent L Q (e y) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
        hy ⟨by simpa [e] using hω.1, by simpa [e] using hω.2.1⟩
      rw [hempty, measure_empty]
      exact bot_le
  rw [← e.tsum_eq]
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_eq_sum (s := box d Q) fun y hy => ite_eq_right hy,
    Finset.sum_congr rfl fun y hy => ite_eq_left hy, Finset.sum_const, card_box, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by push_cast; rfl)

/-- The bonds of the component of `u` in the slab `i`. -/
noncomputable def componentBonds (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i : ℕ) (u : Site d) :
    Finset (Bond d) := by
  classical
  exact A.filter fun e => (network d).inside (r.slab L i) (onesPoint A) e = true ∧
    ∃ x ∈ (network d).members e, r.SlabConn L A i u x

/-- Membership in `componentBonds`. -/
theorem mem_componentBonds {i : ℕ} {u : Site d} {e : Bond d} :
    e ∈ r.componentBonds L A i u ↔ (network d).inside (r.slab L i) (onesPoint A) e = true ∧
      ∃ x ∈ (network d).members e, r.SlabConn L A i u x := by
  simp only [componentBonds, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => of_decide_eq_true (Network.inside_eq_true.1 h.1).1

/-- The bonds of the component of `u` certify the connection of `u` to every site of the
component. -/
theorem certifies_componentBonds {i : ℕ} {u w : Site d} (h : r.SlabConn L A i u w)
    {ω : Bond d → Bool} (hω : onesPoint A ≤ ω) :
    Certifies {ω | (network d).conn ω u w} (r.componentBonds L A i u) ω := fun ω' hω' =>
  Network.conn_of_forall_mem h fun e he x hx hux => by
    rw [hω' e (mem_componentBonds.2 ⟨he, x, hx, hux⟩)]
    exact Bool.le_iff_imp.1 (hω e) (Network.inside_eq_true.1 he).1

/-- Different components, in one slab or in two slabs, have no common bond. -/
theorem disjoint_componentBonds {i i' : ℕ} {u u' : Site d}
    (h : i ≠ i' ∨ i = i' ∧ ¬r.SlabConn L A i u u') :
    Disjoint (r.componentBonds L A i u) (r.componentBonds L A i' u') := by
  refine Finset.disjoint_left.2 fun e he he' => ?_
  obtain ⟨h1, x, hx, hux⟩ := mem_componentBonds.1 he
  obtain ⟨h1', x', hx', hux'⟩ := mem_componentBonds.1 he'
  rcases h with h | ⟨rfl, h⟩
  · exact Set.disjoint_left.1 (disjoint_slab h) ((Network.inside_eq_true.1 h1).2 hx)
      ((Network.inside_eq_true.1 h1').2 hx)
  · exact h (Setoid.trans' _ (Setoid.trans' _ hux (Network.conn_of_mem_members h1 hx hx'))
      (Setoid.symm' _ hux'))

/-- A component that crosses the slab certifies its crossing event. -/
theorem IsThrough.certifies_crossEvent {i : ℕ} {u w : Site d} (h : r.IsThrough L A i u w)
    (hQ : (r.slabSites L A i).card ≤ Q) {ω : Bond d → Bool} (hω : onesPoint A ≤ ω) :
    Certifies (r.crossEvent L Q (u, w)) (r.componentBonds L A i u) ω := by
  have h1 : r u < (i : ℕ) * L + 1 := by
    have h1 := Int.lt_floor_add_one (r u)
    rw [h.2.1] at h1
    exact_mod_cast h1
  have h2 : ((i : ℕ) + 1) * L - 1 ≤ r w := by
    have h2 := Int.floor_le (r w)
    rw [h.2.2.1] at h2
    exact_mod_cast h2
  refine fun ω' hω' => ⟨?_, ?_, certifies_componentBonds h.2.2.2 hω ω' hω'⟩
  · exact (supNorm_sub_le_of_slabConn h.2.2.2 h.1).trans hQ
  · rw [map_sub]
    linarith

/-- A set `M` of sites of a cluster with at most `n` sites can be listed with travel at most
`2 n`. -/
private theorem exists_marks_of_subset (hA : IsCluster 0 A) {n : ℕ}
    (hn : (clusterSites 0 A).card ≤ n) {ω : Bond d → Bool} (hω : ω ∈ clusterCylinder 0 A)
    {M : Finset (Site d)} (hM : M ⊆ clusterSites 0 A) : ∃ z : Fin M.card → Site d,
      Function.Injective z ∧ (∀ t, z t ∈ M) ∧ travel 0 (List.ofFn z) ≤ 2 * n := by
  obtain ⟨n', hn'⟩ : ∃ n', (clusterSites 0 A).card = n' + 1 :=
    Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨0, self_mem_clusterSites 0 A⟩)
  have hcl := cluster_eq_of_mem_clusterCylinder hA hω
  obtain ⟨l, -, hcard, hl, htr⟩ := exists_list_covering (ω := ω) (n := n') (by
    rw [hcl, Set.encard_coe_eq_coe_finsetCard, hn']
    exact_mod_cast le_rfl)
  have hlA : l.toFinset = clusterSites 0 A := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_coe.1 (hcl ▸ hl x (List.mem_toFinset.1 hx))) (by rw [hcard, hn'])
  obtain ⟨z, hz, hzM, hztr⟩ := exists_list_marks l (hM.trans_eq hlA.symm)
  exact ⟨z, hz, hzM, by omega⟩

/-- A cluster with at most `n` sites that crosses `j` slabs twice, with at most `Q` sites in each of
them, has `2 j` crossings that occur disjointly, at marks with travel at most `2 n`. -/
theorem exists_marks_crossEvent (hL : 0 < L) (hA : IsCluster 0 A) {n : ℕ}
    (hn : (clusterSites 0 A).card ≤ n) {I : Finset ℕ}
    (hI : ∀ i ∈ I, r.IsDouble L A i ∧ (r.slabSites L A i).card ≤ Q) {ω : Bond d → Bool}
    (hω : ω ∈ clusterCylinder 0 A) :
    ∃ k : Fin (2 * I.card) → Site d × Site d,
      travel 0 (List.ofFn (Prod.fst ∘ k)) ≤ 2 * n ∧ ω ∈ boxAll fun t => r.crossEvent L Q (k t) := by
  classical
  -- the two crossings of the slab `i`, numbered by `Bool`
  have hch : ∀ i : I, ∃ u w : Bool → Site d, (∀ b, r.IsThrough L A i (u b) (w b)) ∧
      ¬r.SlabConn L A i (u false) (u true) := fun i => by
    obtain ⟨u, w, u', w', h, h', hne⟩ := (hI i i.property).1
    exact ⟨fun b => bif b then u' else u, fun b => bif b then w' else w, by
      rintro (_ | _) <;> assumption, hne⟩
  choose u w hthr hne using hch
  have hneb : ∀ (i : I) (b b' : Bool), b ≠ b' → ¬r.SlabConn L A i (u i b) (u i b') := by
    intro i b b' hb hconn
    rcases b with _ | _ <;> rcases b' with _ | _
    · exact hb rfl
    · exact hne i hconn
    · exact hne i (Setoid.symm' _ hconn)
    · exact hb rfl
  have hinj : Function.Injective fun x : I × Bool => u x.1 x.2 := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ (h : u i b = u i' b')
    have hii : (i : ℕ) = i' := by
      have h1 := (hthr i b).2.1
      rw [h, (hthr i' b').2.1] at h1
      have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
      exact_mod_cast (mul_right_cancel₀ hL' h1).symm
    obtain rfl : i = i' := Subtype.ext hii
    by_cases hb : b = b'
    · rw [hb]
    · exact absurd (h ▸ Setoid.refl' _ _) (hneb i b b' hb)
  let M : Finset (Site d) := Finset.univ.image fun x : I × Bool => u x.1 x.2
  have hM : M.card = 2 * I.card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp [mul_comm]
  obtain ⟨z, hz, hzM, htr⟩ := exists_marks_of_subset hA hn hω (M := M) fun x hx => by
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hthr i b).1
  have hzx : ∀ t, ∃ x : I × Bool, u x.1 x.2 = z t := fun t => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hzM t)
    exact ⟨x, hx⟩
  choose x hx using hzx
  have hxinj : Function.Injective x := fun t t' h => hz (by rw [← hx, ← hx, h])
  rw [← hM]
  refine ⟨fun t => (z t, w (x t).1 (x t).2), htr, ?_⟩
  refine ⟨fun t => r.componentBonds L A (x t).1 (z t), fun t t' htt => ?_, fun t => ?_⟩
  · refine disjoint_componentBonds ?_
    rcases eq_or_ne (x t).1 (x t').1 with h | h
    · refine .inr ⟨congrArg Subtype.val h, ?_⟩
      have hb : (x t).2 ≠ (x t').2 := fun hb => hxinj.ne htt (Prod.ext h hb)
      rw [← hx t, ← hx t', ← h]
      exact hneb _ _ _ hb
    · exact .inl fun h' => h (Subtype.ext h')
  · have hthrt := hthr (x t).1 (x t).2
    rw [hx t] at hthrt
    exact hthrt.certifies_crossEvent (hI _ (x t).1.property).2
      (onesPoint_le_of_mem_clusterCylinder hω)

open Classical in
/-- **Clusters that cross `j` slabs twice.** Suppose that `exp (a r(y)) τ(0, y) ≤ 1` for all `y`.
The clusters of `0` with at most `n` sites that cross at least `j` of the slabs `0, …, m - 1` twice,
with at most `Q` sites in each of them, have total weight at most
`exp (2 n s) ((2 Q + 1) ^ d exp (-a (L - 2)) ∑ exp (-s ‖δ‖₁)) ^ (2 j)`, for every `s ≥ 0`. -/
theorem clusterMass_isDouble_le {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ y, Real.exp (a * r y) * twoPoint p 0 y ≤ 1) (hL : 0 < L) (Q m n j : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    clusterMass p (fun A => (clusterSites 0 A).card ≤ n ∧ j ≤ ((Finset.range m).filter fun i =>
        r.IsDouble L A i ∧ (r.slabSites L A i).card ≤ Q).card) ≤
      ENNReal.ofReal (Real.exp (s * (2 * n : ℕ))) * (stepSum d s *
        ENNReal.ofReal ((2 * Q + 1) ^ d * Real.exp (-(a * (L - 2))))) ^ (2 * j) := by
  refine le_trans (clusterMass_le_law fun A hA hP ω hω => ?_)
    (law_iUnion_boxAll_le (pos := Prod.fst) (U := r.crossEvent L Q)
      (tsum_law_crossEvent_le ha h1 L Q) hs (2 * j) (2 * n))
  obtain ⟨I, hI, rfl⟩ := Finset.exists_subset_card_eq hP.2
  exact exists_marks_crossEvent hL hA hP.1 (fun i hi => (Finset.mem_filter.1 (hI hi)).2) hω

end Percolation.Lattice.Height
