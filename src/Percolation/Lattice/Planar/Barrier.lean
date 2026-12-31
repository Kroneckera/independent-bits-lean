/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Planar.Crossing
public import Percolation.Tools.Probability.ChainUnionBound

/-!
# Annuli that no open path crosses

Outline: `GUIDE.md` §12.15a.

An open path from the box of radius `n` around `c` to the outside of the box of radius `m` crosses
one of four rectangles with the sides `m - n` and `2 m` from one long side to the other. If this is
unlikely at one scale `j`, the two-point function decays exponentially at this scale: an open path
over a long distance leads through a chain of neighbouring tiles of side `j` with crossed annuli,
and annuli of tiles at distance at least `7` are independent.

* `BernoulliCube.bernMeasure_biInter_le_pow_of_coloring`: the probability that many events of finite
  range occur together.
* `Lattice.annulusCross`, `Lattice.mem_annulusCross_of_conn`,
  `Lattice.measureReal_annulusCross_le`: the crossing of an annulus.
* `Lattice.tile`, `Lattice.tileCross`: the tiles of side `j` and the crossings of their annuli.
* `Lattice.twoPoint_le_of_tileCross_le`: exponential decay from one scale.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory SimpleGraph

namespace BernoulliCube

/-- Events that depend on pairwise disjoint sets of bits: the probability that all of the events in
a finite set occur is at most the power of their common bound. -/
private theorem measureReal_biInter_le_pow_of_disjoint {ι I : Type*}
    (p : ι → unitInterval) {Z : I → Set (ι → Bool)} {D : I → Set ι} {q : ℝ}
    (hq : 0 ≤ q)
    (hm : ∀ i, MeasurableSet (Z i)) (hD : ∀ i, DependsOn (· ∈ Z i) (D i)) (S : Finset I)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hZ : ∀ i ∈ S, (bernMeasure p).real (Z i) ≤ q) :
    (bernMeasure p).real (⋂ i ∈ S, Z i) ≤ q ^ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j) := fun i hi j hj =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hdep : DependsOn (· ∈ ⋂ i ∈ S, Z i) (⋃ i ∈ S, D i) := fun ω ω' h => by
      simp only [Set.mem_iInter]
      exact propext <| forall₂_congr fun i hi =>
        Iff.of_eq (hD i fun e he => h e (Set.mem_iUnion₂.2 ⟨i, hi, he⟩))
    have hdisj_aS : Disjoint (D a) (⋃ i ∈ S, D i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi =>
        hdisj a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem ha, pow_succ',
      bernMeasure_inter_eq_mul_of_dependsOn p (hm a) (S.measurableSet_biInter fun i _ => hm i)
        (hD a) hdep hdisj_aS]
    exact mul_le_mul (hZ a (Finset.mem_insert_self a S))
      (ih hS fun i hi => hZ i (Finset.mem_insert_of_mem hi)) measureReal_nonneg hq

/-- Some colour class of a finite set `T` contains a proportional part of it: `#T` is at most the
number of colours times the size of a subset of `T` with one colour. -/
private theorem exists_subset_card_le_mul_of_color {I κ : Type*} [Fintype κ] (χ : I → κ)
    (T : Finset I) (hT : T.Nonempty) :
    ∃ T' ⊆ T, T.card ≤ Fintype.card κ * T'.card ∧
      ∀ i ∈ T', ∀ j ∈ T', χ i = χ j := by
  classical
  obtain ⟨t, ht⟩ := hT
  have : Nonempty κ := ⟨χ t⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset κ)
    (fun k => (T.filter fun i => χ i = k).card) Finset.univ_nonempty
  have hsum : T.card = ∑ k' : κ, (T.filter fun i => χ i = k').card :=
    Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ (χ i)
  refine ⟨T.filter fun i => χ i = k, Finset.filter_subset _ _, ?_, fun i hi j hj => ?_⟩
  · calc T.card = ∑ k' : κ, (T.filter fun i => χ i = k').card := hsum
      _ ≤ ∑ _k' : κ, (T.filter fun i => χ i = k).card :=
        Finset.sum_le_sum fun k' hk' => hk k' hk'
      _ = Fintype.card κ * (T.filter fun i => χ i = k).card := by simp
  · rw [Finset.mem_filter] at hi hj
    rw [hi.2, hj.2]

/-- **Events of finite range.** Let the event `Z i` depend on the bits in `D i`, and let the sites
be coloured such that different sites of one colour have disjoint sets `D i`. If every event has a
probability at most `δ ^ #κ`, where `κ` is the set of colours, then the events at a finite set `T`
of sites occur together with a probability at most `δ ^ #T`. -/
theorem bernMeasure_biInter_le_pow_of_coloring {ι I κ : Type*} [Fintype κ]
    (p : ι → unitInterval) {Z : I → Set (ι → Bool)} {D : I → Set ι} (χ : I → κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hm : ∀ i, MeasurableSet (Z i))
    (hD : ∀ i, DependsOn (· ∈ Z i) (D i))
    (hdisj : ∀ i j, i ≠ j → χ i = χ j → Disjoint (D i) (D j))
    (hZ : ∀ i, (bernMeasure p).real (Z i) ≤ δ ^ Fintype.card κ) (T : Finset I) :
    (bernMeasure p).real (⋂ i ∈ T, Z i) ≤ δ ^ #T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨T', hT'T, hcard, hcol⟩ := exists_subset_card_le_mul_of_color χ T hT
  calc (bernMeasure p).real (⋂ i ∈ T, Z i)
      ≤ (bernMeasure p).real (⋂ i ∈ T', Z i) :=
        measureReal_mono (Set.biInter_subset_biInter_left hT'T)
    _ ≤ (δ ^ Fintype.card κ) ^ #T' :=
        measureReal_biInter_le_pow_of_disjoint p (pow_nonneg hδ _) hm hD T'
          (fun i hi j hj hij => hdisj i j hij (hcol i hi j hj)) fun i _ => hZ i
    _ = δ ^ (Fintype.card κ * #T') := (pow_mul δ _ _).symm
    _ ≤ δ ^ #T := pow_le_pow_of_le_one hδ hδ₁ hcard

end BernoulliCube

namespace Percolation.Lattice

variable {p : unitInterval} {ω : Bond 2 → Bool} {c u v x y : Site 2} {j m n : ℕ}

/-- The event that one of the four rectangles that surround the box of radius `n` around `c` inside
the box of radius `m` is crossed by an open walk from its long inner side to its long outer
side. -/
def annulusCross (c : Site 2) (n m : ℕ) : Set (Bond 2 → Bool) :=
  planeHorizCross (c 0 + n) (c 1 - m) (m - n) (2 * m) ∪
    planeHorizCross (c 0 - m) (c 1 - m) (m - n) (2 * m) ∪
    (planeVertCross (c 0 - m) (c 1 + n) (2 * m) (m - n) ∪
      planeVertCross (c 0 - m) (c 1 - m) (2 * m) (m - n))

/-- The sites of the box of radius `m` around `c` have coordinates within `m` of those of `c`. -/
theorem coord_bounds_of_supNorm_le {c t : Site 2} {m : ℕ} (h : supNorm (t - c) ≤ m) :
    c 0 - m ≤ t 0 ∧ t 0 ≤ c 0 + m ∧ c 1 - m ≤ t 1 ∧ t 1 ≤ c 1 + m := by
  have h0 := (natAbs_le_supNorm (t - c) 0).trans h
  have h1 := (natAbs_le_supNorm (t - c) 1).trans h
  simp only [Pi.sub_apply] at h0 h1
  omega

/-- A site of a rectangle that lies in the box of radius `m` around `c` lies in the box. -/
private theorem supNorm_sub_le_of_mem_planeRect {c v : Site 2} {x₀ y₀ : ℤ} {W l m : ℕ}
    (hx : c 0 - m ≤ x₀) (hx' : x₀ + W ≤ c 0 + m) (hy : c 1 - m ≤ y₀)
    (hy' : y₀ + l ≤ c 1 + m)
    (hv : v ∈ planeRect x₀ y₀ W l) : supNorm (v - c) ≤ m := by
  rw [mem_planeRect] at hv
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hv
  refine supNorm_le_iff.2 fun i => ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp only [Pi.sub_apply] <;> omega

/-- Horizontal crossings of a rectangle in the box of radius `m` depend on the bonds in the box. -/
private theorem dependsOn_planeHorizCross_box {c : Site 2} {m : ℕ} {x₀ y₀ : ℤ} {W l : ℕ}
    (hbox : ∀ v ∈ planeRect x₀ y₀ W l, supNorm (v - c) ≤ m) :
    DependsOn (· ∈ planeHorizCross x₀ y₀ W l)
      {e | ∀ x ∈ (network 2).members e, supNorm (x - c) ≤ m} :=
  by
  refine DependsOn.mono ?_ (dependsOn_crossEvent (planeRect x₀ y₀ W l)
    {v ∈ planeRect x₀ y₀ W l | v 0 = x₀} {v ∈ planeRect x₀ y₀ W l | v 0 = x₀ + W})
  intro e he x hx
  exact hbox x (he (Finset.mem_coe.2 hx))

/-- Vertical crossings of a rectangle in the box of radius `m` depend on the bonds in the box. -/
private theorem dependsOn_planeVertCross_box {c : Site 2} {m : ℕ} {x₀ y₀ : ℤ} {W l : ℕ}
    (hbox : ∀ v ∈ planeRect x₀ y₀ W l, supNorm (v - c) ≤ m) :
    DependsOn (· ∈ planeVertCross x₀ y₀ W l)
      {e | ∀ x ∈ (network 2).members e, supNorm (x - c) ≤ m} :=
  by
  refine DependsOn.mono ?_ (dependsOn_crossEvent (planeRect x₀ y₀ W l)
    {v ∈ planeRect x₀ y₀ W l | v 1 = y₀} {v ∈ planeRect x₀ y₀ W l | v 1 = y₀ + l})
  intro e he x hx
  exact hbox x (he (Finset.mem_coe.2 hx))

/-- An event that is a union of two events depending on a set of bonds depends on that set. -/
private theorem dependsOn_union_of {A B : Set (Bond 2 → Bool)} {S : Set (Bond 2)}
    (hA : DependsOn (· ∈ A) S) (hB : DependsOn (· ∈ B) S) : DependsOn (· ∈ A ∪ B) S :=
  fun ω ω' h => by
    have h1 : (ω ∈ A) = (ω' ∈ A) := hA h
    have h2 : (ω ∈ B) = (ω' ∈ B) := hB h
    simp only [Set.mem_union, h1, h2]

/-- A connection from a site in the box of radius `m` around `c` to a site that is not in its
interior is realized, up to its first site on the boundary of the box, by an open walk in the box.
-/
theorem exists_isOpenWalk_box (h : (network 2).conn ω u v) (hu : supNorm (u - c) ≤ m)
    (hv : m ≤ supNorm (v - c)) : ∃ (z : Site 2) (w : (graph 2).Walk u z), IsOpenWalk ω w ∧
      (∀ t ∈ w.support, supNorm (t - c) ≤ m) ∧
      (z 0 = c 0 + m ∨ z 0 = c 0 - m ∨ z 1 = c 1 + m ∨ z 1 = c 1 - m) := by
  have hN : ∀ e, ∀ x ∈ (network 2).members e, ∀ y ∈ (network 2).members e,
      supNorm (y - c) ≤ supNorm (x - c) + 1 := fun e x hx y hy => by
    have h1 := supNorm_add_le (x - c) (y - x)
    rw [sub_add_sub_cancel'] at h1
    exact h1.trans (Nat.add_le_add_left (supNorm_sub_le_one_of_mem hx hy) _)
  obtain ⟨z, hz, hconn⟩ := Network.exists_conn_inside_of_le (N := fun x => supNorm (x - c))
    hN h hu hv
  obtain ⟨w, hS, hw⟩ :=
    exists_isOpenWalk_of_conn_inside (S := {t | supNorm (t - c) ≤ m}) hu hconn
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm (by norm_num : 0 < 2) (z - c)
  have hz' : supNorm (z - c) = m := hz
  refine ⟨z, w, hw, hS, ?_⟩
  rw [hz'] at hi
  simp only [Pi.sub_apply] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega

/-- A connection from the box of radius `n` to the outside of the box of radius `m` crosses the
annulus between them. -/
theorem mem_annulusCross_of_conn (hnm : n ≤ m) (h : (network 2).conn ω u v)
    (hu : supNorm (u - c) ≤ n) (hv : m ≤ supNorm (v - c)) : ω ∈ annulusCross c n m := by
  obtain ⟨z, w, hw, hbox, hz⟩ := exists_isOpenWalk_box h (hu.trans hnm) hv
  have hu' := coord_bounds_of_supNorm_le hu
  have hy : ∀ t ∈ w.support,
      c 0 - m ≤ t 0 ∧ t 0 ≤ c 0 + m ∧ c 1 - m ≤ t 1 ∧ t 1 ≤ c 1 + m :=
    fun t ht => coord_bounds_of_supNorm_le (hbox t ht)
  have hyr : ∀ t ∈ w.reverse.support,
      c 0 - m ≤ t 0 ∧ t 0 ≤ c 0 + m ∧ c 1 - m ≤ t 1 ∧ t 1 ≤ c 1 + m :=
    fun t ht => hy t (by simpa using ht)
  unfold annulusCross
  rcases hz with h0 | h0 | h1 | h1
  · exact Set.mem_union_left _ (Set.mem_union_left _ (mem_planeHorizCross_of_walk hw
      (by omega) (by omega) fun t ht => by have := hy t ht; omega))
  · exact Set.mem_union_left _ (Set.mem_union_right _ (mem_planeHorizCross_of_walk hw.reverse
      (by omega) (by omega) fun t ht => by have := hyr t ht; omega))
  · exact Set.mem_union_right _ (Set.mem_union_left _ (mem_planeVertCross_of_walk hw
      (by omega) (by omega) fun t ht => by have := hy t ht; omega))
  · exact Set.mem_union_right _ (Set.mem_union_right _ (mem_planeVertCross_of_walk hw.reverse
      (by omega) (by omega) fun t ht => by have := hyr t ht; omega))

/-- Crossings of an annulus are measurable. -/
theorem measurableSet_annulusCross (c : Site 2) (n m : ℕ) : MeasurableSet (annulusCross c n m) :=
  ((measurableSet_crossEvent ..).union (measurableSet_crossEvent ..)).union
    ((measurableSet_crossEvent ..).union (measurableSet_crossEvent ..))

/-- Crossings of an annulus depend on the bonds in the outer box. -/
theorem dependsOn_annulusCross (c : Site 2) (hnm : n ≤ m) :
    DependsOn (· ∈ annulusCross c n m)
      {e | ∀ x ∈ (network 2).members e, supNorm (x - c) ≤ m} := by
  unfold annulusCross
  exact dependsOn_union_of (dependsOn_union_of
    (dependsOn_planeHorizCross_box fun v hv => supNorm_sub_le_of_mem_planeRect
      (by omega) (by omega) (by omega) (by omega) hv)
    (dependsOn_planeHorizCross_box fun v hv => supNorm_sub_le_of_mem_planeRect
      (by omega) (by omega) (by omega) (by omega) hv))
    (dependsOn_union_of
      (dependsOn_planeVertCross_box fun v hv => supNorm_sub_le_of_mem_planeRect
        (by omega) (by omega) (by omega) (by omega) hv)
      (dependsOn_planeVertCross_box fun v hv => supNorm_sub_le_of_mem_planeRect
        (by omega) (by omega) (by omega) (by omega) hv))

/-- The union bound for the crossings of an annulus. -/
theorem measureReal_annulusCross_le (p : unitInterval) (c : Site 2) (n m : ℕ) :
    (law 2 p).real (annulusCross c n m) ≤ 4 * rectCrossProb p (m - n) (2 * m) := by
  unfold annulusCross
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
    (measureReal_union_le _ _)).trans ?_)
  simp only [measureReal_planeHorizCross, measureReal_planeVertCross]
  exact le_of_eq (by ring)

/-! ### Tiles -/

/-- The tile of side `j` that contains a site. -/
def tile (j : ℕ) (x : Site 2) : Site 2 := fun i => x i / j

/-- The event that the annulus between the radii `j - 1` and `3 j` around the corner of the tile `z`
of side `j` is crossed. -/
def tileCross (j : ℕ) (z : Site 2) : Set (Bond 2 → Bool) := annulusCross (j • z) (j - 1) (3 * j)

/-- A site is near the corner of its tile. -/
theorem supNorm_sub_nsmul_tile_le (hj : 1 ≤ j) (x : Site 2) :
    supNorm (x - j • tile j x) ≤ j - 1 := by
  have hjz : (0 : ℤ) < j := by omega
  rw [supNorm_le_iff]
  intro i
  have h := Int.emod_def (x i) (j : ℤ)
  have h1 := Int.emod_nonneg (x i) hjz.ne'
  have h2 := Int.emod_lt_of_pos (x i) hjz
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  dsimp only [tile]
  omega

/-- The quotient by a positive integer grows by at most one when the dividend grows by one. -/
private theorem ediv_succ_eq_or (n : ℤ) {q : ℤ} (hq : 0 < q) :
    (n + 1) / q = n / q ∨ (n + 1) / q = n / q + 1 := by
  have h : n + 1 = (n % q + 1) + q * (n / q) := by
    have := Int.mul_ediv_add_emod n q
    linarith
  have h1 := Int.emod_nonneg n hq.ne'
  have h2 := Int.emod_lt_of_pos n hq
  rw [h, Int.add_mul_ediv_left _ _ hq.ne']
  rcases lt_or_eq_of_le (Int.add_one_le_of_lt h2) with hlt | heq
  · left
    rw [Int.ediv_eq_zero_of_lt (by linarith) hlt, zero_add]
  · right
    rw [heq, Int.ediv_self hq.ne']
    ring

/-- Adding one coordinate step to a site leaves its tile or moves it by one step. -/
private theorem tile_add_step_or (hj : 1 ≤ j) (x : Site 2) (i : Fin 2) :
    tile j (x + step i) = tile j x ∨ tile j (x + step i) = tile j x + step i := by
  have hq : (0 : ℤ) < j := by omega
  fin_cases i
  · rcases ediv_succ_eq_or (x 0) hq with hd | hd
    · left; ext k; fin_cases k <;> simp [tile, step, hd]
    · right; ext k; fin_cases k <;> simp [tile, step, hd]
  · rcases ediv_succ_eq_or (x 1) hq with hd | hd
    · left; ext k; fin_cases k <;> simp [tile, step, hd]
    · right; ext k; fin_cases k <;> simp [tile, step, hd]

/-- The tiles of neighbours are equal or neighbours. -/
theorem tile_eq_or_adj (hj : 1 ≤ j) (h : (graph 2).Adj x y) :
    tile j x = tile j y ∨ (graph 2).Adj (tile j x) (tile j y) := by
  obtain ⟨i, rfl | rfl⟩ := graph_adj.1 h
  · rcases tile_add_step_or hj x i with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (by rw [h']; exact adj_add_step _ i)
  · rcases tile_add_step_or hj y i with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by rw [h']; exact (adj_add_step _ i).symm)

/-- Sites that agree modulo `7` in every coordinate and differ are at sup-norm distance `≥ 7`. -/
private theorem seven_le_supNorm_sub_of_ne {z w : Site 2} (hne : z ≠ w)
    (h : ∀ k : Fin 2, ((z k : ℤ) : ZMod 7) = ((w k : ℤ) : ZMod 7)) :
    7 ≤ supNorm (z - w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 7).1 (h i)
  refine le_trans ?_ (natAbs_le_supNorm (z - w) i)
  rw [Pi.sub_apply]
  push_cast at hdvd
  omega

/-- The `49` colours of pairs of residues modulo `7`. -/
private theorem card_colour : Fintype.card (Fin 2 → ZMod 7) = 49 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- If the crossings of the annuli have small probabilities, the annuli of a finite set of tiles are
crossed together with an exponentially small probability. -/
theorem measureReal_biInter_tileCross_le (hj : 1 ≤ j)
    (h : ∀ z, (law 2 p).real (tileCross j z) ≤ (1 / 16 : ℝ) ^ 49) (T : Finset (Site 2)) :
    (law 2 p).real (⋂ z ∈ T, tileCross j z) ≤ (1 / 16 : ℝ) ^ #T := by
  have hdisj : ∀ z w : Site 2, z ≠ w →
      (fun z k => ((z k : ℤ) : ZMod 7)) z = (fun z k => ((z k : ℤ) : ZMod 7)) w →
      Disjoint {e : Bond 2 | ∀ x ∈ (network 2).members e, supNorm (x - j • z) ≤ 3 * j}
        {e : Bond 2 | ∀ x ∈ (network 2).members e, supNorm (x - j • w) ≤ 3 * j} := by
    intro z w hne hc
    refine Set.disjoint_left.2 fun e he₁ he₂ => ?_
    have hz := he₁ e.1 (by simp [members_network])
    have hw := he₂ e.1 (by simp [members_network])
    have hsep := seven_le_supNorm_sub_of_ne hne (fun k => congrFun hc k)
    have htri := supNorm_sub_le (e.1 - j • w) (e.1 - j • z)
    rw [sub_sub_sub_cancel_left, ← smul_sub, supNorm_nsmul] at htri
    have hmul := Nat.mul_le_mul_left j hsep
    linarith
  have hdep : ∀ z : Site 2, DependsOn (· ∈ tileCross j z)
      {e : Bond 2 | ∀ x ∈ (network 2).members e, supNorm (x - j • z) ≤ 3 * j} :=
    fun z => dependsOn_annulusCross (j • z) (n := j - 1) (m := 3 * j) (by omega)
  have hZ : ∀ z : Site 2, (bernMeasure fun _ : Bond 2 => p).real (tileCross j z) ≤
      (1 / 16 : ℝ) ^ Fintype.card (Fin 2 → ZMod 7) := by
    intro z
    rw [card_colour, ← law_def 2 p]
    exact h z
  have key := bernMeasure_biInter_le_pow_of_coloring (fun _ : Bond 2 => p) (Z := tileCross j)
    (D := fun z => {e : Bond 2 | ∀ x ∈ (network 2).members e, supNorm (x - j • z) ≤ 3 * j})
    (fun z k => ((z k : ℤ) : ZMod 7)) (δ := 1 / 16) (by norm_num) (by norm_num)
    (fun z => measurableSet_annulusCross (j • z) (j - 1) (3 * j)) hdep hdisj hZ T
  rw [law_def 2 p]
  exact key

/-- An open connection over the distance `6 j` or more passes through crossed tiles only. -/
theorem mem_tileCross_of_conn (hj : 1 ≤ j) (h : (network 2).conn ω 0 v) (hv : 6 * j ≤ supNorm v)
    (hx : (network 2).conn ω 0 x) : ω ∈ tileCross j (tile j x) := by
  have hxc := supNorm_sub_nsmul_tile_le hj x
  have hx' : (network 2).conn ω x 0 := ((network 2).conn ω).symm' hx
  have hv' : (network 2).conn ω x v := ((network 2).conn ω).trans' hx' h
  unfold tileCross
  by_cases h0 : 3 * j ≤ supNorm (0 - j • tile j x)
  · exact mem_annulusCross_of_conn (by omega) hx' hxc h0
  by_cases hv0 : 3 * j ≤ supNorm (v - j • tile j x)
  · exact mem_annulusCross_of_conn (by omega) hv' hxc hv0
  exfalso
  have h1 := supNorm_sub_le (v - j • tile j x) (0 - j • tile j x)
  rw [sub_sub_sub_cancel_right, sub_zero] at h1
  omega

/-- The four sites adjacent to a site along the coordinate axes. -/
private def tileNbrs (u : Site 2) : Finset (Site 2) :=
  {u + step 0, u - step 0, u + step 1, u - step 1}

/-- The four neighbours of a site form a finite set of at most four sites. -/
private theorem card_tileNbrs_le (u : Site 2) : (tileNbrs u).card ≤ 4 :=
  Finset.card_le_four

/-- A neighbour of a site is one of its four tile-neighbours. -/
private theorem mem_tileNbrs_of_adj {u v : Site 2} (h : (graph 2).Adj u v) : v ∈ tileNbrs u := by
  obtain ⟨i, hi | hi⟩ := graph_adj.1 h
  · subst hi
    fin_cases i <;> simp [tileNbrs]
  · have hv : v = u - step i := by rw [hi]; abel
    rw [hv]
    fin_cases i <;> simp [tileNbrs]

/-- Adjacent sites are at sup-norm distance at most one. -/
private theorem supNorm_sub_le_one_of_adj {x y : Site 2} (h : (graph 2).Adj x y) :
    supNorm (y - x) ≤ 1 := by
  obtain ⟨i, hi | hi⟩ := graph_adj.1 h
  · rw [hi, show x + step i - x = step i by abel]
    exact (supNorm_step i).le
  · rw [hi, show y - (y + step i) = -step i by abel, supNorm_neg]
    exact (supNorm_step i).le

/-- The sup-norm distance of the ends of a walk is at most its length. -/
private theorem supNorm_le_walk_length {a b : Site 2} (p : (graph 2).Walk a b) :
    supNorm (b - a) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y c hxy p ih =>
    rw [Walk.length_cons]
    have h1 := supNorm_sub_le_one_of_adj hxy
    have h2 := supNorm_add_le (c - y) (y - x)
    rw [sub_add_sub_cancel] at h2
    omega

/-- The tile of the origin is the origin. -/
private theorem tile_zero_site : tile j 0 = 0 := by
  ext k
  simp [tile]

/-- The tile of the site at distance `L j` along the first axis is `L` steps along it. -/
private theorem tile_nsmul_mul_step (hj : 1 ≤ j) (L : ℕ) :
    tile j ((L * j) • step 0) = L • step 0 := by
  have hjz : (j : ℤ) ≠ 0 := by omega
  ext k
  fin_cases k
  · simp [tile, step, Int.mul_ediv_cancel _ hjz]
  · simp [tile, step]

/-- The tiles of the sites of a walk form a walk between the tiles of its ends, whose sites all come
from the sites of the walk. -/
private theorem exists_walk_tile (hj : 1 ≤ j) {a b : Site 2} (w : (graph 2).Walk a b) :
    ∃ wt : (graph 2).Walk (tile j a) (tile j b),
      ∀ z ∈ wt.support, ∃ u ∈ w.support, tile j u = z := by
  induction w with
  | nil =>
    refine ⟨.nil, fun z hz => ⟨_, Walk.start_mem_support _, ?_⟩⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz.symm
  | @cons x y c hxy p ih =>
    obtain ⟨wt, hwt⟩ := ih
    rcases tile_eq_or_adj hj (x := x) (y := y) hxy with heq | hadj
    · refine ⟨wt.copy heq.symm rfl, fun z hz => ?_⟩
      rw [Walk.support_copy] at hz
      obtain ⟨u, hu, rfl⟩ := hwt z hz
      exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
    · refine ⟨.cons hadj wt, fun z hz => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, Walk.start_mem_support _, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := hwt z hz
        exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩

/-- A path of length at least `k` starts with `k` steps of neighbours that are distinct, lie on the
path, and are at sup-norm distance at most `k` from its start. -/
private theorem exists_chain_prefix (k : ℕ) {a b : Site 2} (p : (graph 2).Walk a b)
    (hp : p.IsPath) (hk : k ≤ p.length) :
    ∃ l : List (Site 2), (a :: l).Nodup ∧ (a :: l).IsChain (fun u v => v ∈ tileNbrs u) ∧
      l.length = k ∧ ∀ z ∈ a :: l, z ∈ p.support ∧ supNorm (z - a) ≤ k := by
  induction k generalizing a with
  | zero =>
    refine ⟨[], List.nodup_singleton a, .singleton a, rfl, fun z hz => ?_⟩
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨p.start_mem_support, by simp⟩
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons _ c _ hac p' =>
      rw [Walk.length_cons] at hk
      have ha_not : a ∉ p'.support := (List.nodup_cons.1 hp.support_nodup).1
      obtain ⟨l, hnodup, hchain, hlen, hmem⟩ := ih p' hp.of_cons (by omega)
      refine ⟨c :: l, List.nodup_cons.2 ⟨fun h => ha_not (hmem a h).1, hnodup⟩,
        List.isChain_cons_cons.2 ⟨mem_tileNbrs_of_adj hac, hchain⟩, by simp [hlen], ?_⟩
      intro z hz
      rw [Walk.support_cons]
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨by simp, by simp⟩
      · obtain ⟨hz₁, hz₂⟩ := hmem z hz
        have h2 := supNorm_add_le (z - c) (c - a)
        rw [sub_add_sub_cancel] at h2
        have h3 := supNorm_sub_le_one_of_adj hac
        exact ⟨List.mem_cons_of_mem _ hz₁, by omega⟩

/-- A connection over the distance `L j`, `L ≥ 6`, gives a chain of `L` steps between crossed
neighbouring tiles. -/
theorem exists_chain_tileCross_of_conn (hj : 1 ≤ j) {L : ℕ} (hL : 6 ≤ L)
    (h : (network 2).conn ω 0 ((L * j) • step 0)) :
    ∃ l : List (Site 2), ((0 : Site 2) :: l).Nodup ∧
      ((0 : Site 2) :: l).IsChain (fun u v => v ∈ ({u + step 0, u - step 0, u + step 1,
        u - step 1} : Finset (Site 2))) ∧ l.length = L ∧
      ∀ z ∈ (0 : Site 2) :: l, z ∈ box 2 L ∧ ω ∈ tileCross j z := by
  obtain ⟨w, hw⟩ := exists_isOpenWalk_of_conn h
  obtain ⟨wt, hwt⟩ := exists_walk_tile hj w
  have h0 := tile_zero_site (j := j)
  have hN := tile_nsmul_mul_step hj L
  have hsub : ∀ z ∈ (wt.copy h0 hN).bypass.support, z ∈ wt.support := fun z hz => by
    have := Walk.support_bypass_subset_support _ hz
    rwa [Walk.support_copy] at this
  have hlen : L ≤ (wt.copy h0 hN).bypass.length := by
    have := supNorm_le_walk_length (wt.copy h0 hN).bypass
    rwa [sub_zero, supNorm_nsmul_step] at this
  obtain ⟨l, hnodup, hchain, hlen', hmem⟩ :=
    exists_chain_prefix L (wt.copy h0 hN).bypass (Walk.bypass_isPath _) hlen
  refine ⟨l, hnodup, hchain, hlen', fun z hz => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := hmem z hz
  obtain ⟨u, hu, rfl⟩ := hwt z (hsub z hz₁)
  have hv : 6 * j ≤ supNorm ((L * j) • step (0 : Fin 2)) := by
    rw [supNorm_nsmul_step]
    exact Nat.mul_le_mul_right j hL
  refine ⟨mem_box.2 (by simpa using hz₂), mem_tileCross_of_conn hj h hv (hw.conn_of_mem hu)⟩

/-- **Exponential decay from one scale.** If the annuli at the scale `j` have small crossing
probabilities, the two-point function decays by the factor `1 / 4` over the distance `j`. -/
theorem twoPoint_le_of_tileCross_le (hj : 1 ≤ j)
    (h : ∀ z, (law 2 p).real (tileCross j z) ≤ (1 / 16 : ℝ) ^ 49) (k : ℕ) (i : Fin 2) :
    twoPoint p 0 ((k * (6 * j)) • step i) ≤ ((1 / 4 : ℝ) ^ 6) ^ k := by
  rw [twoPoint_nsmul_step_eq p (k * (6 * j)) i 0, ← pow_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hL : 6 ≤ 6 * k := by omega
  rw [show k * (6 * j) = 6 * k * j by ring]
  have hsub : {ω : Bond 2 → Bool | (network 2).conn ω 0 ((6 * k * j) • step 0)} ⊆
      {ω | ∃ l : List (Site 2), ((0 : Site 2) :: l).Nodup ∧
        ((0 : Site 2) :: l).IsChain (fun u v => v ∈ tileNbrs u) ∧ l.length = 6 * k ∧
        ∀ z ∈ (0 : Site 2) :: l, z ∈ box 2 (6 * k) ∧ ω ∈ tileCross j z} :=
    fun _ hω => exists_chain_tileCross_of_conn hj hL hω
  have hchain := MeasureTheory.measureReal_exists_chain_le (μ := law 2 p) (δ := 1 / 16)
    (nbrs := tileNbrs) (D := 4) card_tileNbrs_le (by norm_num) (Z := tileCross j)
    (B := box 2 (6 * k)) (fun T _ => measureReal_biInter_tileCross_le hj h T) (6 * k) 0
  have hbound : (4 : ℝ) ^ (6 * k) * (1 / 16 : ℝ) ^ (6 * k + 1) ≤ (1 / 4 : ℝ) ^ (6 * k) := by
    have h4 : (4 : ℝ) ^ (6 * k) * (1 / 16 : ℝ) ^ (6 * k) = (1 / 4 : ℝ) ^ (6 * k) := by
      rw [← mul_pow]
      norm_num
    rw [pow_succ, ← mul_assoc, h4]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  calc twoPoint p 0 ((6 * k * j) • step 0) ≤ (law 2 p).real _ := measureReal_mono hsub
    _ ≤ (4 : ℝ) ^ (6 * k) * (1 / 16 : ℝ) ^ (6 * k + 1) := hchain
    _ ≤ (1 / 4 : ℝ) ^ (6 * k) := hbound

end Percolation.Lattice
