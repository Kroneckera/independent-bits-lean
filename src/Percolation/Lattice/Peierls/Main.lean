/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import Percolation.Lattice.Arm
public import Percolation.Lattice.Peierls.Plane

/-!
# The Peierls argument on `ℤ^d`

Outline: `GUIDE.md` §12.9.

Two sites of `ℤ^d`, `d ≥ 2`, are connected with probability at least `1 / 2`, uniformly in their
distance, when the density of the open sites or bonds is close to one. The constants do not depend
on `d`: the argument runs in a square through the two sites (`Lattice.exists_square_through`).

* `Lattice.one_sub_le_measureReal_exists_walk`: if every finite set `T` of sites is bad with
  probability at most `δ ^ #T`, some walk between two given sites avoids the bad sites with
  probability at least `1 - 3 δ / (1 - 8 δ) ^ 2`. The bad sites need not be independent.
* `Lattice.half_le_measureReal_exists_open_walk`: independent site percolation with densities at
  least `19 / 20`.
* `Lattice.one_sub_le_connProb`, `Lattice.half_le_twoPoint`: bond percolation, with the bound
  `1 / 2` for biases at least `39 / 40`.
* `Lattice.half_le_percProb`, `Lattice.criticalBias_le`: `θ(p) ≥ 1 / 2` for `p ≥ 39 / 40`, and
  `p_c(ℤ^d) ≤ 39 / 40`.
-/

@[expose] public section

open BernoulliCube MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Site percolation -/

/-- **The Peierls estimate for sites.** Let `d ≥ 2`, and let every finite set `T` of sites of `ℤ^d`
be bad with probability at most `δ ^ #T`, where `8 δ < 1`. For any sites `x`, `y`, with probability
at least `1 - 3 δ / (1 - 8 δ) ^ 2` some walk from `x` to `y` avoids the bad sites and stays in the
box around `x` of the radius `‖y - x‖₁`. -/
theorem one_sub_le_measureReal_exists_walk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℝ} (hd : 2 ≤ d) (hδ₀ : 0 ≤ δ) (hδ : 8 * δ < 1)
    {Z : Site d → Set Ω} (h : ∀ T : Finset (Site d), μ.real (⋂ v ∈ T, Z v) ≤ δ ^ T.card)
    (x y : Site d) :
    1 - 3 * δ / (1 - 8 * δ) ^ 2 ≤ μ.real {ω | ∃ w : (graph d).Walk x y,
      ∀ v ∈ w.support, v - x ∈ box d (oneNorm (y - x)) ∧ ω ∉ Z v} := by
  obtain ⟨a, b, φ, hb, hx, hy, hφ, hbox⟩ := exists_square_through hd x y
  generalize oneNorm (y - x) = r at *
  subst hx hy
  refine (one_sub_le_measureReal_exists_walk_square hb hδ₀ hδ (Z := fun u => Z (φ u))
    fun T hT => ?_).trans (measureReal_mono ?_ (measure_ne_top _ _))
  · have hTφ : Set.InjOn φ T := hφ.mono fun u hu => Finset.mem_Iic.1 (hT hu)
    rw [← Finset.card_image_of_injOn hTφ, ← Finset.set_biInter_finset_image]
    exact h _
  · rintro ω ⟨w, hw⟩
    refine ⟨w.map φ, fun v hv => ?_⟩
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨hbox u (le_of_mem_support_squareGraph (Prod.mk_le_mk.2 ⟨le_rfl, hb⟩) w hu), hw u hu⟩

/-- **Independent site percolation of high density.** Let `d ≥ 2`, and let the sites of `ℤ^d` be
open independently with probabilities at least `19 / 20`. Any two given sites `x`, `y` are joined by
a path of open sites with probability at least `1 / 2`, already inside the box around `x` of the
radius `‖y - x‖₁`. -/
theorem half_le_measureReal_exists_open_walk (hd : 2 ≤ d) {p : Site d → unitInterval}
    (hp : ∀ v, 19 / 20 ≤ (p v : ℝ)) (x y : Site d) :
    1 / 2 ≤ (bernMeasure p).real {ω | ∃ w : (graph d).Walk x y,
      ∀ v ∈ w.support, v - x ∈ box d (oneNorm (y - x)) ∧ ω v = true} := by
  have h := one_sub_le_measureReal_exists_walk (μ := bernMeasure p) (δ := 1 / 20)
    (Z := fun v => {ω | ω v = false}) hd (by norm_num) (by norm_num) (fun T => by
      have hT : ⋂ v ∈ T, {ω : Site d → Bool | ω v = false} = {ω | ∀ v ∈ T, ω v = false} := by
        ext ω
        simp
      rw [hT, bernMeasure_forall_mem_false]
      exact (Finset.prod_le_prod₀ (fun v _ => unitInterval.one_sub_nonneg _)
        fun v _ => by linarith [hp v]).trans_eq (Finset.prod_const _)) x y
  simp only [Set.mem_ofPred_eq, Bool.not_eq_false] at h
  exact le_trans (by norm_num) h

/-! ### Bond percolation -/

/-- **The Peierls estimate for bonds.** Let `d ≥ 2`, and let every bond of `ℤ^d` be closed with
probability at most `q`, independently, where `16 q < 1`. Any two sites are connected with
probability at least `1 - 6 q / (1 - 16 q) ^ 2`.

A site of the square through `x` and `y` is bad if one of its two bonds in the positive directions
of the square is closed; these pairs of bonds are disjoint. -/
theorem one_sub_le_connProb (hd : 2 ≤ d) {p : Bond d → unitInterval} {q : ℝ}
    (hp : ∀ e, 1 - (p e : ℝ) ≤ q) (hq : 16 * q < 1) (x y : Site d) :
    1 - 6 * q / (1 - 16 * q) ^ 2 ≤ (network d).connProb p x y := by
  classical
  have : Nonempty (Bond d) := ⟨(0, ⟨0, by omega⟩)⟩
  have hq₀ : 0 ≤ q := (unitInterval.one_sub_nonneg _).trans (hp (Classical.arbitrary _))
  obtain ⟨a, b, φ, hb, rfl, rfl, hφ, -⟩ := exists_square_through hd x y
  have hβ : ∀ u v, (squareGraph a).Adj u v → ∃ e, (network d).members e = {φ u, φ v} :=
    fun u v h => exists_members_eq_of_adj (φ.map_adj h)
  choose! β hβ using hβ
  -- `F u` are the bonds from `u` in the positive directions of the square
  let F : ℕ × ℕ → Finset (Bond d) := fun u =>
    (({(u.1 + 1, u.2), (u.1, u.2 + 1)} : Finset (ℕ × ℕ)).filter ((squareGraph a).Adj u)).image (β u)
  have hF : ∀ {u e}, e ∈ F u ↔
      ∃ v, ((v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) ∧ (squareGraph a).Adj u v) ∧ β u v = e := by
    simp [F]
  have hdisj : ∀ T : Finset (ℕ × ℕ), (T : Set (ℕ × ℕ)).PairwiseDisjoint F := by
    refine fun T u _ u' _ hne => Finset.disjoint_left.2 fun e he he' => hne ?_
    obtain ⟨v, ⟨hv, huv⟩, rfl⟩ := hF.1 he
    obtain ⟨v', ⟨hv', huv'⟩, h⟩ := hF.1 he'
    have hmem := (hβ u' v' huv').symm.trans ((congrArg _ h).trans (hβ u v huv))
    have h₁ : φ u = φ u' ∨ φ u = φ v' := by
      simpa using hmem.symm.subset (Finset.mem_insert_self (φ u) {φ v})
    have h₂ : φ u' = φ u ∨ φ u' = φ v := by
      simpa using hmem.subset (Finset.mem_insert_self (φ u') {φ v'})
    rcases h₁ with h₁ | h₁
    · exact hφ huv.1 huv'.1 h₁
    rcases h₂ with h₂ | h₂
    · exact (hφ huv'.1 huv.1 h₂).symm
    replace h₁ := hφ huv.1 huv'.2.1 h₁
    replace h₂ := hφ huv'.1 huv.2.1 h₂
    subst h₁ h₂
    simp only [Prod.ext_iff] at hv hv'
    omega
  have h := one_sub_le_measureReal_exists_walk_square (μ := bernMeasure p) (δ := 2 * q) hb
    (by positivity) (by linarith) (Z := fun u => {ω | ∃ e ∈ F u, ω e = false}) fun T _ => by
      exact_mod_cast bernMeasure_biInter_exists_false_le (m := 2) (hdisj T) (fun u _ =>
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans Finset.card_le_two)) hq₀ hp
  rw [show 1 - 6 * q / (1 - 16 * q) ^ 2 = 1 - 3 * (2 * q) / (1 - 8 * (2 * q)) ^ 2 by ring]
  refine h.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨w, hw⟩
  simp only [Set.mem_ofPred_eq, not_exists, not_and, Bool.not_eq_false] at hw
  have hstep : ∀ u v, (squareGraph a).Adj u v → (∀ e ∈ F u, ω e = true) →
      (∀ e ∈ F v, ω e = true) → (network d).conn ω (φ u) (φ v) := by
    have key : ∀ u v, (squareGraph a).Adj u v → (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) →
        (∀ e ∈ F u, ω e = true) → (network d).conn ω (φ u) (φ v) := fun u v h hv hu =>
      Network.conn_of_mem_members (hu _ (hF.2 ⟨v, ⟨hv, h⟩, rfl⟩)) (by simp [hβ u v h])
        (by simp [hβ u v h])
    exact fun u v h hu hv => h.2.2.elim (fun h' => key u v h h' hu)
      fun h' => ((network d).conn ω).symm' (key v u h.symm h' hv)
  generalize ((0, 0) : ℕ × ℕ) = u, ((a, b) : ℕ × ℕ) = v at w
  induction w with
  | nil => exact ((network d).conn ω).refl' _
  | cons huv w ih =>
    rw [Walk.support_cons, List.forall_mem_cons] at hw
    exact ((network d).conn ω).trans' (hstep _ _ huv hw.1 (hw.2 _ w.start_mem_support)) (ih hw.2)

/-- For `d ≥ 2` and biases at least `39 / 40` the two-point function of `ℤ^d` is at least
`1 / 2`. -/
theorem half_le_twoPoint (hd : 2 ≤ d) {p : unitInterval} (hp : 39 / 40 ≤ (p : ℝ))
    (x y : Site d) : 1 / 2 ≤ twoPoint p x y :=
  le_trans (by norm_num) (one_sub_le_connProb (p := fun _ => p) (q := 1 / 40) hd
    (fun _ => by linarith) (by norm_num) x y)

/-- **Percolation at high density**: for `d ≥ 2` and biases at least `39 / 40` the cluster of `0` in
`ℤ^d` is infinite with probability at least `1 / 2`. -/
theorem half_le_percProb (hd : 2 ≤ d) {p : unitInterval} (hp : 39 / 40 ≤ (p : ℝ)) :
    1 / 2 ≤ percProb d p := by
  refine ge_of_tendsto' (tendsto_armProb d p) fun n => ?_
  have h := twoPoint_le_armProb p (n • step (⟨0, by omega⟩ : Fin d))
  rw [supNorm_nsmul, supNorm_step, mul_one] at h
  exact (half_le_twoPoint hd hp 0 _).trans h

/-- **The critical bias is less than one**: `p_c(ℤ^d) ≤ 39 / 40` for every `d ≥ 2`. -/
theorem criticalBias_le (hd : 2 ≤ d) : (criticalBias d : ℝ) ≤ 39 / 40 :=
  sInf_le (a := (⟨39 / 40, by norm_num, by norm_num⟩ : unitInterval))
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_percProb hd le_rfl))

end Percolation.Lattice
