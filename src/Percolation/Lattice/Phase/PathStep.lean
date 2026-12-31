/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.QuarterFaces
public import Percolation.Sharpness.Exploration
public import Percolation.PathComparison.Main

/-!
# One step along a path

Outline: `GUIDE.md` §12.15.

Let every site near a finite set `K` of sites have a quarter-face, of the cube of radius `h` around
it, that lies in a finite set `T`. If `Lattice.FaceBound` holds with the bound `c ^ 3`, then a site
`o` far from `K` is joined to `K` and not to `T` with probability at most `c`
(`Lattice.FaceBound.bernProb_hitEvent_sdiff_le`).

A walk from `o` to `K` has a site at every distance `0, …, N - 1` from `K`
(`SimpleGraph.Walk.exists_mem_support_eq`). The sites at different distances are separated, so
`Lattice.FaceBound` shows that the walk is joined to `T`, except with probability `c ^ 3`. The
comparison with walks (`Network.IsBond.bernProb_conn_and_not_conn_le_mul`) turns this into the bound
`c` for the cluster of `o`.

The percolation lives on a finite set `F` of bonds with arbitrary biases, which are at least `p`
near `K`. The other bonds play no role, because the events of `Lattice.FaceBound` are decreasing and
read only bonds near `K` (`BernoulliCube.bernProb_le_of_isLowerSet`).

`Lattice.bondNetwork F` is the network of the bonds in the finite set `F`.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Finite sets of bonds -/

/-- The network of the bonds in the finite set `F`. -/
def bondNetwork (F : Finset (Bond d)) : Network (Site d) F :=
  (network d).comp (↑)

/-- The ends of a bond of `Lattice.bondNetwork F`. -/
@[simp]
theorem members_bondNetwork (F : Finset (Bond d)) (e : F) :
    (bondNetwork F).members e = (network d).members e :=
  rfl

/-- The network `Lattice.bondNetwork F` is a bond network. -/
theorem isBond_bondNetwork (F : Finset (Bond d)) : (bondNetwork F).IsBond := fun e =>
  Network.isBond_cayley step e.val

/-! ### The step -/

variable {F : Finset (Bond d)} {q : F → ℝ} {p : unitInterval} {h N : ℕ} {c : ℝ}

/-- `Lattice.FaceBound` on a finite set `F` of bonds that contains all bonds inside `D`, with biases
that are at least `p` inside `D`, if the cubes around the sites lie in `D`. -/
theorem FaceBound.bernProb_le {κ : ℝ} (hface : FaceBound d p h N κ) (hq : IsBias q)
    {D : Set (Site d)} (hF : ∀ e, ((network d).members e : Set (Site d)) ⊆ D → e ∈ F)
    (hpq : ∀ e : F, ((network d).members e : Set (Site d)) ⊆ D → (p : ℝ) ≤ q e)
    {x : ℕ → Site d} (φ : ℕ → FaceLabel d) (hx : ∀ i < N, ∀ j < i, i - j ≤ supNorm (x i - x j))
    (hD : ∀ i < N, (cuboid (x i) fun _ => h : Set (Site d)) ⊆ D) :
    bernProb q {ω | ∀ i < N, ∀ y ∈ face h (φ i), ¬(bondNetwork F).conn
      ((bondNetwork F).inside (cuboid (x i) fun _ => h) ω) (x i) (x i + y)} ≤ κ := by
  set A : Set (F → Bool) := {ω | ∀ i < N, ∀ y ∈ face h (φ i), ¬(bondNetwork F).conn
    ((bondNetwork F).inside (cuboid (x i) fun _ => h) ω) (x i) (x i + y)}
  have hA : IsLowerSet A := fun ω ω' hω h i hi y hy hconn =>
    h i hi y hy ((bondNetwork F).conn_mono ((bondNetwork F).inside_mono _ hω) hconn)
  have hdep : DependsOn (· ∈ A) {e : F | ((network d).members e : Set (Site d)) ⊆ D} :=
    fun ω ω' hω => by
      refine propext (forall₂_congr fun i hi => ?_)
      rw [(bondNetwork F).dependsOn_inside _ fun e he => hω e (he.trans (hD i hi))]
  calc bernProb q A ≤ bernProb (fun _ => (p : ℝ)) A :=
        bernProb_le_of_isLowerSet (fun _ => p.property) hq hpq hA hdep
    _ = (law d p).real (F.restrict ⁻¹' A) :=
        (bernMeasure_real_restrict_preimage (fun _ => p) F A).symm
    _ ≤ κ := by
        refine (measureReal_mono ?_).trans (hface x φ hx)
        intro ω hω i hi y hy hconn
        refine hω i hi y hy ?_
        rwa [bondNetwork, (network d).conn_inside_comp fun e he _ => hF e (he.trans (hD i hi))]

/-- **One step.** Let every bond inside `D` belong to `F` and have a bias at least `p`. Suppose that
every site `x` within the distance `N - 1` of a finite set `K` of sites has a quarter-face
`x + face h φ ⊆ T`, and that the cube of radius `h` around `x` lies in `D`. If the distance of `o`
from `K` is at least `N - 1`, then `o` is joined to `K` and not to `T` with probability at most
`c`. -/
theorem FaceBound.bernProb_hitEvent_sdiff_le (hface : FaceBound d p h N (c ^ 3)) (hq : IsBias q)
    (hc : 0 ≤ c) {D : Set (Site d)}
    (hF : ∀ e, ((network d).members e : Set (Site d)) ⊆ D → e ∈ F)
    (hpq : ∀ e : F, ((network d).members e : Set (Site d)) ⊆ D → (p : ℝ) ≤ q e)
    {K T : Finset (Site d)}
    (hstep : ∀ x : Site d, (∃ y ∈ K, supNorm (x - y) ≤ N - 1) →
      ∃ φ, (∀ y ∈ face h φ, x + y ∈ T) ∧ (cuboid x fun _ => h : Set (Site d)) ⊆ D)
    {o : Site d} (ho : ∀ y ∈ K, N - 1 ≤ supNorm (o - y)) :
    bernProb q ((bondNetwork F).hitEvent K o \ (bondNetwork F).hitEvent T o) ≤ c := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · refine le_of_eq_of_le ((congrArg (bernProb q) ?_).trans (bernProb_empty q)) hc
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨a, ha, -⟩ := hω.1
    simp at ha
  -- the distance from `K`
  set f : Site d → ℕ := fun x => K.inf' hK fun y => supNorm (x - y) with hf
  have hfle (x : Site d) {n : ℕ} : f x ≤ n ↔ ∃ y ∈ K, supNorm (x - y) ≤ n := Finset.inf'_le_iff _
  have hfadd (x x' : Site d) : f x ≤ f x' + supNorm (x - x') := by
    obtain ⟨y, hy, hle⟩ := (hfle x').1 le_rfl
    refine (hfle x).2 ⟨y, hy, ?_⟩
    calc supNorm (x - y) = supNorm ((x' - y) + (x - x')) := by congr 1; abel
      _ ≤ supNorm (x' - y) + supNorm (x - x') := supNorm_add_le _ _
      _ ≤ _ := Nat.add_le_add_right hle _
  have hwalk : ∀ a ∈ K, ∀ γ : ((bondNetwork F).openGraph fun _ => true).Walk o a,
      bernProb q {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬(bondNetwork F).conn ω v t} ≤ c ^ 3 := by
    intro a ha γ
    -- the walk has a site at every distance `k < N` from `K`
    have hex : ∀ k < N, ∃ v ∈ γ.support, f v = k := fun k hk => by
      refine γ.exists_mem_support_eq (fun u v huv => ?_) ?_ ?_
      · obtain ⟨-, e, -, hu, hv⟩ := (bondNetwork F).openGraph_adj.1 huv
        exact (hfadd u v).trans (Nat.add_le_add_left (supNorm_sub_le_one_of_mem hv hu) _)
      · exact (Nat.le_sub_one_of_lt hk).trans (Finset.le_inf' _ _ ho)
      · exact ((hfle a).2 ⟨a, ha, by simp⟩).trans k.zero_le
    choose! x hxγ hx using hex
    have hφ : ∀ k < N, ∃ φ, (∀ y ∈ face h φ, x k + y ∈ T) ∧
        (cuboid (x k) fun _ => h : Set (Site d)) ⊆ D := fun k hk =>
      hstep (x k) ((hfle _).1 ((hx k hk).trans_le (Nat.le_sub_one_of_lt hk)))
    have : Nonempty (FaceLabel d) := ⟨(hstep a ⟨a, ha, by simp⟩).choose⟩
    choose! φ hφT hφD using hφ
    refine (bernProb_mono hq ?_).trans
      (hface.bernProb_le hq hF hpq φ (x := x) (fun i hi j hj => ?_) hφD)
    · exact fun ω hω i hi y hy hconn => hω _ (hxγ i hi) _ (hφT i hi y hy)
        ((bondNetwork F).conn_of_conn_inside hconn)
    · have := hfadd (x i) (x j)
      rw [hx i hi, hx j (hj.trans hi)] at this
      omega
  calc bernProb q ((bondNetwork F).hitEvent K o \ (bondNetwork F).hitEvent T o)
      ≤ bernProb q {ω | (∃ a ∈ K, (bondNetwork F).conn ω o a) ∧
          ∀ t ∈ T, ¬(bondNetwork F).conn ω o t} :=
        bernProb_mono hq fun ω hω => ⟨hω.1, fun t ht hconn => hω.2 ⟨t, ht, hconn⟩⟩
    _ ≤ c * bernProb q {ω | ∃ a ∈ K, (bondNetwork F).conn ω o a} :=
        (isBond_bondNetwork F).bernProb_conn_and_not_conn_le_mul hq o _ T hc hwalk
    _ ≤ c := mul_le_of_le_one_right hc (bernProb_le_one hq _)

end Percolation.Lattice
