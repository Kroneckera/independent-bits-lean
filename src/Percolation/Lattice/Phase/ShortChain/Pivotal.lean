/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ArmEvent
public import Percolation.Lattice.Phase.PathStep
public import Percolation.Lattice.Phase.ShortChain.Constants
public import Percolation.Lattice.Phase.ShortChain.Separation
public import Percolation.Lattice.Planar.Crossing
public import Percolation.Lattice.Subcritical.Renewal.Volume

/-!
# Two arms at a closed bond, and closed pivotal bonds

Outline: `GUIDE.md` §12.15a.

A closed bond of `ℤ^d` whose ends lie in different clusters of radius at least `2 n` has a
probability at most `C n ^ (-1 / 2) / p`. In a box of radius `n` every such bond near the centre is
separating for the sphere, and `Network.IsBond.mul_sum_bernProb_separating_le_sqrt` counts the
separating bonds. A closed bond that is pivotal for the connection of two distant sites is of this
kind.

* `Lattice.closedArms`, `Lattice.mul_measureReal_closedArms_le`: the bound for two arms at a closed
  bond.
* `Lattice.closedPivotal`, `Lattice.measureReal_closedPivotal_le`: the bound for a closed pivotal
  bond.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Lattice

variable {d n m r R : ℕ} {p : unitInterval} {x y a b : Site d} {ω : Bond d → Bool}

/-- The bonds inside the box of radius `n` around `0`. -/
theorem mem_boxBonds_zero {e : Bond d} :
    e ∈ boxBonds n (0 : Site d) ↔ ((network d).members e : Set (Site d)) ⊆ box d n := by
  rw [mem_boxBonds]
  exact ⟨fun h x hx => mem_box.2 (by simpa using h x (Finset.mem_coe.1 hx)),
    fun h x hx => by simpa using mem_box.1 (h (Finset.mem_coe.2 hx))⟩

/-- The bonds of a box have their ends in the box, so they inject into `box × Fin d`. -/
private theorem boxBonds_zero_subset (n : ℕ) (d : ℕ) :
    boxBonds n (0 : Site d) ⊆ box d n ×ˢ (univ : Finset (Fin d)) := by
  intro e he
  have hm : e.1 ∈ (network d).members e := by simp [members_network]
  rw [Finset.mem_product]
  exact ⟨Finset.mem_coe.1 (mem_boxBonds_zero.1 he (Finset.mem_coe.2 hm)), mem_univ _⟩

/-- The number of bonds inside a box. -/
theorem card_boxBonds_zero_le (d n : ℕ) : #(boxBonds n (0 : Site d)) ≤ d * (2 * n + 1) ^ d := by
  calc #(boxBonds n (0 : Site d)) ≤ #(box d n ×ˢ (univ : Finset (Fin d))) :=
        Finset.card_le_card (boxBonds_zero_subset n d)
    _ = d * (2 * n + 1) ^ d := by
        rw [Finset.card_product, card_box, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The connections in the network of the bonds inside a box are the connections inside the box. -/
theorem conn_bondNetwork_boxBonds (n : ℕ) (ω : Bond d → Bool) :
    (bondNetwork (boxBonds n (0 : Site d))).conn ((boxBonds n (0 : Site d)).restrict ω) =
      (network d).conn ((network d).inside (box d n) ω) :=
  conn_bondNetwork_restrict (fun _ => mem_boxBonds_zero) ω

/-- The event that a closed bond separates its ends, which both have an arm of length `n`. -/
def closedArms (n : ℕ) (e : Bond d) : Set (Bond d → Bool) :=
  {ω | ω e = false ∧ ¬(network d).conn ω e.1 (e.1 + step e.2)} ∩
    (armEvent e.1 n ∩ armEvent (e.1 + step e.2) n)

/-- The event `Lattice.closedArms` is measurable. -/
theorem measurableSet_closedArms (n : ℕ) (e : Bond d) : MeasurableSet (closedArms n e) := by
  have h1 : MeasurableSet {ω : Bond d → Bool | ω e = false} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have h2 : MeasurableSet {ω : Bond d → Bool | ¬(network d).conn ω e.1 (e.1 + step e.2)} :=
    ((network d).measurableSet_setOf_conn _ _).compl
  exact (h1.inter h2).inter ((measurableSet_armEvent _ _).inter (measurableSet_armEvent _ _))

/-- An arm from `x + a` is an arm from `a` in the configuration translated by `x`. -/
private theorem mem_armEvent_add_left_iff (x a : Site d) (n : ℕ) (ω : Bond d → Bool) :
    ω ∈ armEvent (x + a) n ↔ (fun e : Bond d => ω (x + e.1, e.2)) ∈ armEvent a n := by
  simp only [mem_armEvent, ← conn_add_left]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y - x, by rwa [sub_sub], by rwa [add_sub_cancel]⟩,
    fun ⟨y, hy, h⟩ => ⟨x + y, by rwa [add_sub_add_left_eq_sub], h⟩⟩

/-- Translating a bond by `x` maps the closed arms at `(x, i)` to those at `(0, i)`. -/
private theorem mem_closedArms_add_left (x : Site d) (n : ℕ) (i : Fin d) (ω : Bond d → Bool) :
    ω ∈ closedArms n (x, i) ↔ (fun e : Bond d => ω (x + e.1, e.2)) ∈ closedArms n (0, i) := by
  have hc := conn_add_left x ω 0 (step i)
  have ha := mem_armEvent_add_left_iff x 0 n ω
  have hb := mem_armEvent_add_left_iff x (step i) n ω
  simp only [add_zero] at hc ha hb
  simp only [closedArms, Set.mem_inter_iff, Set.mem_ofPred_eq, add_zero, zero_add]
  rw [ha, hb, hc]

/-- The probability of `Lattice.closedArms` depends only on the direction of the bond. -/
theorem measureReal_closedArms_add (p : unitInterval) (n : ℕ) (x : Site d) (i : Fin d) :
    (law d p).real (closedArms n (x, i)) = (law d p).real (closedArms n (0, i)) := by
  have hpre : closedArms n (x, i) = (fun (ω : Bond d → Bool) (e : Bond d) => ω (x + e.1, e.2)) ⁻¹'
      closedArms n (0, i) :=
    Set.ext fun ω => mem_closedArms_add_left x n i ω
  rw [hpre, (measurePreserving_add_left p x).measureReal_preimage
    (measurableSet_closedArms n (0, i)).nullMeasurableSet]

/-- An arm of length `2 n` from a site of norm at most `n` meets the sphere of radius `n` inside
the box of radius `n`. -/
private theorem exists_sphere_conn_inside_of_armEvent {a : Site d} {n : ℕ} {ω : Bond d → Bool}
    (ha : ω ∈ armEvent a (2 * n)) (han : supNorm a ≤ n) :
    ∃ z ∈ sphere d n, (network d).conn ((network d).inside (box d n) ω) a z := by
  obtain ⟨y, hy, hc⟩ := mem_armEvent.1 ha
  have hyn : n ≤ supNorm y := by
    have h1 := supNorm_sub_le y a
    rw [hy] at h1
    omega
  have hN : ∀ e, ∀ u ∈ (network d).members e, ∀ v ∈ (network d).members e,
      supNorm v ≤ supNorm u + 1 := fun _ u hu v hv => by
    have h1 := supNorm_add_le u (v - u)
    rw [add_sub_cancel] at h1
    exact h1.trans (Nat.add_le_add_left (supNorm_sub_le_one_of_mem hu hv) _)
  obtain ⟨z, hz, hzc⟩ := Network.exists_conn_inside_of_le (N := supNorm) hN hc han hyn
  refine ⟨z, mem_sphere.2 hz, ?_⟩
  have hset : ((box d n : Finset (Site d)) : Set (Site d)) = {v | supNorm v ≤ n} :=
    Set.ext fun v => by simp [mem_box]
  rw [hset]
  exact hzc

/-- A bond from a site of the box of radius `n / 2` lies in the box of radius `n`. -/
private theorem mem_boxBonds_of_supNorm_le (hn : 2 ≤ n) (hx : supNorm x ≤ n / 2) (i : Fin d) :
    (x, i) ∈ boxBonds n (0 : Site d) := by
  rw [mem_boxBonds]
  intro v hv
  have hxs : supNorm (x + step i) ≤ n := by
    have h1 := supNorm_add_le x (step i)
    rw [supNorm_step] at h1
    omega
  rw [members_network] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv <;> rw [hv, sub_zero]
  · omega
  · exact hxs

/-- A closed bond with two arms of length `2 n` from its ends lies in the separating event of the
sphere of radius `n` in the bond network of the box. -/
private theorem closedArms_subset_separating (hn : 2 ≤ n) (hx : supNorm x ≤ n / 2) (i : Fin d)
    (h : (x, i) ∈ boxBonds n (0 : Site d)) :
    closedArms (2 * n) (x, i) ⊆ (fun ω => (boxBonds n (0 : Site d)).restrict ω) ⁻¹'
      (bondNetwork (boxBonds n (0 : Site d))).separating (sphere d n) ⟨(x, i), h⟩ := by
  rintro ω ⟨⟨hfalse, hnc⟩, ha, hb⟩
  have hxs : supNorm (x + step i) ≤ n := by
    have h1 := supNorm_add_le x (step i)
    rw [supNorm_step] at h1
    omega
  obtain ⟨z₁, hz₁, hc₁⟩ := exists_sphere_conn_inside_of_armEvent (a := x) ha (by omega)
  obtain ⟨z₂, hz₂, hc₂⟩ := exists_sphere_conn_inside_of_armEvent hb hxs
  have hc : ∀ a b, (bondNetwork (boxBonds n (0 : Site d))).conn
      ((boxBonds n (0 : Site d)).restrict ω) a b ↔
        (network d).conn ((network d).inside (box d n) ω) a b :=
    fun a b => Setoid.ext_iff.1 (conn_bondNetwork_boxBonds n ω) a b
  exact Set.mem_preimage.2 (Network.mem_separating.2 ⟨hfalse, x,
    by simp [members_bondNetwork, members_network],
    x + step i, by simp [members_bondNetwork, members_network],
    fun h' => hnc (Network.conn_of_conn_inside _ ((hc _ _).1 h')),
    ⟨z₁, hz₁, (hc _ _).2 hc₁⟩, ⟨z₂, hz₂, (hc _ _).2 hc₂⟩⟩)

/-- A closed bond in the middle of a box with two long arms is separating for the sphere. -/
theorem measureReal_closedArms_le_bernProb (hn : 2 ≤ n) (hx : supNorm x ≤ n / 2) (i : Fin d) :
    ∃ h : (x, i) ∈ boxBonds n (0 : Site d), (law d p).real (closedArms (2 * n) (x, i)) ≤
      bernProb (fun _ => (p : ℝ))
        ((bondNetwork (boxBonds n (0 : Site d))).separating (sphere d n) ⟨(x, i), h⟩) := by
  have h := mem_boxBonds_of_supNorm_le hn hx i
  refine ⟨h, ?_⟩
  calc (law d p).real (closedArms (2 * n) (x, i))
      ≤ (law d p).real ((fun ω => (boxBonds n (0 : Site d)).restrict ω) ⁻¹'
          (bondNetwork (boxBonds n (0 : Site d))).separating (sphere d n) ⟨(x, i), h⟩) :=
        measureReal_mono (closedArms_subset_separating hn hx i h)
    _ = _ := bernMeasure_real_restrict_preimage (fun _ => p) _ _

/-- The numerical step of `Lattice.mul_measureReal_closedArms_le`: a bound `n ^ d Q ≤ 3 √(A B)` with
`A ≤ 2 d (2 n + 1) ^ (d - 1)` and `B ≤ d (2 n + 1) ^ d` gives `Q ≤ 5 d 3 ^ d n ^ (-1 / 2)`. -/
private theorem le_of_pow_mul_le_sqrt (hd : 0 < d) (hn : 2 ≤ n) (Q A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hAB : A ≤ 2 * d * (2 * n + 1) ^ (d - 1)) (hBB : B ≤ d * (2 * n + 1) ^ d)
    (h : (n : ℝ) ^ d * Q ≤ 3 * √(A * B)) :
    Q ≤ 5 * d * 3 ^ d * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hAB
  push_cast at hAB hBB ⊢
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  set s := √(n : ℝ) with hs_def
  have hnd : (n : ℝ) ^ (e + 1) = s ^ (2 * (e + 1)) := by rw [pow_mul, hs2]
  have h3 : 2 * (n : ℝ) + 1 ≤ 3 * s ^ 2 := by rw [hs2]; linarith
  have hAB' : A * B ≤ 2 * ((e : ℝ) + 1) ^ 2 * (3 * s ^ 2) ^ e * (3 * s ^ 2) ^ (e + 1) := by
    calc A * B ≤ (2 * ((e : ℝ) + 1) * (2 * n + 1) ^ e) * (((e : ℝ) + 1) * (2 * n + 1) ^ (e + 1)) :=
          mul_le_mul hAB hBB hB (by positivity)
      _ = 2 * ((e : ℝ) + 1) ^ 2 * ((2 * n + 1) ^ e * (2 * n + 1) ^ (e + 1)) := by ring
      _ ≤ 2 * ((e : ℝ) + 1) ^ 2 * ((3 * s ^ 2) ^ e * (3 * s ^ 2) ^ (e + 1)) := by gcongr
      _ = _ := by ring
  have hkey : 9 * (A * B) * s ^ 2 ≤ (5 * ((e : ℝ) + 1) * 3 ^ (e + 1) * s ^ (2 * (e + 1))) ^ 2 := by
    have hX : 0 ≤ ((e : ℝ) + 1) ^ 2 * 3 ^ (2 * (e + 1)) * s ^ (4 * (e + 1)) := by positivity
    calc 9 * (A * B) * s ^ 2
        ≤ 9 * (2 * ((e : ℝ) + 1) ^ 2 * (3 * s ^ 2) ^ e * (3 * s ^ 2) ^ (e + 1)) * s ^ 2 := by
          gcongr
      _ = 6 * (((e : ℝ) + 1) ^ 2 * 3 ^ (2 * (e + 1)) * s ^ (4 * (e + 1))) := by ring
      _ ≤ 25 * (((e : ℝ) + 1) ^ 2 * 3 ^ (2 * (e + 1)) * s ^ (4 * (e + 1))) := by linarith
      _ = _ := by ring
  have hsq : (3 * √(A * B) * s) ^ 2 = 9 * (A * B) * s ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB)]
    ring
  have hmain : 3 * √(A * B) * s ≤ 5 * ((e : ℝ) + 1) * 3 ^ (e + 1) * s ^ (2 * (e + 1)) := by
    have h0 : 0 ≤ 3 * √(A * B) * s := by positivity
    have h1 : 0 ≤ 5 * ((e : ℝ) + 1) * 3 ^ (e + 1) * s ^ (2 * (e + 1)) := by positivity
    nlinarith [hsq, hkey]
  have hfin : s ^ (2 * (e + 1)) * (Q * s) ≤
      s ^ (2 * (e + 1)) * (5 * ((e : ℝ) + 1) * 3 ^ (e + 1)) := by
    have h4 := mul_le_mul_of_nonneg_right h hs.le
    rw [hnd] at h4
    nlinarith [h4, hmain]
  have hQs := le_of_mul_le_mul_left hfin (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hs]
  linarith [hQs]

/-- **Two arms at a closed bond**: `p P(e is closed and separates its ends, with arms of length
`2 n`) ≤ 5 d 3 ^ d n ^ (-1 / 2)`. -/
theorem mul_measureReal_closedArms_le (hd : 0 < d) (hn : 2 ≤ n) (e : Bond d) :
    p * (law d p).real (closedArms (2 * n) e) ≤ 5 * d * 3 ^ d * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨x₀, i⟩ := e
  rw [measureReal_closedArms_add p (2 * n) x₀ i]
  set P := (law d p).real (closedArms (2 * n) (0, i)) with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hbound : ∀ x : box d (n / 2), P ≤ bernProb (fun _ => (p : ℝ))
      ((bondNetwork (boxBonds n (0 : Site d))).separating (sphere d n)
        ⟨(x.val, i), mem_boxBonds_of_supNorm_le hn (mem_box.1 x.property) i⟩) := by
    intro x
    obtain ⟨h, hle⟩ := measureReal_closedArms_le_bernProb (p := p) (x := x.val) hn
      (mem_box.1 x.property) i
    rw [measureReal_closedArms_add p (2 * n) x.val i] at hle
    exact hle
  have hsum : (#(box d (n / 2)) : ℝ) * P ≤ ∑ e' : ↥(boxBonds n (0 : Site d)),
      bernProb (fun _ => (p : ℝ)) ((bondNetwork (boxBonds n (0 : Site d))).separating
        (sphere d n) e') := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (box d (n / 2)))) =>
      hbound x
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe] at h1
    have hi : Function.Injective (fun x : box d (n / 2) =>
        (⟨(x.val, i), mem_boxBonds_of_supNorm_le hn (mem_box.1 x.property) i⟩ :
          ↥(boxBonds n (0 : Site d)))) :=
      fun x y h => Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
    refine h1.trans ((Finset.sum_image (f := fun e' : ↥(boxBonds n (0 : Site d)) =>
      bernProb (fun _ => (p : ℝ)) ((bondNetwork (boxBonds n (0 : Site d))).separating
        (sphere d n) e'))
      (g := fun x : box d (n / 2) =>
        (⟨(x.val, i), mem_boxBonds_of_supNorm_le hn (mem_box.1 x.property) i⟩ :
        ↥(boxBonds n (0 : Site d)))) (fun x _ y _ h => hi h)).symm.le.trans ?_)
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => bernProb_nonneg (fun _ => p.property) _
  have hsq := Network.IsBond.mul_sum_bernProb_separating_le_sqrt
    (isBond_bondNetwork (boxBonds n (0 : Site d))) p.property (sphere d n)
  rw [Fintype.card_coe] at hsq
  have hnX : (n : ℝ) ^ d ≤ (#(box d (n / 2)) : ℝ) := by
    rw [card_box]
    have hn' : (n : ℝ) ≤ ((2 * (n / 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    push_cast at hn' ⊢
    gcongr
  have h5 : (n : ℝ) ^ d * (p * P) ≤ 3 * √(#(sphere d n) * #(boxBonds n (0 : Site d))) := by
    calc (n : ℝ) ^ d * (p * P) ≤ (#(box d (n / 2)) : ℝ) * (p * P) :=
          mul_le_mul_of_nonneg_right hnX (mul_nonneg (unitInterval.nonneg p) hP0)
      _ = p * ((#(box d (n / 2)) : ℝ) * P) := by ring
      _ ≤ p * ∑ e' : ↥(boxBonds n (0 : Site d)), bernProb (fun _ => (p : ℝ))
            ((bondNetwork (boxBonds n (0 : Site d))).separating (sphere d n) e') :=
          mul_le_mul_of_nonneg_left hsum (unitInterval.nonneg p)
      _ ≤ _ := hsq
  have hA : ((sphere d n).card : ℝ) ≤ 2 * d * (2 * n + 1) ^ (d - 1) := by
    exact_mod_cast card_sphere_le_mul hd n
  have hB : (#(boxBonds n (0 : Site d)) : ℝ) ≤ d * (2 * n + 1) ^ d := by
    exact_mod_cast card_boxBonds_zero_le d n
  exact le_of_pow_mul_le_sqrt hd hn (p * P) _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA hB h5

/-- The event that the bond `e` is closed and that its opening joins `a` and `b`. -/
def closedPivotal (a b : Site d) (e : Bond d) : Set (Bond d → Bool) :=
  {ω | ω e = false ∧ ¬(network d).conn ω a b ∧ (network d).conn (Function.update ω e true) a b}

/-- A closed pivotal bond at a site of norm at most `R / 4`, with far sites `a` and `b`,
has two arms of length `2 (R / 3)` from its ends. -/
private theorem closedPivotal_subset_closedArms {a b : Site d} {R : ℕ} (hR : 6 ≤ R)
    (ha : R < supNorm a) (hb : R < supNorm b) (x : Site d) (i : Fin d) (hx : supNorm x ≤ R / 4) :
    closedPivotal a b (x, i) ⊆ closedArms (2 * (R / 3)) (x, i) := by
  rintro ω ⟨hfalse, hnab, hcon⟩
  have hupd : Function.update ω (x, i) false = ω := Function.update_eq_self_iff.2 hfalse.symm
  have hs : supNorm (x + step i) ≤ R / 4 + 1 := by
    have h1 := supNorm_add_le x (step i)
    rw [supNorm_step] at h1
    omega
  have hx' : supNorm x ≤ R / 4 + 1 := by omega
  have dist : ∀ y : Site d, supNorm y ≤ R / 4 + 1 → ∀ c : Site d, R < supNorm c →
      2 * (R / 3) ≤ supNorm (c - y) := by
    intro y hy c hc
    have h1 := supNorm_add_le (c - y) y
    rw [sub_add_cancel] at h1
    omega
  have arm : ∀ y c : Site d, supNorm y ≤ R / 4 + 1 → R < supNorm c →
      (network d).conn ω y c → ω ∈ armEvent y (2 * (R / 3)) := by
    intro y c hy hc hyc
    obtain ⟨z, hz, hzc⟩ := exists_conn_inside_of_le_supNorm hyc (dist y hy c hc)
    exact mem_armEvent.2 ⟨z, hz, Network.conn_of_conn_inside _ hzc⟩
  have hmem : (network d).members (x, i) = {x, x + step i} := members_network (x, i)
  have hnx : ¬(network d).conn ω x (x + step i) := by
    intro hxy
    have hsame : ∀ u ∈ (network d).members (x, i), ∀ v ∈ (network d).members (x, i),
        (network d).conn ω u v := by
      intro u hu v hv
      rw [hmem] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;>
        first | exact hxy | exact ((network d).conn ω).symm' hxy
    have hcu := Setoid.ext_iff.1 ((network d).conn_update_true_of_conn hsame) a b
    exact hnab (hcu.1 hcon)
  have hcon' := (network d).conn_update_false_or (e := (x, i)) hcon
  rw [Function.update_idem, hupd] at hcon'
  rcases hcon' with hab | ⟨u, hu, v, hv, hau, hvb⟩
  · exact absurd hab hnab
  rw [hmem] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have key : ω ∈ armEvent x (2 * (R / 3)) ∧ ω ∈ armEvent (x + step i) (2 * (R / 3)) := by
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu] at hau <;> rw [hv] at hvb
    · exact absurd (((network d).conn ω).trans' hau hvb) hnab
    · exact ⟨arm x a hx' ha (((network d).conn ω).symm' hau), arm (x + step i) b hs hb hvb⟩
    · exact ⟨arm x b hx' hb hvb, arm (x + step i) a hs ha (((network d).conn ω).symm' hau)⟩
    · exact absurd (((network d).conn ω).trans' hau hvb) hnab
  exact ⟨⟨hfalse, hnx⟩, key.1, key.2⟩

/-- **A closed pivotal bond far from the ends** has a probability at most `C R ^ (-1 / 2)`, for the
connection of two sites outside the box of radius `R` and a bond in the box of radius `R / 4`. -/
theorem measureReal_closedPivotal_le (hd : 0 < d) (hp : 1 / (4 * d : ℝ) ≤ p) (hR : 6 ≤ R)
    (ha : R < supNorm a) (hb : R < supNorm b) {e : Bond d} (he : supNorm e.1 ≤ R / 4) :
    (law d p).real (closedPivotal a b e) ≤
      (shortPivotalConst d : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨x, i⟩ := e
  have hx : supNorm x ≤ R / 4 := he
  have hn : 2 ≤ R / 3 := by omega
  have hPP : (law d p).real (closedPivotal a b (x, i)) ≤
      (law d p).real (closedArms (2 * (R / 3)) (x, i)) :=
    measureReal_mono (closedPivotal_subset_closedArms hR ha hb x i hx)
  have hmul := mul_measureReal_closedArms_le (p := p) hd hn (x, i)
  have hPP0 : 0 ≤ (law d p).real (closedPivotal a b (x, i)) := measureReal_nonneg
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 / (4 * (d : ℝ)) * (law d p).real (closedPivotal a b (x, i)) ≤
      5 * d * 3 ^ d * ((R / 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    calc 1 / (4 * (d : ℝ)) * (law d p).real (closedPivotal a b (x, i))
        ≤ (p : ℝ) * (law d p).real (closedPivotal a b (x, i)) :=
          mul_le_mul_of_nonneg_right hp hPP0
      _ ≤ (p : ℝ) * (law d p).real (closedArms (2 * (R / 3)) (x, i)) :=
          mul_le_mul_of_nonneg_left hPP (unitInterval.nonneg p)
      _ ≤ _ := hmul
  have h2 : (law d p).real (closedPivotal a b (x, i)) ≤
      4 * d * (5 * d * 3 ^ d * ((R / 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    calc (law d p).real (closedPivotal a b (x, i))
        = 4 * d * (1 / (4 * (d : ℝ)) * (law d p).real (closedPivotal a b (x, i))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRm : (R : ℝ) ≤ 81 / 16 * ((R / 3 : ℕ) : ℝ) := by
    have h16 : 16 * R ≤ 81 * (R / 3) := by omega
    have h16' : (16 : ℝ) * R ≤ 81 * ((R / 3 : ℕ) : ℝ) := by exact_mod_cast h16
    linarith
  have hsqrt : √(R : ℝ) ≤ 9 / 4 * √(((R / 3 : ℕ) : ℝ)) :=
    calc √(R : ℝ) ≤ √(81 / 16 * ((R / 3 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hRm
      _ = 9 / 4 * √(((R / 3 : ℕ) : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (81 / 16 : ℝ) = (9 / 4) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hmpos : (0 : ℝ) < ((R / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R / 3)
  have hpow : ((R / 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 9 / 4 * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hmpos.le, Real.rpow_neg hRpos.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.2 hmpos)
        (Real.sqrt_pos.2 hRpos)]
    linarith
  calc (law d p).real (closedPivotal a b (x, i))
      ≤ 4 * d * (5 * d * 3 ^ d * ((R / 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := h2
    _ ≤ 4 * d * (5 * d * 3 ^ d * (9 / 4 * (R : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
          (by positivity)
    _ = (shortPivotalConst d : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [shortPivotalConst_def]
        push_cast
        ring

end Percolation.Lattice
