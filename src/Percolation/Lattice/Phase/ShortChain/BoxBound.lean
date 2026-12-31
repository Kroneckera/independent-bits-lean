/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Peierls.Main
public import Percolation.Lattice.Phase.ShortChain.Constants
public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# The two-point function in a box below the correlation length

Outline: `GUIDE.md` §12.15a.

Let `λ` be the inverse correlation length of `ℤ^d` and `λ n ≤ 1`. Every site `x` with `‖x‖ ≤ n` is
joined to `0` inside the box of radius `2 n` with a probability at least
`c p ^ d / (1 + n) ^ (2 d (d - 1))`. The number of sites of a sphere gives a site `u` with `‖u‖ = m`
that is joined to `0` in its box with a probability at least of the order `m ^ (-(d - 1))`. The site
`u` and a reflection of it lead to `± 2 m eᵢ`, and `x` is reached by changing one coordinate after
the other.

The last section bounds `1 / p` and `1 / (1 - p)` at both ends of the subcritical phase and compares
the two-point function at the multiples of a site on an axis.

* `Network.connProbIn_relabel`, `Lattice.connProbIn_add_left`, `Lattice.connProbIn_box_signedPerm`:
  symmetries of the connections inside a set.
* `Lattice.connProbIn_sq_le_connProbIn_axis`: the reflection.
* `Lattice.connProbIn_box_two_mul_ge`: the lower bound.
-/

@[expose] public section

open BernoulliCube Filter Finset MeasureTheory Topology

namespace Percolation.Network

variable {V V' E E' : Type*} {G : Network V E} {G' : Network V' E'}

/-- An isomorphism of networks preserves the probabilities of connections inside a set. -/
theorem connProbIn_relabel [Countable E] (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (p : E' → unitInterval) (W : Set V)
    (x y : V) : G'.connProbIn p (f '' W) (f x) (f y) = G.connProbIn (p ∘ g) W x y := by
  rw [Network.connProbIn_def, Network.connProbIn_def,
    ← (measurePreserving_bernMeasure_comp p g.injective).measureReal_preimage
      (G.measurableSet_setOf_conn_inside W x y).nullMeasurableSet]
  exact congrArg _ (Set.ext fun ω => Network.conn_inside_relabel f g h W ω x y)

end Percolation.Network

namespace Percolation.Lattice

variable {d n m r R : ℕ} {p : unitInterval} {x y a b : Site d}

/-- Translations preserve the probabilities of connections inside a set. -/
theorem connProbIn_add_left (p : unitInterval) (a : Site d) (W : Set (Site d)) (x y : Site d) :
    (network d).connProbIn (fun _ => p) ((a + ·) '' W) (a + x) (a + y) =
      (network d).connProbIn (fun _ => p) W x y :=
  Network.connProbIn_relabel (Equiv.addLeft a) ((Equiv.addLeft a).prodCongr (.refl (Fin d)))
    (fun e v => by simp [network, add_assoc]) (fun _ => p) W x y

/-- Signed permutations preserve the probabilities of connections inside a box. -/
theorem connProbIn_box_signedPerm (p : unitInterval) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (n : ℕ) (x y : Site d) :
    (network d).connProbIn (fun _ => p) (box d n) (signedPerm σ ε x) (signedPerm σ ε y) =
      (network d).connProbIn (fun _ => p) (box d n) x y := by
  have himg : (signedPerm σ ε : Site d → Site d) '' (box d n : Set (Site d)) =
      (box d n : Set (Site d)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, mem_box]
    refine ⟨?_, fun hv => ⟨(signedPerm σ ε).symm v, ?_, (signedPerm σ ε).apply_symm_apply v⟩⟩
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · have hnorm : supNorm ((signedPerm σ ε).symm v) = supNorm v := by
        simpa using (supNorm_signedPerm σ ε ((signedPerm σ ε).symm v)).symm
      rwa [hnorm]
  conv_lhs => rw [← himg]
  exact Network.connProbIn_relabel (signedPerm σ ε).toEquiv (signedPermBond σ ε)
    (signedPerm_mem_members σ ε) (fun _ => p) (box d n : Set (Site d)) x y

/-- Some site of the sphere of radius `m` is joined to `0` in the box of radius `m` with at least
the average probability. -/
theorem exists_mem_sphere_le_connProbIn (hd : 0 < d) (hp : 0 < p) (m : ℕ) : ∃ u ∈ sphere d m,
    Real.exp (-(invCorrLength d p * m)) ≤
      2 * d * (2 * m + 1) ^ (d - 1) * (network d).connProbIn (fun _ => p) (box d m) 0 u := by
  have hne : (sphere d m).Nonempty := ⟨m • step ⟨0, hd⟩, mem_sphere.2 (supNorm_nsmul_step m _)⟩
  obtain ⟨u, hu, hmax⟩ := (sphere d m).exists_max_image
    (fun v => (network d).connProbIn (fun _ => p) (box d m) 0 v) hne
  refine ⟨u, hu, ?_⟩
  calc Real.exp (-(invCorrLength d p * m)) ≤ sphereMean d p m :=
        exp_neg_le_sphereMean hd hp m
    _ ≤ (sphere d m).card * (network d).connProbIn (fun _ => p) (box d m) 0 u := by
        rw [← nsmul_eq_mul, sphereMean_def]
        exact Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ 2 * d * (2 * m + 1) ^ (d - 1) * (network d).connProbIn (fun _ => p) (box d m) 0 u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_sphere_le_mul hd m)
          (Network.connProbIn_nonneg ..)

/-- Two signed permutations take a site `u` of sup norm `m` to `u'` with `u' i = s m`, and `u'` to
`v'` with `u' + v' = 2 s m eᵢ`. -/
private theorem exists_signedPerm_add_eq_smul_step {d m : ℕ} (hd : 0 < d) {u : Site d}
    (hu : supNorm u = m) (i : Fin d) (s : ℤˣ) :
    ∃ (σ : Equiv.Perm (Fin d)) (ε ε' : Fin d → ℤˣ),
      signedPerm σ ε u + signedPerm (.refl _) ε' (signedPerm σ ε u) =
        ((s : ℤ) * (2 * m : ℤ)) • step i := by
  obtain ⟨j, hj⟩ := exists_natAbs_eq_supNorm hd u
  rw [hu] at hj
  obtain ⟨t, htu⟩ : ∃ t : ℤˣ, (t : ℤ) * u j = m := by
    rcases le_or_gt 0 (u j) with h0 | h0
    · exact ⟨1, by rw [Units.val_one, one_mul, ← hj, Int.natAbs_of_nonneg h0]⟩
    · exact ⟨-1, by rw [Units.val_neg, Units.val_one, neg_one_mul, ← hj,
        Int.ofNat_natAbs_of_nonpos h0.le]⟩
  refine ⟨Equiv.swap j i, fun k => if k = i then s * t else 1,
    fun k => if k = i then 1 else -1, ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk
    simp [signedPerm_apply, htu, mul_assoc]
    ring
  · simp [signedPerm_apply, hk, step_of_ne hk]

/-- **Reflection**: a site `u` of the sphere of radius `m` and its reflection lead to the site
`± 2 m eᵢ` of a coordinate axis, inside the box of radius `2 m`. -/
theorem connProbIn_sq_le_connProbIn_axis (p : unitInterval) {u : Site d} (hu : u ∈ sphere d m)
    (hd : 0 < d) (i : Fin d) (s : ℤˣ) :
    (network d).connProbIn (fun _ => p) (box d m) 0 u ^ 2 ≤
      (network d).connProbIn (fun _ => p) (box d (2 * m)) 0 (((s : ℤ) * (2 * m)) • step i) := by
  obtain ⟨σ, ε, ε', hsum⟩ := exists_signedPerm_add_eq_smul_step hd (mem_sphere.1 hu) i s
  set u' := signedPerm σ ε u with hu'
  set v' := signedPerm (.refl _) ε' u' with hv'
  have hu'n : supNorm u' = m := by rw [hu', supNorm_signedPerm, mem_sphere.1 hu]
  -- the connections of `0` to `u`, `u'`, `v'` inside the box of radius `m` agree
  have h1 : (network d).connProbIn (fun _ => p) (box d m) 0 u =
      (network d).connProbIn (fun _ => p) (box d m) 0 u' := by
    have hsym := connProbIn_box_signedPerm p σ ε m 0 u
    rw [map_zero] at hsym
    exact hsym.symm
  have h2 : (network d).connProbIn (fun _ => p) (box d m) 0 v' =
      (network d).connProbIn (fun _ => p) (box d m) 0 u' := by
    have hsym := connProbIn_box_signedPerm p (.refl _) ε' m 0 u'
    rw [map_zero] at hsym
    exact hsym
  -- translating the box of radius `m` by `u'` gives a box of radius `2 m`
  have hsub : (u' + ·) '' (box d m : Set (Site d)) ⊆ (box d (2 * m) : Set (Site d)) := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [Finset.mem_coe, mem_box] at hw ⊢
    have := supNorm_add_le u' w
    omega
  have htr := connProbIn_add_left p u' (box d m : Set (Site d)) 0 v'
  rw [add_zero] at htr
  have hX : (network d).connProbIn (fun _ => p) (box d m) 0 u ≤
      (network d).connProbIn (fun _ => p) (box d (2 * m)) 0 u' :=
    h1.le.trans (Network.connProbIn_mono_left (fun _ => p)
      (Finset.coe_subset.2 (show box d m ⊆ box d (2 * m) from box_mono d (by omega))) 0 u')
  have hY : (network d).connProbIn (fun _ => p) (box d m) 0 u ≤
      (network d).connProbIn (fun _ => p) (box d (2 * m)) u' (u' + v') :=
    calc (network d).connProbIn (fun _ => p) (box d m) 0 u
        = (network d).connProbIn (fun _ => p) (box d m) 0 u' := h1
      _ = (network d).connProbIn (fun _ => p) (box d m) 0 v' := h2.symm
      _ = (network d).connProbIn (fun _ => p) ((u' + ·) '' (box d m : Set (Site d))) u'
          (u' + v') := htr.symm
      _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * m)) u' (u' + v') :=
        Network.connProbIn_mono_left (fun _ => p) hsub _ _
  calc (network d).connProbIn (fun _ => p) (box d m) 0 u ^ 2
      = (network d).connProbIn (fun _ => p) (box d m) 0 u *
          (network d).connProbIn (fun _ => p) (box d m) 0 u := sq _
    _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * m)) 0 u' *
          (network d).connProbIn (fun _ => p) (box d (2 * m)) u' (u' + v') :=
        mul_le_mul hX hY (Network.connProbIn_nonneg ..) (Network.connProbIn_nonneg ..)
    _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * m)) 0 (u' + v') :=
        (network d).connProbIn_mul_connProbIn_le (fun _ => p) (box d (2 * m)) 0 u' (u' + v')
    _ = _ := by rw [hsum]

/-- Some site of the sphere of radius `m` is joined to `0` in the box of radius `m` with a squared
probability at least `1 / 3` over the constant of the even step, when `2 m ≤ n` and `λ n ≤ 1`. -/
private theorem exists_mem_sphere_sq_ge (hd : 0 < d) (hp : 0 < p) (hmn : 2 * m ≤ n)
    (hlam : invCorrLength d p * n ≤ 1) : ∃ u ∈ sphere d m,
    1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) ≤
      (network d).connProbIn (fun _ => p) (box d m) 0 u ^ 2 := by
  obtain ⟨u, hu, hexp⟩ := exists_mem_sphere_le_connProbIn hd hp m
  refine ⟨u, hu, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hP0 : 0 ≤ (network d).connProbIn (fun _ => p) (box d m) 0 u := Network.connProbIn_nonneg ..
  have hmn' : (2 * m + 1 : ℝ) ≤ 1 + n := by exact_mod_cast (by omega : 2 * m + 1 ≤ 1 + n)
  have hcard : 2 * (d : ℝ) * (2 * m + 1) ^ (d - 1) ≤ 2 * d * (1 + n : ℝ) ^ (d - 1) := by
    gcongr
  have hE : (1 / 3 : ℝ) ≤ Real.exp (-(invCorrLength d p * m)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    have hmul : invCorrLength d p * ((2 * m : ℕ) : ℝ) ≤ 1 :=
      calc invCorrLength d p * ((2 * m : ℕ) : ℝ) ≤ invCorrLength d p * n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (invCorrLength_nonneg d p)
        _ ≤ 1 := hlam
    have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    refine h1.trans (Real.exp_le_exp.2 ?_)
    push_cast at hmul ⊢
    linarith
  have hEP : Real.exp (-(invCorrLength d p * m)) ≤
      2 * d * (1 + n : ℝ) ^ (d - 1) * (network d).connProbIn (fun _ => p) (box d m) 0 u :=
    hexp.trans (mul_le_mul_of_nonneg_right hcard hP0)
  have hsq : (1 / 3 : ℝ) ≤ (2 * d * (1 + n : ℝ) ^ (d - 1) *
      (network d).connProbIn (fun _ => p) (box d m) 0 u) ^ 2 :=
    hE.trans (pow_le_pow_left₀ (Real.exp_nonneg _) hEP 2)
  have hden : (0 : ℝ) < (2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1)) := by
    have : (0 : ℝ) < (1 + n : ℝ) ^ (2 * (d - 1)) := pow_pos (by positivity) _
    have : (0 : ℝ) < (2 * d) := by positivity
    positivity
  rw [div_le_iff₀ hden]
  calc (1 / 3 : ℝ) ≤ (2 * d * (1 + n : ℝ) ^ (d - 1) *
        (network d).connProbIn (fun _ => p) (box d m) 0 u) ^ 2 := hsq
    _ = (network d).connProbIn (fun _ => p) (box d m) 0 u ^ 2 *
        ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) := by ring

/-- An even number of steps along an axis, from a site of the box of radius `n` and inside the box
of radius `2 n`. -/
theorem le_connProbIn_box_add_axis (hd : 0 < d) (hp : 0 < p) (hmn : 2 * m ≤ n)
    (hlam : invCorrLength d p * n ≤ 1) (ha : supNorm a ≤ n) (i : Fin d) (s : ℤˣ) :
    1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) ≤
      (network d).connProbIn (fun _ => p) (box d (2 * n)) a
        (a + ((s : ℤ) * (2 * m)) • step i) := by
  obtain ⟨u, hu, hsq⟩ := exists_mem_sphere_sq_ge hd hp hmn hlam
  have hsub : (a + ·) '' (box d (2 * m) : Set (Site d)) ⊆ (box d (2 * n) : Set (Site d)) := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [Finset.mem_coe, mem_box] at hw ⊢
    have := supNorm_add_le a w
    omega
  have htr := connProbIn_add_left p a (box d (2 * m) : Set (Site d)) 0
    (((s : ℤ) * (2 * m)) • step i)
  rw [add_zero] at htr
  calc 1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1)))
      ≤ (network d).connProbIn (fun _ => p) (box d m) 0 u ^ 2 := hsq
    _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * m)) 0 (((s : ℤ) * (2 * m)) • step i) :=
        connProbIn_sq_le_connProbIn_axis p hu hd i s
    _ = (network d).connProbIn (fun _ => p) ((a + ·) '' (box d (2 * m) : Set (Site d))) a
        (a + ((s : ℤ) * (2 * m)) • step i) := htr.symm
    _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) a
        (a + ((s : ℤ) * (2 * m)) • step i) := Network.connProbIn_mono_left (fun _ => p) hsub _ _

/-- One step along an axis inside a set. -/
theorem le_connProbIn_add_step (p : unitInterval) {W : Set (Site d)} (i : Fin d) (s : ℤˣ)
    (ha : a ∈ W) (hb : a + (s : ℤ) • step i ∈ W) :
    (p : ℝ) ≤ (network d).connProbIn (fun _ => p) W a (a + (s : ℤ) • step i) := by
  obtain ⟨e, he⟩ := exists_members_eq a i s
  rw [Network.connProbIn_def, ← bernMeasure_eq_true (fun _ => p) e]
  refine measureReal_mono fun ω hω => Network.conn_of_mem_members (e := e) ?_ ?_ ?_
  · refine Network.inside_eq_true.2 ⟨hω, ?_⟩
    rw [he]
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  · simp [he]
  · simp [he]

/-- Moving a site of the box of radius `n` by `t` steps along the axis `i`, with `|t| ≤ n`, inside
the box of radius `2 n`, costs the factor `(1 / 3 / D) * p`, where `D` is the constant of the even
step. -/
private theorem le_connProbIn_box_two_mul_step (hd : 0 < d) (hp : 0 < p)
    (hlam : invCorrLength d p * n ≤ 1) {a z : Site d} {i : Fin d} {t : ℤ} (ha : supNorm a ≤ n)
    (hz : z = a + t • step i) (ht : t.natAbs ≤ n) (hzn : supNorm z ≤ n) :
    1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) * (p : ℝ) ≤
      (network d).connProbIn (fun _ => p) (box d (2 * n)) a z := by
  obtain ⟨s, hst⟩ : ∃ s : ℤˣ, t = (s : ℤ) * (t.natAbs : ℤ) := by
    rcases Int.natAbs_eq t with h | h
    · exact ⟨1, by rw [Units.val_one, one_mul]; exact h⟩
    · exact ⟨-1, by rw [Units.val_neg, Units.val_one, neg_one_mul]; exact h⟩
  obtain ⟨m, r, hr, hq⟩ : ∃ m r : ℕ, r ≤ 1 ∧ t.natAbs = 2 * m + r :=
    ⟨t.natAbs / 2, t.natAbs % 2, by omega, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Site d, b = a + ((s : ℤ) * (2 * m : ℤ)) • step i := ⟨_, rfl⟩
  have hsplit : z = b + ((s : ℤ) * (r : ℤ)) • step i := by
    rw [hz, hst, hq, hb]
    push_cast
    simp only [mul_add, add_smul, add_assoc]
  have hmn : 2 * m ≤ n := by omega
  have h_even : 1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) ≤
      (network d).connProbIn (fun _ => p) (box d (2 * n)) a b := by
    rw [hb]
    exact le_connProbIn_box_add_axis hd hp hmn hlam ha i s
  have hb_mem : b ∈ (box d (2 * n) : Set (Site d)) := by
    rw [hb]
    refine Finset.mem_coe.2 (mem_box.2 ((supNorm_add_le a _).trans ?_))
    rw [supNorm_zsmul, supNorm_step, mul_one, Int.natAbs_mul, Int.units_natAbs, one_mul]
    omega
  have h_rem : (p : ℝ) ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) b z := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero] at hsplit
      rw [hsplit, Network.connProbIn_self]
      exact p.property.2
    · simp only [Nat.cast_one, mul_one] at hsplit
      rw [hsplit]
      refine le_connProbIn_add_step p (W := (box d (2 * n) : Set (Site d))) i s hb_mem ?_
      rw [← hsplit]
      exact Finset.mem_coe.2 (mem_box.2 (hzn.trans (by omega)))
  calc 1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) * (p : ℝ)
      ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) a b *
          (network d).connProbIn (fun _ => p) (box d (2 * n)) b z :=
        mul_le_mul h_even h_rem p.property.1 (Network.connProbIn_nonneg ..)
    _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) a z :=
        (network d).connProbIn_mul_connProbIn_le (fun _ => p) (box d (2 * n)) a b z

/-- One step along the axis `i` of the chain `pref`, from `pref k` to `pref (k + 1)`, costs the
factor `(1 / 3 / D) * p` inside the box of radius `2 n`. -/
private theorem le_connProbIn_box_two_mul_pref (hd : 0 < d) (hp : 0 < p)
    (hlam : invCorrLength d p * n ≤ 1) {x : Site d} (hx : supNorm x ≤ n) (k : ℕ) (hk : k < d) :
    1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) * (p : ℝ) ≤
      (network d).connProbIn (fun _ => p) (box d (2 * n)) (fun j : Fin d => if (j : ℕ) < k then
        x j else 0) (fun j : Fin d => if (j : ℕ) < k + 1 then x j else 0) := by
  refine le_connProbIn_box_two_mul_step hd hp hlam ?_ (i := ⟨k, hk⟩) (t := x ⟨k, hk⟩) ?_
    ((natAbs_le_supNorm x _).trans hx) ?_
  · exact supNorm_le_iff.2 fun j => by
      split_ifs
      · exact (natAbs_le_supNorm x j).trans hx
      · simp
  · funext j
    by_cases hji : j = ⟨k, hk⟩
    · subst hji
      simp
    · have hjk : (j : ℕ) ≠ k := fun h => hji (Fin.ext h)
      have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
      simp [hlt, step_of_ne hji]
  · exact supNorm_le_iff.2 fun j => by
      split_ifs
      · exact (natAbs_le_supNorm x j).trans hx
      · simp

/-- **The two-point function in a box, below the correlation length**: if `‖x‖ ≤ n` and `λ n ≤ 1`,
then `0` and `x` are joined inside the box of radius `2 n` with a probability at least
`c p ^ d / (1 + n) ^ (2 d (d - 1))`. -/
theorem connProbIn_box_two_mul_ge (hd : 0 < d) (hp : 0 < p) (hx : supNorm x ≤ n)
    (hlam : invCorrLength d p * n ≤ 1) :
    (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (1 + n : ℝ) ^ shortChainExp d ≤
      (network d).connProbIn (fun _ => p) (box d (2 * n)) 0 x := by
  -- `f` is the factor of one coordinate change; `pref k` keeps the first `k` coordinates of `x`
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = 1 / 3 / ((2 * d) ^ 2 * (1 + n : ℝ) ^ (2 * (d - 1))) * (p : ℝ) :=
    ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by
    rw [hf]
    exact mul_nonneg (by positivity) p.property.1
  have hind : ∀ k ≤ d, f ^ k ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) 0
      (fun j : Fin d => if (j : ℕ) < k then x j else 0) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (fun j : Fin d => if (j : ℕ) < 0 then x j else 0) = 0 :=
        funext fun j => by simp
      rw [pow_zero, h0, Network.connProbIn_self]
    | succ k ih =>
      rw [pow_succ]
      have hstep : f ≤ (network d).connProbIn (fun _ => p) (box d (2 * n))
          (fun j : Fin d => if (j : ℕ) < k then x j else 0)
          (fun j : Fin d => if (j : ℕ) < k + 1 then x j else 0) := by
        rw [hf]
        exact le_connProbIn_box_two_mul_pref hd hp hlam hx k (by omega)
      calc f ^ k * f
          ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) 0
              (fun j : Fin d => if (j : ℕ) < k then x j else 0) * f :=
            mul_le_mul_of_nonneg_right (ih (by omega)) hf0
        _ ≤ (network d).connProbIn (fun _ => p) (box d (2 * n)) 0
              (fun j : Fin d => if (j : ℕ) < k then x j else 0) *
            (network d).connProbIn (fun _ => p) (box d (2 * n))
              (fun j : Fin d => if (j : ℕ) < k then x j else 0)
              (fun j : Fin d => if (j : ℕ) < k + 1 then x j else 0) :=
            mul_le_mul_of_nonneg_left hstep (Network.connProbIn_nonneg ..)
        _ ≤ _ := (network d).connProbIn_mul_connProbIn_le (fun _ => p) (box d (2 * n)) 0 _ _
  have hfin : (fun j : Fin d => if (j : ℕ) < d then x j else 0) = x :=
    funext fun j => by simp [j.isLt]
  have hpow : f ^ d = (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (1 + n : ℝ) ^ shortChainExp d := by
    rw [hf, shortBoxConst_def, shortChainExp_def]
    push_cast
    simp only [div_pow, mul_pow, one_pow, ← pow_mul]
    rw [show 2 * (d - 1) * d = 2 * d * (d - 1) by ring]
    ring
  have hmain := hind d le_rfl
  rw [hfin] at hmain
  exact (le_of_eq hpow.symm).trans hmain

/-! ### Both ends of the subcritical phase -/

/-- If `λ ≤ 1 / 2`, then the bias is at least `1 / (4 d)`. -/
theorem one_div_four_mul_le_of_invCorrLength_le (hd : 0 < d) (hp : 0 < p)
    (h : invCorrLength d p ≤ 1 / 2) : 1 / (4 * d : ℝ) ≤ p := by
  have hp' : (0 : ℝ) < p := hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 2 * d * p := mul_pos (mul_pos two_pos hd') hp'
  have hlog : -Real.log (2 * d * p) ≤ 1 / 2 := (neg_log_le_invCorrLength d p).trans h
  have hexp : Real.exp (-(1 / 2)) ≤ 2 * d * p := by
    have h' := Real.exp_le_exp.2 (show -(1 / 2 : ℝ) ≤ Real.log (2 * d * p) by linarith)
    rwa [Real.exp_log hpos] at h'
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Below the critical bias `1 / (1 - p)` is bounded. -/
theorem one_div_one_sub_le_forty (hd : 2 ≤ d) (hpc : p < criticalBias d) :
    1 / (1 - (p : ℝ)) ≤ 40 := by
  have h39 : (p : ℝ) ≤ 39 / 40 :=
    (show (p : ℝ) < criticalBias d from hpc).le.trans (criticalBias_le hd)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- In the subcritical phase the two-point function tends to `0` along an axis. -/
theorem tendsto_twoPoint_nsmul_step (hp : 0 < p) (hpc : p < criticalBias d) (i : Fin d) :
    Tendsto (fun n : ℕ => twoPoint p 0 (n • step i)) atTop (𝓝 0) := by
  have hl : 0 < invCorrLength d p := invCorrLength_pos i.pos hp hpc
  refine squeeze_zero (fun n => twoPoint_nonneg ..) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hl)))
  calc twoPoint p 0 (n • step i)
      ≤ Real.exp (-(invCorrLength d p * supNorm (n • step i))) :=
        twoPoint_le_exp_neg_mul_supNorm p _
    _ = Real.exp (-invCorrLength d p) ^ n := by
        rw [supNorm_nsmul_step, ← Real.exp_natCast_mul]
        ring_nf

/-- If `g n → c < 0`, then `exp (n g n) → 0`. -/
private theorem tendsto_exp_nat_mul_of_tendsto_neg {g : ℕ → ℝ} {c : ℝ} (hc : c < 0)
    (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * g n)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_neg hc hg)

/-- The ratio `τ(0, m n eᵢ) / (k τ(0, n eᵢ) ^ s)` is at most `k⁻¹ exp (n (s L - m λ))`, where
`L = -log τ(0, n eᵢ) / n` and `λ = λ(p)`. -/
private theorem twoPoint_axis_ratio_le (hp : 0 < p) {k s : ℝ} (hk : 0 < k) (i : Fin d)
    {m n : ℕ} (hn : n ≠ 0) :
    twoPoint p 0 ((m * n) • step i) / (k * twoPoint p 0 (n • step i) ^ s) ≤
      k⁻¹ * Real.exp ((n : ℝ) * (s * (-Real.log (twoPoint p 0 (n • step i)) / n) -
        m * invCorrLength d p)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have ht : 0 < twoPoint p 0 (n • step i) := twoPoint_pos hp _ _
  have hT : twoPoint p 0 ((m * n) • step i) ≤
      Real.exp (-(invCorrLength d p * ((m : ℝ) * n))) := by
    have h := twoPoint_le_exp_neg_mul_supNorm p ((m * n) • step i)
    rwa [supNorm_nsmul_step, Nat.cast_mul] at h
  have hexp : Real.exp ((n : ℝ) * (s * (-Real.log (twoPoint p 0 (n • step i)) / n) -
      m * invCorrLength d p)) = Real.exp (-(invCorrLength d p * ((m : ℝ) * n))) /
      Real.exp (Real.log (twoPoint p 0 (n • step i)) * s) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [Real.rpow_def_of_pos ht, hexp]
  calc twoPoint p 0 ((m * n) • step i) /
        (k * Real.exp (Real.log (twoPoint p 0 (n • step i)) * s))
      ≤ Real.exp (-(invCorrLength d p * ((m : ℝ) * n))) /
        (k * Real.exp (Real.log (twoPoint p 0 (n • step i)) * s)) :=
        div_le_div_of_nonneg_right hT (mul_nonneg hk.le (Real.exp_pos _).le)
    _ = k⁻¹ * (Real.exp (-(invCorrLength d p * ((m : ℝ) * n))) /
        Real.exp (Real.log (twoPoint p 0 (n • step i)) * s)) := by ring

/-- In the subcritical phase `τ_p(0, m n eᵢ)` is much smaller than `τ_p(0, n eᵢ) ^ s` for every
exponent `s < m`. -/
theorem tendsto_twoPoint_mul_nsmul_step_div (hp : 0 < p) (hpc : p < criticalBias d) (i : Fin d)
    {m : ℕ} {s k : ℝ} (hs : s < m) (hk : 0 < k) :
    Tendsto (fun n : ℕ => twoPoint p 0 ((m * n) • step i) / (k * twoPoint p 0 (n • step i) ^ s))
      atTop (𝓝 0) := by
  have hlam : 0 < invCorrLength d p := invCorrLength_pos i.pos hp hpc
  have hL := ((tendsto_decayRate p (step i)).const_mul s).sub_const (m * invCorrLength d p)
  rw [decayRate_step] at hL
  have hc : s * invCorrLength d p - m * invCorrLength d p < 0 := by
    have : s * invCorrLength d p - m * invCorrLength d p = (s - m) * invCorrLength d p := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (by linarith) hlam
  have hlim : Tendsto (fun n : ℕ => k⁻¹ * Real.exp ((n : ℝ) *
      (s * (-Real.log (twoPoint p 0 (n • step i)) / n) - m * invCorrLength d p)))
      atTop (𝓝 0) := by
    have h := (tendsto_exp_nat_mul_of_tendsto_neg hc hL).const_mul k⁻¹
    rwa [mul_zero] at h
  refine squeeze_zero' (.of_forall fun n => div_nonneg (twoPoint_nonneg ..)
    (mul_nonneg hk.le (Real.rpow_nonneg (twoPoint_nonneg ..) s))) ?_ hlim
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact twoPoint_axis_ratio_le hp hk i hn

end Percolation.Lattice
