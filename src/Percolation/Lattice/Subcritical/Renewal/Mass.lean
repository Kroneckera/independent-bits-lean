/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Cutting
public import Percolation.Lattice.Subcritical.Renewal.Travel

/-!
# The mass of the renewal step kernel

Outline: `GUIDE.md` §12.11.

Let `t ≠ 0` be a tilt with `exp (t · v) τ(0, v) ≤ 1` for all sites `v`, and suppose that `τ(0, v)`
decays exponentially. The tilted kernels satisfy the renewal equation `H = P + f ⋆ H` of
`Lattice.tilted_reach_eq`, where `f = renewalStep p t true` is the kernel of one step. This file
bounds the total mass of `f` from above and its values at a few sites from below.

*Upper bound.* Multiply the equation by `exp (-ε t · v)` with `0 < ε < 1` and sum over `v`. This
weight is multiplicative, so the masses satisfy `Ĥ = P̂ + f̂ Ĥ`. The mass `Ĥ` is finite, because
`exp ((1 - ε) t · v) τ(0, v) ≤ exp (-ε κ ‖v‖)`, and it is positive, because `H` charges a single
bond. So `f̂ ≤ 1`. For `ε → 0` this gives `∑ f ≤ 1`.

*Lower bounds.* One cluster with `m` bonds and `n + 1` sites that is a segment contributes at least
`p ^ m (1 - p) ^ (2 d n)` to `f`. A bond of height one is a segment. So is the path `s, s', s`,
where the step `s` has height one and the step `s'` has a height in `[0, 1)`: its two inner sites
have heights at distance less than one, so neither of them is clean.

* `Lattice.pow_mul_pow_le_renewalStep`, `Lattice.le_renewalStep_step`,
  `Lattice.le_renewalStep_detour`: the lower bounds.
* `Lattice.tsum_mul_reach_eq`: the renewal equation, summed against a multiplicative weight.
* `Lattice.summable_renewalStep`, `Lattice.tsum_renewalStep_le_one`: **the step kernel has total
  mass at most one**.
-/

@[expose] public section

open BernoulliCube Filter
open scoped ENNReal Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x y v : Site d} {A : Finset (Bond d)} {t : Fin d → ℝ}

/-! ### Clusters that are paths -/

/-- The only site of the cluster without bonds is its root. -/
@[simp]
theorem clusterSites_empty (x : Site d) : clusterSites x ∅ = {x} := rfl

/-- A cluster can be extended by a signed step from one of its sites. -/
theorem IsCluster.exists_insert (hA : IsCluster x A) (hy : y ∈ clusterSites x A) (i : Fin d)
    (σ : ℤˣ) : ∃ B, IsCluster x B ∧ B.card ≤ A.card + 1 ∧
      clusterSites x B = insert (y + (σ : ℤ) • step i) (clusterSites x A) := by
  obtain ⟨e, he⟩ := exists_members_eq y i σ
  have hsites : clusterSites x (insert e A) =
      insert (y + (σ : ℤ) • step i) (clusterSites x A) := by
    rw [clusterSites, Finset.biUnion_insert, he, Finset.insert_union, Finset.insert_comm,
      Finset.singleton_union, Finset.insert_comm x, ← clusterSites, Finset.insert_eq_of_mem]
    exact Finset.mem_insert_of_mem hy
  have hle := (network d).conn_mono (monotone_onesPoint (Finset.subset_insert e A))
  refine ⟨insert e A, fun z hz => ?_, Finset.card_insert_le e A, hsites⟩
  rw [hsites, Finset.mem_insert] at hz
  rcases hz with rfl | hz
  · exact Setoid.trans' _ (hle (hA y hy)) (Network.conn_of_mem_members (e := e)
      (decide_eq_true (Finset.mem_insert_self e A)) (by simp [he]) (by simp [he]))
  · exact hle (hA z hz)

/-- One cluster bounds the renewal step kernel from below: a segment from `0` to `v` with at most
`m` bonds and at most `n + 1` sites contributes at least `p ^ m * (1 - p) ^ (2 d n)`. -/
theorem pow_mul_pow_le_renewalStep (hp1 : p < 1) {c : Bool} {m n : ℕ} (hA : IsCluster 0 A)
    (hm : A.card ≤ m) (hn : (clusterSites 0 A).card ≤ n + 1) (hv : v ∈ clusterSites 0 A)
    (h0 : 0 < tiltHeight t v) (hr : c = true → (tiltHeight t).Rooted (clusterSites 0 A))
    (hcut : (tiltHeight t).NoCut (clusterSites 0 A) v)
    (htop : (tiltHeight t).Topped (clusterSites 0 A) v) :
    (p : ℝ) ^ m * (1 - p) ^ (2 * d * n) ≤ renewalStep p t c v := by
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 hp1
  have hseg : (p : ℝ) ^ m * (1 - p) ^ (2 * d * (n + 1)) ≤
      ((tiltHeight t).segment p c v).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (Height.segment_ne_top _ p c v),
      ENNReal.ofReal_mul (pow_nonneg p.property.1 _), ENNReal.ofReal_pow p.property.1,
      ENNReal.ofReal_pow hq.le]
    refine (pow_mul_pow_le_clusterWeight p hm hn).trans ?_
    exact le_tsum (fun A : {A : Finset (Bond d) | IsCluster 0 A ∧
      ((v ∈ clusterSites 0 A ∧ 0 < tiltHeight t v ∧
        (c = true → (tiltHeight t).Rooted (clusterSites 0 A))) ∧
        (tiltHeight t).NoCut (clusterSites 0 A) v) ∧ (tiltHeight t).Topped (clusterSites 0 A) v} =>
        clusterWeight p 0 A.val) ⟨A, hA, ⟨⟨hv, h0, hr⟩, hcut⟩, htop⟩
  have hexp : 1 ≤ Real.exp (∑ i, t i * v i) := Real.one_le_exp <| by
    rw [← norm_mul_tiltHeight]
    exact mul_nonneg (norm_nonneg t) h0.le
  rw [renewalStep, tilted, le_inv_mul_iff₀ (pow_pos hq _)]
  calc (1 - p : ℝ) ^ (2 * d) * ((p : ℝ) ^ m * (1 - p) ^ (2 * d * n))
      = (p : ℝ) ^ m * (1 - p) ^ (2 * d * (n + 1)) := by ring
    _ ≤ ((tiltHeight t).segment p c v).toReal := hseg
    _ ≤ _ := le_mul_of_one_le_left ENNReal.toReal_nonneg hexp

/-- **A single bond is a renewal step**: `p (1 - p) ^ (2 d) ≤ f(s)` for a signed step `s` of
height one. -/
theorem le_renewalStep_step (hp1 : p < 1) {i : Fin d} {σ : ℤˣ}
    (hr : (tiltHeight t).HasAxis i σ) (c : Bool) :
    (p : ℝ) * (1 - p) ^ (2 * d) ≤ renewalStep p t c ((σ : ℤ) • step i) := by
  obtain ⟨A, hA, hcard, hsites⟩ := (isCluster_empty (0 : Site d)).exists_insert
    (self_mem_clusterSites 0 ∅) i σ
  have hs : clusterSites 0 A = {(σ : ℤ) • step i, 0} := by
    rw [hsites, zero_add, clusterSites_empty]
  have hr' : tiltHeight t ((σ : ℤ) • step i) = 1 := hr
  have h := pow_mul_pow_le_renewalStep (p := p) (t := t) (c := c) (m := 1) (n := 1)
    (v := (σ : ℤ) • step i) hp1 hA hcard (hs ▸ Finset.card_le_two) (by simp [hs])
    (by rw [hr']; exact one_pos) (fun _ x hx hx0 => ?_) (fun z hz => ?_) fun x hx hxv => ?_
  · simpa using h
  · rw [hs, Finset.mem_insert, Finset.mem_singleton, or_iff_left hx0] at hx
    exact (hx ▸ hr').ge
  · have hz' := hz.1
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl <;> simp
  · rw [hs, Finset.mem_insert, Finset.mem_singleton, or_iff_right hxv] at hx
    rw [hx, hr', map_zero, sub_self]

/-- **A detour is a renewal step**: `p ^ 3 (1 - p) ^ (6 d) ≤ f(2 s + s')` for a signed step `s` of
height one and another signed step `s'` whose height is in `[0, 1)`. The two inner sites `s` and
`s + s'` of the path have heights at distance less than one, so neither is clean. -/
theorem le_renewalStep_detour (hp1 : p < 1) {i j : Fin d} {σ σ' : ℤˣ}
    (hr : (tiltHeight t).HasAxis i σ) (h0 : 0 ≤ tiltHeight t ((σ' : ℤ) • step j))
    (h1 : tiltHeight t ((σ' : ℤ) • step j) < 1) (c : Bool) :
    (p : ℝ) ^ 3 * (1 - p) ^ (6 * d) ≤
      renewalStep p t c ((2 * σ : ℤ) • step i + (σ' : ℤ) • step j) := by
  set s : Site d := (σ : ℤ) • step i with hs
  set s' : Site d := (σ' : ℤ) • step j with hs'
  have hr' : tiltHeight t s = 1 := hr
  have hne : s' ≠ 0 := units_smul_step_ne_zero j σ'
  obtain ⟨A, hA, hcA, hsA⟩ := (isCluster_empty (0 : Site d)).exists_insert
    (self_mem_clusterSites 0 ∅) i σ
  obtain ⟨B, hB, hcB, hsB⟩ := hA.exists_insert (y := s) (by simp [hsA, ← hs]) j σ'
  obtain ⟨C, hC, hcC, hsC⟩ := hB.exists_insert (y := s + s') (by simp [hsB, ← hs']) i σ
  have hv : (2 * σ : ℤ) • step i + s' = s + s' + s := by rw [mul_smul, two_smul]; abel
  have hsites : ∀ x, x ∈ clusterSites 0 C ↔ x = s + s' + s ∨ x = s + s' ∨ x = s ∨ x = 0 := by
    intro x
    simp only [hsC, hsB, hsA, clusterSites_empty, Finset.mem_insert, Finset.mem_singleton, ← hs,
      ← hs', zero_add]
  have hcard : (clusterSites 0 C).card ≤ 4 := by
    have : clusterSites 0 C = {s + s' + s, s + s', s, 0} := by ext x; simp [hsites]
    exact this ▸ Finset.card_le_four
  have h := pow_mul_pow_le_renewalStep (p := p) (t := t) (c := c) (m := 3) (n := 3)
    (v := s + s' + s) hp1 hC (by rw [Finset.card_empty] at hcA; omega) hcard (by simp [hsites])
    (by simp only [map_add, hr']; linarith) (fun _ x hx hx0 => ?_) (fun z hz hz0 hzv => ?_)
    fun x hx hxv => ?_
  · rw [hv]
    convert h using 3
    ring
  · rcases (hsites x).1 hx with rfl | rfl | rfl | rfl
    · simp only [map_add, hr']; linarith
    · simp only [map_add, hr']; linarith
    · exact hr'.ge
    · exact absurd rfl hx0
  · rcases (hsites z).1 hz.1 with rfl | rfl | rfl | rfl
    · exact lt_irrefl _ hzv
    · have := hz.2 s ((hsites s).2 (by simp)) (by
        simp only [map_add, hr', abs_lt]; constructor <;> linarith)
      exact hne (by simpa using this)
    · have := hz.2 (s + s') ((hsites _).2 (by simp)) (by
        simp only [map_add, hr', abs_lt]; constructor <;> linarith)
      exact hne (by simpa using this)
    · simp at hz0
  · rcases (hsites x).1 hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hxv
    · simp only [map_add, hr']; linarith
    · simp only [map_add, hr']; linarith
    · simp only [map_add, map_zero, hr']; linarith

/-! ### The total mass -/

/-- The convolution structure of the renewal equation, summed over all sites: for a multiplicative
weight `φ` the mass of `reach true` is that of `direct true` plus the product of the masses of the
step kernel and of `reach true`. -/
theorem tsum_mul_reach_eq (r : Height d) (hp1 : p < 1) {φ : Site d → ℝ≥0∞}
    (hφ : ∀ x y, φ (x + y) = φ x * φ y) :
    ∑' v, φ v * r.reach p true v = ∑' v, φ v * r.direct p true v +
      (∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ z * r.segment p true z)) *
        ∑' v, φ v * r.reach p true v := by
  have key : ∀ v, φ v * r.reach p true v = φ v * r.direct p true v +
      ∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ z * r.segment p true z) *
        (φ (v - z) * r.reach p true (v - z)) := fun v => by
    conv_lhs => rw [r.reach_eq hp1 true v]
    rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine congrArg (φ v * r.direct p true v + ·) (tsum_congr fun z => ?_)
    rw [show φ v = φ z * φ (v - z) by rw [← hφ, add_sub_cancel]]
    ring
  conv_lhs => rw [tsum_congr key]
  rw [tsum_add, tsum_comm, ← ENNReal.tsum_mul_right]
  refine congrArg ((∑' v, φ v * r.direct p true v) + ·) (tsum_congr fun z => ?_)
  rw [ENNReal.tsum_mul_left]
  exact congrArg ((ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ z * r.segment p true z) * ·)
    ((Equiv.subRight z).tsum_eq fun v => φ v * r.reach p true v)

/-- With a slightly smaller tilt the two-point function decays exponentially: this is
`(exp (t · v) τ) ^ (1 - ε) τ ^ ε ≤ exp (-ε κ ‖v‖)`. -/
theorem exp_mul_twoPoint_le (hp0 : 0 < p) {κ : ℝ}
    (h1 : ∀ y : Site d, Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (v : Site d) :
    Real.exp ((1 - ε) * ∑ i, t i * v i) * twoPoint p 0 v ≤ Real.exp (-(ε * κ * supNorm v)) := by
  have hτ := twoPoint_pos hp0 0 v
  have h1' : (∑ i, t i * v i) + Real.log (twoPoint p 0 v) ≤ 0 := by
    have h := Real.log_nonpos (by positivity) (h1 v)
    rwa [Real.log_mul (Real.exp_ne_zero _) hτ.ne', Real.log_exp] at h
  have h2' := (Real.log_le_iff_le_exp hτ).2 (h2 v)
  nth_rw 1 [← Real.exp_log hτ]
  rw [← Real.exp_add, Real.exp_le_exp]
  calc (1 - ε) * ∑ i, t i * v i + Real.log (twoPoint p 0 v)
      = (1 - ε) * ((∑ i, t i * v i) + Real.log (twoPoint p 0 v)) +
          ε * Real.log (twoPoint p 0 v) := by ring
    _ ≤ (1 - ε) * 0 + ε * -(κ * supNorm v) := by gcongr
    _ = -(ε * κ * supNorm v) := by ring

/-- With a slightly smaller tilt the mass of the step kernel is at most one: in the renewal equation
`H = P + f ⋆ H`, summed over all sites, the mass of `H` is finite and not zero. -/
theorem sum_exp_mul_renewalStep_le_one (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (h1 : ∀ y : Site d, Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (s : Finset (Site d)) :
    ∑ v ∈ s, Real.exp (-ε * ∑ i, t i * v i) * renewalStep p t true v ≤ 1 := by
  set r := tiltHeight t
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 hp1
  let φ : Site d → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp ((1 - ε) * ∑ i, t i * v i))
  have hφ : ∀ x y, φ (x + y) = φ x * φ y := fun x y => by
    simp only [φ]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add,
      ← Finset.sum_add_distrib]
    simp [mul_add]
  set M := ∑' v, φ v * r.reach p true v with hM
  -- the mass of `H` is finite
  have htop : M ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (tsum_le_tsum fun v => ?_)
      (tsum_exp_neg_mul_supNorm_le d (mul_pos hε hκ)))
    refine (mul_le_mul_right (r.reach_le_twoPoint p true v) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (exp_mul_twoPoint_le hp0 h1 h2 hε hε1 v)
  -- it is positive because of a single bond
  have hpos : M ≠ 0 := by
    obtain ⟨i, σ, hi⟩ := exists_hasAxis_tiltHeight ht
    have hstep := (mul_pos (show (0 : ℝ) < p from hp0) (pow_pos hq (2 * d))).trans_le
      (le_renewalStep_step hp1 hi true)
    intro h0
    have h := tsum_eq_zero_iff.1 (hM.symm.trans h0) ((σ : ℤ) • step i)
    have hreach : r.reach p true ((σ : ℤ) • step i) = 0 :=
      (mul_eq_zero.1 h).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hseg := le_antisymm (((r.segment_le_direct p true _).trans
      (r.direct_le_reach p true _)).trans_eq hreach) zero_le
    rw [renewalStep, tilted, hseg] at hstep
    simp at hstep
  have hmass : ∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ z * r.segment p true z) ≤ 1 := by
    rw [← ENNReal.mul_le_mul_iff_left hpos htop, one_mul]
    exact le_add_self.trans_eq (tsum_mul_reach_eq r hp1 hφ).symm
  have hterm : ∀ v, Real.exp (-ε * ∑ i, t i * v i) * renewalStep p t true v =
      ((ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ v * r.segment p true v)).toReal := fun v => by
    rw [renewalStep, tilted, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      show (1 - ε) * ∑ i, t i * v i = -ε * ∑ i, t i * v i + ∑ i, t i * v i by ring, Real.exp_add]
    ring
  have hne : ∀ v ∈ s, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (φ v * r.segment p true v) ≠ ∞ :=
    fun v _ => ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum _ v).trans hmass)
  rw [Finset.sum_congr rfl fun v _ => hterm v, ← ENNReal.toReal_sum hne]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((sum_le_tsum s).trans (hmass.trans_eq ENNReal.ofReal_one.symm))

/-- Every finite sum of values of the step kernel is at most one. -/
theorem sum_renewalStep_le_one (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (h1 : ∀ y : Site d, Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) (s : Finset (Site d)) :
    ∑ v ∈ s, renewalStep p t true v ≤ 1 := by
  have hlim : Tendsto (fun ε : ℝ => ∑ v ∈ s, Real.exp (-ε * ∑ i, t i * v i) *
      renewalStep p t true v) (𝓝[>] 0) (𝓝 (∑ v ∈ s, renewalStep p t true v)) := by
    have h : Continuous fun ε : ℝ => ∑ v ∈ s, Real.exp (-ε * ∑ i, t i * v i) *
      renewalStep p t true v := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact sum_exp_mul_renewalStep_le_one hp0 hp1 ht hκ h1 h2 hε.1 hε.2 s

/-- The step kernel is summable. -/
theorem summable_renewalStep (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (h1 : ∀ y : Site d, Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) :
    Summable (renewalStep p t true) :=
  summable_of_sum_le (renewalStep_nonneg p t true) (sum_renewalStep_le_one hp0 hp1 ht hκ h1 h2)

/-- **The step kernel has total mass at most one.** -/
theorem tsum_renewalStep_le_one (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (h1 : ∀ y : Site d, Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) :
    ∑' v, renewalStep p t true v ≤ 1 :=
  Real.tsum_le_of_sum_le (renewalStep_nonneg p t true)
    (sum_renewalStep_le_one hp0 hp1 ht hκ h1 h2)

end Percolation.Lattice
