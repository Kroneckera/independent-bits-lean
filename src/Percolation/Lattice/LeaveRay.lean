/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import Percolation.Lattice.Detour
public import Percolation.Lattice.Ruler
public import Percolation.Network.LastVisit

/-!
# Leaving a coordinate ray

How probable is it that `0` is connected to a site `x`, but not to its neighbour `eᵢ`? If `x` is
close to `0` on the ray `0, eᵢ, 2 eᵢ, …`, this is improbable, because the only shortest path goes
through `eᵢ`. This file shows that for all other sites `x` it is not so improbable, in comparison
with `τ(0, x)`. So the values of the two-point function recognize the sites on the ray that are not
too far from `0`.

* `Lattice.pow_mul_connProbIn_compl_le`: a connection from `x` to `y` without `z`, together with
  closed bonds at `z`, is a connection that does not reach `z`.
* `Lattice.mul_pow_le_connProbIn_bump`: a path from `eⱼ` to `L eᵢ` can avoid `eᵢ` with a step down
  in each of the columns `2, …, L - 1`.
* `Lattice.twoPoint_le_mul_connProbIn_compl`: **leaving the ray**. If `x` is not one of the sites
  `0, eᵢ, …, L eᵢ`, then `τ(0, x)` is at most a constant, which depends on `d`, `L` and `p`, times
  the probability that `0` is connected to `x` without `eᵢ`. Consider the last visit `T eᵢ` of a
  path to these sites. If `T < L`, the path could have left the ray at once, by a shift of the
  segment from `0` to `T eᵢ`. If `T = L`, it could have avoided `eᵢ` by a bump.
* `Lattice.twoPoint_le_mul_measureReal_conn_not_conn`: the same with the event that `0` is connected
  to `x` and not to `eᵢ`.
* `Lattice.exists_eq_nsmul_step_of_sq_lt`: a test with values of the two-point function only. If
  `(τ(0, x) - τ(0, eᵢ) τ(eᵢ, x))² < τ(0, eᵢ)³ τ(0, x)²` and `p` is small, then `x = a eᵢ` with
  `1 ≤ a ≤ 10 p ^ (-1 / 2)`.

The source is the chapter on thirteen points of *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {i j : Fin d}

/-! ### Avoiding a neighbour -/

/-- The probability that `x` is connected to `y` and not to `z` is at most the surplus
`τ(x, y) - τ(x, z) τ(z, y)` of Harris' inequality. -/
theorem measureReal_conn_not_conn_le (p : unitInterval) (x y z : Site d) :
    (law d p).real {ω | (network d).conn ω x y ∧ ¬(network d).conn ω x z} ≤
      twoPoint p x y - twoPoint p x z * twoPoint p z y := by
  have hm := (network d).measurableSet_setOf_conn
  have h := measureReal_inter_add_sdiff (μ := law d p) (s := {ω | (network d).conn ω x y}) (hm x z)
  have h₁ : twoPoint p x z * twoPoint p z y ≤
      (law d p).real ({ω | (network d).conn ω x y} ∩ {ω | (network d).conn ω x z}) :=
    (mul_le_bernMeasure_inter (fun _ => p) ((network d).isUpperSet_setOf_conn x z)
      ((network d).isUpperSet_setOf_conn z y) (hm x z) (hm z y)).trans
        (measureReal_mono fun ω hω => ⟨((network d).conn ω).trans' hω.1 hω.2, hω.1⟩)
  rw [twoPoint_def p x y, ← h]
  exact le_sub_iff_add_le'.2 (add_le_add_left h₁ _)

/-- **Isolating a site**: a connection from `x` to `y` that avoids `z` does not depend on the bonds
at `z`, and if they are closed, `x` is not connected to `z`. -/
theorem pow_mul_connProbIn_compl_le (p : unitInterval) {x y z : Site d} (hxz : x ≠ z) :
    (1 - p : ℝ) ^ (2 * d) * (network d).connProbIn (fun _ => p) {z}ᶜ x y ≤
      (law d p).real {ω | (network d).conn ω x y ∧ ¬(network d).conn ω x z} := by
  have h := bernMeasure_inter_eq_mul_of_dependsOn (fun _ : Bond d => p)
    (measurableSet_forall_mem_eq (incidentBonds z) false)
    ((network d).measurableSet_setOf_conn_inside {z}ᶜ x y)
    (dependsOn_forall_mem_eq (incidentBonds z) false) ((network d).dependsOn_conn_inside {z}ᶜ x y)
    (Set.disjoint_left.2 fun e he h => h (mem_incidentBonds.1 he) rfl)
  rw [bernMeasure_forall_mem_false, Finset.prod_const, card_incidentBonds] at h
  rw [Network.connProbIn_def, ← h]
  refine measureReal_mono fun ω hω => ⟨(network d).conn_of_conn_inside hω.2, fun hxz' => ?_⟩
  obtain ⟨e, he, hz, -⟩ :=
    Network.exists_mem_members_of_conn (((network d).conn ω).symm' hxz') hxz.symm
  simp [hω.1 e (mem_incidentBonds.2 hz)] at he

/-- A segment of `n` bonds that avoids the site `z` connects its ends with probability at least
`p ^ n`, without `z`. -/
theorem pow_le_connProbIn_compl (p : unitInterval) {x z : Site d} (i : Fin d) {n : ℕ}
    (h : ∀ l ≤ n, x + l • step i ≠ z) :
    (p : ℝ) ^ n ≤ (network d).connProbIn (fun _ => p) {z}ᶜ x (x + n • step i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (p : ℝ) ≤ (network d).connProbIn (fun _ => p) {z}ᶜ (x + n • step i)
        (x + (n + 1) • step i) := by
      have := le_connProbIn_compl p i (.inl rfl) (h n n.le_succ)
        (by rw [one_smul, add_assoc, ← succ_nsmul]; exact h (n + 1) le_rfl)
      rwa [one_smul, add_assoc, ← succ_nsmul] at this
    rw [pow_succ]
    exact (mul_le_mul (ih fun l hl => h l (hl.trans n.le_succ)) h₁ (unitInterval.nonneg p)
      ((network d).connProbIn_nonneg _ _ _ _)).trans
        ((network d).connProbIn_mul_connProbIn_le _ _ _ _ _)

/-! ### A bump -/

/-- The bonds of the ladder paths with the step down in the columns `k ≥ 2` avoid `eᵢ`. -/
private theorem members_subset_of_mem_ladderPath (hij : i ≠ j) {a k : ℕ} (hk : 2 ≤ k)
    {e : Bond d} (he : e ∈ ladderPath i j a k) :
    ((network d).members e : Set (Site d)) ⊆ {step i}ᶜ := by
  have hi : ∀ l : ℕ, l ≠ 1 → l • step i ≠ step i := fun l hl h => hl <| by
    simpa using congrFun h i
  have hj : ∀ l : ℕ, step j + l • step i ≠ step i := fun l h => by
    simpa [step_of_ne hij.symm] using congrFun h j
  rw [members_network]
  rcases mem_ladderPath.1 he with ⟨l, -, rfl⟩ | rfl | ⟨l, ⟨hl, -⟩, rfl⟩
  · rw [Finset.coe_pair, Set.pair_subset_iff, add_assoc, ← succ_nsmul]
    exact ⟨hj l, hj (l + 1)⟩
  · rw [Finset.coe_pair, Set.pair_subset_iff, add_comm]
    exact ⟨hi k (by omega), hj k⟩
  · rw [Finset.coe_pair, Set.pair_subset_iff, ← succ_nsmul]
    exact ⟨hi l (by omega), hi (l + 1) (by omega)⟩

/-- **Bumps**: a path from `eⱼ` to `L eᵢ` avoids `eᵢ` if it steps down in one of the columns
`2, …, L - 1`. The events that `k` is the first of these columns with an open step down exclude each
other, so the probabilities for the different columns may be added. -/
theorem mul_pow_le_connProbIn_bump (p : unitInterval) (hij : i ≠ j) {L : ℕ} (hL : 2 ≤ L) :
    (L - 2) * (p : ℝ) ^ (L + 1) * (1 - p) ^ L ≤
      (network d).connProbIn (fun _ => p) {step i}ᶜ (step j) (L • step i) := by
  have hp := unitInterval.nonneg p
  have hp₁ := unitInterval.le_one p
  -- the first open step down, after the columns `0` and `1`, is in the column `k`
  set F : ℕ → Finset (Bond d) := fun k => (Finset.Ico 2 k).image fun l => (l • step i, j)
  set A : ℕ → Set (Bond d → Bool) := fun k =>
    {ω | ∀ e ∈ ladderPath i j L k, ω e = true} ∩ {ω | ∀ e ∈ F k, ω e = false}
  have hA : ∀ k ∈ Finset.Ico 2 L, (p : ℝ) ^ (L + 1) * (1 - p) ^ L ≤ (law d p).real (A k) := by
    intro k hk
    have hkL := (Finset.mem_Ico.1 hk).2.le
    have hdis : Disjoint (ladderPath i j L k) (F k) := by
      refine Finset.disjoint_left.2 fun e he he' => ?_
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he'
      exact (Finset.mem_Ico.1 hl).2.ne ((nsmul_step_mem_ladderPath_iff hij).1 he)
    rw [law_def, bernMeasure_forall_mem_inter_forall_mem_false _ hdis, Finset.prod_const,
      Finset.prod_const]
    refine mul_le_mul (pow_le_pow_of_le_one hp hp₁ (card_ladderPath_le hkL))
      (pow_le_pow_of_le_one (sub_nonneg.2 hp₁) (sub_le_self _ hp) ?_)
      (pow_nonneg (sub_nonneg.2 hp₁) _) (pow_nonneg hp _)
    exact (Finset.card_image_le.trans_eq (Nat.card_Ico 2 k)).trans (by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 2 L : Set ℕ) A := by
    have key : ∀ k ∈ Finset.Ico 2 L, ∀ l, k < l → Disjoint (A k) (A l) := fun k hk l hkl => by
      refine Set.disjoint_left.2 fun ω h h' => ?_
      have h₁ := h.1 _ ((nsmul_step_mem_ladderPath_iff hij).2 rfl)
      have h₂ := h'.2 (k • step i, j)
        (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1, hkl⟩))
      exact Bool.false_ne_true (h₂.symm.trans h₁)
    intro k hk l hl hkl
    rcases lt_or_gt_of_ne hkl with h | h
    exacts [key k hk l h, (key l hl k h).symm]
  have hsub : (⋃ k ∈ Finset.Ico 2 L, A k) ⊆
      {ω | (network d).conn ((network d).inside {step i}ᶜ ω) (step j) (L • step i)} :=
    Set.iUnion₂_subset fun k hk ω hω => conn_of_ladderPath (Finset.mem_Ico.1 hk).2.le fun e he =>
      Network.inside_eq_true.2
        ⟨hω.1 e he, members_subset_of_mem_ladderPath hij (Finset.mem_Ico.1 hk).1 he⟩
  calc (L - 2) * (p : ℝ) ^ (L + 1) * (1 - p) ^ L
      = ∑ k ∈ Finset.Ico 2 L, (p : ℝ) ^ (L + 1) * (1 - p) ^ L := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hL, mul_assoc]
        norm_num
    _ ≤ ∑ k ∈ Finset.Ico 2 L, (law d p).real (A k) := Finset.sum_le_sum hA
    _ = (law d p).real (⋃ k ∈ Finset.Ico 2 L, A k) :=
        (measureReal_biUnion_finset hdisj fun k _ =>
          (measurableSet_forall_mem_eq _ true).inter (measurableSet_forall_mem_eq _ false)).symm
    _ ≤ _ := measureReal_mono hsub

/-! ### Leaving the ray -/

/-- The sites `0, eᵢ, …, L eᵢ`. -/
private def ray (i : Fin d) (L : ℕ) : Finset (Site d) :=
  (Finset.range (L + 1)).image fun T => T • step i

/-- Membership in `Lattice.ray`. -/
private theorem mem_ray {L : ℕ} {x : Site d} : x ∈ ray i L ↔ ∃ T ≤ L, T • step i = x := by
  simp [ray]

/-- The bond from `n eᵢ` in the direction `eᵢ` ends in `(n + 1) eᵢ`. -/
private theorem succ_nsmul_step_mem_members (i : Fin d) (n : ℕ) :
    (n + 1) • step i ∈ (network d).members (n • step i, i) := by
  rw [members_network, succ_nsmul]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A path that leaves the ray at `T eᵢ` through the neighbour `v + T eᵢ` could have left it at
once: the step from `0` to `v` and the shifted segment from `v` to `v + T eᵢ` avoid `eᵢ`. -/
private theorem pow_succ_mul_connProbIn_le (p : unitInterval) {L T : ℕ} (hT : T < L)
    {x v : Site d} (hv : ∃ k, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ v = s • step k)
    (hu : v + T • step i ∉ ray i L) :
    (p : ℝ) ^ (T + 1) *
        (network d).connProbIn (fun _ => p) (ray i L : Set (Site d))ᶜ (v + T • step i) x ≤
      (network d).connProbIn (fun _ => p) {step i}ᶜ 0 x := by
  have hp := unitInterval.nonneg p
  have hL : step i ∈ ray i L := mem_ray.2 ⟨1, by omega, one_nsmul _⟩
  obtain ⟨k, s, hs, rfl⟩ := hv
  -- the shifted segment avoids `eᵢ`
  have hseg : ∀ l ≤ T, s • step k + l • step i ≠ step i := by
    intro l hl h
    rcases eq_or_ne k i with rfl | hk
    · rcases hs with rfl | rfl
      · exact hu (mem_ray.2 ⟨T + 1, hT, by rw [one_smul, succ_nsmul']⟩)
      · refine hu (mem_ray.2 ⟨T - 1, by omega, ?_⟩)
        have hl : l ≠ 0 := by
          rintro rfl
          have := congrFun h k
          simp at this
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show T ≠ 0 by omega)
        rw [neg_one_smul, succ_nsmul, Nat.add_sub_cancel]
        abel
    · have := congrFun h k
      rcases hs with rfl | rfl <;> simp [step_of_ne hk] at this
  have h₁ : (p : ℝ) ≤ (network d).connProbIn (fun _ => p) {step i}ᶜ 0 (s • step k) := by
    have := le_connProbIn_compl p (x := 0) (z := step i) k hs (step_ne_zero i).symm
      (by simpa using hseg 0 T.zero_le)
    rwa [zero_add] at this
  have h₂ := pow_le_connProbIn_compl p i hseg
  have h₃ := (network d).connProbIn_mono_left (fun _ => p)
    (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hL)))
    (s • step k + T • step i) x
  have hle := (network d).connProbIn_mul_connProbIn_le (fun _ => p) {step i}ᶜ
  have h₀ := (network d).connProbIn_nonneg (fun _ => p)
  calc _ ≤ (p * p ^ T) * (network d).connProbIn (fun _ => p) {step i}ᶜ
          (s • step k + T • step i) x := by
        rw [pow_succ']
        gcongr
    _ ≤ (network d).connProbIn (fun _ => p) {step i}ᶜ 0 (s • step k + T • step i) *
          (network d).connProbIn (fun _ => p) {step i}ᶜ (s • step k + T • step i) x := by
        gcongr
        · exact h₀ _ _ _
        · exact (mul_le_mul h₁ h₂ (by positivity) (h₀ _ _ _)).trans (hle _ _ _)
    _ ≤ _ := hle _ _ _

/-- The paths that leave the ray at the site `T eᵢ`, `T < L`. There are `2 (d - 1)` bonds from this
site out of the ray, and one more for `T = 0`. -/
private theorem pow_mul_connProbIn_exit_le (p : unitInterval) {L T : ℕ} (hT : T < L)
    {x : Site d} (hx : x ∉ ray i L) :
    (p : ℝ) ^ T * (network d).connProbIn (fun _ => p)
        ((ray i L : Set (Site d)) \ {T • step i})ᶜ (T • step i) x ≤
      (2 * (d - 1) + if T = 0 then 1 else 0) *
        (network d).connProbIn (fun _ => p) {step i}ᶜ 0 x := by
  classical
  have hp := unitInterval.nonneg p
  have hinj := nsmul_step_injective i
  have hTx : T • step i ≠ x := fun h => hx (mem_ray.2 ⟨T, hT.le, h⟩)
  set W : Set (Site d) := ((ray i L : Set (Site d)) \ {T • step i})ᶜ with hW
  have hWR : W \ {T • step i} = (ray i L : Set (Site d))ᶜ := by
    ext y
    have : T • step i ∈ ray i L := mem_ray.2 ⟨T, hT.le, rfl⟩
    simp only [hW, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_coe]
    grind
  -- the bonds from `T eᵢ` out of the ray
  set S : Finset (Bond d) := {e ∈ incidentBonds (T • step i) |
    ((network d).members e : Set (Site d)) ⊆ W} with hS
  have hnot : ∀ m ≤ L, m ≠ T → ∀ e : Bond d, m • step i ∈ (network d).members e → e ∉ S :=
    fun m hm hmT e he heS => (Finset.mem_filter.1 heS).2 he
      ⟨mem_ray.2 ⟨m, hm, rfl⟩, fun h => hmT (hinj h)⟩
  have hcard : (S.card : ℝ) ≤ 2 * (d - 1) + if T = 0 then 1 else 0 := by
    have hsub : S ⊆ (incidentBonds (T • step i)).erase (T • step i, i) := fun e he =>
      Finset.mem_erase.2 ⟨fun h => hnot (T + 1) hT (by omega) e
        (h ▸ succ_nsmul_step_mem_members i T) he, (Finset.mem_filter.1 he).1⟩
    have hc : ((incidentBonds (T • step i)).erase (T • step i, i)).card = 2 * d - 1 := by
      rw [Finset.card_erase_of_mem (by simp [members_network]), card_incidentBonds]
    have hd := i.pos
    split_ifs with h0
    · have := (Finset.card_le_card hsub).trans_eq hc
      have : S.card + 1 ≤ 2 * d := by omega
      have : (S.card + 1 : ℝ) ≤ 2 * d := by exact_mod_cast this
      linarith
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
      have hsub' : S ⊆ ((incidentBonds ((n + 1) • step i)).erase ((n + 1) • step i, i)).erase
          (n • step i, i) := fun e he =>
        Finset.mem_erase.2 ⟨fun h => hnot n (by omega) (by omega) e
          (by simp [h, members_network]) he, hsub he⟩
      have hmem : (n • step i, i) ∈
          (incidentBonds ((n + 1) • step i)).erase ((n + 1) • step i, i) :=
        Finset.mem_erase.2 ⟨fun h => by simpa using hinj (congrArg Prod.fst h),
          mem_incidentBonds.2 (succ_nsmul_step_mem_members i n)⟩
      have := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hmem, hc] at this
      have : S.card + 2 ≤ 2 * d := by omega
      have : (S.card + 2 : ℝ) ≤ 2 * d := by exact_mod_cast this
      linarith
  have h₀ := (network d).connProbIn_nonneg (fun _ => p)
  calc _ ≤ (p : ℝ) ^ T * ∑ e ∈ S, ∑ u ∈ ((network d).members e).erase (T • step i),
          p * (network d).connProbIn (fun _ => p) (W \ {T • step i}) u x := by
        gcongr
        exact Network.connProbIn_le_sum_mul (fun _ => p)
          (fun e he _ heW => Finset.mem_filter.2 ⟨mem_incidentBonds.2 he, heW⟩) hTx
    _ = ∑ e ∈ S, ∑ u ∈ ((network d).members e).erase (T • step i),
          (p : ℝ) ^ (T + 1) *
            (network d).connProbIn (fun _ => p) (ray i L : Set (Site d))ᶜ u x := by
        rw [hWR]
        simp only [Finset.mul_sum, pow_succ, mul_assoc]
    _ ≤ ∑ e ∈ S, (network d).connProbIn (fun _ => p) {step i}ᶜ 0 x := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heT, heW⟩ := Finset.mem_filter.1 he
        obtain ⟨s, hs, hes⟩ := erase_members_network (mem_incidentBonds.1 heT)
        have hu : T • step i + s • step e.2 ∈ ((network d).members e).erase (T • step i) := by
          rw [hes]
          exact Finset.mem_singleton_self _
        have huR : T • step i + s • step e.2 ∈ W \ {T • step i} :=
          ⟨heW (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu⟩
        rw [hWR] at huR
        rw [hes, Finset.sum_singleton, add_comm (T • step i)]
        rw [add_comm (T • step i)] at huR
        exact pow_succ_mul_connProbIn_le p hT ⟨_, s, hs, rfl⟩ huR
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (h₀ _ _ _)

/-- **Leaving the ray.** Let `d ≥ 2`, `L ≥ 3` and `τ(0, T eᵢ) ≤ 2 p ^ T` for all `T ≤ L`. If `x` is
none of the sites `0, eᵢ, …, L eᵢ`, then `τ(0, x)` is at most
`4 (d - 1) L + 2 + 2 / ((L - 2) p² (1 - p) ^ L)` times the probability that `0` is connected to `x`
without `eᵢ`. -/
theorem twoPoint_le_mul_connProbIn_compl (hd : 2 ≤ d) {p : unitInterval} (hp : 0 < p)
    (hp₁ : p < 1) (i : Fin d) {L : ℕ} (hL : 3 ≤ L)
    (h : ∀ T ≤ L, twoPoint p 0 (T • step i) ≤ 2 * (p : ℝ) ^ T)
    {x : Site d} (hx : ∀ T ≤ L, x ≠ T • step i) :
    twoPoint p 0 x ≤ (4 * (d - 1) * L + 2 + 2 / ((L - 2) * p ^ 2 * (1 - p) ^ L)) *
      (network d).connProbIn (fun _ => p) {step i}ᶜ 0 x := by
  have hp₀ : (0 : ℝ) < p := hp
  have hq₀ : (0 : ℝ) < 1 - p := sub_pos.2 hp₁
  have hL₀ : (0 : ℝ) < L - 2 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hinj := nsmul_step_injective i
  have hxR : x ∉ ray i L := fun hxR => by
    obtain ⟨T, hT, rfl⟩ := mem_ray.1 hxR
    exact hx T hT rfl
  have h₀ := (network d).connProbIn_nonneg (fun _ => p)
  set c := (network d).connProbIn (fun _ => p) {step i}ᶜ 0 x with hc
  set X : ℕ → ℝ := fun T => (network d).connProbIn (fun _ => p)
    ((ray i L : Set (Site d)) \ {T • step i})ᶜ (T • step i) x with hX
  -- the last site on the ray
  have hlast : twoPoint p 0 x ≤ ∑ T ∈ Finset.range (L + 1), twoPoint p 0 (T • step i) * X T := by
    refine ((isBond_network d).connProb_le_sum_lastVisit (fun _ => p) (ray i L)
      (mem_ray.2 ⟨0, L.zero_le, zero_nsmul _⟩)).trans_eq ?_
    rw [ray, Finset.sum_image fun m _ n _ h => hinj h]
    rfl
  -- the paths that leave the ray early
  have hearly : ∑ T ∈ Finset.range L, (p : ℝ) ^ T * X T ≤ (2 * (d - 1) * L + 1) * c := by
    calc _ ≤ ∑ T ∈ Finset.range L, (2 * (d - 1) + if T = 0 then 1 else 0) * c :=
          Finset.sum_le_sum fun T hT =>
            pow_mul_connProbIn_exit_le p (Finset.mem_range.1 hT) hxR
      _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), nsmul_eq_mul]
          ring
  -- the bump
  have hbump : (p : ℝ) ^ L * X L ≤ 1 / ((L - 2) * p ^ 2 * (1 - p) ^ L) * c := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    obtain ⟨j, hj⟩ := exists_ne i
    have h₁ : (p : ℝ) ≤ (network d).connProbIn (fun _ => p) {step i}ᶜ 0 (step j) := by
      have := le_connProbIn_compl p (x := 0) (z := step i) j (.inl rfl) (step_ne_zero i).symm
        (by simpa using step_injective.ne hj)
      rwa [zero_add, one_smul] at this
    have h₂ := mul_pow_le_connProbIn_bump p hj.symm (show 2 ≤ L by omega)
    have h₃ : X L ≤ (network d).connProbIn (fun _ => p) {step i}ᶜ (L • step i) x := by
      refine (network d).connProbIn_mono_left (fun _ => p) (Set.compl_subset_compl.2
        (Set.singleton_subset_iff.2 (Set.mem_sdiff_singleton.2
          ⟨mem_ray.2 ⟨1, by omega, one_nsmul _⟩, fun h => ?_⟩))) _ _
      have := hinj (show 1 • step i = L • step i by rw [one_nsmul]; exact h)
      omega
    have hle := (network d).connProbIn_mul_connProbIn_le (fun _ => p) {step i}ᶜ
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (p : ℝ) ^ L * X L * ((L - 2) * p ^ 2 * (1 - p) ^ L)
        = p * ((L - 2) * (p : ℝ) ^ (L + 1) * (1 - p) ^ L) * X L := by ring
      _ ≤ (network d).connProbIn (fun _ => p) {step i}ᶜ 0 (L • step i) *
            (network d).connProbIn (fun _ => p) {step i}ᶜ (L • step i) x := by
          refine mul_le_mul ?_ h₃ (h₀ _ _ _) (h₀ _ _ _)
          exact (mul_le_mul h₁ h₂ (by positivity) (h₀ _ _ _)).trans (hle _ _ _)
      _ ≤ c := hle _ _ _
  calc twoPoint p 0 x ≤ _ := hlast
    _ ≤ ∑ T ∈ Finset.range (L + 1), 2 * ((p : ℝ) ^ T * X T) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h T (Finset.mem_range_succ_iff.1 hT)) (h₀ _ _ _)
    _ = 2 * (∑ T ∈ Finset.range L, (p : ℝ) ^ T * X T + (p : ℝ) ^ L * X L) := by
        rw [← Finset.mul_sum, Finset.sum_range_succ]
    _ ≤ 2 * ((2 * (d - 1) * L + 1) * c + 1 / ((L - 2) * p ^ 2 * (1 - p) ^ L) * c) := by gcongr
    _ = _ := by ring

/-- **Leaving the ray**, with the event that `0` is connected to `x` and not to `eᵢ`. Under the
hypotheses of `twoPoint_le_mul_connProbIn_compl`, `τ(0, x)` is at most
`(4 (d - 1) L + 2) / (1 - p) ^ (2 d) + 2 / ((L - 2) p² (1 - p) ^ (L + 2 d))` times the probability
of this event. -/
theorem twoPoint_le_mul_measureReal_conn_not_conn (hd : 2 ≤ d) {p : unitInterval} (hp : 0 < p)
    (hp₁ : p < 1) (i : Fin d) {L : ℕ} (hL : 3 ≤ L)
    (h : ∀ T ≤ L, twoPoint p 0 (T • step i) ≤ 2 * (p : ℝ) ^ T)
    {x : Site d} (hx : ∀ T ≤ L, x ≠ T • step i) :
    twoPoint p 0 x ≤ ((4 * (d - 1) * L + 2) / (1 - p : ℝ) ^ (2 * d) +
        2 / ((L - 2) * p ^ 2 * (1 - p) ^ (L + 2 * d))) *
      (law d p).real {ω | (network d).conn ω 0 x ∧ ¬(network d).conn ω 0 (step i)} := by
  have hp₀ : (0 : ℝ) < p := hp
  have hq₀ : (0 : ℝ) < 1 - p := sub_pos.2 hp₁
  have hd₁ : (0 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hL₀ : (0 : ℝ) < L - 2 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hs := pow_mul_connProbIn_compl_le p (y := x) (step_ne_zero i).symm
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at hs
  refine (twoPoint_le_mul_connProbIn_compl hd hp hp₁ i hL h hx).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp

/-! ### The ray test -/

/-- The numbers in the proof of `exists_eq_nsmul_step_of_sq_lt`: the square of the factor in
`twoPoint_le_mul_measureReal_conn_not_conn`, for `L` of the order `10 p ^ (-1 / 2)`, is less than
`1 / (8 p³)`. -/
private theorem sq_add_mul_pow_lt_one {D L p M M' : ℝ} (hD : 1 ≤ D) (hp : 0 < p)
    (hDp : D * p ≤ 1 / 1000) (hL : 30 ≤ L) (hL₁ : L ^ 2 * p ≤ 100) (hL₂ : 100 < (L + 1) ^ 2 * p)
    (hM : 99 / 100 ≤ M) (hM' : 99 / 100 ≤ M') :
    ((4 * (D - 1) * L + 2) / M' + 2 / ((L - 2) * p ^ 2 * M)) ^ 2 * (8 * p ^ 3) < 1 := by
  have hM₀ : 0 < M := by linarith
  have hM₀' : 0 < M' := by linarith
  have hD' : 0 ≤ (D - 1) * L := mul_nonneg (by linarith) (by linarith)
  have hL₃ : 0 < L - 2 := by linarith
  have hA : ((4 * (D - 1) * L + 2) / M') ^ 2 * p ^ 3 ≤ 1 / 500 := by
    calc ((4 * (D - 1) * L + 2) / M') ^ 2 * p ^ 3 ≤ (4 * D * L / (99 / 100)) ^ 2 * p ^ 3 := by
          have h₁ : 0 ≤ 4 * (D - 1) * L + 2 := by linarith
          have h₂ : 4 * (D - 1) * L + 2 ≤ 4 * D * L := by linarith
          gcongr
      _ = (400 / 99) ^ 2 * (D * p) ^ 2 * (L ^ 2 * p) := by ring
      _ ≤ (400 / 99) ^ 2 * (1 / 1000) ^ 2 * 100 := by gcongr
      _ ≤ 1 / 500 := by norm_num
  have hB : (2 / ((L - 2) * p ^ 2 * M)) ^ 2 * p ^ 3 ≤ 1 / 19 := by
    have h₁ : 81 ≤ (L - 2) ^ 2 * p := by
      have : (9 / 10 * (L + 1)) ^ 2 * p ≤ (L - 2) ^ 2 * p := by
        gcongr
        linarith
      linarith [show (9 / 10 * (L + 1)) ^ 2 * p = 81 / 100 * ((L + 1) ^ 2 * p) by ring]
    calc (2 / ((L - 2) * p ^ 2 * M)) ^ 2 * p ^ 3 = 4 / (M ^ 2 * ((L - 2) ^ 2 * p)) := by
          field_simp
          norm_num
      _ ≤ 4 / ((99 / 100) ^ 2 * 81) := by gcongr
      _ ≤ 1 / 19 := by norm_num
  calc _ ≤ 2 * (((4 * (D - 1) * L + 2) / M') ^ 2 + (2 / ((L - 2) * p ^ 2 * M)) ^ 2) *
        (8 * p ^ 3) := mul_le_mul_of_nonneg_right add_sq_le (by positivity)
    _ = 16 * (((4 * (D - 1) * L + 2) / M') ^ 2 * p ^ 3 +
          (2 / ((L - 2) * p ^ 2 * M)) ^ 2 * p ^ 3) := by ring
    _ ≤ 16 * (1 / 500 + 1 / 19) := by gcongr
    _ < 1 := by norm_num

/-- The integer part `n` of `√(b / p)`. -/
private theorem exists_nat_sq_mul_le_lt {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    ∃ n : ℕ, (n : ℝ) ^ 2 * p ≤ b ∧ b < ((n : ℝ) + 1) ^ 2 * p := by
  refine ⟨Nat.sqrt ⌊b / p⌋₊, ?_, ?_⟩
  · rw [← le_div_iff₀ hp]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.sqrt_le' _
  · rw [← div_lt_iff₀ hp]
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast Nat.lt_succ_sqrt' _

/-- The site `0` does not pass the ray test at a small bias. -/
private theorem pow_three_le_one_sub_sq_sq {u : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1 / 2) :
    u ^ 3 ≤ (1 - u ^ 2) ^ 2 := by
  have h₁ : u ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
  calc u ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
    _ ≤ (1 / 2) ^ 2 := by norm_num
    _ ≤ (1 - u ^ 2) ^ 2 := by
        gcongr
        linarith

/-- **What the ray test forces.** Let `d ≥ 2` and `p ≤ (10 C)⁻²` with `C = rulerConst d`. If
`(τ(0, x) - τ(0, eᵢ) τ(eᵢ, x))² < τ(0, eᵢ)³ τ(0, x)²`, then `x = a eᵢ` with a positive number
`a ≤ 10 p ^ (-1 / 2)`. Conversely, the sites `a eᵢ` pass this test if `a` is small enough, by
`twoPoint_nsmul_step_sub_mul_le`. -/
theorem exists_eq_nsmul_step_of_sq_lt (hd : 2 ≤ d) {p : unitInterval} (hp : 0 < p)
    (hpc : (10 * rulerConst d : ℝ) ^ 2 * p ≤ 1) (i : Fin d) {x : Site d}
    (h : (twoPoint p 0 x - twoPoint p 0 (step i) * twoPoint p (step i) x) ^ 2 <
      twoPoint p 0 (step i) ^ 3 * twoPoint p 0 x ^ 2) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ^ 2 * p ≤ 100 ∧ x = a • step i := by
  have hp₀ : (0 : ℝ) < p := hp
  have hd₁ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : (648 * d : ℝ) ≤ rulerConst d := by exact_mod_cast mul_le_rulerConst hd
  -- the bias is small
  have hCp : (rulerConst d : ℝ) * p ≤ 1 / 100000 := by
    have h₁ : (1296 : ℝ) ≤ rulerConst d := by linarith
    have h₂ : 1296 * ((rulerConst d : ℝ) * p) ≤ rulerConst d * (rulerConst d * p) := by gcongr
    linarith [show (10 * rulerConst d : ℝ) ^ 2 * p = 100 * (rulerConst d * (rulerConst d * p)) by
      ring]
  have hdp : (d : ℝ) * p ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right hC hp₀.le
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hp₀.le]
  have hp₁ : (p : ℝ) ≤ 1 / 100000000 := by
    have := mul_le_mul_of_nonneg_right hC hp₀.le
    linarith [mul_le_mul_of_nonneg_right hd₁ hp₀.le]
  -- the length `L` of the segment of the ray
  obtain ⟨L, hL₁, hL₂⟩ := exists_nat_sq_mul_le_lt hp₀ (b := 100) (by norm_num)
  have hL : 30 ≤ L := by
    by_contra hL
    have hL' : (L : ℝ) + 1 ≤ 30 := by exact_mod_cast (by omega : L + 1 ≤ 30)
    have : ((L : ℝ) + 1) ^ 2 * p ≤ 30 ^ 2 * (1 / 100000000) := by gcongr
    linarith
  have hL' : (30 : ℝ) ≤ L := by exact_mod_cast hL
  have hCL : ∀ T ≤ L, 2 * d * T * (p : ℝ) < 1 := fun T hT =>
    two_mul_mul_lt_one hd hpc (hL₁.trans' (by gcongr))
  have hray : ∀ T ≤ L, twoPoint p 0 (T • step i) ≤ 2 * (p : ℝ) ^ T := fun T hT => by
    refine (twoPoint_nsmul_step_le_rulerConst p i (hCL T hT)).trans ?_
    have : rulerConst d * (T : ℝ) ^ 2 * p ^ 2 ≤ 1 := by
      calc rulerConst d * (T : ℝ) ^ 2 * p ^ 2 = (rulerConst d * p) * (T ^ 2 * p) := by ring
        _ ≤ (1 / 100000) * ((L : ℝ) ^ 2 * (p : ℝ)) := by gcongr
        _ ≤ (1 / 100000) * 100 := by gcongr
        _ ≤ 1 := by norm_num
    rw [mul_comm (2 : ℝ)]
    gcongr
    linarith
  have hu := hray 1 (by omega)
  rw [one_nsmul, pow_one] at hu
  have hu₀ := twoPoint_nonneg p 0 (step i)
  by_contra! hne
  -- the site `x` is not on the segment
  have hx : ∀ T ≤ L, x ≠ T • step i := by
    rintro T hT rfl
    rcases T.eq_zero_or_pos with rfl | hT₀
    · rw [zero_nsmul, twoPoint_self, twoPoint_comm p (step i), ← sq, one_pow, mul_one] at h
      exact h.not_ge (pow_three_le_one_sub_sq_sq hu₀ (by linarith))
    · exact hne T hT₀ (hL₁.trans' (by gcongr)) rfl
  have hp₂ : p < 1 := show (p : ℝ) < 1 by linarith
  have hmain := twoPoint_le_mul_measureReal_conn_not_conn hd hp hp₂ i (by omega) hray hx
  have hs := measureReal_conn_not_conn_le p 0 x (step i)
  have hM : ∀ n : ℕ, (n : ℝ) ≤ L + 2 * d → 99 / 100 ≤ (1 - p : ℝ) ^ n := fun n hn => by
    have h₁ := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith) n
    have h₂ : (L * p : ℝ) ≤ 1 / 1000 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      calc (L * p : ℝ) ^ 2 = L ^ 2 * p * p := by ring
        _ ≤ 100 * (1 / 100000000) := by gcongr
        _ = (1 / 1000 : ℝ) ^ 2 := by norm_num
    have h₃ : (n * p : ℝ) ≤ (L + 2 * d) * p := by gcongr
    rw [← sub_eq_add_neg] at h₁
    linarith
  have hK := sq_add_mul_pow_lt_one (by linarith) hp₀ hdp hL' hL₁ hL₂
    (hM (L + 2 * d) (by push_cast; rfl)) (hM (2 * d) (by push_cast; linarith))
  set K : ℝ := (4 * (d - 1) * L + 2) / (1 - p : ℝ) ^ (2 * d) +
    2 / ((L - 2) * p ^ 2 * (1 - p) ^ (L + 2 * d))
  have ht := twoPoint_pos hp 0 x
  have hK₀ : 0 ≤ K := by
    have : (0 : ℝ) ≤ d - 1 := by linarith
    have : (0 : ℝ) ≤ L - 2 := by linarith
    have : (0 : ℝ) ≤ 1 - p := by linarith
    positivity
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hs hK₀)
  refine lt_irrefl (twoPoint p 0 x ^ 2) ?_
  calc twoPoint p 0 x ^ 2
      ≤ K ^ 2 * (twoPoint p 0 x - twoPoint p 0 (step i) * twoPoint p (step i) x) ^ 2 := by
        rw [← mul_pow]
        gcongr
    _ ≤ K ^ 2 * (twoPoint p 0 (step i) ^ 3 * twoPoint p 0 x ^ 2) := by gcongr
    _ ≤ K ^ 2 * ((2 * p) ^ 3 * twoPoint p 0 x ^ 2) := by gcongr
    _ = K ^ 2 * (8 * p ^ 3) * twoPoint p 0 x ^ 2 := by ring
    _ < 1 * twoPoint p 0 x ^ 2 := by gcongr
    _ = _ := one_mul _

end Percolation.Lattice
