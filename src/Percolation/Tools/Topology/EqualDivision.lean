/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Percolation.Tools.Topology.SignBalancing

/-!
# Equal division of a path

Mathlib-only tool. Outline: `GUIDE.md` §1.12.

Let `E` be a real normed space of finite dimension `D`.

* `Percolation.exists_monotone_sum_neg_one_pow_smul_sub_eq_zero`: a continuous path
  `γ : [a, b] → E` can be cut at `D` points into `D + 1` consecutive pieces so that the increments
  of the pieces, taken with alternating signs, add up to zero. So the odd and the even pieces have
  the same total increment. This is the theorem of C. R. Hobby and J. R. Rice (*A moment problem in
  `L₁` approximation*, Proc. Amer. Math. Soc. 16 (1965)), stated for paths.
* `Percolation.exists_monotone_norm_sum_neg_one_pow_smul_sub_le`: a discrete path `v 0, …, v n` with
  steps of norm at most `δ` can be cut at `D` of its vertices so that the alternating sum has norm
  at most `D * δ`.
* `Percolation.exists_halving_lattice_path`: a lattice path in `ℤ ^ d` with steps of `ℓ¹` norm at
  most one can be cut at `d` vertices so that the total increment of the odd pieces, and that of the
  even pieces, differs from half of the increment of the path by at most `d / 2` in the `ℓ¹` norm.

The first theorem follows from the discrete balancing theorem
(`exists_monotone_abs_sum_neg_one_pow_le`) on finer and finer partitions, because the cut sequences
form a compact set. The second one is the first one for the polygonal path through the points `v k`,
with every cut rounded to the nearest vertex.
-/

@[expose] public section

open Finset Module

namespace Percolation

/-- A monotone exponent bounded by `d` cuts `{0, …, n}` into `d + 1` consecutive pieces on which it
is constant. -/
private theorem exists_cuts_of_exponent {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : ℕ → ℕ}
    (hκ : Monotone κ) {d : ℕ} (hd : ∀ e, κ e ≤ d) (n : ℕ) :
    ∃ c : ℕ → ℕ, Monotone c ∧ c 0 = 0 ∧ (∀ j, d < j → c j = n) ∧ (∀ j, c j ≤ n) ∧
      ∀ v : ℕ → E, ∑ e ∈ range n, (-1 : ℝ) ^ κ e • (v (e + 1) - v e) =
        ∑ j ∈ range (d + 1), (-1 : ℝ) ^ j • (v (c (j + 1)) - v (c j)) := by
  -- the cut `c j` is the first `e` with `e = n` or `j ≤ κ e`
  have hex : ∀ j : ℕ, ∃ m : ℕ, ∀ e, m ≤ e ↔ (n ≤ e ∨ j ≤ κ e) := fun j => by
    have hP : ∃ e, n ≤ e ∨ j ≤ κ e := ⟨n, Or.inl le_rfl⟩
    exact ⟨Nat.find hP, fun e => ⟨fun h =>
      (Nat.find_spec hP).imp h.trans' fun h' => h'.trans (hκ h), Nat.find_min' hP⟩⟩
  choose c hc using hex
  have hcn : ∀ j, c j ≤ n := fun j => (hc j n).2 (Or.inl le_rfl)
  have hmono : Monotone c := fun j j' hjj' =>
    (hc j _).2 (((hc j' _).1 le_rfl).imp_right hjj'.trans)
  have hbig : ∀ j, d < j → c j = n := fun j hj =>
    (hcn j).antisymm (((hc j _).1 le_rfl).resolve_right fun h => (h.trans (hd _)).not_gt hj)
  have hfilt : ∀ j, (range n).filter (fun e => κ e = j) = Ico (c j) (c (j + 1)) := fun j => by
    ext e
    simp only [mem_filter, mem_range, mem_Ico, ← not_le, hc]
    omega
  refine ⟨c, hmono, Nat.le_zero.1 ((hc 0 0).2 (Or.inr (Nat.zero_le _))), hbig, hcn, fun v => ?_⟩
  rw [← sum_fiberwise_of_maps_to fun e _ => mem_range.2 (Nat.lt_succ_of_le (hd e))]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_Ico_sub v (hmono (Nat.le_succ j)), smul_sum, ← hfilt]
  exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]

/-- The cut sequences of `[a, b]` with `d` free cuts. -/
private def cutSet (a b : ℝ) (d : ℕ) : Set (ℕ → ℝ) :=
  {t | Monotone t ∧ t 0 = a ∧ ∀ j, d < j → t j = b}

private theorem cutSet_subset_Icc {a b : ℝ} {d : ℕ} {t : ℕ → ℝ} (ht : t ∈ cutSet a b d) (j : ℕ) :
    t j ∈ Set.Icc a b := by
  obtain ⟨hmono, h0, hd⟩ := ht
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact hmono (Nat.zero_le j)
  · calc t j ≤ t (max j (d + 1)) := hmono (le_max_left _ _)
      _ = b := hd _ (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right _ _))

private theorem isCompact_cutSet (a b : ℝ) (d : ℕ) : IsCompact (cutSet a b d) := by
  have hset : cutSet a b d = {t : ℕ → ℝ | Monotone t} ∩
      ({t | t 0 = a} ∩ ⋂ j, ⋂ _ : d < j, {t | t j = b}) := by
    ext t
    simp [cutSet]
  have hclosed : IsClosed (cutSet a b d) := by
    rw [hset]
    exact isClosed_monotone.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const))
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc a b) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset hclosed fun t ht => Set.mem_univ_pi.2 fun j => ?_
  exact cutSet_subset_Icc ht j

/-- The increments of the pieces of the path `γ` cut at `t`, added with alternating signs. -/
private def alternatingSum {E : Type*} [AddCommGroup E] [Module ℝ E] (d : ℕ) (γ : ℝ → E)
    (t : ℕ → ℝ) : E :=
  ∑ j ∈ range (d + 1), (-1 : ℝ) ^ j • (γ (t (j + 1)) - γ (t j))

private theorem continuousOn_alternatingSum {d : ℕ} {a b : ℝ} {γ : ℝ → Fin d → ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b)) :
    ContinuousOn (alternatingSum d γ) (cutSet a b d) := by
  unfold alternatingSum
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hk : ∀ k : ℕ, ContinuousOn (fun t : ℕ → ℝ => γ (t k)) (cutSet a b d) := fun k =>
    ContinuousOn.comp hγ (continuous_apply k).continuousOn (fun t ht => cutSet_subset_Icc ht k)
  exact ((hk (j + 1)).sub (hk j)).const_smul ((-1 : ℝ) ^ j)

private theorem exists_norm_alternatingSum_le {d : ℕ} {a b : ℝ} (hab : a ≤ b) {γ : ℝ → Fin d → ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ cutSet a b d, ‖alternatingSum d γ t‖ ≤ ε := by
  have hη : 0 < ε / (2 * d + 1) := by positivity
  obtain ⟨ρ, hρ, hγρ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) _ hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ρ)
  have hN0 : (0 : ℝ) < N := (div_nonneg (sub_nonneg.2 hab) hρ.le).trans_lt hN
  -- the division points of `[a, b]` into `N` equal parts
  obtain ⟨h, hh, hh0, hhρ⟩ : ∃ h : ℝ, a + N * h = b ∧ 0 ≤ h ∧ h < ρ :=
    ⟨(b - a) / N, by field_simp; ring, div_nonneg (sub_nonneg.2 hab) hN0.le,
      (div_lt_comm₀ hN0 hρ).2 hN⟩
  have hp : Monotone fun k : ℕ => a + k * h := fun k l hkl => by
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    simpa using mul_le_mul_of_nonneg_right this hh0
  have hpI : ∀ k ≤ N, a + k * h ∈ Set.Icc a b := fun k hk =>
    ⟨by simpa using hp (Nat.zero_le k), hh ▸ hp hk⟩
  obtain ⟨κ, hκ, hκd, hsum⟩ := exists_monotone_abs_sum_neg_one_pow_le hη.le
    (fun (e : Fin N) i => γ (a + (e + 1 : ℕ) * h) i - γ (a + e * h) i) fun e i => by
      have h1 := hγρ _ (hpI (e + 1) e.isLt) _ (hpI e e.isLt.le) (by
        rw [Real.dist_eq, show a + ((e : ℕ) + 1 : ℕ) * h - (a + (e : ℕ) * h) = h by push_cast; ring,
          abs_of_nonneg hh0]
        exact hhρ)
      exact (dist_le_pi_dist _ _ i).trans h1.le
  obtain ⟨c, hc, hc0, hcN, hcle, hcsum⟩ := exists_cuts_of_exponent (E := Fin d → ℝ) hκ hκd N
  refine ⟨fun j => a + c j * h, ⟨hp.comp hc, by simp [hc0], fun j hj => by
    simpa only [hcN j hj] using hh⟩, (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_⟩
  have h2 : 2 * d * (ε / (2 * d + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) ((hsum i).trans h2)
  rw [alternatingSum, ← hcsum fun k => γ (a + k * h), Real.norm_eq_abs, Finset.sum_apply,
    ← Fin.sum_univ_eq_sum_range fun e => ((-1 : ℝ) ^ κ e • (γ (a + (e + 1 : ℕ) * h) -
      γ (a + e * h))) i]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Equal division of a path** (Hobby–Rice theorem). A continuous path `γ : [a, b] → E` in a
space of finite dimension `D` has cut points `a = t 0 ≤ t 1 ≤ ⋯ ≤ t (D + 1) = b` such that the
increments of `γ` on the `D + 1` pieces, with alternating signs, add up to zero. -/
theorem exists_monotone_sum_neg_one_pow_smul_sub_eq_zero {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Set.Icc a b)) :
    ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = a ∧ t (finrank ℝ E + 1) = b ∧
      ∑ j ∈ range (finrank ℝ E + 1), (-1 : ℝ) ^ j • (γ (t (j + 1)) - γ (t j)) = 0 := by
  let L := (Module.finBasis ℝ E).equivFunL
  have hγ' : ContinuousOn (fun s => L (γ s)) (Set.Icc a b) := L.continuous.comp_continuousOn hγ
  have hne : (cutSet a b (finrank ℝ E)).Nonempty :=
    let ⟨t, ht, _⟩ := exists_norm_alternatingSum_le hab hγ' one_pos
    ⟨t, ht⟩
  obtain ⟨t, ht, hmin⟩ := (isCompact_cutSet a b _).exists_isMinOn hne
    (continuousOn_alternatingSum hγ').norm
  have h0 : alternatingSum (finrank ℝ E) (fun s => L (γ s)) t = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨t', ht', hle⟩ := exists_norm_alternatingSum_le hab hγ' hε
    simpa using (hmin ht').trans hle
  refine ⟨t, ht.1, ht.2.1, ht.2.2 _ (Nat.lt_succ_self _), L.injective ?_⟩
  simpa [alternatingSum, map_sum] using h0

/-- The clamp of a real number to `[0, 1]`. -/
private noncomputable abbrev clamp01 (s : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s

private theorem sum_clamp01 (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ∑ j ∈ range n, clamp01 (t - j) = min t n := by
  induction n with
  | zero => intro t ht; simp [min_eq_right ht]
  | succ n ih =>
    intro t ht
    rw [sum_range_succ, ih t ht]
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- The piecewise linear path through `v 0, …, v n`, one unit of time per segment. -/
private noncomputable def polygonal {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (v : ℕ → E)
    (t : ℝ) : E :=
  v 0 + ∑ j ∈ range n, clamp01 (t - j) • (v (j + 1) - v j)

private theorem continuous_polygonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (v : ℕ → E) : Continuous (polygonal n v) :=
  continuous_const.add <| continuous_finsetSum _ fun _ _ =>
    (continuous_subtypeVal.comp (continuous_projIcc.comp
      (continuous_id.sub continuous_const))).smul continuous_const

private theorem polygonal_natCast {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (v : ℕ → E)
    {k : ℕ} (hk : k ≤ n) : polygonal n v k = v k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold polygonal
  rw [sum_range_add]
  have h1 : ∑ x ∈ range m, clamp01 ((k : ℝ) - ((k + x : ℕ) : ℝ)) • (v (k + x + 1) - v (k + x)) =
      0 :=
    Finset.sum_eq_zero fun x _ => by
      have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      rw [clamp01, Set.projIcc_of_le_left _ (by push_cast; linarith), zero_smul]
  have h2 : ∑ x ∈ range k, clamp01 ((k : ℝ) - x) • (v (x + 1) - v x) = v k - v 0 := by
    rw [← Finset.sum_range_sub v k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
    rw [clamp01, Set.projIcc_of_right_le _ (by linarith), one_smul]
  rw [h1, h2]
  abel

omit [FiniteDimensional ℝ E] in
/-- The polygonal path through the points `v 0, …, v n`. -/
private theorem exists_polygonal_path {n : ℕ} {δ : ℝ} (v : ℕ → E)
    (hv : ∀ k < n, ‖v (k + 1) - v k‖ ≤ δ) :
    ∃ γ : ℝ → E, Continuous γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) n, ∀ k ≤ n, ‖γ t - v k‖ ≤ |t - k| * δ := by
  refine ⟨polygonal n v, continuous_polygonal n v, fun t ht k hk => ?_⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hdiff : polygonal n v t - polygonal n v k =
      ∑ j ∈ range n, (clamp01 (t - j) - clamp01 (k - j)) • (v (j + 1) - v j) := by
    unfold polygonal
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  have hsum : ∑ j ∈ range n, (clamp01 (t - j) - clamp01 (k - j)) = t - k := by
    rw [Finset.sum_sub_distrib, sum_clamp01 n t ht.1, sum_clamp01 n k (Nat.cast_nonneg k),
      min_eq_left ht.2, min_eq_left hkn]
  rw [← polygonal_natCast v hk, hdiff]
  have hterm : ∀ j ∈ range n, ‖(clamp01 (t - j) - clamp01 (k - j)) • (v (j + 1) - v j)‖ ≤
      |clamp01 (t - j) - clamp01 (k - j)| * δ := fun j hj => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv j (mem_range.1 hj)) (abs_nonneg _)
  have habs : ∑ j ∈ range n, |clamp01 (t - j) - clamp01 (k - j)| = |t - k| := by
    rcases le_total (k : ℝ) t with h | h
    · have hnn : ∀ j : ℕ, 0 ≤ clamp01 (t - j) - clamp01 (k - j) := fun j =>
        sub_nonneg.2 (Subtype.coe_le_coe.2 (Set.monotone_projIcc _ (sub_le_sub_right h _)))
      rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (hnn j), hsum,
        abs_of_nonneg (by linarith)]
    · have hnp : ∀ j : ℕ, clamp01 (t - j) - clamp01 (k - j) ≤ 0 := fun j =>
        sub_nonpos.2 (Subtype.coe_le_coe.2 (Set.monotone_projIcc _ (sub_le_sub_right h _)))
      rw [Finset.sum_congr rfl fun j _ => abs_of_nonpos (hnp j), Finset.sum_neg_distrib, hsum,
        abs_of_nonpos (by linarith)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, habs]

omit [FiniteDimensional ℝ E] in
private theorem norm_sum_neg_one_pow_smul_sub_le (d : ℕ) {u : ℕ → E} {r : ℝ} (h0 : u 0 = 0)
    (hd : u (d + 1) = 0) (hu : ∀ j ≤ d, ‖u j‖ ≤ r) :
    ‖∑ j ∈ range (d + 1), (-1 : ℝ) ^ j • (u (j + 1) - u j)‖ ≤ d * (2 * r) := by
  have hsum : ∑ j ∈ range d, ‖u (j + 1)‖ ≤ d * r := by
    calc ∑ j ∈ range d, ‖u (j + 1)‖ ≤ ∑ _j ∈ range d, r :=
          Finset.sum_le_sum fun j hj => hu _ (mem_range.1 hj)
      _ = d * r := by simp
  have h1 : ∑ j ∈ range (d + 1), ‖u (j + 1)‖ = ∑ j ∈ range d, ‖u (j + 1)‖ := by
    rw [sum_range_succ, hd, norm_zero, add_zero]
  have h2 : ∑ j ∈ range (d + 1), ‖u j‖ = ∑ j ∈ range d, ‖u (j + 1)‖ := by
    rw [sum_range_succ', h0, norm_zero, add_zero]
  calc ‖∑ j ∈ range (d + 1), (-1 : ℝ) ^ j • (u (j + 1) - u j)‖
      ≤ ∑ j ∈ range (d + 1), ‖u (j + 1) - u j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        simp [norm_smul]
    _ ≤ ∑ j ∈ range (d + 1), (‖u (j + 1)‖ + ‖u j‖) :=
        Finset.sum_le_sum fun j _ => norm_sub_le _ _
    _ = ∑ j ∈ range (d + 1), ‖u (j + 1)‖ + ∑ j ∈ range (d + 1), ‖u j‖ := sum_add_distrib
    _ ≤ d * (2 * r) := by rw [h1, h2]; linarith

/-- **Equal division of a discrete path.** A path `v 0, …, v n` with steps of norm at most `δ` in a
space of finite dimension `D` can be cut at vertices `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c (D + 1) = n` such that
the alternating sum of the increments of the `D + 1` pieces has norm at most `D * δ`. -/
theorem exists_monotone_norm_sum_neg_one_pow_smul_sub_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (v : ℕ → E)
    (hv : ∀ k < n, ‖v (k + 1) - v k‖ ≤ δ) :
    ∃ c : ℕ → ℕ, Monotone c ∧ c 0 = 0 ∧ c (finrank ℝ E + 1) = n ∧
      ‖∑ j ∈ range (finrank ℝ E + 1), (-1 : ℝ) ^ j • (v (c (j + 1)) - v (c j))‖ ≤
        finrank ℝ E * δ := by
  obtain ⟨γ, hγ, hγv⟩ := exists_polygonal_path v hv
  obtain ⟨t, ht, ht0, htn, hsum⟩ :=
    exists_monotone_sum_neg_one_pow_smul_sub_eq_zero (Nat.cast_nonneg n) hγ.continuousOn
  -- every cut is rounded to the nearest vertex
  obtain ⟨c, hct⟩ : ∃ c : ℕ → ℕ, ∀ j, c j = ⌊t j + 1 / 2⌋₊ := ⟨_, fun _ => rfl⟩
  have hc : Monotone c := fun i j hij => by
    rw [hct, hct]
    exact Nat.floor_mono (by linarith [ht hij])
  have hc0 : c 0 = 0 := by rw [hct, ht0, Nat.floor_eq_zero]; norm_num
  have hcn : c (finrank ℝ E + 1) = n := by
    rw [hct, htn, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hu : ∀ j ≤ finrank ℝ E + 1, ‖γ (t j) - v (c j)‖ ≤ |t j - c j| * δ := fun j hj =>
    hγv _ ⟨ht0 ▸ ht (Nat.zero_le j), htn ▸ ht hj⟩ _ (hcn ▸ hc hj)
  have hround : ∀ j, |t j - c j| ≤ 1 / 2 := fun j => by
    have h0 : 0 ≤ t j := ht0 ▸ ht (Nat.zero_le j)
    have h1 := Nat.floor_le (a := t j + 1 / 2) (by positivity)
    have h2 := Nat.lt_floor_add_one (t j + 1 / 2)
    rw [← hct] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have h0 : γ (t 0) - v (c 0) = 0 := norm_le_zero_iff.1 <| by
    simpa [hc0, ht0] using hu 0 (Nat.zero_le _)
  have hn : γ (t (finrank ℝ E + 1)) - v (c (finrank ℝ E + 1)) = 0 := norm_le_zero_iff.1 <| by
    simpa [hcn, htn] using hu _ le_rfl
  refine ⟨c, hc, hc0, hcn, ?_⟩
  have key := norm_sum_neg_one_pow_smul_sub_le (finrank ℝ E) (u := fun j => γ (t j) - v (c j))
    h0 hn fun j hj => (hu j (by omega)).trans (mul_le_mul_of_nonneg_right (hround j) hδ)
  have hdiff : ∑ j ∈ range (finrank ℝ E + 1), (-1 : ℝ) ^ j •
      (γ (t (j + 1)) - v (c (j + 1)) - (γ (t j) - v (c j))) =
      -∑ j ∈ range (finrank ℝ E + 1), (-1 : ℝ) ^ j • (v (c (j + 1)) - v (c j)) := by
    simp only [sub_sub_sub_comm (γ _), smul_sub _ (γ _ - γ _), sum_sub_distrib, hsum, zero_sub]
  rw [hdiff, norm_neg] at key
  exact key.trans_eq (by ring)

/-- **Halving a lattice path.** A path `v 0, …, v n` in `ℤ ^ d` with steps of `ℓ¹` norm at most one
can be cut at vertices `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c (d + 1) = n` such that twice the total increment of
the pieces with even numbers, and twice that of the pieces with odd numbers, differs from
`v n - v 0` by at most `d` in the `ℓ¹` norm. -/
theorem exists_halving_lattice_path {d n : ℕ} (v : ℕ → Fin d → ℤ)
    (hv : ∀ k < n, ∑ i, |v (k + 1) i - v k i| ≤ 1) :
    ∃ c : ℕ → ℕ, Monotone c ∧ c 0 = 0 ∧ c (d + 1) = n ∧
      ∑ i, |2 * ∑ j ∈ range (d + 1) with Even j, (v (c (j + 1)) i - v (c j) i) -
        (v n i - v 0 i)| ≤ d ∧
      ∑ i, |2 * ∑ j ∈ range (d + 1) with ¬Even j, (v (c (j + 1)) i - v (c j) i) -
        (v n i - v 0 i)| ≤ d := by
  have hfin : finrank ℝ (PiLp 1 fun _ : Fin d => ℝ) = d := by
    simpa using (WithLp.linearEquiv 1 ℝ (Fin d → ℝ)).finrank_eq
  obtain ⟨c, hc, hc0, hcn, hsum⟩ := exists_monotone_norm_sum_neg_one_pow_smul_sub_le zero_le_one
    (fun k => WithLp.toLp 1 fun i => (v k i : ℝ)) (n := n) fun k hk => by
      rw [PiLp.norm_eq_of_L1]
      simpa [← Int.cast_sub, ← Int.cast_abs] using mod_cast hv k hk
  rw [hfin] at hcn hsum
  have halt : ∑ i, |∑ j ∈ range (d + 1), (-1) ^ j * (v (c (j + 1)) i - v (c j) i)| ≤ d := by
    rw [PiLp.norm_eq_of_L1] at hsum
    have h : ((∑ i, |∑ j ∈ range (d + 1), (-1) ^ j * (v (c (j + 1)) i - v (c j) i)| : ℤ) : ℝ) ≤
        d := by
      refine le_trans (le_of_eq ?_) (hsum.trans_eq (mul_one _))
      simp
    exact_mod_cast h
  have htot : ∀ i, ∑ j ∈ range (d + 1), (v (c (j + 1)) i - v (c j) i) = v n i - v 0 i := fun i => by
    rw [sum_range_sub fun j => v (c j) i, hcn, hc0]
  have hsplit : ∀ i, ∑ j ∈ range (d + 1), (-1) ^ j * (v (c (j + 1)) i - v (c j) i) =
      ∑ j ∈ range (d + 1) with Even j, (v (c (j + 1)) i - v (c j) i) -
        ∑ j ∈ range (d + 1) with ¬Even j, (v (c (j + 1)) i - v (c j) i) := fun i => by
    rw [← sum_filter_add_sum_filter_not (range (d + 1)) Even, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2.neg_one_pow, one_mul]
    · exact sum_congr rfl fun j hj => by
        rw [(Nat.not_even_iff_odd.1 (mem_filter.1 hj).2).neg_one_pow, neg_one_mul]
  refine ⟨c, hc, hc0, hcn, le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) halt,
    le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) halt⟩
  · rw [hsplit, ← htot, ← sum_filter_add_sum_filter_not (range (d + 1)) Even]
    congr 1
    ring
  · rw [hsplit, ← htot, ← sum_filter_add_sum_filter_not (range (d + 1)) Even, ← abs_neg]
    congr 1
    ring

end Percolation
