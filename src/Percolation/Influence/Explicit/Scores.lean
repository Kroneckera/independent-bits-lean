/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LowerBias
public import BernoulliCube.WindowScores
public import Percolation.Influence.Explicit.Scales
public import Percolation.Influence.SizeTest

/-!
# Scores of thinning windows

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

The second moment of the scores of the auxiliary scales
(`BernoulliCube.mul_sum_bernExp_mul_coordDeriv_le_sqrt` turns it into a bound on influences).

* `Network.sum_window_le`: below a base level `0.4985 ≤ q ≤ 1 / 2`, the auxiliary scales
  `16 ^ (B + k)`, `k < B`, have the windows `[scaleLow q (B + k), scaleHigh q (B + k)]`, coupled
  with `q` by the cut points `auxLevels B q` (`0`, the windows at the indices `2 k + 1`, `2 k + 2`,
  and `q` from the index `2 B + 1` on); `BernoulliCube.windowIndices B` is the set of the indices
  `2 k + 1`. The marker of the scale `r` at the hyperedge `i` is `Network.twoContacts r i`: two
  clusters with at least `r` open hyperedges meet `i` once `i` is closed. In a network with at most
  `m` hyperedges
  `∑_a (1 / (v_a - u_a) + 1 / (1 - v_a)) ∑ᵢ E g_{a,i} ^ 2 ≤ 6401 m B`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The windows of the auxiliary scales -/

/-- The cut points of the coupling of the explicit contacts: `0`, the windows
`[scaleLow q (B + k), scaleHigh q (B + k)]` of the auxiliary scales `16 ^ (B + k)`, `k < B`, at
the indices `2 k + 1`, `2 k + 2`, and the base level `q` from the index `2 B + 1` on. -/
noncomputable def auxLevels (B : ℕ) (q : ℝ) : ℕ → ℝ :=
  windowLevels (fun k => scaleLow q (B + k)) (fun k => scaleHigh q (B + k)) B q

/-- The coupling starts at `0`. -/
@[simp]
theorem auxLevels_zero (B : ℕ) (q : ℝ) : auxLevels B q 0 = 0 :=
  windowLevels_zero _ _ _ _

/-- The window of the auxiliary scale `16 ^ (B + k)` starts at `scaleLow q (B + k)`. -/
theorem auxLevels_bot {B k : ℕ} (hk : k < B) (q : ℝ) :
    auxLevels B q (2 * k + 1) = scaleLow q (B + k) :=
  windowLevels_bot _ _ hk q

/-- The window of the auxiliary scale `16 ^ (B + k)` ends at `scaleHigh q (B + k)`. -/
theorem auxLevels_top {B k : ℕ} (hk : k < B) (q : ℝ) :
    auxLevels B q (2 * k + 2) = scaleHigh q (B + k) :=
  windowLevels_top _ _ hk q

/-- The base level sits at the index `2 B + 1`. -/
theorem auxLevels_base (B : ℕ) (q : ℝ) : auxLevels B q (2 * B + 1) = q :=
  windowLevels_of_le _ _ le_rfl q

/-- The cut points increase, from a base level `q ≥ 0.4985`. -/
theorem monotone_auxLevels {B : ℕ} (hB : 2 ≤ B) {q : ℝ} (hq : 0.4985 ≤ q) :
    Monotone (auxLevels B q) := by
  have h0 : (0 : ℝ) ≤ scaleLow q (B + 0) := le_trans (by norm_num) (le_scaleLow hq hB)
  exact monotone_windowLevels (u := fun k => scaleLow q (B + k)) (v := fun k => scaleHigh q (B + k))
    h0 (fun k _ => (scaleLow_lt_scaleHigh q _).le)
    (fun k _ => scaleHigh_le_scaleLow q (by omega)) (fun k _ => (scaleHigh_lt q _).le)
    (by norm_num at hq ⊢; linarith)

/-- The cut points lie below the base level `q`. -/
theorem auxLevels_le {B : ℕ} (hB : 2 ≤ B) {q : ℝ} (hq : 0.4985 ≤ q) (k : ℕ) :
    auxLevels B q k ≤ q := by
  calc auxLevels B q k ≤ auxLevels B q (max k (2 * B + 1)) :=
        monotone_auxLevels hB hq (le_max_left _ _)
    _ = q := windowLevels_of_le _ _ (le_max_right _ _) q

/-- The cut points lie below `1`, for a base level `0.4985 ≤ q ≤ 1 / 2`. -/
theorem auxLevels_lt_one {B : ℕ} (hB : 2 ≤ B) {q : ℝ} (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2)
    (k : ℕ) :
    auxLevels B q k < 1 :=
  ((auxLevels_le hB hq k).trans hq').trans_lt (by norm_num)

/-- Every window lies below the top index and is nondegenerate. -/
theorem auxLevels_lt_succ_of_mem {B a : ℕ} (ha : a ∈ windowIndices B) (q : ℝ) :
    a < 2 * B + 1 ∧ auxLevels B q a < auxLevels B q (a + 1) := by
  obtain ⟨k, hk, rfl⟩ := mem_windowIndices.1 ha
  rw [auxLevels_bot hk, auxLevels_top hk]
  exact ⟨by omega, scaleLow_lt_scaleHigh q _⟩

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Two large contacts -/

/-- The marker `g_{i,r}` of two large contacts: at least two clusters with at least `r` open
hyperedges meet `i` once `i` is closed. -/
noncomputable def twoContacts (r : ℝ) (i : E) (ω : E → Bool) : ℝ :=
  if 2 ≤ G.contacts 0 1 r ω i then 1 else 0

/-- Unfolding of `Network.twoContacts`. -/
theorem twoContacts_def (r : ℝ) (i : E) (ω : E → Bool) :
    G.twoContacts r i ω = if 2 ≤ G.contacts 0 1 r ω i then 1 else 0 :=
  rfl

/-- The marker is `0` or `1`. -/
theorem twoContacts_nonneg (r : ℝ) (i : E) (ω : E → Bool) : 0 ≤ G.twoContacts r i ω := by
  unfold twoContacts; split_ifs <;> norm_num

/-- The marker is an indicator. -/
theorem twoContacts_sq (r : ℝ) (i : E) (ω : E → Bool) :
    G.twoContacts r i ω ^ 2 = G.twoContacts r i ω := by
  unfold twoContacts; split_ifs <;> norm_num

/-- **The marker of `i` does not read `i`.** -/
theorem dependsOn_twoContacts (r : ℝ) (i : E) :
    DependsOn (G.twoContacts r i) ({i}ᶜ : Set E) := fun ω ω' h => by
  simp only [twoContacts, G.dependsOn_contacts 0 1 r i h]

/-- The second moment of the markers of one scale: `∑ᵢ E_u g_{i,r} ^ 2 ≤ 12 m / √r` for `r ≥ 1` and
at most `m` hyperedges. -/
theorem sum_bernExp_twoContacts_sq_le {m : ℕ} (hE : Fintype.card E ≤ m) {u r : ℝ} (hu : 3 / 8 ≤ u)
    (hu' : u ≤ 1 / 2) (hr : 1 ≤ r) :
    ∑ i, bernExp (fun _ => u) (fun x => G.twoContacts r i x ^ 2) ≤ 12 * m / √r := by
  have h := G.sum_bernProb_two_le_contacts_le_sum_mass (w := 0) (ν := 1) (fun _ => le_rfl)
    (fun _ => le_rfl) hu hu' hr
  simp only [Pi.zero_apply, sum_const_zero, zero_add, Pi.one_apply, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  simp only [twoContacts_sq]
  refine (sum_congr rfl fun i _ => bernExp_ite_one _ _).trans_le (h.trans ?_)
  gcongr

/-- **The second moment of the scores of the auxiliary scales**: with at most `m` hyperedges and a
base level `0.4985 ≤ q ≤ 1 / 2`, the windows of the scales `16 ^ (B + k)`, `k < B`, carry
`∑_a (1 / (v_a - u_a) + 1 / (1 - v_a)) ∑ᵢ P_{u_a}(k_{i,r_a} ≥ 2) ≤ 6401 m B`. -/
theorem sum_window_le {m : ℕ} (hE : Fintype.card E ≤ m) {B : ℕ} (hB : 3 ≤ B) {q : ℝ}
    (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2) :
    ∑ a ∈ windowIndices B, ((auxLevels B q (a + 1) - auxLevels B q a)⁻¹ +
        (1 - auxLevels B q (a + 1))⁻¹) *
      ∑ i, bernExp (fun _ => auxLevels B q a)
        (fun x => G.twoContacts (16 ^ (B + a / 2)) i x ^ 2) ≤ 6401 * m * B := by
  rw [sum_windowIndices]
  refine (sum_le_card_nsmul _ _ (6401 * (m : ℝ)) fun k hk => ?_).trans_eq
    (by rw [card_range, nsmul_eq_mul, mul_comm])
  rw [mem_range] at hk
  rw [show (2 * k + 1) / 2 = k by omega, auxLevels_bot hk, auxLevels_top hk, scaleHigh_sub_scaleLow,
    inv_div]
  have hv : scaleHigh q (B + k) ≤ 1 / 2 := (scaleHigh_lt q _).le.trans hq'
  have hN := G.sum_bernExp_twoContacts_sq_le hE
    ((by norm_num : (3 : ℝ) / 8 ≤ 0.498).trans (le_scaleLow hq (by omega : 2 ≤ B + k)))
    ((scaleLow_lt_scaleHigh q _).le.trans hv) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 16 ^ (B + k))
  rw [sqrt_sixteen_pow] at hN
  have hinv : (1 - scaleHigh q (B + k))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  -- the coefficient is at most `(1600 / 3) 4 ^ j + 2`, and `4 ^ j ≥ 64`
  have h64 : (4 : ℝ) ^ 3 ≤ 4 ^ (B + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  generalize (4 : ℝ) ^ (B + k) = X at hN h64 ⊢
  have hX : 0 < X := (by positivity : (0 : ℝ) < 4 ^ 3).trans_le h64
  calc _ ≤ (1600 * X / 3 + 2) * (12 * m / X) :=
        mul_le_mul (add_le_add le_rfl hinv) hN
          (sum_nonneg fun i _ => bernExp_nonneg (fun _ => ⟨by
            linarith [le_scaleLow hq (by omega : 2 ≤ B + k)], by
            linarith [scaleLow_lt_scaleHigh q (B + k)]⟩) fun _ => sq_nonneg _) (by positivity)
    _ = 6400 * m + 24 / X * m := by
        field_simp
        ring
    _ ≤ 6400 * m + 1 * m := by
        gcongr
        exact (div_le_one hX).2 (by linarith)
    _ = 6401 * m := by ring

end Network

end Percolation
