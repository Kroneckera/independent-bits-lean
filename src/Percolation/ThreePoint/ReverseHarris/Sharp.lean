/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.ReverseHarris.CriticalTree
public import Percolation.Tools.Analysis.QuadraticRecursion

/-!
# The reverse Harris constants are at least `2 - 1 / m`

Outline: `GUIDE.md` §7.3. Source: the critical recursive graphs of the reverse Harris lower bound.

Let the terminals be a root `none` and `m ≥ 1` far terminals `some j`. Let `Y` be the event that the
root is joined to a far terminal and `U` the event that the far terminals are pairwise separated.
The reverse Harris ratio of a law is `P(Y) P(U) / P(Y ∩ U)`.

Start from the star with fair edges (`fairStarLaw`) and apply one level of the critical tree
(`treeStep none (1 / 2)`) `n` times (`criticalTreeLaw m n`). By symmetry the masses `λ` of the
partitions `block {none, some j}` do not depend on `j`. With `o` the mass of `⊥`, `R = λ / o` and
`y = P(Y)`:

* `R' = R (4 + (2m + 1) R) / (2 + m R)²` and `y' = y - y² / 4`
  (`criticalTreeLaw_ratio_succ`, `criticalTreeLaw_reach_succ`);
* `P(U) = o + m λ` and `P(Y ∩ U) = m λ`, so the ratio is `y (1 + m R) / (m R)`;
* by Cesàro, `n y → 4` and `n R → 4 / (2m - 1)`, so the ratio tends to `2 - 1 / m`
  (`tendsto_reverseHarris_ratio_criticalTreeLaw`).

Hence no constant below `2 - 1 / m` is possible in the reverse Harris inequality for `m` far
terminals (`exists_mem_bondLaws_reverseHarris_gt`, part of the statement
`ReverseHarrisConstants`).
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

/-! ### The two recursions -/

section Recursions

/-- **The reach recursion** `y' = y - y² / 4`, started in `(0, 1]`: `n y_n → 4`. -/
theorem tendsto_natCast_mul_reach {y : ℕ → ℝ} (h0 : 0 < y 0) (h1 : y 0 ≤ 1)
    (hy : ∀ n, y (n + 1) = y n - y n ^ 2 / 4) :
    Tendsto (fun n : ℕ => n * y n) atTop (𝓝 4) := by
  simpa using tendsto_natCast_mul_of_quadraticRecursion (c := 1 / 4) (by norm_num) h0 (by linarith)
    fun n => (hy n).trans (by ring)

/-- The ratio recursion stays positive. -/
theorem ratio_rec_pos {m : ℝ} (hm : 1 ≤ m) {R : ℕ → ℝ} (h0 : 0 < R 0)
    (hR : ∀ n, R (n + 1) = R n * (4 + (2 * m + 1) * R n) / (2 + m * R n) ^ 2) (n : ℕ) :
    0 < R n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [hR]
    have : 0 < 2 + m * R n := by nlinarith
    have : 0 < 4 + (2 * m + 1) * R n := by nlinarith
    positivity

/-- **The ratio recursion** `R' = R (4 + (2m + 1) R) / (2 + m R)²`, started at `R₀ > 0`, for
`m ≥ 1`: `n R_n → 4 / (2m - 1)`. -/
theorem tendsto_natCast_mul_ratio {m : ℝ} (hm : 1 ≤ m) {R : ℕ → ℝ} (h0 : 0 < R 0)
    (hR : ∀ n, R (n + 1) = R n * (4 + (2 * m + 1) * R n) / (2 + m * R n) ^ 2) :
    Tendsto (fun n : ℕ => n * R n) atTop (𝓝 (4 / (2 * m - 1))) := by
  have hpos : ∀ n, 0 < R n := ratio_rec_pos hm h0 hR
  have hinc : ∀ n, 1 / R (n + 1) - 1 / R n =
      (2 * m - 1 + m ^ 2 * R n) / (4 + (2 * m + 1) * R n) := by
    intro n
    have := hpos n
    have h4 : 0 < 4 + (2 * m + 1) * R n := by positivity
    have h2 : 0 < 2 + m * R n := by positivity
    rw [hR]
    field_simp
    ring
  have hc0 : 0 < 2 * m - 1 := by linarith
  have hge : ∀ n : ℕ, (n : ℝ) * ((2 * m - 1) / 4) ≤ 1 / R n := by
    intro n
    induction n with
    | zero => simpa using (one_div_pos.2 h0).le
    | succ n ih =>
      have h4 : 0 < 4 + (2 * m + 1) * R n := by have := hpos n; positivity
      have hstep : (2 * m - 1) / 4 ≤ (2 * m - 1 + m ^ 2 * R n) / (4 + (2 * m + 1) * R n) := by
        rw [div_le_div_iff₀ (by norm_num) h4]
        nlinarith [hpos n]
      have := hinc n
      push_cast
      nlinarith
  have hlim : Tendsto R atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => (4 / (2 * m - 1)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun n => (hpos n).le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have := hge n
    rw [le_div_iff₀ (hpos n)] at this
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : Tendsto (fun n => 1 / R (n + 1) - 1 / R n) atTop (𝓝 ((2 * m - 1) / 4)) := by
    simp only [hinc]
    have := ((tendsto_const_nhds (x := 2 * m - 1)).add (hlim.const_mul (m ^ 2))).div
      ((tendsto_const_nhds (x := (4 : ℝ))).add (hlim.const_mul (2 * m + 1))) (by norm_num)
    simp only [mul_zero, add_zero] at this
    exact this
  have := tendsto_natCast_div_of_tendsto_sub (b := fun n => 1 / R n) (by positivity) hc
  rw [inv_div] at this
  refine this.congr fun n => ?_
  rw [div_div_eq_mul_div, div_one]

/-- **The limit of the reverse Harris ratio** along the two recursions. -/
theorem tendsto_reverseHarris_ratio {m : ℝ} (hm : 1 ≤ m) {y R : ℕ → ℝ} (hy0 : 0 < y 0)
    (hy1 : y 0 ≤ 1) (hy : ∀ n, y (n + 1) = y n - y n ^ 2 / 4) (hR0 : 0 < R 0)
    (hR : ∀ n, R (n + 1) = R n * (4 + (2 * m + 1) * R n) / (2 + m * R n) ^ 2) :
    Tendsto (fun n => y n * (1 + m * R n) / (m * R n)) atTop (𝓝 (2 - 1 / m)) := by
  have hY := tendsto_natCast_mul_reach hy0 hy1 hy
  have hRR := tendsto_natCast_mul_ratio hm hR0 hR
  have hm0 : 0 < m := by linarith
  have hc0 : 0 < 2 * m - 1 := by linarith
  have hylim : Tendsto y atTop (𝓝 0) := by
    have := hY.div_atTop tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have key :=
    hylim.add (hY.div (hRR.const_mul m) (mul_pos hm0 (div_pos (by norm_num) hc0)).ne')
  have hval : (0 : ℝ) + 4 / (m * (4 / (2 * m - 1))) = 2 - 1 / m := by
    field_simp
    ring
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hRn := (ratio_rec_pos hm hR0 hR n).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

end Recursions

/-! ### The star with fair edges -/

section Star

variable (m : ℕ)

/-- The star with the center `none` and the leaves `some j`. -/
def starNetwork : Network (Option (Fin m)) (Fin m) :=
  Network.ofBonds fun j => s(none, some j)

/-- The law of the star with fair edges. -/
noncomputable def fairStarLaw : Setoid (Option (Fin m)) → ℝ :=
  (starNetwork m).termLaw id fun _ => 1 / 2

/-- The star is a bond network. -/
theorem fairStarLaw_mem_bondLaws : fairStarLaw m ∈ bondLaws (Option (Fin m)) :=
  (starNetwork m).termLaw_mem_bondLaws (Network.isBond_ofBonds _) _
    fun _ => ⟨by norm_num, by norm_num⟩

/-- The star law is a probability vector. -/
theorem sum_fairStarLaw : ∑ π, fairStarLaw m π = 1 :=
  Network.sum_termLaw_eq_one _ _ _

/-- **The distribution function of a network whose vertices are the terminals**: the partition lies
below `π` exactly when the hyperedges `J` that `π` does not contain are closed. -/
theorem Network.lawProb_Iic_termLaw_id {T E : Type*} [Finite T] [Fintype E] [DecidableEq E]
    (G : Network T E) (p : E → ℝ) (π : Setoid T) (J : Finset E)
    (hJ : ∀ e, e ∈ J ↔ ¬Setoid.block (G.members e : Set T) ≤ π) :
    lawProb (G.termLaw id p) (Set.Iic π) = ∏ e ∈ J, (1 - p e) := by
  have hev : {ω : E → Bool | G.termPartition id ω ∈ Set.Iic π} =
      {ω | ∀ e ∈ J, ω e = false} := by
    ext ω
    change G.termPartition id ω ≤ π ↔ ∀ e ∈ J, ω e = false
    have hc : G.termPartition id ω = G.conn ω := rfl
    rw [hc, G.conn_eq_iSup, iSup₂_le_iff]
    constructor
    · intro h e he
      cases hb : ω e
      · rfl
      · exact absurd (h e hb) ((hJ e).1 he)
    · intro h e hb
      by_contra hn
      have h0 := h e ((hJ e).2 hn)
      exact Bool.false_ne_true (h0.symm.trans hb)
  rw [lawProb_termLaw, hev, bernProb_forall_mem_false]

section Star

variable (m : ℕ)

private theorem starNetwork_members_block (j : Fin m) :
    Setoid.block (((starNetwork m).members j : Finset (Option (Fin m))) :
      Set (Option (Fin m))) = Setoid.block {none, some j} :=
  congrArg Setoid.block (Set.ext fun x => by
    simp only [starNetwork, Finset.mem_coe, Network.mem_ofBonds, Sym2.mem_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff])

/-- No edge of the star is open. -/
theorem fairStarLaw_bot : fairStarLaw m ⊥ = (1 / 2) ^ m := by
  have h : lawProb (fairStarLaw m) (Set.Iic ⊥) =
      ∏ _j ∈ (Finset.univ : Finset (Fin m)), (1 - 1 / 2 : ℝ) :=
    Network.lawProb_Iic_termLaw_id (starNetwork m) (fun _ => 1 / 2) ⊥ Finset.univ fun j => by
      rw [starNetwork_members_block]
      refine iff_of_true (Finset.mem_univ j) fun hle => ?_
      have hr : Setoid.block ({none, some j} : Set (Option (Fin m))) none (some j) :=
        Setoid.block_rel.2
          (.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)
      have h0 : (none : Option (Fin m)) = some j := hle hr
      exact Option.some_ne_none j h0.symm
  rw [Set.Iic_bot, lawProb_singleton, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [h]
  norm_num

/-- The edge to `some i` is open and the others are closed. -/
theorem fairStarLaw_block {m : ℕ} (i : Fin m) :
    fairStarLaw m (Setoid.block {none, some i}) = (1 / 2) ^ m := by
  have hJ : ∀ j, j ∈ (Finset.univ.erase i : Finset (Fin m)) ↔
      ¬ Setoid.block (((starNetwork m).members j : Finset (Option (Fin m))) :
        Set (Option (Fin m))) ≤ Setoid.block {none, some i} := by
    intro j
    rw [starNetwork_members_block, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji
      exact iff_of_false (fun h => h.1 rfl) fun h => h le_rfl
    · refine iff_of_true ⟨hji, Finset.mem_univ j⟩ fun hle => ?_
      have hr : Setoid.block ({none, some j} : Set (Option (Fin m))) none (some j) :=
        Setoid.block_rel.2
          (.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)
      rcases Setoid.block_rel.1 (hle hr) with h | ⟨-, h⟩
      · exact Option.some_ne_none j h.symm
      · exact hji (by simpa using h)
  have h : lawProb (fairStarLaw m) (Set.Iic (Setoid.block {none, some i})) =
      ∏ _j ∈ (Finset.univ.erase i : Finset (Fin m)), (1 - 1 / 2 : ℝ) :=
    Network.lawProb_Iic_termLaw_id (starNetwork m) (fun _ => 1 / 2) _ _ hJ
  rw [lawProb_Iic_block_pair (Option.some_ne_none i).symm, fairStarLaw_bot, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h2] at h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
  rw [Nat.add_sub_cancel, pow_succ] at h
  rw [pow_succ]
  linarith

/-- The center is isolated when no edge is open. -/
theorem isolProb_fairStarLaw : isolProb (fairStarLaw m) none = (1 / 2) ^ m := by
  have h : lawProb (fairStarLaw m) (Set.Iic (alone (none : Option (Fin m)))) =
      ∏ _j ∈ (Finset.univ : Finset (Fin m)), (1 - 1 / 2 : ℝ) :=
    Network.lawProb_Iic_termLaw_id (starNetwork m) (fun _ => 1 / 2) _ Finset.univ fun j => by
      rw [starNetwork_members_block]
      refine iff_of_true (Finset.mem_univ j) fun hle => ?_
      have hr : Setoid.block ({none, some j} : Set (Option (Fin m))) none (some j) :=
        Setoid.block_rel.2
          (.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)
      rcases alone_rel.1 (hle hr) with h0 | ⟨h0, -⟩
      · exact Option.some_ne_none j h0.symm
      · exact h0 rfl
  rw [isolProb_eq_lawProb_Iic, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end Star

end Star

/-! ### The critical tree -/

section Tree

variable (m : ℕ)

/-- The law of the critical tree of depth `n` over the star with fair edges. -/
noncomputable def criticalTreeLaw (n : ℕ) : Setoid (Option (Fin m)) → ℝ :=
  (treeStep none (1 / 2))^[n] (fairStarLaw m)

/-- The critical tree of depth zero is the star. -/
@[simp]
theorem criticalTreeLaw_zero : criticalTreeLaw m 0 = fairStarLaw m :=
  rfl

/-- One more level. -/
theorem criticalTreeLaw_succ (n : ℕ) :
    criticalTreeLaw m (n + 1) = treeStep none (1 / 2) (criticalTreeLaw m n) :=
  Function.iterate_succ_apply' _ _ _

/-- The critical trees are bond networks. -/
theorem criticalTreeLaw_mem_bondLaws (n : ℕ) : criticalTreeLaw m n ∈ bondLaws (Option (Fin m)) := by
  induction n with
  | zero => exact fairStarLaw_mem_bondLaws m
  | succ n ih =>
    rw [criticalTreeLaw_succ]
    exact treeStep_mem_bondLaws _ ⟨by norm_num, by norm_num⟩ ih

/-- The critical trees are probability vectors. -/
theorem sum_criticalTreeLaw (n : ℕ) : ∑ π, criticalTreeLaw m n π = 1 := by
  induction n with
  | zero => exact sum_fairStarLaw m
  | succ n ih => rw [criticalTreeLaw_succ, sum_treeStep, ih, one_pow]

variable {m}

/-- A sum over the far terminals. -/
private theorem sum_erase_none {M : Type*} [AddCommMonoid M] (f : Option (Fin m) → M) :
    ∑ j ∈ univ.erase none, f j = ∑ i, f (some i) := by
  have h : (univ : Finset (Option (Fin m))).erase none = univ.map Function.Embedding.some := by
    ext j
    cases j <;> simp
  rw [h, sum_map]
  rfl

/-- **Symmetry**: the mass of `block {none, some i}` does not depend on `i`. -/
theorem criticalTreeLaw_block_eq (n : ℕ) (i i' : Fin m) :
    criticalTreeLaw m n (Setoid.block {none, some i}) =
      criticalTreeLaw m n (Setoid.block {none, some i'}) := by
  induction n with
  | zero => rw [criticalTreeLaw_zero, fairStarLaw_block, fairStarLaw_block]
  | succ n ih =>
    rw [criticalTreeLaw_succ, treeStep_apply_block (Option.some_ne_none i).symm,
      treeStep_apply_block (Option.some_ne_none i').symm, ih]

/-- The sum of the masses `λⱼ` is `m λ`. -/
theorem sum_criticalTreeLaw_block (n : ℕ) (i : Fin m) :
    ∑ j ∈ univ.erase none, criticalTreeLaw m n (Setoid.block {none, j}) =
      m * criticalTreeLaw m n (Setoid.block {none, some i}) := by
  rw [sum_erase_none, sum_congr rfl fun i' _ => criticalTreeLaw_block_eq n i' i, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The recursion for the mass of the finest partition. -/
theorem criticalTreeLaw_succ_bot (n : ℕ) (i : Fin m) :
    criticalTreeLaw m (n + 1) ⊥ = (criticalTreeLaw m n ⊥ +
      m * criticalTreeLaw m n (Setoid.block {none, some i}) / 2) ^ 2 := by
  rw [criticalTreeLaw_succ, treeStep_apply_bot, sum_criticalTreeLaw_block n i]
  ring

/-- The recursion for the masses `λ`. -/
theorem criticalTreeLaw_succ_block (n : ℕ) (i : Fin m) :
    criticalTreeLaw m (n + 1) (Setoid.block {none, some i}) =
      (criticalTreeLaw m n ⊥ + m * criticalTreeLaw m n (Setoid.block {none, some i}) / 2 +
          criticalTreeLaw m n (Setoid.block {none, some i}) / 2) ^ 2 -
        (criticalTreeLaw m n ⊥ +
          m * criticalTreeLaw m n (Setoid.block {none, some i}) / 2) ^ 2 := by
  rw [criticalTreeLaw_succ, treeStep_apply_block (Option.some_ne_none i).symm,
    sum_criticalTreeLaw_block n i]
  ring

/-- The recursion for the isolation of the root. -/
theorem isolProb_criticalTreeLaw_succ (n : ℕ) :
    isolProb (criticalTreeLaw m (n + 1)) none =
      (isolProb (criticalTreeLaw m n) none / 2 + 1 / 2) ^ 2 := by
  rw [criticalTreeLaw_succ, isolProb_treeStep, sum_criticalTreeLaw]
  ring

/-- The masses `o` and `λ` stay positive. -/
theorem criticalTreeLaw_pos (n : ℕ) (i : Fin m) :
    0 < criticalTreeLaw m n ⊥ ∧ 0 < criticalTreeLaw m n (Setoid.block {none, some i}) := by
  induction n with
  | zero =>
    rw [criticalTreeLaw_zero, fairStarLaw_bot, fairStarLaw_block]
    exact ⟨by positivity, by positivity⟩
  | succ n ih =>
    rw [criticalTreeLaw_succ_bot n i, criticalTreeLaw_succ_block n i]
    obtain ⟨h0, h1⟩ := ih
    constructor
    · positivity
    · nlinarith [mul_pos h0 h1, mul_pos h1 h1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
        mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (mul_pos h1 h1).le]

/-- **The ratio recursion** for `R = λ / o`. -/
theorem criticalTreeLaw_ratio_succ (n : ℕ) (i : Fin m) :
    let R := fun n => criticalTreeLaw m n (Setoid.block {none, some i}) / criticalTreeLaw m n ⊥
    R (n + 1) = R n * (4 + (2 * m + 1) * R n) / (2 + m * R n) ^ 2 := by
  intro R
  obtain ⟨h0, h1⟩ := criticalTreeLaw_pos n i
  simp only [R]
  rw [criticalTreeLaw_succ_bot n i, criticalTreeLaw_succ_block n i]
  field_simp
  ring

/-- **The reach recursion** for `y = 1 - P(root isolated)`. -/
theorem criticalTreeLaw_reach_succ (n : ℕ) :
    let y := fun n => 1 - isolProb (criticalTreeLaw m n) none
    y (n + 1) = y n - y n ^ 2 / 4 := by
  intro y
  simp only [y]
  rw [isolProb_criticalTreeLaw_succ]
  ring

/-! ### The events -/

/-- The root is joined to a far terminal. -/
private theorem exists_some_iff (π : Setoid (Option (Fin m))) :
    (∃ i, π none (some i)) ↔ ∃ j ≠ none, π none j := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨some i, Option.some_ne_none i, hi⟩
  · rintro ⟨j, hj, hπ⟩
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hj
    exact ⟨i, hπ⟩

/-- The far terminals are pairwise separated. -/
private theorem pairwise_some_iff (π : Setoid (Option (Fin m))) :
    (Pairwise fun i j => ¬π (some i) (some j)) ↔
      ∀ j k, j ≠ none → k ≠ none → π j k → j = k := by
  constructor
  · intro h j k hj hk hjk
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hk
    by_contra hab
    exact h (fun e => hab (congrArg some e)) hjk
  · intro h a b hab hπ
    exact hab (Option.some_injective _ (h _ _ (Option.some_ne_none a) (Option.some_ne_none b) hπ))

/-- The root is joined to a far terminal exactly when it is not isolated. -/
theorem lawProb_rootJoined (n : ℕ) :
    lawProb (criticalTreeLaw m n) {π | ∃ i, π none (some i)} =
      1 - isolProb (criticalTreeLaw m n) none := by
  have hset : {π : Setoid (Option (Fin m)) | ∃ i, π none (some i)} =
      {π | ∀ j, π none j → j = none}ᶜ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, exists_prop, exists_some_iff]
    exact exists_congr fun j => and_comm
  have h := lawProb_union (criticalTreeLaw m n) (disjoint_compl_right
    (a := {π : Setoid (Option (Fin m)) | ∀ j, π none j → j = none}))
  rw [Set.union_compl_self, lawProb_univ, sum_criticalTreeLaw, ← isolProb] at h
  rw [hset]
  linarith

/-- The far terminals are pairwise separated with the probability `o + m λ`. -/
theorem lawProb_farPairwise (n : ℕ) (i : Fin m) :
    lawProb (criticalTreeLaw m n) {π | Pairwise fun i j => ¬π (some i) (some j)} =
      criticalTreeLaw m n ⊥ + m * criticalTreeLaw m n (Setoid.block {none, some i}) := by
  simp only [pairwise_some_iff]
  rw [lawProb_farSeparated, sum_criticalTreeLaw_block n i]

/-- The root is joined and the far terminals are separated with the probability `m λ`. -/
theorem lawProb_rootJoined_farPairwise (n : ℕ) (i : Fin m) :
    lawProb (criticalTreeLaw m n)
        {π | (∃ i, π none (some i)) ∧ Pairwise fun i j => ¬π (some i) (some j)} =
      m * criticalTreeLaw m n (Setoid.block {none, some i}) := by
  simp only [pairwise_some_iff, exists_some_iff]
  rw [lawProb_farSeparated_joined, sum_criticalTreeLaw_block n i]

/-- **The reverse Harris ratio of the critical trees tends to `2 - 1 / m`.** -/
theorem tendsto_reverseHarris_ratio_criticalTreeLaw (hm : 1 ≤ m) :
    Tendsto (fun n =>
      lawProb (criticalTreeLaw m n) {π | ∃ i, π none (some i)} *
          lawProb (criticalTreeLaw m n) {π | Pairwise fun i j => ¬π (some i) (some j)} /
        lawProb (criticalTreeLaw m n)
          {π | (∃ i, π none (some i)) ∧ Pairwise fun i j => ¬π (some i) (some j)})
      atTop (𝓝 (2 - 1 / m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let i : Fin m := ⟨0, hm⟩
  have hy0 : 0 < 1 - isolProb (criticalTreeLaw m 0) none := by
    rw [criticalTreeLaw_zero, isolProb_fairStarLaw]
    have : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hy1 : 1 - isolProb (criticalTreeLaw m 0) none ≤ 1 := by
    rw [criticalTreeLaw_zero, isolProb_fairStarLaw]
    have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    linarith
  obtain ⟨h00, h01⟩ := criticalTreeLaw_pos 0 i
  have key := tendsto_reverseHarris_ratio hm'
    (y := fun n => 1 - isolProb (criticalTreeLaw m n) none)
    (R := fun n => criticalTreeLaw m n (Setoid.block {none, some i}) / criticalTreeLaw m n ⊥)
    hy0 hy1 (fun n => criticalTreeLaw_reach_succ n) (div_pos h01 h00)
    (fun n => criticalTreeLaw_ratio_succ n i)
  refine key.congr fun n => ?_
  rw [lawProb_rootJoined, lawProb_farPairwise n i, lawProb_rootJoined_farPairwise n i]
  obtain ⟨h0, h1⟩ := criticalTreeLaw_pos n i
  have hm0 : (0 : ℝ) < m := by linarith
  field_simp

end Tree

/-- **Lower bound for the reverse Harris constants**: for `m` far terminals no constant below
`2 - 1 / m` is possible. Some critical tree has a reverse Harris ratio above `C`. -/
theorem exists_mem_bondLaws_reverseHarris_gt {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : C < 2 - 1 / m) :
    ∃ μ ∈ bondLaws (Option (Fin m)),
      C * lawProb μ {π | (∃ i, π none (some i)) ∧ Pairwise fun i j => ¬π (some i) (some j)} <
        lawProb μ {π | ∃ i, π none (some i)} *
          lawProb μ {π | Pairwise fun i j => ¬π (some i) (some j)} := by
  obtain ⟨n, hn⟩ :=
    ((tendsto_reverseHarris_ratio_criticalTreeLaw hm).eventually (lt_mem_nhds hC)).exists
  refine ⟨criticalTreeLaw m n, criticalTreeLaw_mem_bondLaws m n, ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD : 0 < lawProb (criticalTreeLaw m n)
      {π | (∃ i, π none (some i)) ∧ Pairwise fun i j => ¬π (some i) (some j)} := by
    rw [lawProb_rootJoined_farPairwise n ⟨0, hm⟩]
    exact mul_pos hm0 (criticalTreeLaw_pos n ⟨0, hm⟩).2
  rwa [lt_div_iff₀ hD] at hn

end Percolation
