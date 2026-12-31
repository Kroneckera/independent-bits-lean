/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import PosetLaws.Laws.Covariance
public import PosetLaws.ManyBits.Faces
public import PosetLaws.ManyBits.RareNames
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Another production of the law of rare names

Suppose that for arbitrarily small `p > 0` the law of `n` names with the bias `p` (`nameLaw n p`) is
the law of an increasing map of a fixed number of independent bits. There are finitely many maps,
so one map `f` occurs for arbitrarily small `p`, with biases that depend on `p`
(`Production`, `exists_production`). Limits for `p → 0` are taken along an ultrafilter, so that
every bounded function of `p` has a limit.

* The bits that matter for the presence of type `i` form the *block* of `i` (`Production.block`).
  The blocks of the three types are disjoint (`Production.disjoint_block`), because the presence of
  different types is independent.
* `Production.atom i z` is the event that type `i` is present and that the bits of its block have
  the configuration `z`. Its probability is of order `p`, and `Production.mass i z` is the limit of
  its quotient by `p`. The masses of all configurations add up to `n` (`Production.sum_mass`).

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open BernoulliCube Filter Finset Function PosetLaws.Undecidability Topology PosetLaws.Laws

namespace PosetLaws.ManyBits

/-! ### The presence of a type -/

section Names

variable {n : ℕ}

/-- The probability that some name of type `i` is present. -/
theorem bernProb_present_nameReport (i : Fin 3) (p : ℝ) :
    bernProb (fun _ : Fin 3 × Fin n => p) {x | Present (nameReport x) i} = 1 - (1 - p) ^ n := by
  have h : {x : Fin 3 × Fin n → Bool | Present (nameReport x) i} =
      {x | ∀ e ∈ univ.image fun a : Fin n => (i, a), x e = false}ᶜ := by
    ext x
    simp [present_nameReport]
  rw [h, bernProb_compl, bernProb_forall_mem_false, prod_const,
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2, card_univ, Fintype.card_fin]

/-- For small `p` some name of type `i` is present with probability about `n p`. -/
theorem tendsto_bernProb_present_nameReport (n : ℕ) (i : Fin 3) :
    Tendsto (fun p => bernProb (fun _ : Fin 3 × Fin n => p) {x | Present (nameReport x) i} / p)
      (𝓝[>] 0) (𝓝 n) := by
  have h : HasDerivAt (fun p : ℝ => 1 - (1 - p) ^ n) n 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow n).const_sub 1
  simpa [bernProb_present_nameReport, div_eq_inv_mul] using h.tendsto_slope_zero_right

/-- The presences of two different types are uncorrelated. -/
theorem bernCov_present_nameReport {i j : Fin 3} (hij : i ≠ j) (p : ℝ) :
    bernCov (fun _ : Fin 3 × Fin n => p) ({x | Present (nameReport x) i}.indicator 1)
      ({x | Present (nameReport x) j}.indicator 1) = 0 := by
  have h (i : Fin 3) : DependsOn (· ∈ {x : Fin 3 × Fin n → Bool | Present (nameReport x) i})
      {e | e.1 = i} := fun x y hxy => by
    simp only [Set.mem_ofPred_eq, present_nameReport]
    exact propext (exists_congr fun a => by rw [hxy (i, a) rfl])
  exact bernCov_eq_zero_of_dependsOn _
    (Set.disjoint_left.2 fun e (he : e.1 = i) (he' : e.1 = j) => hij (he.symm.trans he'))
    (dependsOn_indicator_one (h i)) (dependsOn_indicator_one (h j))

end Names

/-! ### Productions -/

/-- **A production of the laws of `n` names** by independent bits with the names `ι`: one increasing
map, and for arbitrarily small `p > 0` biases of the bits such that the law of the map is the law of
the names with the bias `p`. The small numbers `p` are given by an ultrafilter. -/
structure Production (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The map. -/
  map : (ι → Bool) → Cube 12
  /-- The map is increasing. -/
  monotone_map : Monotone map
  /-- The biases of the bits, for each bias `p` of the names. -/
  bias : ℝ → ι → ℝ
  /-- The ultrafilter of the small numbers `p`. -/
  small : Ultrafilter ℝ
  /-- The numbers `p` are positive and tend to zero. -/
  small_le : (small : Filter ℝ) ≤ 𝓝[>] 0
  /-- The biases of the bits lie strictly between `0` and `1`. -/
  fullSupport : ∀ᶠ p in small, FullSupport (bias p)
  /-- The law of the map is the law of the names. -/
  law : ∀ᶠ p in small, readingLaw (bias p) map = nameLaw n p

/-- If the law of `n` names is the law of an increasing map of `N` independent bits for arbitrarily
small `p > 0`, then one map serves for arbitrarily small `p`. -/
theorem exists_production {n N : ℕ}
    (h : ∃ᶠ p in 𝓝[>] (0 : ℝ), nameLaw n p ∈ finiteImageLawsDim (Cube 12) N) :
    Nonempty (Production n (Fin N)) := by
  have hq (p : ℝ) : ∃ (q : Fin N → ℝ) (f : (Fin N → Bool) → Cube 12),
      nameLaw n p ∈ finiteImageLawsDim (Cube 12) N →
        FullSupport q ∧ Monotone f ∧ nameLaw n p = readingLaw q f := by
    by_cases hp : nameLaw n p ∈ finiteImageLawsDim (Cube 12) N
    · obtain ⟨q, f, h⟩ := exists_fullSupport_of_mem_finiteImageLawsDim hp
      exact ⟨q, f, fun _ => h⟩
    · exact ⟨0, ⊥, fun h => absurd h hp⟩
  choose q f hqf using hq
  have := frequently_iff_neBot.1 h
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ 𝓟 {p | nameLaw n p ∈ finiteImageLawsDim (Cube 12) N})
  have hU := le_inf_iff.1 (Ultrafilter.of_le
    (𝓝[>] (0 : ℝ) ⊓ 𝓟 {p | nameLaw n p ∈ finiteImageLawsDim (Cube 12) N}))
  -- an ultrafilter on the finite set of maps is concentrated at one map
  obtain ⟨g, hg⟩ := Ultrafilter.eq_pure_of_finite (U.map f)
  have hg' : ∀ᶠ p in U, f p = g := by
    have : {g} ∈ U.map f := by rw [hg]; exact Set.mem_singleton g
    exact this
  have hmem : ∀ᶠ p in U, nameLaw n p ∈ finiteImageLawsDim (Cube 12) N := le_principal_iff.1 hU.2
  obtain ⟨p, hp, hpg⟩ := (hmem.and hg').exists
  exact ⟨{
    map := g
    monotone_map := hpg ▸ (hqf p hp).2.1
    bias := q
    small := U
    small_le := hU.1
    fullSupport := hmem.mono fun p hp => (hqf p hp).1
    law := (hmem.and hg').mono fun p hp => by rw [← hp.2]; exact (hqf p hp.1).2.2.symm }⟩

namespace Production

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Production n ι)

/-! ### Computing with the names -/

/-- The small numbers lie in `(0, 1)`. -/
theorem eventually_mem_Ioo : ∀ᶠ p in X.small, p ∈ Set.Ioo (0 : ℝ) 1 :=
  X.small_le (Ioo_mem_nhdsGT one_pos)

/-- **Computing with the names**: an event about the value of the map has the same probability for
the names. -/
theorem eventually_bernProb_eq : ∀ᶠ p in X.small, ∀ E : Cube 12 → Prop,
    bernProb (X.bias p) {y | E (X.map y)} =
      bernProb (fun _ : Fin 3 × Fin n => p) {x | E (nameReport x)} := by
  filter_upwards [X.law] with p hp E
  classical
  have h₁ := sum_readingLaw_mul (X.bias p) X.map fun v => if E v then 1 else 0
  have h₂ := sum_readingLaw_mul (fun _ : Fin 3 × Fin n => p) nameReport
    fun v => if E v then 1 else 0
  rw [bernExp_ite_one] at h₁ h₂
  rw [← h₁, ← h₂, hp, nameLaw]

/-- Every value of the map is a possible report of names. -/
theorem exists_nameReport_eq (y : ι → Bool) :
    ∃ x : Fin 3 × Fin n → Bool, nameReport x = X.map y := by
  obtain ⟨p, hp, hq⟩ := (X.eventually_bernProb_eq.and X.fullSupport).exists
  by_contra! h
  have h₁ := hp fun v => v = X.map y
  have h₂ : {x : Fin 3 × Fin n → Bool | nameReport x = X.map y} = ∅ := by
    ext x; simp [h x]
  rw [h₂, bernProb_empty, ← bernExp_ite_one] at h₁
  exact (Laws.readingLaw_eq_zero_iff hq).1 h₁ y rfl

/-! ### Blocks -/

/-- The event that type `i` is present. -/
def presentSet (i : Fin 3) : Set (ι → Bool) := {y | Present (X.map y) i}

/-- The presence of a type is an increasing event. -/
theorem isUpperSet_presentSet (i : Fin 3) : IsUpperSet (X.presentSet i) := fun _ _ h hy =>
  hy.mono (X.monotone_map h)

open Classical in
/-- **The block of type `i`**: the bits that matter for the presence of type `i`. -/
noncomputable def block (i : Fin 3) : Finset ι := {e | ∃ y, IsPivotal (X.presentSet i) e y}

/-- Membership in the block of type `i`. -/
theorem mem_block {i : Fin 3} {e : ι} :
    e ∈ X.block i ↔ ∃ y, IsPivotal (X.presentSet i) e y := by
  classical
  simp [block]

/-- **Three separate blocks.** The blocks of different types are disjoint. -/
theorem disjoint_block {i j : Fin 3} (hij : i ≠ j) : Disjoint (X.block i) (X.block j) := by
  obtain ⟨p, hp, hq⟩ := (X.eventually_bernProb_eq.and X.fullSupport).exists
  have h : bernCov (X.bias p) ((X.presentSet i).indicator 1) ((X.presentSet j).indicator 1) =
      0 := by
    rw [← bernCov_present_nameReport (n := n) hij p, bernCov_indicator_one, bernCov_indicator_one]
    exact congrArg₂ _ (hp fun v => Present v i ∧ Present v j) (congrArg₂ _
      (hp fun v => Present v i) (hp fun v => Present v j))
  rw [bernCov_indicator_eq_zero_iff hq (X.isUpperSet_presentSet i) (X.isUpperSet_presentSet j)] at h
  refine disjoint_left.2 fun e hi hj => ?_
  obtain ⟨y, hy⟩ := X.mem_block.1 hi
  obtain ⟨z, hz⟩ := X.mem_block.1 hj
  exact (h e).elim (fun h => h y hy) fun h => h z hz

/-- The configuration of the bits of the block of type `i`; the other bits are turned off. -/
noncomputable def part (i : Fin 3) (y : ι → Bool) : ι → Bool :=
  fun e => if e ∈ X.block i then y e else false

/-- Turning bits off gives a smaller word. -/
theorem part_le (i : Fin 3) (y : ι → Bool) : X.part i y ≤ y := fun e => by
  unfold part
  split_ifs
  exacts [le_rfl, Bool.false_le _]

/-- The configuration of a block grows with the word. -/
theorem monotone_part (i : Fin 3) : Monotone (X.part i) := fun y z h e => by
  unfold part
  split_ifs
  exacts [h e, le_rfl]

/-- The configuration of a block depends on the bits of the block. -/
theorem dependsOn_part (i : Fin 3) : DependsOn (X.part i) (X.block i) := fun y z h =>
  funext fun e => by
    unfold part
    split_ifs with he
    exacts [h e he, rfl]

/-- The presence of type `i` depends on the bits of the block of type `i`. -/
theorem dependsOn_presentSet (i : Fin 3) : DependsOn (· ∈ X.presentSet i) (X.block i) :=
  (dependsOn_setOf_isPivotal (X.presentSet i)).mono fun _ he => mem_coe.2 (X.mem_block.2 he)

/-- Whether type `i` is present can be seen from the configuration of its block. -/
theorem part_mem_presentSet {i : Fin 3} {y : ι → Bool} :
    X.part i y ∈ X.presentSet i ↔ y ∈ X.presentSet i :=
  iff_of_eq (X.dependsOn_presentSet i fun e he => by simp [part, mem_coe.1 he])

/-- **Independent blocks.** Events that depend on the bits of the blocks of the three types are
independent. -/
theorem bernProb_iInter (q : ι → ℝ) {E : Fin 3 → Set (ι → Bool)}
    (hE : ∀ l, DependsOn (· ∈ E l) (X.block l)) :
    bernProb q (⋂ l, E l) = ∏ l, bernProb q (E l) :=
  bernProb_iInter_of_dependsOn q (fun _ _ h => disjoint_coe.2 (X.disjoint_block h)) hE

/-! ### Atoms and their masses -/

/-- The event that type `i` is present and that the bits of its block have the configuration
`z`. -/
def atom (i : Fin 3) (z : ι → Bool) : Set (ι → Bool) := {y | X.part i y = z ∧ y ∈ X.presentSet i}

/-- An atom depends on the bits of its block. -/
theorem dependsOn_atom (i : Fin 3) (z : ι → Bool) : DependsOn (· ∈ X.atom i z) (X.block i) :=
  fun x y h => by
    simp only [atom, Set.mem_ofPred_eq, X.dependsOn_part i h]
    exact congrArg _ (X.dependsOn_presentSet i h)

/-- The atoms of a type divide the event that the type is present. -/
theorem sum_bernProb_atom (q : ι → ℝ) (i : Fin 3) :
    ∑ z, bernProb q (X.atom i z) = bernProb q (X.presentSet i) := by
  classical
  simp only [bernProb_def, ← bernExp_finset_sum]
  refine bernExp_congr q fun y => ?_
  simp [atom, Set.indicator_apply, ite_and]

/-- A bounded function has a limit along the ultrafilter of the small numbers. -/
theorem exists_tendsto {g : ℝ → ℝ} {a b : ℝ} (h : ∀ᶠ p in X.small, g p ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto g X.small (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' (X.small.map g) h

/-- The probability that type `i` is present is about `n p`. -/
theorem tendsto_presentSet (i : Fin 3) :
    Tendsto (fun p => bernProb (X.bias p) (X.presentSet i) / p) X.small (𝓝 n) := by
  refine Tendsto.congr' ?_ ((tendsto_bernProb_present_nameReport n i).mono_left X.small_le)
  filter_upwards [X.eventually_bernProb_eq] with p hp
  exact congrArg (· / p) (hp fun v => Present v i).symm

/-- **The mass of a configuration `z`** of the block of type `i`: the limit of the probability of
the atom, divided by `p`. -/
noncomputable def mass (i : Fin 3) (z : ι → Bool) : ℝ :=
  limUnder (X.small : Filter ℝ) fun p => bernProb (X.bias p) (X.atom i z) / p

/-- The mass of a configuration is a limit. -/
theorem tendsto_mass (i : Fin 3) (z : ι → Bool) :
    Tendsto (fun p => bernProb (X.bias p) (X.atom i z) / p) X.small (𝓝 (X.mass i z)) := by
  have h : ∀ᶠ p in X.small,
      bernProb (X.bias p) (X.atom i z) / p ∈ Set.Icc (0 : ℝ) (n + 1) := by
    filter_upwards [X.eventually_mem_Ioo, X.fullSupport,
      (X.tendsto_presentSet i).eventually_le_const (lt_add_one (n : ℝ))] with p hp hq h
    refine ⟨div_nonneg (bernProb_nonneg hq.isBias _) hp.1.le, le_trans ?_ h⟩
    exact div_le_div_of_nonneg_right (bernProb_mono hq.isBias fun y hy => hy.2) hp.1.le
  obtain ⟨c, -, hc⟩ := X.exists_tendsto h
  exact tendsto_nhds_limUnder ⟨c, hc⟩

/-- Masses are nonnegative. -/
theorem mass_nonneg (i : Fin 3) (z : ι → Bool) : 0 ≤ X.mass i z := by
  refine ge_of_tendsto (X.tendsto_mass i z) ?_
  filter_upwards [X.eventually_mem_Ioo, X.fullSupport] with p hp hq
  exact div_nonneg (bernProb_nonneg hq.isBias _) hp.1.le

/-- The masses of all configurations of a block add up to `n`. -/
theorem sum_mass (i : Fin 3) : ∑ z, X.mass i z = n := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun z _ => X.tendsto_mass i z) ?_
  simpa only [← sum_div, sum_bernProb_atom] using X.tendsto_presentSet i

/-- **Comparing orders.** If a quantity is about `L p ^ k` and at most `c p ^ k + C p ^ (k + 1)`,
then `L ≤ c`. -/
theorem le_of_tendsto_div_pow {g : ℝ → ℝ} {L c C : ℝ} {k : ℕ}
    (hg : Tendsto (fun p => g p / p ^ k) X.small (𝓝 L))
    (h : ∀ᶠ p in X.small, g p ≤ c * p ^ k + C * p ^ (k + 1)) : L ≤ c := by
  have hlim : Tendsto (fun p : ℝ => c + C * p) X.small (𝓝 c) := by
    have h₀ : Tendsto (fun p : ℝ => c + C * p) (𝓝 0) (𝓝 (c + C * 0)) :=
      ((continuous_const_mul C).const_add c).tendsto 0
    rw [mul_zero, add_zero] at h₀
    exact h₀.mono_left (X.small_le.trans nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto hg hlim ?_
  filter_upwards [h, X.eventually_mem_Ioo] with p hp h0
  rw [div_le_iff₀ (pow_pos h0.1 k)]
  calc g p ≤ c * p ^ k + C * p ^ (k + 1) := hp
    _ = (c + C * p) * p ^ k := by ring

end Production

end PosetLaws.ManyBits
