/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Fresh

/-!
# Independent blocks of a Bernoulli product

Products of functions of disjoint blocks of coordinates, positivity of expectations under full
support, and the finite sums of product weights behind them. See `GUIDE.md`, section 4.

* `sum_fiber_prod`: the sum of a product weight `∏ᵢ aᵢ (X i)` over the families `X` with
  `Gᵢ (X i) = Yᵢ` for all `i` is `∏ᵢ ∑_{Gᵢ b = Yᵢ} aᵢ b`.
* `sum_pi_prod_fiber`: a sum over families `X : ι → β` of a product weight `∏ᵢ w (X i)` times a
  function of `φ ∘ X` regroups along the fibres of `φ`, one coordinate at a time.
* `bernExp_prod_sigma`: on a cube indexed by a disjoint union `Σ i, β i` of blocks, the
  expectation of a product of functions of distinct blocks is the product of their expectations.
* `bernExp_prod_apply`: the same for functions of single coordinates.
* `bernExp_pos`: under full support, a nonnegative function that is positive somewhere has
  positive expectation.
* `bernExp_comp_eq_sum_of_dependsOn`: readings `X k` with values in a finite type that depend on
  pairwise disjoint sets of coordinates are independent, so their joint law is the product of the
  laws; `bernExp_comp_eq_of_dependsOn` compares two such families.
* `bernExp_comp_of_dependsOn`: for readings with values in `Bool` the joint law is again a Bernoulli
  law, whose bias at `k` is the probability that the reading `k` is true; for the blocks `{i} × β`
  of `ι × β` this is `bernExp_comp_blocks`.
* `bernExp_sup`: the union of two independent Bernoulli configurations is a Bernoulli
  configuration, with the failure probabilities multiplied; hence a decreasing event of the union
  has at most the product of its probabilities (`bernProb_sup_le`). `bernExp_comp_sup_left` is the
  union with a fixed word.
-/

@[expose] public section

namespace BernoulliCube

open Finset

/-! ### Sums of product weights along fibres -/

/-- The sum of a product weight over the fibre of a coordinatewise map factorizes. -/
theorem sum_fiber_prod {ι β γ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq γ]
    [CommSemiring M] (G : ι → β → γ) (a : ι → β → M) (Y : ι → γ) :
    ∑ X ∈ univ.filter (fun X : ι → β => (fun i => G i (X i)) = Y), ∏ i, a i (X i) =
      ∏ i, ∑ b with G i b = Y i, a i b := by
  rw [prod_univ_sum]
  congr 1
  ext X
  simp [funext_iff, Fintype.mem_piFinset]

/-- A sum over families of a product weight times a function of the coordinatewise image `φ ∘ X`
regroups along the fibres of `φ`. -/
theorem sum_pi_prod_fiber {ι β γ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Fintype γ] [DecidableEq γ] [CommSemiring M] (w : β → M) (φ : β → γ) (G : (ι → γ) → M) :
    ∑ X : ι → β, (∏ i, w (X i)) * G (fun i => φ (X i)) =
      ∑ Y : ι → γ, G Y * ∏ i, ∑ b with φ b = Y i, w b := by
  rw [← sum_fiberwise univ (fun X : ι → β => fun i => φ (X i))]
  refine sum_congr rfl fun Y _ => ?_
  rw [← sum_fiber_prod (fun _ => φ) (fun _ => w), mul_sum]
  refine sum_congr rfl fun X hX => ?_
  rw [(mem_filter.1 hX).2, mul_comm]

/-! ### Independence of blocks and positivity -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Independence of blocks.** On the cube indexed by `Σ i, β i`, the expectation of a product of
functions of the distinct blocks is the product of the expectations, each under the restricted
product. -/
theorem bernExp_prod_sigma {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (q : (Σ i, β i) → ℝ)
    (g : ∀ i, (β i → Bool) → ℝ) :
    bernExp q (fun w => ∏ i, g i (fun b => w ⟨i, b⟩)) =
      ∏ i, bernExp (fun b => q ⟨i, b⟩) (g i) := by
  have hL : ∀ w : (Σ i, β i) → Bool,
      bernWeight q w * ∏ i, g i (fun b => w ⟨i, b⟩) =
        ∏ i, (bernWeight (fun b => q ⟨i, b⟩) (fun b => w ⟨i, b⟩) *
          g i (fun b => w ⟨i, b⟩)) := by
    intro w
    rw [prod_mul_distrib]
    congr 1
    simp only [bernWeight, Fintype.prod_sigma]
  unfold bernExp
  rw [Fintype.prod_sum (fun i (y : β i → Bool) => bernWeight (fun b => q ⟨i, b⟩) y * g i y)]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => Bool) _ _ hL

/-- The expectation of a product of functions of single coordinates is the product of their
expectations. -/
theorem bernExp_prod_apply (q : ι → ℝ) (g : ι → Bool → ℝ) :
    bernExp q (fun z => ∏ i, g i (z i)) = ∏ i, (q i * g i true + (1 - q i) * g i false) := by
  have hw : ∀ x : ι → Bool, bernWeight q x * ∏ i, g i (x i) =
      ∏ i, ((if x i then q i else 1 - q i) * g i (x i)) := fun x => by
    rw [prod_mul_distrib]
    rfl
  unfold bernExp
  simp only [hw]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then q i else 1 - q i) * g i b)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Under full support, a nonnegative function that is positive at some word has positive
expectation. -/
theorem bernExp_pos {p : ι → ℝ} (hp : FullSupport p) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {x₀ : ι → Bool} (hx₀ : 0 < f x₀) : 0 < bernExp p f := by
  unfold bernExp
  calc (0 : ℝ) < bernWeight p x₀ * f x₀ := mul_pos (bernWeight_pos hp x₀) hx₀
    _ ≤ ∑ x, bernWeight p x * f x :=
      single_le_sum (f := fun x => bernWeight p x * f x)
        (fun x _ => mul_nonneg (bernWeight_nonneg hp.isBias x) (hf x)) (mem_univ x₀)

/-! ### Readings of disjoint sets of coordinates -/

/-- **Independent readings.** Readings `X k` that depend on pairwise disjoint sets `D k` of
coordinates are independent: the joint law of the family is the product of the laws. -/
theorem bernExp_comp_eq_sum_of_dependsOn {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    (p : ι → ℝ) (X : κ → (ι → Bool) → γ) {D : κ → Set ι}
    (hD : Pairwise (Function.onFun Disjoint D)) (hX : ∀ k, DependsOn (X k) (D k))
    (Φ : (κ → γ) → ℝ) :
    bernExp p (fun ω => Φ fun k => X k ω) =
      ∑ c : κ → γ, (∏ k, bernProb p {ω | X k ω = c k}) * Φ c := by
  classical
  calc bernExp p (fun ω => Φ fun k => X k ω)
      = bernExp p (fun ω => ∑ c : κ → γ, Φ c * ∏ k, if X k ω = c k then (1 : ℝ) else 0) :=
        bernExp_congr p fun ω => by simp [prod_boole, ← funext_iff]
    _ = ∑ c : κ → γ, (∏ k, bernProb p {ω | X k ω = c k}) * Φ c := by
        rw [bernExp_finset_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [bernExp_const_mul, bernExp_prod_of_dependsOn p univ (hD.set_pairwise _)
          fun k _ x y hxy => congrArg (fun v => if v = c k then (1 : ℝ) else 0) (hX k hxy),
          mul_comm]
        simp only [bernExp_ite_one]

/-- **Two readings with the same coordinate laws.** Let the readings `X k` of one cube and `X' k` of
another cube, with values in a finite type, depend on pairwise disjoint sets of coordinates. If
`X k` and `X' k` have the same law for each `k`, then the two families have the same joint law. -/
theorem bernExp_comp_eq_of_dependsOn {ι' κ γ : Type*} [Fintype ι'] [DecidableEq ι'] [Finite κ]
    [Finite γ] (p : ι → ℝ) (p' : ι' → ℝ) {X : κ → (ι → Bool) → γ} {X' : κ → (ι' → Bool) → γ}
    {D : κ → Set ι} {D' : κ → Set ι'} (hD : Pairwise (Function.onFun Disjoint D))
    (hD' : Pairwise (Function.onFun Disjoint D')) (hX : ∀ k, DependsOn (X k) (D k))
    (hX' : ∀ k, DependsOn (X' k) (D' k))
    (h : ∀ k c, bernProb p {x | X k x = c} = bernProb p' {x | X' k x = c}) (Φ : (κ → γ) → ℝ) :
    bernExp p (fun x => Φ fun k => X k x) = bernExp p' fun x => Φ fun k => X' k x := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite γ
  simp only [bernExp_comp_eq_sum_of_dependsOn p X hD hX,
    bernExp_comp_eq_sum_of_dependsOn p' X' hD' hX', h]

/-- **Independent events**: events that depend on pairwise disjoint sets of coordinates are
independent. -/
theorem bernProb_iInter_of_dependsOn {κ : Type*} [Fintype κ] (p : ι → ℝ)
    {A : κ → Set (ι → Bool)} {D : κ → Set ι} (hD : Pairwise (Function.onFun Disjoint D))
    (hA : ∀ k, DependsOn (· ∈ A k) (D k)) : bernProb p (⋂ k, A k) = ∏ k, bernProb p (A k) := by
  refine Eq.trans (bernExp_congr p fun x => ?_) (bernExp_prod_of_dependsOn p univ
    (hD.set_pairwise _) fun k _ => dependsOn_indicator_one (hA k))
  classical
  simp [Set.indicator_apply, prod_boole]

/-- **Readings of disjoint sets of coordinates.** If the coordinate `k` of a reading `z` of the
cube reads only the coordinates `D k`, and these sets are pairwise disjoint, then `z` has the
Bernoulli law whose bias at `k` is the probability that `z · k` is true. -/
theorem bernExp_comp_of_dependsOn {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ)
    (z : (ι → Bool) → κ → Bool) {D : κ → Set ι} (hD : Pairwise (Function.onFun Disjoint D))
    (hz : ∀ k, DependsOn (fun x => z x k) (D k)) (F : (κ → Bool) → ℝ) :
    bernExp p (fun x => F (z x)) = bernExp (fun k => bernProb p {x | z x k = true}) F := by
  refine (bernExp_comp_eq_sum_of_dependsOn p (fun k x => z x k) hD hz F).trans
    (sum_congr rfl fun y _ => congrArg (· * F y) (prod_congr rfl fun k _ => ?_))
  cases y k
  · rw [ite_eq_right Bool.false_ne_true, ← bernProb_compl]
    congr 1
    ext x
    simp
  · rfl

/-- **Functions of disjoint blocks**: if the coordinate `i` of a reading of `ι × β → Bool` depends
only on the block `{i} × β`, the reading has the Bernoulli law whose bias at `i` is the probability
of the block event. -/
theorem bernExp_comp_blocks {β : Type*} [Fintype β] [DecidableEq β] (q : ι × β → ℝ)
    (g : ι → (β → Bool) → Bool) (F : (ι → Bool) → ℝ) :
    bernExp q (fun z => F fun i => g i fun b => z (i, b)) =
      bernExp (fun i => bernProb (fun b => q (i, b)) {y | g i y = true}) F := by
  rw [bernExp_comp_of_dependsOn q (fun z i => g i fun b => z (i, b)) (D := fun i => {e | e.1 = i})
    (fun i j hij => Set.disjoint_left.2 fun e hi hj => hij (hi.symm.trans hj))
    (fun i z z' h => congrArg (g i) (funext fun b => h (i, b) rfl)) F]
  congr 1
  funext i
  exact bernProb_comp_embedding (Function.Embedding.sectR i β) q {y | g i y = true}

/-! ### The union of two independent configurations -/

/-- **The union of two independent Bernoulli configurations** is a Bernoulli configuration: a
coordinate fails in the union when it fails in both, so the failure probabilities multiply. -/
theorem bernExp_sup (p q : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (fun i => 1 - (1 - p i) * (1 - q i)) f =
      bernExp p fun x => bernExp q fun y => f (x ⊔ y) := by
  set a : ι → Bool × Bool → ℝ := fun i c =>
    (if c.1 then p i else 1 - p i) * (if c.2 then q i else 1 - q i)
  have hR : ∀ z : ι → Bool, bernWeight (fun i => 1 - (1 - p i) * (1 - q i)) z =
      ∑ Z ∈ univ.filter (fun Z : ι → Bool × Bool => (fun i => (Z i).1 || (Z i).2) = z),
        ∏ i, a i (Z i) := by
    intro z
    rw [sum_fiber_prod (fun _ c => c.1 || c.2) a z, bernWeight]
    refine prod_congr rfl fun i _ => ?_
    cases z i <;> simp [a, Finset.sum_filter, Fintype.sum_prod_type]
    ring
  have hL : ∀ x y : ι → Bool, bernWeight p x * bernWeight q y = ∏ i, a i (x i, y i) :=
    fun x y => by simp only [bernWeight, a, ← prod_mul_distrib]
  symm
  calc (∑ x, bernWeight p x * ∑ y, bernWeight q y * f (x ⊔ y))
      = ∑ Z : ι → Bool × Bool, (∏ i, a i (Z i)) * f (fun i => (Z i).1 || (Z i).2) := by
        rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, hL]
        rfl
    _ = ∑ z, ∑ Z ∈ univ.filter (fun Z : ι → Bool × Bool => (fun i => (Z i).1 || (Z i).2) = z),
          (∏ i, a i (Z i)) * f (fun i => (Z i).1 || (Z i).2) := (sum_fiberwise _ _ _).symm
    _ = ∑ z, bernWeight (fun i => 1 - (1 - p i) * (1 - q i)) z * f z := by
        refine sum_congr rfl fun z _ => ?_
        rw [hR, sum_mul]
        exact sum_congr rfl fun Z hZ => by rw [(mem_filter.1 hZ).2]

/-- The join of a fixed word `x` with a word of biases `q` has the biases `1` on `x` and `q`
elsewhere. -/
theorem bernExp_comp_sup_left (q : ι → ℝ) (x : ι → Bool) (f : (ι → Bool) → ℝ) :
    bernExp q (fun y => f (x ⊔ y)) = bernExp (fun i => if x i then 1 else q i) f := by
  rw [← bernExp_ite_word (fun z => bernExp q fun y => f (z ⊔ y)) x, ← bernExp_sup]
  exact congrArg (bernExp · f) (funext fun i => by cases x i <;> simp)

/-- A decreasing event of the union of two independent configurations has at most the product of
its probabilities under the two laws. -/
theorem bernProb_sup_le {p q : ι → ℝ} (hp : IsBias p) (hq : IsBias q) {D : Set (ι → Bool)}
    (hD : IsLowerSet D) :
    bernProb (fun i => 1 - (1 - p i) * (1 - q i)) D ≤ bernProb p D * bernProb q D := by
  have hpt (x y : ι → Bool) :
      D.indicator (1 : (ι → Bool) → ℝ) (x ⊔ y) ≤ D.indicator 1 x * D.indicator 1 y := by
    by_cases h : x ⊔ y ∈ D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hD le_sup_left h),
        Set.indicator_of_mem (hD le_sup_right h)]
      simp
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (Set.indicator_one_nonneg D x) (Set.indicator_one_nonneg D y)
  calc bernProb (fun i => 1 - (1 - p i) * (1 - q i)) D
      = bernExp p fun x => bernExp q fun y => D.indicator 1 (x ⊔ y) := by
        rw [bernProb, bernExp_sup]
    _ ≤ bernExp p fun x => bernExp q fun y => D.indicator 1 x * D.indicator 1 y :=
        bernExp_mono hp fun x => bernExp_mono hq fun y => hpt x y
    _ = bernProb p D * bernProb q D := by
        simp only [bernProb, bernExp]
        rw [sum_mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

end BernoulliCube
