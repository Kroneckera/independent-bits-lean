/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ordinary and suppressed queries in a binary tree

The ordinary process samples both branches. The suppressed process records large queries and
follows their negative branches. We compare their energies, bound the second moment of a
transform and prove association for the conditional means. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteTrigger

/-- A finite binary decision tree querying edges `e : E`, classifying each query as either
ordinary (`ord`) or large (`large`, carrying a tag `tag : Tag`). -/
inductive ExpTree (E Tag : Type*) : Type _
  | leaf : ExpTree E Tag
  | ord (e : E) (lo hi : ExpTree E Tag) : ExpTree E Tag
  | large (e : E) (tag : Tag) (lo hi : ExpTree E Tag) : ExpTree E Tag

namespace ExpTree

variable {E Tag : Type*} [DecidableEq E]

/-- Validity of a tree starting from an already-queried edge set `S`: no edge is queried twice
along any root-to-leaf path. -/
def Valid (S : Finset E) : ExpTree E Tag → Prop
  | .leaf => True
  | .ord e lo hi => e ∉ S ∧ Valid (insert e S) lo ∧ Valid (insert e S) hi
  | .large e _ lo hi => e ∉ S ∧ Valid (insert e S) lo ∧ Valid (insert e S) hi

/-- Normal expectation of a leaf functional `F S v` along the tree starting from `(S, v)`. -/
def normExp (p : E → ℝ) (F : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → ℝ
  | S, v, .leaf => F S v
  | S, v, .ord e lo hi =>
      p e * normExp p F (insert e S) (Function.update v e true) hi +
        (1 - p e) * normExp p F (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo hi =>
      p e * normExp p F (insert e S) (Function.update v e true) hi +
        (1 - p e) * normExp p F (insert e S) (Function.update v e false) lo

/-- Total normal variance-jump energy `∑ λ p(1-p) (Δa)²` over all internal nodes of the tree. -/
def normEnergy (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → ℝ
  | _, _, .leaf => 0
  | S, v, .ord e lo hi =>
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      p e * (1 - p e) * (a1 - a0) ^ 2 +
        p e * normEnergy p a (insert e S) (Function.update v e true) hi +
        (1 - p e) * normEnergy p a (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo hi =>
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      p e * (1 - p e) * (a1 - a0) ^ 2 +
        p e * normEnergy p a (insert e S) (Function.update v e true) hi +
        (1 - p e) * normEnergy p a (insert e S) (Function.update v e false) lo

/-- Ordinary-only normal energy `∑_{ord} λ p(1-p) (Δa)²`. -/
def ordEnergy (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → ℝ
  | _, _, .leaf => 0
  | S, v, .ord e lo hi =>
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      p e * (1 - p e) * (a1 - a0) ^ 2 +
        p e * ordEnergy p a (insert e S) (Function.update v e true) hi +
        (1 - p e) * ordEnergy p a (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo hi =>
      p e * ordEnergy p a (insert e S) (Function.update v e true) hi +
        (1 - p e) * ordEnergy p a (insert e S) (Function.update v e false) lo

/-- Total normal cross-jump sum `∑ λ p(1-p) (Δa)(Δb)` over all internal nodes of the tree. -/
def normCovSum (p : E → ℝ) (a b : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → ℝ
  | _, _, .leaf => 0
  | S, v, .ord e lo hi =>
      let da := a (insert e S) (Function.update v e true) -
        a (insert e S) (Function.update v e false)
      let db := b (insert e S) (Function.update v e true) -
        b (insert e S) (Function.update v e false)
      p e * (1 - p e) * (da * db) +
        p e * normCovSum p a b (insert e S) (Function.update v e true) hi +
        (1 - p e) * normCovSum p a b (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo hi =>
      let da := a (insert e S) (Function.update v e true) -
        a (insert e S) (Function.update v e false)
      let db := b (insert e S) (Function.update v e true) -
        b (insert e S) (Function.update v e false)
      p e * (1 - p e) * (da * db) +
        p e * normCovSum p a b (insert e S) (Function.update v e true) hi +
        (1 - p e) * normCovSum p a b (insert e S) (Function.update v e false) lo

/-- The ordinary-query energy is nonnegative for valid biases. -/
theorem ordEnergy_nonneg {p : E → ℝ} (hp : IsBias p) (a : Finset E → (E → Bool) → ℝ)
    (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) : 0 ≤ ordEnergy p a S v t := by
  induction t generalizing S v with
  | leaf => exact le_rfl
  | ord e lo hi ihlo ihhi =>
    simp only [ordEnergy]
    have h1 : 0 ≤ p e * (1 - p e) *
        (a (insert e S) (Function.update v e true) -
          a (insert e S) (Function.update v e false)) ^ 2 :=
      mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)) (sq_nonneg _)
    have h2 : 0 ≤ p e * ordEnergy p a (insert e S) (Function.update v e true) hi :=
      mul_nonneg (hp e).1 (ihhi (insert e S) (Function.update v e true))
    have h3 : 0 ≤ (1 - p e) *
        ordEnergy p a (insert e S) (Function.update v e false) lo :=
      mul_nonneg (sub_nonneg.2 (hp e).2)
        (ihlo (insert e S) (Function.update v e false))
    linarith
  | large e tag lo hi ihlo ihhi =>
    simp only [ordEnergy]
    exact add_nonneg (mul_nonneg (hp e).1 (ihhi _ _))
      (mul_nonneg (sub_nonneg.2 (hp e).2) (ihlo _ _))

/-- Ordinary queries contribute at most the total energy. -/
theorem ordEnergy_le_normEnergy {p : E → ℝ} (hp : IsBias p) (a : Finset E → (E → Bool) → ℝ)
    (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    ordEnergy p a S v t ≤ normEnergy p a S v t := by
  induction t generalizing S v with
  | leaf => exact le_rfl
  | ord e lo hi ihlo ihhi =>
    simp only [ordEnergy, normEnergy]
    have hhi := mul_le_mul_of_nonneg_left (ihhi (insert e S) (Function.update v e true)) (hp e).1
    have hlo := mul_le_mul_of_nonneg_left (ihlo (insert e S) (Function.update v e false))
      (sub_nonneg.2 (hp e).2)
    linarith
  | large e tag lo hi ihlo ihhi =>
    simp only [ordEnergy, normEnergy]
    have h0 : 0 ≤ p e * (1 - p e) *
        (a (insert e S) (Function.update v e true) -
          a (insert e S) (Function.update v e false)) ^ 2 :=
      mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)) (sq_nonneg _)
    have hhi := mul_le_mul_of_nonneg_left (ihhi (insert e S) (Function.update v e true)) (hp e).1
    have hlo := mul_le_mul_of_nonneg_left (ihlo (insert e S) (Function.update v e false))
      (sub_nonneg.2 (hp e).2)
    linarith

/-- The normal expectation preserves constants. -/
theorem normExp_const (p : E → ℝ) (c : ℝ) (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    normExp p (fun _ _ => c) S v t = c := by
  induction t generalizing S v with
  | leaf => rfl
  | ord e lo hi ihlo ihhi => simp only [normExp, ihlo, ihhi]; ring
  | large e tag lo hi ihlo ihhi => simp only [normExp, ihlo, ihhi]; ring

/-- The normal expectation is monotone for valid biases. -/
theorem normExp_mono {p : E → ℝ} (hp : IsBias p) {F G : Finset E → (E → Bool) → ℝ}
    (h : ∀ S v, F S v ≤ G S v) (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    normExp p F S v t ≤ normExp p G S v t := by
  induction t generalizing S v with
  | leaf => exact h S v
  | ord e lo hi ihlo ihhi =>
    simp only [normExp]
    exact add_le_add (mul_le_mul_of_nonneg_left (ihhi _ _) (hp e).1)
      (mul_le_mul_of_nonneg_left (ihlo _ _) (sub_nonneg.2 (hp e).2))
  | large e tag lo hi ihlo ihhi =>
    simp only [normExp]
    exact add_le_add (mul_le_mul_of_nonneg_left (ihhi _ _) (hp e).1)
      (mul_le_mul_of_nonneg_left (ihlo _ _) (sub_nonneg.2 (hp e).2))

/-- Splitting `condOn` along a fresh coordinate `e ∉ S`. -/
theorem condOn_split_update [Fintype E] (p : E → ℝ) {S : Finset E} {e : E} (he : e ∉ S)
    (f : (E → Bool) → ℝ) (v : E → Bool) :
    condOn p S f v =
      p e * condOn p (insert e S) f (Function.update v e true) +
        (1 - p e) * condOn p (insert e S) f (Function.update v e false) := by
  rw [condOn_split p he f v]
  congr 2 <;>
  · rw [condOn_insert, Function.update_self]
    refine bernExp_congr p fun y => congrArg f (funext fun i => ?_)
    by_cases hi : i = e
    · subst hi; simp
    · by_cases hiS : i ∈ S <;> simp [hi, hiS]

/-- Tower property for `normExp` on conditional expectations `condOn p S f v`. -/
theorem normExp_condOn [Fintype E] (p : E → ℝ) (f : (E → Bool) → ℝ)
    {S : Finset E} {t : ExpTree E Tag} (ht : t.Valid S) (v : E → Bool) :
    normExp p (fun S' v' => condOn p S' f v') S v t = condOn p S f v := by
  induction t generalizing S v with
  | leaf => rfl
  | ord e lo hi ihlo ihhi =>
    simp only [normExp, ihlo ht.2.1, ihhi ht.2.2]
    exact (condOn_split_update p ht.1 f v).symm
  | large e tag lo hi ihlo ihhi =>
    simp only [normExp, ihlo ht.2.1, ihhi ht.2.2]
    exact (condOn_split_update p ht.1 f v).symm

/-- **Exact cross-jump covariance identity** along any valid tree:
`normCovSum p (condOn f) (condOn g) = normExp p (condOn f * condOn g) - condOn f * condOn g`. -/
theorem normCovSum_condOn [Fintype E] (p : E → ℝ) (f g : (E → Bool) → ℝ)
    {S : Finset E} {t : ExpTree E Tag} (ht : t.Valid S) (v : E → Bool) :
    normCovSum p (fun S' v' => condOn p S' f v') (fun S' v' => condOn p S' g v') S v t =
      normExp p (fun S' v' => condOn p S' f v' * condOn p S' g v') S v t -
        condOn p S f v * condOn p S g v := by
  induction t generalizing S v with
  | leaf => simp [normCovSum, normExp]
  | ord e lo hi ihlo ihhi =>
    simp only [normCovSum, normExp, ihlo ht.2.1, ihhi ht.2.2]
    rw [condOn_split_update p ht.1 f v, condOn_split_update p ht.1 g v]
    ring
  | large e tag lo hi ihlo ihhi =>
    simp only [normCovSum, normExp, ihlo ht.2.1, ihhi ht.2.2]
    rw [condOn_split_update p ht.1 f v, condOn_split_update p ht.1 g v]
    ring

/-- **Exact variance-jump identity** along any valid tree:
`normEnergy p (condOn f) = normExp p ((condOn f)^2) - (condOn f)^2`. -/
theorem normEnergy_condOn [Fintype E] (p : E → ℝ) (f : (E → Bool) → ℝ)
    {S : Finset E} {t : ExpTree E Tag} (ht : t.Valid S) (v : E → Bool) :
    normEnergy p (fun S' v' => condOn p S' f v') S v t =
      normExp p (fun S' v' => condOn p S' f v' ^ 2) S v t - condOn p S f v ^ 2 := by
  have h := normCovSum_condOn p f f ht v
  have hEq : normEnergy p (fun S' v' => condOn p S' f v') S v t =
      normCovSum p (fun S' v' => condOn p S' f v') (fun S' v' => condOn p S' f v') S v t := by
    clear h ht
    induction t generalizing S v with
    | leaf => rfl
    | ord e lo hi ihlo ihhi => simp only [normEnergy, normCovSum, ihlo, ihhi, sq]
    | large e tag lo hi ihlo ihhi => simp only [normEnergy, normCovSum, ihlo, ihhi, sq]
  rw [hEq, h]
  simp only [sq]

/-! ### Supermartingale squared-increment bound -/

/-- A node quantity `V S v ∈ [0, 1]` is a supermartingale along `t` if at every internal node
`p e * V_hi + (1 - p e) * V_lo ≤ V_parent`. -/
def IsSupermartingale (p : E → ℝ) (V : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → Prop
  | S, v, .leaf => V S v ∈ Set.Icc (0 : ℝ) 1
  | S, v, .ord e lo hi =>
      V S v ∈ Set.Icc (0 : ℝ) 1 ∧
      p e * V (insert e S) (Function.update v e true) +
        (1 - p e) * V (insert e S) (Function.update v e false) ≤ V S v ∧
      IsSupermartingale p V (insert e S) (Function.update v e true) hi ∧
      IsSupermartingale p V (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo hi =>
      V S v ∈ Set.Icc (0 : ℝ) 1 ∧
      p e * V (insert e S) (Function.update v e true) +
        (1 - p e) * V (insert e S) (Function.update v e false) ≤ V S v ∧
      IsSupermartingale p V (insert e S) (Function.update v e true) hi ∧
      IsSupermartingale p V (insert e S) (Function.update v e false) lo

/-- A bounded supermartingale has its root value in the unit interval. -/
theorem IsSupermartingale.mem_Icc {p : E → ℝ} {V : Finset E → (E → Bool) → ℝ}
    {S : Finset E} {v : E → Bool} {t : ExpTree E Tag} (h : IsSupermartingale p V S v t) :
    V S v ∈ Set.Icc (0 : ℝ) 1 := by
  cases t with
  | leaf => exact h
  | ord _ _ _ => exact h.1
  | large _ _ _ _ => exact h.1

/-- **Supermartingale energy bound**: for any `[0, 1]`-valued supermartingale `V`
along `t`, `normEnergy p V S v t ≤ 3 * V S v - V S v ^ 2`. -/
theorem normEnergy_le_three_mul_of_supermartingale {p : E → ℝ} (hp : IsBias p)
    {V : Finset E → (E → Bool) → ℝ} {S : Finset E} {v : E → Bool} {t : ExpTree E Tag}
    (hV : IsSupermartingale p V S v t) :
    normEnergy p V S v t ≤ 3 * V S v - V S v ^ 2 := by
  induction t generalizing S v with
  | leaf =>
    simp only [normEnergy]
    have h0 := hV.1; have h1 := hV.2
    nlinarith
  | ord e lo hi ihlo ihhi =>
    obtain ⟨hmem, hsup, hhi, hlo⟩ := hV
    simp only [normEnergy]
    set V1 := V (insert e S) (Function.update v e true)
    set V0 := V (insert e S) (Function.update v e false)
    set m := p e * V1 + (1 - p e) * V0
    have h1 := ihhi hhi
    have h0 := ihlo hlo
    have hstep : p e * (1 - p e) * (V1 - V0) ^ 2 + p e * (3 * V1 - V1 ^ 2) +
        (1 - p e) * (3 * V0 - V0 ^ 2) = 3 * m - m ^ 2 := by
      dsimp [m]; ring
    have hm_nn : 0 ≤ m := add_nonneg (mul_nonneg (hp e).1 hhi.mem_Icc.1)
      (mul_nonneg (sub_nonneg.2 (hp e).2) hlo.mem_Icc.1)
    have hmono : 3 * m - m ^ 2 ≤ 3 * V S v - V S v ^ 2 := by
      have hdiff : (3 * V S v - V S v ^ 2) - (3 * m - m ^ 2) = (V S v - m) * (3 - (V S v + m)) := by
        ring
      have h3 : 0 ≤ 3 - (V S v + m) := by linarith [hmem.2]
      nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left h1 (hp e).1
    have hmul0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 (hp e).2)
    linarith
  | large e tag lo hi ihlo ihhi =>
    obtain ⟨hmem, hsup, hhi, hlo⟩ := hV
    simp only [normEnergy]
    set V1 := V (insert e S) (Function.update v e true)
    set V0 := V (insert e S) (Function.update v e false)
    set m := p e * V1 + (1 - p e) * V0
    have h1 := ihhi hhi
    have h0 := ihlo hlo
    have hstep : p e * (1 - p e) * (V1 - V0) ^ 2 + p e * (3 * V1 - V1 ^ 2) +
        (1 - p e) * (3 * V0 - V0 ^ 2) = 3 * m - m ^ 2 := by
      dsimp [m]; ring
    have hm_nn : 0 ≤ m := add_nonneg (mul_nonneg (hp e).1 hhi.mem_Icc.1)
      (mul_nonneg (sub_nonneg.2 (hp e).2) hlo.mem_Icc.1)
    have hmono : 3 * m - m ^ 2 ≤ 3 * V S v - V S v ^ 2 := by
      have hdiff : (3 * V S v - V S v ^ 2) - (3 * m - m ^ 2) = (V S v - m) * (3 - (V S v + m)) := by
        ring
      have h3 : 0 ≤ 3 - (V S v + m) := by linarith [hmem.2]
      nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left h1 (hp e).1
    have hmul0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 (hp e).2)
    linarith

/-! ### Suppressed execution, density bound, martingale L¹, and association -/

/-- State carried along the suppressed path: `S` is all queried edges (ordinary + large),
`S_ord` is the ordinary revealed edges, `v` holds the revealed values on `S_ord` (and `false` on
suppressed large edges), and `U` is the list of `(e, tag)` pairs of suppressed large edges. -/
def supExp (p : E → ℝ) (F : Finset E → Finset E → (E → Bool) → List (E × Tag) → ℝ) :
    Finset E → Finset E → (E → Bool) → List (E × Tag) → ExpTree E Tag → ℝ
  | S, S_ord, v, U, .leaf => F S S_ord v U
  | S, S_ord, v, U, .ord e lo hi =>
      p e * supExp p F (insert e S) (insert e S_ord) (Function.update v e true) U hi +
        (1 - p e) * supExp p F (insert e S) (insert e S_ord) (Function.update v e false) U lo
  | S, S_ord, v, U, .large e tag lo _ =>
      supExp p F (insert e S) S_ord (Function.update v e false) ((e, tag) :: U) lo

/-- The suppressed expectation preserves constants. -/
theorem supExp_const (p : E → ℝ) (c : ℝ) (S S_ord : Finset E) (v : E → Bool)
    (U : List (E × Tag)) (t : ExpTree E Tag) :
    supExp p (fun _ _ _ _ => c) S S_ord v U t = c := by
  induction t generalizing S S_ord v U with
  | leaf => rfl
  | ord e lo hi ihlo ihhi => simp only [supExp, ihlo, ihhi]; ring
  | large e tag lo hi ihlo _ => simp only [supExp, ihlo]

/-- The suppressed expectation preserves addition. -/
theorem supExp_add (p : E → ℝ) (F G : Finset E → Finset E → (E → Bool) → List (E × Tag) → ℝ)
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Tag)) (t : ExpTree E Tag) :
    supExp p (fun S S_ord v U => F S S_ord v U + G S S_ord v U) S S_ord v U t =
      supExp p F S S_ord v U t + supExp p G S S_ord v U t := by
  induction t generalizing S S_ord v U with
  | leaf => rfl
  | ord e lo hi ihlo ihhi => simp only [supExp, ihlo, ihhi]; ring
  | large e tag lo hi ihlo _ => simp only [supExp, ihlo]

/-- A constant factor passes through the suppressed expectation. -/
theorem supExp_const_mul (p : E → ℝ) (c : ℝ)
    (F : Finset E → Finset E → (E → Bool) → List (E × Tag) → ℝ)
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Tag)) (t : ExpTree E Tag) :
    supExp p (fun S S_ord v U => c * F S S_ord v U) S S_ord v U t =
      c * supExp p F S S_ord v U t := by
  induction t generalizing S S_ord v U with
  | leaf => rfl
  | ord e lo hi ihlo ihhi => simp only [supExp, ihlo, ihhi]; ring
  | large e tag lo hi ihlo _ => simp only [supExp, ihlo]

/-- The suppressed expectation is monotone for valid biases. -/
theorem supExp_mono {p : E → ℝ} (hp : IsBias p)
    {F G : Finset E → Finset E → (E → Bool) → List (E × Tag) → ℝ}
    (h : ∀ S S_ord v U, F S S_ord v U ≤ G S S_ord v U)
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Tag)) (t : ExpTree E Tag) :
    supExp p F S S_ord v U t ≤ supExp p G S S_ord v U t := by
  induction t generalizing S S_ord v U with
  | leaf => exact h S S_ord v U
  | ord e lo hi ihlo ihhi =>
    simp only [supExp]
    exact add_le_add (mul_le_mul_of_nonneg_left (ihhi _ _ _ _) (hp e).1)
      (mul_le_mul_of_nonneg_left (ihlo _ _ _ _) (sub_nonneg.2 (hp e).2))
  | large e tag lo hi ihlo _ =>
    simp only [supExp]; exact ihlo _ _ _ _

/-- **Density bound**: if on every suppressed branch the product of `1 - p e` over
suppressed large queries is at least `c > 0` (`c = 1/3` in the trigger exploration), then for any
nonnegative leaf functional `F S v`, `c * supExp p F ≤ normExp p F`. -/
def LargeProdGe (p : E → ℝ) (c : ℝ) : ℝ → ExpTree E Tag → Prop
  | acc, .leaf => c ≤ acc
  | acc, .ord _ lo hi => LargeProdGe p c acc lo ∧ LargeProdGe p c acc hi
  | acc, .large e _ lo _ => LargeProdGe p c (acc * (1 - p e)) lo

/-- A lower bound on the miss product compares the two leaf integrals. -/
theorem mul_supExp_le_normExp {p : E → ℝ} (hp : IsBias p) {c : ℝ} (_hc : 0 ≤ c)
    {F : Finset E → (E → Bool) → ℝ} (hF : ∀ S v, 0 ≤ F S v)
    {S S_ord : Finset E} {v : E → Bool} {U : List (E × Tag)} {acc : ℝ} (hacc : 0 ≤ acc)
    {t : ExpTree E Tag} (hprod : LargeProdGe p c acc t) :
    c * supExp p (fun S' _ v' _ => F S' v') S S_ord v U t ≤ acc * normExp p F S v t := by
  induction t generalizing S S_ord v U acc with
  | leaf =>
    simp only [supExp, normExp]
    exact mul_le_mul_of_nonneg_right hprod (hF S v)
  | ord e lo hi ihlo ihhi =>
    simp only [supExp, normExp]
    have h1 := ihhi (S := insert e S) (S_ord := insert e S_ord) (v := Function.update v e true)
      (U := U) hacc hprod.2
    have h0 := ihlo (S := insert e S) (S_ord := insert e S_ord) (v := Function.update v e false)
      (U := U) hacc hprod.1
    have hmul1 := mul_le_mul_of_nonneg_left h1 (hp e).1
    have hmul0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 (hp e).2)
    linarith
  | large e tag lo hi ihlo _ =>
    simp only [supExp, normExp]
    have hlo := ihlo (S := insert e S) (S_ord := S_ord) (v := Function.update v e false)
      (U := (e, tag) :: U) (mul_nonneg hacc (sub_nonneg.2 (hp e).2)) hprod
    have hhi_nn : 0 ≤ p e * normExp p F (insert e S) (Function.update v e true) hi := by
      refine mul_nonneg (hp e).1 ?_
      have := normExp_mono hp (F := fun _ _ => 0) hF (insert e S) (Function.update v e true) hi
      rwa [normExp_const] at this
    have : acc * (p e * normExp p F (insert e S) (Function.update v e true) hi +
        (1 - p e) * normExp p F (insert e S) (Function.update v e false) lo) =
        acc * (p e * normExp p F (insert e S) (Function.update v e true) hi) +
        acc * (1 - p e) * normExp p F (insert e S) (Function.update v e false) lo := by ring
    rw [this]
    have := mul_nonneg hacc hhi_nn
    linarith

/-- Ordinary energy accumulated under the suppressed measure (taking only the `lo` branch at large
nodes, weighted by `1`). -/
def supOrdEnergy (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ) :
    Finset E → (E → Bool) → ExpTree E Tag → ℝ
  | _, _, .leaf => 0
  | S, v, .ord e lo hi =>
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      p e * (1 - p e) * (a1 - a0) ^ 2 +
        p e * supOrdEnergy p a (insert e S) (Function.update v e true) hi +
        (1 - p e) * supOrdEnergy p a (insert e S) (Function.update v e false) lo
  | S, v, .large e _ lo _ =>
      supOrdEnergy p a (insert e S) (Function.update v e false) lo

/-- Under the density bound `LargeProdGe p c 1 t`, `c * supOrdEnergy ≤ ordEnergy`. -/
theorem mul_supOrdEnergy_le_ordEnergy {p : E → ℝ} (hp : IsBias p) {c : ℝ}
    (a : Finset E → (E → Bool) → ℝ) {S : Finset E} {v : E → Bool} {acc : ℝ} (hacc : 0 ≤ acc)
    {t : ExpTree E Tag} (hprod : LargeProdGe p c acc t) :
    c * supOrdEnergy p a S v t ≤ acc * ordEnergy p a S v t := by
  induction t generalizing S v acc with
  | leaf => simp [supOrdEnergy, ordEnergy]
  | ord e lo hi ihlo ihhi =>
    simp only [supOrdEnergy, ordEnergy]
    have hstep_nn : 0 ≤ p e * (1 - p e) * (a (insert e S) (Function.update v e true) -
        a (insert e S) (Function.update v e false)) ^ 2 :=
      mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)) (sq_nonneg _)
    -- Note `c ≤ acc` because `LargeProdGe` only shrinks `acc` along the tree!
    have hc_le : c ≤ acc := by
      have haux : ∀ (t' : ExpTree E Tag) (a0 : ℝ), 0 ≤ a0 → LargeProdGe p c a0 t' → c ≤ a0 := by
        intro t'
        induction t' with
        | leaf => intro a0 _ h; exact h
        | ord _ lo' _ ih => intro a0 ha0 h; exact ih a0 ha0 h.1
        | large e' _ lo' _ ih =>
          intro a0 ha0 h
          have h1 : c ≤ a0 * (1 - p e') := ih _ (mul_nonneg ha0 (sub_nonneg.2 (hp e').2)) h
          have h2 : a0 * (1 - p e') ≤ a0 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [(hp e').1]) ha0
          linarith
      exact haux lo acc hacc hprod.1
    have h0 := mul_le_mul_of_nonneg_right hc_le hstep_nn
    have hhi := mul_le_mul_of_nonneg_left
      (ihhi (S := insert e S) (v := Function.update v e true) hacc hprod.2) (hp e).1
    have hlo := mul_le_mul_of_nonneg_left
      (ihlo (S := insert e S) (v := Function.update v e false) hacc hprod.1) (sub_nonneg.2 (hp e).2)
    linarith
  | large e tag lo hi ihlo _ =>
    simp only [supOrdEnergy, ordEnergy]
    have hlo := ihlo (S := insert e S) (v := Function.update v e false)
      (mul_nonneg hacc (sub_nonneg.2 (hp e).2)) hprod
    have hhi_nn : 0 ≤ acc * (p e * ordEnergy p a (insert e S) (Function.update v e true) hi) :=
      mul_nonneg hacc (mul_nonneg (hp e).1 (ordEnergy_nonneg hp a _ _ hi))
    linarith

/-- Second moment of a martingale sum along the suppressed path: summing `mult * (child - parent)`
at ordinary nodes (where `a` is a martingale at ordinary nodes and `|mult| ≤ 1`) has
`supExp (S^2) ≤ supOrdEnergy p a`. -/
def supMartingaleSq (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ)
    (mult : Finset E → (E → Bool) → List (E × Tag) → ℝ) :
    Finset E → (E → Bool) → List (E × Tag) → ℝ → ExpTree E Tag → ℝ
  | _, _, _, s, .leaf => s ^ 2
  | S, v, U, s, .ord e lo hi =>
      let m := mult S v U
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      let ap := p e * a1 + (1 - p e) * a0
      p e * supMartingaleSq p a mult (insert e S) (Function.update v e true) U
          (s + m * (a1 - ap)) hi +
      (1 - p e) * supMartingaleSq p a mult (insert e S) (Function.update v e false) U
          (s + m * (a0 - ap)) lo
  | S, v, U, s, .large e tag lo _ =>
      supMartingaleSq p a mult (insert e S) (Function.update v e false) ((e, tag) :: U) s lo

/-- Ordinary squared jumps control the second moment of the suppressed transform. -/
theorem supMartingaleSq_le {p : E → ℝ} (hp : IsBias p)
    (a : Finset E → (E → Bool) → ℝ)
    (mult : Finset E → (E → Bool) → List (E × Tag) → ℝ)
    (hmult : ∀ S v U, |mult S v U| ≤ 1)
    (S : Finset E) (v : E → Bool) (U : List (E × Tag)) (s : ℝ) (t : ExpTree E Tag) :
    supMartingaleSq p a mult S v U s t ≤ s ^ 2 + supOrdEnergy p a S v t := by
  induction t generalizing S v U s with
  | leaf => simp [supMartingaleSq, supOrdEnergy]
  | ord e lo hi ihlo ihhi =>
    simp only [supMartingaleSq, supOrdEnergy]
    set m := mult S v U
    set a1 := a (insert e S) (Function.update v e true)
    set a0 := a (insert e S) (Function.update v e false)
    set ap := p e * a1 + (1 - p e) * a0
    have hhi := ihhi (insert e S) (Function.update v e true) U (s + m * (a1 - ap))
    have hlo := ihlo (insert e S) (Function.update v e false) U (s + m * (a0 - ap))
    have hsq_id : p e * (s + m * (a1 - ap)) ^ 2 + (1 - p e) * (s + m * (a0 - ap)) ^ 2 =
        s ^ 2 + m ^ 2 * (p e * (1 - p e) * (a1 - a0) ^ 2) := by
      dsimp [ap]; ring
    have hm2 : m ^ 2 ≤ 1 := by
      have := abs_le.1 (hmult S v U)
      nlinarith
    have hvar_nn : 0 ≤ p e * (1 - p e) * (a1 - a0) ^ 2 :=
      mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)) (sq_nonneg _)
    have hmul_hi := mul_le_mul_of_nonneg_left hhi (hp e).1
    have hmul_lo := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
    nlinarith
  | large e tag lo hi ihlo _ =>
    simp only [supMartingaleSq, supOrdEnergy]
    exact ihlo _ _ _ _

/-- **Association on the suppressed tree**: for any two monotone functions
`f, g : (E → Bool) → ℝ`, the covariance of the leaf conditional expectations `condOn p S_ord f v`
and `condOn p S_ord g v` under the suppressed distribution is nonnegative! -/
theorem supExp_condOn_mul_ge [Fintype E] {p : E → ℝ} (hp : IsBias p)
    {f g : (E → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g)
    {S S_ord : Finset E} (hsub : S_ord ⊆ S) (v : E → Bool) (U : List (E × Tag))
    {t : ExpTree E Tag} (ht : t.Valid S) :
    supExp p (fun _ S' v' _ => condOn p S' f v') S S_ord v U t *
      supExp p (fun _ S' v' _ => condOn p S' g v') S S_ord v U t ≤
      supExp p (fun _ S' v' _ => condOn p S' f v' * condOn p S' g v') S S_ord v U t := by
  -- First note that for any `h`, `supExp (condOn p S' h v') = condOn p S_ord h v`!
  have hmean : ∀ (h : (E → Bool) → ℝ) (S S_ord : Finset E) (_ : S_ord ⊆ S) (v : E → Bool)
      (U : List (E × Tag)) (t : ExpTree E Tag), t.Valid S →
      supExp p (fun _ S' v' _ => condOn p S' h v') S S_ord v U t = condOn p S_ord h v := by
    intro h S S_ord hsub v U t ht
    induction t generalizing S S_ord v U with
    | leaf => rfl
    | ord e lo hi ihlo ihhi =>
      have he_ord : e ∉ S_ord := fun hm => ht.1 (hsub hm)
      have hsub' : insert e S_ord ⊆ insert e S := insert_subset_insert e hsub
      simp only [supExp, ihlo (insert e S) (insert e S_ord) hsub' _ _ ht.2.1,
        ihhi (insert e S) (insert e S_ord) hsub' _ _ ht.2.2]
      exact (condOn_split_update p he_ord h v).symm
    | large e tag lo hi ihlo _ =>
      have he_ord : e ∉ S_ord := fun hm => ht.1 (hsub hm)
      have hsub' : S_ord ⊆ insert e S := hsub.trans (subset_insert e S)
      simp only [supExp, ihlo (insert e S) S_ord hsub' _ _ ht.2.1]
      refine bernExp_congr p fun y => congrArg h (funext fun i => ?_)
      by_cases hi : i ∈ S_ord
      · have hie : i ≠ e := fun hEq => he_ord (hEq ▸ hi)
        simp [hi, Function.update_of_ne hie]
      · simp [hi]
  rw [hmean f S S_ord hsub v U t ht, hmean g S S_ord hsub v U t ht]
  induction t generalizing S S_ord v U with
  | leaf => exact le_rfl
  | ord e lo hi ihlo ihhi =>
    have he_ord : e ∉ S_ord := fun hm => ht.1 (hsub hm)
    have hsub' : insert e S_ord ⊆ insert e S := insert_subset_insert e hsub
    simp only [supExp]
    have hhi := ihhi hsub' (Function.update v e true) U ht.2.2
    have hlo := ihlo hsub' (Function.update v e false) U ht.2.1
    set f1 := condOn p (insert e S_ord) f (Function.update v e true)
    set f0 := condOn p (insert e S_ord) f (Function.update v e false)
    set g1 := condOn p (insert e S_ord) g (Function.update v e true)
    set g0 := condOn p (insert e S_ord) g (Function.update v e false)
    have hupd_le : Function.update v e false ≤ Function.update v e true := fun j => by
      by_cases hj : j = e
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have hf_le : f0 ≤ f1 := monotone_condOn hp (insert e S_ord) hf hupd_le
    have hg_le : g0 ≤ g1 := monotone_condOn hp (insert e S_ord) hg hupd_le
    have hcov_nn : 0 ≤ p e * (1 - p e) * ((f1 - f0) * (g1 - g0)) :=
      mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2))
        (mul_nonneg (sub_nonneg.2 hf_le) (sub_nonneg.2 hg_le))
    rw [condOn_split_update p he_ord f v, condOn_split_update p he_ord g v]
    have hmul1 := mul_le_mul_of_nonneg_left hhi (hp e).1
    have hmul0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
    have hid : p e * (f1 * g1) + (1 - p e) * (f0 * g0) -
        (p e * f1 + (1 - p e) * f0) * (p e * g1 + (1 - p e) * g0) =
        p e * (1 - p e) * ((f1 - f0) * (g1 - g0)) := by ring
    linarith
  | large e tag lo hi ihlo _ =>
    have he_ord : e ∉ S_ord := fun hm => ht.1 (hsub hm)
    have hsub' : S_ord ⊆ insert e S := hsub.trans (subset_insert e S)
    simp only [supExp]
    have hcongr : ∀ h : (E → Bool) → ℝ,
        condOn p S_ord h (Function.update v e false) = condOn p S_ord h v := fun h => by
      refine bernExp_congr p fun y => congrArg h (funext fun i => ?_)
      by_cases hi : i ∈ S_ord
      · have hie : i ≠ e := fun hEq => he_ord (hEq ▸ hi)
        simp [hi, Function.update_of_ne hie]
      · simp [hi]
    rw [← hcongr f, ← hcongr g]
    exact ihlo hsub' (Function.update v e false) ((e, tag) :: U) ht.2.1

end ExpTree

end Percolation.SiteTrigger
