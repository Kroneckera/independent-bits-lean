/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Laws.Covariance
public import PosetLaws.Tools.Probability.IsotonicDual

/-!
# Associated laws on a finite poset

A mass vector `ν` on a poset is *associated* (`IsAssociated`) if `ν(U ∩ V) ≥ ν(U) ν(V)` for all
finite up-sets `U`, `V`. For a law on a finite poset this is the same as nonnegative covariance of
all pairs of increasing functions (`isAssociated_iff_forall_monotone`).

* Laws of increasing maps of independent bits and their limits are associated
  (`isAssociated_of_mem_closure`), and the associated vectors form a closed set
  (`isClosed_setOf_isAssociated`).
* An increasing map carries associated vectors to associated ones (`IsAssociated.pushMass`), and
  along an order embedding nothing is lost (`isAssociated_pushMass_iff`). In particular a law that
  charges only the points of `S` is associated on the poset if and only if it is associated on `S`
  with the induced order (`isAssociated_subtype_iff`).
* Estimates for an associated law. The product of the means of nonnegative increasing functions is
  at most the mean of the product (`IsAssociated.prod_sum_mul_le`). The covariance of an up-set with
  an intersection of up-sets is at most the sum of the covariances with each of them
  (`IsAssociated.setCov_inf_le`). If `ν(A) + ν(C) ≈ 1` and `ν(A ∩ H) + ν(C ∩ H) ≈ ν(H)` with up-sets
  `C`, `H`, then `Cov(A, H)` is at most the sum of the two errors, since `Cov(C, H) ≥ 0`
  (`IsAssociated.setCov_le_of_compl`); so a gate with `ν(A) ≈ a` gives `ν(A ∩ H) ≈ a ν(H)`
  (`IsAssociated.abs_sum_inter_sub_mul_le`). If the pair covariances of `n` up-sets are at most `η`,
  the mass of their intersection is within `n² η` of the product of their masses
  (`IsAssociated.abs_sum_inf_sub_prod_le`).
* The support of an associated law has a least and a greatest point
  (`IsAssociated.exists_isLeast_support`, `IsAssociated.exists_isGreatest_support`).

Source: *Monotone Functions of Independent Bits*, the chapters on Harris' inequality and on the
question when positive correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube PosetLaws.Tools

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

/-- A mass vector `ν` on a poset is **associated** if up-sets are nonnegatively correlated:
`ν(U) ν(V) ≤ ν(U ∩ V)` for all finite up-sets `U` and `V`. -/
def IsAssociated [LE P] (ν : P → ℝ) : Prop :=
  ∀ ⦃U V : Finset P⦄, IsUpperSet (U : Set P) → IsUpperSet (V : Set P) → 0 ≤ setCov ν U V

/-- Unfolding of `IsAssociated`. -/
theorem isAssociated_iff [LE P] {ν : P → ℝ} : IsAssociated ν ↔
    ∀ U V : Finset P, IsUpperSet (U : Set P) → IsUpperSet (V : Set P) →
      (∑ v ∈ U, ν v) * ∑ v ∈ V, ν v ≤ ∑ v ∈ U ∩ V, ν v :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => sub_nonneg

/-! ### Increasing functions -/

/-- The mean of the indicator of a set is its mass. -/
theorem sum_mul_ite_mem [Fintype P] (ν : P → ℝ) (A : Finset P) :
    ∑ v, ν v * (if v ∈ A then 1 else 0) = ∑ v ∈ A, ν v := by
  simp [sum_ite_mem]

/-- For a vector of total mass one, association is nonnegative covariance of all pairs of
increasing functions. -/
theorem isAssociated_iff_forall_monotone [Fintype P] [Preorder P] {ν : P → ℝ}
    (h1 : ∑ v, ν v = 1) : IsAssociated ν ↔ ∀ f g : P → ℝ, Monotone f → Monotone g →
      (∑ v, ν v * f v) * ∑ v, ν v * g v ≤ ∑ v, ν v * (f v * g v) := by
  classical
  constructor
  · intro h f g hf hg
    have hcov : ∀ a b : P → ℝ, ∑ v, ν v * (a v - ∑ w, ν w * a w) * b v =
        ∑ v, ν v * (a v * b v) - (∑ v, ν v * a v) * ∑ v, ν v * b v := fun a b => by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    have h0 : ∀ a : P → ℝ, ∑ v, ν v * (a v - ∑ w, ν w * a w) = 0 := fun a => by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul, sub_self]
    have hthr : ∀ (a b : P → ℝ) (t : ℝ), ∑ v, {v | t ≤ b v}.indicator a v =
        ∑ v, a v * if v ∈ univ.filter (fun v => t ≤ b v) then 1 else 0 := fun a b t =>
      sum_congr rfl fun v _ => by by_cases hv : t ≤ b v <;> simp [hv]
    have hup : ∀ {b : P → ℝ}, Monotone b → ∀ t : ℝ,
        IsUpperSet ((univ.filter fun v => t ≤ b v : Finset P) : Set P) := fun hb t v w hvw hv => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact hv.trans (hb hvw)
    -- first an increasing function against an up-set
    have key : ∀ V : Finset P, IsUpperSet (V : Set P) →
        0 ≤ ∑ v, ν v * ((if v ∈ V then 1 else 0) - ∑ w, ν w * if w ∈ V then 1 else 0) * f v :=
      fun V hV => sum_mul_nonneg_of_threshold _ f (h0 _) fun t => by
        rw [hthr, hcov]
        simp only [ite_zero_mul_ite_zero, one_mul, ← mem_inter, sum_mul_ite_mem]
        exact h hV (hup hf t)
    have := sum_mul_nonneg_of_threshold (fun v => ν v * (f v - ∑ w, ν w * f w)) g (h0 f)
      fun t => by
        have hk := key _ (hup hg t)
        rw [hcov] at hk
        rw [hthr, hcov, sum_congr rfl fun v _ => by rw [mul_comm (f v)], mul_comm (∑ v, ν v * f v)]
        exact hk
    rw [hcov] at this
    linarith
  · intro h U V hU hV
    have := h _ _ (Monotone.ite_one_zero (P := (· ∈ U)) fun _ _ h => hU h)
      (Monotone.ite_one_zero (P := (· ∈ V)) fun _ _ h => hV h)
    simp only [ite_zero_mul_ite_zero, one_mul, ← mem_inter, sum_mul_ite_mem] at this
    exact sub_nonneg.2 this

/-! ### Image laws and limits -/

/-- The associated vectors form a closed set: association survives limits. -/
theorem isClosed_setOf_isAssociated (P : Type*) [DecidableEq P] [LE P] :
    IsClosed {ν : P → ℝ | IsAssociated ν} := by
  simp only [IsAssociated, setCov, Set.ofPred_forall]
  exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

/-- **Limits of laws of increasing maps of independent bits are associated**, by Harris' inequality.
-/
theorem isAssociated_of_mem_closure [PartialOrder P] [MeasurableSpace P] {ν : P → ℝ}
    (hν : ν ∈ closure (finiteImageLaws P)) : IsAssociated ν := by
  refine closure_minimal (fun ν hν => ?_) (isClosed_setOf_isAssociated P) hν
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  intro U V hU hV
  rw [setCov_readingLaw]
  exact bernCov_nonneg hp.isBias (hU.preimage hf).monotone_indicator_one
    (hV.preimage hf).monotone_indicator_one

/-! ### Change of the poset -/

/-- An increasing map carries associated vectors to associated vectors. -/
theorem IsAssociated.pushMass [Fintype Q] [Preorder P] [Preorder Q] {κ : Q → ℝ}
    (hκ : IsAssociated κ) {φ : Q → P} (hφ : Monotone φ) : IsAssociated (pushMass φ κ) := by
  intro U V hU hV
  rw [setCov_pushMass]
  exact hκ (fun a b hab ha => by simpa using hU (hφ hab) (by simpa using ha))
    fun a b hab ha => by simpa using hV (hφ hab) (by simpa using ha)

/-- Along an order embedding nothing is lost: every up-set of the smaller poset comes from an
up-set of the larger one. -/
theorem isAssociated_pushMass_iff [Fintype P] [Fintype Q] [Preorder P] [Preorder Q] {κ : Q → ℝ}
    (φ : Q ↪o P) : IsAssociated (BernoulliCube.pushMass φ κ) ↔ IsAssociated κ := by
  classical
  refine ⟨fun h U V hU hV => ?_, fun h => h.pushMass φ.monotone⟩
  -- the up-set generated by the image of `U`
  let up : Finset Q → Finset P := fun U => univ.filter fun v => ∃ a ∈ U, φ a ≤ v
  have hup : ∀ U, IsUpperSet (up U : Set P) := fun U v w hvw hv => by
    simp only [up, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    obtain ⟨a, ha, hav⟩ := hv
    exact ⟨a, ha, hav.trans hvw⟩
  have hpre : ∀ {U : Finset Q}, IsUpperSet (U : Set Q) → univ.filter (fun a => φ a ∈ up U) = U :=
    fun {U} hU => by
      ext b
      simp only [up, mem_filter, mem_univ, true_and, φ.le_iff_le]
      exact ⟨fun ⟨a, ha, hab⟩ => hU hab ha, fun hb => ⟨b, hb, le_rfl⟩⟩
  have := h (hup U) (hup V)
  rwa [setCov_pushMass, hpre hU, hpre hV] at this

/-- **Restriction to a set of full mass**: a vector that vanishes outside of `S` is associated if
and only if its restriction to `S`, with the induced order, is associated. -/
theorem isAssociated_subtype_iff [Fintype P] [Preorder P] {S : Finset P} {ν : P → ℝ}
    (hν : ∀ a ∉ S, ν a = 0) : IsAssociated (fun a : S => ν a) ↔ IsAssociated ν := by
  have h : BernoulliCube.pushMass (OrderEmbedding.subtype (· ∈ S)) (fun a : S => ν a) = ν :=
    pushMass_subtype_val S hν
  rw [← isAssociated_pushMass_iff (OrderEmbedding.subtype (· ∈ S)), h]

/-! ### Estimates for associated laws -/

section Estimates

variable [Fintype P] {ν : P → ℝ}

/-- **Association for several functions**: for nonnegative increasing functions under an associated
law the product of the means is at most the mean of the product. -/
theorem IsAssociated.prod_sum_mul_le [Preorder P] (ha : IsAssociated ν) (hν : ν ∈ simplex P)
    {α : Type*} (s : Finset α) {g : α → P → ℝ} (hg0 : ∀ i ∈ s, 0 ≤ g i)
    (hg : ∀ i ∈ s, Monotone (g i)) :
    ∏ i ∈ s, ∑ v, ν v * g i v ≤ ∑ v, ν v * ∏ i ∈ s, g i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hν.2]
  | insert a s has ih =>
    simp only [forall_mem_insert] at hg0 hg
    simp only [prod_insert has]
    refine (mul_le_mul_of_nonneg_left (ih hg0.2 hg.2)
      (sum_nonneg fun v _ => mul_nonneg (hν.1 v) (hg0.1 v))).trans ?_
    exact (isAssociated_iff_forall_monotone hν.2).1 ha _ _ hg.1 fun x y hxy =>
      prod_le_prod₀ (fun i hi => hg0.2 i hi x) fun i hi => hg.2 i hi hxy

/-- An intersection of up-sets is an up-set. -/
theorem isUpperSet_inf [LE P] {ι : Type*} {J : Finset ι} {U : ι → Finset P}
    (hU : ∀ j ∈ J, IsUpperSet (U j : Set P)) : IsUpperSet ((J.inf U : Finset P) : Set P) :=
  fun _ _ hvw hv => by
    simp only [mem_coe, mem_inf] at hv ⊢
    exact fun j hj => hU j hj hvw (hv j hj)

/-- The covariance of an up-set with an intersection of up-sets is at most the sum of the
covariances with each of them. -/
theorem IsAssociated.setCov_inf_le [Preorder P] (ha : IsAssociated ν)
    (hν : ν ∈ simplex P) {A : Finset P}
    (hA : IsUpperSet (A : Set P)) {ι : Type*} (J : Finset ι) {U : ι → Finset P}
    (hU : ∀ j ∈ J, IsUpperSet (U j : Set P)) :
    setCov ν A (J.inf U) ≤ ∑ j ∈ J, setCov ν A (U j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [setCov_univ hν.2]
  | insert a J haJ ih =>
    rw [forall_mem_insert] at hU
    rw [inf_insert, sum_insert haJ]
    have h := setCov_inter_add_setCov_union ν A (U a) (J.inf U)
    have h0 := ha (V := U a ∪ J.inf U) hA
      (by rw [coe_union]; exact hU.1.union (isUpperSet_inf hU.2))
    linarith [ih hU.2]

/-- **The complement test**: if `ν(A) + ν(C) ≈ 1` and `ν(A ∩ H) + ν(C ∩ H) ≈ ν(H)`, then
`Cov(A, H)` is at most the sum of the two errors. -/
theorem IsAssociated.setCov_le_of_compl [Preorder P] (ha : IsAssociated ν)
    (hν : ν ∈ simplex P) {A C H : Finset P}
    (hC : IsUpperSet (C : Set P)) (hH : IsUpperSet (H : Set P)) {η₁ η₂ : ℝ}
    (h₁ : |∑ v ∈ A, ν v + ∑ v ∈ C, ν v - 1| ≤ η₁)
    (h₂ : |∑ v ∈ A ∩ H, ν v + ∑ v ∈ C ∩ H, ν v - ∑ v ∈ H, ν v| ≤ η₂) :
    setCov ν A H ≤ η₁ + η₂ := by
  have hm : (1 - ∑ v ∈ A, ν v - ∑ v ∈ C, ν v) * ∑ v ∈ H, ν v ≤ η₁ :=
    (mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 h₁).1])
      (sum_nonneg_of_mem_simplex hν H)).trans
      (mul_le_of_le_one_right ((abs_nonneg _).trans h₁) (sum_le_one_of_mem_simplex hν H))
  have hid : setCov ν A H + setCov ν C H = (∑ v ∈ A ∩ H, ν v + ∑ v ∈ C ∩ H, ν v -
      ∑ v ∈ H, ν v) + (1 - ∑ v ∈ A, ν v - ∑ v ∈ C, ν v) * ∑ v ∈ H, ν v := by
    unfold setCov; ring
  linarith [ha hC hH, (abs_le.1 h₂).2]

/-- **A gate**: with `ν(A) ≈ a` and `ν(C) ≈ 1 - a`, the mass `ν(A ∩ H)` is close to `a ν(H)`. -/
theorem IsAssociated.abs_sum_inter_sub_mul_le [Preorder P] (ha : IsAssociated ν)
    (hν : ν ∈ simplex P)
    {A C H : Finset P} (hA : IsUpperSet (A : Set P)) (hC : IsUpperSet (C : Set P))
    (hH : IsUpperSet (H : Set P)) {a η₁ η₂ η₃ : ℝ} (h₁ : |∑ v ∈ A, ν v - a| ≤ η₁)
    (h₂ : |∑ v ∈ C, ν v - (1 - a)| ≤ η₂)
    (h₃ : |∑ v ∈ A ∩ H, ν v + ∑ v ∈ C ∩ H, ν v - ∑ v ∈ H, ν v| ≤ η₃) :
    |∑ v ∈ A ∩ H, ν v - a * ∑ v ∈ H, ν v| ≤ 2 * η₁ + η₂ + η₃ := by
  have hAC : |∑ v ∈ A, ν v + ∑ v ∈ C, ν v - 1| ≤ η₁ + η₂ := by
    rw [abs_le] at h₁ h₂ ⊢; constructor <;> linarith
  have hm : |(∑ v ∈ A, ν v - a) * ∑ v ∈ H, ν v| ≤ η₁ := by
    rw [abs_mul, abs_of_nonneg (sum_nonneg_of_mem_simplex hν H)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sum_le_one_of_mem_simplex hν H)).trans h₁
  have hid : ∑ v ∈ A ∩ H, ν v - a * ∑ v ∈ H, ν v =
      setCov ν A H + (∑ v ∈ A, ν v - a) * ∑ v ∈ H, ν v := by
    unfold setCov; ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (ha hA hH)]
  linarith [ha.setCov_le_of_compl hν hC hH hAC h₃]

/-- **Sum minus product**: if the pair covariances of the up-sets `U j`, `j ∈ J`, are at most
`η`, the mass of their intersection is within `|J|² η` of the product of their masses. -/
theorem IsAssociated.abs_sum_inf_sub_prod_le [Preorder P] (ha : IsAssociated ν)
    (hν : ν ∈ simplex P) {ι : Type*}
    (J : Finset ι) {U : ι → Finset P} (hU : ∀ j ∈ J, IsUpperSet (U j : Set P))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → setCov ν (U j) (U l) ≤ η) :
    |∑ v ∈ J.inf U, ν v - ∏ j ∈ J, ∑ v ∈ U j, ν v| ≤ J.card ^ 2 * η := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [hν.2]
  | insert a J haJ ih =>
    rw [forall_mem_insert] at hU
    have hηJ := ih hU.2 fun j hj l hl => hη j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    have hcov : setCov ν (U a) (J.inf U) ≤ J.card * η :=
      (ha.setCov_inf_le hν hU.1 J hU.2).trans <| (sum_le_sum fun l hl =>
        hη a (mem_insert_self a J) l (mem_insert_of_mem hl) fun h => haJ (h ▸ hl)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hcov0 := ha hU.1 (isUpperSet_inf hU.2)
    have hm : |(∑ v ∈ U a, ν v) * (∑ v ∈ J.inf U, ν v - ∏ j ∈ J, ∑ v ∈ U j, ν v)| ≤
        J.card ^ 2 * η := by
      rw [abs_mul, abs_of_nonneg (sum_nonneg_of_mem_simplex hν _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sum_le_one_of_mem_simplex hν _)).trans hηJ
    have hid : ∑ v ∈ (insert a J).inf U, ν v - ∏ j ∈ insert a J, ∑ v ∈ U j, ν v =
        setCov ν (U a) (J.inf U) +
          (∑ v ∈ U a, ν v) * (∑ v ∈ J.inf U, ν v - ∏ j ∈ J, ∑ v ∈ U j, ν v) := by
      rw [inf_insert, prod_insert haJ, setCov]; ring
    rw [hid, card_insert_of_notMem haJ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hcov0]
    have hc : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    push_cast
    nlinarith

end Estimates

/-! ### The support -/

section Support

variable [Fintype P] [PartialOrder P] {ν : P → ℝ}

/-- **The support of an associated law has a least point.** -/
theorem IsAssociated.exists_isLeast_support (hν : IsAssociated ν) (h : ν ∈ simplex P) :
    ∃ u, ν u ≠ 0 ∧ ∀ v, ν v ≠ 0 → u ≤ v := by
  classical
  have hne : (univ.filter fun v => ν v ≠ 0).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    have := h.2
    rw [sum_eq_zero fun v _ => not_not.1 (filter_eq_empty_iff.1 he (mem_univ v))] at this
    exact zero_ne_one this
  obtain ⟨x, hx⟩ := exists_minimal hne
  rw [minimal_iff_forall_lt] at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  refine ⟨x, hx.1, fun v hv => ?_⟩
  -- below `v` there is a minimal point `y` of the support
  obtain ⟨y, hyv, hy⟩ := (Set.toFinite {v | ν v ≠ 0}).exists_le_minimal hv
  suffices hxy : x = y from hxy ▸ hyv
  by_contra hxy
  -- the up-sets of the points not below `x` and not below `y` miss the masses of `x` and `y`
  have hm : ∀ z, (∀ w, w < z → ν w = 0) → ∑ w with ¬w ≤ z, ν w = 1 - ν z := fun z hz => by
    have h1 := sum_filter_add_sum_filter_not univ (fun w => w ≤ z) ν
    rw [h.2, sum_eq_single_of_mem z (by simp) fun w hw hwz =>
      hz w (lt_of_le_of_ne (mem_filter.1 hw).2 hwz)] at h1
    linarith
  have hxm : ∀ w, w < x → ν w = 0 := fun w hw => not_not.1 fun h => hx.2 hw h
  have hym : ∀ w, w < y → ν w = 0 := fun w hw => not_not.1 fun h =>
    (hy.not_prop_of_lt hw) h
  have hup : ∀ z : P, IsUpperSet ((univ.filter fun w => ¬w ≤ z : Finset P) : Set P) :=
    fun z v w hvw hv => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact fun hwz => hv (hvw.trans hwz)
  have hinter : ∑ w ∈ (univ.filter fun w => ¬w ≤ x) ∩ (univ.filter fun w => ¬w ≤ y), ν w +
      (ν x + ν y) = 1 := by
    rw [← h.2, ← filter_and, ← sum_filter_add_sum_filter_not univ (fun w => ¬w ≤ x ∧ ¬w ≤ y) ν,
      ← sum_pair hxy]
    congr 1
    refine sum_subset (fun w hw => ?_) fun w hw hw' => ?_
    · rcases mem_insert.1 hw with rfl | hw
      · simp
      · simp [mem_singleton.1 hw]
    · simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hw
      simp only [mem_insert, mem_singleton, not_or] at hw'
      exact hw.elim (fun h => hxm w (lt_of_le_of_ne h hw'.1)) fun h =>
        hym w (lt_of_le_of_ne h hw'.2)
  have hcov := hν (hup x) (hup y)
  rw [setCov, hm x hxm, hm y hym] at hcov
  have := mul_pos ((h.1 x).lt_of_ne' hx.1) ((h.1 y).lt_of_ne' hy.prop)
  linarith

/-- **The support of an associated law has a greatest point.** -/
theorem IsAssociated.exists_isGreatest_support (hν : IsAssociated ν) (h : ν ∈ simplex P) :
    ∃ u, ν u ≠ 0 ∧ ∀ v, ν v ≠ 0 → v ≤ u := by
  classical
  have hne : (univ.filter fun v => ν v ≠ 0).Nonempty := by
    obtain ⟨u, hu, -⟩ := hν.exists_isLeast_support h
    exact ⟨u, by simpa using hu⟩
  obtain ⟨x, hx⟩ := exists_maximal hne
  rw [maximal_iff_forall_gt] at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  refine ⟨x, hx.1, fun v hv => ?_⟩
  -- above `v` there is a maximal point `y` of the support
  obtain ⟨y, hvy, hy⟩ := (Set.toFinite {v | ν v ≠ 0}).exists_le_maximal hv
  suffices hxy : x = y from hxy ▸ hvy
  by_contra hxy
  -- the up-sets of the points above `x` and above `y` have the masses of `x` and `y`
  have hxm : ∀ w, x < w → ν w = 0 := fun w hw => not_not.1 fun h => hx.2 hw h
  have hym : ∀ w, y < w → ν w = 0 := fun w hw => not_not.1 fun h =>
    (hy.not_prop_of_gt hw) h
  have hm : ∀ z, (∀ w, z < w → ν w = 0) → ∑ w with z ≤ w, ν w = ν z := fun z hz =>
    sum_eq_single_of_mem z (by simp) fun w hw hwz =>
      hz w (lt_of_le_of_ne (mem_filter.1 hw).2 (Ne.symm hwz))
  have hup : ∀ z : P, IsUpperSet ((univ.filter fun w => z ≤ w : Finset P) : Set P) :=
    fun z v w hvw hv => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact hv.trans hvw
  have hinter : ∑ w ∈ (univ.filter fun w => x ≤ w) ∩ (univ.filter fun w => y ≤ w), ν w = 0 :=
    sum_eq_zero fun w hw => by
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hw
      rcases eq_or_ne x w with rfl | hxw
      · exact hym x (lt_of_le_of_ne hw.2 (Ne.symm hxy))
      · exact hxm w (lt_of_le_of_ne hw.1 hxw)
  have hcov := hν (hup x) (hup y)
  rw [setCov, hm x hxm, hm y hym, hinter] at hcov
  have := mul_pos ((h.1 x).lt_of_ne' hx.1) ((h.1 y).lt_of_ne' hy.prop)
  linarith

end Support

end PosetLaws.Laws
