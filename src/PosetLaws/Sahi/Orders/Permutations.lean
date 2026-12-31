/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Functional
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Sahi's functionals as signed sums over permutations

The cycles of a permutation `σ` of a finite set, fixed points included, form a partition of this set
(`Equiv.Perm.cyclePartition`). A partition `π` arises in this way from `∏ B ∈ π, (|B| - 1)!`
permutations (`sum_perm_cyclePartition`). So Sahi's functional is
`Eₙ(f₁, …, fₙ) = ∑ σ, (-1)^(c(σ) - 1) ∏ C, E f_C`, where `σ` runs through the permutations of the
indices, `C` through the cycles of `σ`, and `c(σ)` is the number of cycles
(`sahiSum_univ_eq_sum_perm`, `sahi_eq_sum_perm`).

The proof builds permutations one element at a time: a new element becomes a fixed point, or it is
put into a cycle directly before one of the old elements.
-/

@[expose] public section

open Finset Finpartition Equiv Equiv.Perm Nat PosetLaws.Laws

namespace Equiv.Perm

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

instance decidableRelSameCycleSetoid (σ : Perm ι) : DecidableRel (SameCycle.setoid σ) :=
  inferInstanceAs (DecidableRel σ.SameCycle)

/-- The partition of a finite type into the cycles of the permutation `σ`; every fixed point is a
cycle of its own. -/
def cyclePartition (σ : Perm ι) : Finpartition (univ : Finset ι) :=
  Finpartition.ofSetoid (SameCycle.setoid σ)

/-- Two elements lie in the same block of `σ.cyclePartition` if and only if they lie in the same
cycle of `σ`. -/
theorem mem_part_cyclePartition {σ : Perm ι} {i j : ι} :
    j ∈ σ.cyclePartition.part i ↔ σ.SameCycle i j :=
  Finpartition.mem_part_ofSetoid_iff_rel

end Equiv.Perm

namespace PosetLaws.Sahi

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
/-- An equivalence relation that relates every element to its image contains the relation "in the
same cycle". -/
private theorem rel_of_sameCycle {τ : Perm ι} {r : ι → ι → Prop} (hr : Equivalence r)
    (h : ∀ a, r a (τ a)) {a b : ι} (hab : τ.SameCycle a b) : r a b := by
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  induction n with
  | zero => exact hr.refl a
  | succ n ih =>
    rw [_root_.pow_succ', Perm.mul_apply]
    exact hr.trans (ih ⟨n, by simp⟩) (h _)

/-- If the fixed point `x` of `σ` is put into a cycle before `y`, then the cycles are the old ones,
where `x` is in the place of `y`. -/
private theorem sameCycle_swap_mul_iff {σ : Perm ι} {x y : ι} (hx : σ x = x) (hy : y ≠ x)
    {a b : ι} : (swap x y * σ).SameCycle a b ↔
      σ.SameCycle (if a = x then y else a) (if b = x then y else b) := by
  set τ := swap x y * σ with hτ
  set r : ι → ι := fun a => if a = x then y else a with hr
  have hστ : ∀ a, a ≠ x → σ a ≠ x := fun a ha h => ha (σ.injective (h.trans hx.symm))
  have hτx : τ x = y := by rw [hτ, Perm.mul_apply, hx, swap_apply_left]
  have hstep : ∀ a, a ≠ x → σ a ≠ y → τ a = σ a := fun a ha h => by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne (hστ a ha) h]
  have hstep' : ∀ a, σ a = y → τ a = x := fun a h => by
    rw [hτ, Perm.mul_apply, h, swap_apply_right]
  have hxr : ∀ a, τ.SameCycle a (r a) := fun a => by
    by_cases ha : a = x
    · simp only [hr, ha, ite_true]
      exact ⟨1, by simpa using hτx⟩
    · simp only [hr, ha, ite_false]
      exact SameCycle.refl _ _
  constructor
  · refine fun h => rel_of_sameCycle (r := fun a b => σ.SameCycle (r a) (r b))
      ⟨fun _ => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun c => ?_) h
    by_cases hc : c = x
    · simp only [hr, hc, hτx, hy, ite_true, ite_false]
      exact SameCycle.refl _ _
    by_cases hcy : σ c = y
    · simp only [hr, hc, hstep' c hcy, ite_true, ite_false]
      exact ⟨1, by simpa using hcy⟩
    · simp only [hr, hc, hstep c hc hcy, hστ c hc, ite_false]
      exact ⟨1, by simp⟩
  · intro h
    refine (hxr a).trans (SameCycle.trans ?_ (hxr b).symm)
    have key : ∀ c, τ.SameCycle c (σ c) := fun c => by
      by_cases hc : c = x
      · rw [hc, hx]
      by_cases hcy : σ c = y
      · exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, hstep' c hcy, hτx, hcy]⟩
      · exact ⟨1, by simpa using hstep c hc hcy⟩
    exact rel_of_sameCycle ⟨fun _ => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      key h

/-- The cycles of `σ` in the set `S`. -/
private abbrev cyclesIn (σ : Perm ι) (S : Finset ι) : Finpartition S :=
  Finpartition.ofSetSetoid (SameCycle.setoid σ) S

private theorem cyclesIn_parts (σ : Perm ι) (S : Finset ι) :
    (cyclesIn σ S).parts = S.image fun a => {b ∈ S | σ.SameCycle a b} := rfl

private theorem cyclesIn_part {σ : Perm ι} {S : Finset ι} {a : ι} (ha : a ∈ S) :
    (cyclesIn σ S).part a = {b ∈ S | σ.SameCycle a b} := by
  ext b
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel, mem_filter]
  exact and_iff_right ha

omit [DecidableEq ι] [Fintype ι] in
private theorem sameCycle_fixed {σ : Perm ι} {x a : ι} (hx : σ x = x) :
    σ.SameCycle a x ↔ a = x := by
  refine ⟨fun h => ?_, fun h => h ▸ SameCycle.refl _ _⟩
  obtain ⟨n, hn⟩ := h.symm
  rw [← hn, zpow_apply_eq_self_of_apply_eq_self hx]

private theorem cyclesIn_insert {σ : Perm ι} {S : Finset ι} {x : ι} (hxS : x ∉ S)
    (hx : σ x = x) : (cyclesIn σ (insert x S)).parts = insert {x} (cyclesIn σ S).parts := by
  rw [cyclesIn_parts, cyclesIn_parts, image_insert]
  congr 1
  · ext b
    rw [mem_filter, mem_singleton, mem_insert, sameCycle_comm, sameCycle_fixed hx]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
  · refine image_congr fun a ha => ?_
    have hax : ¬σ.SameCycle a x := fun h => hxS ((sameCycle_fixed hx).1 h ▸ mem_coe.1 ha)
    simp only [filter_insert, hax, ite_false]

private theorem cyclesIn_swap_mul {σ : Perm ι} {S : Finset ι} {x y : ι} (hxS : x ∉ S)
    (hx : σ x = x) (hy : y ∈ S) :
    (cyclesIn (swap x y * σ) (insert x S)).parts =
      insert (insert x ((cyclesIn σ S).part y))
        ((cyclesIn σ S).parts.erase ((cyclesIn σ S).part y)) := by
  have hyx : y ≠ x := fun h => hxS (h ▸ hy)
  have hne : ∀ a ∈ S, a ≠ x := fun a ha h => hxS (h ▸ ha)
  have hclass : ∀ a ∈ S, {b ∈ insert x S | (swap x y * σ).SameCycle a b} =
      if σ.SameCycle a y then insert x ((cyclesIn σ S).part y) else {b ∈ S | σ.SameCycle a b} := by
    intro a ha
    have hS : {b ∈ S | (swap x y * σ).SameCycle a b} = {b ∈ S | σ.SameCycle a b} :=
      filter_congr fun b hb => by
        rw [sameCycle_swap_mul_iff hx hyx]; simp only [hne a ha, hne b hb, ite_false]
    rw [filter_insert, hS]
    simp only [sameCycle_swap_mul_iff hx hyx, cyclesIn_part hy, hne a ha, ite_false, ite_true]
    split_ifs with h
    · exact congrArg _ (filter_congr fun b _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩)
    · rfl
  have hclassx : {b ∈ insert x S | (swap x y * σ).SameCycle x b} =
      insert x ((cyclesIn σ S).part y) := by
    rw [filter_insert, ite_eq_left (SameCycle.refl _ _), cyclesIn_part hy]
    refine congrArg _ (filter_congr fun b hb => ?_)
    rw [sameCycle_swap_mul_iff hx hyx]
    simp only [hne b hb, ite_false, ite_true]
  rw [cyclesIn_parts, image_insert, hclassx, image_congr fun a ha => hclass a (mem_coe.1 ha)]
  ext C
  rw [cyclesIn_part hy, cyclesIn_parts]
  simp only [mem_insert, mem_image, mem_erase]
  refine or_congr_right' fun hC => ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases h : σ.SameCycle a y
    · exact absurd (by simp only [h, ite_true]) hC
    · simp only [h, ite_false]
      refine ⟨fun h' => h ?_, a, ha, rfl⟩
      have : a ∈ {b ∈ S | σ.SameCycle y b} := h' ▸ mem_filter.2 ⟨ha, SameCycle.refl _ _⟩
      exact (mem_filter.1 this).2.symm
  · rintro ⟨hCy, a, ha, rfl⟩
    refine ⟨a, ha, ite_eq_right fun h => hCy ?_⟩
    exact filter_congr fun b _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The permutations that move only elements of `S ∪ {x}` are the products `(x y) σ`, where `σ`
moves only elements of `S` and `y ∈ S ∪ {x}`. -/
private theorem sum_perm_insert {M : Type*} [AddCommMonoid M] {S : Finset ι} {x : ι} (hxS : x ∉ S)
    (G : Perm ι → M) :
    ∑ τ : Perm ι with ∀ z ∉ insert x S, τ z = z, G τ =
      ∑ σ : Perm ι with ∀ z ∉ S, σ z = z, (G σ + ∑ y ∈ S, G (swap x y * σ)) := by
  have h : ∀ σ : Perm ι, G σ + ∑ y ∈ S, G (swap x y * σ) =
      ∑ y ∈ insert x S, G (swap x y * σ) := fun σ => by
    rw [Finset.sum_insert hxS, swap_self, ← Perm.one_def, one_mul]
  simp only [h]
  rw [← sum_product']
  symm
  refine sum_bij' (fun a _ => swap x a.2 * a.1) (fun τ _ => (swap x (τ x) * τ, τ x)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, y⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    intro z hz
    rw [Perm.mul_apply, h.1 z fun h => hz (mem_insert_of_mem h), swap_apply_of_ne_of_ne]
    · rintro rfl; exact hz (mem_insert_self _ _)
    · rintro rfl; exact hz h.2
  · intro τ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨fun z hz => ?_, by_contra fun h' => ?_⟩
    · rw [Perm.mul_apply]
      by_cases hzx : z = x
      · rw [hzx, swap_apply_right]
      · have hτ : τ z = z := h z (by simp [hz, hzx])
        rw [hτ, swap_apply_of_ne_of_ne hzx]
        exact fun h' => hzx (τ.injective (hτ.trans h'))
    · exact h' (by rw [τ.injective (h _ h')]; exact mem_insert_self _ _)
  · rintro ⟨σ, y⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    have hy : (swap x y * σ) x = y := by rw [Perm.mul_apply, h.1 x hxS, swap_apply_left]
    simp only [hy, ← mul_assoc, swap_mul_self, one_mul]
  · intro τ _
    simp only [← mul_assoc, swap_mul_self, one_mul]
  · exact fun _ _ => rfl

private theorem sum_perm_cyclesIn {R : Type*} [CommSemiring R] (S : Finset ι) :
    ∀ F : Finset (Finset ι) → R, ∑ σ : Perm ι with ∀ z ∉ S, σ z = z, F (cyclesIn σ S).parts =
      ∑ π : Finpartition S, (∏ B ∈ π.parts, ((#B - 1)! : R)) * F π.parts := by
  induction S using Finset.induction_on with
  | empty =>
    intro F
    have h : ({σ : Perm ι | ∀ z ∉ (∅ : Finset ι), σ z = z} : Finset (Perm ι)) = {1} := by
      ext σ; simp [Perm.ext_iff]
    rw [h, sum_singleton, Finpartition.sum_univ_empty fun P => (∏ B ∈ P, ((#B - 1)! : R)) * F P,
      prod_empty, one_mul, (cyclesIn (1 : Perm ι) ∅).parts_eq_empty_iff.2 rfl]
  | insert x S hxS ih =>
    intro F
    rw [sum_perm_insert hxS, Finpartition.sum_univ_insert hxS
      fun P => (∏ B ∈ P, ((#B - 1)! : R)) * F P]
    let F' : Finset (Finset ι) → R := fun P =>
      F (insert {x} P) + ∑ B ∈ P, (#B : R) * F (insert (insert x B) (P.erase B))
    have h1 : ∀ σ ∈ ({σ : Perm ι | ∀ z ∉ S, σ z = z} : Finset (Perm ι)),
        F (cyclesIn σ (insert x S)).parts +
          ∑ y ∈ S, F (cyclesIn (swap x y * σ) (insert x S)).parts = F' (cyclesIn σ S).parts := by
      intro σ hσ
      have hx : σ x = x := (mem_filter.1 hσ).2 x hxS
      rw [cyclesIn_insert hxS hx, sum_congr rfl fun y hy => by rw [cyclesIn_swap_mul hxS hx hy]]
      refine congrArg _ ?_
      rw [← sum_fiberwise_of_maps_to (g := (cyclesIn σ S).part) (t := (cyclesIn σ S).parts)
        fun y hy => (cyclesIn σ S).part_mem.2 hy]
      refine sum_congr rfl fun B hB => ?_
      have hf : {y ∈ S | (cyclesIn σ S).part y = B} = B := by
        ext y
        rw [mem_filter, Finpartition.part_eq_iff_mem _ hB]
        exact ⟨fun h => h.2, fun h => ⟨(cyclesIn σ S).subset hB h, h⟩⟩
      rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, hf, nsmul_eq_mul]
    refine (sum_congr rfl h1).trans ((ih F').trans ?_)
    refine sum_congr rfl fun π _ => ?_
    have hn : ∀ B, x ∈ B → B ∉ π.parts := fun B hB h => hxS (π.subset h hB)
    rw [prod_insert (hn _ (mem_singleton_self x)), card_singleton, mul_add, mul_sum]
    congr 1
    · simp
    refine sum_congr rfl fun B hB => ?_
    have hB' : insert x B ∉ π.parts.erase B := fun h =>
      hn _ (mem_insert_self x B) (mem_of_mem_erase h)
    rw [prod_insert hB', card_insert_of_notMem fun h => hxS (π.subset hB h), Nat.add_sub_cancel,
      ← mul_prod_erase _ _ hB, ← mul_factorial_pred (π.nonempty_of_mem_parts hB).card_ne_zero,
      cast_mul]
    ring

/-- **Counting permutations by their cycles**: every partition `π` of a finite type is the partition
into cycles of `∏ B ∈ π, (|B| - 1)!` permutations. -/
theorem sum_perm_cyclePartition {R : Type*} [CommSemiring R] (F : Finset (Finset ι) → R) :
    ∑ σ : Perm ι, F σ.cyclePartition.parts =
      ∑ π : Finpartition (univ : Finset ι), (∏ B ∈ π.parts, ((#B - 1)! : R)) * F π.parts := by
  rw [← sum_perm_cyclesIn]
  simp only [mem_univ, not_true_eq_false, false_imp_iff, implies_true, filter_true]
  rfl

/-- **Sahi's functional is a signed sum over permutations** `σ` of the indices:
`∑ σ, (-1)^(c(σ) - 1) ∏ C, m C`, where `C` runs through the cycles of `σ`, fixed points included,
and `c(σ)` is the number of cycles. -/
theorem sahiSum_univ_eq_sum_perm {R : Type*} [CommRing R] (m : Finset ι → R) :
    sahiSum m univ = ∑ σ : Perm ι, (-1) ^ (#σ.cyclePartition.parts + 1) *
      ∏ C ∈ σ.cyclePartition.parts, m C := by
  rw [sum_perm_cyclePartition fun P => (-1) ^ (#P + 1) * ∏ C ∈ P, m C, sahiSum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  ring

/-- Sahi's functional of the functions `f_j` as a signed sum over permutations. -/
theorem sahi_eq_sum_perm {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : ι → Ω → ℝ) :
    sahi μ f = ∑ σ : Perm ι, (-1) ^ (#σ.cyclePartition.parts + 1) *
      ∏ C ∈ σ.cyclePartition.parts, mean μ (∏ j ∈ C, f j) :=
  sahiSum_univ_eq_sum_perm _

end PosetLaws.Sahi
