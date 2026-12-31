/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Order.Zorn
public import Tarski.Algebra.Order.Ring.Cone
public import Tarski.Algebra.Polynomial.OddDegree
public import Tarski.FieldTheory.IntermediateField.Adjoin

/-!
# A real closed extension of an ordered field

Every ordered field `k` has a strictly monotone ring homomorphism into a real closed ordered
field (`Tarski.exists_isRealClosed_extension`); it is the real closure of `k` (Artin–Schreier).

Let `Ω` be an algebraically closed field containing `k`. For an intermediate field `E` of
`Ω / k`, let `cone E` be the set of sums `Σ cᵢ zᵢ²` with `0 ≤ cᵢ ∈ k` and `zᵢ ∈ E`, and call `E`
real if `-1 ∉ cone E` (the ordering of `k` extends to an ordering of `E`). By Zorn's lemma there
is a maximal real `E`. For it:

* if `a ∈ E` and `-a ∉ cone E`, then `a` is a square in `E`: otherwise a square root `β ∉ E` of
  `a` gives a larger field `E(β)`, so `-1 = Σ cᵢ (uᵢ + vᵢ β)² = t₁ + a t₂ + β w`; then `w = 0`
  and `-a = (1 + t₁) / t₂ ∈ cone E`. Hence `cone E` is the set of squares of `E`, and it is the
  positive cone of an ordering of `E`;
* a polynomial of odd degree over `E` has a root in `E`: otherwise a root `β ∉ E` of an
  irreducible factor of odd degree gives `-1 = Σ cᵢ rᵢ(β)²` in `E(β)`, so the minimal polynomial
  of `β`, of odd degree, divides `1 + Σ cᵢ rᵢ²`, which is impossible
  (`Tarski.not_dvd_oneAddSumSq`).

So `E`, ordered by its squares, is real closed, and `k → E` is strictly monotone.

## Main statements

* `Tarski.RealClosure.exists_maximal_isReal`: Zorn's lemma.
* `Tarski.RealClosure.isRealClosed`: a maximal real `E` is real closed.
* `Tarski.exists_isRealClosed_extension`: every ordered field has a real closed extension.

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak98], Definition 1.3.1 and
  Theorem 1.3.2 (existence of the real closure), Theorem 1.2.2.
* E. Artin, O. Schreier, *Algebraische Konstruktion reeller Körper* (1926).
-/

@[expose] public section

namespace Tarski.RealClosure

open Polynomial

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] {E E' : IntermediateField k Ω}

/-! ### Adjoining an element -/

/-- The intermediate field `E(β)`. -/
def adjoin (E : IntermediateField k Ω) (β : Ω) : IntermediateField k Ω :=
  (IntermediateField.adjoin E {β}).restrictScalars k

theorem le_adjoin (E : IntermediateField k Ω) (β : Ω) : E ≤ adjoin E β := fun x hx =>
  (IntermediateField.mem_restrictScalars k).mpr
    (IntermediateField.algebraMap_mem (IntermediateField.adjoin E {β}) ⟨x, hx⟩)

theorem mem_adjoin_self (E : IntermediateField k Ω) (β : Ω) : β ∈ adjoin E β :=
  (IntermediateField.mem_restrictScalars k).mpr (IntermediateField.mem_adjoin_simple_self E β)

/-! ### The cone of an intermediate field -/

variable [LinearOrder k]

/-- The sums `Σ cᵢ zᵢ²` with `0 ≤ cᵢ ∈ k` and `zᵢ ∈ E`. -/
def cone (E : IntermediateField k Ω) : AddSubmonoid Ω :=
  AddSubmonoid.closure {x | ∃ c : k, 0 ≤ c ∧ ∃ z ∈ E, x = algebraMap k Ω c * z ^ 2}

theorem mem_cone_of_mem {c : k} (hc : 0 ≤ c) {z : Ω} (hz : z ∈ E) :
    algebraMap k Ω c * z ^ 2 ∈ cone E :=
  AddSubmonoid.subset_closure ⟨c, hc, z, hz, rfl⟩

theorem algebraMap_mem_cone {c : k} (hc : 0 ≤ c) : algebraMap k Ω c ∈ cone E := by
  simpa using mem_cone_of_mem (E := E) hc (one_mem E)

theorem mem_of_mem_cone {x : Ω} (hx : x ∈ cone E) : x ∈ E := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨c, _, z, hz, rfl⟩ := hx
    exact mul_mem (IntermediateField.algebraMap_mem E c) (pow_mem hz 2)
  | zero => exact zero_mem E
  | add a b _ _ ha hb => exact add_mem ha hb

theorem cone_mono (h : E ≤ E') : cone E ≤ cone E' :=
  AddSubmonoid.closure_mono fun _ ⟨c, hc, z, hz, hx⟩ => ⟨c, hc, z, h hz, hx⟩

/-- An intermediate field is *real* (for the ordering of `k`) if `-1 ∉ cone E`. -/
def IsReal (E : IntermediateField k Ω) : Prop := (-1 : Ω) ∉ cone E

/-- For a maximal real `E` and `β ∉ E`, the field `E(β)` is not real. -/
theorem neg_one_mem_cone_adjoin (hE : Maximal IsReal E) {β : Ω} (hβ : β ∉ E) :
    (-1 : Ω) ∈ cone (adjoin E β) := by
  by_contra h
  exact hβ (hE.2 h (le_adjoin E β) (mem_adjoin_self E β))

/-! ### Relations in `E(β)` -/

/-- If `β ^ 2 ∈ E`, the elements of `cone E(β)` are `t₁ + β² t₂ + β w` with `t₁, t₂ ∈ cone E`
and `w ∈ E`. -/
theorem exists_of_mem_cone_adjoin_sq {β : Ω} (hβ : β ^ 2 ∈ E) {x : Ω}
    (hx : x ∈ cone (adjoin E β)) :
    ∃ t₁ ∈ cone E, ∃ t₂ ∈ cone E, ∃ w ∈ E, x = t₁ + β ^ 2 * t₂ + β * w := by
  unfold cone at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, z, hz, rfl⟩ := hx
    obtain ⟨u, v, huv⟩ := IntermediateField.exists_eq_add_mul_of_mem_adjoin (K := E)
      (c := ⟨β ^ 2, hβ⟩) rfl ((IntermediateField.mem_restrictScalars k).mp hz)
    rw [show z = (u : Ω) + v * β from huv]
    have huv' : algebraMap k Ω c * u * v ∈ E :=
      mul_mem (mul_mem (IntermediateField.algebraMap_mem E c) u.property) v.property
    refine ⟨algebraMap k Ω c * u ^ 2, mem_cone_of_mem hc u.property, algebraMap k Ω c * v ^ 2,
      mem_cone_of_mem hc v.property, algebraMap k Ω c * u * v + algebraMap k Ω c * u * v, ?_, ?_⟩
    · exact add_mem huv' huv'
    · ring
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨t₁, h1, t₂, h2, w, hw, rfl⟩ := ihx
    obtain ⟨s₁, h1', s₂, h2', w', hw', rfl⟩ := ihy
    exact ⟨t₁ + s₁, add_mem h1 h1', t₂ + s₂, add_mem h2 h2', w + w', add_mem hw hw', by ring⟩

/-- If `-1 = Σ cᵢ zᵢ²` in `E(β)`, then the minimal polynomial of `β` divides some
`1 + Σ cᵢ rᵢ²` with `0 ≤ cᵢ ∈ k`. -/
theorem minpoly_dvd_oneAddSumSq {β : Ω} (hβ : IsAlgebraic E β)
    (h : (-1 : Ω) ∈ cone (adjoin E β)) :
    ∃ l : List (k × E[X]), (∀ y ∈ l, 0 ≤ y.1) ∧
      minpoly E β ∣ oneAddSumSq (l.map fun y => (algebraMap k E y.1, y.2)) := by
  -- every element of `cone E(β)` is `Σ cᵢ rᵢ(β)²` with `rᵢ ∈ E[X]`
  have key : ∀ x ∈ cone (adjoin E β), ∃ l : List (k × E[X]), (∀ y ∈ l, 0 ≤ y.1) ∧
      x = aeval β (((l.map fun y => (algebraMap k E y.1, y.2)).map
        fun y => C y.1 * y.2 ^ 2).sum) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨c, hc, z, hz, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := IntermediateField.exists_eq_aeval_of_mem_adjoin_simple hβ
        ((IntermediateField.mem_restrictScalars k).mp hz)
      refine ⟨[(c, r)], by simpa using hc, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_mul,
        map_pow, aeval_C, IsScalarTower.algebraMap_apply k E Ω]
    | zero => exact ⟨[], by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨l₁, h₁, rfl⟩ := ha
      obtain ⟨l₂, h₂, rfl⟩ := hb
      exact ⟨l₁ ++ l₂, fun y hy => (List.mem_append.mp hy).elim (h₁ y) (h₂ y), by simp⟩
  obtain ⟨l, hl, hsum⟩ := key _ h
  refine ⟨l, hl, minpoly.dvd E β ?_⟩
  rw [oneAddSumSq, map_add, map_one, ← hsum, add_neg_cancel]

/-! ### Real intermediate fields -/

variable [IsStrictOrderedRing k]

theorem sq_mem_cone {z : Ω} (hz : z ∈ E) : z ^ 2 ∈ cone E := by
  simpa using mem_cone_of_mem (zero_le_one' k) hz

theorem one_mem_cone : (1 : Ω) ∈ cone E := by
  simpa using sq_mem_cone (E := E) (one_mem E)

open scoped Pointwise in
theorem mul_mem_cone {x y : Ω} (hx : x ∈ cone E) (hy : y ∈ cone E) : x * y ∈ cone E := by
  have h := AddSubmonoid.mul_mem_mul hx hy
  rw [cone, AddSubmonoid.closure_mul_closure] at h
  refine AddSubmonoid.closure_mono ?_ h
  rintro _ ⟨_, ⟨c, hc, z, hz, rfl⟩, _, ⟨c', hc', z', hz', rfl⟩, rfl⟩
  exact ⟨c * c', mul_nonneg hc hc', z * z', mul_mem hz hz', by rw [map_mul]; ring⟩

theorem isReal_bot : IsReal (⊥ : IntermediateField k Ω) := by
  intro h
  have hle : cone (⊥ : IntermediateField k Ω) ≤
      (Subsemiring.nonneg k).toAddSubmonoid.map (algebraMap k Ω) := by
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨c, hc, z, hz, rfl⟩
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact ⟨c * d ^ 2, mul_nonneg hc (sq_nonneg d), by simp⟩
  obtain ⟨s, hs, hs'⟩ := hle h
  have hs1 : s = -1 := (algebraMap k Ω).injective (by rw [hs', map_neg, map_one])
  exact absurd (show (0 : k) ≤ -1 from hs1 ▸ hs) (by norm_num)

/-- Zorn's lemma: there is a maximal real intermediate field. -/
theorem exists_maximal_isReal : ∃ E : IntermediateField k Ω, Maximal IsReal E := by
  refine (zorn_le_nonempty₀ {E : IntermediateField k Ω | IsReal E} (fun c hcs hc y hy =>
    ⟨sSup c, fun h => ?_, fun z hz => le_sSup hz⟩) ⊥ isReal_bot).imp fun _ hm => hm.2
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have hdir : Directed (· ≤ ·) (fun E : c => (E : IntermediateField k Ω)) :=
    hc.directedOn.directed_val
  -- the cone of `sSup c` is the directed union of the cones of the members of `c`
  have hsub : cone (sSup c) ≤ ⨆ E : c, cone (E : IntermediateField k Ω) := by
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨d, hd, z, hz, rfl⟩
    rw [sSup_eq_iSup', ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir,
      Set.mem_iUnion] at hz
    obtain ⟨E, hEz⟩ := hz
    exact le_iSup (fun E : c => cone (E : IntermediateField k Ω)) E (mem_cone_of_mem hd hEz)
  obtain ⟨E, hE⟩ := (AddSubmonoid.mem_iSup_of_directed
    (hdir.mono_comp _ fun _ _ h => cone_mono h)).mp (hsub h)
  exact hcs E.property hE

/-! ### The cone as a subsemiring of `E` -/

/-- The cone of `E`, as a subsemiring of `E`. -/
def coneSub (E : IntermediateField k Ω) : Subsemiring E where
  carrier := {x | (x : Ω) ∈ cone E}
  mul_mem' {a b} hx hy := show (a : Ω) * b ∈ cone E from mul_mem_cone hx hy
  one_mem' := by simpa using one_mem_cone
  add_mem' {a b} hx hy := show (a : Ω) + b ∈ cone E from add_mem hx hy
  zero_mem' := by simp

theorem mem_coneSub {x : E} : x ∈ coneSub E ↔ (x : Ω) ∈ cone E := Iff.rfl

/-- For a real `E`, the cone of `E` is a preordering of `E`. -/
theorem coneSub_isPreordering (hE : IsReal E) : (coneSub E).IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨z, rfl⟩
    simpa [mem_coneSub, sq] using sq_mem_cone z.property
  neg_one_notMem h := hE (by simpa [mem_coneSub] using h)

/-- For a real `E`, the cone of `E` is the positive cone of a partial order. -/
theorem coneSub_isPointed (hE : IsReal E) : (coneSub E).IsPointed :=
  (coneSub_isPreordering hE).isPointed

/-! ### Square roots -/

variable [IsAlgClosed Ω]

/-- In a maximal real `E`, an element `a` with `-a ∉ cone E` is a square. -/
theorem exists_sq_eq_of_neg_notMem_cone (hE : Maximal IsReal E) {a : Ω} (ha : a ∈ E)
    (hna : -a ∉ cone E) : ∃ b ∈ E, a = b ^ 2 := by
  obtain ⟨β, hβ2⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  by_cases hβE : β ∈ E
  · exact ⟨β, hβE, hβ2.symm⟩
  exfalso
  have hβsq : β ^ 2 ∈ E := by rw [hβ2]; exact ha
  obtain ⟨t₁, ht₁, t₂, ht₂, w, hw, heq⟩ :=
    exists_of_mem_cone_adjoin_sq hβsq (neg_one_mem_cone_adjoin hE hβE)
  have hw0 : w = 0 := by
    by_contra hw'
    apply hβE
    rw [eq_div_of_mul_eq hw' (show β * w = -1 - t₁ - β ^ 2 * t₂ by rw [heq]; ring)]
    exact div_mem (sub_mem (sub_mem (neg_mem (one_mem E)) (mem_of_mem_cone ht₁))
      (mul_mem hβsq (mem_of_mem_cone ht₂))) hw
  rw [hw0, mul_zero, add_zero, hβ2] at heq
  by_cases ht0 : t₂ = 0
  · rw [ht0, mul_zero, add_zero] at heq
    exact hE.1 (by rw [heq]; exact ht₁)
  · have hs : t₂ * t₂⁻¹ = 1 := mul_inv_cancel₀ ht0
    have key : -a = (1 + t₁) * t₂ * (t₂⁻¹) ^ 2 := by
      linear_combination (a * (t₂ * t₂⁻¹ + 1)) * hs + (t₂ * (t₂⁻¹) ^ 2) * heq
    have hc : -a ∈ cone E := by
      rw [key]
      exact mul_mem_cone (mul_mem_cone (add_mem one_mem_cone ht₁) ht₂)
        (sq_mem_cone (inv_mem (mem_of_mem_cone ht₂)))
    exact hna hc

/-! ### The ordering of a maximal real field -/

/-- For a maximal real `E`, every element of `E` or its negative is in the cone. -/
theorem coneSub_isSpanning (hE : Maximal IsReal E) : (coneSub E).IsSpanning := by
  rw [Subsemiring.isSpanning_def]
  intro x
  by_cases h : -(x : Ω) ∈ cone E
  · exact Or.inr (by simpa [mem_coneSub] using h)
  · obtain ⟨b, hb, hxb⟩ := exists_sq_eq_of_neg_notMem_cone hE x.property h
    exact Or.inl (by rw [mem_coneSub, hxb]; exact sq_mem_cone hb)

/-- The ordering of a maximal real `E`, whose nonnegative elements are the squares. -/
noncomputable abbrev linearOrder (hE : Maximal IsReal E) : LinearOrder E :=
  (coneSub E).toLinearOrder (coneSub_isPointed hE.1) (coneSub_isSpanning hE)

theorem isStrictOrderedRing (hE : Maximal IsReal E) :
    letI := linearOrder hE
    IsStrictOrderedRing E :=
  (coneSub E).isStrictOrderedRing_toLinearOrder _ _

theorem nonneg_iff (hE : Maximal IsReal E) {x : E} :
    (linearOrder hE).le 0 x ↔ (x : Ω) ∈ cone E :=
  (coneSub E).nonneg_iff_toLinearOrder _ _

/-! ### Odd-degree polynomials -/

/-- Over a maximal real `E`, every polynomial of odd degree has a root. -/
theorem exists_isRoot_of_odd_natDegree (hE : Maximal IsReal E) {p : E[X]}
    (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  obtain ⟨q, hqodd, -, hq, hqp⟩ := p.exists_odd_natDegree_monic_irreducible_factor hp
  have hqmap : (q.map (algebraMap E Ω)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hqodd.pos.ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root _ hqmap
  have hβq : aeval β q = 0 := by rwa [IsRoot, eval_map_algebraMap] at hβ
  by_cases hβE : β ∈ E
  · refine ⟨⟨β, hβE⟩, IsRoot.dvd ?_ hqp⟩
    apply (algebraMap E Ω).injective
    rwa [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  · exfalso
    have halg : IsAlgebraic E β := ⟨q, hq.ne_zero, hβq⟩
    obtain ⟨l, hl, hdvd⟩ := minpoly_dvd_oneAddSumSq halg (neg_one_mem_cone_adjoin hE hβE)
    let _ := linearOrder hE
    have := isStrictOrderedRing hE
    have hmin : Odd (minpoly E β).natDegree := by
      rw [← minpoly.eq_of_irreducible hq hβq, natDegree_mul_C (inv_ne_zero
        (leadingCoeff_ne_zero.mpr hq.ne_zero))]
      exact hqodd
    refine not_dvd_oneAddSumSq hmin _ (fun y hy => ?_) hdvd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (nonneg_iff hE).mpr (by simpa using algebraMap_mem_cone (E := E) (hl z hz))

/-! ### A maximal real field is real closed -/

/-- A maximal real `E`, ordered by its squares, is real closed. -/
theorem isRealClosed (hE : Maximal IsReal E) :
    letI := linearOrder hE
    IsRealClosed E := by
  let _ := linearOrder hE
  have := isStrictOrderedRing hE
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_)
    (fun hf => exists_isRoot_of_odd_natDegree hE hf)
  have hx' : (x : Ω) ∈ cone E := (nonneg_iff hE).mp hx
  by_cases h0 : x = 0
  · exact ⟨0, by rw [h0, mul_zero]⟩
  · have hp : (coneSub E).IsPointed := coneSub_isPointed hE.1
    have hnx : -(x : Ω) ∉ cone E := fun hnx => h0 <|
      Subsemiring.isPointed_def.mp hp hx' (by rwa [mem_coneSub, IntermediateField.coe_neg])
    obtain ⟨b, hb, hxb⟩ := exists_sq_eq_of_neg_notMem_cone hE x.property hnx
    exact ⟨⟨b, hb⟩, Subtype.ext (by rw [hxb, sq, IntermediateField.coe_mul])⟩

/-- The inclusion of `k` in a maximal real `E` is strictly monotone. -/
theorem strictMono_algebraMap (hE : Maximal IsReal E) :
    letI := linearOrder hE
    StrictMono (algebraMap k E) := by
  let _ := linearOrder hE
  have := isStrictOrderedRing hE
  intro a b hab
  have hne : algebraMap k E a ≠ algebraMap k E b := (algebraMap k E).injective.ne hab.ne
  refine lt_of_le_of_ne ?_ hne
  rw [← sub_nonneg, ← map_sub, nonneg_iff hE]
  simpa using algebraMap_mem_cone (E := E) (sub_nonneg.mpr hab.le)

end Tarski.RealClosure

namespace Tarski

open RealClosure

universe u

/-- **Real closure** (Artin–Schreier; BCR, Theorem 1.3.2): every ordered field has a strictly
monotone ring homomorphism into a real closed ordered field. -/
theorem exists_isRealClosed_extension (k : Type u) [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (_ : IsRealClosed R) (ι : k →+* R), StrictMono ι := by
  obtain ⟨E, hE⟩ := exists_maximal_isReal (k := k) (Ω := AlgebraicClosure k)
  exact ⟨E, inferInstance, linearOrder hE, isStrictOrderedRing hE, isRealClosed hE,
    algebraMap k E, strictMono_algebraMap hE⟩

end Tarski
