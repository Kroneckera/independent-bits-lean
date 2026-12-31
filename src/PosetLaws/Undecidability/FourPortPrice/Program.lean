/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Basic

/-!
# The price program

The gate program of the four-port price. For a representation `E`
with unknowns `n₀, …, n_k` and a rational `ξ`, the slots are
`x = v₀, v₁, …, v_k`, one product slot `Π_s` for each monomial `s = n_a n_b` occurring in `E`,
`t', θ, θ₂, e₁, z, γ, σ₀, …, σ_k, σ_x, e₂, e₃, σ_L, σ_R, e₄, e₅, V, y₁, …, y₁₆, P_*`,
`2k + N_E + 33` slots in all (`card_slot`). The products are
`Π_s = v_a v_b, θ₂ = θθ, e₁ = t'θ, e₂ = v₂ z, e₃ = x γ, e₄ = θ v₂, e₅ = θ v₃, y₁ = x x,
y_{i+1} = y_i y_i, P_* = y₁₆ V`, `N_E + 23` in all (`length_prods`), and the affine constraints
are `∑_s c^F_s Π_s = 0` for each form `F`, `t' - t = 0`, `θ₂ - θ = 0`, `z - t' + e₁/2 = 0`,
`γ - v_a - σ_a = 0`, `x + σ_x - ξ = 0`, `e₂ - v₁ - e₃ - 4σ_L = 0`,
`v₁ + 2x - e₂ - e₃ - 4σ_R = 0`, `V - v₂ + e₄ - e₅ = 0`. Here `v₁, v₂, v₃` are the ports
`A, B, P`. `forall_mem_prods_iff` and `forall_mem_affs_iff` list the constraints explicitly.

Outline: GUIDE.md §11.6, "The price program".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine MvPolynomial

/-! ### Monomials of degree two -/

namespace Representation

variable (E : Representation)

/-- The first unknown of a monomial `n_a n_b` of degree two (an unspecified unknown otherwise). -/
noncomputable def pairFst (s : Fin (E.k + 1) →₀ ℕ) : Fin (E.k + 1) :=
  (Finsupp.toMultiset s).toList.headD 0

/-- The second unknown of a monomial `n_a n_b` of degree two. -/
noncomputable def pairSnd (s : Fin (E.k + 1) →₀ ℕ) : Fin (E.k + 1) :=
  ((Finsupp.toMultiset s).toList.drop 1).headD 0

variable {E}

/-- A monomial is a pair of `E` exactly when it occurs in some form of `E`. -/
theorem mem_pairs {s : Fin (E.k + 1) →₀ ℕ} : s ∈ E.pairs ↔ ∃ F ∈ E.forms, s ∈ F.support := by
  unfold Representation.pairs
  induction E.forms with
  | nil => simp
  | cons F L ih => simp [ih]

/-- Every pair of `E` is a monomial of degree two. -/
theorem degree_eq_two_of_mem_pairs {s : Fin (E.k + 1) →₀ ℕ} (hs : s ∈ E.pairs) :
    s.degree = 2 := by
  obtain ⟨F, hF, hsF⟩ := mem_pairs.mp hs
  have hhom : F.IsHomogeneous 2 := E.isHomogeneous F hF
  rw [Finsupp.degree_eq_weight_one]
  exact hhom (MvPolynomial.mem_support_iff.mp hsF)

/-- A monomial of degree two is `n_a n_b` with `a = pairFst s`, `b = pairSnd s`. -/
theorem prod_pow_eq_mul_of_degree_eq_two {R : Type*} [CommMonoid R]
    {s : Fin (E.k + 1) →₀ ℕ} (hs : s.degree = 2) (n : Fin (E.k + 1) → R) :
    ∏ a, n a ^ s a = n (E.pairFst s) * n (E.pairSnd s) := by
  have hcard : Multiset.card (Finsupp.toMultiset s) = 2 := by
    rw [Finsupp.card_toMultiset]
    exact hs
  have hlen : ((Finsupp.toMultiset s).toList).length = 2 := by
    rw [Multiset.length_toList]
    exact hcard
  obtain ⟨x, y, hL⟩ := List.length_eq_two.mp hlen
  have hfst : E.pairFst s = x := by
    unfold pairFst
    rw [hL]
    rfl
  have hsnd : E.pairSnd s = y := by
    unfold pairSnd
    rw [hL]
    rfl
  have hM : Finsupp.toMultiset s = {x, y} := by
    rw [← Multiset.coe_toList (Finsupp.toMultiset s), hL]
    rfl
  have hs' : s = (Finsupp.single x 1 + Finsupp.single y 1 : Fin (E.k + 1) →₀ ℕ) := by
    ext a
    calc s a = (Finsupp.toMultiset s).count a := (Finsupp.count_toMultiset s a).symm
      _ = (Finsupp.single x 1 + Finsupp.single y 1 : Fin (E.k + 1) →₀ ℕ) a := by
        rw [hM]
        simp only [add_apply, Finsupp.single_apply, Multiset.insert_eq_cons,
          Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
  rw [hfst, hsnd, hs']
  simp only [add_apply, pow_add]
  rw [Finset.prod_mul_distrib]
  simp [Finsupp.single_apply]

/-- The value of a form of `E` as a sum over the occurring monomials `n_a n_b`. -/
theorem eval_eq_sum_pairs {F : MvPolynomial (Fin (E.k + 1)) ℤ} (hF : F ∈ E.forms)
    (n : Fin (E.k + 1) → ℤ) :
    eval n F = ∑ s ∈ E.pairs, F.coeff s * (n (E.pairFst s) * n (E.pairSnd s)) := by
  have hsub : F.support ⊆ E.pairs := fun s hs => mem_pairs.mpr ⟨F, hF, hs⟩
  rw [MvPolynomial.eval_eq', ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [prod_pow_eq_mul_of_degree_eq_two (degree_eq_two_of_mem_pairs (hsub hs))]
  · intro s _ hns
    rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]

end Representation

/-! ### Slots -/

/-- The named slots of the price program besides the registers, the product slots, the slacks
`σ_a` and the chain `y₁, …, y₁₆`. -/
inductive PriceSlot
  /-- The copy `t'` of the parameter. -/
  | tCopy
  /-- The phase `θ`. -/
  | phase
  /-- The square `θ₂` of the phase. -/
  | phaseSq
  /-- `e₁ = t' θ`. -/
  | e₁
  /-- `z = 2^(-θ) t`. -/
  | zed
  /-- `γ`, at most the ramp and at least every `x n_a`. -/
  | gam
  /-- The slack `σ_x` of `x ≤ ξ`. -/
  | sigX
  /-- `e₂ = v₂ z`. -/
  | e₂
  /-- `e₃ = x γ`. -/
  | e₃
  /-- The slack `σ_L` of the left margin. -/
  | sigL
  /-- The slack `σ_R` of the right margin. -/
  | sigR
  /-- `e₄ = θ v₂`. -/
  | e₄
  /-- `e₅ = θ v₃`. -/
  | e₅
  /-- `V = x P_θ`, the scaled label. -/
  | lab
  /-- `P_* = y₁₆ V`. -/
  | pStar
  deriving DecidableEq, Fintype

/-- There are fifteen named slots. -/
theorem PriceSlot.card : Fintype.card PriceSlot = 15 := rfl

/-- The slots of the price program of `E`: the registers `v₀ = x, v₁, …, v_k`, the product slots
`Π_s`, the slacks `σ₀, …, σ_k`, the named slots and the chain `y₁, …, y₁₆`. -/
abbrev Slot (E : Representation) : Type :=
  Fin (E.k + 1) ⊕ {s // s ∈ E.pairs} ⊕ Fin (E.k + 1) ⊕ PriceSlot ⊕ Fin 16

namespace Slot

variable {E : Representation}

/-- The register `v_a`; `v₀` is the scale `x`. -/
def v (a : Fin (E.k + 1)) : Slot E := Sum.inl a

/-- The product slot `Π_s` of a monomial `s` occurring in `E`. -/
def pi (s : {s // s ∈ E.pairs}) : Slot E := Sum.inr (Sum.inl s)

/-- The slack `σ_a` of `γ ≥ v_a`. -/
def sig (a : Fin (E.k + 1)) : Slot E := Sum.inr (Sum.inr (Sum.inl a))

/-- A named slot. -/
def nm (p : PriceSlot) : Slot E := Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))

/-- The chain slot `y_{i+1}`, meant to be `x^(2^(i+1))`. -/
def y (i : Fin 16) : Slot E := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))

end Slot

/-- The price program has `2k + N + 33` slots. -/
theorem card_slot (E : Representation) : Fintype.card (Slot E) = 2 * E.k + E.pairCount + 33 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, PriceSlot.card,
    Representation.pairCount]
  ring

/-! ### Constraints -/

open Slot

/-- The affine constraint `c₀ + ct t + ∑ c w_v = 0` given by the list of its terms `(v, c)`. -/
def affOfTerms {V : Type*} [DecidableEq V] (c₀ ct : ℚ) (terms : List (V × ℚ)) : AffConstr V where
  c₀ := c₀
  ct := ct
  cw v := ((terms.filter fun p => p.1 = v).map Prod.snd).sum

/-- The coefficient of `v` in the term list `p :: L`. -/
theorem filter_sum_cons {V : Type*} [DecidableEq V] (p : V × ℚ) (L : List (V × ℚ)) (v : V) :
    ((((p :: L).filter fun q => q.1 = v).map Prod.snd).sum : ℚ) =
      (if p.1 = v then p.2 else 0) + ((L.filter fun q => q.1 = v).map Prod.snd).sum := by
  by_cases h : p.1 = v <;> simp [h]

/-- The weighted sum over the slots of a term list. -/
theorem sum_filter_mul_eq {V : Type*} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (L : List (V × ℚ)) :
    ∑ v, ((((L.filter fun q => q.1 = v).map Prod.snd).sum : ℚ) : ℝ) * w v =
      (L.map fun p => (p.2 : ℝ) * w p.1).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [filter_sum_cons, List.map_cons, List.sum_cons]
    simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rw [Fintype.sum_eq_single p.1 fun b hb => by simp [Ne.symm hb]]
    simp

/-- The value of an affine constraint given by a term list. -/
theorem affOfTerms_eval {V : Type*} [Fintype V] [DecidableEq V] (c₀ ct : ℚ)
    (terms : List (V × ℚ)) (t : ℝ) (w : V → ℝ) :
    (affOfTerms c₀ ct terms).eval t w =
      c₀ + ct * t + (terms.map fun p => (p.2 : ℝ) * w p.1).sum := by
  simp only [affOfTerms, AffConstr.eval]
  rw [sum_filter_mul_eq]

namespace Representation

variable (E : Representation)

/-- The affine constraint `∑_s c^F_s Π_s = 0` of a form `F`. -/
def formConstr (F : MvPolynomial (Fin (E.k + 1)) ℤ) : AffConstr (Slot E) where
  c₀ := 0
  ct := 0
  cw := Sum.elim 0 (Sum.elim (fun s => (F.coeff s.val : ℚ)) 0)

/-- The product constraints of the price program. -/
noncomputable def prods : List (Slot E × Slot E × Slot E) :=
  (E.pairs.attach.toList.map fun s => (v (E.pairFst s.val), v (E.pairSnd s.val), pi s)) ++
    [(nm .phase, nm .phase, nm .phaseSq), (nm .tCopy, nm .phase, nm .e₁),
      (v (E.port 1), nm .zed, nm .e₂), (v 0, nm .gam, nm .e₃), (nm .phase, v (E.port 1), nm .e₄),
      (nm .phase, v (E.port 2), nm .e₅), (v 0, v 0, y 0)] ++
    (List.finRange 15).map (fun i => (y i.castSucc, y i.castSucc, y i.succ)) ++
    [(y 15, nm .lab, nm .pStar)]

/-- The affine constraints of the price program with the bound `ξ` on the scale. -/
def affs (ξ : ℚ) : List (AffConstr (Slot E)) :=
  E.forms.map E.formConstr ++
    [affOfTerms 0 (-1) [(nm .tCopy, 1)], affOfTerms 0 0 [(nm .phaseSq, 1), (nm .phase, -1)],
      affOfTerms 0 0 [(nm .zed, 1), (nm .tCopy, -1), (nm .e₁, 1 / 2)]] ++
    (List.finRange (E.k + 1)).map
      (fun a => affOfTerms 0 0 [(nm .gam, 1), (v a, -1), (sig a, -1)]) ++
    [affOfTerms (-ξ) 0 [(v 0, 1), (nm .sigX, 1)],
      affOfTerms 0 0 [(nm .e₂, 1), (v (E.port 0), -1), (nm .e₃, -1), (nm .sigL, -4)],
      affOfTerms 0 0 [(v (E.port 0), 1), (v 0, 2), (nm .e₂, -1), (nm .e₃, -1), (nm .sigR, -4)],
      affOfTerms 0 0 [(nm .lab, 1), (v (E.port 1), -1), (nm .e₄, 1), (nm .e₅, -1)]]

/-- The price program of `E` with the bound `ξ`: scale `v₀`, registers `v₁, …, v_k`. -/
noncomputable def priceProgram (ξ : ℚ) : GateProgram (Slot E) E.k where
  scale := v 0
  reg := ⟨fun i => v i.succ, fun _ _ h => Fin.succ_injective _ (Sum.inl_injective h)⟩
  reg_ne_scale i h := Fin.succ_ne_zero i (Sum.inl_injective h)
  prods := E.prods
  affs := E.affs ξ

/-- The scale of the price program is `v₀`. -/
@[simp]
theorem priceProgram_scale (ξ : ℚ) : (E.priceProgram ξ).scale = v 0 := rfl

/-- The registers of the price program are `v₁, …, v_k`. -/
@[simp]
theorem priceProgram_reg (ξ : ℚ) (i : Fin E.k) : (E.priceProgram ξ).reg i = v i.succ := rfl

/-- The product constraints of the price program. -/
@[simp]
theorem priceProgram_prods (ξ : ℚ) : (E.priceProgram ξ).prods = E.prods := rfl

/-- The affine constraints of the price program. -/
@[simp]
theorem priceProgram_affs (ξ : ℚ) : (E.priceProgram ξ).affs = E.affs ξ := rfl

/-- The price program has `N + 23` product constraints. -/
theorem length_prods : E.prods.length = E.pairCount + 23 := by
  simp only [prods, List.length_append, List.length_map, List.length_finRange, List.length_cons,
    List.length_nil, Finset.length_toList, Finset.card_attach, pairCount]

/-- The product constraints, explicitly, for any relation `P` between the output and the
product of the inputs. -/
theorem forall_mem_prods_iff {w : Slot E → ℝ} (P : ℝ → ℝ → Prop) :
    (∀ p ∈ E.prods, P (w p.2.2) (w p.1 * w p.2.1)) ↔
      (∀ s : {s // s ∈ E.pairs}, P (w (pi s)) (w (v (E.pairFst s.val)) * w (v (E.pairSnd s.val)))) ∧
      P (w (nm .phaseSq)) (w (nm .phase) * w (nm .phase)) ∧
      P (w (nm .e₁)) (w (nm .tCopy) * w (nm .phase)) ∧
      P (w (nm .e₂)) (w (v (E.port 1)) * w (nm .zed)) ∧
      P (w (nm .e₃)) (w (v 0) * w (nm .gam)) ∧
      P (w (nm .e₄)) (w (nm .phase) * w (v (E.port 1))) ∧
      P (w (nm .e₅)) (w (nm .phase) * w (v (E.port 2))) ∧
      P (w (y 0)) (w (v 0) * w (v 0)) ∧
      (∀ i : Fin 15, P (w (y i.succ)) (w (y i.castSucc) * w (y i.castSucc))) ∧
      P (w (nm .pStar)) (w (y 15) * w (nm .lab)) := by
  simp only [prods, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    Finset.mem_toList, Finset.mem_attach, List.mem_finRange, List.mem_nil_iff, false_implies,
    implies_true, forall_const, and_true, and_assoc]

/-- The value of the constraint of a form. -/
theorem formConstr_eval (F : MvPolynomial (Fin (E.k + 1)) ℤ) (t : ℝ) (w : Slot E → ℝ) :
    (E.formConstr F).eval t w = ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * w (pi s) := by
  simp [AffConstr.eval, formConstr, Fintype.sum_sum_type, Slot.pi]

/-- The affine constraints, explicitly, for any property `P` of their values. -/
theorem forall_mem_affs_iff {ξ : ℚ} {t : ℝ} {w : Slot E → ℝ} (P : ℝ → Prop) :
    (∀ a ∈ E.affs ξ, P (a.eval t w)) ↔
      (∀ F ∈ E.forms, P (∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * w (pi s))) ∧
      P (w (nm .tCopy) - t) ∧
      P (w (nm .phaseSq) - w (nm .phase)) ∧
      P (w (nm .zed) - w (nm .tCopy) + w (nm .e₁) / 2) ∧
      (∀ a, P (w (nm .gam) - w (v a) - w (sig a))) ∧
      P (w (v 0) + w (nm .sigX) - ξ) ∧
      P (w (nm .e₂) - w (v (E.port 0)) - w (nm .e₃) - 4 * w (nm .sigL)) ∧
      P (w (v (E.port 0)) + 2 * w (v 0) - w (nm .e₂) - w (nm .e₃) - 4 * w (nm .sigR)) ∧
      P (w (nm .lab) - w (v (E.port 1)) + w (nm .e₄) - w (nm .e₅)) := by
  obtain ⟨e1, e2, e3, eg, e4, e5, e6, e7⟩ :
      (affOfTerms 0 (-1) [(nm .tCopy, 1)]).eval t w = w (nm .tCopy) - t ∧
      (affOfTerms 0 0 [(nm .phaseSq, 1), (nm .phase, -1)]).eval t w =
        w (nm .phaseSq) - w (nm .phase) ∧
      (affOfTerms 0 0 [(nm .zed, 1), (nm .tCopy, -1), (nm .e₁, 1 / 2)]).eval t w =
        w (nm .zed) - w (nm .tCopy) + w (nm .e₁) / 2 ∧
      (∀ a : Fin (E.k + 1), (affOfTerms 0 0 [(nm .gam, 1), (v a, -1), (sig a, -1)]).eval t w =
        w (nm .gam) - w (v a) - w (sig a)) ∧
      (affOfTerms (-ξ) 0 [(v 0, 1), (nm .sigX, 1)]).eval t w = w (v 0) + w (nm .sigX) - ξ ∧
      (affOfTerms 0 0 [(nm .e₂, 1), (v (E.port 0), -1), (nm .e₃, -1), (nm .sigL, -4)]).eval t w =
        w (nm .e₂) - w (v (E.port 0)) - w (nm .e₃) - 4 * w (nm .sigL) ∧
      (affOfTerms 0 0 [(v (E.port 0), 1), (v 0, 2), (nm .e₂, -1), (nm .e₃, -1),
        (nm .sigR, -4)]).eval t w =
        w (v (E.port 0)) + 2 * w (v 0) - w (nm .e₂) - w (nm .e₃) - 4 * w (nm .sigR) ∧
      (affOfTerms 0 0 [(nm .lab, 1), (v (E.port 1), -1), (nm .e₄, 1), (nm .e₅, -1)]).eval t w =
        w (nm .lab) - w (v (E.port 1)) + w (nm .e₄) - w (nm .e₅) := by
    refine ⟨?_, ?_, ?_, fun a => ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [affOfTerms_eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast
      ring
  simp only [affs, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_finRange, List.mem_nil_iff, false_implies, implies_true, forall_const, and_true,
    and_assoc, formConstr_eval, e1, e2, e3, eg, e4, e5, e6, e7]

/-- Only the constraint `t' - t = 0` contains the parameter. -/
theorem ct_eq_zero_of_mem_affs {ξ : ℚ} {a : AffConstr (Slot E)} (ha : a ∈ E.affs ξ)
    (hne : a ≠ affOfTerms 0 (-1) [(nm .tCopy, 1)]) : a.ct = 0 := by
  simp only [affs, List.mem_append, List.mem_map, List.mem_cons, List.mem_finRange,
    List.mem_nil_iff, or_false, true_and, or_assoc] at ha
  rcases ha with ⟨F, -, rfl⟩ | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd rfl hne

end Representation

end PosetLaws.Undecidability.FourPortPrice
