/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Square-zero operators with prescribed anticommutators

Over a nontrivial commutative ring `K`, every symmetric matrix `ε` of finite size is the matrix of
off-diagonal anticommutators of square-zero operators on a nonzero finitely generated `K`-module
(`exists_sq_eq_zero_anticommutator_eq`). These are the relations of a Clifford algebra; the
operators are built by adding one symbol at a time, which doubles the space. See `GUIDE.md` §3.5.

Over a field this gives two families of operators `A i`, `B i` such that the differences
`A i - A j`, `B i - B j` and `A i - B i` are injective, while the kernel of `A i - B j` is exactly
half of the space for `i ≠ j` (`exists_ker_sub_eq_bot_and_finrank_ker_sub`).
-/

@[expose] public section

namespace PosetLaws.Tools

open Module

universe u

/-- Every symmetric matrix `ε` of finite size over a nontrivial commutative ring is the matrix of
off-diagonal anticommutators of square-zero operators on a nonzero finitely generated module.
The diagonal of `ε` plays no role. -/
theorem exists_sq_eq_zero_anticommutator_eq (K : Type u) [CommRing K] [Nontrivial K] {κ : Type*}
    [Finite κ] (ε : κ → κ → K) (hε : ∀ p q, ε p q = ε q p) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Finite K V)
      (_ : Nontrivial V) (A : κ → End K V),
      (∀ p, A p * A p = 0) ∧ ∀ p q, p ≠ q → A p * A q + A q * A p = ε p q • 1 := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨V, _, _, _, _, A, hsq, hanti⟩ := ih (fun p q => ε (e p) (e q)) fun _ _ => hε _ _
    refine ⟨V, _, _, ‹_›, ‹_›, fun p => A (e.symm p), fun p => hsq _, fun p q hpq => ?_⟩
    simpa using hanti _ _ (e.symm.injective.ne hpq)
  | h_empty => exact ⟨K, _, _, inferInstance, inferInstance, nofun, nofun, nofun⟩
  | @h_option κ _ ih =>
    obtain ⟨V, _, _, _, _, A, hsq, hanti⟩ := ih (fun p q => ε (some p) (some q)) fun _ _ => hε _ _
    replace hsq (p : κ) (v : V) : A p (A p v) = 0 := LinearMap.congr_fun (hsq p) v
    replace hanti (p q : κ) (h : p ≠ q) (v : V) :
        A p (A q v) + A q (A p v) = ε (some p) (some q) • v := LinearMap.congr_fun (hanti p q h) v
    -- The new operator is `(v, w) ↦ (0, v)`; the old ones become `(A v + ε w, -A w)`.
    refine ⟨V × V, _, _, inferInstance, inferInstance, fun p => p.elim
      (LinearMap.inr K V V ∘ₗ LinearMap.fst K V V) fun p =>
        (A p ∘ₗ LinearMap.fst K V V + ε none (some p) • LinearMap.snd K V V).prod
          (-(A p ∘ₗ LinearMap.snd K V V)), ?_, ?_⟩
    · rintro (_ | p) <;> refine LinearMap.ext fun ⟨v, w⟩ => ?_
      · simp
      · simp [hsq]
    · rintro (_ | p) (_ | q) hpq <;> refine LinearMap.ext fun ⟨v, w⟩ => ?_
      · exact absurd rfl hpq
      · simp
      · simp [hε (some p) none]
      · have h (x : V) := hanti p q (by simpa using hpq) x
        ext
        · simp [← h]
          abel
        · simp [← h]

/-- If `T * T = 0` and `T * S + S * T = 1` for some `S`, then the dimension of the kernel of `T` is
half of the dimension of the space. -/
theorem two_mul_finrank_ker_of_anticommutator_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {T S : End K V} (hT : T * T = 0)
    (hTS : T * S + S * T = 1) : 2 * finrank K (LinearMap.ker T) = finrank K V := by
  have h : LinearMap.range T = LinearMap.ker T := by
    ext v
    refine ⟨?_, fun hv => ⟨S v, ?_⟩⟩
    · rintro ⟨w, rfl⟩
      exact LinearMap.congr_fun hT w
    · simpa [LinearMap.mem_ker.1 hv] using LinearMap.congr_fun hTS v
  have := T.finrank_range_add_finrank_ker
  rw [h] at this
  omega

/-- For every finite index type there are two families of operators `A`, `B` on a nonzero
finite-dimensional space such that `A i - A j`, `B i - B j` for `i ≠ j` and `A i - B i` are
injective, and the kernel of `A i - B j` is half of the space for `i ≠ j`. -/
theorem exists_ker_sub_eq_bot_and_finrank_ker_sub (K : Type u) [Field K] (ι : Type*) [Finite ι] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : Nontrivial V) (A B : ι → End K V),
      (∀ i j, i ≠ j → LinearMap.ker (A i - A j) = ⊥) ∧
      (∀ i j, i ≠ j → LinearMap.ker (B i - B j) = ⊥) ∧
      (∀ i, LinearMap.ker (A i - B i) = ⊥) ∧
      ∀ i j, i ≠ j → 2 * finrank K (LinearMap.ker (A i - B j)) = finrank K V := by
  classical
  -- The symbols are the `A i`, the `B i` and one more, which anticommutes with every `B i` and has
  -- anticommutator `1` with every `A i`.
  let ε : Option (ι ⊕ ι) → Option (ι ⊕ ι) → K
    | some (.inl _), some (.inl _) | some (.inr _), some (.inr _) => 1
    | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) => if i = j then 1 else 0
    | none, some (.inl _) | some (.inl _), none => 1
    | none, some (.inr _) | some (.inr _), none | none, none => 0
  obtain ⟨V, _, _, _, _, A, hsq, hanti⟩ :=
    exists_sq_eq_zero_anticommutator_eq K ε (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
  have hsub {p q} (hpq : p ≠ q) : (A p - A q) * (A p - A q) = -(ε p q • 1) := by
    rw [← hanti p q hpq, sub_mul, mul_sub, mul_sub, hsq, hsq]
    abel
  have hker {p q} (hpq : p ≠ q) (h : ε p q = 1) : LinearMap.ker (A p - A q) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hv' : ((A p - A q) * (A p - A q)) v = 0 := by rw [mul_apply_eq_comp, hv, map_zero]
    rw [hsub hpq, h, one_smul] at hv'
    exact neg_eq_zero.1 hv'
  refine ⟨V, _, _, ‹_›, ‹_›, fun i => A (some (.inl i)), fun i => A (some (.inr i)),
    fun i j hij => hker (by simpa) rfl, fun i j hij => hker (by simpa) rfl,
    fun i => hker (by simp) (ite_eq_left rfl), fun i j hij => ?_⟩
  refine two_mul_finrank_ker_of_anticommutator_eq_one (S := A none) ?_ ?_
  · rw [hsub (by simp), show ε (some (.inl i)) (some (.inr j)) = 0 from ite_eq_right hij, zero_smul,
      neg_zero]
  · have h₁ : _ = (1 : K) • (1 : End K V) := hanti (some (.inl i)) none (by simp)
    have h₂ : _ = (0 : K) • (1 : End K V) := hanti (some (.inr j)) none (by simp)
    rw [sub_mul, mul_sub, sub_add_sub_comm, h₁, h₂, one_smul, zero_smul, sub_zero]

end PosetLaws.Tools
