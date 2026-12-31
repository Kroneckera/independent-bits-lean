/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import PosetLaws.Laws.Covariance

/-!
# What can be proved by revealing one bit

For two laws on a poset write `ν ⪯ ν'` (`StochLE`) if there are random points `X ≤ X'`, defined
together, with these laws. Revealing one bit shows the law of an increasing map of independent
bits as an *ordered mixture* `(1 - p) ν + p ν'` of two such laws with `ν ⪯ ν'`. So a property
that holds for the point masses and survives ordered mixtures (`IsMixtureClosed`) holds for all
image laws (`IsMixtureClosed.finiteImageLaws_subset`).

On the star `Mₖ` this principle proves exactly the consequences of Gladkov's inequality
(`Mk/Mixtures`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

/-! ### Coupled laws -/

section Coupling

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]

/-- `ν` lies below `ν'`: there is a joint law on the pairs `x ≤ x'` with the marginals `ν`
and `ν'`. -/
def StochLE (ν ν' : P → ℝ) : Prop :=
  ∃ μ : P × P → ℝ, (∀ z, 0 ≤ μ z) ∧ (∀ x y, ¬x ≤ y → μ (x, y) = 0) ∧
    pushMass Prod.fst μ = ν ∧ pushMass Prod.snd μ = ν'

/-- Couplings add up. -/
theorem StochLE.add {ν₁ ν₁' ν₂ ν₂' : P → ℝ} (h₁ : StochLE ν₁ ν₁') (h₂ : StochLE ν₂ ν₂') :
    StochLE (fun v => ν₁ v + ν₂ v) fun v => ν₁' v + ν₂' v := by
  obtain ⟨μ₁, h1, h2, rfl, rfl⟩ := h₁
  obtain ⟨μ₂, h3, h4, rfl, rfl⟩ := h₂
  exact ⟨fun z => μ₁ z + μ₂ z, fun z => add_nonneg (h1 z) (h3 z), fun x y h =>
    (congrArg₂ (· + ·) (h2 x y h) (h4 x y h)).trans (add_zero 0),
    pushMass_add _ _ _, pushMass_add _ _ _⟩

/-- A mass may move upward along an increasing function. -/
theorem stochLE_pushMass {Q : Type*} [Fintype Q] {m : Q → ℝ} (hm : ∀ z, 0 ≤ m z) {f g : Q → P}
    (hfg : ∀ z, f z ≤ g z) : StochLE (pushMass f m) (pushMass g m) := by
  refine ⟨pushMass (fun z => (f z, g z)) m, fun z => sum_nonneg fun a _ => hm a, fun x y hxy => ?_,
    pushMass_pushMass _ _ _, pushMass_pushMass _ _ _⟩
  refine sum_eq_zero fun a ha => absurd ?_ hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 ha).2
  exact hfg a

/-- Every nonnegative vector lies below itself. -/
theorem StochLE.refl {ν : P → ℝ} (hν : ∀ v, 0 ≤ ν v) : StochLE ν ν := by
  simpa only [pushMass_id] using stochLE_pushMass hν (f := id) (g := id) fun _ => le_rfl

/-- A mass at a point may move to a higher point. -/
theorem stochLE_single {x y : P} (hxy : x ≤ y) {a : ℝ} (ha : 0 ≤ a) :
    StochLE (Pi.single x a) (Pi.single y a) := by
  have h := stochLE_pushMass (Q := Unit) (m := fun _ => a) (fun _ => ha) (f := fun _ => x)
    (g := fun _ => y) fun _ => hxy
  rwa [pushMass_const, pushMass_const, Fintype.sum_unique] at h

/-- The point mass at a least point lies below every law. -/
theorem single_stochLE {b : P} (hb : ∀ v, b ≤ v) {ν : P → ℝ} (hν : ν ∈ simplex P) :
    StochLE (Pi.single b 1) ν := by
  have h := stochLE_pushMass hν.1 (f := fun _ => b) (g := id) hb
  rwa [pushMass_const, pushMass_id, hν.2] at h

/-- The point mass at a greatest point lies above every law. -/
theorem stochLE_top_single {w : P} (hw : ∀ v, v ≤ w) {ν : P → ℝ} (hν : ν ∈ simplex P) :
    StochLE ν (Pi.single w 1) := by
  have h := stochLE_pushMass hν.1 (f := id) (g := fun _ => w) hw
  rwa [pushMass_const, pushMass_id, hν.2] at h

/-- A set of vectors that contains the point masses and all ordered mixtures of its members. -/
def IsMixtureClosed (C : Set (P → ℝ)) : Prop :=
  (∀ v, Pi.single v 1 ∈ C) ∧ ∀ ν ∈ C, ∀ ν' ∈ C, StochLE ν ν' → ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (fun v => (1 - p) * ν v + p * ν' v) ∈ C

/-- **Revealing one bit at a time**: a set that contains the point masses and all ordered mixtures
of its members contains all laws of increasing maps of independent bits. -/
theorem IsMixtureClosed.finiteImageLaws_subset [MeasurableSpace P] {C : Set (P → ℝ)}
    (hC : IsMixtureClosed C) : finiteImageLaws P ⊆ C := by
  intro ν hν
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  -- the laws after the first `m` bits have been revealed
  have key : ∀ d m : ℕ, m + d = n → ∀ x : Fin n → Bool,
      readingLaw p (fun y => f fun i => if (i : ℕ) < m then x i else y i) ∈ C := by
    intro d
    induction d with
    | zero =>
      intro m hm x
      have hx : ∀ y : Fin n → Bool, (fun i : Fin n => if (i : ℕ) < m then x i else y i) = x :=
        fun y => funext fun i => ite_eq_left (by omega)
      have h : readingLaw p (fun _ => f x) = Pi.single (f x) 1 := funext fun v => by
        rw [readingLaw, bernExp_const, Pi.single_apply]
        simp only [eq_comm]
      simp only [hx, h]
      exact hC.1 _
    | succ d ih =>
      intro m hm x
      have hmn : m < n := by omega
      set F : (Fin n → Bool) → P := fun y => f fun i => if (i : ℕ) < m then x i else y i with hF
      have hFm : Monotone F := fun y z hyz => hf fun i => by
        dsimp only
        split_ifs
        exacts [le_rfl, hyz i]
      -- the bit `m` is set to `b`
      have hu : ∀ b, (fun y => F (update y ⟨m, hmn⟩ b)) = fun y => f fun i =>
          if (i : ℕ) < m + 1 then update x ⟨m, hmn⟩ b i else y i := fun b => by
        funext y
        simp only [hF]
        congr 1
        funext i
        rcases lt_trichotomy (i : ℕ) m with h | h | h
        · have hne : i ≠ ⟨m, hmn⟩ := fun h' => h.ne (Fin.ext_iff.1 h')
          simp [h, Nat.lt_succ_of_lt h, hne]
        · obtain rfl : i = ⟨m, hmn⟩ := Fin.ext h
          simp
        · have hne : i ≠ ⟨m, hmn⟩ := fun h' => h.ne' (Fin.ext_iff.1 h')
          simp [h.not_gt, not_le.2 h, hne]
      have h0 := ih (m + 1) (by omega) (update x ⟨m, hmn⟩ false)
      have h1 := ih (m + 1) (by omega) (update x ⟨m, hmn⟩ true)
      rw [← hu] at h0 h1
      have hle : StochLE (readingLaw p fun y => F (update y ⟨m, hmn⟩ false))
          (readingLaw p fun y => F (update y ⟨m, hmn⟩ true)) := by
        rw [readingLaw_eq_pushMass, readingLaw_eq_pushMass]
        exact stochLE_pushMass (bernWeight_nonneg hp.isBias) fun y =>
          hFm (update_mono (Bool.false_le true))
      have hmix := hC.2 _ h0 _ h1 hle (p ⟨m, hmn⟩) ⟨(hp _).1.le, (hp _).2.le⟩
      convert hmix using 1
      funext v
      rw [readingLaw, bernExp_split p _ ⟨m, hmn⟩, add_comm]
      rfl
  have h := key n 0 (Nat.zero_add n) fun _ => false
  simpa only [Nat.not_lt_zero, ite_false] using h

end Coupling

end PosetLaws.Laws
