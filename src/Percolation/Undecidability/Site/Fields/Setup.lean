/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.GuardFamily
public import PosetLaws.Laws.Reading
public import Percolation.Law.Transform
public import Percolation.Undecidability.Site.Defs
public import Percolation.Undecidability.Site.Ports

/-!
# Readings of the register of 156 ports on a Bernoulli cube

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A law in the closure of the laws of increasing readings is approximated by the law of an increasing
reading `f` of independent bits of full support. `Setup` is such a reading together with the
conditions `IsRegisterLaw` at the precision `2 t ^ precision`. On a setup `σ`:

* `σ.ev E` is the indicator of the partition event `E`, read on the inputs; it is increasing for an
  increasing event (`monotone_ev`);
* `σ.guards A` is the product of the guards of the ports in `A`; the indicator of the exact pattern
  `A` is this product times the product of `1 - G y` over the other ports (`ev_activePattern`).
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Tools (allOn onOff)
open PosetLaws.Laws (readingLaw sum_readingLaw_mul)
open scoped Percolation.Partitions

namespace Percolation.SiteRegister

/-- An increasing reading of a full-support product that satisfies the conditions. -/
structure Setup where
  /-- The reciprocal of the number of names. -/
  s : ℝ
  /-- The probability of a guard. -/
  t : ℝ
  /-- The number of inputs. -/
  n : ℕ
  /-- The success probabilities of the inputs. -/
  p : Fin n → ℝ
  /-- The reading. -/
  f : (Fin n → Bool) → Setoid RegTerminal
  s_pos : 0 < s
  s_le : s ≤ 1
  t_pos : 0 < t
  fullSupport : FullSupport p
  monotone : Monotone f
  near : IsRegisterLaw (readingLaw p f) s t (2 * t ^ precision) (2 * √t)

namespace Setup

variable (σ : Setup)

open scoped Classical in
/-- The indicator of a partition event, read on the inputs. -/
noncomputable def ev (E : Set (Setoid RegTerminal)) (ω : Fin σ.n → Bool) : ℝ :=
  if σ.f ω ∈ E then 1 else 0

/-- The product of the guards of the ports in `A`. -/
noncomputable def guards (A : Finset Port) : (Fin σ.n → Bool) → ℝ :=
  allOn (fun x => σ.ev (guard x)) A

/-! ### Indicators of events -/

variable {σ} {E E' : Set (Setoid RegTerminal)} {ω : Fin σ.n → Bool}

/-- The success probabilities of the inputs lie in `[0, 1]`. -/
theorem isBias : IsBias σ.p := σ.fullSupport.isBias

variable (σ) in
/-- The powers of the parameter `s` lie in `[0, 1]`. -/
theorem s_pow_mem_Icc (n : ℕ) : σ.s ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg σ.s_pos.le n, pow_le_one₀ σ.s_pos.le σ.s_le⟩

/-- The indicator is one on the event. -/
@[simp]
theorem ev_of_mem (h : σ.f ω ∈ E) : σ.ev E ω = 1 := by
  simp [ev, h]

/-- The indicator is zero off the event. -/
@[simp]
theorem ev_of_notMem (h : σ.f ω ∉ E) : σ.ev E ω = 0 := by
  simp [ev, h]

variable (σ E E' ω)

/-- An indicator is zero or one. -/
theorem ev_eq_zero_or_one : σ.ev E ω = 0 ∨ σ.ev E ω = 1 := by
  by_cases h : σ.f ω ∈ E <;> simp [h]

/-- An indicator has values in `[0, 1]`. -/
theorem ev_mem_Icc : σ.ev E ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : σ.f ω ∈ E <;> simp [h]

/-- An indicator is nonnegative. -/
theorem ev_nonneg : 0 ≤ σ.ev E ω := (σ.ev_mem_Icc E ω).1

/-- An indicator is at most one. -/
theorem ev_le_one : σ.ev E ω ≤ 1 := (σ.ev_mem_Icc E ω).2

/-- An indicator is idempotent. -/
theorem ev_mul_self : σ.ev E ω * σ.ev E ω = σ.ev E ω := by
  rcases σ.ev_eq_zero_or_one E ω with h | h <;> simp [h]

/-- The indicator of an intersection. -/
theorem ev_inter : σ.ev (E ∩ E') ω = σ.ev E ω * σ.ev E' ω := by
  by_cases h : σ.f ω ∈ E <;> by_cases h' : σ.f ω ∈ E' <;> simp [h, h']

/-- The indicator of a union. -/
theorem ev_union : σ.ev (E ∪ E') ω = 1 - (1 - σ.ev E ω) * (1 - σ.ev E' ω) := by
  by_cases h : σ.f ω ∈ E <;> by_cases h' : σ.f ω ∈ E' <;> simp [h, h']

/-- The indicator of a complement. -/
theorem ev_compl : σ.ev Eᶜ ω = 1 - σ.ev E ω := by
  by_cases h : σ.f ω ∈ E <;> simp [h]

variable {E E'}

/-- The indicator of a larger event is larger. -/
theorem ev_mono (h : E ⊆ E') : σ.ev E ω ≤ σ.ev E' ω := by
  by_cases hω : σ.f ω ∈ E
  · simp [hω, h hω]
  · simpa [hω] using σ.ev_nonneg E' ω

/-- The indicator of an increasing event is increasing in the inputs. -/
theorem monotone_ev (hE : IsUpperSet E) : Monotone (σ.ev E) := by
  intro ω ω' h
  by_cases hω : σ.f ω ∈ E
  · simp [hω, hE (σ.monotone h) hω]
  · simpa [hω] using σ.ev_nonneg E ω'

/-- The indicator of a guard is increasing in the inputs. -/
theorem monotone_ev_guard (x : Port) : Monotone (σ.ev (guard x)) :=
  σ.monotone_ev (isUpperSet_guard x)

variable (E)

/-- The mean of the indicator of an event is its probability under the law of the reading. -/
theorem bernExp_ev : bernExp σ.p (σ.ev E) = lawProb (readingLaw σ.p σ.f) E := by
  rw [lawProb_eq_sum_mul, sum_readingLaw_mul]
  refine bernExp_congr _ fun ω => ?_
  by_cases h : σ.f ω ∈ E <;> simp [h]

/-- The mean of an indicator lies in `[0, 1]`. -/
theorem bernExp_ev_mem_Icc : bernExp σ.p (σ.ev E) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernExp_nonneg σ.isBias (σ.ev_nonneg E),
    (bernExp_mono σ.isBias (σ.ev_le_one E)).trans_eq (bernExp_const _ 1)⟩

/-! ### Products of guards -/

variable {E} (A B : Finset Port)

/-- A product of guards has values in `[0, 1]`. -/
theorem guards_mem_Icc : σ.guards A ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => σ.ev_nonneg _ ω,
    prod_le_one₀ (fun _ _ => σ.ev_nonneg _ ω) fun _ _ => σ.ev_le_one _ ω⟩

/-- A product of guards is nonnegative. -/
theorem guards_nonneg : 0 ≤ σ.guards A ω := (σ.guards_mem_Icc ω A).1

/-- A product of guards is at most one. -/
theorem guards_le_one : σ.guards A ω ≤ 1 := (σ.guards_mem_Icc ω A).2

/-- A product of guards is an increasing function of the inputs. -/
theorem monotone_guards : Monotone (σ.guards A) := fun _ _ h =>
  prod_le_prod₀ (fun _ _ => σ.ev_nonneg _ _) fun x _ => σ.monotone_ev_guard x h

/-- A product of guards is idempotent. -/
theorem guards_mul_self : σ.guards A ω * σ.guards A ω = σ.guards A ω := by
  simp only [guards, allOn, ← prod_mul_distrib, ev_mul_self]

variable {A B}

/-- The product of the guards of a larger set is smaller. -/
theorem guards_anti (h : A ⊆ B) : σ.guards B ω ≤ σ.guards A ω :=
  prod_le_prod_of_subset_of_le_one₀ h (fun _ _ => σ.ev_nonneg _ ω) fun _ _ _ => σ.ev_le_one _ ω

/-- The product of the guards of `A` lies below each of them. -/
theorem guards_le_ev {x : Port} (hx : x ∈ A) : σ.guards A ω ≤ σ.ev (guard x) ω := by
  simpa [guards, allOn] using σ.guards_anti ω (singleton_subset_iff.2 hx)

variable (A)

/-- The indicator of the exact pattern `A`: the guards of `A` are on and the others are off. -/
theorem ev_activePattern :
    σ.ev (activePattern A) ω = onOff (fun x => σ.ev (guard x)) A Aᶜ ω := by
  rw [onOff, allOn]
  by_cases h : σ.f ω ∈ activePattern A
  · rw [ev_of_mem h, prod_eq_one fun x hx => ev_of_mem ((h x).2 hx), prod_eq_one fun x hx => by
      rw [ev_of_notMem fun hg => mem_compl.1 hx ((h x).1 hg), sub_zero], one_mul]
  · rw [ev_of_notMem h]
    obtain ⟨x, hx⟩ : ∃ x, ¬(σ.f ω ∈ guard x ↔ x ∈ A) := not_forall.1 h
    by_cases hA : x ∈ A
    · rw [prod_eq_zero hA (ev_of_notMem fun hg => hx (iff_of_true hg hA)), zero_mul]
    · have hg : σ.f ω ∈ guard x := by_contra fun hg => hx (iff_of_false hg hA)
      rw [prod_eq_zero (mem_compl.2 hA) (by rw [ev_of_mem hg, sub_self]), mul_zero]

/-- The exact pattern of all ports is the event that all guards are on. -/
theorem ev_activePattern_univ : σ.ev (activePattern univ) = σ.guards univ := by
  funext ω
  simp [ev_activePattern, onOff, guards]

end Setup

end Percolation.SiteRegister
