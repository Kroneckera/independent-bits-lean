/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.OpenWeight
public import Percolation.Law.Separation
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Port triples and guard patterns

See `GUIDE.md` §10. An observation records which marks reach their sockets, and the partition
jointly induced on marks and exterior terminals. The guard law is parametrized by individual
success probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

/-! ### Port triples and observations -/

/-- A family of `m` port triples `(B_i, A_i, C_i)` (mark, socket, witness) in a terminal type `T`,
all `3 m` terminals distinct, together with a finite set `L` of terminals disjoint from the marks.
-/
structure PortTriple (m : ℕ) (T : Type*) where
  /-- The mark of port `i`. -/
  B : Fin m → T
  /-- The socket of port `i`. -/
  A : Fin m → T
  /-- The witness of port `i`. -/
  C : Fin m → T
  /-- Exterior terminals (may include sockets and witnesses, but no marks). -/
  L : Finset T
  /-- Marks are distinct across ports. -/
  injective_B : B.Injective
  /-- Sockets are distinct across ports. -/
  injective_A : A.Injective
  /-- Witnesses are distinct across ports. -/
  injective_C : C.Injective
  /-- Marks and sockets are disjoint. -/
  disjoint_BA : ∀ i j, B i ≠ A j
  /-- Marks and witnesses are disjoint. -/
  disjoint_BC : ∀ i j, B i ≠ C j
  /-- Sockets and witnesses are disjoint. -/
  disjoint_AC : ∀ i j, A i ≠ C j
  /-- No mark lies in `L`. -/
  notMem_L_B : ∀ i, B i ∉ L

/-- The observation vector: guards `Fin m → Bool` and connectivity partition on `L ⊕ Fin m`.
Equipped with the coordinatewise partial order. -/
abbrev PortObs (m : ℕ) (L : Type*) : Type _ :=
  (Fin m → Bool) × Setoid (L ⊕ Fin m)

/-- The observation vector read from a configuration `ω` of a hyperedge network `G`. -/
noncomputable def PortTriple.obs {m : ℕ} {T V E : Type*} (pt : PortTriple m T) (G : Network V E)
    (t : T → V) (ω : E → Bool) : PortObs m pt.L :=
  letI := Classical.dec
  (fun i => decide (G.conn ω (t (pt.B i)) (t (pt.A i))),
    (G.conn ω).comap (Sum.elim (fun l : pt.L => t l.val) (fun i => t (pt.B i))))

/-- The observation vector is monotone in the hyperedge configuration `ω`. -/
theorem PortTriple.obs_mono {m : ℕ} {T V E : Type*} (pt : PortTriple m T) (G : Network V E)
    (t : T → V) : Monotone (pt.obs G t) := by
  classical
  intro ω ω' hω
  refine ⟨fun i => ?_, fun x y hxy => G.conn_mono hω hxy⟩
  dsimp [PortTriple.obs]
  by_cases h : G.conn ω (t (pt.B i)) (t (pt.A i))
  · simp [h, G.conn_mono hω h]
  · simp [h]

/-- The finite probability law of `pt.obs G t` under biases `p`. -/
noncomputable def PortTriple.obsLaw {m : ℕ} {T V E : Type*} [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (t : T → V) (p : E → ℝ) (y : PortObs m pt.L) : ℝ :=
  bernProb p {ω | pt.obs G t ω = y}

/-- The observation law is nonnegative. -/
theorem PortTriple.obsLaw_nonneg {m : ℕ} {T V E : Type*} [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (y : PortObs m pt.L) : 0 ≤ pt.obsLaw G t p y :=
  bernProb_nonneg hp _

/-- The observation law sums to `1`. -/
theorem PortTriple.sum_obsLaw {m : ℕ} {T V E : Type*} [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (t : T → V) (p : E → ℝ) :
    ∑ y, pt.obsLaw G t p y = 1 :=
  sum_bernProb_eq_one p (pt.obs G t)

/-- Expectation under `pt.obsLaw` equals `bernExp` of the pulled-back function. -/
theorem PortTriple.sum_obsLaw_mul {m : ℕ} {T V E : Type*} [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (t : T → V) (p : E → ℝ)
    (f : PortObs m pt.L → ℝ) :
    ∑ y, pt.obsLaw G t p y * f y = bernExp p fun ω => f (pt.obs G t ω) := by
  classical
  have h := sum_bernExp_ite_mul p (pt.obs G t) (fun _ => 1) f
  simp only [one_mul, bernExp_ite_one] at h
  exact h

/-! ### Contact experiments -/

/-- The probability of exact guard pattern `S : Finset (Fin m)` under independent guard rates `t`.
-/
def patternProb {m : ℕ} (t : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i)

/-- `patternProb` is nonnegative for `IsBias t`. -/
theorem patternProb_nonneg {m : ℕ} {t : Fin m → ℝ} (ht : IsBias t) (S : Finset (Fin m)) :
    0 ≤ patternProb t S :=
  mul_nonneg (prod_nonneg fun i _ => (ht i).1) (prod_nonneg fun i _ => sub_nonneg.2 (ht i).2)

/-- `patternProb` is positive when all `i ∈ S` have `t i > 0` and all `i ∉ S` have `t i < 1`. -/
theorem patternProb_pos {m : ℕ} {t : Fin m → ℝ} {S : Finset (Fin m)}
    (h1 : ∀ i ∈ S, 0 < t i) (h2 : ∀ i ∉ S, t i < 1) : 0 < patternProb t S :=
  mul_pos (prod_pos fun i hi => h1 i hi)
    (prod_pos fun i hi => sub_pos.2 (h2 i (mem_compl.1 hi)))

/-- Probability of a prescribed set of active ports under independent guards. -/
theorem patternProb_def {m : ℕ} (t : Fin m → ℝ) (S : Finset (Fin m)) :
    patternProb t S = (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i) := rfl

/-- The all-off probability is the product of the failure probabilities. -/
@[simp] theorem patternProb_empty {m : ℕ} (t : Fin m → ℝ) :
    patternProb t ∅ = ∏ i, (1 - t i) := by simp [patternProb_def]

/-- The all-on probability is the product of the success probabilities. -/
@[simp] theorem patternProb_univ {m : ℕ} (t : Fin m → ℝ) :
    patternProb t univ = ∏ i, t i := by simp [patternProb_def]

end Percolation
