/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.SquareLaw
public import Percolation.Law.JoinTrace
public import Percolation.Law.TransformClasses

/-!
# Private paths and their observable tests

Each prescribed pair of kept labels receives two new labels and three independent bonds.
A single path is a square with its closing bond omitted. The tests use the four-label trace
and comparisons with the other kept labels. See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {K P : Type*} (endB endW : P → K)

/-- The four consecutive labels of a path, from its first endpoint to its last. -/
def quadEmb (a : P) : Fin 4 → K ⊕ (P × Fin 2) :=
  ![.inl (endB a), .inr (a, 0), .inr (a, 1), .inl (endW a)]

/-- The first endpoint is kept. -/
@[simp] theorem quadEmb_zero (a : P) : quadEmb endB endW a 0 = .inl (endB a) := rfl

/-- The first private label. -/
@[simp] theorem quadEmb_one (a : P) : quadEmb endB endW a 1 = .inr (a, 0) := rfl

/-- The second private label. -/
@[simp] theorem quadEmb_two (a : P) : quadEmb endB endW a 2 = .inr (a, 1) := rfl

/-- The last endpoint is kept. -/
@[simp] theorem quadEmb_three (a : P) : quadEmb endB endW a 3 = .inl (endW a) := rfl

/-- Distinct endpoints make the four-label map an embedding. -/
theorem quadEmb_injective {endB endW : P → K} {a : P} (h : endB a ≠ endW a) :
    Function.Injective (quadEmb endB endW a) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | simp [quadEmb, h, Ne.symm h] at hij

/-- A kept label on the path must be one of its endpoints. -/
theorem inl_mem_range_quadEmb {a : P} {i : K} :
    Sum.inl i ∈ Set.range (quadEmb endB endW a) ↔ i = endB a ∨ i = endW a := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp [quadEmb] at hj
    · exact .inl hj.symm
    · exact .inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩

section Network

variable [DecidableEq K] [DecidableEq P]

/-- The network of all private paths. Its edge indices record the path and the step. -/
def privatePathsNet : Network (K ⊕ (P × Fin 2)) (P × Fin 3) :=
  Network.ofBonds fun e => s(quadEmb endB endW e.1 e.2.castSucc, quadEmb endB endW e.1 e.2.succ)

/-- Each step is a bond. -/
theorem isBond_privatePathsNet : (privatePathsNet endB endW).IsBond := by
  exact Network.isBond_ofBonds _

/-- Incidence at the three steps of a private path. -/
theorem mem_privatePathsNet (e : P × Fin 3) (z : K ⊕ (P × Fin 2)) :
    z ∈ (privatePathsNet endB endW).members e ↔
      match e.2 with
      | 0 => z = Sum.inl (endB e.1) ∨ z = Sum.inr (e.1, 0)
      | 1 => z = Sum.inr (e.1, 0) ∨ z = Sum.inr (e.1, 1)
      | 2 => z = Sum.inr (e.1, 1) ∨ z = Sum.inl (endW e.1) := by
  rw [privatePathsNet, Network.mem_ofBonds, Sym2.mem_iff]
  rcases e with ⟨a, j⟩
  fin_cases j <;> rfl

/-- A private vertex can occur only in its own path. -/
theorem eq_of_inr_mem_privatePathsNet {a : P} {s : Fin 2} {e : P × Fin 3}
    (h : Sum.inr (a, s) ∈ (privatePathsNet endB endW).members e) : e.1 = a := by
  rcases e with ⟨b, j⟩
  fin_cases j <;> simp [mem_privatePathsNet] at h <;> grind

/-- A kept vertex on a step is an endpoint of the path. -/
theorem eq_or_eq_of_inl_mem_privatePathsNet {i : K} {e : P × Fin 3}
    (h : Sum.inl i ∈ (privatePathsNet endB endW).members e) : i = endB e.1 ∨ i = endW e.1 := by
  rcases e with ⟨b, j⟩
  fin_cases j <;> simp [mem_privatePathsNet] at h <;> simp [h]

end Network

section Collapsed

variable [DecidableEq K]

/-- One effective bond for every path. -/
def collapsedPathsNet : Network K P :=
  Network.ofBonds fun a => s(endB a, endW a)

/-- The collapsed network is a bond network, including for repeated endpoint pairs. -/
theorem isBond_collapsedPathsNet : (collapsedPathsNet endB endW).IsBond := by
  exact Network.isBond_ofBonds _

/-- Incidence in the collapsed network. -/
@[simp] theorem mem_collapsedPathsNet (a : P) (z : K) :
    z ∈ (collapsedPathsNet endB endW).members a ↔ z = endB a ∨ z = endW a := by
  rw [collapsedPathsNet, Network.mem_ofBonds, Sym2.mem_iff]

end Collapsed

/-- Three consecutive bonds in the four-label coordinate system. -/
noncomputable def chainLaw (q : Fin 3 → ℝ) : Setoid (Fin 4) → ℝ :=
  lawJoin (hyperedgeLaw {0, 1} (q 0))
    (lawJoin (hyperedgeLaw {1, 2} (q 1)) (hyperedgeLaw {2, 3} (q 2)))

/-- The law of one path with all other labels isolated. -/
noncomputable def singlePathLaw (a : P) (q : Fin 3 → ℝ) : Setoid (K ⊕ (P × Fin 2)) → ℝ :=
  lawMap (quadEmb endB endW a) (chainLaw q)

/-- One path is the image of the chain on four labels. -/
theorem singlePathLaw_eq_lawMap (a : P) (q : Fin 3 → ℝ) :
    singlePathLaw endB endW a q = lawMap (quadEmb endB endW a) (chainLaw q) := rfl

/-- The three independent bonds of a single path on the full label set. -/
theorem singlePathLaw_def [Finite K] [Finite P] [DecidableEq K] [DecidableEq P] (a : P)
    (q : Fin 3 → ℝ) : singlePathLaw endB endW a q =
      lawJoin (hyperedgeLaw {.inl (endB a), .inr (a, 0)} (q 0))
        (lawJoin (hyperedgeLaw {.inr (a, 0), .inr (a, 1)} (q 1))
          (hyperedgeLaw {.inr (a, 1), .inl (endW a)} (q 2))) := by
  simp only [singlePathLaw, chainLaw, lawMap_lawJoin, lawMap_hyperedgeLaw, image_insert,
    image_singleton, quadEmb_zero, quadEmb_one, quadEmb_two, quadEmb_three]

section Family

variable [DecidableEq K] [Fintype P] [DecidableEq P]

/-- The terminal law of the path network alone. -/
noncomputable def privatePathsLaw (r : P → Fin 3 → ℝ) : Setoid (K ⊕ (P × Fin 2)) → ℝ :=
  (privatePathsNet endB endW).termLaw id (Function.uncurry r)

/-- Evaluation as a network law with one bias per path and step. -/
theorem privatePathsLaw_def (r : P → Fin 3 → ℝ) : privatePathsLaw endB endW r =
    (privatePathsNet endB endW).termLaw id (fun e => r e.1 e.2) := rfl

variable [Finite K]

/-- Add independent private paths to a law on the kept labels. -/
noncomputable def addPrivatePaths (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) :
    Setoid (K ⊕ (P × Fin 2)) → ℝ := lawJoin (lawMap Sum.inl μ) (privatePathsLaw endB endW r)

/-- Adding paths is the independent join with the old law extended by isolated labels. -/
theorem addPrivatePaths_def (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) :
    addPrivatePaths endB endW r μ = lawJoin (lawMap Sum.inl μ) (privatePathsLaw endB endW r) := rfl

/-- Adding private paths preserves bond realizability. -/
theorem addPrivatePaths_mem_bondLaws {r : P → Fin 3 → ℝ} (hr : ∀ a, IsBias (r a))
    {μ : Setoid K → ℝ} (hμ : μ ∈ bondLaws K) :
    addPrivatePaths endB endW r μ ∈ bondLaws (K ⊕ (P × Fin 2)) :=
  lawJoin_mem_bondLaws (lawMap_mem_bondLaws _ hμ)
    ((privatePathsNet endB endW).termLaw_mem_bondLaws (isBond_privatePathsNet _ _) id
      (fun e => hr e.1 e.2))

/-- Law on the kept labels with all paths except `a` collapsed to single bonds. -/
noncomputable def pathRestLaw (a : P) (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) : Setoid K → ℝ :=
  lawJoin μ (((collapsedPathsNet endB endW).comp (Subtype.val : {b : P // b ≠ a} → P)).termLaw
    id fun b => r b.val 0 * r b.val 1 * r b.val 2)

/-- Four biases seen in the trace at `a`, including the residual endpoint connection. -/
noncomputable def pathSquareBias (a : P) (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) : Fin 4 → ℝ :=
  ![r a 0, r a 1, r a 2, connProb (pathRestLaw endB endW a r μ) (endB a) (endW a)]

/-- The first three biases belong to the selected path. -/
@[simp] theorem pathSquareBias_castSucc (a : P) (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ)
    (j : Fin 3) : pathSquareBias endB endW a r μ j.castSucc = r a j := by fin_cases j <;> rfl

/-- The last bias is the connection probability with this path removed. -/
@[simp] theorem pathSquareBias_three (a : P) (r : P → Fin 3 → ℝ) (μ : Setoid K → ℝ) :
    pathSquareBias endB endW a r μ 3 =
      connProb (pathRestLaw endB endW a r μ) (endB a) (endW a) := rfl

end Family

variable [Finite K] [DecidableEq K] [Fintype P] [DecidableEq P]

/-- The tests on the path `a`: six readings near the square with the biases `r`, no mass on the two
diagonal blocks, and the three strict comparisons with every other kept label. -/
structure PassesPathTests (endB endW : P → K) (μ : Setoid (K ⊕ (P × Fin 2)) → ℝ) (a : P)
    (r : Fin 4 → ℝ) (ε : ℝ) : Prop where
  /-- Pair readings agree within the prescribed tolerance. -/
  close : ∀ i j : Fin 4,
    |connProb (lawComap (quadEmb endB endW a) μ) i j - connProb (bondSquareLaw r) i j| ≤ ε
  /-- The first diagonal is never an isolated block. -/
  diag₀₂ : twoAnchorDiagBlock (lawComap (quadEmb endB endW a) μ) 1 3 0 2 = 0
  /-- The second diagonal is never an isolated block. -/
  diag₁₃ : twoAnchorDiagBlock (lawComap (quadEmb endB endW a) μ) 2 0 1 3 = 0
  /-- Other kept labels pass the three strict side comparisons. -/
  side : ∀ i : K, i ≠ endB a → i ≠ endW a →
    let b := Sum.inl (endB a); let u := Sum.inr (a, 0)
    let v := Sum.inr (a, 1); let w := Sum.inl (endW a)
    connProb μ (.inl i) u + connProb μ (.inl i) v <
        connProb μ (.inl i) b + connProb μ (.inl i) w ∧
      twoAnchorY μ b (.inl i) u * twoAnchorY μ b w u <
        (1 - connProb μ b u ^ 2) * twoAnchorY μ b (.inl i) w ∧
      twoAnchorY μ w (.inl i) v * twoAnchorY μ w b v <
        (1 - connProb μ w v ^ 2) * twoAnchorY μ w (.inl i) b

end Percolation.BondPair
