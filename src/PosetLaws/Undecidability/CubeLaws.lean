/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Product
public import PosetLaws.Laws.PushForward
public import PosetLaws.Undecidability.Statements

/-!
# Laws on Boolean cubes

* Projection and padding: `Cube.proj` maps `B m` onto its first `k` coordinates, and `Cube.pad`
  fills up a word of `B k` with zeros; both are increasing, and the projection is a left inverse
  (`Cube.proj_comp_pad`).
* Splitting: `B (m + n)` is the product of `B m` and `B n` (`Cube.splitIso`), so the product of a
  law on `B m` and a law on `B n` is a law on `B (m + n)` (`appendLaw`), an image law if the factors
  are (`appendLaw_mem_finiteImageLaws`). The first marginal is the first factor
  (`pushMass_proj_appendLaw`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Laws

/-! ### Projection and padding -/

/-- The projection of `Cube m` onto its first `k` coordinates. -/
def Cube.proj {k m : ℕ} (hkm : k ≤ m) (w : Cube m) : Cube k :=
  fun i => w (Fin.castLE hkm i)

/-- The padding of a point of `Cube k` by `false` in the coordinates `k, …, m - 1`. -/
def Cube.pad {k m : ℕ} (v : Cube k) : Cube m :=
  fun j => if h : (j : ℕ) < k then v ⟨j, h⟩ else false

theorem Cube.monotone_proj {k m : ℕ} (hkm : k ≤ m) : Monotone (Cube.proj hkm) :=
  fun _ _ h _ => h _

theorem Cube.monotone_pad {k m : ℕ} : Monotone (Cube.pad : Cube k → Cube m) := fun _ _ h j => by
  unfold Cube.pad
  split_ifs
  exacts [h _, le_rfl]

theorem Cube.proj_comp_pad {k m : ℕ} (hkm : k ≤ m) : Cube.proj hkm ∘ Cube.pad = id := by
  funext v i
  simp [Cube.proj, Cube.pad]

/-! ### Products -/

variable {m n : ℕ}

/-- `Fin.append` is monotone in both arguments, and reflects the order. -/
theorem Cube.append_le_append_iff {a a' : Cube m} {b b' : Cube n} :
    Fin.append a b ≤ Fin.append a' b' ↔ a ≤ a' ∧ b ≤ b' := by
  refine ⟨fun h => ⟨fun i => ?_, fun j => ?_⟩, fun ⟨ha, hb⟩ i => ?_⟩
  · simpa using h (Fin.castAdd n i)
  · simpa using h (Fin.natAdd m j)
  · refine Fin.addCases (m := m) (n := n) (fun k => ?_) (fun j => ?_) i <;>
      simp [ha _, hb _]

/-- The order isomorphism `B_{m+n} ≃o B_m × B_n` splitting a word into its first `m` and last `n`
coordinates; its inverse is `Fin.append`. -/
def Cube.splitIso (m n : ℕ) : Cube (m + n) ≃o Cube m × Cube n where
  toEquiv := (Fin.appendEquiv m n).symm
  map_rel_iff' := by
    intro a b
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (Fin.appendEquiv m n).surjective a
    obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (Fin.appendEquiv m n).surjective b
    simp only [Equiv.symm_apply_apply]
    change (a₁, a₂) ≤ (b₁, b₂) ↔ Fin.append a₁ a₂ ≤ Fin.append b₁ b₂
    rw [Cube.append_le_append_iff, Prod.mk_le_mk]

/-- `Fin.append a` is injective. -/
theorem _root_.Fin.append_right_injective {α : Type*} (a : Fin m → α) :
    Function.Injective (Fin.append a : (Fin n → α) → Fin (m + n) → α) := fun _ _ h =>
  funext fun j => by simpa using congrFun h (Fin.natAdd m j)

/-- The product law on `B_{m+n}` of a law on `B_m` (first coordinates) and a law on `B_n` (last
coordinates). -/
def appendLaw (μ : Cube m → ℝ) (ν : Cube n → ℝ) (w : Cube (m + n)) : ℝ :=
  μ (fun i => w (Fin.castAdd n i)) * ν (fun j => w (Fin.natAdd m j))

/-- The append law at an appended word is the product of the masses. -/
@[simp]
theorem appendLaw_append (μ : Cube m → ℝ) (ν : Cube n → ℝ) (a : Cube m) (b : Cube n) :
    appendLaw μ ν (Fin.append a b) = μ a * ν b := by
  simp [appendLaw, Fin.append_left, Fin.append_right]

/-- The cube product is the product law read through the splitting isomorphism. -/
theorem appendLaw_eq_comp (μ : Cube m → ℝ) (ν : Cube n → ℝ) :
    appendLaw μ ν = prodLaw μ ν ∘ Cube.splitIso m n := by
  funext w
  change μ (fun i => w (Fin.castAdd n i)) * ν (fun j => w (Fin.natAdd m j)) =
    μ (Cube.splitIso m n w).1 * ν (Cube.splitIso m n w).2
  rfl

/-- The cube product of two finite image laws is a finite image law. -/
theorem appendLaw_mem_finiteImageLaws {μ : Cube m → ℝ} {ν : Cube n → ℝ}
    (hμ : μ ∈ finiteImageLaws (Cube m)) (hν : ν ∈ finiteImageLaws (Cube n)) :
    appendLaw μ ν ∈ finiteImageLaws (Cube (m + n)) := by
  rw [appendLaw_eq_comp]
  exact comp_orderIso_mem_finiteImageLaws _ (prodLaw_mem_finiteImageLaws hμ hν)

/-- The marginal of a cube product on the first `m` coordinates is the first factor, when the
second is a probability vector. -/
theorem pushMass_proj_appendLaw (μ : Cube m → ℝ) {ν : Cube n → ℝ} (hν : ∑ b, ν b = 1) :
    pushMass (Cube.proj (Nat.le_add_right m n)) (appendLaw μ ν) = μ := by
  have hproj : ∀ (a' : Cube m) (b : Cube n),
      Cube.proj (Nat.le_add_right m n) (Fin.append a' b) = a' := by
    intro a' b
    funext i
    exact Fin.append_left' a' b i
  have happ : ∀ x : Cube m × Cube n, Fin.appendEquiv m n x = Fin.append x.1 x.2 :=
    fun _ => rfl
  funext a
  simp only [pushMass]
  rw [Finset.sum_filter, ← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp only [happ, hproj, appendLaw_append]
  rw [Fintype.sum_eq_single a (fun a' ha' => by simp [ha'])]
  simp only [↓reduceIte]
  rw [← Finset.mul_sum, hν, mul_one]

/-- A finite image law of `B_m` times `n` independent bits of biases `q` is a finite image law of
`B_{m+n}`. -/
theorem appendLaw_bernWeight_mem_finiteImageLaws {μ : Cube m → ℝ}
    (hμ : μ ∈ finiteImageLaws (Cube m)) {q : Fin n → ℝ} (hq : IsBias q) :
    appendLaw μ (bernWeight q) ∈ finiteImageLaws (Cube (m + n)) :=
  appendLaw_mem_finiteImageLaws hμ (bernWeight_mem_finiteImageLaws hq)

end PosetLaws.Undecidability
