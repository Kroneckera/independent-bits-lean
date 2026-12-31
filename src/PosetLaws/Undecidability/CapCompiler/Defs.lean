/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.Statements

/-!
# The capped maximum of an objective

For an objective `F` on the laws of the Boolean cube `B_m` and a cap `δ`, `A_F(δ) = capMax F δ` is
the maximum of `F` over the laws `μ ∈ U(B_m)` whose top mass `μ ⊤` is at most `δ` (a supremum, which
is attained for continuous objectives by compactness), and `capSup F δ` is the supremum over the
finite image laws `F(B_m)` alone (GUIDE.md §11.7). `CapCompiler/Modulus` shows for objectives that
are Lipschitz in total variation that the two agree, and bounds the growth of `A_F`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- `A_F(δ)`: the supremum of the objective `F` over the laws `μ ∈ U(B_m)` with top mass
`μ ⊤ ≤ δ` (the maximum, for continuous `F` and `δ ≥ 0`). -/
noncomputable def capMax {m : ℕ} (F : (Cube m → ℝ) → ℝ) (δ : ℝ) : ℝ :=
  sSup (F '' {μ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ})

/-- The supremum of the objective `F` over the finite image laws `μ ∈ F(B_m)` with top mass
`μ ⊤ ≤ δ`. -/
noncomputable def capSup {m : ℕ} (F : (Cube m → ℝ) → ℝ) (δ : ℝ) : ℝ :=
  sSup (F '' {μ | μ ∈ finiteImageLaws (Cube m) ∧ μ ⊤ ≤ δ})

end PosetLaws.Undecidability
