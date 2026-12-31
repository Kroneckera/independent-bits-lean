/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Quarter
public import PosetLaws.Sahi.Statements

/-!
# Sahi's order-3 inequality with a quarter of the Harris slack: the main theorems

Outline: GUIDE.md §12.

The two statements of `Sahi/Statements`, for nonnegative increasing functions (`sahiIntervalFun`)
and for up-sets (`sahiInterval`): for every `t ∈ [1/4, 1]`,
`Σ ≤ (2 + t) e₁₂₃ + (1 - t) e₁ e₂ e₃`. They are the theorems `sahi_interval` and
`sahi_interval_bernProb` of `Sahi/Quarter`, stated for cubes `ι → Bool` with `ι : Type`.
-/

@[expose] public section

namespace PosetLaws.Sahi

/-- **Sahi's order-3 inequality with a quarter of the Harris slack, for functions.** -/
theorem sahiIntervalFun : SahiIntervalFun :=
  fun _ _ _ _ hp _ _ _ hf₁ hf₂ hf₃ h₁ h₂ h₃ _ => sahi_interval hp hf₁ hf₂ hf₃ h₁ h₂ h₃

/-- **Sahi's order-3 inequality with a quarter of the Harris slack, for up-sets.** -/
theorem sahiInterval : SahiInterval :=
  fun _ _ _ _ hp _ _ _ hA₁ hA₂ hA₃ _ => sahi_interval_bernProb hp hA₁ hA₂ hA₃

end PosetLaws.Sahi
