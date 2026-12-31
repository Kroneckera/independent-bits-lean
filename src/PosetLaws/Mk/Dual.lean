/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.PushForward
public import PosetLaws.Mk.Basic

/-!
# Turning the order round

Statements in words:
* for an order-reversing bijection `φ : P → Q` and an increasing map `f` into `Q` the map
  `x ↦ φ⁻¹ (f (1 - x))` into `P` is increasing, and its law under the biases `1 - p` is the law of
  `f` under `p`, carried by `φ` (`readingLaw_one_sub_orderIso_dual`). So `φ` carries the laws of
  increasing maps of `m` bits into `Q` to those into `P`
  (`comp_orderIso_dual_mem_finiteImageLawsDim`);
* the star `Mₖ` is isomorphic to its dual by the exchange of bottom and top (`Mk.dualIso`).
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube OrderDual PosetLaws.Laws

section OrderIso

variable {P Q ι : Type*} [PartialOrder P] [PartialOrder Q]

/-- Turning round the order of the bits and that of the values keeps a map increasing. -/
theorem monotone_orderIso_dual_comp_not (φ : P ≃o Qᵒᵈ) {f : (ι → Bool) → Q} (hf : Monotone f) :
    Monotone fun x : ι → Bool => φ.symm (toDual (f fun i => !x i)) :=
  fun _ _ hxy => φ.symm.monotone (hf fun i => compl_le_compl (hxy i))

/-- The law of the map with both orders turned round: heads and tails are exchanged, and the
masses are carried by `φ`. -/
theorem readingLaw_one_sub_orderIso_dual [DecidableEq P] [DecidableEq Q] [Fintype ι]
    [DecidableEq ι] (φ : P ≃o Qᵒᵈ) (p : ι → ℝ) (f : (ι → Bool) → Q) :
    readingLaw (fun i => 1 - p i) (fun x => φ.symm (toDual (f fun i => !x i))) =
      fun v => readingLaw p f (ofDual (φ v)) := funext fun v => by
  rw [readingLaw, readingLaw, ← bernExp_one_sub_comp_not p]
  exact bernExp_congr _ fun x => if_congr φ.symm_apply_eq rfl rfl

/-- An order-reversing bijection `P → Q` carries `F_m(Q)` into `F_m(P)`. -/
theorem comp_orderIso_dual_mem_finiteImageLawsDim [MeasurableSpace P] [MeasurableSpace Q] {m : ℕ}
    (φ : P ≃o Qᵒᵈ) {ν : Q → ℝ} (hν : ν ∈ finiteImageLawsDim Q m) :
    (fun v => ν (ofDual (φ v))) ∈ finiteImageLawsDim P m := by
  classical
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
  exact mem_finiteImageLawsDim_iff_readingLaw.2
    ⟨_, _, hp.one_sub, monotone_orderIso_dual_comp_not φ hf,
      (readingLaw_one_sub_orderIso_dual φ p f).symm⟩

end OrderIso

variable {k : ℕ}

/-- The star is isomorphic to its dual: exchange bottom and top and keep the colors. -/
def dualIso (k : ℕ) : Mk k ≃o (Mk k)ᵒᵈ where
  toFun
    | .bot => toDual .top
    | .atom i => toDual (.atom i)
    | .top => toDual .bot
  invFun v := match ofDual v with
    | .bot => .top
    | .atom i => .atom i
    | .top => .bot
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl
  map_rel_iff' {v w} := by cases v <;> cases w <;> simp [Mk.le_def, eq_comm]

@[simp] theorem dualIso_bot : ofDual (dualIso k .bot) = .top := rfl

@[simp] theorem dualIso_atom (i : Fin k) : ofDual (dualIso k (.atom i)) = .atom i := rfl

@[simp] theorem dualIso_top : ofDual (dualIso k .top) = .bot := rfl

end PosetLaws.Mk
