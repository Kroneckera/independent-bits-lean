/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Layout.Labels

/-!
# Port roles and the indexing of selectable arms

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset
open Percolation.SiteRuler Percolation.SiteStars

namespace Percolation.SiteMain

/-! ### The `4950` star arms (`55` layers × `18` ports × `5` kinds) -/

/-- Role of a port in a single cut assignment. -/
inductive PortRole : Type
  | red
  | blue
  | off
  | omit
deriving DecidableEq

/-- The five arm slots per port in each interpolation layer. -/
inductive ArmKind : Type
  | markRed       -- mandatory red (`side = false`) to `B_x`
  | markBlue      -- mandatory blue (`side = true`) to `B_x`
  | sockMandRed   -- mandatory red (`side = false`) to `A_x`
  | sockOptRed    -- optional red (`side = false`) to `A_x`
  | sockOptBlue   -- optional blue (`side = true`) to `A_x`
deriving DecidableEq

/-- Number the five possible kinds of arm. -/
def armKindToFin : ArmKind → Fin 5
  | .markRed => 0
  | .markBlue => 1
  | .sockMandRed => 2
  | .sockOptRed => 3
  | .sockOptBlue => 4

/-- Decode an arm-kind index. -/
def finToArmKind : Fin 5 → ArmKind
  | ⟨0, _⟩ => .markRed
  | ⟨1, _⟩ => .markBlue
  | ⟨2, _⟩ => .sockMandRed
  | ⟨3, _⟩ => .sockOptRed
  | ⟨4, _⟩ => .sockOptBlue

/-- Which side (`false` = red/left `c`, `true` = blue/right `d`) an arm kind belongs to. -/
def ArmKind.side : ArmKind → Bool
  | .markRed => false
  | .markBlue => true
  | .sockMandRed => false
  | .sockOptRed => false
  | .sockOptBlue => true

/-- Whether an arm kind is optional (`true`) or mandatory (`false`). -/
def ArmKind.isOptional : ArmKind → Bool
  | .markRed => false
  | .markBlue => false
  | .sockMandRed => false
  | .sockOptRed => true
  | .sockOptBlue => true

/-- Old core endpoint (`B_x` or `A_x` in `0 .. 35`) attached to `(x, k)`. -/
def armEndptIdx (x : Port18) : ArmKind → ℕ
  | .markRed => coreB x
  | .markBlue => coreB x
  | .sockMandRed => coreA x
  | .sockOptRed => coreA x
  | .sockOptBlue => coreA x

/-- Each arm ends at a core mark or socket. -/
theorem armEndptIdx_lt_36 (x : Port18) (k : ArmKind) : armEndptIdx x k < 36 := by
  cases k
  · exact (coreB_lt x).trans (by norm_num)
  · exact (coreB_lt x).trans (by norm_num)
  · exact coreA_lt x
  · exact coreA_lt x
  · exact coreA_lt x

/-- Encode `(layer, port, kind)` into `Fin 4950`. -/
def encodeArm (layer : Fin siteMainLayers) (x : Port18) (k : ArmKind) : Fin siteMainArms :=
  ⟨layer.val * 90 + (port18Equiv x).val * 5 + (armKindToFin k).val, by
    have h1 := layer.isLt; have h2 := (port18Equiv x).isLt; have h3 := (armKindToFin k).isLt
    unfold siteMainLayers at h1; unfold siteMainArms; omega⟩

/-- Decode `Fin 4950` back to `(layer, port, kind)`. -/
def decodeArm (idx : Fin siteMainArms) : Fin siteMainLayers × Port18 × ArmKind :=
  let layer : Fin siteMainLayers := ⟨idx.val / 90, by
    have h := idx.isLt; unfold siteMainArms at h; unfold siteMainLayers; omega⟩
  let rem := idx.val % 90
  let p : Fin 18 := ⟨rem / 5, by omega⟩
  let k : Fin 5 := ⟨rem % 5, by omega⟩
  (layer, port18Equiv.symm p, finToArmKind k)

/-- Decoding an arm index recovers its layer, port and kind. -/
theorem decodeArm_encodeArm (layer : Fin siteMainLayers) (x : Port18) (k : ArmKind) :
    decodeArm (encodeArm layer x k) = (layer, x, k) := by
  have h1 := layer.isLt; have h2 := (port18Equiv x).isLt; have h3 := (armKindToFin k).isLt
  unfold decodeArm encodeArm
  refine Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext ?_ ?_)
  · have hp : (⟨(layer.val * 90 + (port18Equiv x).val * 5 + (armKindToFin k).val) % 90 / 5,
        by omega⟩ : Fin 18) = port18Equiv x := Fin.ext (by dsimp; omega)
    dsimp only; rw [hp, Equiv.symm_apply_apply]
  · have hk : (⟨(layer.val * 90 + (port18Equiv x).val * 5 + (armKindToFin k).val) % 90 % 5,
        by omega⟩ : Fin 5) = armKindToFin k := Fin.ext (by dsimp; omega)
    dsimp only; rw [hk]; cases k <;> rfl

/-- Encoding the components of an arm recovers its index. -/
theorem encodeArm_decodeArm (idx : Fin siteMainArms) :
    encodeArm (decodeArm idx).1 (decodeArm idx).2.1 (decodeArm idx).2.2 = idx := by
  unfold decodeArm encodeArm
  apply Fin.ext
  dsimp only
  rw [Equiv.apply_symm_apply]
  have hkf : ∀ k : Fin 5, (armKindToFin (finToArmKind k)).val = k.val := fun k => by
    fin_cases k <;> rfl
  rw [hkf]; dsimp only; omega

/-- Whether arm `(x, k)` is **used** (kept enabled) in a role assignment `role : Port18 → PortRole`.
-/
def armUsedByRole (role : PortRole) (k : ArmKind) : Bool :=
  match role, k with
  | .red, .markRed => true
  | .red, .sockOptBlue => true
  | .blue, .markBlue => true
  | .blue, .sockOptRed => true
  | .off, .markBlue => true
  | .off, .sockMandRed => true
  | _, _ => false

/-- Role assignment induced by a `RulerCut` (with an optional flag choosing whether uncolored
active ports are omitted (`true`) or treated as inactive (`false`)). -/
def roleOfCut (c : RulerCut) (omitUncolored : Bool) (x : Port18) : PortRole :=
  if x ∈ c.red then .red
  else if x ∈ c.blue then .blue
  else if x ∈ c.view then (if omitUncolored then .omit else .off)
  else .off

end Percolation.SiteMain
