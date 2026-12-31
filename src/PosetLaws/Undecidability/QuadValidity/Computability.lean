/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List
public import PosetLaws.Undecidability.QuadValidity.Construction

/-!
# The instance of the display construction is primitive recursive

Outline: GUIDE.md §6.8.

The residuals of a quadratic system `S` (`primrec_residuals`) and the instance `(S, h) ↦ (L, Z)` of
quadratic validity on `B 34` (`primrec_instanceOf`) are primitive recursive functions. The parts
that do not depend on the system are constants, and are never unfolded.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open PosetLaws.Tools

private theorem primrec_gm : Primrec fun γ : ℕ => 3 * (γ % 4) :=
  Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mod.comp Primrec.id (Primrec.const 4))

theorem primrec_gateDisp : Primrec gateDisp :=
  Primrec.nat_add.comp (Primrec.const 999) (Primrec.nat_div.comp Primrec.id (Primrec.const 4))

theorem primrec_regDisp : Primrec regDisp :=
  Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_div.comp Primrec.id (Primrec.const 10))

theorem primrec_gP : Primrec gP := primrec_bitEv.comp primrec_gm

theorem primrec_gC : Primrec gC :=
  primrec_bitEv.comp (Primrec.nat_add.comp primrec_gm (Primrec.const 1))

theorem primrec_gH : Primrec gH :=
  primrec_bitEv.comp (Primrec.nat_add.comp primrec_gm (Primrec.const 2))

theorem primrec_gPH : Primrec gPH := Primrec.nat_add.comp primrec_gP primrec_gH

theorem primrec_gCH : Primrec gCH := Primrec.nat_add.comp primrec_gC primrec_gH

/-- The product gate `γ` of the registers `i` and `j`. -/
theorem primrec_gateRes_vR :
    Primrec fun x : ℕ × ℕ × ℕ => gateRes x.1 (vR x.2.1) (vR x.2.2) 1 := by
  have T {d e : ℕ × ℕ × ℕ → ℕ} (hd : Primrec d) (he : Primrec e) (c : ℤ) :
      Primrec fun x => ((d x, e x, c) : Term) := hd.pair (he.pair (Primrec.const c))
  have hD : Primrec fun x : ℕ × ℕ × ℕ => gateDisp x.1 := primrec_gateDisp.comp Primrec.fst
  have hR (f : ℕ × ℕ × ℕ → ℕ) (hf : Primrec f) := primrec_regDisp.comp hf
  have hB (f : ℕ × ℕ × ℕ → ℕ) (hf : Primrec f) :=
    primrec_bitEv.comp (Primrec.nat_mod.comp hf (Primrec.const 10))
  have hi : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  refine (Primrec.list_cons.comp
    (Primrec.list_pair (T hD (primrec_gP.comp Primrec.fst) 1) (T (hR _ hi) (hB _ hi) (-1)))
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (T hD (primrec_gC.comp Primrec.fst) 1)
        (Primrec.list_pair (T hD (Primrec.const 0) (-1)) (T (hR _ hi) (hB _ hi) 1)))
      (Primrec.list_pair
        (Primrec.list_pair (T hD (primrec_gH.comp Primrec.fst) 1) (T (hR _ hj) (hB _ hj) (-1)))
        (Primrec.list_cons.comp (T hD (primrec_gPH.comp Primrec.fst) 1)
          (Primrec.list_pair (T hD (primrec_gCH.comp Primrec.fst) 1)
            (T hD (primrec_gH.comp Primrec.fst) (-1))))))).of_eq fun x => ?_
  simp [gateRes, negR, vR]

theorem primrec_occs : Primrec occs :=
  Primrec.list_flatMap Primrec.id (Primrec.fst.comp Primrec.snd).to₂

theorem primrec_prodRes : Primrec prodRes := by
  have hc : Primrec fun p : QuadSystem × ℕ => (occs p.1).getD p.2 (0, 0, 0) :=
    (Primrec.list_getD _).comp (primrec_occs.comp Primrec.fst) Primrec.snd
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp primrec_occs))
    (primrec_gateRes_vR.comp (Primrec.pair (Primrec.nat_add.comp (Primrec.const 498) Primrec.snd)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hc))
        (Primrec.snd.comp (Primrec.snd.comp hc))))).to₂

theorem primrec_occOffset : Primrec fun p : QuadSystem × ℕ => occOffset p.1 p.2 :=
  Primrec.list_sum (Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)

theorem primrec_eqResOf : Primrec fun q : QuadSystem × ℕ => eqResOf q.1 q.2 := by
  have hQ : Primrec fun q : QuadSystem × ℕ => q.1.getD q.2 ([], [], 0) :=
    (Primrec.list_getD _).comp Primrec.fst Primrec.snd
  have hOff : Primrec fun x : (QuadSystem × ℕ) × ℕ => 498 + occOffset x.1.1 x.1.2 + x.2 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 498)
      (primrec_occOffset.comp Primrec.fst)) Primrec.snd
  have hA := Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
    (Primrec.fst.comp hQ))) (Primrec.pair (primrec_gateDisp.comp hOff)
      (Primrec.pair (primrec_gPH.comp hOff) (Primrec.fst.comp
        ((Primrec.list_getD ((0 : ℤ), 0, 0)).comp (Primrec.fst.comp (hQ.comp Primrec.fst))
          Primrec.snd)))).to₂
  have hB := Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp hQ))
    (Primrec.pair (primrec_regDisp.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair (Primrec.nat_add.comp (Primrec.const (bitEv 10))
        (primrec_bitEv.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const 10)))) (Primrec.fst.comp Primrec.snd))).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp hA hB) (Primrec.list_singleton
    (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
      (Primrec.snd.comp (Primrec.snd.comp hQ)))))

theorem primrec_eqRes : Primrec eqRes :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length) primrec_eqResOf.to₂

theorem primrec_dispRes : Primrec dispRes :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const fixedRes) primrec_prodRes)
    primrec_eqRes

/-- The form of a term, for arbitrary lists of payload patterns and centers (a generic statement,
so that no constant list unfolds). -/
private theorem primrec_termForm_of (Y : List (Cube 12)) (C : List (Cube 22)) :
    Primrec fun t : Term =>
      (Y.filter (eventOf t.2.1)).map fun y => (join (C.getD t.1 ⊥) y, t.2.2) :=
  Primrec.list_map
    ((primrecRel_eventOf.swap.listFilter.comp (Primrec.const Y)
      (Primrec.fst.comp Primrec.snd)).of_eq fun t => by simp)
    (Primrec.pair ((Primrec.dom_finite fun x : Cube 22 × Cube 12 => join x.1 x.2).comp
      (Primrec.pair ((Primrec.list_getD ⊥).comp (Primrec.const C) (Primrec.fst.comp Primrec.fst))
        Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂

theorem primrec_resForm : Primrec resForm :=
  Primrec.list_flatMap Primrec.id ((primrec_termForm_of payList centers).comp Primrec.snd).to₂

theorem primrec_residuals : Primrec residuals :=
  Primrec.list_append.comp (Primrec.const (tagRes ++ nbRes))
    (Primrec.list_map primrec_dispRes (primrec_resForm.comp Primrec.snd).to₂)

/-- **The instance is primitive recursive** in the system and the penalty. -/
theorem primrec_instanceOf : Primrec₂ instanceOf :=
  Primrec.pair (Primrec.list_map (primrec_residuals.comp Primrec.fst) (LinForm.primrec₂_smul.comp
    (Primrec.int_natCast.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)
    (Primrec.const zForm)

end PosetLaws.Undecidability
