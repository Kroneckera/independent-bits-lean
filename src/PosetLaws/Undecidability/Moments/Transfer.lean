/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Extraction
public import PosetLaws.Undecidability.Moments.Mask
public import PosetLaws.Undecidability.Moments.Scaling

/-!
# The mask-correction transfer of quadratic validity

From validity of homogeneous quadratics on `C_d` to validity on `M_{2d}` (GUIDE.md §10.6).

A pair gadget (`IsPairGadget`) assigns to admissible pairs `(S, T)` of index sets two moment
polynomials on `2d` functions whose values are `W · u_S u_T` and `W · (R_S u_T + u_S R_T)`, with
a weight `W ≥ 0` that is one when all `h_i` are. The transfer of a homogeneous quadratic
`B = ∑ c_{ST} k_S k_T` is `∑ c_{ST} Gad(S, T) + |c_{ST}| Err(S, T)` (`transferPoly`).

Statements in words (`valid_transferPoly_iff`): if every pair of `B` is admissible, the transfer
is valid on `M_{2d}` iff `B` is valid on `C_d`. If `B` is valid, at moment vectors of positive
functions (dense in `M_{2d}`) the transfer is `W ∑ (c u_S u_T + |c| (R_S u_T + u_S R_T))`, at
least `W · B(v) ≥ 0` for the extracted `v ∈ C_d`, since `0 ≤ x - y ≤ z` gives
`c y ≤ c x + |c| z`. If `B(v) < 0` at some `v ∈ C_d`, then also at some moment vector of
`(0, 1]`-valued functions (density and openness), and the mask realizes that value as the value
of the transfer. The transfer is primitive recursive in `B` (`primrec_transferPoly`) and keeps an
incidence vector shared by the gadgets (`hasIncidence_transferPoly`). The partition gadget
(`isPairGadget_part`, disjoint pairs, `W = ∏ h_i`) and the incidence-two gadget
(`isPairGadget_inc`, all pairs, `W = (∏ h_i)²`) are pair gadgets.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools

variable {d : ℕ}

/-- The first two factors of a monomial, as index sets. -/
def pairOf (t : ℤ × List (Cube d)) : Finset (Fin d) × Finset (Fin d) :=
  ((t.2.getD 0 ⊥).toFinset, (t.2.getD 1 ⊥).toFinset)

/-- The transfer `∑ c_{ST} Gad(S, T) + |c_{ST}| Err(S, T)` of a quadratic. -/
def transferPoly (Gad Err : Finset (Fin d) → Finset (Fin d) → MomentPoly (d + d))
    (B : MomentPoly d) : MomentPoly (d + d) :=
  B.flatMap fun t => PolyList.smul t.1 (Gad (pairOf t).1 (pairOf t).2) ++
    PolyList.smul |t.1| (Err (pairOf t).1 (pairOf t).2)

/-- A pair gadget with admissible pairs `adm` and weight `W`. -/
structure IsPairGadget (adm : Finset (Fin d) → Finset (Fin d) → Prop)
    (Gad Err : Finset (Fin d) → Finset (Fin d) → MomentPoly (d + d))
    (W : (Cube (d + d) → ℝ) → ℝ) : Prop where
  eval_gad : ∀ K : Cube (d + d) → ℝ, K ⊥ = 1 → (∀ i, hK K i ≠ 0) → ∀ S T, adm S T →
    (Gad S T).eval K = W K * (uK K S * uK K T)
  eval_err : ∀ K : Cube (d + d) → ℝ, K ⊥ = 1 → (∀ i, hK K i ≠ 0) → ∀ S T, adm S T →
    (Err S T).eval K = W K * (RK K S * uK K T + uK K S * RK K T)
  nonneg : ∀ K : Cube (d + d) → ℝ, (∀ i, 0 < hK K i) → 0 ≤ W K
  eq_one : ∀ K : Cube (d + d) → ℝ, (∀ i, hK K i = 1) → W K = 1

/-- `|y - x| ≤ z` gives `c y ≤ c x + |c| z`. -/
theorem mul_le_mul_add_abs_mul {c x y z : ℝ} (h : |y - x| ≤ z) : c * y ≤ c * x + |c| * z := by
  have hc : |c * (y - x)| ≤ |c| * z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  linarith [le_abs_self (c * (y - x)), show c * (y - x) = c * y - c * x by ring]

/-- The value of a homogeneous quadratic. -/
theorem eval_of_isHomogeneous_two {B : MomentPoly d} (hB : B.IsHomogeneous 2)
    (k : Cube d → ℝ) :
    B.eval k = (B.map fun t => (t.1 : ℝ) * (k (t.2.getD 0 ⊥) * k (t.2.getD 1 ⊥))).sum := by
  unfold PolyList.eval
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨c, l⟩ := t
  have hl : l.length = 2 := hB _ ht
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨e, l⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp
  · simp at hl

theorem valid_transferPoly_iff {adm : Finset (Fin d) → Finset (Fin d) → Prop}
    {Gad Err : Finset (Fin d) → Finset (Fin d) → MomentPoly (d + d)}
    {W : (Cube (d + d) → ℝ) → ℝ} (hG : IsPairGadget adm Gad Err W) {B : MomentPoly d}
    (hB : B.IsHomogeneous 2) (hadm : ∀ t ∈ B, adm (pairOf t).1 (pairOf t).2) :
    (transferPoly Gad Err B).Valid (momentSet (d + d)) ↔ B.Valid (boundedMomentSet d) := by
  have heval : ∀ K : Cube (d + d) → ℝ, K ⊥ = 1 → (∀ i, hK K i ≠ 0) →
      (transferPoly Gad Err B).eval K = W K * (B.map fun t => (t.1 : ℝ) *
        (uK K (pairOf t).1 * uK K (pairOf t).2) + |(t.1 : ℝ)| *
          (RK K (pairOf t).1 * uK K (pairOf t).2 + uK K (pairOf t).1 * RK K (pairOf t).2)).sum := by
    intro K hK1 hh
    rw [transferPoly, PolyList.eval_flatMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [PolyList.eval_append, PolyList.eval_smul, PolyList.eval_smul,
      hG.eval_gad K hK1 hh _ _ (hadm t ht), hG.eval_err K hK1 hh _ _ (hadm t ht), Int.cast_abs]
    ring
  constructor
  · intro hT
    by_contra hneg
    simp only [PolyList.Valid, not_forall, not_le] at hneg
    obtain ⟨v, hv, hlt⟩ := hneg
    obtain ⟨v', hv', hlt'⟩ : ∃ v' ∈ momentSetIn (Set.Ioc 0 1) d, B.eval v' < 0 := by
      obtain ⟨w, hw, hwv⟩ := mem_closure_iff.1 (boundedMomentSet_subset_closure_pos hv)
        {k | B.eval k < 0} (isOpen_lt B.continuous_eval continuous_const) hlt
      exact ⟨w, hwv, hw⟩
    obtain ⟨K, hKm, h1, hu, hD⟩ := exists_mask hv'
    have hR : ∀ S, RK K S = 0 := replaceBound_eq_zero hD
    have h := hT K hKm
    rw [heval K (eq_one_of_mem_momentSetIn hKm) (fun i => by rw [h1]; exact one_ne_zero),
      hG.eq_one K h1, one_mul] at h
    simp only [pairOf, hu, hR, zero_mul, mul_zero, add_zero] at h
    rw [eval_of_isHomogeneous_two hB] at hlt'
    linarith
  · intro hBv
    refine PolyList.Valid.mono ((PolyList.valid_closure_iff _ _).2 ?_)
      momentSet_subset_closure_pos
    intro K hKm
    obtain ⟨hpos, v, hv, hext⟩ := exists_bounded_of_mem_momentSetIn_pos hKm
    rw [heval K (eq_one_of_mem_momentSetIn hKm) fun i => (hpos i).ne']
    refine mul_nonneg (hG.nonneg K hpos) ?_
    have hBv' := hBv v hv
    rw [eval_of_isHomogeneous_two hB] at hBv'
    exact hBv'.trans (List.sum_le_sum fun t _ =>
      mul_le_mul_add_abs_mul ((abs_sub_comm _ _).trans_le
        ((abs_of_nonneg (hext _ _).1).trans_le (hext _ _).2)))

theorem hasIncidence_transferPoly {adm : Finset (Fin d) → Finset (Fin d) → Prop}
    {Gad Err : Finset (Fin d) → Finset (Fin d) → MomentPoly (d + d)} {r : Fin (d + d) → ℕ}
    (hGad : ∀ S T, adm S T → (Gad S T).HasIncidence r)
    (hErr : ∀ S T, adm S T → (Err S T).HasIncidence r) {B : MomentPoly d}
    (hadm : ∀ t ∈ B, adm (pairOf t).1 (pairOf t).2) :
    (transferPoly Gad Err B).HasIncidence r :=
  PolyList.HasIncidence.flatMap fun t ht =>
    ((hGad _ _ (hadm t ht)).smul _).append ((hErr _ _ (hadm t ht)).smul _)

theorem primrec_transferPoly (Gad Err : Finset (Fin d) → Finset (Fin d) → MomentPoly (d + d)) :
    Primrec (transferPoly Gad Err) := by
  have hpair : Primrec fun t : ℤ × List (Cube d) => (t.2.getD 0 ⊥, t.2.getD 1 ⊥) :=
    Primrec.pair ((Primrec.list_getD ⊥).comp Primrec.snd (Primrec.const 0))
      ((Primrec.list_getD ⊥).comp Primrec.snd (Primrec.const 1))
  have hG : Primrec fun t : ℤ × List (Cube d) => Gad (pairOf t).1 (pairOf t).2 :=
    (Primrec.dom_finite fun st : Cube d × Cube d => Gad st.1.toFinset st.2.toFinset).comp hpair
  have hE : Primrec fun t : ℤ × List (Cube d) => Err (pairOf t).1 (pairOf t).2 :=
    (Primrec.dom_finite fun st : Cube d × Cube d => Err st.1.toFinset st.2.toFinset).comp hpair
  have h : Primrec fun t : ℤ × List (Cube d) =>
      PolyList.smul t.1 (Gad (pairOf t).1 (pairOf t).2) ++
        PolyList.smul |t.1| (Err (pairOf t).1 (pairOf t).2) :=
    Primrec.list_append.comp (PolyList.primrec_smul Primrec.fst hG)
      (PolyList.primrec_smul (Primrec.int_abs.comp Primrec.fst) hE)
  exact Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂

theorem isPairGadget_part :
    IsPairGadget (fun S T => Disjoint S T) (partGadget (d := d)) partGadgetErr
      fun K => ∏ i, hK K i :=
  ⟨fun _ hK1 hh _ _ hST => eval_partGadget hK1 hh hST,
    fun _ hK1 hh _ _ hST => eval_partGadgetErr hK1 hh hST,
    fun _ hpos => prod_nonneg fun i _ => (hpos i).le,
    fun K h1 => by simp only [h1, prod_const_one]⟩

theorem isPairGadget_inc :
    IsPairGadget (fun _ _ => True) (incGadget (d := d)) incGadgetErr
      fun K => (∏ i, hK K i) ^ 2 :=
  ⟨fun _ hK1 hh S T _ => eval_incGadget hK1 hh S T,
    fun _ hK1 hh S T _ => eval_incGadgetErr hK1 hh S T,
    fun _ _ => sq_nonneg _,
    fun K h1 => by simp only [h1, prod_const_one, one_pow]⟩

end PosetLaws.Undecidability
