/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LevelSet.Main
public import Percolation.Law.BiasSlope
public import Percolation.ThreePoint.ClosureGap.CovarianceGadget
public import Percolation.ThreePoint.ClosureGap.EdgePair
public import Percolation.ThreePoint.ClosureGap.MinimalNetwork

/-!
# No finite network is optimal for the two extreme masses

Outline: `GUIDE.md` §7.8. Source: the closure gap for three terminals, Proof §3.

Let `z` and `w` be the probabilities that three terminals are all joined and pairwise disjoint. If a
finite bond network gives positive probabilities to both, then another finite bond network gives
larger probabilities to both (`exists_mem_bondLaws_bot_lt_top_lt`). The proof uses the covariance
gadget (`covarianceGadget`): laws of bond networks in which `0` is joined to `1` and to `2` with
probabilities near one, with a covariance of the two connections that is small, but large compared
with the probability that `1` and `2` are joined without `0`.

Take a realization of the law with the fewest edges, and suppose that no law improves both masses.
Then `E[r Z + W]`, for the indicators `Z` and `W` of the events `⊤` and `⊥`, satisfies the
hypotheses of the level-set argument. For two edges at a common vertex, the gadget, thinned to the
right marginals, shows that the coefficient of the pair is nonpositive
(`bernExp_add_single_add_single_le_of_members`). The line graph is connected, so `E[r Z + W]` is
constant; it is `1` with all edges closed and `0` in a configuration with two blocks.
-/

@[expose] public section

open BernoulliCube Finset Function
open scoped Percolation.Partitions

namespace Percolation

/-! ### The gadget: two adjacent edges -/

section Gadget

/-- **Choice of the gadget.** Let `c = r U_z + U_w > 0`. For a gadget of covariance `k a`, `M` times
larger than its defect `h a`, and small, the edge probability `a` can be chosen so that both
`(a - p_e) x + a (k U_z + h Y_z)` and `-r (a - p_e) x + a (k U_w + h Y_w)` are positive. -/
theorem exists_pos_forall_exists_pos {pe x r Uz Uw Yz Yw Q : ℝ} (hpe : 0 < pe) (hpeQ : pe < Q)
    (hx : 0 < x) (hr : 0 < r) (hc : 0 < r * Uz + Uw) :
    ∃ M > 0, ∀ k h : ℝ, 0 < h → M * h ≤ k → k ≤ 1 / M → ∃ a, 0 < a ∧ a ≤ Q ∧
      0 < (a - pe) * x + a * (k * Uz + h * Yz) ∧
      0 < -(r * ((a - pe) * x)) + a * (k * Uw + h * Yw) := by
  have hQ : 0 < Q := hpe.trans hpeQ
  set c := r * Uz + Uw with hcdef
  set D := r * Yz + Yw with hD
  set C := r * (|Uz| + |Yz|) + |Uw| + |Yw| with hC
  set ε := (Q - pe) / Q with hε
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hε0 : 0 < ε := div_pos (by linarith only [hpeQ]) hQ
  have hε1 : ε < 1 := (div_lt_one hQ).2 (by linarith only [hpe])
  have hQε : Q * ε = Q - pe := by rw [hε]; field_simp
  have hrxε : 0 < r * x * ε := mul_pos (mul_pos hr hx) hε0
  have hlt : r * x * ε < r * x := mul_lt_of_lt_one_right (mul_pos hr hx) hε1
  set T := max ((|D| + 1) / c) (C / (r * x * ε))
  have hT0 : 0 ≤ T := le_max_of_le_left (div_nonneg (by positivity) hc.le)
  have hTc : (|D| + 1) / c ≤ T := le_max_left _ _
  have hTx : C / (r * x * ε) ≤ T := le_max_right _ _
  refine ⟨T + 1, by linarith only [hT0], fun k h hh hMh hkM => ?_⟩
  have hMc : |D| + 1 ≤ (T + 1) * c :=
    ((div_le_iff₀ hc).1 hTc).trans (mul_le_mul_of_nonneg_right (by linarith only [hT0]) hc.le)
  have hMx : C ≤ (T + 1) * (r * x * ε) :=
    ((div_le_iff₀ hrxε).1 hTx).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hT0]) hrxε.le)
  have hhk : h ≤ k := (le_mul_of_one_le_left hh.le (by linarith only [hT0])).trans hMh
  have hk0 : 0 < k := hh.trans_le hhk
  set A := k * Uz + h * Yz with hA
  set B := k * Uw + h * Yw with hB
  have hrAB : 0 < r * A + B := by
    have e : r * A + B = k * c + h * D := by rw [hA, hB, hcdef, hD]; ring
    have h1 : h * (|D| + 1) ≤ h * ((T + 1) * c) := mul_le_mul_of_nonneg_left hMc hh.le
    have h2 : (T + 1) * h * c ≤ k * c := mul_le_mul_of_nonneg_right hMh hc.le
    have h3 : h * (-|D|) ≤ h * D := mul_le_mul_of_nonneg_left (neg_abs_le D) hh.le
    linarith only [e, h1, h2, h3, hh]
  have hf : ∀ u w : ℝ, |r * u - w| ≤ r * |u| + |w| := fun u w => by
    have := abs_sub (r * u) w
    rwa [abs_mul, abs_of_pos hr] at this
  have hE : |r * A - B| ≤ k * C := by
    have e : r * A - B = k * (r * Uz - Uw) + h * (r * Yz - Yw) := by rw [hA, hB]; ring
    rw [e]
    calc |k * (r * Uz - Uw) + h * (r * Yz - Yw)|
        ≤ |k * (r * Uz - Uw)| + |h * (r * Yz - Yw)| := abs_add_le _ _
      _ = k * |r * Uz - Uw| + h * |r * Yz - Yw| := by
          rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos hh]
      _ ≤ k * (r * |Uz| + |Uw|) + k * (r * |Yz| + |Yw|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf Uz Uw) hk0.le)
            ((mul_le_mul_of_nonneg_right hhk (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (hf Yz Yw) hk0.le))
      _ = k * C := by rw [hC]; ring
  have hEx : -(r * x * ε) ≤ r * A - B := by
    have hkC : k * C ≤ r * x * ε :=
      (mul_le_mul_of_nonneg_right hkM hC0).trans (by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith only [hT0])]
        linarith only [hMx])
    exact (abs_le.1 (hE.trans hkC)).1
  have hd : 0 < r * x + (r * A - B) / 2 := by linarith only [hEx, hlt, hrxε]
  obtain ⟨a, ha⟩ : ∃ a, a = r * pe * x / (r * x + (r * A - B) / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos (mul_pos (mul_pos hr hpe) hx) hd
  have hkey : a * (r * x + (r * A - B) / 2) = r * pe * x := by
    rw [ha]; exact div_mul_cancel₀ _ hd.ne'
  have hQd : r * pe * x ≤ Q * (r * x + (r * A - B) / 2) := by
    have hrxQ : r * x * (Q * ε) = r * x * (Q - pe) := by rw [hQε]
    linarith only [mul_le_mul_of_nonneg_left hEx hQ.le, hrxQ, mul_nonneg hQ.le hrxε.le]
  refine ⟨a, ha0, ?_, ?_, ?_⟩
  · rw [ha]; exact (div_le_iff₀ hd).2 hQd
  · have e : r * ((a - pe) * x + a * A) = a * (r * A + B) / 2 := by linear_combination hkey
    exact pos_of_mul_pos_right (by rw [e]; exact div_pos (mul_pos ha0 hrAB) two_pos) hr.le
  · have e : -(r * ((a - pe) * x)) + a * B = a * (r * A + B) / 2 := by
      linear_combination (-1 : ℝ) * hkey
    rw [e]; exact div_pos (mul_pos ha0 hrAB) two_pos

variable {V E : Type*} [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {t : Fin 3 → V} {p : E → ℝ}

omit [Finite V] [DecidableEq V] in
/-- `E[r Z + W]` for the indicators of the events that the terminals are all joined and pairwise
disjoint is `r μ ⊤ + μ ⊥` for the law `μ` of the network. -/
theorem bernExp_smul_add_indicator (r : ℝ) (q : E → ℝ) :
    bernExp q (r • {ω | G.termPartition t ω = ⊤}.indicator 1 +
        {ω | G.termPartition t ω = ⊥}.indicator 1) =
      r * G.termLaw t q ⊤ + G.termLaw t q ⊥ := by
  have hf : r • {ω | G.termPartition t ω = ⊤}.indicator 1 +
      {ω | G.termPartition t ω = ⊥}.indicator 1 =
      fun ω => r * {ω | G.termPartition t ω = ⊤}.indicator 1 ω +
        {ω | G.termPartition t ω = ⊥}.indicator 1 ω := rfl
  rw [hf, bernExp_add q (fun ω => r * _) _, bernExp_const_mul]
  simp only [Network.termLaw_apply, bernProb_def]

/-- The thinned gadget: a law of a bond network with the connection probabilities `a` and `b`
of `0`, and with the covariance and the defect of the gadget `γ` multiplied by
`(a / α) (b / β)`. -/
theorem exists_lawThin_gadget {γ : Setoid (Fin 3) → ℝ} (hγ : γ ∈ bondLaws (Fin 3))
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ connProb γ 0 1) (hb : 0 ≤ b)
    (hb' : b ≤ connProb γ 0 2) :
    ∃ γ' ∈ bondLaws (Fin 3), ∑ π, γ' π = 1 ∧ connProb γ' 0 1 = a ∧
      connProb γ' 0 2 = b ∧
      rootCov γ' 0 1 2 = a / connProb γ 0 1 * (b / connProb γ 0 2) * rootCov γ 0 1 2 ∧
      γ' (alone 0) = a / connProb γ 0 1 * (b / connProb γ 0 2) * γ (alone 0) := by
  have hnn : ∀ π, 0 ≤ γ π := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hγ)
  have h01 : 0 ≤ connProb γ 0 1 := lawProb_nonneg hnn _
  have h02 : 0 ≤ connProb γ 0 2 := lawProb_nonneg hnn _
  have hmem1 : lawThin 1 (a / connProb γ 0 1) γ ∈ bondLaws (Fin 3) :=
    lawThin_mem_bondLaws 1 ⟨div_nonneg ha h01, div_le_one_of_le₀ ha' h01⟩ hγ
  have hmem2 : lawThin 2 (b / connProb γ 0 2) (lawThin 1 (a / connProb γ 0 1) γ) ∈
      bondLaws (Fin 3) :=
    lawThin_mem_bondLaws 2 ⟨div_nonneg hb h02, div_le_one_of_le₀ hb' h02⟩ hmem1
  refine ⟨_, hmem2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_lawThin, sum_lawThin, sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hγ)]
  · rw [connProb_lawThin_of_ne (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2),
      connProb_lawThin_right (by decide : (1 : Fin 3) ≠ 0),
      div_mul_cancel_of_imp (fun h => le_antisymm (ha'.trans h.le) ha)]
  · rw [connProb_lawThin_right (by decide : (2 : Fin 3) ≠ 0),
      connProb_lawThin_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1),
      div_mul_cancel_of_imp (fun h => le_antisymm (hb'.trans h.le) hb)]
  · rw [rootCov_lawThin_two, rootCov_lawThin_one]
    ring
  · rw [lawThin_fin_three_alone (by decide : (2 : Fin 3) ≠ 0),
      lawThin_fin_three_alone (by decide : (1 : Fin 3) ≠ 0)]
    ring

/-- **The gadget with the right marginals.** Given `p_e, p_f ∈ (0, 1)`, `x, r > 0` and
`r U_z + U_w > 0`, the covariance gadget, thinned at `1` and `2`, gives a law `γ` of a bond network
with total mass one in which `0` is joined to `1` and to `2` with the probabilities `a` and `p_f`,
and with covariance `κ` and defect `η` such that `(a - p_e) x + κ U_z + η Y_z > 0` and
`-r (a - p_e) x + κ U_w + η Y_w > 0`. -/
theorem exists_gadget
    {pe pf x r Uz Uw Yz Yw : ℝ} (hpe : 0 < pe) (hpe1 : pe < 1) (hpf : 0 < pf) (hpf1 : pf < 1)
    (hx : 0 < x) (hr : 0 < r) (hc : 0 < r * Uz + Uw) :
    ∃ γ ∈ bondLaws (Fin 3), ∃ a, ∑ π, γ π = 1 ∧ connProb γ 0 1 = a ∧
      connProb γ 0 2 = pf ∧
      0 < (a - pe) * x + (rootCov γ 0 1 2 * Uz + γ (alone 0) * Yz) ∧
      0 < -(r * ((a - pe) * x)) + (rootCov γ 0 1 2 * Uw + γ (alone 0) * Yw) := by
  set Q := (1 + max pe pf) / 2 with hQ
  have hmax : max pe pf < 1 := max_lt hpe1 hpf1
  have hpeQ : pe < Q := by linarith only [hQ, hmax, le_max_left pe pf]
  have hpfQ : pf < Q := by linarith only [hQ, hmax, le_max_right pe pf]
  have hQ1 : Q < 1 := by linarith only [hQ, hmax]
  have hQ0 : 0 < Q := hpe.trans hpeQ
  obtain ⟨M, hM, hMk⟩ := exists_pos_forall_exists_pos (Yz := Yz) (Yw := Yw) hpe hpeQ hx hr hc
  obtain ⟨γ, hγ, hα, hβ, hη, hMη, hκ⟩ :=
    covarianceGadget hQ1 (M := M / Q ^ 2) (by positivity)
  generalize hα₀def : connProb γ 0 1 = α₀ at hα
  generalize hβ₀def : connProb γ 0 2 = β₀ at hβ
  have hα₀ : 0 < α₀ := hQ0.trans_le hα
  have hβ₀ : 0 < β₀ := hQ0.trans_le hβ
  set k := pf * rootCov γ 0 1 2 / (α₀ * β₀) with hkdef
  set hh := pf * γ (alone 0) / (α₀ * β₀) with hhdef
  have hhpos : 0 < hh := div_pos (mul_pos hpf hη) (mul_pos hα₀ hβ₀)
  have hQ2 : Q ^ 2 ≤ 1 := pow_le_one₀ hQ0.le hQ1.le
  have hMQ : M ≤ M / Q ^ 2 := (le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hM.le hQ2)
  have hκpos : 0 < rootCov γ 0 1 2 := lt_of_lt_of_le (by positivity) hMη
  have hMη' : M * γ (alone 0) ≤ rootCov γ 0 1 2 :=
    (mul_le_mul_of_nonneg_right hMQ hη.le).trans hMη
  have hMh : M * hh ≤ k :=
    calc M * hh = pf * (M * γ (alone 0)) / (α₀ * β₀) := by rw [hhdef]; ring
      _ ≤ k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMη' hpf.le)
        (mul_pos hα₀ hβ₀).le
  have hκM : rootCov γ 0 1 2 * M ≤ Q ^ 2 := by
    have := hκ
    rw [one_div_div, le_div_iff₀ hM] at this
    exact this
  have hk : k ≤ 1 / M := by
    rw [hkdef, le_div_iff₀ hM, div_mul_eq_mul_div, div_le_one (mul_pos hα₀ hβ₀)]
    calc pf * rootCov γ 0 1 2 * M ≤ rootCov γ 0 1 2 * M :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hκpos.le hpf1.le) hM.le
      _ ≤ Q ^ 2 := hκM
      _ = Q * Q := sq Q
      _ ≤ α₀ * β₀ := mul_le_mul hα hβ hQ0.le hα₀.le
  obtain ⟨a, ha0, haQ, hz, hw⟩ := hMk k hh hhpos hMh hk
  obtain ⟨γ', hγ', hsum, h01, h02, hcov, hdef⟩ :=
    exists_lawThin_gadget hγ ha0.le ((haQ.trans hα).trans_eq hα₀def.symm) hpf.le
      ((hpfQ.le.trans hβ).trans_eq hβ₀def.symm)
  rw [hα₀def, hβ₀def] at hcov hdef
  have hα₀' := hα₀.ne'
  have hβ₀' := hβ₀.ne'
  have hκ' : rootCov γ' 0 1 2 = a * k := by
    rw [hcov, hkdef]
    field_simp
  have hη' : γ' (alone 0) = a * hh := by
    rw [hdef, hhdef]
    field_simp
  refine ⟨γ', hγ', a, hsum, h01, h02, ?_, ?_⟩
  · rw [hκ', hη']
    linear_combination hz
  · rw [hκ', hη']
    linear_combination hw

/-- **The gadget step**: the coefficient of two edges at a common vertex is nonpositive. Otherwise
replace the two edges by a gadget that correlates them at a negligible defect, and raise the
probability of one of them: this improves both extreme masses. -/
theorem bernExp_add_single_add_single_le_of_members
    (hG : G.IsBond)
    (hH : ∀ ν ∈ bondLaws (Fin 3), G.termLaw t p ⊥ < ν ⊥ → ν ⊤ ≤ G.termLaw t p ⊤)
    {r : ℝ}
    (hd : LevelSetData ({ω | G.termPartition t ω = ⊤}.indicator 1)
      ({ω | G.termPartition t ω = ⊥}.indicator 1) p r)
    {e f : E} (hef : e ≠ f) {v x y : V} (he : G.members e = {v, x}) (hf : G.members f = {v, y}) :
    bernExp (p + (Pi.single e 1 + Pi.single f 1))
        (r • {ω | G.termPartition t ω = ⊤}.indicator 1 +
          {ω | G.termPartition t ω = ⊥}.indicator 1) ≤
      bernExp p (r • {ω | G.termPartition t ω = ⊤}.indicator 1 +
        {ω | G.termPartition t ω = ⊥}.indicator 1) := by
  classical
  set Z : (E → Bool) → ℝ := {ω | G.termPartition t ω = ⊤}.indicator 1 with hZ
  set W : (E → Bool) → ℝ := {ω | G.termPartition t ω = ⊥}.indicator 1 with hW
  set c := bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) - bernExp p (r • Z + W)
    with hcdef
  by_contra hc
  have hcpos : 0 < c := sub_pos.2 (not_le.1 hc)
  have hp := hd.fullSupport
  -- the linear map that replaces the two edges
  set ι : Fin 3 → V := ![v, x, y]
  set Φ := lawGlue (G.termLaw id (update (update p e 0) f 0)) ι t
  have hΦ : ∀ α β, Φ (edgePairLaw α β) = G.termLaw t (update (update p e α) f β) :=
    fun α β => (G.termLaw_update_update_eq_lawGlue t p hef ι he hf α β).symm
  have hbias : IsBias (update (update p e 0) f 0) :=
    (hp.isBias.update e ⟨le_rfl, zero_le_one⟩).update f ⟨le_rfl, zero_le_one⟩
  have hΦmem : ∀ γ ∈ bondLaws (Fin 3), Φ γ ∈ bondLaws (Fin 3) := fun γ hγ =>
    lawGlue_mem_bondLaws (G.termLaw_mem_bondLaws hG id hbias) ι t hγ
  -- the coefficient of the pair is read off the image of `edgePairCov`
  have hupd : ∀ a b, update (update p e a) f b =
      p + (Pi.single e (a - p e) + Pi.single f (b - p f)) := fun a b => by
    funext i
    by_cases hif : i = f
    · simp [hif, hef.symm]
    by_cases hie : i = e
    · simp [hie, hef]
    simp [hif, hie]
  have key : ∀ a b, r * G.termLaw t (update (update p e a) f b) ⊤ +
      G.termLaw t (update (update p e a) f b) ⊥ =
        bernExp p (r • Z + W) + c * ((a - p e) * (b - p f)) := fun a b => by
    rw [← bernExp_smul_add_indicator, hupd, hd.bernExp_add_single_add_single hef]
  have hcoef : c = r * Φ edgePairCov ⊤ + Φ edgePairCov ⊥ := by
    simp only [edgePairCov, map_add, map_sub, hΦ, Pi.add_apply, Pi.sub_apply]
    linear_combination (key 1 0) + (key 0 1) - (key 1 1) - (key 0 0)
  -- the gadget, thinned to the marginals `a` and `p f`
  have hxe : 0 < influence p Z e := hd.influence_pos e
  obtain ⟨γ', hγ', a, hsum, h01, h02, hz, hw⟩ := exists_gadget (Uz := Φ edgePairCov ⊤)
    (Uw := Φ edgePairCov ⊥) (Yz := Φ edgePairDefect ⊤) (Yw := Φ edgePairDefect ⊥) (hp e).1
    (hp e).2 (hp f).1 (hp f).2 hxe hd.ratio_pos (hcoef ▸ hcpos)
  have hΦγ : Φ γ' = G.termLaw t (update p e a) + rootCov γ' 0 1 2 • Φ edgePairCov +
      γ' (alone 0) • Φ edgePairDefect := by
    conv_lhs => rw [eq_edgePairLaw_add_smul γ' hsum]
    rw [map_add, map_add, map_smul, map_smul, h01, h02, hΦ]
    congr 3
    have : p f = update p e a f := (update_of_ne hef.symm a p).symm
    rw [this, update_eq_self]
  have hbot' : G.termLaw t p ⊥ < Φ γ' ⊥ := by
    rw [hΦγ]
    simp only [G.termLaw_update_eq_add_sub_smul_lawDiff t p e a, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Network.lawDiff_apply]
    rw [← hW, hd.influence_eq e]
    linear_combination hw
  have htop' : G.termLaw t p ⊤ < Φ γ' ⊤ := by
    rw [hΦγ]
    simp only [G.termLaw_update_eq_add_sub_smul_lawDiff t p e a, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Network.lawDiff_apply]
    rw [← hZ]
    linear_combination hz
  exact not_le.2 htop' (hH _ (hΦmem γ' hγ') hbot')

end Gadget

/-! ### The theorem -/

/-- **No finite network is optimal for the two extreme masses.** If a finite bond network joins
three terminals with positive probability and separates them pairwise with positive probability,
then another finite bond network has larger probabilities of both events. -/
theorem exists_mem_bondLaws_bot_lt_top_lt
    {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondLaws (Fin 3)) (hbot : 0 < μ ⊥) (htop : 0 < μ ⊤) :
    ∃ ν ∈ bondLaws (Fin 3), μ ⊥ < ν ⊥ ∧ μ ⊤ < ν ⊤ := by
  classical
  by_contra hH
  have hH' : ∀ ν ∈ bondLaws (Fin 3), μ ⊥ < ν ⊥ → ν ⊤ ≤ μ ⊤ := fun ν hν h1 =>
    not_lt.1 fun h2 => hH ⟨ν, hν, h1, h2⟩
  obtain ⟨h, m, G, p, hG, hp, rfl, hmin⟩ := exists_minimal_realization hμ
  set Z : (Fin m → Bool) → ℝ := {ω | G.termPartition Sum.inl ω = ⊤}.indicator 1 with hZ
  set W : (Fin m → Bool) → ℝ := {ω | G.termPartition Sum.inl ω = ⊥}.indicator 1 with hW
  have hfs : FullSupport p := fullSupport_of_minimal hG hp hbot hmin
  have hHq : ∀ q, IsBias q → bernExp p Z < bernExp q Z → bernExp q W ≤ bernExp p W :=
    fun q hq h1 => not_lt.1 fun h2 => not_le.2 h1 (hH' _ ⟨h, m, G, q, hG, hq, rfl⟩ h2)
  obtain ⟨r, hd⟩ := exists_levelSetData hfs (G.monotone_indicator_top _)
    (G.antitone_indicator_bot _) hHq (influence_sub_pos_of_minimal hG hfs hmin)
    ((G.exists_influence_top_pos Sum.inl_injective hfs htop).imp fun _ => ne_of_gt)
    (G.exists_influence_bot_ne_zero Sum.inl_injective hfs htop)
  have hconn := G.reflTransGen_of_pivotal Sum.inl 0
    fun e => G.exists_update_of_influence_pos (hd.influence_pos e)
  have hconst := hd.bernExp_eq _ hconn fun e f ⟨v, hve, hvf⟩ hef => by
    obtain ⟨x, hx⟩ := Finset.exists_eq_pair_of_mem hve (hG e)
    obtain ⟨y, hy⟩ := Finset.exists_eq_pair_of_mem hvf (hG f)
    exact bernExp_add_single_add_single_le_of_members hG hH' hd hef hx hy
  obtain ⟨ω, hω0, hω1⟩ := G.exists_termPartition_ne_bot_ne_top hG Sum.inl
    (G.termPartition_false Sum.inl_injective) (G.termPartition_true_eq_top htop)
  have e0 := hconst fun i => if (fun _ => false : Fin m → Bool) i then 1 else 0
  have e1 := hconst fun i => if ω i then 1 else 0
  rw [bernExp_ite_word] at e0 e1
  rw [← e1] at e0
  have hbt : (⊥ : Setoid (Fin 3)) ≠ ⊤ := fun h =>
    absurd (h.ge (trivial : (⊤ : Setoid (Fin 3)) 0 1)) (by decide : ¬(0 : Fin 3) = 1)
  simp [hω0, hω1, hbt, G.termPartition_false Sum.inl_injective] at e0

end Percolation
