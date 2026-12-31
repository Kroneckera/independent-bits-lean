/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.FanSlice
public import Percolation.Undecidability.Pair.Bond.Step.Layout
public import Percolation.Undecidability.Reduction.Monitor.ZeroMass

/-!
# Two pair monitors for one arity step

Each positive monitor response is exponentially small in the reciprocal of its input.
The second response forces the forbidden mass below the threshold for recovery on the
zero face. Conversely, two four-terminal fans sharing just the old root preserve the
old readings and give positive responses when the error vanishes.
See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair
namespace PairMonitor

private noncomputable def gain (ν : Setoid (Fin 4) → ℝ) : ℝ :=
  twoAnchorX ν 1 0 2 * twoAnchorX ν 1 0 3

private noncomputable def response (r : ℝ) (ν : Setoid (Fin 4) → ℝ) : ℝ :=
  r * gain ν - 16 * twoAnchorY ν 0 2 3

private theorem response_pos_iff {r : ℝ} {ν : Setoid (Fin 4) → ℝ} :
    0 < response r ν ↔ twoAnchorY ν 0 2 3 < r / 16 * gain ν := by
  rw [response, sub_pos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num), mul_comm (16 : ℝ)]

private theorem input_pos {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondClosure (Fin 4))
    {r : ℝ} (hp : 0 < response r ν) : 0 < r := by
  have hy := twoAnchorY_nonneg (bondClosure_subset_closure_finiteImageLaws _ hν) 0 2 3
  have hx : 0 ≤ gain ν :=
    mul_nonneg (twoAnchorX_mem_Icc hν 1 0 2).1 (twoAnchorX_mem_Icc hν 1 0 3).1
  exact pos_of_mul_pos_left ((mul_nonneg (by norm_num) hy).trans_lt (sub_pos.mp hp)) hx

private theorem response_bounds {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondClosure (Fin 4))
    {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) (hp : 0 < response r ν) :
    response r ν ≤ r ∧ response r ν < Real.exp (-(1 / r)) := by
  have hy := twoAnchorY_nonneg (bondClosure_subset_closure_finiteImageLaws _ hν) 0 2 3
  have hle : response r ν ≤ r * gain ν := sub_le_self _ (mul_nonneg (by norm_num) hy)
  obtain ⟨hx, -, he⟩ := pairMonitor_threshold hν (show 0 < r / 16 by positivity)
    (by linarith only [hr8]) (sub_pos.mpr (response_pos_iff.mp hp))
  rw [mul_div_cancel₀ _ (by norm_num : (16 : ℝ) ≠ 0)] at he
  have hi := twoAnchorX_mem_Icc hν 1 0 2
  have hg : gain ν ≤ 1 :=
    (mul_le_of_le_one_right hi.1 (twoAnchorX_mem_Icc hν 1 0 3).2).trans hi.2
  exact ⟨hle.trans (mul_le_of_le_one_right hr.le hg),
    (hle.trans (mul_le_of_le_one_left hx.le (hr8.trans (by norm_num)))).trans_lt he⟩

private theorem sqrt_error_lt {r u C d : ℝ} (hr : 0 < r) (hu : 0 < u) (hC : 0 < C)
    (hd : 0 ≤ d) (hu' : u < Real.exp (-(1 / r))) (he : C ^ 2 * d < Real.exp (-(1 / u))) :
    C * Real.sqrt d < Real.exp (-(1 / (4 * Real.exp (-(1 / (4 * r)))))) := by
  have hv : u ≤ Real.exp (-(1 / (4 * r))) :=
    hu'.le.trans (Real.exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le hr
      (le_mul_of_one_le_left hr.le (by norm_num)))))
  apply (sq_lt_sq₀ (mul_nonneg hC.le (Real.sqrt_nonneg d)) (Real.exp_pos _).le).mp
  rw [mul_pow, Real.sq_sqrt hd, sq (Real.exp _), ← Real.exp_add, ← neg_add]
  refine he.trans_le (Real.exp_le_exp.mpr (neg_le_neg ?_))
  refine le_trans ?_ (one_div_le_one_div_of_le hu hv)
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.exp_pos (-(1 / (4 * r)))]

private theorem recover {n H K : ℕ} (hH : 8 ≤ H) (hc : IsFaceThreshold n H)
    {C d : ℝ} (hC : 0 < C) (hK : C ^ 2 ≤ K) (hd : 0 ≤ d)
    (Z : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n)))
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ bondClosure (Fin n))
    (hz : 0 < P.eval μ → lawProb μ Z ≤ C * Real.sqrt d)
    {ν₁ ν₂ : Setoid (Fin 4) → ℝ} (h₁ : ν₁ ∈ bondClosure (Fin 4)) (h₂ : ν₂ ∈ bondClosure (Fin 4))
    (hp : K * d < response (response (P.eval μ / ((H * penaltyScale P : ℕ) : ℝ)) ν₁) ν₂) :
    ∃ ν ∈ bondLaws (Fin n), ν ∈ zeroFace Z ∧ 0 < P.eval ν := by
  let r := P.eval μ / ((H * penaltyScale P : ℕ) : ℝ)
  have hpos := (mul_nonneg (Nat.cast_nonneg K) hd).trans_lt hp
  have hu : 0 < response r ν₁ := input_pos h₂ hpos
  have hr := input_pos h₁ hu
  have hH0 : 0 < H := lt_of_lt_of_le (by decide) hH
  have hr8 : r ≤ 1 / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hH : (8 : ℝ) ≤ H) hr.le).trans
      (rate_mul_le_one hH0 P hμ)
  obtain ⟨hle, hexp⟩ := response_bounds h₁ hr hr8 hu
  have he := (response_bounds h₂ hu (hle.trans hr8) hpos).2
  have hs : (0 : ℝ) < (H * penaltyScale P : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hH0 (penaltyScale_pos P))
  refine hc Z P hμ hr ((hz ((div_pos_iff_of_pos_right hs).mp hr)).trans_lt ?_)
  exact sqrt_error_lt hr hu hC hd hexp ((mul_le_mul_of_nonneg_right hK hd).trans_lt (hp.trans he))

private theorem exists_response {r : ℝ} (hr : 0 < r) :
    ∃ ν ∈ bondLaws (Fin 4), 0 < response r ν := by
  obtain ⟨ν, hν, -, h⟩ := exists_bondLaws_pairMonitor_ratio_lt (show 0 < r / 16 by positivity)
  exact ⟨ν, hν, response_pos_iff.mpr h⟩

private def placement {n : ℕ} (a : Fin n) : Fin 4 → Fin (n + 3) :=
  Fin.cons (Fin.castAdd 3 a) (Fin.natAdd n)

private theorem attach {n : ℕ} (a : Fin n) {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ bondLaws (Fin n))
    {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondLaws (Fin 4)) :
    ∃ ρ ∈ bondLaws (Fin (n + 3)),
      lawComap (Fin.castAdd 3) ρ = μ ∧ lawComap (placement a) ρ = ν := by
  have hdisj (i : Fin n) (j : Fin 3) : Fin.castAdd 3 i ≠ Fin.natAdd n j :=
    fun h => (i.isLt.trans_le (Nat.le_add_right n j.val)).ne (congrArg Fin.val h)
  have hinj : Function.Injective (placement a) :=
    Fin.cons_injective_of_injective (by rintro ⟨j, hj⟩; exact hdisj a j hj.symm)
      (Fin.natAdd_injective 3 n)
  have hmeet : ∀ i j, Fin.castAdd 3 i = placement a j → i = a ∧ j = 0 := by
    intro i j
    cases j using Fin.cases with
    | zero => exact fun h => ⟨Fin.castAdd_injective n 3 h, rfl⟩
    | succ j => exact fun h => (hdisj i j h).elim
  exact ⟨_, lawJoin_mem_bondLaws (lawMap_mem_bondLaws (Fin.castAdd 3) hμ)
    (lawMap_mem_bondLaws (placement a) hν),
    lawComap_lawJoin_single_shared (Fin.castAdd_injective n 3) hinj hmeet
      (sum_eq_one_of_mem_bondClosure (subset_closure hμ))
      (sum_eq_one_of_mem_bondClosure (subset_closure hν))⟩

private theorem exists_placements {n : ℕ} (a : Fin n) :
    ∃ f g : Fin 4 → Fin (n + 6), ∀ μ ∈ bondLaws (Fin n),
      ∀ ν₁ ∈ bondLaws (Fin 4), ∀ ν₂ ∈ bondLaws (Fin 4),
        ∃ ρ ∈ bondLaws (Fin (n + 6)), lawComap (Fin.castAdd 6) ρ = μ ∧
          lawComap f ρ = ν₁ ∧ lawComap g ρ = ν₂ := by
  refine ⟨Fin.castAdd 3 ∘ placement a, placement (Fin.castAdd 3 a), ?_⟩
  intro μ hμ ν₁ h₁ ν₂ h₂
  obtain ⟨σ, hσ, hμ', h₁'⟩ := attach a hμ h₁
  obtain ⟨ρ, hρ, hσ', h₂'⟩ := attach (Fin.castAdd 3 a) hσ h₂
  have he : (Fin.castAdd 6 : Fin n → _) = Fin.castAdd 3 ∘ Fin.castAdd 3 := by
    funext i; exact Fin.ext rfl
  refine ⟨ρ, hρ, ?_, ?_, h₂'⟩
  · rw [he, lawComap_comp, hσ', hμ']
  · rw [lawComap_comp, hσ', h₁']

private theorem exists_coordinates {m : ℕ} (ms : MargSpec m) (f : Fin 4 → Fin m) :
    ∃ X Y : PolyList (MargVar ms), ∀ ρ : Setoid (Fin m) → ℝ,
      X.eval (evalMarg ms ρ) = gain (lawComap f ρ) ∧
      Y.eval (evalMarg ms ρ) = twoAnchorY (lawComap f ρ) 0 2 3 := by
  let p (i j : Fin 4) := PolyList.var (pairVar ms (f i) (f j))
  let x (i : Fin 4) := (p i 1).sub ((p 1 0).mul (p i 0))
  let y := (p 2 3).sub ((p 2 0).mul (p 3 0))
  refine ⟨(x 2).mul (x 3), y, fun ρ => ?_⟩
  simp only [x, y, p, gain, PolyList.eval_mul, PolyList.eval_sub, PolyList.eval_var,
    evalMarg_pairVar, twoAnchorX_def, twoAnchorY_def, connProb_lawComap, and_self]

private theorem clear_scale {s : ℝ} (hs : 0 < s) (p z : ℝ) (ν₁ ν₂ : Setoid (Fin 4) → ℝ) :
    0 < p * (gain ν₁ * gain ν₂) +
      -s * (16 * (twoAnchorY ν₁ 0 2 3 * gain ν₂ + twoAnchorY ν₂ 0 2 3) + z) ↔
      z < response (response (p / s) ν₁) ν₂ := by
  have he : s * (response (response (p / s) ν₁) ν₂ - z) =
      p * (gain ν₁ * gain ν₂) +
        -s * (16 * (twoAnchorY ν₁ 0 2 3 * gain ν₂ + twoAnchorY ν₂ 0 2 3) + z) := by
    unfold response
    rw [mul_sub, mul_sub, ← mul_assoc, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
    ring
  rw [← he, mul_pos_iff_of_pos_left hs, sub_pos]

-- Only the input polynomial and the integer scale vary. All other factors are fixed.
private theorem exists_compiler {n m : ℕ} (ms : MargSpec n) (e : Fin n ↪ Fin m)
    (f g : Fin 4 → Fin m) (D H K : ℕ) (hH : 0 < H) (E : PolyList (MargVar ms)) :
    ∃ (D' : ℕ) (F : PolyList (MargVar ms) → PolyList (MargVar (ms.mapLabels e))),
      Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧ ∀ ρ : Setoid (Fin m) → ℝ,
        0 < (F P).eval (evalMarg (ms.mapLabels e) ρ) ↔
          let μ := lawComap e ρ
          let Q := margToPartPoly ms P
          let r := Q.eval μ / ((H * penaltyScale Q : ℕ) : ℝ)
          K * E.eval (evalMarg ms μ) < response (response r (lawComap f ρ)) (lawComap g ρ) := by
  obtain ⟨X₁, Y₁, h₁⟩ := exists_coordinates (ms.mapLabels e) f
  obtain ⟨X₂, Y₂, h₂⟩ := exists_coordinates (ms.mapLabels e) g
  let A := X₁.mul X₂
  let B := (Y₁.mul X₂ ++ Y₂).smul 16 ++ (E.relabel (liftVar e ms)).smul K
  let S (P : PolyList (MargVar ms)) := H * penaltyScale (margToPartPoly ms P)
  let F (P : PolyList (MargVar ms)) := (P.relabel (liftVar e ms)).mul A ++ B.smul (-(S P : ℤ))
  refine ⟨max (D + A.degree) B.degree, F, ?_, fun P hd => ⟨?_, fun ρ => ?_⟩⟩
  · have hS : Primrec S := Primrec.nat_mul.comp (Primrec.const H)
      (primrec_penaltyScale.comp (primrec_margToPartPoly ms))
    have hl := PolyList.primrec_relabel (Primrec.dom_finite (liftVar e ms))
    exact Primrec.list_append.comp (PolyList.primrec_mul hl (Primrec.const A))
      (PolyList.primrec_smul (Primrec.int_neg.comp (Primrec.int_natCast.comp hS)) (Primrec.const B))
  · dsimp only [F]
    rw [PolyList.degree_append, PolyList.degree_smul]
    apply max_le_max _ le_rfl
    exact (PolyList.degree_mul_le _ _).trans
      (Nat.add_le_add_right ((PolyList.degree_relabel _ _).trans_le hd) _)
  · have hl : evalMarg (ms.mapLabels e) ρ ∘ liftVar e ms = evalMarg ms (lawComap e ρ) :=
      funext (evalMarg_liftVar e ms ρ)
    have hs : (0 : ℝ) < S P := Nat.cast_pos.mpr (Nat.mul_pos hH (penaltyScale_pos _))
    simp only [F, A, B, PolyList.eval_append, PolyList.eval_mul, PolyList.eval_smul,
      PolyList.eval_relabel, hl, (h₁ ρ).1, (h₁ ρ).2, (h₂ ρ).1, (h₂ ρ).2,
      Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, eval_margToPartPoly]
    exact clear_scale hs _ _ _ _

end PairMonitor

open PairMonitor

/-- Two pair monitors turn a bound on the forbidden mass into an exact zero-face test.
A positive input with zero error always extends to a positive output. -/
theorem StepGeom.exists_monitor (G : StepGeom) (D : ℕ) (E : PolyList (MargVar G.msPre))
    (hE : ∀ μ ∈ bondLaws (Fin G.n₀), 0 ≤ E.eval (evalMarg G.msPre μ)) (C : ℝ) (hC : 0 < C) :
    ∃ (D' : ℕ) (F : PolyList (MargVar G.msPre) → PolyList (MargVar G.msOut)),
      Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧
        ((∀ μ ∈ bondLaws (Fin G.n₀), 0 < P.eval (evalMarg G.msPre μ) →
            lawProb μ G.forbiddenEvent ≤ C * Real.sqrt (E.eval (evalMarg G.msPre μ))) →
          IsPosSomewhere G.msOut (F P) →
          ∃ μ ∈ bondLaws (Fin G.n₀), μ ∈ zeroFace G.forbiddenEvent ∧
            0 < P.eval (evalMarg G.msPre μ)) ∧
        ((∃ μ ∈ bondLaws (Fin G.n₀), E.eval (evalMarg G.msPre μ) = 0 ∧
            0 < P.eval (evalMarg G.msPre μ)) → IsPosSomewhere G.msOut (F P)) := by
  have hn : 2 ≤ G.n₀ := (Nat.le_add_left 2 _).trans (Nat.le_add_left _ G.n)
  obtain ⟨H, hH, hc⟩ := exists_face_witness_of_tiny_zeroFace G.n₀ hn
  have hH0 : 0 < H := lt_of_lt_of_le (by decide) hH
  obtain ⟨K, hK⟩ := exists_nat_gt (C ^ 2)
  obtain ⟨f, g, hglue⟩ := exists_placements G.r₀
  obtain ⟨D', F, hF, htest⟩ := exists_compiler G.msPre G.preEmb f g D H K hH0 E
  refine ⟨D', F, hF, fun P hd => ?_⟩
  obtain ⟨hd', he⟩ := htest P hd
  refine ⟨hd', ?_, ?_⟩
  · rintro hz ⟨ρ, hρ, hp⟩
    have hμ := lawComap_mem_bondLaws G.preEmb hρ
    have h := recover hH hc hC hK.le (hE _ hμ) G.forbiddenEvent (margToPartPoly G.msPre P)
      (subset_closure hμ) (by rw [eval_margToPartPoly]; exact hz _ hμ)
      (lawComap_mem_bondClosure f (subset_closure hρ))
      (lawComap_mem_bondClosure g (subset_closure hρ)) ((he ρ).mp hp)
    simpa only [eval_margToPartPoly] using h
  · rintro ⟨μ, hμ, hz, hp⟩
    let Q := margToPartPoly G.msPre P
    have hr : 0 < Q.eval μ / ((H * penaltyScale Q : ℕ) : ℝ) :=
      div_pos (by simpa only [Q, eval_margToPartPoly] using hp)
        (Nat.cast_pos.mpr (Nat.mul_pos hH0 (penaltyScale_pos Q)))
    obtain ⟨ν₁, h₁, hp₁⟩ := exists_response hr
    obtain ⟨ν₂, h₂, hp₂⟩ := exists_response hp₁
    obtain ⟨ρ, hρ, hμ', hf, hg⟩ := hglue μ hμ ν₁ h₁ ν₂ h₂
    refine ⟨ρ, hρ, (he ρ).mpr ?_⟩
    dsimp only
    rw [show lawComap G.preEmb ρ = μ from hμ', hf, hg, hz, mul_zero]
    exact hp₂

end Percolation.BondPair
