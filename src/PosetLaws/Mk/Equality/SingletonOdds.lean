/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.IntervalCubic

/-!
# A coordinate with a color of its own

Let `f` satisfy the two-sided cubic bounds, and let the coordinate `e` alone have the color `i`.
Then switching `e` on leads the values `⊥` and `i` to `i` and all others to `⊤`
(`CubicBounds.update_true_eq`). So the law at the bias `u` of `e` is a move of the law at the bias
`0` (`CubicBounds.readingLaw_update`), and the balance `o H - e₃` along this move is
`(1 - u)² (D + u e₃')`, where `D` is the balance at `u = 0` and `e₃'` is `e₃` without the color `i`.

If `⊥` is more probable than `⊤` at `u = 0`, then `D ≥ 0`, and for some `0 < u < 1` the two poles
have the same mass. There the balance vanishes, so `D = 0` and `e₃' = 0`, and the balance vanishes
for all `u` (`CubicBounds.balance_eq_zero`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k} {e : ι} {i : Fin k}

/-- If the coordinate `e` alone has the color `i`, then switching it on leads `⊥` and `i` to `i`,
and all other values to `⊤`. -/
theorem CubicBounds.update_true_eq (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (he : f (onesPoint {e}) = .atom i) (x : ι → Bool) :
    f (Function.update x e true) =
      if f (Function.update x e false) ≤ .atom i then .atom i else .top := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, onesPoint S = Function.update x e false :=
    ⟨_, (openSetEquiv ι).symm_apply_apply _⟩
  have hS' : onesPoint (insert e S) = Function.update x e true := funext fun a => by
    by_cases ha : a = e
    · simp [ha]
    · simpa [ha] using congrFun hS a
  have hge (X : Finset ι) (hX : e ∈ X) : .atom i ≤ f (onesPoint X) :=
    he ▸ hf (monotone_onesPoint (singleton_subset_iff.2 hX))
  have hge' := hge _ (mem_insert_self e S)
  rw [← hS', ← hS]
  split_ifs with hx
  · refine ((atom_le_iff i _).1 hge').resolve_right
      (h.ne_top_of_forall (empty_subset _) h0 (c := i) fun X j _ hXT hX => ?_)
    by_cases heX : e ∈ X
    · exact ((atom_le_atom_iff i j).1 (hX ▸ hge X heX)).symm
    · exact (atom_le_atom_iff j i).1 ((hX ▸ hf (monotone_onesPoint
        ((subset_insert_iff_of_notMem heX).1 hXT))).trans hx)
  · exact eq_top_of_le_of_atom_le (hf (monotone_onesPoint (subset_insert e S))) hge'
      (fun hb => hx (hb ▸ bot_le)) fun ha => hx ha.le

/-- The expectation at the bias `u` of the coordinate `e`, as a mixture of the function at the bias
`0` and the function with `e` switched on. -/
private theorem bernExp_update_eq_mix (p : ι → ℝ) (g : (ι → Bool) → ℝ) (e : ι) (u : ℝ) :
    bernExp (Function.update p e u) g = (1 - u) * bernExp (Function.update p e 0) g +
      u * bernExp (Function.update p e 0) fun x => g (Function.update x e true) := by
  rw [bernExp_update_bias_eq p g e u, bernExp_update_bias_eq p g e 0, bernExp_update_bias,
    influence_eq_sub]
  ring

/-- The law at the bias `u` of the coordinate `e`, compared with the law at the bias `0`. -/
theorem CubicBounds.readingLaw_update (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (he : f (onesPoint {e}) = .atom i) (p : ι → ℝ) (u : ℝ) :
    let ν := readingLaw (Function.update p e 0) f
    let μ := readingLaw (Function.update p e u) f
    μ .bot = (1 - u) * ν .bot ∧ μ (.atom i) = ν (.atom i) + u * ν .bot ∧
      (∀ j ≠ i, μ (.atom j) = (1 - u) * ν (.atom j)) ∧
      μ .top = ν .top + u * Mk.e 1 (Function.update ν (.atom i) 0) := by
  intro ν μ
  -- the law `ρ` with `e` switched on
  let g (v : Mk k) : Mk k := if v ≤ .atom i then .atom i else .top
  let ρ : Mk k → ℝ := readingLaw (Function.update p e 0) fun x => f (Function.update x e true)
  have hμ (v : Mk k) : μ v = (1 - u) * ν v + u * ρ v :=
    bernExp_update_eq_mix p (fun x => if f x = v then 1 else 0) e u
  have hρ (v : Mk k) : ρ v = readingLaw (Function.update p e 0) (fun x => g (f x)) v := by
    have h1 := bernExp_split (Function.update p e 0) (fun x => if g (f x) = v then (1 : ℝ) else 0) e
    simp only [Function.update_self, zero_mul, sub_zero, one_mul, zero_add] at h1
    simp only [ρ, readingLaw, h.update_true_eq hf h0 he, h1, g]
  have hρ0 {v : Mk k} (hv : ∀ x, g x ≠ v) : ρ v = 0 := by
    rw [hρ]
    exact (bernExp_congr _ fun x => ite_eq_right (hv _)).trans (bernExp_const _ 0)
  have hbot : ρ .bot = 0 := hρ0 fun v => by dsimp only [g]; split_ifs <;> simp
  have hj (j : Fin k) (hji : j ≠ i) : ρ (.atom j) = 0 :=
    hρ0 fun v => by dsimp only [g]; split_ifs <;> simp [hji.symm]
  have hi : ρ (.atom i) = ν .bot + ν (.atom i) := by
    rw [hρ, readingLaw_bot_add_atom]
    exact bernExp_congr _ fun x => if_congr (by dsimp only [g]; split_ifs with hx <;> simp [hx])
      rfl rfl
  have htop : ρ .top = ν .top + Mk.e 1 (Function.update ν (.atom i) 0) := by
    have h1 : ∑ v, ρ v = 1 := sum_readingLaw_eq_one _ _
    have h2 : ∑ v, ν v = 1 := sum_readingLaw_eq_one _ _
    rw [sum_univ_mk, hbot, sum_eq_single i (fun j _ => hj j) (by simp), hi] at h1
    rw [sum_univ_mk, ← e_one, e_succ_eq_add ν i 0, e_zero] at h2
    linarith
  refine ⟨?_, ?_, fun j hji => ?_, ?_⟩
  · rw [hμ, hbot, mul_zero, add_zero]
  · rw [hμ, hi]; ring
  · rw [hμ, hj j hji, mul_zero, add_zero]
  · rw [hμ, htop]; ring

/-- **The balance vanishes.** Let the coordinate `e` alone have the color `i`, and let `⊥` be more
probable than `⊤` when `e` is off. Then `o H = e₃`, and `e₃` without the color `i` vanishes when `e`
is off. -/
theorem CubicBounds.balance_eq_zero (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top)
    (he : f (onesPoint {e}) = .atom i) {p : ι → ℝ} (hp : FullSupport p)
    (hlt : readingLaw (Function.update p e 0) f .top <
      readingLaw (Function.update p e 0) f .bot) :
    readingLaw p f .bot * Mk.H (readingLaw p f) = Mk.e 3 (readingLaw p f) ∧
      Mk.e 3 (Function.update (readingLaw (Function.update p e 0) f) (.atom i) 0) = 0 := by
  have hq : IsBias (Function.update p e 0) := hp.isBias.update e ⟨le_rfl, zero_le_one⟩
  have hbal (u : ℝ) := by
    obtain ⟨hb, hi, hj, ht⟩ := h.readingLaw_update hf h0 he p u
    exact balance_of_move hb hi hj ht
  have hpoles (u : ℝ) := h.readingLaw_update hf h0 he p u
  have hD := (h _ hq).2
  have hpos (X : Finset ι) (hX : e ∉ X) :
      0 < readingLaw (Function.update p e 0) f (f (onesPoint X)) :=
    readingLaw_pos_of_onesPoint hq fun a => by
      by_cases ha : a = e
      · simp [ha, hX]
      · simp [ha, (hp a).1.ne', (hp a).2.ne]
  have hnonneg := readingLaw_nonneg hq f
  generalize readingLaw (Function.update p e 0) f = ν at *
  set ν' := Function.update ν (.atom i) 0
  have hν' (v : Mk k) : 0 ≤ ν' v := by
    dsimp only [ν']
    rw [Function.update_apply]
    split_ifs
    exacts [le_rfl, hnonneg v]
  rw [max_eq_left hlt.le, ← sub_nonneg] at hD
  have he1 := e_nonneg hν' 1
  have he3 := e_nonneg hν' 3
  -- all coordinates but `e` have a value that switching on `e` leads to the top
  have hs : 0 < ν .top + Mk.e 1 ν' := by
    have hX := h.update_true_eq hf h0 he (onesPoint (univ.erase e))
    have hon : Function.update (onesPoint (univ.erase e)) e true = onesPoint univ :=
      funext fun a => by by_cases ha : a = e <;> simp [ha]
    have hoff : Function.update (onesPoint (univ.erase e)) e false = onesPoint (univ.erase e) :=
      funext fun a => by by_cases ha : a = e <;> simp [ha]
    rw [hon, hoff, h1] at hX
    have hpX := hpos _ (notMem_erase e univ)
    cases hv : f (onesPoint (univ.erase e)) with
    | bot => simp [hv, Mk.le_def] at hX
    | top => exact add_pos_of_pos_of_nonneg (hv ▸ hpX) he1
    | atom j =>
      have hji : j ≠ i := fun hji => by simp [hv, hji] at hX
      have hle : ν' (.atom j) ≤ Mk.e 1 ν' := by
        rw [e_one]
        exact single_le_sum (fun l _ => hν' (.atom l)) (mem_univ j)
      rw [show ν' (.atom j) = ν (.atom j) from
        Function.update_of_ne (by simpa using hji) 0 ν] at hle
      exact add_pos_of_nonneg_of_pos (hnonneg _) ((hv ▸ hpX).trans_le hle)
  -- the bias of `e` at which the poles have the same mass
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (1 - u) * ν .bot = ν .top + u * Mk.e 1 ν' := by
    have hden : 0 < ν .bot + Mk.e 1 ν' :=
      add_pos_of_pos_of_nonneg ((hnonneg _).trans_lt hlt) he1
    refine ⟨(ν .bot - ν .top) / (ν .bot + Mk.e 1 ν'), div_pos (sub_pos.2 hlt) hden,
      (div_lt_one hden).2 (by linarith), ?_⟩
    field_simp
    ring
  have hmid := h _ (hp.isBias.update e ⟨hu0.le, hu1.le⟩)
  rw [(hpoles u).2.2.2, ← hu, ← (hpoles u).1, min_self, max_self] at hmid
  have hzero := hbal u
  rw [sub_eq_zero.2 (hmid.1.antisymm hmid.2), eq_comm, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (sub_pos.2 hu1).ne'),
    add_eq_zero_iff_of_nonneg hD (mul_nonneg hu0.le he3), mul_eq_zero,
    or_iff_right hu0.ne'] at hzero
  have hp' := hbal (p e)
  rw [Function.update_eq_self, hzero.1, hzero.2, mul_zero, add_zero, mul_zero] at hp'
  exact ⟨sub_eq_zero.1 hp', hzero.2⟩

end PosetLaws.Mk
