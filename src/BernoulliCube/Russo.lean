/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Influence
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Russo's formula at a common bias, and the mean value theorem

See `GUIDE.md`, section 20. For a common bias `u` of all coordinates, the derivative of `u ↦ E_u Φ`
is the total influence (`hasDerivAt_bernExp_const`). By the mean value theorem, functions `fᵢ` with
`fᵢ ≤ Dᵢ Φ` satisfy `∑ᵢ E_u fᵢ ≤ (E_h Φ - E_l Φ) / (h - l)` at some level `u` between `l` and `h`:

* `exists_mem_Ioo_sum_bernExp_le_slope`: one potential `Φ`;
* `exists_mem_Ioo_mul_sum_bernExp_le`: the slope against a second function `g` of the level, by
  Cauchy's mean value theorem, and `exists_mem_Ioo_sum_bernExp_div_le` for `g u = -(c - u) ^ 2`;
* `exists_mem_Ioo_mul_sum_bernProb_le_slope`: events, `R ∑ᵢ P_u(Aᵢ)` for `R · 1_{Aᵢ} ≤ Dᵢ Φ`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Russo's formula at a common bias**: the derivative of `u ↦ E_u Φ` is the total influence. -/
theorem hasDerivAt_bernExp_const (Φ : (ι → Bool) → ℝ) (u : ℝ) :
    HasDerivAt (fun v => bernExp (fun _ => v) Φ) (∑ i, influence (fun _ => u) Φ i) u := by
  simpa only [one_mul] using hasDerivAt_bernExp (p := fun s _ => s) (p' := fun _ => 1) (t := u)
    (fun _ => hasDerivAt_id u) Φ

/-- **Russo's formula and Cauchy's mean value theorem.** Let `fᵢ ≤ Dᵢ Φ` pointwise for every
coordinate `i`, let `0 ≤ l < h ≤ 1`, and let `g` be differentiable with `g l ≤ g h`. Then some
`u ∈ (l, h)` has `(g h - g l) ∑ᵢ E_u fᵢ ≤ (E_h Φ - E_l Φ) g' u`. -/
theorem exists_mem_Ioo_mul_sum_bernExp_le {f : ι → (ι → Bool) → ℝ} {Φ : (ι → Bool) → ℝ}
    (hf : ∀ i x, f i x ≤ coordDeriv Φ i x) {l h : ℝ} (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1)
    {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (hgl : g l ≤ g h) :
    ∃ u ∈ Set.Ioo l h, (g h - g l) * ∑ i, bernExp (fun _ => u) (f i) ≤
      (bernExp (fun _ => h) Φ - bernExp (fun _ => l) Φ) * g' u := by
  obtain ⟨u, hu, hslope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hlh
    (fun u _ => (hasDerivAt_bernExp_const Φ u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_bernExp_const Φ u) g g'
    (fun u _ => (hg u).continuousAt.continuousWithinAt) fun u _ => hg u
  have hp : IsBias fun _ : ι => u := fun _ => ⟨hl.trans hu.1.le, hu.2.le.trans hh⟩
  exact ⟨u, hu, (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bernExp_mono hp (hf i))
    (sub_nonneg.2 hgl)).trans hslope.le⟩

/-- **Russo's formula and the mean value theorem.** If `fᵢ ≤ Dᵢ Φ` pointwise for every coordinate
`i`, then for `0 ≤ l < h ≤ 1` some `u ∈ (l, h)` has `∑ᵢ E_u fᵢ ≤ (E_h Φ - E_l Φ) / (h - l)`. -/
theorem exists_mem_Ioo_sum_bernExp_le_slope {f : ι → (ι → Bool) → ℝ} {Φ : (ι → Bool) → ℝ}
    (hf : ∀ i x, f i x ≤ coordDeriv Φ i x) {l h : ℝ} (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1) :
    ∃ u ∈ Set.Ioo l h, ∑ i, bernExp (fun _ => u) (f i) ≤
      (bernExp (fun _ => h) Φ - bernExp (fun _ => l) Φ) / (h - l) := by
  obtain ⟨u, hu, h⟩ := exists_mem_Ioo_mul_sum_bernExp_le hf hl hlh hh hasDerivAt_id hlh.le
  exact ⟨u, hu, (le_div_iff₀' (sub_pos.2 hlh)).2 (h.trans_eq (mul_one _))⟩

/-- **The slope against the square of the distance to a level** `c ≤ 1` above the window: if
`fᵢ ≤ Dᵢ Φ` pointwise, then for `0 ≤ l < h < c` some `u ∈ (l, h)` has
`∑ᵢ E_u fᵢ / (c - u) ≤ 2 (E_h Φ - E_l Φ) / ((c - l) ^ 2 - (c - h) ^ 2)`. -/
theorem exists_mem_Ioo_sum_bernExp_div_le {f : ι → (ι → Bool) → ℝ} {Φ : (ι → Bool) → ℝ}
    (hf : ∀ i x, f i x ≤ coordDeriv Φ i x) {l h c : ℝ} (hl : 0 ≤ l) (hlh : l < h) (hhc : h < c)
    (hc : c ≤ 1) :
    ∃ u ∈ Set.Ioo l h, (∑ i, bernExp (fun _ => u) (f i)) / (c - u) ≤
      2 * (bernExp (fun _ => h) Φ - bernExp (fun _ => l) Φ) / ((c - l) ^ 2 - (c - h) ^ 2) := by
  have hg : ∀ u, HasDerivAt (fun u => -(c - u) ^ 2) (2 * (c - u)) u := fun u =>
    ((((hasDerivAt_id' u).const_sub c).pow 2).neg).congr_deriv (by ring)
  have hpos : 0 < (c - l) ^ 2 - (c - h) ^ 2 := by nlinarith
  obtain ⟨u, hu, h⟩ := exists_mem_Ioo_mul_sum_bernExp_le hf hl hlh (hhc.le.trans hc) hg
    (by linarith)
  refine ⟨u, hu, (div_le_div_iff₀ (sub_pos.2 (hu.2.trans hhc)) hpos).2 ?_⟩
  linarith

/-- **Russo's formula and the mean value theorem for events**: if `R · 1_{Aᵢ} ≤ Dᵢ Φ` pointwise,
some `u ∈ (l, h)` has `R ∑ᵢ P_u(Aᵢ) ≤ (E_h Φ - E_l Φ) / (h - l)`. -/
theorem exists_mem_Ioo_mul_sum_bernProb_le_slope {A : ι → Set (ι → Bool)} {R : ℝ}
    {Φ : (ι → Bool) → ℝ} (hΦ : ∀ i x, R * (A i).indicator 1 x ≤ coordDeriv Φ i x) {l h : ℝ}
    (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1) :
    ∃ u ∈ Set.Ioo l h, R * ∑ i, bernProb (fun _ => u) (A i) ≤
      (bernExp (fun _ => h) Φ - bernExp (fun _ => l) Φ) / (h - l) := by
  simpa only [mul_sum, bernProb_def, bernExp_const_mul] using
    exists_mem_Ioo_sum_bernExp_le_slope hΦ hl hlh hh

end BernoulliCube
