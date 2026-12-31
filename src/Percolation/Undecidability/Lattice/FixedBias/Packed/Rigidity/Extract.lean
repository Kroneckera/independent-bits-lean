/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Eval

/-!
# Recovering the unit steps

Translate the accepted placements to the origin. Extract the inequalities for the
station readings and pass to a subsequence with fixed signed unit steps.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Positivity on each finite box forces a sequence of vanishing readings to escape. -/
theorem tendsto_supNorm_of_kernel_tendsto_zero (E : KernelExpansion d K) {x : ℕ → Site d}
    (hx : Tendsto (fun n => K (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => supNorm (x n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  have hne : (box d R).Nonempty := ⟨0, by simp⟩
  obtain ⟨z0, hz0_mem, hz0_min⟩ := Finset.exists_min_image (box d R) K hne
  have hpos : 0 < K z0 := E.pos z0
  have hev := hx.eventually (gt_mem_nhds hpos)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : x n ∈ box d R := mem_box.2 hlt.le
  linarith [hz0_min (x n) hmem, hN n hn]

/-- A sequence in a finite type has a constant subsequence. -/
private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, f (φ n) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have ha' : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.1 ha
  have hstep : ∀ k : ℕ, ∃ m, k < m ∧ f m = a := fun k => by
    obtain ⟨m, hm, hkm⟩ := ha'.exists_gt k
    exact ⟨m, hkm, hm⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    fun _ prev => Classical.choose (hstep prev)
  refine ⟨a, φ, strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (φ n))).1,
    fun n => ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hstep 0)).2
  | succ n => exact (Classical.choose_spec (hstep (φ n))).2

/-- An injection of station indices into coordinate axes can be straightened by a permutation. -/
theorem exists_perm_of_inj {r : ℕ} (hrd : r ≤ d) (k : Fin r → Fin d)
    (hk : Function.Injective k) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i : Fin r, σ (k i) = (i.castLE hrd) := by
  classical
  let S : Set (Fin d) := Set.range k
  let T : Set (Fin d) := {a : Fin d | a.val < r}
  let e1 : S ≃ T :=
    (Equiv.ofInjective k hk).symm.trans
      ⟨fun i => ⟨(i.castLE hrd), i.isLt⟩, fun a => ⟨a.val.val, a.property⟩,
       fun _ => rfl, fun _ => rfl⟩
  have hcardS : Fintype.card {a : Fin d // a ∈ S} = r := by
    change Fintype.card S = r
    rw [Fintype.card_congr (Equiv.ofInjective k hk).symm, Fintype.card_fin]
  have hcardT : Fintype.card {a : Fin d // a ∈ T} = r := by
    change Fintype.card T = r
    rw [Fintype.card_congr e1.symm]
    exact hcardS
  have hcard_compl : Fintype.card (Sᶜ : Set (Fin d)) = Fintype.card (Tᶜ : Set (Fin d)) := by
    have h1 := Fintype.card_subtype_compl (p := fun a : Fin d => a ∈ S)
    have h2 := Fintype.card_subtype_compl (p := fun a : Fin d => a ∈ T)
    change Fintype.card {a : Fin d // a ∉ S} = Fintype.card {a : Fin d // a ∉ T}
    omega
  let e2 : (Sᶜ : Set (Fin d)) ≃ (Tᶜ : Set (Fin d)) := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl T))
  refine ⟨σ, fun i => ?_⟩
  have hmem : k i ∈ S := ⟨i, rfl⟩
  have heq : (Equiv.Set.sumCompl S).symm (k i) = Sum.inl ⟨k i, hmem⟩ :=
    (Equiv.Set.sumCompl S).symm_apply_eq.2 rfl
  simp only [σ, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.Set.sumCompl_apply_inl]
  have hinj : (Equiv.ofInjective k hk).symm ⟨k i, hmem⟩ = i :=
    (Equiv.ofInjective k hk).symm_apply_apply i
  simp [e1, hinj]

/-- The unit gap identifies any displacement sufficiently close in value to a unit step. -/
private lemma exists_signed_step_of_kernel_close (hd : 2 ≤ d) (E : KernelExpansion d K) {v : Site d}
    (hv : |K v - K (step (axis₀ hd))| < E.unitGap) :
    ∃ (k : Fin d) (s : ℤˣ), v = (s : ℤ) • step k := by
  by_contra h
  push Not at h
  have hnon : ∀ j : Fin d, v ≠ step j ∧ v ≠ -step j := fun j =>
    ⟨fun hj => h j 1 (by simp [hj]), fun hj => h j (-1) (by simp [hj])⟩
  linarith [E.unitGap_le (axis₀ hd) v hnon]

/-- A residual bounded by reciprocal precision has the same limit as its target. -/
theorem tendsto_of_prec_mul_lt_one {m a c : ℕ → ℝ} {L : ℝ}
    (hm : Tendsto m atTop atTop) (hc : Tendsto c atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, |m n * (a n - c n)| < 1) :
    Tendsto a atTop (𝓝 L) := by
  have hdiff : Tendsto (fun n => a n - c n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hm)
    filter_upwards [h, hm.eventually_gt_atTop 0] with n hn hmp
    rw [abs_mul, abs_of_pos hmp] at hn
    rw [Real.norm_eq_abs, Function.comp_apply, inv_eq_one_div]
    exact (lt_div_iff₀' hmp).2 hn |>.le
  simpa only [zero_add, sub_add_cancel] using hdiff.add hc

/-- Read off the unit, reference and normalized response inequalities. -/
theorem accepts_group1_extract (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    {param : PackedParam} {x : ℕ → Site d}
    (hacc : Accepts (group1Tests param r) (pairReadingK K x)) :
    (∀ i < r, |(param.prec : ℝ) *
      (K (x (zLabel r i) - x (yLabel (basePerm r i))) - (param.unitApprox : ℝ))| < 1) ∧
    (∀ i < r, |(param.prec : ℝ) * (qForm r i 0).eval (pairReadingK K x)| < 1) ∧
    (∀ i < r, (sForm r).eval (pairReadingK K x) ≠ 0 ∧ |(param.prec : ℝ) *
      ((qForm r i 0).eval (pairReadingK K x) / (sForm r).eval (pairReadingK K x) -
        (param.ratioApprox : ℝ))| < 1) ∧
    (r = 3 →
      |(param.prec : ℝ) *
        (K (x (zStarLabel r) - x (yLabel 0)) - (param.unitApprox : ℝ))| < 1 ∧
      |(param.prec : ℝ) * (qStarForm r 0).eval (pairReadingK K x)| < 1 ∧
      |(param.prec : ℝ) * ((qStarForm r 0).eval (pairReadingK K x) /
        (sForm r).eval (pairReadingK K x) - (param.ratioApprox : ℝ))| < 1) := by
  let ν := pairReadingK K x
  have hmem_main : ∀ i < r, ∀ u ∈
      [RatForm.const (param.prec : ℚ) *
        (pairVar (yLabel (basePerm r i)) (zLabel r i) - .const param.unitApprox),
       RatForm.const (param.prec : ℚ) * qForm r i 0,
       RatForm.const (param.prec : ℚ) * (qForm r i 0 / sForm r - .const param.ratioApprox)],
      u ∈ group1Tests param r := fun i hi u hu =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hu⟩)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h3 => ?_⟩
  · have hlt := hacc.abs_eval_lt_one (hmem_main i hi _ List.mem_cons_self)
    have hne : yLabel (basePerm r i) ≠ zLabel r i := by
      unfold yLabel zLabel; have := basePerm_lt hr hi; omega
    rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
      eval_pairVar_of_ne E hne, Rat.cast_natCast] at hlt
  · have hlt := hacc.abs_eval_lt_one
      (hmem_main i hi _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast] at hlt
  · have hmem := hmem_main i hi _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hdef := hacc.defined hmem
    have hlt := hacc.abs_eval_lt_one hmem
    simp only [RatForm.defined_mul, RatForm.defined_const, RatForm.defined_sub,
      RatForm.defined_div, true_and, and_true] at hdef
    have hdiv_d : (qForm r i 0 / sForm r).Defined ν := RatForm.defined_div.2 hdef
    refine ⟨hdef.2.2, ?_⟩
    rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hdiv_d, RatForm.eval_div,
      Rat.cast_natCast] at hlt
  · have hmem_ex : ∀ u ∈
        [RatForm.const (param.prec : ℚ) *
          (pairVar (yLabel 0) (zStarLabel r) - .const param.unitApprox),
         RatForm.const (param.prec : ℚ) * qStarForm r 0,
         RatForm.const (param.prec : ℚ) *
          (qStarForm r 0 / sForm r - .const param.ratioApprox)],
        u ∈ group1Tests param r := fun u hu => by
      subst h3; unfold group1Tests; exact List.mem_append_right _ (by simp [hu])
    refine ⟨?_, ?_, ?_⟩
    · have hlt := hacc.abs_eval_lt_one (hmem_ex _ List.mem_cons_self)
      have hne : yLabel 0 ≠ zStarLabel r := by unfold yLabel zStarLabel; omega
      rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
        eval_pairVar_of_ne E hne, Rat.cast_natCast] at hlt
    · have hlt := hacc.abs_eval_lt_one (hmem_ex _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rwa [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast] at hlt
    · have hmem := hmem_ex _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hdef := hacc.defined hmem
      have hlt := hacc.abs_eval_lt_one hmem
      simp only [RatForm.defined_mul, RatForm.defined_const, RatForm.defined_sub,
        RatForm.defined_div, true_and, and_true] at hdef
      have hdiv_d : (qStarForm r 0 / sForm r).Defined ν := RatForm.defined_div.2 hdef
      rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hdiv_d, RatForm.eval_div,
        Rat.cast_natCast] at hlt

/-- Read off the station-weight and cross-response inequalities. -/
theorem accepts_group2_extract (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    {param : PackedParam} (hC : 0 < param.crossScale) {x : ℕ → Site d}
    (hacc : Accepts (group2Tests param r) (pairReadingK K x)) :
    (∀ i < r, |(param.prec : ℝ) * K (x (yLabel i) - x 0)| < 1) ∧
    (∀ i < r, |(param.prec : ℝ) *
      (K (x (yLabel i) - x 0) / K (x (yLabel 0) - x 0) - 1)| < 1) ∧
    (∀ i < r, ∀ j < r, i ≠ j → |(param.prec : ℝ) *
      (K (x (yLabel j) - x (yLabel i)) / K (x (yLabel 0) - x 0))| < 1) ∧
    (∀ i < r, |(param.prec : ℝ) *
      ((wForm r i i).eval (pairReadingK K x) - (param.diagWApprox : ℝ))| < 1) ∧
    (∀ i < r, ∀ j < r, j ≠ basePerm r i → j ≠ i →
      |(param.prec : ℝ) * ((wForm r i j).eval (pairReadingK K x) - 1)| < 1 ∧
      |(wForm r i j).eval (pairReadingK K x) - 1| <
        (param.crossScale : ℝ) * |(sForm r).eval (pairReadingK K x)|) ∧
    (r = 3 →
      |(param.prec : ℝ) *
        ((wStarForm r 1).eval (pairReadingK K x) - (param.diagWApprox : ℝ))| < 1 ∧
      |(param.prec : ℝ) * ((wStarForm r 2).eval (pairReadingK K x) - 1)| < 1 ∧
      |(wStarForm r 2).eval (pairReadingK K x) - 1| <
        (param.crossScale : ℝ) * |(sForm r).eval (pairReadingK K x)|) := by
  let ν := pairReadingK K x
  have hC_pos : (0 : ℝ) < param.crossScale := Nat.cast_pos.2 hC
  have ha_sub : Accepts (((List.range r).flatMap fun i =>
      [.const (param.prec : ℚ) * aForm i, .const (param.prec : ℚ) * (aForm i / aForm 0 - 1)])) ν :=
    hacc.left.left.left
  have hc_sub : Accepts ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
      if i = j then [] else [.const (param.prec : ℚ) * (pairVar (yLabel i) (yLabel j) / aForm 0)])
      ν := hacc.left.left.right
  have hw_sub : Accepts ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
      if j = basePerm r i then []
      else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
      else [.const (param.prec : ℚ) * (wForm r i j - 1),
        (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]) ν := hacc.left.right
  have hwx_sub : Accepts (if r = 3 then
      [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
       .const (param.prec : ℚ) * (wStarForm r 2 - 1),
       (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)] else []) ν := hacc.right
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_,
    fun i hi j hj hjb hji => ?_, fun h3 => ?_⟩
  · have hlt := ha_sub.abs_eval_lt_one
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩)
    rwa [RatForm.eval_mul, RatForm.eval_const, eval_aForm E, Rat.cast_natCast] at hlt
  · have hlt := ha_sub.abs_eval_lt_one
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hd : (aForm i / aForm 0).Defined ν :=
      RatForm.defined_div.2 ⟨defined_aForm x i, defined_aForm x 0, by
        rw [eval_aForm E]; exact (E.pos _).ne'⟩
    rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_one hd, RatForm.eval_div,
      eval_aForm E, eval_aForm E, Rat.cast_natCast] at hlt
  · have hlt := hc_sub.abs_eval_lt_one
      (r := .const (param.prec : ℚ) * (pairVar (yLabel i) (yLabel j) / aForm 0))
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp [hij]⟩⟩)
    have hne : yLabel i ≠ yLabel j := by unfold yLabel; omega
    rwa [RatForm.eval_mul, RatForm.eval_const, RatForm.eval_div, eval_pairVar_of_ne E hne,
      eval_aForm E, Rat.cast_natCast] at hlt
  · have hbp : i ≠ basePerm r i := (basePerm_ne hi).symm
    have hlt := hw_sub.abs_eval_lt_one
      (r := .const (param.prec : ℚ) * (wForm r i i - .const param.diagWApprox))
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp [hbp]⟩⟩)
    rwa [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_wForm E x hbp),
      Rat.cast_natCast] at hlt
  · have hlt1 := hw_sub.abs_eval_lt_one
      (r := .const (param.prec : ℚ) * (wForm r i j - 1))
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp [hjb, hji]⟩⟩)
    have hmem2 : (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r) ∈
        ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
          if j = basePerm r i then []
          else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
          else [.const (param.prec : ℚ) * (wForm r i j - 1),
            (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]) :=
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
        by simp [hjb, hji]⟩⟩
    have hlt2 := hw_sub.abs_eval_lt_one hmem2
    have hdef2 := hw_sub.defined hmem2
    simp only [RatForm.defined_div, RatForm.defined_mul, RatForm.defined_const, RatForm.eval_mul,
      RatForm.eval_const, Rat.cast_natCast] at hdef2
    have hs_ne : (sForm r).eval ν ≠ 0 := right_ne_zero_of_mul hdef2.2.2
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_one (defined_wForm E x hjb),
      Rat.cast_natCast] at hlt1
    rw [RatForm.eval_div, eval_sub_one (defined_wForm E x hjb), RatForm.eval_mul,
      RatForm.eval_const,
      Rat.cast_natCast, abs_div, abs_mul, abs_of_pos hC_pos] at hlt2
    exact ⟨hlt1, by rwa [div_lt_one (mul_pos hC_pos (abs_pos.2 hs_ne))] at hlt2⟩
  · subst h3
    simp only [↓reduceIte] at hwx_sub
    have hlt1 := hwx_sub.abs_eval_lt_one List.mem_cons_self
    have hlt2 := hwx_sub.abs_eval_lt_one (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem3 : (wStarForm 3 2 - 1) / (.const (param.crossScale : ℚ) * sForm 3) ∈
        ([.const (param.prec : ℚ) * (wStarForm 3 1 - .const param.diagWApprox),
          .const (param.prec : ℚ) * (wStarForm 3 2 - 1),
          (wStarForm 3 2 - 1) / (.const (param.crossScale : ℚ) * sForm 3)] :
          List (RatForm (ℕ × ℕ))) := by simp
    have hlt3 := hwx_sub.abs_eval_lt_one hmem3
    have hdef3 := hwx_sub.defined hmem3
    simp only [RatForm.defined_div, RatForm.defined_mul, RatForm.defined_const, RatForm.eval_mul,
      RatForm.eval_const, Rat.cast_natCast] at hdef3
    have hs_ne : (sForm 3).eval ν ≠ 0 := right_ne_zero_of_mul hdef3.2.2
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_wStarForm E x (by omega)),
      Rat.cast_natCast] at hlt1
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_one (defined_wStarForm E x (by omega)),
      Rat.cast_natCast] at hlt2
    rw [RatForm.eval_div, eval_sub_one (defined_wStarForm E x (by omega)), RatForm.eval_mul,
      RatForm.eval_const, Rat.cast_natCast, abs_div, abs_mul, abs_of_pos hC_pos] at hlt3
    exact ⟨hlt1, hlt2, by rwa [div_lt_one (mul_pos hC_pos (abs_pos.2 hs_ne))] at hlt3⟩

/-- Extract the upper and lower power comparisons from the box tests. -/
theorem accepts_group3_brackets_extract (E : KernelExpansion d K) {r : ℕ}
    (hlt : r < d) {param : PackedParam} {x : ℕ → Site d}
    (hacc : Accepts ((group3Tests param d r).take 2) (pairReadingK K x)) :
    K (x (yLabel 1) - x (yLabel 0)) ^ param.rhoDen <
        K (x (yLabel 0) - x 0) ^ param.rhoNumLo ∧
      K (x (yLabel 0) - x 0) ^ param.rhoNumHi <
        K (x (yLabel 1) - x (yLabel 0)) ^ param.rhoDen := by
  have htake : (group3Tests param d r).take 2 =
      [pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen / aForm 0 ^ param.rhoNumLo,
       aForm 0 ^ param.rhoNumHi / pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen] := by
    unfold group3Tests; simp [hlt, boxTests]
  rw [htake] at hacc
  have hy01 : yLabel 0 ≠ yLabel 1 := by unfold yLabel; omega
  have h1 := hacc.abs_eval_lt_one List.mem_cons_self
  have h2 := hacc.abs_eval_lt_one (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, eval_pairVar_of_ne E hy01,
    eval_aForm E, abs_of_pos (div_pos (pow_pos (E.pos _) _) (pow_pos (E.pos _) _)),
    div_lt_one (pow_pos (E.pos _) _)] at h1
  rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, eval_pairVar_of_ne E hy01,
    eval_aForm E, abs_of_pos (div_pos (pow_pos (E.pos _) _) (pow_pos (E.pos _) _)),
    div_lt_one (pow_pos (E.pos _) _)] at h2
  exact ⟨h1, h2⟩

/-- Extract a subsequence with constant signed-unit steps
and converging normalized station norms `E.norm (Y_i) / t_n → lam`. -/
theorem exists_subseq_constant_steps (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) {C : ℕ} (hC : 1 ≤ C)
    {param : ℕ → PackedParam} {x : ℕ → ℕ → Site d}
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hunit : Tendsto (fun n => ((param n).unitApprox : ℝ)) atTop (𝓝 (K (step (axis₀ hd)))))
    (hacc : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r ++
      (if r < d then (group3Tests (param n) d r).take 2 else [])) (pairReadingK K (x n))) :
    ∃ (φ₁ : ℕ → ℕ) (ks : Fin r → Fin d × ℤˣ) (ksStar : Fin d × ℤˣ),
      StrictMono φ₁ ∧
      let x1 : ℕ → ℕ → Site d := fun n u => x (φ₁ n) u - x (φ₁ n) 0
      let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
      let t1 : ℕ → ℝ := fun n => -Real.log (K (x1 n (yLabel 0))) / lam
      (∀ n (i : Fin r), x (φ₁ n) (zLabel r i.val) - x (φ₁ n) (yLabel (basePerm r i.val)) =
        ((ks i).2 : ℤ) • step (ks i).1) ∧
      (r = 3 → ∀ n, x (φ₁ n) (zStarLabel r) - x (φ₁ n) (yLabel 0) =
        (ksStar.2 : ℤ) • step ksStar.1) ∧
      (∀ i : Fin r, Tendsto (fun n => K (x1 n (yLabel i.val))) atTop (𝓝 0)) ∧
      Tendsto t1 atTop atTop ∧
      (∀ i : Fin r, Tendsto (fun n => E.norm (fun j => (x1 n (yLabel i.val) j : ℝ)) / t1 n)
        atTop (𝓝 lam)) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hg1 := fun n => accepts_group1_extract E hr (hacc n).left.left
  have hg2 := fun n => accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc n).left.right
  have hstep_ev : ∀ᶠ n in atTop,
      (∀ i : Fin r, ∃ (ki : Fin d) (si : ℤˣ),
        x n (zLabel r i.val) - x n (yLabel (basePerm r i.val)) = (si : ℤ) • step ki) ∧
      (r = 3 → ∃ (ks : Fin d) (ss : ℤˣ),
        x n (zStarLabel r) - x n (yLabel 0) = (ss : ℤ) • step ks) := by
    have hK_step : ∀ i : Fin r, Tendsto (fun n =>
        K (x n (zLabel r i.val) - x n (yLabel (basePerm r i.val)))) atTop
        (𝓝 (K (step (axis₀ hd)))) := fun i =>
      tendsto_of_prec_mul_lt_one hprec hunit (Eventually.of_forall fun n => (hg1 n).1 i.val i.isLt)
    have hball_i : ∀ i : Fin r, ∀ᶠ n in atTop,
        |K (x n (zLabel r i.val) - x n (yLabel (basePerm r i.val))) -
          K (step (axis₀ hd))| < E.unitGap := fun i => by
      filter_upwards [(hK_step i).eventually (Metric.ball_mem_nhds _ E.unitGap_pos)] with n hn
      simpa only [Metric.mem_ball, Real.dist_eq] using hn
    have hball_all : ∀ᶠ n in atTop, ∀ i : Fin r,
        |K (x n (zLabel r i.val) - x n (yLabel (basePerm r i.val))) -
          K (step (axis₀ hd))| < E.unitGap :=
      (Set.finite_univ.eventually_all.2 fun i _ => hball_i i).mono fun n hn i =>
        hn i (Set.mem_univ i)
    have hball_star : ∀ᶠ n in atTop, r = 3 →
        |K (x n (zStarLabel r) - x n (yLabel 0)) - K (step (axis₀ hd))| < E.unitGap := by
      by_cases h3 : r = 3
      · have hKs : Tendsto (fun n => K (x n (zStarLabel r) - x n (yLabel 0))) atTop
            (𝓝 (K (step (axis₀ hd)))) :=
          tendsto_of_prec_mul_lt_one hprec hunit
            (Eventually.of_forall fun n => ((hg1 n).2.2.2 h3).1)
        filter_upwards [hKs.eventually (Metric.ball_mem_nhds _ E.unitGap_pos)] with n hn _
        simpa only [Metric.mem_ball, Real.dist_eq] using hn
      · exact Eventually.of_forall fun _ h => absurd h h3
    filter_upwards [hball_all, hball_star] with n ha hs
    exact ⟨fun i => exists_signed_step_of_kernel_close hd E (ha i),
      fun h3 => exists_signed_step_of_kernel_close hd E (hs h3)⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hstep_ev
  let choiceFn : ℕ → (Fin r → Fin d × ℤˣ) × (Fin d × ℤˣ) := fun n =>
    (fun i => (Classical.choose ((hN0 (n + N0) (by omega)).1 i),
        Classical.choose (Classical.choose_spec ((hN0 (n + N0) (by omega)).1 i))),
     if h3 : r = 3 then
       (Classical.choose ((hN0 (n + N0) (by omega)).2 h3),
        Classical.choose (Classical.choose_spec ((hN0 (n + N0) (by omega)).2 h3)))
     else ((axis₀ hd), 1))
  obtain ⟨⟨ks, ksStar⟩, ψ, hψ_mono, hψ_eq⟩ := exists_strictMono_const_of_finite choiceFn
  let φ₁ : ℕ → ℕ := fun n => ψ n + N0
  have hφ₁_mono : StrictMono φ₁ := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N0
  have hstep1 : ∀ n (i : Fin r),
      x (φ₁ n) (zLabel r i.val) - x (φ₁ n) (yLabel (basePerm r i.val)) =
        ((ks i).2 : ℤ) • step (ks i).1 := fun n i => by
    have hge : N0 ≤ φ₁ n := by dsimp only [φ₁]; omega
    have h1 := congrFun (congrArg Prod.fst (hψ_eq n)) i
    have h2 := Classical.choose_spec (Classical.choose_spec ((hN0 (φ₁ n) hge).1 i))
    dsimp only [choiceFn] at h1
    rw [← h1]; exact h2
  have hstepStar1 : r = 3 → ∀ n,
      x (φ₁ n) (zStarLabel r) - x (φ₁ n) (yLabel 0) = (ksStar.2 : ℤ) • step ksStar.1 :=
    fun h3 n => by
      have h1 := congrArg Prod.snd (hψ_eq n)
      have h2 := Classical.choose_spec (Classical.choose_spec ((hN0 (ψ n + N0) (by omega)).2 h3))
      dsimp only [choiceFn] at h1
      rw [dite_eq_left h3] at h1
      rw [← h1]; dsimp only [φ₁]; exact h2
  let x1 : ℕ → ℕ → Site d := fun n u => x (φ₁ n) u - x (φ₁ n) 0
  let t1 : ℕ → ℝ := fun n => -Real.log (K (x1 n (yLabel 0))) / lam
  have ha_lim : ∀ i : Fin r, Tendsto (fun n => K (x1 n (yLabel i.val))) atTop (𝓝 0) := fun i =>
    tendsto_of_prec_mul_lt_one (hprec.comp hφ₁_mono.tendsto_atTop)
      (tendsto_const_nhds (x := (0 : ℝ)))
      (Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply, x1]
        simpa only [sub_zero] using (hg2 (φ₁ n)).1 i.val i.isLt)
  have ht1_top : Tendsto t1 atTop atTop := by
    have hlog : Tendsto (fun n => -Real.log (K (x1 n (yLabel 0)))) atTop atTop :=
      tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ (ha_lim (axis₀ hr)) (Eventually.of_forall fun n => E.pos _)))
    exact hlog.atTop_div_const hlam_pos
  have ha_ratio : ∀ i : Fin r,
      Tendsto (fun n => K (x1 n (yLabel i.val)) / K (x1 n (yLabel 0))) atTop (𝓝 1) := fun i =>
    tendsto_of_prec_mul_lt_one (hprec.comp hφ₁_mono.tendsto_atTop) tendsto_const_nhds
      (Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply, x1]
        exact (hg2 (φ₁ n)).2.1 i.val i.isLt)
  have hnorm_div_t1 : ∀ i : Fin r,
      Tendsto (fun n => E.norm (fun j => (x1 n (yLabel i.val) j : ℝ)) / t1 n) atTop (𝓝 lam) := by
    intro i
    have hsup := tendsto_supNorm_of_kernel_tendsto_zero E (ha_lim i)
    have hq := tendsto_neg_log_kernel_div_norm hd E hsup
    have hlog_rat : Tendsto (fun n => -Real.log (K (x1 n (yLabel i.val))) / t1 n) atTop (𝓝 lam) :=
      by
        have hdiff : Tendsto (fun n =>
            -Real.log (K (x1 n (yLabel i.val)) / K (x1 n (yLabel 0))) / t1 n) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => -Real.log (K (x1 n (yLabel i.val)) / K (x1 n (yLabel 0))))
              atTop (𝓝 0) := by
            have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp (ha_ratio i)).neg
            rw [Real.log_one, neg_zero] at h
            exact h
          have h2 := h1.mul (tendsto_inv_atTop_zero.comp ht1_top)
          rw [mul_zero] at h2
          exact h2.congr fun n => by dsimp only [Function.comp_apply]; rw [← div_eq_mul_inv]
        have hsum := hdiff.add (tendsto_const_nhds (x := lam))
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards [ht1_top.eventually_gt_atTop 0] with n htp
        rw [Real.log_div (E.pos _).ne' (E.pos _).ne']
        dsimp only [t1] at htp ⊢
        have hlog0_ne : Real.log (K (x1 n (yLabel 0))) ≠ 0 := by
          intro h0; rw [h0, neg_zero, zero_div] at htp; exact lt_irrefl 0 htp
        field_simp [hlam_pos.ne', hlog0_ne]
        ring
    have hdiv := hlog_rat.div hq one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [ht1_top.eventually_gt_atTop 0, hsup.eventually_ge_atTop 1,
      (ha_lim i).eventually (gt_mem_nhds zero_lt_one)] with n htp hs1 hlt1
    have hne : (fun j => (x1 n (yLabel i.val) j : ℝ)) ≠ 0 := fun h0 => by
      have := norm_intCast (x1 n (yLabel i.val)); rw [h0, norm_zero] at this
      have : (1 : ℝ) ≤ supNorm (x1 n (yLabel i.val)) := by exact_mod_cast hs1
      linarith
    have hξ := (E.norm_pos_of_ne_zero hne).ne'
    have hlog_ne : Real.log (K (x1 n (yLabel i.val))) ≠ 0 :=
      (Real.log_neg (E.pos _) hlt1).ne
    dsimp only [Pi.div_apply]
    field_simp [hξ, htp.ne', hlog_ne]
  exact ⟨φ₁, ks, ksStar, hφ₁_mono, hstep1, hstepStar1, ha_lim, ht1_top, hnorm_div_t1⟩

end Percolation.Lattice.Packed
