/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Bond.Clearing
public import Percolation.Undecidability.Chain.ColourWord.Network
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# Realizing a positive integral root on the anchor face

See `GUIDE.md` §10. The shifted root determines a word and a sequence of bond laws on the
face. The sequence approximates the word at its fixed mesh, but the polynomial test uses the
mesh read from the law. Triangular inversion of the colour moments lets us change the mesh
without changing their limits. The other real residuals only require continuity of the targets.
-/

@[expose] public section

open Finset Filter PosetLaws Topology
open scoped Percolation.Partitions

namespace Percolation

open BondChain WordCode

/-! ### Splitting the mass above the nine lower bounds -/

/-- Successively divide by the remaining mass. A zero tail contributes zero at every
subsequent step, regardless of how its fractions are chosen. -/
private theorem exists_stick_fractions {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ u : Fin n → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i : Fin (n + 1),
      (∑ j, a j) * ((if hi : i.val < n then u ⟨i.val, hi⟩ else 1) *
        ∏ l ∈ range i.val, if hl : l < n then 1 - u ⟨l, hl⟩ else 1) = a i := by
  let f (k : ℕ) := if hk : k < n + 1 then a ⟨k, hk⟩ else 0
  let R (k : ℕ) := ∑ j ∈ Ico k (n + 1), f j
  have hf (k) : 0 ≤ f k := by
    unfold f
    split
    · exact ha _
    · exact le_rfl
  have hR (k) : 0 ≤ R k := sum_nonneg fun j _ => hf j
  have hstep (k) (hk : k < n + 1) : R k = f k + R (k + 1) := sum_eq_sum_Ico_succ_bot hk f
  have hle (k) (hk : k < n + 1) : f k ≤ R k :=
    (le_add_of_nonneg_right (hR (k + 1))).trans_eq (hstep k hk).symm
  have hmul (k) (hk : k < n + 1) : R k * (f k / R k) = f k := by
    by_cases h : R k = 0
    · exact (show R k * (f k / R k) = 0 by rw [h, zero_mul]).trans
        (le_antisymm (hf k) ((hle k hk).trans_eq h))
    · exact mul_div_cancel₀ _ h
  let u (i : Fin n) := f i.val / R i.val
  have hu (i : Fin n) : u i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hf _) (hR _), div_le_one_of_le₀ (hle _ (Nat.lt_succ_of_lt i.isLt)) (hR _)⟩
  have hprefix (k : ℕ) (hk : k ≤ n) :
      (∑ j, a j) * (∏ l ∈ range k, if hl : l < n then 1 - u ⟨l, hl⟩ else 1) = R k := by
    induction k with
    | zero =>
      unfold R
      rw [range_zero, prod_empty, mul_one, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by simp only [f, dite_eq_left i.isLt]
    | succ k ih =>
      change k < n at hk
      have hk' := Nat.lt_succ_of_lt hk
      rw [prod_range_succ, ← mul_assoc, ih (Nat.le_of_succ_le hk), dite_eq_left hk,
        mul_sub, mul_one, show R k * u ⟨k, hk⟩ = f k from hmul k hk', hstep k hk',
        add_sub_cancel_left]
  refine ⟨u, hu, fun i => ?_⟩
  rw [mul_left_comm, hprefix i.val (Nat.le_of_lt_succ i.isLt), mul_comm]
  split_ifs with hi
  · exact (hmul i.val i.isLt).trans (dite_eq_left i.isLt)
  · have hi' : i.val = n := by omega
    have hn : R (i.val + 1) = 0 := by unfold R; rw [hi', Ico_self, sum_empty]
    rw [mul_one, hstep i.val i.isLt, hn, add_zero]
    exact dite_eq_left i.isLt

private theorem exists_word_parameters {m : Fin 9 → ℕ} (hm : ∀ i, 0 < m i) :
    let k := 76 * ∑ i, m i
    4 ≤ k ∧ ∃ (v : ℝ) (u : Fin 8 → ℝ), v ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ v / (9 * 76) = 1 / (k : ℝ) ∧ ∀ i : Fin 9,
        1 + (1 / (76 * (1 / (k : ℝ))) - 9) * ((if hi : i.val < 8 then u ⟨i.val, hi⟩ else 1) *
          ∏ l ∈ range i.val, if hl : l < 8 then 1 - u ⟨l, hl⟩ else 1) = (m i : ℝ) := by
  intro k
  let b := ∑ i, m i
  have hb : 9 ≤ b := by
    have h : ∑ _ : Fin 9, 1 ≤ b := sum_le_sum fun i _ => hm i
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h
  have hk : 4 ≤ k := by change 4 ≤ 76 * b; omega
  have hb' : (9 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := lt_of_lt_of_le (by norm_num) hb'
  have hkb : (k : ℝ) = 76 * b := by rw [show k = 76 * b from rfl, Nat.cast_mul, Nat.cast_ofNat]
  have ha (i : Fin 9) : 0 ≤ (m i : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm i)
  obtain ⟨u, hu, hu'⟩ := exists_stick_fractions (n := 8) ha
  refine ⟨hk, 9 / b, u, ⟨by positivity, (div_le_one hb₀).mpr hb'⟩, hu, ?_, fun i => ?_⟩
  · rw [hkb]; field_simp
  have hsum : (∑ j, ((m j : ℝ) - 1)) = 1 / (76 * (1 / (k : ℝ))) - 9 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat, hkb]
    change (b : ℝ) - 9 = _
    field_simp
  rw [← hsum, hu' i, add_sub_cancel]

/-! ### Changing the scale of the moments -/

/-- A lower triangular transform with nonzero diagonal detects convergence of its inputs. -/
private theorem converges_of_triangular {N : ℕ} {a : ℕ → ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (ha : ∀ r, a r r ≠ 0) (hf : ∀ r ≤ N, ∃ l : ℝ,
      Tendsto (fun n => ∑ d ∈ range (r + 1), a r d * f d n) atTop (𝓝 l)) :
    ∀ r ≤ N, ∃ l : ℝ, Tendsto (f r) atTop (𝓝 l) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    choose! l hl using fun d (hd : d < r) => ih d hd (hd.le.trans hr)
    have hprev := tendsto_finsetSum (range r)
      (f := fun d n => a r d * f d n) (a := fun d => a r d * l d)
      (fun d hd => (hl d (mem_range.mp hd)).const_mul _)
    obtain ⟨_, h⟩ := hf r hr
    refine ⟨_, ((h.sub hprev).div_const (a r r)).congr' (Eventually.of_forall fun n => ?_)⟩
    rw [sum_range_succ, add_sub_cancel_left, mul_div_cancel_left₀ _ (ha r)]

private theorem moment_limit_at_mesh {μ : ℕ → Setoid (Fin 8) → ℝ} {s : ℕ → ℝ} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs : Tendsto s atTop (𝓝 s₀)) (j : Fin 4) {L : ℕ → ℝ}
    (hL : ∀ r ≤ 3, Tendsto (fun n => netColourMoment (μ n) s₀ j r) atTop (𝓝 (L r))) :
    ∀ r ≤ 3, Tendsto (fun n => netColourMoment (μ n) (s n) j r) atTop (𝓝 (L r)) := by
  let a (r d : ℕ) := (Nat.choose r d : ℝ) * (-1 / 2 : ℝ) ^ (r - d) * s₀ ^ (-(d : ℤ))
  let f (d n : ℕ) := screenRow (μ n) j (avoidSubset j d) ∅ - midpointWeightedInc d s₀
  have ha (r) : a r r ≠ 0 := by
    simp only [a, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
    exact zpow_ne_zero _ hs₀.ne'
  have hf (r) (hr : r ≤ 3) : ∃ l, Tendsto (fun n => ∑ d ∈ range (r + 1), a r d * f d n)
      atTop (𝓝 l) := by
    refine ⟨_, ((hL r hr).div_const (6 / s₀ ^ 3)).congr' (Eventually.of_forall fun n => ?_)⟩
    rw [netColourMoment, mul_div_cancel_left₀ _ (by positivity)]
  choose! M hM using converges_of_triangular ha hf
  intro r hr
  let v := (6 / s₀ ^ 3) * ∑ d ∈ range (r + 1), a r d * M d
  have heval (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 s₀)) :
      Tendsto (fun n => netColourMoment (μ n) (t n) j r) atTop (𝓝 v) := by
    refine Tendsto.mul (tendsto_const_nhds.div (ht.pow 3) (pow_ne_zero 3 hs₀.ne'))
      (tendsto_finsetSum _ (fun d hd => ?_))
    have hcont : Continuous (midpointWeightedInc d) := by
      unfold midpointWeightedInc midpointMoment
      fun_prop
    have hg := (hcont.tendsto s₀).comp ht
    have hrow := hM d ((Nat.le_of_lt_succ (mem_range.mp hd)).trans hr)
    have hmove := (hrow.add_const (midpointWeightedInc d s₀)).sub hg
    simp only [f, Function.comp_apply, sub_add_cancel, add_sub_cancel_right] at hmove
    exact (tendsto_const_nhds.mul (ht.zpow₀ _ (.inl hs₀.ne'))).mul hmove
  rw [← tendsto_nhds_unique (heval (fun _ => s₀) tendsto_const_nhds) (hL r hr)]
  exact heval s hs

private theorem readings_limit_at_mesh {μ : ℕ → Setoid (Fin 8) → ℝ} {s : ℕ → ℝ} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs : Tendsto s atTop (𝓝 s₀)) {z : Fin 9 → ℝ}
    (hz : ∀ i, Tendsto (fun n => netWordReadings (μ n) s₀ i) atTop (𝓝 (z i))) :
    Tendsto (fun n => netWordReadings (μ n) (s n)) atTop (𝓝 z) := by
  let L (b r : ℕ) := z ⟨min (b + r) 8, by omega⟩
  have h₁ : ∀ r ≤ 3, Tendsto (fun n => netColourMoment (μ n) s₀ 1 r) atTop (𝓝 (L 1 r)) := by
    intro r hr
    interval_cases r
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact hz 4
  have h₂ : ∀ r ≤ 3, Tendsto (fun n => netColourMoment (μ n) s₀ 2 r) atTop (𝓝 (L 5 r)) := by
    intro r hr
    interval_cases r
    · exact hz 5
    · exact hz 6
    · exact hz 7
    · exact hz 8
  have h₁' := moment_limit_at_mesh hs₀ hs 1 h₁
  have h₂' := moment_limit_at_mesh hs₀ hs 2 h₂
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · have hzero : z 0 = 1 / s₀ := tendsto_nhds_unique (hz 0) tendsto_const_nhds
    change Tendsto (fun n => 1 / s n) atTop (𝓝 (z 0))
    rw [hzero]
    exact tendsto_const_nhds.div hs hs₀.ne'
  · exact h₁' 0 (by decide)
  · exact h₁' 1 (by decide)
  · exact h₁' 2 (by decide)
  · exact h₁' 3 (by decide)
  · exact h₂' 0 (by decide)
  · exact h₂' 1 (by decide)
  · exact h₂' 2 (by decide)
  · exact h₂' 3 (by decide)

/-! ### The real test residuals -/

private theorem residuals_at_mesh {μ : ℕ → Setoid (Fin 8) → ℝ} {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀))
    (h : ∀ n, ∀ e ∈ colourWordResiduals (μ n) s₀, |e| < 1 / ((n : ℝ) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e ∈ colourWordResiduals (μ n) (s n), |e| < ε := by
  have he := half_pos hε
  have htarget (g : ℝ → ℝ) (hg : Continuous g) :
      ∀ᶠ n in atTop, |g s₀ - g (s n)| < ε / 2 := by
    simpa only [Real.dist_eq, Function.comp_apply, abs_sub_comm (g s₀)] using
      Metric.tendsto_nhds.mp ((hg.tendsto s₀).comp hs) _ he
  have hmoment : ∀ᶠ n in atTop, ∀ B : Finset (Fin 4),
      |midpointMoment B.card s₀ - midpointMoment B.card (s n)| < ε / 2 :=
    eventually_all.mpr fun B => htarget (midpointMoment B.card) (by unfold midpointMoment; fun_prop)
  have h₁ := htarget (fun t => targetD 1 t) (by simp only [targetD]; fun_prop)
  have h₃ := htarget (fun t => targetD 3 t) (by simp only [targetD]; fun_prop)
  have hcap := htarget (fun t => 3 * targetD 1 t + t ^ 2 / 2 - t ^ 3 / 3)
    (by simp only [targetD]; fun_prop)
  have htol : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [htol.eventually (gt_mem_nhds he), hmoment, h₁, h₃, hcap]
    with n hn hm h₁' h₃' hcap'
  have hsmall (x) (hx : x ∈ colourWordResiduals (μ n) s₀) : |x| < ε / 2 :=
    (h n x hx).trans hn
  obtain ⟨hb, hl, ht, hc, hzero, hsum⟩ :=
    (forall_mem_colourWordResiduals_iff (fun x => |x| < ε / 2)).mp hsmall
  have hmove {x a b : ℝ} (hx : |x - a| < ε / 2) (hab : |a - b| < ε / 2) :
      |x - b| < ε :=
    (abs_sub_le x a b).trans_lt ((add_lt_add hx hab).trans_eq (add_halves ε))
  apply (forall_mem_colourWordResiduals_iff (fun x => |x| < ε)).mpr
  exact ⟨fun x hx => (hb x hx).trans (half_lt_self hε),
    fun B hB => hmove (hl B hB) (hm B),
    fun i j l hij hjl => hmove (ht i j l hij hjl) h₃',
    fun j i l hji hjl hil => (hc j i l hji hjl hil).trans (half_lt_self hε),
    hmove hzero h₁', hmove hsum hcap'⟩

private theorem decoder_continuous (i : Fin 9) : Continuous (fun z => wordCodeDecode z i) := by
  have hD : (wordCodeDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr wordCodeDenom_pos.ne'
  have he (z : Fin 9 → ℝ) : wordCodeDecode z i =
      (wordCodeDecodeIntPoly i).eval z / (wordCodeDenom : ℝ) := by
    rw [eval_wordCodeDecodeIntPoly, mul_div_cancel_left₀ _ hD]
  simp_rw [he]
  exact (PolyList.continuous_eval _).div_const _

private theorem penalty_limit {μ : ℕ → Setoid (Fin 8) → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hμ : ∀ n, μ n ∈ simplex (Setoid (Fin 8))) (hA : ∀ n, 0 < massA (μ n))
    (hO : ∀ n, 0 < massO (μ n)) (hs : Tendsto (fun n => nineSRat.eval (μ n)) atTop (𝓝 s₀))
    (hc : ∀ n, ∀ e ∈ colourWordResiduals (μ n) s₀, |e| < 1 / ((n : ℝ) + 1))
    {z : Fin 9 → ℝ} (hz : ∀ i, Tendsto (fun n => netWordReadings (μ n) s₀ i) atTop (𝓝 (z i)))
    (hm : ∀ i, Tendsto (fun n => (nineMRat i).eval (μ n)) atTop (𝓝 (wordCodeDecode z i))) :
    Tendsto (fun n => (nineTestRatList.map fun r => (r.eval (μ n)) ^ 2).sum) atTop (𝓝 0) := by
  let s (n : ℕ) := nineSRat.eval (μ n)
  have hz' := readings_limit_at_mesh hs₀ hs hz
  have htest (r) (hr : r ∈ nineTestRatList) : Tendsto (fun n => r.eval (μ n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hdec : ∀ᶠ n in atTop, ∀ i, |wordCodeDecode (netWordReadings (μ n) (s n)) i -
        (nineMRat i).eval (μ n)| < ε := by
      refine eventually_all.mpr fun i => ?_
      have hlim := (((decoder_continuous i).tendsto z).comp hz').sub (hm i)
      simpa only [Real.dist_eq, sub_self, sub_zero, Function.comp_apply] using
        Metric.tendsto_nhds.mp hlim _ hε
    filter_upwards [residuals_at_mesh hs hc hε, hdec] with n hreal hd
    have hmem := List.mem_map_of_mem (f := fun r => r.eval (μ n)) hr
    rw [(nineTestRatList_spec (hμ n) (hA n) (hO n)).2, List.mem_append] at hmem
    rw [Real.dist_eq, sub_zero]
    rcases hmem with he | he
    · exact hreal _ he
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp he
      rw [← hi]
      exact hd i
  simpa using tendsto_list_sum nineTestRatList (f := fun r n => r.eval (μ n) ^ 2)
    (a := fun _ => (0 : ℝ)) (fun r hr => by simpa using (htest r hr).pow 2)

private theorem parameters_limit {μ : ℕ → Setoid (Fin 8) → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hμ : ∀ n, μ n ∈ simplex (Setoid (Fin 8))) (hA : ∀ n, 0 < massA (μ n))
    (hO : ∀ n, 0 < massO (μ n)) (hs : Tendsto (fun n => nineSRat.eval (μ n)) atTop (𝓝 s₀))
    {u : Fin 8 → ℝ} (hu : ∀ j, Tendsto (fun n => auxU (μ n) j) atTop (𝓝 (u j))) (i : Fin 9) :
    Tendsto (fun n => (nineMRat i).eval (μ n)) atTop (𝓝 (1 + (1 / (76 * s₀) - 9) *
      ((if hi : i.val < 8 then u ⟨i.val, hi⟩ else 1) *
        ∏ l ∈ range i.val, if hl : l < 8 then 1 - u ⟨l, hl⟩ else 1))) := by
  simp_rw [fun n => (nineMRat_spec (hμ n) (hA n) (hO n) i).2,
    fun n => (nineSRat_spec (hμ n) (hA n)).2.2.symm, fun n => (nineWRat_spec (hA n) (hO n) i).2]
  refine tendsto_const_nhds.add (Tendsto.mul ?_ (Tendsto.mul ?_ (tendsto_finsetProd _ ?_)))
  · exact (tendsto_const_nhds.div (hs.const_mul 76) (by positivity)).sub tendsto_const_nhds
  · split_ifs with hi
    · exact hu _
    · exact tendsto_const_nhds
  · intro l _
    split_ifs with hl
    · exact tendsto_const_nhds.sub (hu _)
    · exact tendsto_const_nhds

/-! ### A strictly positive test value -/

private theorem realizes_encoded_word {m : Fin 9 → ℕ} (hm : ∀ i, 0 < m i)
    (hw : IsProperWord (encodeWord m))
    (hdec : ∀ i, wordCodeDecode (wordReadings (encodeWord m)) i = (m i : ℝ))
    {P : PolyList ℕ} (hzero : P.eval (fun i => if hi : i < 9 then (m ⟨i, hi⟩ : ℝ) else 0) = 0)
    {D : ℝ} (hD : 0 < D) (p : ℕ) :
    ∃ μ ∈ bondLaws (Fin 8), massZ μ = 0 ∧ 0 < massA μ ∧ 0 < massO μ ∧
      0 < ((nineSRat.eval μ / D) ^ p) ^ 4 -
        (P.eval fun i => if hi : i < 9 then (nineMRat ⟨i, hi⟩).eval μ else 0) ^ 2 -
        (nineTestRatList.map fun r => (r.eval μ) ^ 2).sum := by
  let k := 76 * ∑ i, m i
  let s₀ := 1 / (k : ℝ)
  obtain ⟨hk, v, u, hv, hu, hv₀, hstick⟩ := exists_word_parameters hm
  have hk₀ : 0 < k := lt_of_lt_of_le (by decide) hk
  have hs₀ : 0 < s₀ := by positivity
  choose μ hμ hO hA hZ hc hz hU hV using fun n : ℕ =>
    colourWord_network_witness hk hw u hu v hv (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hμS (n) := bondClosure_subset_simplex (subset_closure (hμ n))
  have hlim {f : ℕ → ℝ} {a : ℝ} (h : ∀ n, |f n - a| < 1 / ((n : ℝ) + 1)) :
      Tendsto f atTop (𝓝 a) :=
    tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => (h n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hs : Tendsto (fun n => nineSRat.eval (μ n)) atTop (𝓝 s₀) := by
    have ht := (hlim (f := fun n => auxV (μ n)) hV).div_const (9 * 76)
    rw [hv₀] at ht
    exact ht.congr' (Eventually.of_forall fun n => (nineSRat_spec (hμS n) (hA n)).2.2.symm)
  have hm' (i) : Tendsto (fun n => (nineMRat i).eval (μ n)) atTop (𝓝 (m i : ℝ)) := by
    rw [← hstick i]
    exact parameters_limit hs₀ hμS hA hO hs (u := u) (fun j => hlim fun n => hU n j) i
  have hcost := penalty_limit hs₀ hμS hA hO hs hc (z := wordReadings (encodeWord m))
    (fun i => hlim fun n => hz n i) (fun i => by rw [hdec]; exact hm' i)
  let x (n i : ℕ) := if hi : i < 9 then (nineMRat ⟨i, hi⟩).eval (μ n) else 0
  have hx : Tendsto x atTop (𝓝 (fun i => if hi : i < 9 then (m ⟨i, hi⟩ : ℝ) else 0)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    unfold x
    split_ifs with hi
    · exact hm' _
    · exact tendsto_const_nhds
  have hP := ((PolyList.continuous_eval P).tendsto _).comp hx
  rw [hzero] at hP
  have ht := ((((hs.div_const D).pow p).pow 4).sub (hP.pow 2)).sub hcost
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (by positivity))).exists
  exact ⟨μ n, hμ n, hZ n, hA n, hO n, hn⟩

private theorem shifted_product_zero {D : ℕ} {Q : PolyList ℕ} (hU : Q.UsesOnly {i | i < 9})
    {n : ℕ → ℕ} {m a : Fin 9 → ℕ} (hm : ∀ i, 0 < m i) (ha : ∀ i, a i < D)
    (he : ∀ i, D * m i - a i = n i.val) (hz : Q.eval (fun i => (n i : ℝ)) = 0) :
    (shiftedProductPoly D Q).eval (fun i => if hi : i < 9 then (m ⟨i, hi⟩ : ℝ) else 0) = 0 := by
  rw [(shiftedProductPoly_spec D Q hU).2.2]
  refine prod_eq_zero (i := fun i => ⟨a i, ha i⟩) (mem_univ _) ?_
  refine Eq.trans (hU.eval_congr fun i (hi : i < 9) => ?_) hz
  rw [dite_eq_left hi, dite_eq_left hi]
  have hle := (ha ⟨i, hi⟩).le.trans (Nat.le_mul_of_pos_right D (hm ⟨i, hi⟩))
  rw [← Nat.cast_mul, ← Nat.cast_sub hle, he]

/-- Every positive integral root yields a finite bond law on the anchor face where the
cleared polynomial is strictly positive, for *every* positive choice of the scale. -/
theorem faceScaleH_converse {g H : ℕ} (hH : 1 ≤ H) {Q : PolyList ℕ}
    (hU : Q.UsesOnly {i | i < 9}) (hdeg : Q.degree ≤ g) (hroot : Q.HasPosRoot) :
    ∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace (anchorForbiddenEvent (0 : Fin 8) 1) ∧
      0 < (clearFacePosPoly g H Q).eval μ := by
  obtain ⟨n, hn, hz⟩ := (PolyList.hasPosRoot_iff ℝ).mp hroot
  obtain ⟨m, a, hm, ha, he, hw, hdec⟩ := wordCode_shifts_exists (fun i : Fin 9 => hn i.val)
  have hzero := shifted_product_zero hU hm ha he hz
  let B := 1 + (shiftedProductPoly wordCodeDenom Q).coeffSum
  have hD : (0 : ℝ) < ((H * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hH (Nat.le_add_right 1 _))
  obtain ⟨μ, hμ, hZ, hA, hO, ht⟩ := realizes_encoded_word hm hw hdec hzero hD
    (72 * (wordCodeDenom ^ 9 * g + 4 * 8 + 30))
  have hμS := bondClosure_subset_simplex (subset_closure hμ)
  exact ⟨μ, hμ, (mem_zeroFace_iff_lawProb_eq_zero hμS.1).mpr hZ,
    ((clearFacePosPoly_spec hH hU hdeg).2.2 μ hμS).mpr ⟨hA, hO, ht⟩⟩

end Percolation
