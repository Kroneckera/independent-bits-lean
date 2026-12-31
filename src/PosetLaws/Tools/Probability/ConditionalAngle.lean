/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Event
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# How negative can a correlation be after conditioning on an increasing event?

Let `Q` be an increasing event of independent bits with probability `q > 0`, and let `f`, `g` be
increasing functions. Given `Q` they may be negatively correlated, but not too much: the
conditional correlation coefficient is at least `-√(1 - q)`. We state this without square roots:
for `A, C > 0` with `A C ≥ 1 - q`,
`0 ≤ 2 Cov(f, g | Q) + A Var(f | Q) + C Var(g | Q)` (`conditional_angle`).

The general form (`two_mul_cov_add_nonneg_of_harris`) is about a finite poset with positive weights
of total mass one on which nonnegative increasing functions satisfy `q E f E g ≤ E (f g)`. Proof:
if the claim fails, take a pair `(f, g)` with mean zero that minimizes the quadratic form, relative
to `E f² + E g²`. A small change of `f` at its lowest level `-l` shows that the mean of `g` there is
at least `A l`, and a small change of `g` at its highest level `T` shows that the mean of `f` there
is at most `-C T`. With the hypothesis for `f + l` and the indicator of the highest level of `g`
this gives `A C l < (1 - q) l`.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube Filter Topology

/-- Small multiples of a function that is increasing on the levels of an increasing function `f`
can be added to `f`. -/
theorem eventually_monotone_add_mul {S : Type*} [Finite S] [Preorder S] {f v : S → ℝ}
    (hf : Monotone f) (hv : ∀ x y, x ≤ y → f x = f y → v x ≤ v y) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Monotone fun x => f x + s * v x := by
  have key : ∀ x y : S, ∀ᶠ s in 𝓝[>] (0 : ℝ), x ≤ y → f x + s * v x ≤ f y + s * v y := by
    intro x y
    by_cases hxy : x ≤ y
    · rcases (hf hxy).eq_or_lt with he | hlt
      · filter_upwards [eventually_mem_nhdsWithin] with s hs _
        rw [he]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hv x y hxy he) (Set.mem_Ioi.1 hs).le) _
      · have hc : Continuous fun s : ℝ => f x + s * v x - (f y + s * v y) := by fun_prop
        have h0 : f x + 0 * v x - (f y + 0 * v y) < 0 := by linarith
        filter_upwards [(hc.continuousAt.eventually_lt continuousAt_const h0).filter_mono
          nhdsWithin_le_nhds] with s hs _
        linarith
    · exact Eventually.of_forall fun _ h => absurd h hxy
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x)] with s hs x y hxy
  exact hs x y hxy

/-- If `0 ≤ 2 s b + s² c` for all small `s > 0`, then `b ≥ 0`. -/
theorem nonneg_of_eventually_nonneg {b c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ 2 * s * b + s ^ 2 * c) : 0 ≤ b := by
  have hlim : Tendsto (fun s : ℝ => 2 * b + s * c) (𝓝[>] 0) (𝓝 (2 * b + 0 * c)) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h2 : 0 ≤ 2 * b + 0 * c := ge_of_tendsto hlim (by
    filter_upwards [h, eventually_mem_nhdsWithin] with s hs hs0
    refine le_of_mul_le_mul_left ?_ (Set.mem_Ioi.1 hs0)
    linarith)
  linarith

/-- **The angle of two increasing functions.** Let the finite poset `S` carry positive weights `m`
of total mass one such that `q E f E g ≤ E (f g)` for all nonnegative increasing functions. Then
`0 ≤ 2 Cov(f, g) + A Var f + C Var g` for all increasing `f`, `g` and all `A, C > 0` with
`A C ≥ 1 - q`; that is, the correlation coefficient of `f` and `g` is at least `-√(1 - q)`. -/
theorem two_mul_cov_add_nonneg_of_harris {S : Type*} [Fintype S] [PartialOrder S] {m : S → ℝ}
    (hm : ∀ x, 0 < m x) (h1 : ∑ x, m x = 1) {q : ℝ}
    (hH : ∀ f g : S → ℝ, Monotone f → Monotone g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      q * (∑ x, m x * f x) * ∑ x, m x * g x ≤ ∑ x, m x * (f x * g x))
    {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hAC : 1 - q ≤ A * C) {f g : S → ℝ} (hf : Monotone f)
    (hg : Monotone g) :
    0 ≤ 2 * (∑ x, m x * (f x * g x) - (∑ x, m x * f x) * ∑ x, m x * g x) +
      A * (∑ x, m x * f x ^ 2 - (∑ x, m x * f x) ^ 2) +
      C * (∑ x, m x * g x ^ 2 - (∑ x, m x * g x) ^ 2) := by
  classical
  -- the mean, and its rules
  set E : (S → ℝ) → ℝ := fun φ => ∑ x, m x * φ x with hE
  have hEadd : ∀ φ ψ : S → ℝ, E (fun x => φ x + ψ x) = E φ + E ψ := fun φ ψ => by
    simp only [hE, mul_add, sum_add_distrib]
  have hEmul : ∀ (c : ℝ) (φ : S → ℝ), E (fun x => c * φ x) = c * E φ := fun c φ => by
    simp only [hE, mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have hEc : ∀ c : ℝ, E (fun _ => c) = c := fun c => by simp only [hE, ← sum_mul, h1, one_mul]
  have hEcongr : ∀ {φ ψ : S → ℝ}, (∀ x, φ x = ψ x) → E φ = E ψ := fun h =>
    congrArg E (funext h)
  have hEmono : ∀ {φ ψ : S → ℝ}, (∀ x, φ x ≤ ψ x) → E φ ≤ E ψ := fun h =>
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hm x).le
  have hEnn : ∀ {φ : S → ℝ}, (∀ x, 0 ≤ φ x) → 0 ≤ E φ := fun h =>
    (hEc 0).symm.trans_le (hEmono h)
  have hEzero : ∀ {φ : S → ℝ}, (∀ x, 0 ≤ φ x) → E φ = 0 → ∀ x, φ x = 0 := fun h h0 x =>
    (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hm y).le (h y)).1 h0 x
      (mem_univ x))).resolve_left (hm x).ne'
  -- the covariance, the quadratic form, and the pairs with mean zero on its unit sphere
  let cv : (S → ℝ) → (S → ℝ) → ℝ := fun φ ψ => E (fun x => φ x * ψ x) - E φ * E ψ
  let Φ : (S → ℝ) × (S → ℝ) → ℝ := fun u =>
    2 * E (fun x => u.1 x * u.2 x) + A * E (fun x => u.1 x * u.1 x) +
      C * E fun x => u.2 x * u.2 x
  let K : Set ((S → ℝ) × (S → ℝ)) := {u | Monotone u.1 ∧ Monotone u.2 ∧ E u.1 = 0 ∧ E u.2 = 0 ∧
    E (fun x => u.1 x * u.1 x) + E (fun x => u.2 x * u.2 x) = 1}
  -- centering and scaling
  have hcent : ∀ φ ψ : S → ℝ, E (fun x => (φ x - E φ) * (ψ x - E ψ)) = cv φ ψ := fun φ ψ => by
    rw [hEcongr fun x => show (φ x - E φ) * (ψ x - E ψ) =
      φ x * ψ x + (-E ψ * φ x + (-E φ * ψ x + E φ * E ψ)) by ring, hEadd, hEadd, hEadd, hEmul,
      hEmul, hEc]
    ring
  have hcent0 : ∀ φ : S → ℝ, E (fun x => φ x - E φ) = 0 := fun φ => by
    rw [hEcongr fun x => sub_eq_add_neg (φ x) (E φ), hEadd, hEc, add_neg_cancel]
  have hnorm : ∀ φ ψ : S → ℝ, Monotone φ → Monotone ψ →
      (cv φ ψ = 0 ∧ cv φ φ = 0 ∧ cv ψ ψ = 0) ∨ (0 < cv φ φ + cv ψ ψ ∧ ∃ u ∈ K,
        2 * cv φ ψ + A * cv φ φ + C * cv ψ ψ = (cv φ φ + cv ψ ψ) * Φ u) := by
    intro φ ψ hφ hψ
    set F : S → ℝ := fun x => φ x - E φ
    set G : S → ℝ := fun x => ψ x - E ψ
    have e1 : cv φ ψ = E fun x => F x * G x := (hcent φ ψ).symm
    have e2 : cv φ φ = E fun x => F x * F x := (hcent φ φ).symm
    have e3 : cv ψ ψ = E fun x => G x * G x := (hcent ψ ψ).symm
    rw [e1, e2, e3]
    have h2 : 0 ≤ E fun x => F x * F x := hEnn fun x => mul_self_nonneg _
    have h3 : 0 ≤ E fun x => G x * G x := hEnn fun x => mul_self_nonneg _
    rcases (add_nonneg h2 h3).eq_or_lt with h | hN
    · -- both functions are constant
      have h4 := hEzero (fun x => mul_self_nonneg (F x)) (by linarith)
      refine Or.inl ⟨(hEcongr fun x => ?_).trans (hEc 0), by linarith, by linarith⟩
      rw [mul_self_eq_zero.1 (h4 x), zero_mul]
    set N := E (fun x => F x * F x) + E (fun x => G x * G x) with hNdef
    set c := (√N)⁻¹
    have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hN)
    have hc2 : N * c ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
    have hs : ∀ a b : S → ℝ, E (fun x => c * a x * (c * b x)) = c ^ 2 * E fun x => a x * b x :=
      fun a b => by rw [← hEmul]; exact hEcongr fun x => by ring
    refine Or.inr ⟨hN, (fun x => c * F x, fun x => c * G x), ⟨fun x y hxy => ?_, fun x y hxy => ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hφ hxy) _) hc.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hψ hxy) _) hc.le
    · exact (hEmul c F).trans (by rw [hcent0, mul_zero])
    · exact (hEmul c G).trans (by rw [hcent0, mul_zero])
    · change E (fun x => c * F x * (c * F x)) + E (fun x => c * G x * (c * G x)) = 1
      rw [hs, hs, ← hc2, hNdef]
      ring
    · change _ = N * (2 * E (fun x => c * F x * (c * G x)) + A * E (fun x => c * F x * (c * F x)) +
        C * E (fun x => c * G x * (c * G x)))
      rw [hs, hs, hs]
      linear_combination (-(2 * E (fun x => F x * G x) + A * E (fun x => F x * F x) +
        C * E (fun x => G x * G x))) * hc2
  simp only [sq (f _), sq (g _), sq (∑ x, _)]
  change 0 ≤ 2 * cv f g + A * cv f f + C * cv g g
  by_contra! hneg
  -- a pair in `K` with a negative value
  obtain ⟨u₀, hu₀, hΦ₀⟩ : ∃ u ∈ K, Φ u < 0 := by
    rcases hnorm f g hf hg with ⟨h2, h3, h4⟩ | ⟨hN, u, hu, h⟩
    · rw [h2, h3, h4] at hneg
      simp at hneg
    · rw [h] at hneg
      exact ⟨u, hu, not_le.1 fun h' => hneg.not_ge (mul_nonneg hN.le h')⟩
  -- the minimum of the form on `K`
  have hEcont : ∀ φ : (S → ℝ) × (S → ℝ) → S → ℝ, (∀ x, Continuous fun u => φ u x) →
      Continuous fun u => E (φ u) := fun φ hφ =>
    continuous_finsetSum _ fun x _ => continuous_const.mul (hφ x)
  have hΦc : Continuous Φ := by
    refine ((continuous_const.mul (hEcont _ fun x => ?_)).add
      (continuous_const.mul (hEcont _ fun x => ?_))).add
      (continuous_const.mul (hEcont _ fun x => ?_)) <;> fun_prop
  have hKcl : IsClosed K := by
    have c1 : IsClosed {u : (S → ℝ) × (S → ℝ) | Monotone u.1} :=
      isClosed_monotone.preimage continuous_fst
    have c2 : IsClosed {u : (S → ℝ) × (S → ℝ) | Monotone u.2} :=
      isClosed_monotone.preimage continuous_snd
    have c3 : IsClosed {u : (S → ℝ) × (S → ℝ) | E u.1 = 0} :=
      isClosed_eq (hEcont _ fun x => by fun_prop) continuous_const
    have c4 : IsClosed {u : (S → ℝ) × (S → ℝ) | E u.2 = 0} :=
      isClosed_eq (hEcont _ fun x => by fun_prop) continuous_const
    have c5 : IsClosed {u : (S → ℝ) × (S → ℝ) |
        E (fun x => u.1 x * u.1 x) + E (fun x => u.2 x * u.2 x) = 1} :=
      isClosed_eq ((hEcont _ fun x => by fun_prop).add (hEcont _ fun x => by fun_prop))
        continuous_const
    exact c1.inter (c2.inter (c3.inter (c4.inter c5)))
  have hKco : IsCompact K := by
    -- the values of the functions in `K` are bounded
    let M : S → ℝ := fun x => 1 + (m x)⁻¹
    have hbound : ∀ φ : S → ℝ, E (fun x => φ x * φ x) ≤ 1 → ∀ x, φ x ∈ Set.Icc (-M x) (M x) :=
      fun φ hφ x => by
        have h2 : m x * (φ x * φ x) ≤ 1 := (single_le_sum (f := fun x => m x * (φ x * φ x))
          (fun y _ => mul_nonneg (hm y).le (mul_self_nonneg _)) (mem_univ x)).trans hφ
        have h3 : φ x * φ x ≤ (m x)⁻¹ := by rwa [← one_div, le_div_iff₀' (hm x)]
        have h4 : 0 < (m x)⁻¹ := inv_pos.2 (hm x)
        refine abs_le.1 (abs_le_of_sq_le_sq ?_ (by simp only [M]; linarith))
        simp only [M, sq]
        linarith [mul_self_nonneg (m x)⁻¹]
    refine ((isCompact_univ_pi fun x => isCompact_Icc (a := -M x) (b := M x)).prod
      (isCompact_univ_pi fun x => isCompact_Icc (a := -M x) (b := M x))).of_isClosed_subset hKcl ?_
    rintro ⟨φ, ψ⟩ ⟨-, -, -, -, h5⟩
    have h2 : 0 ≤ E fun x => φ x * φ x := hEnn fun x => mul_self_nonneg _
    have h3 : 0 ≤ E fun x => ψ x * ψ x := hEnn fun x => mul_self_nonneg _
    dsimp only at h5
    exact ⟨fun x _ => hbound φ (by linarith) x, fun x _ => hbound ψ (by linarith) x⟩
  obtain ⟨⟨f, g⟩, ⟨hf, hg, hf0, hg0, hfg⟩, hmin⟩ := hKco.exists_isMinOn ⟨u₀, hu₀⟩ hΦc.continuousOn
  dsimp only at hf hg hf0 hg0 hfg
  obtain ⟨r, hr⟩ : ∃ r, -Φ (f, g) = r := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith [(isMinOn_iff.1 hmin) u₀ hu₀]
  have hΦfg : 2 * E (fun x => f x * g x) + (A + r) * E (fun x => f x * f x) +
      (C + r) * E (fun x => g x * g x) = 0 := by
    simp only [Φ] at hr
    linear_combination r * hfg - hr
  -- by scaling, the minimum gives an inequality for all pairs of increasing functions
  have hall : ∀ φ ψ : S → ℝ, Monotone φ → Monotone ψ →
      0 ≤ 2 * cv φ ψ + (A + r) * cv φ φ + (C + r) * cv ψ ψ := fun φ ψ hφ hψ => by
    rcases hnorm φ ψ hφ hψ with ⟨h2, h3, h4⟩ | ⟨hN, u, hu, h⟩
    · rw [h2, h3, h4]; simp
    · have h5 := mul_nonneg hN.le (show 0 ≤ Φ u + r by linarith [(isMinOn_iff.1 hmin) u hu])
      linarith
  have hcvs : ∀ φ v : S → ℝ, ∀ s : ℝ, E φ = 0 →
      cv (fun x => φ x + s * v x) (fun x => φ x + s * v x) =
      E (fun x => φ x * φ x) + 2 * s * E (fun x => φ x * v x) + s ^ 2 * cv v v := fun φ v s h0 => by
    simp only [cv]
    rw [hEcongr fun x => show (φ x + s * v x) * (φ x + s * v x) =
      φ x * φ x + (2 * s * (φ x * v x) + s ^ 2 * (v x * v x)) by ring, hEadd, hEadd, hEadd, hEmul,
      hEmul, hEmul, h0]
    ring
  -- the lowest level of `f`
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max g
  have hpos : ∀ {p : S → Prop} [DecidablePred p] (z : S), p z →
      0 < E fun x => if p x then 1 else 0 := fun {p} _ z hz =>
    (hm z).trans_le ((by simp [hz] : m z = m z * if p z then 1 else 0).trans_le
      (single_le_sum (f := fun x => m x * if p x then 1 else 0)
        (fun y _ => mul_nonneg (hm y).le (by split_ifs <;> norm_num)) (mem_univ z)))
  -- a small change of `f` at its lowest level
  have hT : (A + r) * -f x₀ ≤ g y₀ := by
    set v : S → ℝ := fun x => if f x = f x₀ then 1 else 0 with hv
    have hb : 0 ≤ E (fun x => v x * g x) + (A + r) * E fun x => f x * v x := by
      refine nonneg_of_eventually_nonneg (c := (A + r) * cv v v) ?_
      filter_upwards [eventually_monotone_add_mul hf (v := v)
        fun x y _ he => by simp only [hv, he, le_refl]] with s hs
      have h2 := hall _ g hs hg
      rw [hcvs f v s hf0] at h2
      simp only [cv, hg0, mul_zero, sub_zero] at h2
      rw [hEcongr fun x => show (f x + s * v x) * g x = f x * g x + s * (v x * g x) by ring, hEadd,
        hEmul] at h2
      simp only [cv]
      linarith
    have h2 : E (fun x => f x * v x) = f x₀ * E v := by
      rw [← hEmul]
      exact hEcongr fun x => by by_cases hx : f x = f x₀ <;> simp [hv, hx]
    have h3 : E (fun x => v x * g x) ≤ g y₀ * E v := by
      rw [← hEmul]
      exact hEmono fun x => by by_cases hx : f x = f x₀ <;> simp [hv, hx, hy₀ x]
    have h4 : 0 < E v := hpos x₀ rfl
    refine le_of_mul_le_mul_right ?_ h4
    rw [h2] at hb
    linarith
  -- a small change of `g` at its highest level
  have hl : (C + r) * g y₀ ≤ (1 - q) * -f x₀ := by
    set v : S → ℝ := fun x => if g x = g y₀ then 1 else 0 with hv
    have hvm : Monotone v := fun x y hxy => by
      by_cases hx : g x = g y₀
      · have hy : g y = g y₀ := le_antisymm (hy₀ y) (hx ▸ hg hxy)
        simp [hv, hx, hy]
      · simp only [hv, hx, ite_false]
        split_ifs <;> norm_num
    have hb : 0 ≤ E (fun x => f x * -v x) + (C + r) * E fun x => g x * -v x := by
      refine nonneg_of_eventually_nonneg (c := (C + r) * cv (fun x => -v x) fun x => -v x) ?_
      filter_upwards [eventually_monotone_add_mul hg (v := fun x => -v x)
        fun x y _ he => by simp only [hv, he, le_refl]] with s hs
      have h2 := hall f _ hf hs
      rw [hcvs g (fun x => -v x) s hg0] at h2
      simp only [cv, hf0, zero_mul, sub_zero] at h2
      rw [hEcongr fun x => show f x * (g x + s * -v x) = f x * g x + s * (f x * -v x) by ring,
        hEadd, hEmul] at h2
      simp only [cv]
      linarith
    have hneg' : ∀ φ : S → ℝ, E (fun x => φ x * -v x) = -E fun x => φ x * v x := fun φ => by
      rw [hEcongr fun x => show φ x * -v x = -1 * (φ x * v x) by ring, hEmul, neg_one_mul]
    have h2 : E (fun x => g x * v x) = g y₀ * E v := by
      rw [← hEmul]
      exact hEcongr fun x => by by_cases hx : g x = g y₀ <;> simp [hv, hx]
    have h3 : 0 < E v := hpos y₀ rfl
    -- the hypothesis for `f + l` and the highest level of `g`
    have h4 : q * E (fun x => f x + -f x₀) * E v ≤ E fun x => (f x + -f x₀) * v x :=
      hH _ v (fun x y hxy => add_le_add_left (hf hxy) _) hvm
        (fun x => by linarith [hx₀ x]) fun x => by simp only [hv]; split_ifs <;> norm_num
    rw [hEcongr fun x => show (f x + -f x₀) * v x = f x * v x + -f x₀ * v x by ring, hEadd, hEadd,
      hEmul, hEc, hf0] at h4
    rw [hneg', hneg', h2] at hb
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  -- so the lowest value of `f` is zero, and `f` vanishes
  have hx0 : 0 ≤ -f x₀ := by
    have h2 : E (fun _ => f x₀) ≤ E f := hEmono hx₀
    rw [hEc, hf0] at h2
    linarith
  rcases hx0.eq_or_lt with h2 | h2
  · have h3 : ∀ x, f x = 0 := hEzero (fun x => by linarith [hx₀ x]) hf0
    have h4 : E (fun x => f x * g x) = 0 := (hEcongr fun x => by rw [h3, zero_mul]).trans (hEc 0)
    have h5 : E (fun x => f x * f x) = 0 := (hEcongr fun x => by rw [h3, zero_mul]).trans (hEc 0)
    rw [h5, zero_add] at hfg
    rw [h4, h5, hfg] at hΦfg
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hT (add_pos hC hr0).le
    have h4 : (A + r) * (C + r) ≤ 1 - q := le_of_mul_le_mul_right (by linarith) h2
    linarith [mul_pos hr0 hr0, mul_pos hA hr0, mul_pos hC hr0]

/-- **Correlation given an increasing event.** Let `Q` be an increasing event of independent bits
with biases in `(0, 1)`, with probability `q`, and write `M φ = E[φ; Q]`. For increasing `f`, `g`
and `A, C > 0` with `A C ≥ 1 - q`,
`0 ≤ 2 (q M(f g) - M f M g) + A (q M(f²) - (M f)²) + C (q M(g²) - (M g)²)`: given `Q`, the
correlation coefficient of `f` and `g` is at least `-√(1 - q)`. -/
theorem conditional_angle {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : FullSupport p) {Q : Set (ι → Bool)} (hQ : IsUpperSet Q) {A C : ℝ} (hA : 0 < A)
    (hC : 0 < C) (hAC : 1 - bernProb p Q ≤ A * C) {f g : (ι → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) :
    0 ≤ 2 * (bernProb p Q * bernExp p (fun x => f x * g x * Q.indicator 1 x) -
          bernExp p (fun x => f x * Q.indicator 1 x) * bernExp p fun x => g x * Q.indicator 1 x) +
      A * (bernProb p Q * bernExp p (fun x => f x ^ 2 * Q.indicator 1 x) -
          bernExp p (fun x => f x * Q.indicator 1 x) ^ 2) +
      C * (bernProb p Q * bernExp p (fun x => g x ^ 2 * Q.indicator 1 x) -
          bernExp p (fun x => g x * Q.indicator 1 x) ^ 2) := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp [bernExp_const]
  set q := bernProb p Q with hq
  -- integrals over `Q` as sums over the subtype
  have hM : ∀ φ : (ι → Bool) → ℝ,
      bernExp p (fun x => φ x * Q.indicator 1 x) = ∑ x : Q, bernWeight p x * φ x := fun φ => by
    rw [← sum_subtype (univ.filter (· ∈ Q)) (by simp) fun x => bernWeight p x * φ x, sum_filter]
    exact sum_congr rfl fun x _ => by by_cases hx : x ∈ Q <;> simp [hx]
  have hqs : q = ∑ x : Q, bernWeight p x := by
    have h := hM fun _ => 1
    simp only [one_mul, mul_one] at h
    exact h
  have hq0 : 0 < q := hqs ▸ sum_pos (fun x _ => bernWeight_pos hp x) ⟨⟨z, hz⟩, mem_univ _⟩
  -- the zero extension of a nonnegative increasing function on `Q`
  have hext : ∀ φ : Q → ℝ, Monotone φ → (∀ x, 0 ≤ φ x) →
      Monotone fun x => if h : x ∈ Q then φ ⟨x, h⟩ else 0 := fun φ hφ h0 x y hxy => by
    by_cases hx : x ∈ Q
    · simp only [hx, hQ hxy hx, dite_true]
      exact hφ hxy
    · simp only [hx, dite_false]
      split_ifs
      exacts [h0 _, le_rfl]
  have hextE : ∀ φ : Q → ℝ, bernExp p (fun x => if h : x ∈ Q then φ ⟨x, h⟩ else 0) =
      ∑ x : Q, bernWeight p x * φ x := fun φ => by
    have h := hM fun x => if h : x ∈ Q then φ ⟨x, h⟩ else 0
    refine (bernExp_congr p fun x => ?_).trans (h.trans (sum_congr rfl fun x _ => by simp))
    by_cases hx : x ∈ Q <;> simp [hx]
  have hdiv : ∀ φ : Q → ℝ, ∑ x : Q, bernWeight p x / q * φ x =
      (∑ x : Q, bernWeight p x * φ x) / q := fun φ => by
    rw [sum_div]
    exact sum_congr rfl fun x _ => div_mul_eq_mul_div _ _ _
  have key := two_mul_cov_add_nonneg_of_harris (S := Q) (m := fun x => bernWeight p x / q)
    (fun x => div_pos (bernWeight_pos hp x) hq0) (by rw [← sum_div, ← hqs, div_self hq0.ne'])
    (q := q) (fun φ ψ hφ hψ h0 h0' => ?_) hA hC hAC (f := fun x => f x) (g := fun x => g x)
    (fun x y hxy => hf hxy) fun x y hxy => hg hxy
  · simp only [hdiv] at key
    rw [hM (fun x => f x * g x), hM f, hM g, hM (fun x => f x ^ 2), hM (fun x => g x ^ 2)]
    refine (mul_nonneg (pow_pos hq0 2).le key).trans_eq ?_
    field_simp
  · have hmul : bernExp p (fun x => (if h : x ∈ Q then φ ⟨x, h⟩ else 0) *
        if h : x ∈ Q then ψ ⟨x, h⟩ else 0) = ∑ x : Q, bernWeight p x * (φ x * ψ x) := by
      rw [← hextE fun x => φ x * ψ x]
      exact bernExp_congr p fun x => by by_cases hx : x ∈ Q <;> simp [hx]
    have h : (∑ x : Q, bernWeight p x * φ x) * ∑ x : Q, bernWeight p x * ψ x ≤
        ∑ x : Q, bernWeight p x * (φ x * ψ x) := by
      rw [← hextE, ← hextE, ← hmul]
      exact bernExp_mul_bernExp_le_bernExp_mul hp.isBias (hext φ hφ h0) (hext ψ hψ h0')
    rw [hdiv, hdiv, hdiv]
    refine Eq.trans_le ?_ (div_le_div_of_nonneg_right h hq0.le)
    field_simp

end PosetLaws.Tools
