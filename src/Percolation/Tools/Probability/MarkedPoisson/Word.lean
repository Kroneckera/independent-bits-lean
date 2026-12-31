/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Marked

/-!
# Nonnegative functionals of marked words

We integrate lists of pairs consisting of a label and a mark. Occupation agrees
with the Bernoulli law. We give the correspondence with bounded real integrals.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- `ℝ≥0∞`-valued marked Poisson expectation of a functional on `List (E × ℝ)`. -/
noncomputable def poissonLIntegral {E : Type*} [Fintype E] (r : E → ℝ)
    (F : List (E × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ f, r f) / (m.factorial : ℝ)) *
    ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
      ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m

/-- Bridge from `markedPoissonExp` to `poissonLIntegral` for nonnegative bounded functionals. -/
theorem poissonLIntegral_eq_ofReal_markedPoissonExp {E : Type*} [Fintype E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {f : List (E × ℝ) → ℝ} {C : ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hfC : ∀ w, f w ≤ C)
    (hfm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => f (List.ofFn fun k => (π k, u k)))) :
    poissonLIntegral r (fun w => ENNReal.ofReal (f w)) =
      ENNReal.ofReal (markedPoissonExp r fun _ π _ u => f (List.ofFn fun k => (π k, u k))) := by
  have hC0 : 0 ≤ C := (hf0 []).trans (hfC [])
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (f (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m =
      ENNReal.ofReal (poissonTerm r (fun m π _ u => f (List.ofFn fun k => (π k, u k))) m) := by
    intro m
    simp only [poissonTerm, integral_const, probReal_univ, one_smul]
    have hsum : ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (f (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m =
        ENNReal.ofReal (∑ π : Fin m → E, (∏ k, r (π k)) *
          ∫ u : Fin m → ℝ, f (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun π _ =>
        mul_nonneg (Finset.prod_nonneg fun k _ => hr _) (integral_nonneg fun _ => hf0 _))]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hint : Integrable (fun u : Fin m → ℝ => f (List.ofFn fun k => (π k, u k)))
          (unitCubeMeas m) :=
        (integrable_const C).mono' (hfm m π).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (hf0 _)]; exact hfC _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => hf0 _),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hr _)]
    rw [hsum, ← ENNReal.ofReal_mul (by positivity)]
  unfold poissonLIntegral markedPoissonExp
  simp_rw [hterm]
  have hs : Summable (poissonTerm r fun m π _ u => f (List.ofFn fun k => (π k, u k))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((Real.summable_pow_div_factorial (∑ e, r e)).mul_left (Real.exp (-∑ e, r e) * C))
    · simp only [poissonTerm, integral_const, probReal_univ, one_smul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => hr _) (integral_nonneg fun _ => hf0 _))
    · simp only [poissonTerm, integral_const, probReal_univ, one_smul]
      have hbd : ∑ π : Fin m → E, (∏ k, r (π k)) *
            ∫ u, f (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m ≤ C * (∑ e, r e) ^ m := by
        rw [Fintype.sum_pow r m, Finset.mul_sum]
        refine Finset.sum_le_sum fun π _ => ?_
        have hint : Integrable (fun u : Fin m → ℝ => f (List.ofFn fun k => (π k, u k)))
            (unitCubeMeas m) :=
          (integrable_const C).mono' (hfm m π).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u => by
              rw [Real.norm_of_nonneg (hf0 _)]; exact hfC _)
        have hle : ∫ u, f (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m ≤ C := by
          calc ∫ u, f (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m
              ≤ ∫ _, C ∂unitCubeMeas m := integral_mono hint (integrable_const C) fun _ => hfC _
            _ = C := by simp
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun k _ => hr _)
      calc Real.exp (-∑ e, r e) / (m.factorial : ℝ) *
            ∑ π : Fin m → E, (∏ k, r (π k)) *
              ∫ u, f (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m
          ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) * (C * (∑ e, r e) ^ m) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = Real.exp (-∑ e, r e) * C * ((∑ e, r e) ^ m / (m.factorial : ℝ)) := by ring
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by
    simp only [poissonTerm, integral_const, probReal_univ, one_smul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ =>
      mul_nonneg (Finset.prod_nonneg fun k _ => hr _) (integral_nonneg fun _ => hf0 _))) hs]

/-- Splitting `unitCubeMeas m` across an equivalence `Fin q ⊕ Fin n ≃ Fin m`. -/
theorem lintegral_unitCubeMeas_sumEquiv {m q n : ℕ} (e : Fin q ⊕ Fin n ≃ Fin m)
    {Φ : (Fin m → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ u : Fin m → ℝ, Φ u ∂unitCubeMeas m =
      ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
        Φ (fun k => Sum.elim u₁ u₂ (e.symm k)) ∂unitCubeMeas n ∂unitCubeMeas q := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  have : ∀ _ : Fin m, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  have : ∀ _ : Fin q, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  have : ∀ _ : Fin n, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  have : ∀ _ : Fin q ⊕ Fin n, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  let ψ : (Fin q → ℝ) × (Fin n → ℝ) → (Fin m → ℝ) :=
    fun p k => Sum.elim p.1 p.2 (e.symm k)
  have hψm : Measurable ψ := Measurable.of_eval fun k => by
    cases h : e.symm k with
    | inl i =>
      simp only [ψ, h, Sum.elim_inl]
      exact (measurable_pi_apply i).comp measurable_fst
    | inr j =>
      simp only [ψ, h, Sum.elim_inr]
      exact (measurable_pi_apply j).comp measurable_snd
  have hmap : ((unitCubeMeas q).prod (unitCubeMeas n)).map ψ = unitCubeMeas m := by
    unfold unitCubeMeas
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hψm (MeasurableSet.univ_pi hs)]
    let s₁ : Fin q → Set ℝ := fun i => s (e (.inl i))
    let s₂ : Fin n → Set ℝ := fun j => s (e (.inr j))
    have hpre : ψ ⁻¹' Set.univ.pi s = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
      ext ⟨u₁, u₂⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ψ, s₁, s₂]
      constructor
      · intro h; exact ⟨fun i => by simpa using h (e (.inl i)),
          fun j => by simpa using h (e (.inr j))⟩
      · rintro ⟨h1, h2⟩ k
        cases hk : e.symm k with
        | inl i => have hek : e (.inl i) = k := by rw [← hk, Equiv.apply_symm_apply]
                   simpa [hek] using h1 i
        | inr j => have hek : e (.inr j) = k := by rw [← hk, Equiv.apply_symm_apply]
                   simpa [hek] using h2 j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hprod := Fintype.prod_equiv e (fun x => μ₁ (s (e x))) (fun k => μ₁ (s k)) (fun _ => rfl)
    rw [Fintype.prod_sum_type] at hprod
    exact hprod
  rw [← hmap, lintegral_map hΦ hψm]
  exact lintegral_prod (fun p => Φ (ψ p)) (hΦ.comp hψm).aemeasurable
/-- Edge occupancy indicator of a marked atom list `w : List (E × ℝ)`. -/
def wordOccupied {E : Type*} [DecidableEq E] (w : List (E × ℝ)) : E → Bool :=
  fun e => by classical exact decide (∃ p ∈ w, p.1 = e)

/-- `wordOccupied` is invariant under list permutations. -/
theorem wordOccupied_perm {E : Type*} [DecidableEq E] {w₁ w₂ : List (E × ℝ)}
    (h : w₁.Perm w₂) : wordOccupied w₁ = wordOccupied w₂ := by
  funext e
  simp only [wordOccupied]
  exact decide_eq_decide.2 (exists_congr fun p => and_congr h.mem_iff Iff.rfl)

/-- `wordOccupied` of `List.ofFn (fun k => (π k, u k))` agrees with `occupied π`. -/
theorem wordOccupied_ofFn {E : Type*} [DecidableEq E] {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    wordOccupied (List.ofFn fun k => (π k, u k)) = occupied π := by
  funext e
  simp only [wordOccupied, occupied]
  refine decide_eq_decide.2 ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(π k, u k), List.mem_ofFn.2 ⟨k, rfl⟩, rfl⟩

/-- `wordOccupied` of an appended list is the pointwise disjunction. -/
theorem wordOccupied_append {E : Type*} [DecidableEq E] (w₁ w₂ : List (E × ℝ)) :
    wordOccupied (w₁ ++ w₂) = fun e => wordOccupied w₁ e || wordOccupied w₂ e := by
  funext e
  simp only [wordOccupied, List.mem_append]
  by_cases h1 : ∃ p ∈ w₁, p.1 = e
  · obtain ⟨p, hp, rfl⟩ := h1
    have h1' : ∃ q ∈ w₁, q.1 = p.1 := ⟨p, hp, rfl⟩
    have ha : ∃ q, (q ∈ w₁ ∨ q ∈ w₂) ∧ q.1 = p.1 := ⟨p, Or.inl hp, rfl⟩
    simp [h1', ha]
  · by_cases h2 : ∃ p ∈ w₂, p.1 = e
    · obtain ⟨p, hp, rfl⟩ := h2
      have h2' : ∃ q ∈ w₂, q.1 = p.1 := ⟨p, hp, rfl⟩
      have ha : ∃ q, (q ∈ w₁ ∨ q ∈ w₂) ∧ q.1 = p.1 := ⟨p, Or.inr hp, rfl⟩
      simp [h1, h2', ha]
    · have hno : ¬∃ p, (p ∈ w₁ ∨ p ∈ w₂) ∧ p.1 = e := by
        rintro ⟨p, hp | hp, rfl⟩
        · exact h1 ⟨p, hp, rfl⟩
        · exact h2 ⟨p, hp, rfl⟩
      simp [h1, h2, hno]

/-- Mapping marks of a word preserves `wordOccupied`. -/
theorem wordOccupied_map_snd {E : Type*} [DecidableEq E] (f : E → ℝ → ℝ) (w : List (E × ℝ)) :
    wordOccupied (w.map fun p => (p.1, f p.1 p.2)) = wordOccupied w := by
  funext e
  simp only [wordOccupied]
  refine decide_eq_decide.2 ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, f p.1 p.2), List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩

/-- Monotonicity of `poissonLIntegral`. -/
theorem poissonLIntegral_mono {E : Type*} [Fintype E] {r : E → ℝ}
    {F G : List (E × ℝ) → ℝ≥0∞} (hFG : ∀ w, F w ≤ G w) :
    poissonLIntegral r F ≤ poissonLIntegral r G := by
  unfold poissonLIntegral
  refine tsum_le_tsum (fun m => mul_le_mul_right (Finset.sum_le_sum fun π _ =>
    mul_le_mul_right (lintegral_mono fun u => hFG _) _) _)

/-- Pulling a finite constant out of `poissonLIntegral`. -/
theorem poissonLIntegral_const_mul {E : Type*} [Fintype E] (r : E → ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (F : List (E × ℝ) → ℝ≥0∞) :
    poissonLIntegral r (fun w => c * F w) = c * poissonLIntegral r F := by
  unfold poissonLIntegral
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [lintegral_const_mul' _ _ hc]

/-- `poissonLIntegral` of a nonnegative occupancy functional equals
`ENNReal.ofReal (bernExp ...)`. -/
theorem poissonLIntegral_occupied_eq_bernExp {E : Type*} [Fintype E] [DecidableEq E]
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {Ψ : (E → Bool) → ℝ} (hΨ : ∀ ω, 0 ≤ Ψ ω) :
    poissonLIntegral r (fun w => ENNReal.ofReal (Ψ (wordOccupied w))) =
      ENNReal.ofReal (bernExp (rateBias r) Ψ) := by
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty Ψ
  have hle : ∀ w : List (E × ℝ), Ψ (wordOccupied w) ≤ C := fun w =>
    Finset.le_sup' Ψ (Finset.mem_univ (wordOccupied w))
  have hm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => Ψ (wordOccupied (List.ofFn fun k => (π k, u k)))) := by
    intro m π
    simp_rw [wordOccupied_ofFn]
    exact measurable_const
  rw [poissonLIntegral_eq_ofReal_markedPoissonExp hr (fun w => hΨ _) hle hm]
  congr 1
  simp_rw [wordOccupied_ofFn]
  exact markedPoissonExp_occupied r Ψ

/-- `poissonLIntegral` of `1` is `1`. -/
theorem poissonLIntegral_one {E : Type*} [Fintype E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    poissonLIntegral r (fun _ => 1) = 1 := by
  classical
  have h := poissonLIntegral_occupied_eq_bernExp hr (Ψ := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [bernExp_const, ENNReal.ofReal_one] at h
  exact h

/-- `poissonLIntegral` of a constant `c` is `c`. -/
theorem poissonLIntegral_const {E : Type*} [Fintype E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (c : ℝ≥0∞) : poissonLIntegral r (fun _ => c) = c := by
  by_cases hc : c = ⊤
  · subst hc
    unfold poissonLIntegral
    rw [eq_top_iff]
    refine le_trans ?_ (le_tsum (fun m : ℕ =>
      ENNReal.ofReal (Real.exp (-∑ f, r f) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u : Fin m → ℝ, (⊤ : ℝ≥0∞) ∂unitCubeMeas m) (0 : ℕ))
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, lintegral_const, measure_univ, mul_one]
    have hexp_pos : 0 < Real.exp (-∑ f : E, r f) := Real.exp_pos _
    have h0 : ENNReal.ofReal (Real.exp (-∑ f : E, r f)) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, hexp_pos]
    simp [Finset.univ_unique, ENNReal.mul_top h0]
  · have h := poissonLIntegral_const_mul r hc (fun _ => 1)
    simp only [mul_one, poissonLIntegral_one hr] at h
    exact h

/-- `poissonLIntegral` is invariant under replacing `F` by a pointwise a.e.-equivalent functional
on each `(m, π)` fiber. -/
theorem poissonLIntegral_congr_ae {E : Type*} [Fintype E] (r : E → ℝ)
    {F G : List (E × ℝ) → ℝ≥0∞}
    (h : ∀ (m : ℕ) (π : Fin m → E),
      (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))) =ᵐ[unitCubeMeas m]
        (fun u : Fin m → ℝ => G (List.ofFn fun k => (π k, u k)))) :
    poissonLIntegral r F = poissonLIntegral r G := by
  unfold poissonLIntegral
  refine tsum_congr fun m => congrArg _ (Finset.sum_congr rfl fun π _ =>
    congrArg _ (lintegral_congr_ae (h m π)))

/-! ### Shared combinatorics for splitting a `Fin m` index set -/

/-- Splitting the index set permutes the original list into the concatenation of the two parts. -/
theorem list_ofFn_perm_append_of_equiv {α : Type*} {m q : ℕ}
    (eSum : Fin q ⊕ Fin (m - q) ≃ Fin m) (g : Fin m → α) :
    (List.ofFn g).Perm
      (List.ofFn (fun i : Fin q => g (eSum (Sum.inl i))) ++
        List.ofFn (fun j : Fin (m - q) => g (eSum (Sum.inr j)))) := by
  rw [← List.ofFn_fin_append, ← Multiset.coe_eq_coe]
  let eFin : Fin (q + (m - q)) ≃ Fin m := finSumFinEquiv.symm.trans eSum
  have hfin : ∀ {N : ℕ} (h : Fin N → α),
      ((List.ofFn h : List α) : Multiset α) = (Finset.univ : Finset (Fin N)).val.map h :=
    fun h => by rw [List.ofFn_eq_map]; rfl
  have hbij : (Finset.univ : Finset (Fin (q + (m - q)))).val.map eFin =
      (Finset.univ : Finset (Fin m)).val :=
    congrArg Finset.val (Finset.map_univ_equiv eFin)
  rw [hfin g, hfin, ← hbij, Multiset.map_map]
  congr 1; funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> simp [eFin]

private theorem tsum_nat_range_sub (T : ℕ → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑ q ∈ Finset.range (m + 1), T q (m - q) = ∑' q : ℕ, ∑' n : ℕ, T q n := by
  let ePair : ℕ × ℕ ≃ Σ m : ℕ, Fin (m + 1) :=
    { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      invFun := fun s => (s.2.val, s.1 - s.2.val)
      left_inv := fun ⟨q, n⟩ => by simp
      right_inv := fun ⟨m, q⟩ => by
        have hqm : q.val ≤ m := Nat.lt_succ_iff.1 q.isLt
        refine Sigma.ext (by dsimp only; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp only; omega)).2 rfl }
  calc ∑' m : ℕ, ∑ q ∈ Finset.range (m + 1), T q (m - q)
      = ∑' m : ℕ, ∑ q : Fin (m + 1), T q.val (m - q.val) :=
        tsum_congr fun m => (Fin.sum_univ_eq_sum_range (fun q => T q (m - q)) (m + 1)).symm
    _ = ∑' m : ℕ, ∑' q : Fin (m + 1), T q.val (m - q.val) :=
        tsum_congr fun m => (tsum_fintype _).symm
    _ = ∑' s : (Σ m : ℕ, Fin (m + 1)), T s.2.val (s.1 - s.2.val) := (tsum_sigma _).symm
    _ = ∑' p : ℕ × ℕ, T p.1 p.2 := by
        rw [← Equiv.tsum_eq ePair]
        exact tsum_congr fun ⟨q, n⟩ => by simp [ePair]
    _ = ∑' q : ℕ, ∑' n : ℕ, T q n := tsum_prod'

/-- The binomial multiplicity separates the two Poisson normalizing coefficients. -/
theorem poisson_choose_coeff {a b : ℝ} {m q : ℕ} (hqm : q ≤ m) :
    ENNReal.ofReal (Real.exp (-(a + b)) / (m.factorial : ℝ)) * (m.choose q : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-a) / (q.factorial : ℝ)) *
        ENNReal.ofReal (Real.exp (-b) / ((m - q).factorial : ℝ)) := by
  have h1 : 0 ≤ Real.exp (-(a + b)) / (m.factorial : ℝ) := by positivity
  have h2 : 0 ≤ Real.exp (-a) / (q.factorial : ℝ) := by positivity
  rw [show (m.choose q : ℝ≥0∞) = ENNReal.ofReal (m.choose q : ℝ) by simp,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
  congr 1
  have hch : (m.choose q : ℝ) * (q.factorial : ℝ) * ((m - q).factorial : ℝ) = (m.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqm
  have hch_ne : (m.choose q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hqm).ne'
  have hfq : (q.factorial : ℝ) ≠ 0 := by positivity
  have hfn : ((m - q).factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [neg_add, Real.exp_add]
  rw [hexp, ← hch]
  field_simp [hch_ne, hfq, hfn]

/-- Enumerate the selected positions. -/
noncomputable def subsetEquivIn {m : ℕ} (S : Finset (Fin m)) :
    Fin S.card ≃ {k : Fin m // k ∈ S} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

/-- Enumerate the complementary positions. -/
noncomputable def subsetEquivOut {m : ℕ} (S : Finset (Fin m)) :
    Fin (m - S.card) ≃ {k : Fin m // k ∉ S} :=
  (Fintype.equivFinOfCardEq (by
    have hcard_c : Sᶜ.card = m - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h1 : Fintype.card {k : Fin m // k ∉ S} = Fintype.card {k : Fin m // k ∈ Sᶜ} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm)
    rw [h1, Fintype.card_coe, hcard_c])).symm

/-- Enumerate the positions of a word by a subset and its complement. -/
noncomputable def subsetSumEquiv {m : ℕ} (S : Finset (Fin m)) :
    Fin S.card ⊕ Fin (m - S.card) ≃ Fin m where
  toFun := Sum.elim (fun i => (subsetEquivIn S i).val) (fun j => (subsetEquivOut S j).val)
  invFun := fun k =>
    if hk : k ∈ S then Sum.inl ((subsetEquivIn S).symm ⟨k, hk⟩)
    else Sum.inr ((subsetEquivOut S).symm ⟨k, hk⟩)
  left_inv := fun x => by
    cases x with
    | inl i => simp [(subsetEquivIn S i).property]
    | inr j => simp [(subsetEquivOut S j).property]
  right_inv := fun k => by by_cases hk : k ∈ S <;> simp [hk]

/-- The left summand enumerates positions in the subset. -/
theorem subsetSumEquiv_inl_mem {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) :
    subsetSumEquiv S (Sum.inl i) ∈ S :=
  (subsetEquivIn S i).property

/-- The right summand enumerates positions in the complement. -/
theorem subsetSumEquiv_inr_notMem {m : ℕ} (S : Finset (Fin m)) (j : Fin (m - S.card)) :
    subsetSumEquiv S (Sum.inr j) ∉ S :=
  (subsetEquivOut S j).property

/-- Reindex a product over selected positions. -/
theorem prod_subsetSumEquiv_in {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℝ) :
    ∏ k ∈ S, g k = ∏ i : Fin S.card, g (subsetSumEquiv S (Sum.inl i)) := by
  have h1 : ∏ k ∈ S, g k = ∏ x : {k : Fin m // k ∈ S}, g x.val :=
    (Finset.prod_coe_sort S g).symm
  rw [h1, ← Fintype.prod_equiv (subsetEquivIn S)
    (fun i => g (subsetEquivIn S i).val) (fun x => g x.val) (fun _ => rfl)]
  rfl

/-- Reindex a product over the remaining positions. -/
theorem prod_subsetSumEquiv_out {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℝ) :
    ∏ k ∈ Sᶜ, g k = ∏ j : Fin (m - S.card), g (subsetSumEquiv S (Sum.inr j)) := by
  have h1 : ∏ k ∈ Sᶜ, g k = ∏ x : {k : Fin m // k ∈ Sᶜ}, g x.val :=
    (Finset.prod_coe_sort Sᶜ g).symm
  let e : {k : Fin m // k ∉ S} ≃ {k : Fin m // k ∈ Sᶜ} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
  rw [h1, ← Fintype.prod_equiv ((subsetEquivOut S).trans e)
    (fun j => g (subsetEquivOut S j).val) (fun x => g x.val) (fun _ => rfl)]
  rfl

private theorem measurable_inner_append {E : Type*} {F : List (E × ℝ) → ℝ≥0∞}
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))))
    (f₁ f₂ : E → ℝ → ℝ) (hf₁ : ∀ e, Measurable (f₁ e)) (hf₂ : ∀ e, Measurable (f₂ e))
    {q n : ℕ} (ρ₁ : Fin q → E) (ρ₂ : Fin n → E) :
    Measurable fun u₁ : Fin q → ℝ =>
      ∫⁻ u₂ : Fin n → ℝ,
        F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
          List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j)))) ∂unitCubeMeas n := by
  let π₀ : Fin (q + n) → E := Fin.append ρ₁ ρ₂
  have hm_pair : Measurable fun p : (Fin q → ℝ) × (Fin n → ℝ) =>
      F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (p.1 i))) ++
        List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (p.2 j)))) := by
    have hcomp : (fun p : (Fin q → ℝ) × (Fin n → ℝ) =>
        F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (p.1 i))) ++
          List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (p.2 j))))) =
        (fun u : Fin (q + n) → ℝ => F (List.ofFn fun k => (π₀ k, u k))) ∘
          fun p => Fin.append (fun i => f₁ (ρ₁ i) (p.1 i)) (fun j => f₂ (ρ₂ j) (p.2 j)) := by
      funext ⟨u₁, u₂⟩
      dsimp only [Function.comp_apply]
      rw [← List.ofFn_fin_append]
      congr 1; congr 1; funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [π₀]
    rw [hcomp]
    refine (hFm (q + n) π₀).comp (Measurable.of_eval fun k => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact (hf₁ (ρ₁ i)).comp ((measurable_pi_apply i).comp measurable_fst)
    · simp only [Fin.append_right]
      exact (hf₂ (ρ₂ j)).comp ((measurable_pi_apply j).comp measurable_snd)
  exact hm_pair.lintegral_prod_right'

private theorem poissonLIntegral_push_outer {E : Type*} [Fintype E] {r₂ : E → ℝ}
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))))
    (f₁ f₂ : E → ℝ → ℝ) (hf₁ : ∀ e, Measurable (f₁ e)) (hf₂ : ∀ e, Measurable (f₂ e))
    {q : ℕ} (ρ₁ : Fin q → E) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
      ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
        ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
          F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
            List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
              ∂unitCubeMeas n ∂unitCubeMeas q =
    ∫⁻ u₁ : Fin q → ℝ,
      poissonLIntegral r₂ (fun w₂ =>
        F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
          w₂.map fun p => (p.1, f₂ p.1 p.2))) ∂unitCubeMeas q := by
  have hm : ∀ (n : ℕ) (ρ₂ : Fin n → E), Measurable fun u₁ : Fin q → ℝ =>
      ∫⁻ u₂ : Fin n → ℝ,
        F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
          List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j)))) ∂unitCubeMeas n :=
    fun n ρ₂ => measurable_inner_append hFm f₁ f₂ hf₁ hf₂ ρ₁ ρ₂
  have hpush : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
        ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
          ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
            F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
              List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                ∂unitCubeMeas n ∂unitCubeMeas q =
      ∫⁻ u₁ : Fin q → ℝ,
        ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
          ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₂ : Fin n → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
                List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                  ∂unitCubeMeas n ∂unitCubeMeas q := fun n => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_finsetSum _ fun ρ₂ _ => (hm n ρ₂).const_mul _]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hpush]
  rw [← lintegral_tsum fun n => (Measurable.const_mul
    (Finset.measurable_sum _ fun ρ₂ _ => (hm n ρ₂).const_mul _) _).aemeasurable]
  refine lintegral_congr fun u₁ => ?_
  unfold poissonLIntegral
  refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun ρ₂ _ =>
    congrArg _ (lintegral_congr fun u₂ => by simp [List.map_ofFn, Function.comp_def]))

/-- Regroup split terms by the two word lengths to obtain an iterated expectation. -/
theorem poissonLIntegral_assemble_split {E : Type*} [Fintype E]
    (r₁ r₂ : E → ℝ) {F : List (E × ℝ) → ℝ≥0∞}
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))))
    (f₁ f₂ : E → ℝ → ℝ) (hf₁ : ∀ e, Measurable (f₁ e)) (hf₂ : ∀ e, Measurable (f₂ e)) :
    ∑' m : ℕ, ∑ q ∈ Finset.range (m + 1),
      ENNReal.ofReal (Real.exp (-∑ e, r₁ e) / (q.factorial : ℝ)) *
        (ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / ((m - q).factorial : ℝ)) *
          ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
            ∑ ρ₂ : Fin (m - q) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
              ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin (m - q) → ℝ,
                F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
                  List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                    ∂unitCubeMeas (m - q) ∂unitCubeMeas q) =
    poissonLIntegral r₁ fun w₁ =>
      poissonLIntegral r₂ fun w₂ =>
        F (w₁.map (fun p => (p.1, f₁ p.1 p.2)) ++ w₂.map (fun p => (p.1, f₂ p.1 p.2))) := by
  let T : ℕ → ℕ → ℝ≥0∞ := fun q n =>
    ENNReal.ofReal (Real.exp (-∑ e, r₁ e) / (q.factorial : ℝ)) *
      (ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
        ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
                List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                  ∂unitCubeMeas n ∂unitCubeMeas q)
  change ∑' m : ℕ, ∑ q ∈ Finset.range (m + 1), T q (m - q) = _
  rw [tsum_nat_range_sub T]
  dsimp only [T]
  unfold poissonLIntegral
  refine tsum_congr fun q => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hmul_rho : ∀ (x : ℝ≥0∞) (g : (Fin q → E) → ℝ≥0∞),
      x * ∑ ρ₁ : Fin q → E, g ρ₁ = ∑ ρ₁ : Fin q → E, x * g ρ₁ :=
    fun x g => Finset.mul_sum Finset.univ g x
  simp_rw [hmul_rho]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun ρ₁ _ => ?_
  have hsw : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
        (ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
                List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                  ∂unitCubeMeas n ∂unitCubeMeas q) =
      ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
        (ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / (n.factorial : ℝ)) *
          ∑ ρ₂ : Fin n → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin n → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, f₁ (ρ₁ i) (u₁ i))) ++
                List.ofFn (fun j => (ρ₂ j, f₂ (ρ₂ j) (u₂ j))))
                  ∂unitCubeMeas n ∂unitCubeMeas q) := fun n => by ring
  simp_rw [hsw]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [poissonLIntegral_push_outer (r₂ := r₂) hFm f₁ f₂ hf₁ hf₂ ρ₁]
  unfold poissonLIntegral
  refine lintegral_congr fun u₁ => tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun ρ₂ _ =>
    congrArg _ (lintegral_congr fun u₂ => by simp [List.map_ofFn, Function.comp_def]))
/-- Congruence for `poissonLIntegral` allowing us to assume every atom edge has nonzero rate. -/
theorem poissonLIntegral_congr_ae_pos {E : Type*} [Fintype E] (r : E → ℝ)
    {F G : List (E × ℝ) → ℝ≥0∞}
    (h : ∀ (m : ℕ) (π : Fin m → E), (∀ k, r (π k) ≠ 0) →
      (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))) =ᵐ[unitCubeMeas m]
        (fun u : Fin m → ℝ => G (List.ofFn fun k => (π k, u k)))) :
    poissonLIntegral r F = poissonLIntegral r G := by
  unfold poissonLIntegral
  congr 1; funext m; congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hpos : ∀ k : Fin m, r (π k) ≠ 0
  · rw [MeasureTheory.lintegral_congr_ae (h m π hpos)]
  · push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    have hprod : ∏ j : Fin m, r (π j) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    simp [hprod]

/-- Almost every point of `unitCubeMeas m` lies strictly in `(0, 1)^m`. -/
theorem ae_unitCubeMeas_mem_Ioo (m : ℕ) :
    ∀ᵐ u ∂unitCubeMeas m, ∀ k : Fin m, u k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro k
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin m => volume.restrict (Set.Ioo (0 : ℝ) 1)) k
  have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
  change unitCubeMeas m (Function.eval k ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
  unfold unitCubeMeas
  exact (hmp.measure_preimage measurableSet_Ioo.compl.nullMeasurableSet).trans hnull

/-- Bridge from `markedPoissonExp` to `(poissonLIntegral r (ENNReal.ofReal ∘ F)).toReal` for any
bounded, nonnegative, measurable word functional `F`. -/
theorem markedPoissonExp_eq_toReal_poissonLIntegral {E : Type*} [Fintype E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {F : List (E × ℝ) → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hF0 : ∀ w, 0 ≤ F w) (hFB : ∀ w, F w ≤ B)
    (hFm : ∀ (_m : ℕ) (π : Fin _m → E),
      Measurable fun u : Fin _m → ℝ => F (List.ofFn fun k => (π k, u k))) :
    markedPoissonExp r (fun _ π _ mark => F (List.ofFn fun k => (π k, mark k))) =
      (poissonLIntegral r (fun w => ENNReal.ofReal (F w))).toReal := by
  have hlint_fin : ∀ (m : ℕ) (π : Fin m → E),
      ∫⁻ u, ENNReal.ofReal (F (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m ≠ ⊤ := fun m π => by
    have hle : ∫⁻ u, ENNReal.ofReal (F (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m ≤
        ENNReal.ofReal B := by
      calc ∫⁻ u, ENNReal.ofReal (F (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m
          ≤ ∫⁻ _, ENNReal.ofReal B ∂unitCubeMeas m :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hFB _)
        _ = ENNReal.ofReal B := by simp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hterm_fin : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u, ENNReal.ofReal (F (List.ofFn fun k => (π k, u k))) ∂unitCubeMeas m ≠ ⊤ :=
    fun m => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun π _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlint_fin m π))
  unfold markedPoissonExp poissonLIntegral
  rw [ENNReal.tsum_toReal_eq hterm_fin]
  congr 1; funext m
  have hcoeff0 : 0 ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) :=
    div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff0,
    ENNReal.toReal_sum (fun π _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlint_fin m π))]
  unfold poissonTerm
  congr 1; refine Finset.sum_congr rfl fun π _ => ?_
  have hprod0 : 0 ≤ ∏ k : Fin m, r (π k) := Finset.prod_nonneg fun k _ => hr (π k)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod0, MeasureTheory.integral_const]
  simp only [probReal_univ, one_smul]
  congr 1
  exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => hF0 _) (hFm m π).aestronglyMeasurable

end ProbabilityTheory
