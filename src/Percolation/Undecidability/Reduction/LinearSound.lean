/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Undecidability.Reduction.LinearTest

/-!
# Soundness of the explicit quadratic test

Let `r` be a register for a class of laws, let `(L, Z)` be the pair `r.linearTest S n₀ b g P` of an
equation, and let `μ` be a law of the closure of the class at which `Z > 0` and `|F| ≤ Z` for every
form `F` of `L`. Then the equation is solvable in positive integers
(`RegisterData.IsFor.solvable_of_linearTest`).

If `η = Z / h`, then all forms before the multiplication by the penalty `h` are at most `η`. So the
leaves of the chains are independent up to `O(η)`, jointly with the connection events of a register
(`IsCalibrated`), and the readings of monomials are correct up to `readConst * η` (`Readings`). For
the explicit number `h = r.penalty S b` this gives `x > 0`, and all errors are at most half of
`x ^ (a M)`. The rest is `RegisterData.IsFor.solvable_of_readings`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation.RegisterData

variable {r : RegisterData} {S : ChainSizes} {b g n : ℕ}

/-! ### Values of the forms -/

section Values

variable {ζ : List (ℕ × ℕ) → ℝ}

/-- The value of `meanForm`. -/
theorem eval_meanForm (q : ℕ × ℕ × ℕ) : (r.meanForm S b q).eval ζ =
    ζ (r.leafEvent S b [q]) - ζ (r.leafEvent S b [(q.1, q.2.1, 1)]) := by
  simp [meanForm, sub_eq_add_neg]

/-- The value of `complForm`, if the sure event has the probability one. -/
theorem eval_complForm (hζ : ζ [] = 1) (q : ℕ × ℕ × ℕ) : (r.complForm S b q).eval ζ =
    ζ (r.leafEvent S b [(q.1, q.2.1, 1)]) + ζ (r.leafEvent S b [(q.1, q.2.1, 0)]) - 1 := by
  simp [complForm, hζ, sub_eq_add_neg, add_assoc]

/-- The value of `gateForm`. -/
theorem eval_gateForm (q : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ)) : (r.gateForm S b q l).eval ζ =
    ζ (r.leafEvent S b [q] ++ l) + ζ (r.leafEvent S b [(q.1, q.2.1, 0)] ++ l) - ζ l := by
  simp [gateForm, sub_eq_add_neg, add_assoc]

/-- The value of `squareForm`. -/
theorem eval_squareForm (c p : ℕ) : (r.squareForm S b c p).eval ζ =
    ζ (r.leafEvent S b [(c, p + 1, 1)]) - ζ (r.leafEvent S b [(c, p, 1), (c, p, 2)]) := by
  simp [squareForm, sub_eq_add_neg]

/-- The value of `scaleForm`, if the sure event has the probability one. -/
theorem eval_scaleForm (hζ : ζ [] = 1) (N : ℕ) : (r.scaleForm S b N).eval ζ =
    N * ζ (r.leafEvent S b [(0, 0, 1)]) + N * ζ (r.leafEvent S b [(b + 1, 0, 0)]) - 1 := by
  simp [scaleForm, hζ, sub_eq_add_neg, add_assoc]

/-- The value of `prodForm`. -/
theorem eval_prodForm : (r.prodForm S b).eval ζ = ζ (r.leafEvent S b [(0, 0, 1)]) +
    ζ (r.leafEvent S b [(b + 1, 0, 1)]) - ζ (r.leafEvent S b (S.monoBits b 0 fun _ => 1)) := by
  simp [prodForm, sub_eq_add_neg, add_assoc]

/-- The value of `equationForm`. -/
theorem eval_equationForm (P : PolyList ℕ) : (r.equationForm S b g P).eval ζ =
    (P.map fun m => (m.1 : ℝ) *
      ζ (r.leafEvent S b (S.monoBits b 0 fun i => g - m.2.count i))).sum := by
  rw [equationForm, LinForm.eval, List.map_map]
  rfl

/-- The value of `leakForm`. -/
theorem eval_leakForm (n₀ i : ℕ) (μ : Setoid (Fin n) → ℝ) :
    (r.leakForm n₀ i).eval (connReading μ) = leak n₀ (r.size * i) r.size μ := by
  simp [leakForm, leak, LinForm.eval, List.map_map, Function.comp_def]

/-- The value of `rowForm`. -/
theorem eval_rowForm (i : ℕ) (q : RegisterRow × ℕ) : (r.rowForm S b g i q).eval ζ =
    (q.1.map fun m => (m.1.1 : ℝ) * ζ (r.leafEvent S b (S.monoBits b
      (r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2)
        fun j => if j = i then m.1.2.1 else 0) ++ shiftPairs (r.size * i) m.2)).sum := by
  rw [rowForm, LinForm.eval, List.map_map]
  rfl

/-- The value of `signalForm`. -/
theorem eval_signalForm : (r.signalForm S b g).eval ζ =
    ζ (r.leafEvent S b (S.monoBits b (r.scaleExp g * r.order) fun _ => 0)) := by
  simp [signalForm]

end Values

/-! ### Readings of monomials -/

/-- The number `bitConst` is the constant of `IsCalibrated.abs_forall_inter_sub_le`. -/
theorem cast_bitConst (N : ℕ) : (ChainSizes.bitConst N : ℝ) = calibrationConst N := by
  rw [ChainSizes.bitConst, calibrationConst]
  push_cast
  ring

/-- **The readings of monomials**: up to `ε` the leaves of a monomial read its value at the numbers
`z 0 = x` and `z (i + 1) = sᵢ`, alone and jointly with the connection events of a register. -/
structure Readings (r : RegisterData) (S : ChainSizes) (b : ℕ) (μ : Setoid (Fin n) → ℝ)
    (z : ℕ → ℝ) (ε : ℝ) : Prop where
  /-- Monomials. -/
  mono (k : ℕ) (m : ℕ → ℕ) : (∀ c ≤ b, ChainSizes.exponent k m c < S.capacity c) →
    |connReading μ (r.leafEvent S b (S.monoBits b k m)) -
      z 0 ^ k * ∏ i ∈ range b, z (i + 1) ^ m i| ≤ ε
  /-- Monomials jointly with a connection event of a register. -/
  joint (k : ℕ) (m : ℕ → ℕ) : (∀ c ≤ b, ChainSizes.exponent k m c < S.capacity c) → ∀ i < b,
    ∀ l ∈ r.events, |connReading μ (r.leafEvent S b (S.monoBits b k m) ++
      shiftPairs (r.size * i) l) - z 0 ^ k * (∏ i ∈ range b, z (i + 1) ^ m i) *
        connReading μ (shiftPairs (r.size * i) l)| ≤ ε

section Calibration

variable {μ : Setoid (Fin n) → ℝ} {η : ℝ}

/-- The leaves of a list are joined to the root if each of them is. -/
private theorem connEvent_leafEvent (J : List (ℕ × ℕ × ℕ)) :
    connEvent n (r.leafEvent S b J) = {π | ∀ q ∈ J, π ∈ connEvent n (r.leafEvent S b [q])} := by
  ext π
  simp only [leafEvent, leafPairs, mem_connEvent, List.forall_mem_map, List.map_cons, List.map_nil,
    List.forall_mem_singleton, Set.mem_ofPred_eq]

/-- The list of leaves as a finite type. -/
private theorem card_bits (S : ChainSizes) (b : ℕ) :
    Fintype.card {q // q ∈ S.bits b} = (S.bits b).length := by
  rw [Fintype.card_of_subtype (S.bits b).toFinset (by simp),
    List.toFinset_card_of_nodup (S.nodup_bits b)]

/-- **Calibration**: small forms make the leaves independent. -/
private theorem isCalibrated (hμ : μ ∈ closure (finiteImageLaws (Setoid (Fin n))))
    (h : ∀ F ∈ r.calibrationForms S b, |F.eval (connReading μ)| ≤ η) :
    IsCalibrated μ (fun q : {q // q ∈ S.bits b} => connEvent n (r.leafEvent S b [q.val]))
      (fun q => connEvent n (r.leafEvent S b [(q.val.1, q.val.2.1, 0)]))
      (fun q => connReading μ (r.leafEvent S b [(q.val.1, q.val.2.1, 1)])) η := by
  have hone : connReading μ [] = 1 := by
    rw [connReading_def, connEvent_nil, lawProb_univ,
      PosetLaws.Laws.sum_eq_one_of_mem_closure hμ]
  simp only [calibrationForms, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, -⟩, -⟩ := h
  exact {
    upper := fun q => isUpperSet_connEvent _
    upper_compl := fun q => isUpperSet_connEvent _
    mem_Icc := fun q => lawProb_mem_Icc_of_mem_closure hμ _
    mean := fun q => by
      have := (h₁ q.val q.property).1
      rwa [eval_meanForm] at this
    compl := fun q => by
      have := (h₁ q.val q.property).2
      rwa [eval_complForm hone] at this
    gate := fun q q' hq => by
      have := h₂ q.val q.property q'.val q'.property
      rw [ite_eq_right fun e => hq (Subtype.ext e), List.forall_mem_singleton,
        eval_gateForm] at this
      simpa only [connReading_def, connEvent_append] using this }

/-- **The readings of the test**: if the forms that make the leaves independent are at most `η`,
then monomials are read up to `readConst * η`. -/
theorem readings_of_calibrationForms (hμ : μ ∈ closure (finiteImageLaws (Setoid (Fin n))))
    (hη : 0 ≤ η) (h : ∀ F ∈ r.calibrationForms S b, |F.eval (connReading μ)| ≤ η) :
    Readings r S b μ (fun c => connReading μ (r.leafEvent S b [(c, 0, 1)]))
      (S.readConst b * η) := by
  classical
  have hcal := isCalibrated hμ h
  have hone : connReading μ [] = 1 := by
    rw [connReading_def, connEvent_nil, lawProb_univ,
      PosetLaws.Laws.sum_eq_one_of_mem_closure hμ]
  simp only [calibrationForms, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range] at h
  obtain ⟨⟨-, hgate⟩, hsquare⟩ := h
  set N := (S.bits b).length
  set C₀ : ℝ := calibrationConst N
  have hC₀ : 0 ≤ C₀ := calibrationConst_nonneg N
  let v : ℕ × ℕ × ℕ → ℝ := fun q => connReading μ (r.leafEvent S b [(q.1, q.2.1, 1)])
  let z : ℕ → ℝ := fun c => connReading μ (r.leafEvent S b [(c, 0, 1)])
  have hv (q : ℕ × ℕ × ℕ) : v q ∈ Set.Icc (0 : ℝ) 1 := lawProb_mem_Icc_of_mem_closure hμ _
  -- the leaves of a list as a set of calibrated bits
  have hset {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, q ∈ S.bits b) :
      {π | ∀ q ∈ (univ.filter fun q : {q // q ∈ S.bits b} => q.val ∈ J),
        π ∈ connEvent n (r.leafEvent S b [q.val])} = connEvent n (r.leafEvent S b J) := by
    rw [connEvent_leafEvent J]
    ext π
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, Subtype.forall]
    exact ⟨fun h' q hq => h' q (hJ q hq) hq, fun h' q _ hq => h' q hq⟩
  have hprod {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, q ∈ S.bits b) (hJ' : J.Nodup) :
      ∏ q ∈ (univ.filter fun q : {q // q ∈ S.bits b} => q.val ∈ J), v q = (J.map v).prod := by
    rw [← List.prod_toFinset _ hJ']
    refine prod_bij (fun q _ => q.val) (fun q hq => by simpa using hq)
      (fun _ _ _ _ => Subtype.ext) (fun q hq => ?_) fun _ _ => rfl
    rw [List.mem_toFinset] at hq
    exact ⟨⟨q, hJ q hq⟩, by simpa using hq, rfl⟩
  have hjoint {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, q ∈ S.bits b) (hJ' : J.Nodup) {i : ℕ}
      (hi : i < b) {l : List (ℕ × ℕ)} (hl : l ∈ r.events) :
      |connReading μ (r.leafEvent S b J ++ shiftPairs (r.size * i) l) -
        (J.map v).prod * connReading μ (shiftPairs (r.size * i) l)| ≤ C₀ * η := by
    have h₁ := hcal.abs_forall_inter_sub_le hμ hη (univ.filter fun q => q.val ∈ J)
      (isUpperSet_connEvent (shiftPairs (r.size * i) l)) fun q =>
        hcal.inter_sub_mul_le hμ (isUpperSet_connEvent _) q (by
          have h₂ := hgate q.val q.property i hi l hl
          rw [eval_gateForm] at h₂
          simpa only [connReading_def, connEvent_append] using h₂)
    rw [card_bits] at h₁
    simp only [hset hJ, ← connEvent_append, ← connReading_def] at h₁
    rw [← hprod hJ hJ']
    exact h₁
  have halone {J : List (ℕ × ℕ × ℕ)} (hJ : ∀ q ∈ J, q ∈ S.bits b) (hJ' : J.Nodup) :
      |connReading μ (r.leafEvent S b J) - (J.map v).prod| ≤ C₀ * η := by
    have h₁ := hcal.abs_forall_sub_le hμ hη (univ.filter fun q => q.val ∈ J)
    rw [card_bits] at h₁
    simp only [hset hJ, ← connReading_def] at h₁
    rw [← hprod hJ hJ']
    exact h₁
  -- the squaring chains
  set ε : ℝ := 2 ^ (S.Lx + S.Ls) * (1 + C₀) * η
  have hε : 0 ≤ ε := by positivity
  have hchain (c : ℕ) (hc : c ≤ b) (p : ℕ) (hp : p ≤ S.last c) :
      |v (c, p, 1) - z c ^ 2 ^ p| ≤ ε := by
    have h₁ := abs_sub_pow_two_pow_le_of_fin (n := S.last c) (v := fun p => v (c, p, 1))
      (η := (1 + C₀) * η) (fun p => hv _) (fun p => ?_) ⟨p, Nat.lt_succ_of_le hp⟩
    · refine h₁.trans ?_
      have h₂ : (2 : ℝ) ^ p ≤ 2 ^ (S.Lx + S.Ls) := by
        refine pow_le_pow_right₀ one_le_two (hp.trans ?_)
        unfold ChainSizes.last
        split_ifs <;> omega
      calc ((2 : ℝ) ^ p - 1) * ((1 + C₀) * η) ≤ 2 ^ (S.Lx + S.Ls) * ((1 + C₀) * η) := by
            gcongr
            linarith
        _ = ε := by ring
    · have h₂ := hsquare c (Nat.lt_succ_of_le hc) p p.isLt
      rw [eval_squareForm] at h₂
      have hbudget : S.budget c p = 2 := ite_eq_left p.isLt
      have h₃ := halone (J := [(c, (p : ℕ), 1), (c, (p : ℕ), 2)])
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
            ChainSizes.mem_bits, hbudget]
          have := p.isLt
          omega) (by simp)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h₃
      calc _ ≤ _ := abs_sub_le _ (connReading μ (r.leafEvent S b [(c, (p : ℕ), 1),
              (c, (p : ℕ), 2)])) _
        _ ≤ η + C₀ * η := add_le_add h₂ (by rw [sq]; exact h₃)
        _ = (1 + C₀) * η := by ring
  -- the product of the values of the leaves of a monomial
  have hmono (k : ℕ) (m : ℕ → ℕ) (hm : ∀ q ∈ S.monoBits b k m, q ∈ S.bits b) :
      |((S.monoBits b k m).map v).prod - z 0 ^ k * ∏ i ∈ range b, z (i + 1) ^ m i| ≤ N * ε := by
    have hnd := S.nodup_monoBits b k m
    rw [← S.prod_monoBits b k m z, ← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
    refine (Finset.abs_prod_sub_prod_le_of_mem_Icc _ (fun q _ => hv q) fun q _ =>
      ⟨pow_nonneg (hv (q.1, 0, 1)).1 _, pow_le_one₀ (hv (q.1, 0, 1)).1 (hv (q.1, 0, 1)).2⟩).trans
        ((sum_le_card_nsmul _ _ ε fun q hq => ?_).trans ?_)
    · obtain ⟨h₁, h₂, -, -⟩ := ChainSizes.mem_bits.1 (hm q (List.mem_toFinset.1 hq))
      exact hchain q.1 h₁ q.2.1 h₂
    · rw [nsmul_eq_mul]
      gcongr
      refine (card_le_card fun q hq => List.mem_toFinset.2 (hm q (List.mem_toFinset.1 hq))).trans
        (List.toFinset_card_le (S.bits b))
  have hconst : (S.readConst b : ℝ) * η = C₀ * η + N * ε := by
    rw [ChainSizes.readConst]
    push_cast
    rw [cast_bitConst]
    ring
  constructor
  · intro k m hk
    have hJ := ChainSizes.monoBits_subset hk
    rw [hconst]
    exact (abs_sub_le _ _ _).trans (add_le_add (halone hJ (S.nodup_monoBits b k m)) (hmono k m hJ))
  · intro k m hk i hi l hl
    have hJ := ChainSizes.monoBits_subset hk
    rw [hconst]
    refine (abs_sub_le _ _ _).trans (add_le_add (hjoint hJ (S.nodup_monoBits b k m) hi hl) ?_)
    have h₁ := lawProb_mem_Icc_of_mem_closure hμ (connEvent n (shiftPairs (r.size * i) l))
    rw [← sub_mul, abs_mul, connReading_def μ (shiftPairs _ _), abs_of_nonneg h₁.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁.2).trans (hmono k m hJ)

end Calibration

/-! ### Soundness -/

section Sound

variable {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ} {P : PolyList ℕ}

/-- **The conditions on the sizes of the chains**: the chain of the scale can read the exponents up
to `a M`, and the chains of the parameters can read the exponents up to the degree of the register
and up to `g`. -/
structure Fits (r : RegisterData) (S : ChainSizes) (g : ℕ) : Prop where
  /-- The chain of the scale. -/
  scale : r.scaleExp g * r.order < (S.Bx + 1) * 2 ^ S.Lx
  /-- The chains of the parameters and the rows. -/
  degree : r.degree < (S.Bs + 1) * 2 ^ S.Ls
  /-- The chains of the parameters and the equation. -/
  equation : g < (S.Bs + 1) * 2 ^ S.Ls
  /-- The product of the parameters. -/
  one : 1 < (S.Bs + 1) * 2 ^ S.Ls
  /-- The first position of the chain of the scale has a leaf. -/
  leaf_scale : 1 ≤ S.Bx
  /-- The first position of the chain of a parameter has a leaf. -/
  leaf_param : 1 ≤ S.Bs

/-- The exponents of a monomial are below the capacity of the chains. -/
theorem Fits.exponent_lt (hS : Fits r S g) {k : ℕ} {m : ℕ → ℕ} (hk : k ≤ r.scaleExp g * r.order)
    (hm : ∀ i, m i < (S.Bs + 1) * 2 ^ S.Ls) (c : ℕ) :
    ChainSizes.exponent k m c < S.capacity c := by
  unfold ChainSizes.exponent ChainSizes.capacity ChainSizes.last
  split_ifs
  · exact hk.trans_lt hS.scale
  · exact hm _

/-- A sum of terms with coefficients and accuracies. -/
private theorem abs_sum_map_sub_le {ι : Type*} (l : List ι) (c : ι → ℤ) (f f' : ι → ℝ) {ε : ℝ}
    (h : ∀ m ∈ l, |f m - f' m| ≤ ε) : |(l.map fun m => (c m : ℝ) * f m).sum -
      (l.map fun m => (c m : ℝ) * f' m).sum| ≤ ((l.map fun m => (c m).natAbs).sum : ℕ) * ε := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.forall_mem_cons] at h
    have h₁ := ih h.2
    have h₂ : |(c m : ℝ) * f m - c m * f' m| ≤ (c m).natAbs * ε := by
      rw [← mul_sub, abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h₂ h₁)

/-- **Soundness of the quadratic test**: if at a law of the closure of the class the signal `Z` of
the pair `(L, Z)` of an equation is positive and `|F| ≤ Z` for every form `F` of `L`, then the
equation is solvable in positive integers. -/
theorem IsFor.solvable_of_linearTest (h : r.IsFor V outer) (hS : Fits r S g)
    (hP : P.UsesOnly {i | i < b}) (hg₁ : 1 ≤ g) (hg : P.degree ≤ g) (hn : r.size * b ≤ n)
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ closure (V n))
    (hZ : 0 < (r.linearTest S (outer n) b g P).2.eval (connReading μ))
    (hL : ∀ F ∈ (r.linearTest S (outer n) b g P).1,
      |F.eval (connReading μ)| ≤ (r.linearTest S (outer n) b g P).2.eval (connReading μ)) :
    P.HasPosRoot := by
  have hμ' : μ ∈ closure (finiteImageLaws (Setoid (Fin n))) :=
    closure_minimal (h.subset n) isClosed_closure hμ
  have hmem (l : List (ℕ × ℕ)) : connReading μ l ∈ Set.Icc (0 : ℝ) 1 :=
    lawProb_mem_Icc_of_mem_closure hμ' _
  have hone : connReading μ [] = 1 := by
    rw [connReading_def, connEvent_nil, lawProb_univ,
      PosetLaws.Laws.sum_eq_one_of_mem_closure hμ']
  set z : ℕ → ℝ := fun c => connReading μ (r.leafEvent S b [(c, 0, 1)]) with hz
  have hz₀ (c : ℕ) : 0 ≤ z c := (hmem _).1
  have hz₁ (c : ℕ) : z c ≤ 1 := (hmem _).2
  set a := r.scaleExp g
  have ha : a ≠ 0 := by simp only [a, scaleExp]; omega
  have haM : a * r.order ≠ 0 := Nat.mul_ne_zero ha h.order_pos.ne'
  -- the size `η` of the forms
  set Z := (r.signalForm S b g).eval (connReading μ)
  change 0 < Z at hZ
  set H : ℝ := ((r.penalty S b : ℕ) : ℝ)
  have hHdef : H = 4 * ((1 + S.readConst b) * (1 + r.rowConst)) := by
    simp only [H, penalty]
    push_cast
    ring
  have hH : 0 < H := by rw [hHdef]; positivity
  set η := Z / H with hη_def
  have hη : 0 ≤ η := div_nonneg hZ.le hH.le
  have hF : ∀ F ∈ r.linearForms S (outer n) b g P, |F.eval (connReading μ)| ≤ η := by
    intro F hF
    have h₁ : |(F.smul (r.penalty S b)).eval (connReading μ)| ≤ Z :=
      hL _ (List.mem_map_of_mem hF)
    rw [LinForm.eval_smul, Int.cast_natCast, abs_mul, Nat.abs_cast] at h₁
    rwa [hη_def, le_div_iff₀ hH, mul_comm]
  simp only [linearForms, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, List.forall_mem_flatMap, List.mem_range,
    List.forall_mem_map] at hF
  obtain ⟨⟨hcal, hscale, hprod, heq⟩, hreg⟩ := hF
  have hR := readings_of_calibrationForms hμ' hη hcal
  set C : ℝ := ((S.readConst b : ℕ) : ℝ)
  set K : ℝ := ((r.rowConst : ℕ) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hK : 0 ≤ K := Nat.cast_nonneg _
  -- the scale is positive, and the errors are small against the signal
  obtain ⟨hx, hηx⟩ := pos_and_mul_div_le_of_signal (Z := Z) (x := z 0) (C := C)
    (C' := (1 + C) * (1 + K)) haM hZ (hz₀ 0) hH (by nlinarith [mul_nonneg hC hK]) hHdef.ge (by
      have h₁ := hR.mono (a * r.order) (fun _ => 0) fun c _ => hS.exponent_lt le_rfl
        (fun _ => zero_lt_one.trans hS.one) c
      have h₂ : Z = _ := eval_signalForm
      simp only [pow_zero, prod_const_one, mul_one] at h₁
      rwa [← h₂] at h₁)
  rw [← hη_def] at hηx
  set x := z 0
  have hx₁ : x ≤ 1 := hz₁ 0
  have hxpow {m : ℕ} (hm : m ≤ a * r.order) : x ^ (a * r.order) ≤ x ^ m :=
    pow_le_pow_of_le_one hx.le hx₁ hm
  have hCη : 0 ≤ C * η := mul_nonneg hC hη
  have hKη : 0 ≤ K * η := mul_nonneg hK hη
  have hKCη : 0 ≤ K * (C * η) := mul_nonneg hK hCη
  have hbound : η + C * η + K * η + K * (C * η) ≤ x ^ (a * r.order) / 2 := by
    refine le_trans (le_of_eq ?_) hηx
    ring
  have hZ₀ : 0 < x ^ (a * r.order) := pow_pos hx _
  rw [eval_scaleForm hone] at hscale
  rw [eval_prodForm] at hprod
  have hle₁ : x ^ (a * r.order) ≤ x := by
    simpa only [pow_one] using hxpow (Nat.one_le_iff_ne_zero.2 haM)
  refine h.solvable_of_readings (s := fun i => z (i + 1)) hP hg₁ hg hn hμ hx
    (mul_le_two_of_abs_sub_one_le (Nat.cast_nonneg _) (hmem _).1 (by linarith) hscale)
    (fun i _ => hz₀ _) (fun i _ => hz₁ _) ?_ (fun i hi => ?_) (fun i hi q hq => ?_) ?_
  · -- the product of the parameters
    have h₁ := hR.mono 0 (fun _ => 1) fun c _ => hS.exponent_lt (Nat.zero_le _) (fun _ => hS.one) c
    simp only [pow_zero, one_mul, pow_one] at h₁
    exact half_le_of_abs_add_sub_le (hmem _).1 hprod h₁ (by linarith)
  · -- the leaks
    have h₁ := (hreg i hi).1
    rw [eval_leakForm] at h₁
    rw [← pow_mul]
    exact (le_abs_self _).trans (h₁.trans (by linarith))
  · -- the rows
    have h₁ := (hreg i hi).2 q hq
    rw [eval_rowForm] at h₁
    have hTq : r.scaleExp g * (r.order - q.2) + r.scaleExp g * q.2 = a * r.order := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (h.order_le q hq)]
    have h₂ := abs_sum_map_sub_le q.1 (fun m => m.1.1)
      (fun m => connReading μ (r.leafEvent S b (S.monoBits b
        (r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2)
          fun j => if j = i then m.1.2.1 else 0) ++ shiftPairs (r.size * i) m.2))
      (fun m => x ^ (r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2) *
        z (i + 1) ^ m.1.2.1 * connReading μ (shiftPairs (r.size * i) m.2)) (ε := C * η)
      fun m hm => by
        have h₃ := hR.joint (r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2)
          (fun j => if j = i then m.1.2.1 else 0) (fun c _ => hS.exponent_lt (by
            rw [← hTq]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.scale_le q hq m hm)) _)
            (fun j => by
              split_ifs
              · exact (h.degree_le q hq m hm).trans_lt hS.degree
              · exact zero_lt_one.trans hS.one) c) i hi m.2
          (List.mem_flatMap.2 ⟨q, hq, List.mem_map_of_mem hm⟩)
        have h₄ : ∏ j ∈ range b, z (j + 1) ^ (if j = i then m.1.2.1 else 0) =
            z (i + 1) ^ m.1.2.1 := by
          rw [prod_eq_single_of_mem i (mem_range.2 hi) fun j _ hj => by
            rw [ite_eq_right hj, pow_zero], ite_eq_left rfl]
        rwa [h₄] at h₃
    have h₅ : (q.1.map fun m => (m.1.1 : ℝ) * (x ^ (r.scaleExp g * (r.order - q.2) +
        r.scaleExp g * m.1.2.2) * z (i + 1) ^ m.1.2.1 *
          connReading μ (shiftPairs (r.size * i) m.2))).sum = (x ^ a) ^ (r.order - q.2) *
        q.1.value (z (i + 1)) (x ^ a) fun l => connReading μ (shiftPairs (r.size * i) l) := by
      rw [RegisterRow.value, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
      rw [pow_add, pow_mul, pow_mul]
      ring
    have h₆ : (((q.1.map fun m => m.1.1.natAbs).sum : ℕ) : ℝ) ≤ K := by
      refine Nat.cast_le.2 (List.single_le_sum (fun _ _ => Nat.zero_le _) _ ?_)
      exact List.mem_map.2 ⟨q, hq, rfl⟩
    rw [h₅] at h₂
    have hT : 0 < x ^ a := pow_pos hx a
    have h₇ : (x ^ a) ^ (r.order - q.2) * |q.1.value (z (i + 1)) (x ^ a) fun l =>
        connReading μ (shiftPairs (r.size * i) l)| ≤ (x ^ a) ^ (r.order - q.2) *
          (x ^ a) ^ q.2 := by
      have h₉ : (x ^ a) ^ (r.order - q.2) * (x ^ a) ^ q.2 = x ^ (a * r.order) := by
        rw [← pow_add, Nat.sub_add_cancel (h.order_le q hq), ← pow_mul]
      rw [h₉, ← abs_of_pos (pow_pos hT (r.order - q.2)), ← abs_mul]
      have h₈ := mul_le_mul_of_nonneg_right h₆ hCη
      rw [abs_sub_comm] at h₂
      linarith [abs_sub_abs_le_abs_sub ((x ^ a) ^ (r.order - q.2) * q.1.value (z (i + 1)) (x ^ a)
        fun l => connReading μ (shiftPairs (r.size * i) l)) (q.1.map fun m => (m.1.1 : ℝ) *
          connReading μ (r.leafEvent S b (S.monoBits b (r.scaleExp g * (r.order - q.2) +
            r.scaleExp g * m.1.2.2) fun j => if j = i then m.1.2.1 else 0) ++
              shiftPairs (r.size * i) m.2)).sum]
    exact le_of_mul_le_mul_left h₇ (pow_pos hT _)
  · -- the equation
    rw [eval_equationForm] at heq
    have h₂ := abs_sum_map_sub_le P (fun m => m.1)
      (fun m => connReading μ (r.leafEvent S b (S.monoBits b 0 fun i => g - m.2.count i)))
      (fun m => ∏ i ∈ range b, z (i + 1) ^ (g - m.2.count i)) (ε := C * η) fun m _ => by
        have h₃ := hR.mono 0 (fun i => g - m.2.count i) fun c _ => hS.exponent_lt (Nat.zero_le _)
          (fun j => (Nat.sub_le _ _).trans_lt hS.equation) c
        rwa [pow_zero, one_mul] at h₃
    change |_ - recipValue b g P fun i => z (i + 1)| ≤ (P.coeffSum : ℝ) * (C * η) at h₂
    rw [abs_sub_comm] at h₂
    have h₃ : |recipValue b g P fun i => z (i + 1)| ≤ (P.coeffSum + 1) * x ^ (a * r.order) := by
      have h₄ : (0 : ℝ) ≤ P.coeffSum := Nat.cast_nonneg _
      have h₅ := mul_le_mul_of_nonneg_left (by linarith : C * η ≤ x ^ (a * r.order)) h₄
      linarith [abs_sub_abs_le_abs_sub (recipValue b g P fun i => z (i + 1)) (P.map fun m =>
        (m.1 : ℝ) * connReading μ
          (r.leafEvent S b (S.monoBits b 0 fun i => g - m.2.count i))).sum]
    refine h₃.trans (mul_le_mul_of_nonneg_left (hxpow ?_) (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ h.order_pos)
    simp only [a, scaleExp]
    omega

end Sound

end Percolation.RegisterData
