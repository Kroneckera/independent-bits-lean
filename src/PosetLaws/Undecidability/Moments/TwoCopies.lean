/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import PosetLaws.Undecidability.Moments.Bounded
public import PosetLaws.Undecidability.Moments.Transfer

/-!
# Two copies with disjoint indices

A homogeneous quadratic on `n` functions, made into one whose monomials pair disjoint index sets
on `2n` functions, with the same validity on bounded moments (GUIDE.md §10.7).

Statement in words: with bounded slots `X₁, …, Xₙ` (indices `castAdd n i`) and `Y₁, …, Yₙ`
(indices `natAdd n i`), the quadratic `Q = ∑ c_{ST} k_S k_T` becomes
`B = ∑ c_{ST} E[X_S] E[Y_T] + (∑ |c_{ST}|) ∑ᵢ (E Xᵢ + E Yᵢ - 2 E[Xᵢ Yᵢ])` (`twoCopies`), every
monomial of which pairs disjoint index sets (`disjoint_pairOf_twoCopies`). `B` is valid on
`C_{2n}` iff `Q` is valid on `C_n` (`valid_twoCopies_iff`): for `a, b ∈ [0, 1]`,
`a + b - 2ab ≥ |a - b|`, and products of numbers in `[0, 1]` move by at most the sum of the moves
of the factors (`abs_prod_sub_prod_le`), so `B` is at least `Q` at the moments of the `X`; for the
converse, indicator functions (`C_n = Ind_n`) copied into both slots make the penalty vanish.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {n : ℕ}

/-- The block `X_S` of the first copy. -/
def Cube.inl (S : Cube n) : Cube (n + n) :=
  Fin.append S fun _ => false

/-- The block `Y_T` of the second copy. -/
def Cube.inr (T : Cube n) : Cube (n + n) :=
  Fin.append (fun _ => false) T

/-- The penalty `∑ᵢ (k_{Xᵢ} + k_{Yᵢ} - 2 k_{XᵢYᵢ})`, each term paired with `k_∅`. -/
def penaltyPoly (n : ℕ) : MomentPoly (n + n) :=
  (List.finRange n).flatMap fun i =>
    [(1, [Cube.inl (Cube.single i), ⊥]), (1, [Cube.inr (Cube.single i), ⊥]),
      (-2, [Fin.append (Cube.single i) (Cube.single i), ⊥])]

/-- The two-copy quadratic of `Q`. -/
def twoCopies (Q : MomentPoly n) : MomentPoly (n + n) :=
  Q.map (fun t => (t.1, [Cube.inl (t.2.getD 0 ⊥), Cube.inr (t.2.getD 1 ⊥)])) ++
    PolyList.smul (Q.map fun t => |t.1|).sum (penaltyPoly n)

/-- The product over the singleton `{i}` of a Boolean cube selects the factor `i`. -/
theorem prod_single_ite (i : Fin n) (g : Fin n → ℝ) :
    ∏ j, (if Cube.single i j then g j else 1) = g i := by
  simp [Cube.single, Finset.prod_ite_eq']

/-- A moment vector is the expectation of the product over the chosen indices. -/
theorem momentVec_eq_bernExp {N m : ℕ} (p : Fin N → unitInterval) (f : Fin m → Cube N → ℝ)
    (S : Cube m) :
    momentVec p f S = bernExp (fun j => (p j : ℝ)) fun x => ∏ i, if S i then f i x else 1 :=
  rfl

/-- The moment vector of a block of two cubes is the expectation of the two products. -/
theorem momentVec_append {N : ℕ} (p : Fin N → unitInterval) (f : Fin (n + n) → Cube N → ℝ)
    (A B : Cube n) :
    momentVec p f (Fin.append A B) = bernExp (fun j => (p j : ℝ)) fun x =>
      (∏ j, if A j then f (Fin.castAdd n j) x else 1) *
        ∏ j, if B j then f (Fin.natAdd n j) x else 1 := by
  rw [momentVec_eq_bernExp]
  congr 1
  funext x
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The first block of a moment vector is the moment vector of the first functions. -/
theorem momentVec_inl {N : ℕ} (p : Fin N → unitInterval) (f : Fin (n + n) → Cube N → ℝ)
    (S : Cube n) :
    momentVec p f (Cube.inl S) = momentVec p (fun i => f (Fin.castAdd n i)) S := by
  rw [Cube.inl, momentVec_append, momentVec_eq_bernExp]
  congr 1
  funext x
  simp

/-- The second block of a moment vector is the moment vector of the second functions. -/
theorem momentVec_inr {N : ℕ} (p : Fin N → unitInterval) (f : Fin (n + n) → Cube N → ℝ)
    (T : Cube n) :
    momentVec p f (Cube.inr T) = momentVec p (fun i => f (Fin.natAdd n i)) T := by
  rw [Cube.inr, momentVec_append, momentVec_eq_bernExp]
  congr 1
  funext x
  simp

/-- The first block of a doubled family is the family on the first copy. -/
theorem momentVec_inl_append {N : ℕ} (p : Fin N → unitInterval) (g : Fin n → Cube N → ℝ)
    (S : Cube n) : momentVec p (Fin.append g g) (Cube.inl S) = momentVec p g S := by
  rw [momentVec_inl]
  congr 1
  funext i
  exact Fin.append_left g g i

/-- The second block of a doubled family is the family on the second copy. -/
theorem momentVec_inr_append {N : ℕ} (p : Fin N → unitInterval) (g : Fin n → Cube N → ℝ)
    (T : Cube n) : momentVec p (Fin.append g g) (Cube.inr T) = momentVec p g T := by
  rw [momentVec_inr]
  congr 1
  funext i
  exact Fin.append_right g g i

/-- The empty moment of a moment vector is one. -/
theorem momentVec_bot {N m : ℕ} (p : Fin N → unitInterval) (f : Fin m → Cube N → ℝ) :
    momentVec p f ⊥ = 1 :=
  momentOf_bot (fun j => (p j : ℝ)) f

/-- The moment of the two copies of a singleton is the expectation of the product of the two. -/
theorem momentVec_append_single {N : ℕ} (p : Fin N → unitInterval)
    (f : Fin (n + n) → Cube N → ℝ) (i : Fin n) :
    momentVec p f (Fin.append (Cube.single i) (Cube.single i)) =
      bernExp (fun j => (p j : ℝ)) fun x => f (Fin.castAdd n i) x * f (Fin.natAdd n i) x := by
  rw [momentVec_append]
  congr 1
  funext x
  simp only [prod_single_ite]

/-- The penalty polynomial evaluated at a point with empty moment one. -/
theorem eval_penaltyPoly (K : Cube (n + n) → ℝ) (hK : K ⊥ = 1) :
    (penaltyPoly n).eval K = ∑ i, (K (Cube.inl (Cube.single i)) +
      K (Cube.inr (Cube.single i)) - 2 * K (Fin.append (Cube.single i) (Cube.single i))) := by
  unfold penaltyPoly
  rw [PolyList.eval_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [PolyList.eval_cons, hK]
  ring

/-- The penalty polynomial of a moment vector, as the sum of the penalties of the functions. -/
theorem eval_penaltyPoly_momentVec {N : ℕ} (p : Fin N → unitInterval)
    (f : Fin (n + n) → Cube N → ℝ) :
    (penaltyPoly n).eval (momentVec p f) = ∑ i,
      (bernExp (fun j => (p j : ℝ)) (fun x => f (Fin.castAdd n i) x) +
        bernExp (fun j => (p j : ℝ)) (fun x => f (Fin.natAdd n i) x) -
        2 * bernExp (fun j => (p j : ℝ))
          (fun x => f (Fin.castAdd n i) x * f (Fin.natAdd n i) x)) := by
  rw [eval_penaltyPoly _ (momentVec_bot p f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentVec_inl, momentVec_inr, momentVec_append_single, momentVec_single_eq,
    momentVec_single_eq]

/-- The value of the two-copy quadratic: the monomials of `Q` on the first and second copy,
plus the penalty weighted by `∑ |c|`. -/
theorem eval_twoCopies (Q : MomentPoly n) (K : Cube (n + n) → ℝ) :
    (twoCopies Q).eval K = (Q.map fun t => (t.1 : ℝ) *
        (K (Cube.inl (t.2.getD 0 ⊥)) * K (Cube.inr (t.2.getD 1 ⊥)))).sum +
      (((Q.map fun t => |t.1|).sum : ℤ) : ℝ) * (penaltyPoly n).eval K := by
  unfold twoCopies
  rw [PolyList.eval_append, PolyList.eval_smul]
  congr 1
  unfold PolyList.eval
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp

/-- The sum of `|c|` over a list, cast to the reals. -/
theorem cast_sum_abs (Q : MomentPoly n) :
    (((Q.map fun t => |t.1|).sum : ℤ) : ℝ) = (Q.map fun t => |(t.1 : ℝ)|).sum := by
  simp [Int.cast_list_sum, Function.comp_def]

/-- Two numbers in `[0, 1]` differ by at most `a + b - 2ab`. -/
theorem abs_sub_le_add_sub_mul_of_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ a + b - 2 * (a * b) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1), mul_nonneg hb0 (sub_nonneg.2 ha1)]

/-- The penalty integrand `a + b - 2ab` is nonnegative for `a, b ∈ [0, 1]`. -/
theorem nonneg_add_sub_mul_of_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ a + b - 2 * (a * b) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1), mul_nonneg hb0 (sub_nonneg.2 ha1)]

/-- A factor `f` or `1` of a moment lies in `[0, 1]` when `f` does. -/
private theorem ite_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (if b then a else 1) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs
  exacts [ha, ⟨zero_le_one, le_rfl⟩]

/-- A moment vector of functions with values in `[0, 1]` lies in `[-1, 1]`. -/
theorem abs_momentVec_le_one {N m : ℕ} (p : Fin N → unitInterval) (f : Fin m → Cube N → ℝ)
    (hV : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) (S : Cube m) : |momentVec p f S| ≤ 1 := by
  have hq : IsBias (fun j => (p j : ℝ)) := isBias_coe p
  have hI : ∀ x i, (if S i then f i x else 1) ∈ Set.Icc (0 : ℝ) 1 := fun x i =>
    ite_mem_Icc (hV i x) (S i)
  have hnn : ∀ x, 0 ≤ ∏ i, (if S i then f i x else 1) := fun x =>
    Finset.prod_nonneg fun i _ => (hI x i).1
  have hle : ∀ x, ∏ i, (if S i then f i x else 1) ≤ 1 := fun x =>
    Finset.prod_le_one₀ (fun i _ => (hI x i).1) (fun i _ => (hI x i).2)
  rw [momentVec_eq_bernExp, abs_le]
  have h1 := bernExp_nonneg hq hnn
  have h2 := bernExp_mono hq (g := fun _ => 1) hle
  rw [bernExp_const] at h2
  constructor <;> linarith

/-- The two moment vectors of the copies of a block differ by at most the penalty. -/
theorem abs_momentVec_sub_le {N : ℕ} (p : Fin N → unitInterval)
    (f : Fin (n + n) → Cube N → ℝ) (hV : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (T : Cube n) :
    |momentVec p (fun i => f (Fin.natAdd n i)) T - momentVec p (fun i => f (Fin.castAdd n i)) T| ≤
      ∑ i, (bernExp (fun j => (p j : ℝ)) (fun x => f (Fin.castAdd n i) x) +
        bernExp (fun j => (p j : ℝ)) (fun x => f (Fin.natAdd n i) x) -
        2 * bernExp (fun j => (p j : ℝ))
          (fun x => f (Fin.castAdd n i) x * f (Fin.natAdd n i) x)) := by
  have hq : IsBias (fun j => (p j : ℝ)) := isBias_coe p
  rw [momentVec_eq_bernExp, momentVec_eq_bernExp, ← bernExp_sub]
  refine (abs_bernExp_le hq (g := fun x => ∑ i, (f (Fin.castAdd n i) x +
    f (Fin.natAdd n i) x - 2 * (f (Fin.castAdd n i) x * f (Fin.natAdd n i) x))) fun x => ?_).trans
    (le_of_eq ?_)
  · refine (Finset.abs_prod_sub_prod_le_of_mem_Icc univ
      (f := fun j => if T j then f (Fin.natAdd n j) x else 1)
      (g := fun j => if T j then f (Fin.castAdd n j) x else 1) ?_ ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · exact fun j _ => ite_mem_Icc (hV _ x) (T j)
    · exact fun j _ => ite_mem_Icc (hV _ x) (T j)
    · by_cases hT : T j = true
      · rw [ite_eq_left hT, ite_eq_left hT, abs_sub_comm]
        exact abs_sub_le_add_sub_mul_of_mem (hV _ x) (hV _ x)
      · rw [ite_eq_right hT, ite_eq_right hT, sub_self, abs_zero]
        exact nonneg_add_sub_mul_of_mem (hV _ x) (hV _ x)
  · rw [bernExp_finset_sum]
    simp only [bernExp_sub, bernExp_add, bernExp_const_mul]

/-- The first copy of a monomial's factors dominates, up to the penalty, the second copy. -/
theorem twoCopies_sum_le (Q : MomentPoly n) (a b b' : Cube n → ℝ) (D : ℝ)
    (ha : ∀ S, |a S| ≤ 1) (hbb : ∀ T, |b T - b' T| ≤ D) :
    (Q.map fun t => (t.1 : ℝ) * (a (t.2.getD 0 ⊥) * b (t.2.getD 1 ⊥))).sum ≤
      (Q.map fun t => (t.1 : ℝ) * (a (t.2.getD 0 ⊥) * b' (t.2.getD 1 ⊥))).sum +
        (Q.map fun t => |(t.1 : ℝ)|).sum * D := by
  rw [← List.sum_map_mul_right, ← List.sum_map_add]
  refine List.sum_le_sum fun t _ => mul_le_mul_add_abs_mul ?_
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul (ha _) (hbb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The inner monomials of the first block and the second block are disjoint. -/
theorem disjoint_inl_inr (S T : Cube n) :
    Disjoint (Cube.inl S).toFinset (Cube.inr T).toFinset := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Cube.mem_toFinset] at ha hb
  induction a using Fin.addCases with
  | left i => rw [Cube.inr, Fin.append_left] at hb; simp at hb
  | right i => rw [Cube.inl, Fin.append_right] at ha; simp at ha

/-- The second factor of a penalty monomial is the empty moment. -/
theorem pairOf_penalty (s : ℤ × List (Cube (n + n))) (hs : s ∈ penaltyPoly n) :
    (pairOf s).2 = ∅ := by
  unfold penaltyPoly at hs
  obtain ⟨i, _, hs⟩ := List.mem_flatMap.1 hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp [pairOf, Cube.toFinset]

theorem isHomogeneous_twoCopies (Q : MomentPoly n) : (twoCopies Q).IsHomogeneous 2 := by
  have hQ : PolyList.IsHomogeneous 2
      (Q.map fun t => (t.1, [Cube.inl (t.2.getD 0 ⊥), Cube.inr (t.2.getD 1 ⊥)])) :=
    fun t ht => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 ht
      rfl
  have hP : (penaltyPoly n).IsHomogeneous 2 := by
    unfold penaltyPoly
    refine PolyList.IsHomogeneous.flatMap fun i _ t ht => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  unfold twoCopies
  exact hQ.append (hP.smul _)

theorem disjoint_pairOf_twoCopies (Q : MomentPoly n) :
    ∀ t ∈ twoCopies Q, Disjoint (pairOf t).1 (pairOf t).2 := by
  intro t ht
  unfold twoCopies at ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
    exact disjoint_inl_inr _ _
  · unfold PolyList.smul at h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    have h2 : (pairOf s).2 = ∅ := pairOf_penalty s hs
    change Disjoint (pairOf s).1 (pairOf s).2
    rw [h2]
    exact Finset.disjoint_empty_right _

theorem valid_twoCopies_iff {Q : MomentPoly n} (hQ : Q.IsHomogeneous 2) :
    (twoCopies Q).Valid (boundedMomentSet (n + n)) ↔ Q.Valid (boundedMomentSet n) := by
  constructor
  · intro hB k hk
    rw [boundedMomentSet_eq_indicatorMomentSet] at hk
    obtain ⟨N, p, g, hg, hV, rfl⟩ := hk
    have hgv : ∀ i x, g i x = 0 ∨ g i x = 1 := fun i x => by simpa using hV i x
    have hgI : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1 := fun i x => by
      rcases hgv i x with h | h <;> simp [h]
    have hgsq : ∀ i x, g i x * g i x = g i x := fun i x => by
      rcases hgv i x with h | h <;> simp [h]
    have hfmono : ∀ i, Monotone (Fin.append g g i) := by
      intro i
      induction i using Fin.addCases with
      | left a => rw [Fin.append_left]; exact hg a
      | right a => rw [Fin.append_right]; exact hg a
    have hfI : ∀ i x, Fin.append g g i x ∈ Set.Icc (0 : ℝ) 1 := by
      intro i x
      induction i using Fin.addCases with
      | left a => rw [Fin.append_left]; exact hgI a x
      | right a => rw [Fin.append_right]; exact hgI a x
    have hsq : ∀ i, bernExp (fun j => (p j : ℝ)) (fun x => g i x * g i x) =
        bernExp (fun j => (p j : ℝ)) (g i) := fun i => bernExp_congr _ (hgsq i)
    have hzero : (penaltyPoly n).eval (momentVec p (Fin.append g g)) = 0 := by
      rw [eval_penaltyPoly_momentVec]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Fin.append_left, Fin.append_right]
      rw [hsq i]
      ring
    have h0 := hB (momentVec p (Fin.append g g))
      ⟨N, p, Fin.append g g, hfmono, hfI, rfl⟩
    rw [eval_twoCopies, hzero, mul_zero, add_zero] at h0
    simp only [momentVec_inl_append, momentVec_inr_append] at h0
    rw [eval_of_isHomogeneous_two hQ]
    exact h0
  · intro hQv K hK
    obtain ⟨N, p, f, hf, hV, rfl⟩ := hK
    have hX : momentVec p (fun i => f (Fin.castAdd n i)) ∈ boundedMomentSet n :=
      ⟨N, p, fun i => f (Fin.castAdd n i), fun i => hf (Fin.castAdd n i),
        fun i x => hV _ x, rfl⟩
    have h0 := hQv _ hX
    rw [eval_of_isHomogeneous_two hQ] at h0
    rw [eval_twoCopies, eval_penaltyPoly_momentVec]
    simp only [momentVec_inl, momentVec_inr]
    have hkey := twoCopies_sum_le Q (momentVec p (fun i => f (Fin.castAdd n i)))
      (momentVec p (fun i => f (Fin.castAdd n i))) (momentVec p (fun i => f (Fin.natAdd n i)))
      _ (fun S => abs_momentVec_le_one p _ (fun i x => hV _ x) S)
      (fun T => by rw [abs_sub_comm]; exact abs_momentVec_sub_le p f hV T)
    rw [← cast_sum_abs] at hkey
    linarith

theorem primrec_twoCopies : Primrec (twoCopies : MomentPoly n → MomentPoly (n + n)) := by
  have hI : Primrec fun t : ℤ × List (Cube n) => Cube.inl (t.2.getD 0 ⊥) :=
    (Primrec.dom_finite fun S : Cube n => Cube.inl S).comp
      ((Primrec.list_getD ⊥).comp Primrec.snd (Primrec.const 0))
  have hJ : Primrec fun t : ℤ × List (Cube n) => Cube.inr (t.2.getD 1 ⊥) :=
    (Primrec.dom_finite fun S : Cube n => Cube.inr S).comp
      ((Primrec.list_getD ⊥).comp Primrec.snd (Primrec.const 1))
  have hm : Primrec fun t : ℤ × List (Cube n) =>
      (t.1, [Cube.inl (t.2.getD 0 ⊥), Cube.inr (t.2.getD 1 ⊥)]) :=
    Primrec.pair Primrec.fst
      (Primrec.list_cons.comp hI (Primrec.list_cons.comp hJ (Primrec.const [])))
  have hs : Primrec fun Q : MomentPoly n => (Q.map fun t => |t.1|).sum :=
    Primrec.int_list_sum.comp
      (Primrec.list_map Primrec.id (Primrec.int_abs.comp (Primrec.fst.comp Primrec.snd)).to₂)
  have h1 : Primrec fun Q : MomentPoly n =>
      Q.map fun t => (t.1, [Cube.inl (t.2.getD 0 ⊥), Cube.inr (t.2.getD 1 ⊥)]) :=
    Primrec.list_map Primrec.id (hm.comp Primrec.snd).to₂
  have h2 := PolyList.primrec_smul hs (Primrec.const (penaltyPoly n))
  exact Primrec.list_append.comp h1 h2

end PosetLaws.Undecidability
