/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.PairQuadratic.Complete
public import Percolation.Undecidability.Reduction.PairQuadratic.Primrec
public import Percolation.Undecidability.Enumeration.PairViolation

/-!
# Quadratic compilation in finite matrix coordinates

One strict-violation equivalence applies to bond and site matrices and to
classes between these sets and their closures. The target may be padded.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation


/-- Testing the syntactic restrictions on a reduced pair quadratic is primitive recursive. -/
theorem primrecPred_isPairQuadratic (n : ℕ) : PrimrecPred (IsPairQuadratic (n := n)) := by
  have he : PrimrecPred fun e : Fin n × Fin n => e.1 < e.2 :=
    (Primrec.nat_lt.comp (Primrec.fin_val.comp Primrec.fst)
      (Primrec.fin_val.comp Primrec.snd)).of_eq fun _ => Iff.rfl
  exact ((he.forall_mem_list.comp Primrec.snd).forall_mem_list).and
    PolyList.primrecPred_isReducedQuadratic

/-- Padding with unused labels preserves reduced quadratic syntax. -/
theorem IsPairQuadratic.relabel_castLE {m n : ℕ} (h : m ≤ n) {Q : PolyList (Fin m × Fin m)}
    (hQ : IsPairQuadratic Q) :
    IsPairQuadratic (Q.relabel (Prod.map (Fin.castLE h) (Fin.castLE h))) := by
  refine ⟨fun t ht e he => ?_, hQ.2.relabel _⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  exact hQ.1 u hu a ha

/-- The degree-two test as a polynomial on the target matrix. -/
def pairQuadraticMatrix (n D : ℕ) (Q : PolyList (ℕ × ℕ)) :
    PolyList (Fin (pairQuadraticLabels n D) × Fin (pairQuadraticLabels n D)) :=
  let _ : NeZero (pairQuadraticLabels n D) := ⟨by unfold pairQuadraticLabels; omega⟩
  (pairQuadraticPoly n D Q).relabel (toFinPair (pairQuadraticLabels n D))

/-- Primitive recursiveness in the input polynomial for a fixed matrix size. -/
theorem primrec_pairQuadraticMatrix (n D : ℕ) : Primrec (pairQuadraticMatrix n D) := by
  let _ : NeZero (pairQuadraticLabels n D) := ⟨by unfold pairQuadraticLabels; omega⟩
  have h : Primrec (pairQuadraticPoly n D) :=
    Primrec.comp (f := fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) => pairQuadraticPoly x.1.1 x.1.2 x.2)
      (g := fun P : PolyList (ℕ × ℕ) => ((n, D), P)) primrec_pairQuadraticPoly
      ((Primrec.const (n, D)).pair Primrec.id)
  exact (PolyList.primrec_relabel (primrec_toFinPair (pairQuadraticLabels n D))).comp h

/-- The finite matrix test is reduced and uses only strictly increasing coordinates. -/
theorem isPairQuadratic_pairQuadraticMatrix {n D : ℕ} (hn : 1 ≤ n)
    {Q : PolyList (ℕ × ℕ)} (hL : UsesLabels n Q) (hd : Q.degree ≤ D) :
    IsPairQuadratic (pairQuadraticMatrix n D Q) := by
  let _ : NeZero (pairQuadraticLabels n D) := ⟨by unfold pairQuadraticLabels; omega⟩
  unfold pairQuadraticMatrix
  refine ⟨fun t ht e he => ?_, (isReducedQuadratic_pairQuadraticPoly n D Q).relabel _⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have h := usesLabels_pairQuadraticPoly hn hL hd u hu a ha
  rw [toFinPair_of_mem h]
  exact h.1

variable {K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)}

/-- Strict violations are preserved and reflected by padding the label set. -/
theorem IsPairLawFamily.exists_mem_relabel_castLE (hK : IsPairLawFamily K) {m n : ℕ} (h : m ≤ n)
    (Q : PolyList (Fin m × Fin m)) :
    (∃ x ∈ pairLaws (K n), (Q.relabel (Prod.map (Fin.castLE h) (Fin.castLE h))).eval x < 0) ↔
      ∃ x ∈ pairLaws (K m), Q.eval x < 0 := by
  have key (μ : Setoid (Fin n) → ℝ) :
      connMatrix μ ∘ Prod.map (Fin.castLE h) (Fin.castLE h) =
        connMatrix (lawComap (Fin.castLE h) μ) := by
    funext e
    simp only [Function.comp_apply, connMatrix, Prod.map, connProb_lawComap]
  simp only [pairLaws, Set.exists_mem_image, PolyList.eval_relabel, key]
  refine ⟨fun ⟨μ, hμ, hlt⟩ => ⟨_, hK.trace _ (Fin.castLE_injective h) hμ, hlt⟩,
    fun ⟨μ, hμ, hlt⟩ => ⟨_, hK.extend _ (Fin.castLE_injective h) hμ, ?_⟩⟩
  rwa [lawComap_lawMap (Fin.castLE_injective h)]

/-- One equivalence for any family closed under traces, extensions and independent stars.
It applies in particular to `bondPairLaws` and `sitePairLaws`. -/
theorem IsPairLawFamily.exists_eval_pairQuadraticPoly_neg_iff (hK : IsPairLawFamily K)
    {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {Q : PolyList (ℕ × ℕ)}
    (hL : UsesLabels n Q) (hd : Q.degree ≤ D) :
    (∃ ν ∈ K (pairQuadraticLabels n D), (pairQuadraticPoly n D Q).eval (pairConn ν) < 0) ↔
      ∃ μ ∈ K n, Q.eval (pairConn μ) < 0 := by
  have h : n ≤ pairQuadraticLabels n D := by unfold pairQuadraticLabels; omega
  constructor
  · rintro ⟨ν, hν, hneg⟩
    exact ⟨_, hK.trace _ (Fin.castLE_injective h) hν,
      eval_pairConn_neg_of_pairQuadraticPoly_neg hD hL hd (hK.image hν) hneg⟩
  · rintro ⟨μ, hμ, hneg⟩
    exact hK.exists_mem_pairQuadraticPoly_neg_of_neg hn hL hd hμ hneg

/-- A diagonal matrix entry is the constant one. A proper pair is put in increasing order. -/
def pairEntryPoly {n : ℕ} (e : Fin n × Fin n) : PolyList (ℕ × ℕ) :=
  if e.1 = e.2 then PolyList.const 1 else PolyList.var (orderedPair e)

/-- Normalize a matrix polynomial by symmetry and the unit diagonal. -/
def normalizePairPoly {n : ℕ} (Q : PolyList (Fin n × Fin n)) : PolyList (ℕ × ℕ) :=
  Q.subst pairEntryPoly

/-- Normalizing matrix entries requires no search. -/
theorem primrec_normalizePairPoly (n : ℕ) : Primrec (normalizePairPoly (n := n)) :=
  PolyList.primrec_subst (τ := fun _ => pairEntryPoly)
    ((Primrec.dom_finite (pairEntryPoly (n := n))).comp Primrec.snd) Primrec.id

/-- The normalized polynomial uses only strictly increasing labels. -/
theorem usesLabels_normalizePairPoly {n : ℕ} (Q : PolyList (Fin n × Fin n)) :
    UsesLabels n (normalizePairPoly Q) := by
  have h : Q.UsesOnly Set.univ := fun _ _ _ _ => Set.mem_univ _
  refine h.subst (τ := pairEntryPoly) fun e _ => ?_
  unfold pairEntryPoly
  split_ifs with he
  · exact PolyList.usesOnly_const _
  · exact PolyList.usesOnly_var ((orderedPair_mem_labelPairs _).mpr he)

/-- Normalization can only decrease the degree. -/
theorem degree_normalizePairPoly_le {n : ℕ} (Q : PolyList (Fin n × Fin n)) :
    (normalizePairPoly Q).degree ≤ Q.degree := by
  refine (PolyList.degree_subst_le (τ := pairEntryPoly) (n := 1) (fun e => ?_) Q).trans_eq
    (mul_one _)
  unfold pairEntryPoly
  split_ifs <;> simp

/-- Normalization preserves evaluation on every law of total mass one. -/
theorem eval_normalizePairPoly {n : ℕ} (Q : PolyList (Fin n × Fin n)) {μ : Setoid (Fin n) → ℝ}
    (hμ : ∑ π, μ π = 1) : (normalizePairPoly Q).eval (pairConn μ) = Q.eval (connMatrix μ) := by
  rw [normalizePairPoly, PolyList.eval_subst, ← eval_orderedPair, PolyList.eval_relabel]
  refine congrArg Q.eval (funext fun e => ?_)
  rw [Function.comp_apply, pairEntryPoly]
  split_ifs with he
  · obtain ⟨i, j⟩ := e
    change i = j at he
    subst j
    have h : {π : Setoid (Fin n) | π i i} = Set.univ := Set.eq_univ_of_forall fun π => π.refl' i
    simp only [PolyList.eval_const, Int.cast_one, orderedPair, le_refl, ↓reduceIte,
      pairConn_of_lt μ i.isLt i.isLt, connProb_def, h, lawProb_univ, hμ]
  · exact PolyList.eval_var _ _

/-- Compile an arbitrary matrix polynomial, allowing both orientations and the diagonal. -/
def compilePairQuadratic {n : ℕ} (D : ℕ) (Q : PolyList (Fin n × Fin n)) :=
  pairQuadraticMatrix n D (normalizePairPoly Q)

/-- For fixed arity and degree the entire matrix compiler is primitive recursive. -/
theorem primrec_compilePairQuadratic (n D : ℕ) : Primrec (compilePairQuadratic (n := n) D) :=
  (primrec_pairQuadraticMatrix n D).comp (primrec_normalizePairPoly n)

/-- Every degree-bounded matrix input yields a reduced quadratic in increasing coordinates. -/
theorem isPairQuadratic_compilePairQuadratic {n D : ℕ} (hn : 1 ≤ n)
    {Q : PolyList (Fin n × Fin n)} (hd : Q.degree ≤ D) :
    IsPairQuadratic (compilePairQuadratic D Q) :=
  isPairQuadratic_pairQuadraticMatrix hn (usesLabels_normalizePairPoly Q)
    ((degree_normalizePairPoly_le Q).trans hd)

/-- A matrix polynomial has a strict violation exactly when its compiled quadratic does.
Either set of pair matrices may be enlarged inside its closure. -/
theorem IsPairLawFamily.exists_eval_pairQuadraticMatrix_neg_iff (hK : IsPairLawFamily K)
    {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {Q : PolyList (Fin n × Fin n)} (hd : Q.degree ≤ D)
    {X : Set (Fin n × Fin n → ℝ)} (hX : pairLaws (K n) ⊆ X) (hX' : X ⊆ closure (pairLaws (K n)))
    {Y : Set (Fin (pairQuadraticLabels n D) × Fin (pairQuadraticLabels n D) → ℝ)}
    (hY : pairLaws (K (pairQuadraticLabels n D)) ⊆ Y)
    (hY' : Y ⊆ closure (pairLaws (K (pairQuadraticLabels n D)))) :
    (∃ y ∈ Y, (compilePairQuadratic D Q).eval y < 0) ↔ ∃ x ∈ X, Q.eval x < 0 := by
  let _ : NeZero (pairQuadraticLabels n D) := ⟨by unfold pairQuadraticLabels; omega⟩
  have hL := usesLabels_normalizePairPoly Q
  have hd' := (degree_normalizePairPoly_le Q).trans hd
  rw [exists_mem_neg_iff_of_pairLaws hY hY', exists_mem_neg_iff_of_pairLaws hX hX']
  simp only [compilePairQuadratic, pairQuadraticMatrix,
    eval_relabel_toFinPair (usesLabels_pairQuadraticPoly hn hL hd')]
  rw [hK.exists_eval_pairQuadraticPoly_neg_iff hn hD hL hd']
  refine exists_congr fun μ => and_congr_right fun hμ => ?_
  have hs := PosetLaws.Laws.closure_finiteImageLaws_subset_simplex (hK.image hμ)
  rw [eval_normalizePairPoly Q hs.2]

end Percolation
