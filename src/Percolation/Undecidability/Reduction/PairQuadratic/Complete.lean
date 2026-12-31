/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.PairQuadratic.Sound
public import Percolation.Law.AttachLeaves

/-!
# Realizing exact gates by attaching independent leaves

For a negative input, all multiplication gates can be made exact simultaneously.
The construction uses only relabelling and attachment of a star at one terminal.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

local notation "sortedPairs" => List.insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b)

open PosetLaws.Laws PairQuadratic

/-- Closure properties needed to compare violations before and after adding leaves.
No assumption about independence of entries of a pair matrix is required. -/
structure IsPairLawFamily (K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)) : Prop where
  /-- Each member is a limit of monotone image laws. -/
  image {n : ℕ} : K n ⊆ closure (finiteImageLaws (Setoid (Fin n)))
  /-- Discarding or relabelling terminals by an injection preserves membership. -/
  trace {n m : ℕ} (f : Fin n → Fin m) : Function.Injective f →
    ∀ {μ}, μ ∈ K m → lawComap f μ ∈ K n
  /-- Extending by isolated terminals preserves membership. -/
  extend {n m : ℕ} (f : Fin n → Fin m) : Function.Injective f →
    ∀ {μ}, μ ∈ K n → lawMap f μ ∈ K m
  /-- One may attach an independent star with any number of leaves at an old terminal. -/
  star {n m : ℕ} {μ : Setoid (Fin n) → ℝ} (a : Fin n) {q : Fin m → ℝ} :
    μ ∈ K n → IsBias q → attachLeaves (Fin.castAdd m) (leafLabels m a) μ q ∈ K (n + m)

/-- The closure conditions hold at every rank allowing bonds. -/
theorem isPairLawFamily_rankLaws {k : ℕ} (hk : 2 ≤ k) :
    IsPairLawFamily (fun n => rankLaws (Fin n) k) where
  image := fun h => subset_closure
    (hyperLaws_subset_finiteImageLaws _ (rankLaws_subset_hyperLaws _ k h))
  trace f _ := lawComap_mem_rankLaws f hk
  extend f _ := lawMap_mem_rankLaws f
  star := by
    intro n m μ a q hμ hq
    exact attachLeaves_mem_rankLaws _ _ hk hμ hq

/-- Bond laws satisfy the closure conditions. -/
theorem isPairLawFamily_bondLaws : IsPairLawFamily (fun n => bondLaws (Fin n)) := by
  simpa only [rankLaws_two] using isPairLawFamily_rankLaws (k := 2) le_rfl

/-- Site laws satisfy the closure conditions via the hyperedge representation. -/
theorem isPairLawFamily_siteLaws : IsPairLawFamily (fun n => siteLaws (Fin n)) := by
  simp only [siteLaws_eq_hyperLaws]
  exact ⟨fun h => subset_closure (hyperLaws_subset_finiteImageLaws _ h),
    fun f _ => lawComap_mem_hyperLaws f, fun f _ => lawMap_mem_hyperLaws f,
    by
      intro n m μ a q hμ hq
      exact attachLeaves_mem_hyperLaws _ _ hμ hq⟩

/-- A product of values in `[0, 1]` lies in `[0, 1]`. -/
private theorem prod_map_mem_Icc (x0 : ℕ × ℕ → ℝ) (hx : ∀ e, 0 ≤ x0 e ∧ x0 e ≤ 1)
    (l : List (ℕ × ℕ)) : 0 ≤ (l.map x0).prod ∧ (l.map x0).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons]
    have hle := mul_le_mul (hx e).2 ih.2 ih.1 zero_le_one
    exact ⟨mul_nonneg (hx e).1 ih.1, by linarith⟩

/-- Leaf probabilities of the degree-two compiler: `0 ↦ v`, `1 ↦ 1`, `2 ↦ 1 - v`, and for `j ≥ 3`
the products of the pair values of the two halves of the gate `(j - 3) / 2`. -/
private noncomputable def pqLeafProb (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then v else if j = 1 then 1 else if j = 2 then 1 - v
  else if (j - 3) % 2 = 0 then ((((allPairGates n D).getD ((j - 3) / 2) []).take 1).map x0).prod
  else ((((allPairGates n D).getD ((j - 3) / 2) []).drop 1).map x0).prod

private theorem pqLeafProb_zero (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) :
    pqLeafProb n D x0 v 0 = v := by
  simp [pqLeafProb]

private theorem pqLeafProb_one (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) :
    pqLeafProb n D x0 v 1 = 1 := by
  simp [pqLeafProb]

private theorem pqLeafProb_two (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) :
    pqLeafProb n D x0 v 2 = 1 - v := by
  simp [pqLeafProb]

private theorem pqLeafProb_take (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) (idx : ℕ) :
    pqLeafProb n D x0 v (3 + 2 * idx) =
      ((((allPairGates n D).getD idx []).take 1).map x0).prod := by
  have h0 : ¬ (3 + 2 * idx = 0) := by omega
  have h1 : ¬ (3 + 2 * idx = 1) := by omega
  have h2 : ¬ (3 + 2 * idx = 2) := by omega
  have h3 : (3 + 2 * idx - 3) % 2 = 0 := by omega
  have h4 : (3 + 2 * idx - 3) / 2 = idx := by omega
  simp only [pqLeafProb, h0, h1, h2, h3, h4, ↓reduceIte]

private theorem pqLeafProb_drop (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (v : ℝ) (idx : ℕ) :
    pqLeafProb n D x0 v (3 + 2 * idx + 1) =
      ((((allPairGates n D).getD idx []).drop 1).map x0).prod := by
  have h0 : ¬ (3 + 2 * idx + 1 = 0) := by omega
  have h1 : ¬ (3 + 2 * idx + 1 = 1) := by omega
  have h2 : ¬ (3 + 2 * idx + 1 = 2) := by omega
  have h3 : ¬ ((3 + 2 * idx + 1 - 3) % 2 = 0) := by omega
  have h4 : (3 + 2 * idx + 1 - 3) / 2 = idx := by omega
  simp only [pqLeafProb, h0, h1, h2, h3, h4, ↓reduceIte]

private theorem pqLeafProb_mem (n D : ℕ) (x0 : ℕ × ℕ → ℝ) (hx : ∀ e, 0 ≤ x0 e ∧ x0 e ≤ 1)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (j : ℕ) :
    pqLeafProb n D x0 v j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pqLeafProb
  split_ifs
  · exact ⟨hv0, hv1⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith, by linarith⟩
  · exact prod_map_mem_Icc x0 hx _
  · exact prod_map_mem_Icc x0 hx _

/-- Transport of the pair connection probabilities along the equality of the label counts. -/
private theorem pairConn_lawMap_cast {n M N : ℕ} (h : n + M = N)
    (ν₀ : Setoid (Fin (n + M)) → ℝ) {i j : ℕ} (hi : i < n + M) (hj : j < n + M) :
    pairConn (lawMap (Fin.cast h) ν₀) (i, j) = pairConn ν₀ (i, j) := by
  have hiN : i < N := h ▸ hi
  have hjN : j < N := h ▸ hj
  rw [pairConn_of_lt _ hiN hjN, pairConn_of_lt _ hi hj]
  have hcast : Function.Injective (Fin.cast h) := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; simpa using this)
  have he := congrArg (fun ν => connProb ν ⟨i, hi⟩ ⟨j, hj⟩) (lawComap_lawMap hcast ν₀)
  simp only [connProb_lawComap] at he
  exact he

/-- The value of a gate output of a monomial with at most `D` factors, from the values on the
gate pairs and on the leaves. -/
private theorem gate_monomial_value (n D : ℕ) (x0 y : ℕ × ℕ → ℝ)
    (hy1 : ∀ i j, i < n → j < n → i < j → y (i, j) = x0 (i, j))
    (hy0 : y (0, n + 1) = 1)
    (hyG : ∀ idx < (allPairGates n D).length,
      y (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) =
        ((((allPairGates n D).getD idx []).take 1).map x0).prod *
          ((((allPairGates n D).getD idx []).drop 1).map x0).prod) :
    ∀ m : List (ℕ × ℕ), m.length ≤ D → (∀ e ∈ m, e.1 < e.2 ∧ e.2 < n) →
      y (gateOutPair n (allPairGates n D) m) = (m.map x0).prod := by
  intro m hmD hm
  rcases hlen : m.length with _ | _ | k
  · have hnil : m = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    rw [gateOutPair_nil, hy0]
    simp
  · obtain ⟨e, rfl⟩ : ∃ e, m = [e] := by
      rcases m with _ | ⟨e, _ | ⟨e', rest⟩⟩
      · simp at hlen
      · exact ⟨e, rfl⟩
      · simp at hlen
    obtain ⟨i, j⟩ := e
    have h := hm (i, j) (by simp)
    simp only at h
    rw [gateOutPair_single, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact hy1 i j (by omega) h.2 h.1
  · have hsl : (sortedPairs m).length = k + 2 := by rw [List.length_insertionSort, hlen]
    obtain ⟨e, e', rest, hs⟩ : ∃ (e e' : ℕ × ℕ) (rest : List (ℕ × ℕ)),
        sortedPairs m = e :: e' :: rest := by
      rcases hsort : sortedPairs m with _ | ⟨e, _ | ⟨e', rest⟩⟩
      · rw [hsort] at hsl; simp at hsl
      · rw [hsort] at hsl; simp at hsl
      · exact ⟨e, e', rest, rfl⟩
    have hmem : sortedPairs m ∈ allPairGates n D :=
      sortedPairs_mem_allPairGates hm (by omega) (by omega)
    rw [hs] at hmem
    have hidx : (allPairGates n D).idxOf (e :: e' :: rest) < (allPairGates n D).length :=
      List.idxOf_lt_length_iff.2 hmem
    have hget : (allPairGates n D).getD ((allPairGates n D).idxOf (e :: e' :: rest)) [] =
        e :: e' :: rest := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    have hyGi := hyG _ hidx
    rw [hget] at hyGi
    have hperm : ((sortedPairs m).map x0).prod = (m.map x0).prod :=
      ((List.perm_insertionSort _ m).map x0).prod_eq
    rw [gateOutPair_of_sortedPairs n (allPairGates n D) hs, hyGi, ← hperm, hs]
    simp [List.map_cons, List.prod_cons]


/-- Any strict violation extends to a strict violation of the quadratic compiler. -/
theorem IsPairLawFamily.exists_mem_pairQuadraticPoly_neg_of_neg
    {K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} (hK : IsPairLawFamily K)
    {n D : ℕ} (hn : 1 ≤ n) {Q : PolyList (ℕ × ℕ)} (hL : UsesLabels n Q) (hdeg : Q.degree ≤ D)
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ K n) (hneg : Q.eval (pairConn μ) < 0) :
    ∃ ν ∈ K (pairQuadraticLabels n D), (pairQuadraticPoly n D Q).eval (pairConn ν) < 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 3 + 2 * (allPairGates n D).length := ⟨_, rfl⟩
  have hNM : n + M = pairQuadraticLabels n D := by unfold pairQuadraticLabels; omega
  have hs := closure_finiteImageLaws_subset_simplex (hK.image hμ)
  have hx01 := pairConn_mem_Icc hs
  -- the value `Qv` of `Q` at the restriction of `μ`, and the absolute coefficient bound
  obtain ⟨Qv, hQv⟩ : ∃ Qv : ℝ, Qv = Q.eval (pairConn μ) := ⟨_, rfl⟩
  have hQneg : Qv < 0 := by rw [hQv]; exact hneg
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (Q.coeffSum : ℝ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hQabs : |Qv| ≤ C := by
    rw [hQv, hC]
    exact Q.abs_eval_le_coeffSum fun e => by
      rw [abs_of_nonneg (hx01 e).1]; exact (hx01 e).2
  have hS : 0 < 1 + C := by linarith
  -- the leaf probability of the zero-th leaf
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = -Qv / (1 + C) := ⟨_, rfl⟩
  have hvpos : 0 < v := by rw [hv]; exact div_pos (by linarith) hS
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hS]
    linarith [neg_le_abs Qv]
  have hSv : (1 + C) * v = -Qv := by
    rw [hv]
    field_simp
  -- the leaf probabilities and the attachment
  obtain ⟨q, hq_def⟩ : ∃ q : Fin M → ℝ, ∀ j, q j = pqLeafProb n D (pairConn μ) v j.val :=
    ⟨fun j => pqLeafProb n D (pairConn μ) v j.val, fun j => rfl⟩
  have hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    rw [hq_def]
    exact pqLeafProb_mem n D _ hx01 hvpos.le hv1 _
  let a : Fin n := ⟨0, hn⟩
  let μ' := attachLeaves (Fin.castAdd M) (leafLabels M a) μ q
  obtain ⟨hspec3, hspec4, hspec5⟩ := attachLeaves_spec a hs.2 q
  obtain ⟨ν, hν⟩ : ∃ ν : Setoid (Fin (pairQuadraticLabels n D)) → ℝ,
      ν = lawMap (Fin.cast hNM) (μ') := ⟨_, rfl⟩
  have hνval : ∀ i j : ℕ, i < n + M → j < n + M →
      pairConn ν (i, j) = pairConn (μ') (i, j) := by
    intro i j hi hj
    rw [hν]
    exact pairConn_lawMap_cast hNM _ hi hj
  have hb1 : ∀ i j : ℕ, i < n → j < n →
      pairConn (μ') (i, j) = pairConn μ (i, j) := by
    intro i j hi hj
    rw [pairConn_of_lt (μ') (show i < n + M by omega)
      (show j < n + M by omega), pairConn_of_lt μ hi hj]
    exact hspec3 ⟨i, hi⟩ ⟨j, hj⟩
  have hb2 : ∀ j : ℕ, j < M → pairConn (μ') (0, n + j) =
      pqLeafProb n D (pairConn μ) v j := by
    intro j hj
    rw [pairConn_of_lt (μ') (show 0 < n + M by omega)
      (show n + j < n + M by omega)]
    have h := hspec4 ⟨j, hj⟩
    rw [hq_def] at h
    exact h
  have hb3 : ∀ i j : ℕ, i < M → j < M → i ≠ j →
      pairConn (μ') (n + i, n + j) =
        pqLeafProb n D (pairConn μ) v i * pqLeafProb n D (pairConn μ) v j := by
    intro i j hi hj hij
    rw [pairConn_of_lt (μ') (show n + i < n + M by omega)
      (show n + j < n + M by omega)]
    have h := hspec5 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
    rw [hq_def, hq_def] at h
    exact h
  -- the values of `ν`
  have hνb1 : ∀ i j : ℕ, i < n → j < n → pairConn ν (i, j) = pairConn μ (i, j) := by
    intro i j hi hj
    rw [hνval i j (by omega) (by omega), hb1 i j hi hj]
  have hνb2 : ∀ j : ℕ, j < M → pairConn ν (0, n + j) = pqLeafProb n D (pairConn μ) v j := by
    intro j hj
    rw [hνval 0 (n + j) (by omega) (by omega), hb2 j hj]
  have hνb3 : ∀ i j : ℕ, i < M → j < M → i ≠ j →
      pairConn ν (n + i, n + j) =
        pqLeafProb n D (pairConn μ) v i * pqLeafProb n D (pairConn μ) v j := by
    intro i j hi hj hij
    rw [hνval (n + i) (n + j) (by omega) (by omega), hb3 i j hi hj hij]
  -- the gate outputs
  have hyG : ∀ idx < (allPairGates n D).length,
      pairConn ν (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) =
        ((((allPairGates n D).getD idx []).take 1).map (pairConn μ)).prod *
          ((((allPairGates n D).getD idx []).drop 1).map (pairConn μ)).prod := by
    intro idx hidx
    have hidx3 : 3 + 2 * idx + 1 < M := by rw [hM]; omega
    have h1 := hνb3 (3 + 2 * idx) (3 + 2 * idx + 1) (by omega) hidx3 (by omega)
    rw [show n + 3 + 2 * idx + 1 = n + (3 + 2 * idx + 1) by omega,
      show n + 3 + 2 * idx = n + (3 + 2 * idx) by omega, h1, pqLeafProb_take, pqLeafProb_drop]
  have hmono := gate_monomial_value n D (pairConn μ) (pairConn ν)
    (fun i j hi hj _ => hνb1 i j hi hj) (by rw [hνb2 1 (by omega), pqLeafProb_one]) hyG
  -- every gate block vanishes at `ν`
  have hgate0 : ∀ idx < (allPairGates n D).length, pqGate n D C (pairConn ν) idx = 0 := by
    intro idx hidx
    have hgmem : (allPairGates n D).getD idx [] ∈ allPairGates n D := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    obtain ⟨hg2, hgD, hgoff⟩ := mem_allPairGates_bounds hgmem
    have hidx3 : 3 + 2 * idx < M := by rw [hM]; omega
    have hlt1 : ((allPairGates n D).getD idx [] |>.take 1).length ≤ D := by
      simp only [List.length_take]; omega
    have hlt2 : ((allPairGates n D).getD idx [] |>.drop 1).length ≤ D := by
      simp only [List.length_drop]; omega
    have e1 : pairConn ν (0, n + 3 + 2 * idx) =
        ((((allPairGates n D).getD idx []).take 1).map (pairConn μ)).prod := by
      rw [show n + 3 + 2 * idx = n + (3 + 2 * idx) by omega, hνb2 _ hidx3, pqLeafProb_take]
    have e3 : pairConn ν (0, n + 3 + 2 * idx + 1) =
        ((((allPairGates n D).getD idx []).drop 1).map (pairConn μ)).prod := by
      rw [show n + 3 + 2 * idx + 1 = n + (3 + 2 * idx + 1) by omega,
        hνb2 _ (by omega), pqLeafProb_drop]
    have e2 := hmono _ hlt1 (fun e he => hgoff e (List.mem_of_mem_take he))
    have e4 := hmono _ hlt2 (fun e he => hgoff e (List.mem_of_mem_drop he))
    unfold pqGate
    rw [e1, e2, e3, e4, hyG idx hidx]
    ring
  have hsum0 :
      ((List.range (allPairGates n D).length).map (pqGate n D C (pairConn ν))).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hy
    exact hgate0 idx (List.mem_range.1 hidx)
  have hLsum : (Q.map fun t => (t.1 : ℝ) *
      pairConn ν (gateOutPair n (allPairGates n D) t.2)).sum = Qv := by
    rw [hQv]
    unfold PolyList.eval
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [hmono t.2 (PolyList.degree_le_iff.mp hdeg t ht) (fun e he => hL t ht e he)]
  have hlabel0 : pairConn ν (0, n) = v := by
    have h := hνb2 0 (by omega)
    rw [Nat.add_zero, pqLeafProb_zero] at h
    exact h
  have hlabel1 : pairConn ν (0, n + 1) = 1 := by
    rw [hνb2 1 (by omega), pqLeafProb_one]
  have hlabel2 : pairConn ν (0, n + 2) = 1 - v := by
    rw [hνb2 2 (by omega), pqLeafProb_two]
  have hQ' : Qv = -((1 + C) * v) := by linarith
  have hfinal : (pairQuadraticPoly n D Q).eval (pairConn ν) = -((1 + C) ^ 2 * (v * v)) := by
    rw [eval_pairQuadraticPoly, ← hC, hsum0, hLsum, hlabel0, hlabel1, hlabel2, hQ']
    ring
  refine ⟨ν, ?_, ?_⟩
  · rw [hν]
    exact hK.extend (Fin.cast hNM) (fun i j h => Fin.ext (by
      have := congrArg Fin.val h; simpa using this))
      (hK.star a hμ hq)
  · rw [hfinal]
    exact neg_lt_zero.2 (mul_pos (pow_pos hS 2) (mul_pos hvpos hvpos))

end Percolation
