/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Percolation.Law.Separation
public import Percolation.Law.TwoValues
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Realization of small positive pair vectors by bond networks

See `GUIDE.md` §10, pair inequalities. The readings use increasing pairs of natural
labels, padded by zero outside the terminal set.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

section SmallPositive

section SmallPositiveHelpers

variable {n m : ℕ}

/-- A connection between the ends of a closed edge `k` needs two distinct open edges. -/
private theorem exists_two_open_of_conn {G : Network (Fin n ⊕ Fin 0) (Fin m)}
    {pr : Fin m → Fin n × Fin n} (hlt : ∀ k, (pr k).1 < (pr k).2)
    (hpr : Function.Injective pr) (hG : ∀ k, G.members k = {Sum.inl (pr k).1, Sum.inl (pr k).2})
    {ω : Fin m → Bool} {k : Fin m} (hk : ω k = false)
    (hc : G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)) :
    ∃ g h : Fin m, g ≠ h ∧ ω g = true ∧ ω h = true := by
  by_contra hno
  have hone : ∀ f g : Fin m, ω f = true → ω g = true → f = g := by
    intro f g hf hg
    by_contra hfg
    exact hno ⟨f, g, hfg, hf, hg⟩
  have key : ∀ x y : Fin n ⊕ Fin 0, Relation.EqvGen (G.Joins ω) x y →
      x = y ∨ ∃ f, ω f = true ∧ x ∈ G.members f ∧ y ∈ G.members f := by
    intro x y h
    induction h with
    | rel x y hxy =>
      obtain ⟨f, hf, hx, hy⟩ := hxy
      exact Or.inr ⟨f, hf, hx, hy⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with h | ⟨f, hf, hx, hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨f, hf, hy, hx⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨f, hf, hx, hy⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨g, hg, hy', hz⟩
        · exact Or.inr ⟨f, hf, hx, hy⟩
        · obtain rfl := hone f g hf hg
          exact Or.inr ⟨f, hf, hx, hz⟩
  rcases key _ _ hc with h | ⟨f, hf, hx, hy⟩
  · exact (ne_of_lt (hlt k)) (Sum.inl_injective h)
  · have hfk : f ≠ k := by
      rintro rfl
      rw [hk] at hf
      exact Bool.false_ne_true hf
    rw [hG f] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at hx hy
    have h1 := hlt k
    have h2 := hlt f
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy] at h1; exact lt_irrefl _ h1
    · exact hfk (hpr (Prod.ext hx hy)).symm
    · rw [hx, hy] at h1; exact lt_asymm h1 h2
    · rw [hx, hy] at h1; exact lt_irrefl _ h1

/-- The product of two distinct coordinates has expectation the product of the biases. -/
private theorem bernExp_bit_mul_bit (p : Fin m → ℝ) {g h : Fin m} (hgh : g ≠ h) :
    bernExp p (fun ω => bitInd (ω g) * bitInd (ω h)) = p g * p h := by
  have hsplit := bernExp_split p (fun ω => bitInd (ω g) * bitInd (ω h)) g
  have h1 : bernExp p (fun ω => bitInd (Function.update ω g true g) *
      bitInd (Function.update ω g true h)) = p h := by
    simp only [Function.update_self, Function.update_of_ne hgh.symm, bitInd, ite_true, one_mul]
    exact bernExp_bit p h
  have h0 : bernExp p (fun ω => bitInd (Function.update ω g false g) *
      bitInd (Function.update ω g false h)) = 0 := by
    simp only [Function.update_self, Function.update_of_ne hgh.symm, bitInd, Bool.false_eq_true,
      ite_false, zero_mul]
    exact bernExp_const p 0
  rw [hsplit, h1, h0]
  ring

/-- The union bound for the event that the closed edge `k` joins its ends. -/
private theorem bernProb_closed_conn_le {G : Network (Fin n ⊕ Fin 0) (Fin m)}
    {pr : Fin m → Fin n × Fin n} (hlt : ∀ k, (pr k).1 < (pr k).2)
    (hpr : Function.Injective pr) (hG : ∀ k, G.members k = {Sum.inl (pr k).1, Sum.inl (pr k).2})
    {p : Fin m → ℝ} (hp : IsBias p) (k : Fin m) :
    bernProb p {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} ≤
      ∑ g, ∑ h, if g = h then 0 else p g * p h := by
  have hnn : ∀ (ω : Fin m → Bool) (g h : Fin m),
      0 ≤ (if g = h then (0:ℝ) else bitInd (ω g) * bitInd (ω h)) := fun ω g h => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (bitInd_nonneg _) (bitInd_nonneg _)
  have hpt : ∀ ω : Fin m → Bool,
      ({ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} :
        Set (Fin m → Bool)).indicator 1 ω ≤
        ∑ g, ∑ h, if g = h then 0 else bitInd (ω g) * bitInd (ω h) := by
    intro ω
    by_cases hω : ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)
    · obtain ⟨g, h, hgh, hg, hh⟩ := exists_two_open_of_conn hlt hpr hG hω.1 hω.2
      rw [Set.indicator_of_mem (show ω ∈ {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1)
        (Sum.inl (pr k).2)} from hω)]
      have hterm : (if g = h then (0:ℝ) else bitInd (ω g) * bitInd (ω h)) = 1 := by
        simp [hgh, hg, hh, bitInd]
      calc (1:ℝ) = (if g = h then (0:ℝ) else bitInd (ω g) * bitInd (ω h)) := hterm.symm
        _ ≤ ∑ h', (if g = h' then (0:ℝ) else bitInd (ω g) * bitInd (ω h')) :=
          Finset.single_le_sum (fun h' _ => hnn ω g h') (Finset.mem_univ h)
        _ ≤ ∑ g', ∑ h', (if g' = h' then (0:ℝ) else bitInd (ω g') * bitInd (ω h')) :=
          Finset.single_le_sum (fun g' _ => Finset.sum_nonneg fun h' _ => hnn ω g' h')
            (Finset.mem_univ g)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1)
        (Sum.inl (pr k).2)} from hω)]
      exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ => hnn ω g h
  calc bernProb p {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)}
      = bernExp p (Set.indicator _ 1) := bernProb_def p _
    _ ≤ bernExp p (fun ω => ∑ g, ∑ h, if g = h then 0 else bitInd (ω g) * bitInd (ω h)) :=
        bernExp_mono hp hpt
    _ = ∑ g, ∑ h, bernExp p (fun ω => if g = h then 0 else bitInd (ω g) * bitInd (ω h)) := by
        simp only [bernExp_finset_sum]
    _ = ∑ g, ∑ h, if g = h then 0 else p g * p h := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        split_ifs with hgh
        · exact bernExp_const p 0
        · exact bernExp_bit_mul_bit p hgh

/-- A double sum of products of biases bounded by a common constant. -/
private theorem sum_sum_ite_le (p : Fin m → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ g h, g ≠ h → p g * p h ≤ c) :
    ∑ g, ∑ h, (if g = h then (0:ℝ) else p g * p h) ≤ m * (m * c) := by
  have inner : ∀ g : Fin m, ∑ h, (if g = h then (0:ℝ) else p g * p h) ≤ m * c := by
    intro g
    calc ∑ h, (if g = h then (0:ℝ) else p g * p h) ≤ ∑ _h : Fin m, c :=
          Finset.sum_le_sum fun h _ => by
            split_ifs with hgh
            · exact hc0
            · exact hc g h hgh
      _ = m * c := by simp
  calc ∑ g, ∑ h, (if g = h then (0:ℝ) else p g * p h) ≤ ∑ _g : Fin m, (m * c) :=
        Finset.sum_le_sum fun g _ => inner g
    _ = m * (m * c) := by simp

/-- Changing one bias changes an expectation affinely, with the slope a difference of two
expectations with that coordinate fixed. -/
private theorem bernExp_update_sub_eq (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) (i : Fin m)
    (t s : ℝ) :
    bernExp (Function.update p i t) f - bernExp (Function.update p i s) f =
      (t - s) * (bernExp (Function.update p i 1) f - bernExp (Function.update p i 0) f) := by
  rw [bernExp_update_bias_eq p f i t, bernExp_update_bias_eq p f i s,
    bernExp_update_bias_eq p f i 1, bernExp_update_bias_eq p f i 0]
  ring


/-- The slope of an event probability in one coordinate, on the box `[0, M]`, is at most
`m * (m * M)` when the event satisfies the union bound. -/
private theorem abs_bernProb_update_sub_le {A : Set (Fin m → Bool)} {M : ℝ} (hM0 : 0 ≤ M)
    (hM1 : M ≤ 1)
    (hA : ∀ p : Fin m → ℝ, IsBias p → bernProb p A ≤ ∑ g, ∑ h, if g = h then 0 else p g * p h)
    {p : Fin m → ℝ} (hp : ∀ g, p g ∈ Set.Icc (0:ℝ) M) (i : Fin m) (t s : ℝ) :
    |bernProb (Function.update p i t) A - bernProb (Function.update p i s) A| ≤
      |t - s| * (m * (m * M)) := by
  have hc : ∀ c ∈ Set.Icc (0:ℝ) 1, 0 ≤ bernProb (Function.update p i c) A ∧
      bernProb (Function.update p i c) A ≤ m * (m * M) := by
    intro c hc
    have hbias : IsBias (Function.update p i c) := by
      intro g
      by_cases hgi : g = i
      · rw [hgi, Function.update_self]; exact hc
      · rw [Function.update_of_ne hgi]; exact ⟨(hp g).1, (hp g).2.trans hM1⟩
    have hpair : ∀ g h, g ≠ h → Function.update p i c g * Function.update p i c h ≤ M := by
      intro g h hgh
      by_cases hgi : g = i
      · rw [hgi, Function.update_self, Function.update_of_ne (Ne.symm (hgi ▸ hgh))]
        calc c * p h ≤ 1 * M := mul_le_mul hc.2 (hp h).2 (hp h).1 zero_le_one
          _ = M := one_mul M
      · rw [Function.update_of_ne hgi]
        by_cases hhi : h = i
        · rw [hhi, Function.update_self]
          calc p g * c ≤ M * 1 := mul_le_mul (hp g).2 hc.2 hc.1 hM0
            _ = M := mul_one M
        · rw [Function.update_of_ne hhi]
          calc p g * p h ≤ M * M := mul_le_mul (hp g).2 (hp h).2 (hp h).1 hM0
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left hM1 hM0
            _ = M := mul_one M
    refine ⟨?_, (hA _ hbias).trans (sum_sum_ite_le _ hM0 hpair)⟩
    rw [bernProb_def]
    exact bernExp_nonneg hbias fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hdiff : bernProb (Function.update p i t) A - bernProb (Function.update p i s) A =
      (t - s) * (bernProb (Function.update p i 1) A - bernProb (Function.update p i 0) A) := by
    simp only [bernProb_def]
    exact bernExp_update_sub_eq p (A.indicator 1) i t s
  rw [hdiff, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨h1a, h1b⟩ := hc 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨h0a, h0b⟩ := hc 0 ⟨le_rfl, zero_le_one⟩
  rw [abs_le]
  constructor <;> linarith

/-- Telescoping: the event probability changes at most by the sum of the coordinate changes
times the slope bound, on the box. -/
private theorem abs_bernProb_sub_le_sum {A : Set (Fin m → Bool)} {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hA : ∀ p : Fin m → ℝ, IsBias p → bernProb p A ≤ ∑ g, ∑ h, if g = h then 0 else p g * p h)
    {q q' : Fin m → ℝ} (hq : ∀ g, q g ∈ Set.Icc (0:ℝ) M) (hq' : ∀ g, q' g ∈ Set.Icc (0:ℝ) M) :
    |bernProb q' A - bernProb q A| ≤ (∑ i, |q' i - q i|) * (m * (m * M)) := by
  classical
  have key : ∀ s : Finset (Fin m), |bernProb (fun i => if i ∈ s then q' i else q i) A -
      bernProb q A| ≤ (∑ i ∈ s, |q' i - q i|) * (m * (m * M)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      set P : Fin m → ℝ := fun i => if i ∈ s then q' i else q i with hP
      have hPbox : ∀ g, P g ∈ Set.Icc (0:ℝ) M := fun g => by
        by_cases hg : g ∈ s
        · simp only [hP, hg, ↓reduceIte]; exact hq' g
        · simp only [hP, hg, ↓reduceIte]; exact hq g
      have hmix : (fun i => if i ∈ insert a s then q' i else q i) =
          Function.update P a (q' a) := by
        funext i
        by_cases hi : i = a
        · rw [hi, Function.update_self]; simp [ha]
        · rw [Function.update_of_ne hi]
          simp [hP, Finset.mem_insert, hi]
      have hPa : P = Function.update P a (q a) := by
        funext i
        by_cases hi : i = a
        · rw [hi, Function.update_self]; simp [hP, ha]
        · rw [Function.update_of_ne hi]
      have step := abs_bernProb_update_sub_le (A := A) hM0 hM1 hA hPbox a (q' a) (q a)
      rw [← hPa] at step
      rw [hmix, Finset.sum_insert ha]
      calc |bernProb (Function.update P a (q' a)) A - bernProb q A|
          ≤ |bernProb (Function.update P a (q' a)) A - bernProb P A| +
            |bernProb P A - bernProb q A| := abs_sub_le _ _ _
        _ ≤ |q' a - q a| * (m * (m * M)) + (∑ i ∈ s, |q' i - q i|) * (m * (m * M)) :=
            add_le_add step ih
        _ = (|q' a - q a| + ∑ i ∈ s, |q' i - q i|) * (m * (m * M)) := by ring
  simpa using key Finset.univ

/-- Clamping to `[0, M]` is `1`-Lipschitz in each coordinate. -/
private theorem abs_max_min_sub_le {M a b : ℝ} :
    |max 0 (min M a) - max 0 (min M b)| ≤ |a - b| := by
  have h1 : |max 0 (min M a) - max 0 (min M b)| ≤ |min M a - min M b| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  refine h1.trans ?_
  have h2 := abs_min_sub_min_le_max M a M b
  simpa using h2

/-- A fixed point of the clamped map: a family of event probabilities with prescribed sums. -/
private theorem exists_box_fixed {As : Fin m → Set (Fin m → Bool)} (y : Fin m → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hA : ∀ k (p : Fin m → ℝ), IsBias p →
      bernProb p (As k) ≤ ∑ g, ∑ h, if g = h then 0 else p g * p h)
    (hL : (m : ℝ) * (m * (m * M)) < 1)
    (hy : ∀ k, (m : ℝ) * m * M ^ 2 ≤ y k ∧ y k ≤ M) :
    ∃ q : Fin m → ℝ, (∀ k, q k ∈ Set.Icc (0 : ℝ) M) ∧ ∀ k, q k + bernProb q (As k) = y k := by
  classical
  let clamp : (Fin m → ℝ) → (Fin m → ℝ) := fun q i => max 0 (min M (q i))
  have hclampBox : ∀ q i, clamp q i ∈ Set.Icc (0 : ℝ) M := fun q i =>
    ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
  have hclampBox' : ∀ q, ∀ i, clamp q i ∈ Set.Icc (0 : ℝ) M := fun q i => hclampBox q i
  have hclampId : ∀ q, (∀ i, q i ∈ Set.Icc (0 : ℝ) M) → clamp q = q := by
    intro q hq
    funext i
    simp only [clamp]
    rw [min_eq_right (hq i).2, max_eq_right (hq i).1]
  let T : (Fin m → ℝ) → (Fin m → ℝ) := fun q k => y k - bernProb (clamp q) (As k)
  have hIsBias : ∀ q, IsBias (clamp q) := fun q i =>
    ⟨(hclampBox q i).1, (hclampBox q i).2.trans hM1⟩
  have hbnd : ∀ q k, 0 ≤ bernProb (clamp q) (As k) ∧
      bernProb (clamp q) (As k) ≤ (m : ℝ) * m * M ^ 2 := by
    intro q k
    refine ⟨?_, ?_⟩
    · rw [bernProb_def]
      exact bernExp_nonneg (hIsBias q) fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    · refine (hA k (clamp q) (hIsBias q)).trans ?_
      have hpair : ∀ g h, g ≠ h → clamp q g * clamp q h ≤ M * M := fun g h _ =>
        mul_le_mul (hclampBox q g).2 (hclampBox q h).2 (hclampBox q h).1 hM0
      have := sum_sum_ite_le (clamp q) (mul_nonneg hM0 hM0) hpair
      calc _ ≤ (m : ℝ) * (m * (M * M)) := this
        _ = (m : ℝ) * m * M ^ 2 := by ring
  have hTbox : ∀ q k, T q k ∈ Set.Icc (0 : ℝ) M := by
    intro q k
    have hb := hbnd q k
    have hyk := hy k
    exact ⟨by simp only [T]; linarith [hb.2, hyk.1], by simp only [T]; linarith [hb.1, hyk.2]⟩
  have hLip : ∀ q q' : Fin m → ℝ, dist (T q) (T q') ≤ (m * (m * (m * M))) * dist q q' := by
    intro q q'
    rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
    intro k
    rw [Real.dist_eq]
    have hcoord : ∀ i, |clamp q' i - clamp q i| ≤ dist q q' := fun i => by
      have h1 := abs_max_min_sub_le (M := M) (a := q' i) (b := q i)
      have h2 : |q' i - q i| ≤ dist q q' := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist q' q i).trans (le_of_eq (dist_comm _ _))
      exact h1.trans h2
    have htel := abs_bernProb_sub_le_sum hM0 hM1 (fun p hp => hA k p hp)
      (hclampBox q) (hclampBox q')
    have hsum : (∑ i, |clamp q' i - clamp q i|) ≤ m * dist q q' := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hcoord i).trans ?_
      simp
    have hT : T q k - T q' k = bernProb (clamp q') (As k) - bernProb (clamp q) (As k) := by
      simp only [T]; ring
    rw [hT]
    calc |bernProb (clamp q') (As k) - bernProb (clamp q) (As k)|
        ≤ (∑ i, |clamp q' i - clamp q i|) * (m * (m * M)) := htel
      _ ≤ (m * dist q q') * (m * (m * M)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (m * (m * (m * M))) * dist q q' := by ring
  have hK : ((Real.toNNReal (m * (m * (m * M))) : NNReal) : ℝ) = m * (m * (m * M)) :=
    Real.coe_toNNReal _ (by positivity)
  have hcontr : ContractingWith (Real.toNNReal (m * (m * (m * M)))) T := by
    refine ⟨NNReal.coe_lt_coe.1 ?_, LipschitzWith.of_dist_le_mul fun q q' => ?_⟩
    · rw [hK, NNReal.coe_one]; exact hL
    · rw [hK]; exact hLip q q'
  set q0 := ContractingWith.fixedPoint T hcontr with hq0
  have hfix : T q0 = q0 := ContractingWith.fixedPoint_isFixedPt hcontr
  have hbox : ∀ k, q0 k ∈ Set.Icc (0 : ℝ) M := fun k => by
    rw [← congrFun hfix k]; exact hTbox q0 k
  have hcl : clamp q0 = q0 := hclampId q0 hbox
  refine ⟨q0, hbox, fun k => ?_⟩
  have hk := congrFun hfix k
  simp only [T, hcl] at hk
  linarith


/-- The connection probability of the closed-or-open edge `k` splits along its own bit. -/
private theorem bernProb_conn_eq_add {G : Network (Fin n ⊕ Fin 0) (Fin m)}
    {pr : Fin m → Fin n × Fin n} (hG : ∀ k, G.members k = {Sum.inl (pr k).1, Sum.inl (pr k).2})
    (p : Fin m → ℝ) (k : Fin m) :
    bernProb p {ω | G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} =
      p k + bernProb p {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} := by
  classical
  have hpt : ∀ ω : Fin m → Bool,
      ({ω | G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} : Set (Fin m → Bool)).indicator 1 ω =
        bitInd (ω k) + ({ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} :
          Set (Fin m → Bool)).indicator 1 ω := by
    intro ω
    by_cases hω : ω k = true
    · have hc : G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2) :=
        Relation.EqvGen.rel _ _ ⟨k, hω, by rw [hG k]; simp, by rw [hG k]; simp⟩
      simp [bitInd, hω, hc]
    · have hω' : ω k = false := by simpa using hω
      simp [Set.indicator_apply, bitInd, hω']
  rw [bernProb_def, bernProb_def, bernExp_congr p hpt, bernExp_add, bernExp_bit]

end SmallPositiveHelpers

/-- **Every strictly positive off-diagonal pair vector is realized up to a positive scalar** by a
finite bond network on `Fin n` (complete graph `K_n` with small edge probabilities, solved by
Banach's fixed-point theorem). -/
theorem exists_mem_bondLaws_pairConn_eq_smul (n : ℕ) {x : ℕ × ℕ → ℝ}
    (hx : ∀ i j, i < j → j < n → 0 < x (i, j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ μ ∈ bondLaws (Fin n),
      ∀ i j, i < j → j < n → pairConn μ (i, j) = ε * x (i, j) := by
  classical
  -- the pairs `i < j` of `Fin n`, enumerated by `Fin m`
  obtain ⟨m, pr, hpr, hlt, hsurj⟩ : ∃ (m : ℕ) (pr : Fin m → Fin n × Fin n),
      Function.Injective pr ∧ (∀ k, (pr k).1 < (pr k).2) ∧
        ∀ a b : Fin n, a < b → ∃ k, pr k = (a, b) := by
    let P := {p : Fin n × Fin n // p.1 < p.2}
    refine ⟨Fintype.card P, fun k => ((Fintype.equivFin P).symm k).val,
      fun k l h => (Fintype.equivFin P).symm.injective (Subtype.ext h),
      fun k => ((Fintype.equivFin P).symm k).property,
      fun a b hab => ⟨Fintype.equivFin P ⟨(a, b), hab⟩, ?_⟩⟩
    change ((Fintype.equivFin P).symm ((Fintype.equivFin P) ⟨(a, b), hab⟩)).val = (a, b)
    rw [Equiv.symm_apply_apply]
  obtain ⟨G, hG⟩ : ∃ G : Network (Fin n ⊕ Fin 0) (Fin m),
      ∀ k, G.members k = {Sum.inl (pr k).1, Sum.inl (pr k).2} :=
    ⟨⟨fun k => {Sum.inl (pr k).1, Sum.inl (pr k).2}⟩, fun k => rfl⟩
  have hbond : G.IsBond := fun k => by
    rw [hG k]
    exact Finset.card_le_two
  -- the values of the pairs, and their least value
  set xp : Fin m → ℝ := fun k => x (((pr k).1 : ℕ), ((pr k).2 : ℕ)) with hxp
  have hxp_pos : ∀ k, 0 < xp k := fun k =>
    hx _ _ (Fin.lt_def.1 (hlt k)) (pr k).2.isLt
  obtain ⟨δ, hδ, hδk⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ xp k := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · obtain ⟨k0, hk0⟩ := Finite.exists_min xp
      exact ⟨xp k0, hxp_pos k0, hk0⟩
  set X : ℝ := ∑ k, xp k with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => (hxp_pos k).le
  have hxX : ∀ k, xp k ≤ X := fun k =>
    Finset.single_le_sum (fun j _ => (hxp_pos j).le) (Finset.mem_univ k)
  -- the scale `ε`
  set ε : ℝ := min (min (δ / ((m:ℝ) ^ 2 * X ^ 2 + 1)) (1 / (2 * (m:ℝ) ^ 3 * X + 1)))
    (1 / (X + 1)) with hε
  have hε0 : 0 < ε := by
    refine lt_min (lt_min (div_pos hδ (by positivity)) (div_pos one_pos (by positivity)))
      (div_pos one_pos (by linarith))
  have hε1 : ε * ((m:ℝ) ^ 2 * X ^ 2 + 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε * (2 * (m:ℝ) ^ 3 * X + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε * (X + 1) ≤ 1 := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  set M : ℝ := ε * X with hM
  have hM0 : 0 ≤ M := mul_nonneg hε0.le hX0
  have hM1 : M ≤ 1 := by
    calc M = ε * X := rfl
      _ ≤ ε * (X + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ ≤ 1 := hε3
  have hL : (m:ℝ) * (m * (m * M)) < 1 := by
    have key : (m:ℝ) * (m * (m * M)) * 2 + ε = ε * (2 * (m:ℝ) ^ 3 * X + 1) := by
      rw [hM]; ring
    linarith
  have hy : ∀ k, (m:ℝ) * m * M ^ 2 ≤ ε * xp k ∧ ε * xp k ≤ M := by
    intro k
    constructor
    · have h0 : ε * ((m:ℝ) ^ 2 * X ^ 2) ≤ δ := by
        have : ε * ((m:ℝ) ^ 2 * X ^ 2 + 1) = ε * ((m:ℝ) ^ 2 * X ^ 2) + ε := by ring
        linarith
      calc (m:ℝ) * m * M ^ 2 = ε * (ε * ((m:ℝ) ^ 2 * X ^ 2)) := by rw [hM]; ring
        _ ≤ ε * δ := mul_le_mul_of_nonneg_left h0 hε0.le
        _ ≤ ε * xp k := mul_le_mul_of_nonneg_left (hδk k) hε0.le
    · exact mul_le_mul_of_nonneg_left (hxX k) hε0.le
  have hA : ∀ k (p : Fin m → ℝ), IsBias p →
      bernProb p {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)} ≤
        ∑ g, ∑ h, if g = h then 0 else p g * p h :=
    fun k p hp => bernProb_closed_conn_le hlt hpr hG hp k
  obtain ⟨q, hqbox, hqeq⟩ := exists_box_fixed
    (As := fun k => {ω | ω k = false ∧ G.conn ω (Sum.inl (pr k).1) (Sum.inl (pr k).2)})
    (fun k => ε * xp k) hM0 hM1 hA hL hy
  have hqbias : IsBias q := fun k => ⟨(hqbox k).1, (hqbox k).2.trans hM1⟩
  refine ⟨ε, hε0, G.termLaw Sum.inl q, mem_bondLaws_iff.2 ⟨0, m, G, q, hbond, hqbias, rfl⟩,
    fun i j hi hj => ?_⟩
  have hi' : i < n := hi.trans hj
  obtain ⟨k, hk⟩ := hsurj ⟨i, hi'⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.2 hi)
  have ha : (pr k).1 = ⟨i, hi'⟩ := by rw [hk]
  have hb : (pr k).2 = ⟨j, hj⟩ := by rw [hk]
  rw [pairConn_of_lt _ hi' hj, connProb_termLaw, ← ha, ← hb, bernProb_conn_eq_add hG q k]
  rw [hqeq k]
  simp [hxp, ha, hb]


end SmallPositive

end Percolation
