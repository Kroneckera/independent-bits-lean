/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import ComputableAnalysis.Computability.PartrecCode.Enum
public import ComputableAnalysis.Computability.Real.Name
public import ComputableAnalysis.Computability.Witness

/-!
# Comparing computable real numbers

A strict inequality between two computable real numbers can be confirmed, an equality cannot.

* `Nat.Partrec.Code.IsNameOf c x`: the program `c` computes a Cauchy name of `x`.
* `Real.exists_partrec_lt`: one algorithm receives two programs that compute names of `x` and `y`
  and finds the larger one of the two numbers, if they are different; if `x = y`, it runs forever.
* `ComputableRealOn.exists_partrec_decide_nonneg`: one algorithm finds the signs of all numbers of a
  uniformly computable family that are different from zero.
* `REPred.exists_computableRealOn_pos`: every computably enumerable predicate is the positivity of
  a uniformly computable family of nonnegative numbers (the converse of
  `ComputableRealOn.rePred_pos`).
* `exists_computableRealOn_not_rePred_eq_zero`: hence there are uniformly computable numbers
  `f 0, f 1, … ≥ 0` for which the set `{e | f e = 0}` is not computably enumerable.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000, Chapter 4.
-/

@[expose] public section

open Nat.Partrec (Code)

/-- The program `c` computes a Cauchy name of the real number `x`: on the input `n` it prints a
rational number within `2⁻ⁿ` of `x`. -/
def Nat.Partrec.Code.IsNameOf (c : Code) (x : ℝ) : Prop :=
  ∃ q : ℕ → ℚ, (∀ n, c.evalDecode n = Part.some (q n)) ∧ Real.IsCauchyName q x

/-- A real number is computable if and only if some program computes a Cauchy name of it. -/
theorem Real.isComputable_iff_exists_isNameOf {x : ℝ} :
    Real.IsComputable x ↔ ∃ c : Code, c.IsNameOf x := by
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨c, hc⟩ := Code.exists_evalDecode_eq hq.partrec
    exact ⟨c, q, hc, hx⟩
  · rintro ⟨c, q, hc, hx⟩
    refine ⟨q, ?_, hx⟩
    have h : Partrec fun n : ℕ => c.evalDecode (β := ℚ) n :=
      Code.evalDecode_part.comp (Computable.const c) Computable.id
    exact h.of_eq hc

/-- The comparison of two programs: the least `n` at which their outputs differ by more than the
errors `2 · 2⁻ⁿ` decides. -/
private def compareCodes (z : Code × Code) : Part Bool :=
  (Nat.rfind fun n => (z.1.evalDecode n).bind fun q : ℚ => (z.2.evalDecode n).map fun r : ℚ =>
    decide (2 * ((2 : ℚ) ^ n)⁻¹ < |q - r|)).bind fun n =>
      (z.1.evalDecode n).bind fun q : ℚ => (z.2.evalDecode n).map fun r : ℚ => decide (q < r)

private theorem partrec_compareCodes : Partrec compareCodes := by
  -- both programs run on `n`, and a computable function of the two outputs is returned
  have key (g : (ℕ × ℚ) × ℚ → Bool) (hg : Computable g) : Partrec fun y : (Code × Code) × ℕ =>
      (y.1.1.evalDecode y.2).bind fun q : ℚ => (y.1.2.evalDecode y.2).map fun r : ℚ =>
        g ((y.2, q), r) := by
    refine Partrec.bind (Code.evalDecode_part.comp (Computable.fst.comp Computable.fst)
      Computable.snd) ?_
    refine Partrec.map (Code.evalDecode_part.comp (Computable.snd.comp (Computable.fst.comp
      Computable.fst)) (Computable.snd.comp Computable.fst)) ?_
    exact (hg.comp (((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)).to₂
  have h₁ : Computable fun y : (ℕ × ℚ) × ℚ => decide (2 * ((2 : ℚ) ^ y.1.1)⁻¹ < |y.1.2 - y.2|) := by
    obtain ⟨_, h⟩ := Primrec.rat_lt.comp (α := (ℕ × ℚ) × ℚ)
      (Primrec.rat_mul.comp (Primrec.const 2)
        (Primrec.rat_inv_two_pow.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.rat_abs.comp (Primrec.rat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    exact h.to_comp.of_eq fun _ => by congr
  have h₂ : Computable fun y : (ℕ × ℚ) × ℚ => decide (y.1.2 < y.2) := by
    obtain ⟨_, h⟩ := Primrec.rat_lt.comp (α := (ℕ × ℚ) × ℚ)
      (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact h.to_comp.of_eq fun _ => by congr
  exact Partrec.bind (Partrec.rfind (key _ h₁)) (key _ h₂)

/-- **Finding the larger one of two computable numbers.** One algorithm receives two programs that
compute Cauchy names of `x` and `y`. If `x < y` or `y < x`, it stops with this answer; if `x = y`,
it runs forever. -/
theorem Real.exists_partrec_lt :
    ∃ F : Code × Code →. Bool, Partrec F ∧ ∀ (c d : Code) (x y : ℝ), c.IsNameOf x → d.IsNameOf y →
      (x < y → F (c, d) = Part.some true) ∧ (y < x → F (c, d) = Part.some false) ∧
        (x = y → F (c, d) = Part.none) := by
  refine ⟨compareCodes, partrec_compareCodes, fun c d x y ⟨q, hc, hq⟩ ⟨r, hd, hr⟩ => ?_⟩
  have hF : compareCodes (c, d) = (Nat.rfind fun n =>
      Part.some (decide (2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n|))).bind fun n =>
        Part.some (decide (q n < r n)) := by
    simp only [compareCodes, hc, hd, Part.bind_some, Part.map_some]
  -- if the outputs differ by more than the errors, they are in the order of `x` and `y`
  have hlt (n : ℕ) (h : 2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n|) :
      x < y ∧ q n < r n ∨ y < x ∧ ¬q n < r n := by
    rcases lt_abs.1 h with h | h
    · exact Or.inr ⟨(hr.lt_iff hq).2 ⟨n, by linarith⟩,
        not_lt.2 (by linarith [inv_pos.2 (pow_pos (zero_lt_two' ℚ) n)])⟩
    · exact Or.inl ⟨(hq.lt_iff hr).2 ⟨n, by linarith⟩,
        by linarith [inv_pos.2 (pow_pos (zero_lt_two' ℚ) n)]⟩
  have hval (hne : ∃ n, 2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n|) :
      ∃ n, 2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n| ∧
        compareCodes (c, d) = Part.some (decide (q n < r n)) := by
    refine ⟨Nat.find hne, Nat.find_spec hne, ?_⟩
    rw [hF, show (Nat.rfind fun n => Part.some (decide (2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n|))) =
      Part.some (Nat.find hne) from Part.eq_some_iff.2 (Nat.mem_rfind.2
        ⟨by simpa using Nat.find_spec hne, fun hm => by simpa using Nat.find_min hne hm⟩),
      Part.bind_some]
  refine ⟨fun h => ?_, fun h => ?_, fun h => Part.eq_none_iff'.2 fun hdom => ?_⟩
  · obtain ⟨n, hn⟩ := (hq.lt_iff hr).1 h
    obtain ⟨m, hm, hFm⟩ := hval ⟨n, lt_abs.2 (Or.inr (by linarith))⟩
    rcases hlt m hm with h' | h'
    · rw [hFm, decide_eq_true h'.2]
    · exact absurd h'.1 h.not_gt
  · obtain ⟨n, hn⟩ := (hr.lt_iff hq).1 h
    obtain ⟨m, hm, hFm⟩ := hval ⟨n, lt_abs.2 (Or.inl (by linarith))⟩
    rcases hlt m hm with h' | h'
    · exact absurd h'.1 h.not_gt
    · rw [hFm, decide_eq_false h'.2]
  · rw [hF] at hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨n, hn, -⟩ := Part.mem_bind_iff.1 hb
    have hn' : 2 * ((2 : ℚ) ^ n)⁻¹ < |q n - r n| := by simpa using Nat.rfind_spec hn
    rcases hlt n hn' with h' | h'
    · exact h'.1.ne h
    · exact h'.1.ne' h

/-- **The sign on a promise**: for a computable family one algorithm decides whether `f a ≥ 0`, if
`f a` is not zero. (For `f a = 0` no answer is promised.) -/
theorem ComputableRealOn.exists_partrec_decide_nonneg {α : Type*} [Primcodable α] {f : α → ℝ}
    {s : Set α} (hf : ComputableRealOn f s) :
    ∃ d : α →. Bool, Partrec d ∧ ∀ a ∈ s, f a ≠ 0 → ∃ b ∈ d a, (b = true ↔ 0 ≤ f a) := by
  obtain ⟨q, hq, hname⟩ := hf
  have hlt : Computable₂ fun a b : ℚ => decide (a < b) := Primrec.rat_lt.decide.to_comp
  have htest : Computable fun y : α × ℕ => decide (((2 : ℚ) ^ y.2)⁻¹ < |q y.1 y.2|) :=
    hlt.comp (Primrec.rat_inv_two_pow.to_comp.comp Computable.snd)
      (Primrec.rat_abs.to_comp.comp hq)
  -- search for the first term of the name that is farther from `0` than its accuracy
  have hsearch : Partrec fun a =>
      Nat.rfind fun k => Part.some (decide (((2 : ℚ) ^ k)⁻¹ < |q a k|)) :=
    Partrec.rfind htest.partrec
  have hsign : Computable₂ fun a k => decide (0 < q a k) := hlt.comp (Computable.const (0 : ℚ)) hq
  refine ⟨_, hsearch.map hsign, fun a ha h0 => ?_⟩
  have hex : ∃ k : ℕ, ((2 : ℚ) ^ k)⁻¹ < |q a k| := by
    rcases h0.lt_or_gt with h | h
    · obtain ⟨k, hk⟩ := ((hname a ha).lt_ratCast_iff 0).1 (by simpa using h)
      exact ⟨k, lt_abs.2 (Or.inr (by linarith))⟩
    · obtain ⟨k, hk⟩ := (hname a ha).pos_iff.1 h
      exact ⟨k, lt_abs.2 (Or.inl hk)⟩
  refine ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec hex, fun hm => by
    simpa using Nat.find_min hex hm⟩), ?_⟩
  rw [decide_eq_true_iff]
  have hk := Nat.find_spec hex
  constructor
  · intro hpos
    rw [abs_of_pos hpos] at hk
    exact ((hname a ha).pos_iff.2 ⟨_, hk⟩).le
  · intro hnn
    by_contra! hneg
    rw [abs_of_nonpos hneg] at hk
    have := ((hname a ha).lt_ratCast_iff 0).2 ⟨Nat.find hex, by linarith⟩
    exact absurd hnn (not_le.2 (by simpa using this))

/-- **Computable enumerability as positivity**: for a computably enumerable predicate `p` there are
uniformly computable numbers `f a ≥ 0` with `p a ↔ 0 < f a`. -/
theorem REPred.exists_computableRealOn_pos {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) :
    ∃ f : α → ℝ, ComputableRealOn f Set.univ ∧ (∀ a, 0 ≤ f a) ∧ ∀ a, p a ↔ 0 < f a := by
  obtain ⟨R, ⟨hd, hR⟩, hpR⟩ := hp.exists_primrecPred
  -- `f a` is the sum of `2⁻ⁿ⁻¹` over the witnesses `n` for `a`, and the partial sums form a name
  let t (a : α) (n : ℕ) : ℚ := bif decide (R (a, n)) then ((2 : ℚ) ^ (n + 1))⁻¹ else 0
  have ht0 (a : α) (n : ℕ) : 0 ≤ (t a n : ℝ) := by
    simp only [t]
    cases decide (R (a, n)) <;> simp
  have hle (a : α) (n : ℕ) : (t a n : ℝ) ≤ (1 / 2) ^ (n + 1) := by
    simp only [t]
    cases decide (R (a, n)) <;> simp
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 summable_geometric_two
  have hsum (a : α) : Summable fun n => (t a n : ℝ) :=
    Summable.of_nonneg_of_le (ht0 a) (hle a) hgeo
  refine ⟨fun a => ∑' n, (t a n : ℝ), ⟨fun a n => ∑ k ∈ Finset.range n, t a k, ?_, ?_⟩,
    fun a => tsum_nonneg (ht0 a), fun a => ?_⟩
  · have ht : Primrec₂ t := Primrec.cond hR
      (Primrec.rat_inv_two_pow.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const 0)
    refine ((Primrec.nat_rec (f := fun _ : α => (0 : ℚ)) (g := fun a x => x.2 + t a x.1)
      (Primrec.const 0) (Primrec.rat_add.comp (Primrec.snd.comp Primrec.snd) (ht.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)))).of_eq fun a n => ?_).to_comp
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]
  · intro a _ n
    have hshift := (summable_nat_add_iff n).2 (hsum a)
    have h := (hsum a).sum_add_tsum_nat_add n
    have hbound : ∑' k, (t a (k + n) : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ :=
      calc ∑' k, (t a (k + n) : ℝ) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + n + 1) :=
            hshift.tsum_le_tsum (fun k => hle a (k + n)) ((summable_nat_add_iff n).2 hgeo)
        _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ k := by
            congr 1 with k
            ring
        _ = ((2 : ℝ) ^ n)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_two, pow_succ, one_div, inv_pow]
            ring
    push_cast
    rw [abs_sub_comm, ← h, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun k => ht0 a (k + n))]
    exact hbound
  · rw [hpR a]
    constructor
    · rintro ⟨n, hn⟩
      exact (hsum a).tsum_pos (ht0 a) n (by simp [t, hn])
    · intro h
      by_contra hno
      push Not at hno
      simp [t, hno] at h

/-- **Equality with zero cannot be confirmed**: there are uniformly computable numbers `f e ≥ 0`
such that the set of the `e` with `f e = 0` is not computably enumerable. -/
theorem exists_computableRealOn_not_rePred_eq_zero :
    ∃ f : ℕ → ℝ, ComputableRealOn f Set.univ ∧ (∀ e, 0 ≤ f e) ∧ ¬REPred fun e => f e = 0 := by
  obtain ⟨f, hf, h0, hpos⟩ := Code.rePred_haltSet.exists_computableRealOn_pos
  refine ⟨f, hf, h0, fun h => Code.not_rePred_not_haltSet (h.of_eq fun e => ?_)⟩
  rw [hpos e, not_lt, le_antisymm_iff, and_iff_left (h0 e)]
