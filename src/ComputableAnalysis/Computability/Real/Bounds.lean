/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.ComputablePred
public import ComputableAnalysis.Computability.Real.Name

/-!
# Computable reals from lower and upper bounds

A family of real numbers is computable on a set iff it has computable rational lower and upper
bounds whose gaps become arbitrarily small. From bounds, a Cauchy name is computed by searching
for an index with a small gap (`REPred.exists_computable_choice`); the search halts because the gaps
close at every parameter (not only on the set), which keeps `ComputableRealOn` a total notion. From
a name `q`, the bounds are `q n ∓ 2⁻ⁿ`. For a single real number this is the characterisation of
computable reals as those computable from below and from above with a computable modulus.

It is also enough that the rational numbers below and those above the real can be enumerated
(`ComputableRealOn.of_rePred`, the converse of `ComputableRealOn.rePred_ratCast_lt` and
`ComputableRealOn.rePred_lt_ratCast`): one searches for one number of each kind at a small distance.
Only one of the two searches need end at the number itself, if it is rational, so the enumerations
may contain it or not.

## Main statements

* `ComputableRealOn.of_bounds`, `ComputableRealOn.exists_bounds`,
  `computableRealOn_iff_exists_bounds`.
* `ComputableRealOn.of_rePred`: a family of reals with computably enumerable sets of rational lower
  and upper bounds, which come arbitrarily close, is computable.
* `Real.isComputable_iff_computableRealOn`, `Real.isComputable_iff_exists_bounds`.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000, §4.1 (the Cauchy representation and its
  equivalence with representations by lower and upper bounds).
-/

@[expose] public section

open Set

namespace ComputableRealOn

variable {α : Type*} [Primcodable α] {f : α → ℝ} {s : Set α}

/-- **Computable from below and from above.** A family with computable rational lower and upper
bounds whose gaps become arbitrarily small is computable. The gaps must close at every `a` (not
only on `s`), so that the search for a small gap halts. -/
theorem of_bounds {l u : α → ℕ → ℚ} (hl : Computable₂ l) (hu : Computable₂ u)
    (hlf : ∀ a ∈ s, ∀ n, (l a n : ℝ) ≤ f a) (hfu : ∀ a ∈ s, ∀ n, f a ≤ u a n)
    (hgap : ∀ a k, ∃ n, u a n - l a n ≤ ((2 : ℚ) ^ k)⁻¹) : ComputableRealOn f s := by
  have hle : ComputablePred fun z : ℚ × ℚ => z.1 ≤ z.2 := by
    obtain ⟨w, h⟩ := Primrec.rat_le
    exact ⟨w, h.to_comp⟩
  have h₁ : Computable fun y : (α × ℕ) × ℕ => y.1.1 := Computable.fst.comp Computable.fst
  -- `g (a, k)` is a stage at which the gap is at most `2⁻ᵏ`
  obtain ⟨g, hg, hgk⟩ := REPred.exists_computable_choice
    (p := fun (x : α × ℕ) (n : ℕ) => u x.1 n - l x.1 n ≤ ((2 : ℚ) ^ x.2)⁻¹)
    (hle.comp ((Primrec.rat_sub.to_comp.comp (hu.comp h₁ Computable.snd)
      (hl.comp h₁ Computable.snd)).pair (Primrec.rat_inv_two_pow.to_comp.comp
        (Computable.snd.comp Computable.fst)))).to_re fun x => hgap x.1 x.2
  refine ⟨fun a k => l a (g (a, k)), hl.comp Computable.fst hg, fun a ha k => ?_⟩
  have h1 := hlf a ha (g (a, k))
  have h2 := hfu a ha (g (a, k))
  have h3 : ((u a (g (a, k)) - l a (g (a, k)) : ℚ) : ℝ) ≤ ((((2 : ℚ) ^ k)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast hgk (a, k)
  push_cast at h3
  rw [abs_le]
  constructor <;> linarith

/-- A computable family has computable rational lower and upper bounds with closing gaps. -/
theorem exists_bounds (h : ComputableRealOn f s) :
    ∃ l u : α → ℕ → ℚ, Computable₂ l ∧ Computable₂ u ∧ (∀ a ∈ s, ∀ n, (l a n : ℝ) ≤ f a) ∧
      (∀ a ∈ s, ∀ n, f a ≤ u a n) ∧ ∀ a k, ∃ n, u a n - l a n ≤ ((2 : ℚ) ^ k)⁻¹ := by
  obtain ⟨q, hq, hqf⟩ := h
  have hinv : Computable fun y : α × ℕ => ((2 : ℚ) ^ y.2)⁻¹ :=
    Primrec.rat_inv_two_pow.to_comp.comp Computable.snd
  refine ⟨fun a n => q a n - ((2 : ℚ) ^ n)⁻¹, fun a n => q a n + ((2 : ℚ) ^ n)⁻¹,
    (Primrec.rat_sub.to_comp).comp hq hinv, (Primrec.rat_add.to_comp).comp hq hinv,
    fun a ha n => ?_, fun a ha n => ?_, fun a k => ⟨k + 1, ?_⟩⟩
  · have := (abs_le.mp (hqf a ha n)).2
    push_cast
    linarith
  · have := (abs_le.mp (hqf a ha n)).1
    push_cast
    linarith
  · have e : ∀ x t : ℚ, x + t - (x - t) = 2 * t := fun x t => by ring
    rw [e, pow_succ]
    exact le_of_eq (by ring)

/-- **Computable reals from two enumerations.** Let `p` and `q` be computably enumerable relations
between `α` and the rational numbers, such that for `a ∈ s` the numbers related to `a` by `p` are
lower bounds of `f a` and include all numbers `r < f a`, and those related by `q` are upper bounds
and include all numbers `r > f a`. If the complement of `s` is computably enumerable, the family `f`
is computable on `s`. -/
theorem of_rePred {p q : α × ℚ → Prop} (hp : REPred p) (hq : REPred q)
    (hs : REPred fun a => a ∉ s) (hp1 : ∀ a ∈ s, ∀ r, p (a, r) → (r : ℝ) ≤ f a)
    (hp2 : ∀ a ∈ s, ∀ r : ℚ, (r : ℝ) < f a → p (a, r))
    (hq1 : ∀ a ∈ s, ∀ r, q (a, r) → f a ≤ r) (hq2 : ∀ a ∈ s, ∀ r : ℚ, f a < r → q (a, r)) :
    ComputableRealOn f s := by
  -- the pairs of a lower and an upper bound at distance at most `2 ^ (-k)`
  let P (x : α × ℕ) (r : ℚ × ℚ) : Prop :=
    x.1 ∉ s ∨ (p (x.1, r.1) ∧ q (x.1, r.2)) ∧ r.2 - r.1 ≤ ((2 : ℚ) ^ x.2)⁻¹
  have hP : REPred fun y : (α × ℕ) × ℚ × ℚ => P y.1 y.2 := by
    have h1 : Computable fun y : (α × ℕ) × ℚ × ℚ => y.1.1 := Computable.fst.comp Computable.fst
    refine (hs.preimage h1).or (((hp.preimage
      (h1.pair (Computable.fst.comp Computable.snd))).and
        (hq.preimage (h1.pair (Computable.snd.comp Computable.snd)))).and ?_)
    refine ComputablePred.to_re ?_
    obtain ⟨w, h⟩ := (Primrec.rat_le.comp
      (Primrec.rat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.rat_inv_two_pow.comp (Primrec.snd.comp Primrec.fst)) :
        PrimrecPred fun y : (α × ℕ) × ℚ × ℚ => y.2.2 - y.2.1 ≤ ((2 : ℚ) ^ y.1.2)⁻¹)
    exact ⟨w, h.to_comp⟩
  obtain ⟨g, hg, hgP⟩ := hP.exists_computable_choice fun x => by
    by_cases ha : x.1 ∈ s
    · have hε : (0 : ℝ) < ((2 : ℝ) ^ x.2)⁻¹ / 2 := by positivity
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self (f x.1) hε)
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (lt_add_of_pos_right (f x.1) hε)
      refine ⟨(r, t), .inr ⟨⟨hp2 _ ha r hr2, hq2 _ ha t ht1⟩, ?_⟩⟩
      have h : ((t - r : ℚ) : ℝ) ≤ ((((2 : ℚ) ^ x.2)⁻¹ : ℚ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h
    · exact ⟨0, .inl ha⟩
  refine ⟨fun a k => (g (a, k)).1, (Computable.fst.comp hg).to₂, fun a ha k => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (hgP (a, k)).resolve_left (not_not.2 ha)
  have h4 : (((g (a, k)).2 - (g (a, k)).1 : ℚ) : ℝ) ≤ ((((2 : ℚ) ^ k)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast h3
  push_cast at h4
  have h5 := hp1 a ha _ h1
  have h6 := hq1 a ha _ h2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5)]
  linarith

end ComputableRealOn

/-- A family is computable iff it has computable rational lower and upper bounds with closing
gaps. -/
theorem computableRealOn_iff_exists_bounds {α : Type*} [Primcodable α] {f : α → ℝ}
    {s : Set α} :
    ComputableRealOn f s ↔ ∃ l u : α → ℕ → ℚ, Computable₂ l ∧ Computable₂ u ∧
      (∀ a ∈ s, ∀ n, (l a n : ℝ) ≤ f a) ∧ (∀ a ∈ s, ∀ n, f a ≤ u a n) ∧
        ∀ a k, ∃ n, u a n - l a n ≤ ((2 : ℚ) ^ k)⁻¹ :=
  ⟨ComputableRealOn.exists_bounds, fun ⟨_, _, hl, hu, hlf, hfu, hgap⟩ =>
    ComputableRealOn.of_bounds hl hu hlf hfu hgap⟩

/-- A real number is computable iff the constant family over `Unit` is computable. -/
theorem Real.isComputable_iff_computableRealOn {x : ℝ} :
    IsComputable x ↔ ComputableRealOn (fun _ : Unit => x) univ := by
  constructor
  · rintro ⟨q, hq, hqx⟩
    exact ⟨fun _ n => q n, hq.comp Computable.snd, fun _ _ => hqx⟩
  · rintro ⟨Q, hQ, hQx⟩
    exact ⟨fun n => Q () n, hQ.comp (Computable.const ()) Computable.id,
      hQx () (Set.mem_univ _)⟩

/-- **A real number is computable iff it is computable from below and from above.** -/
theorem Real.isComputable_iff_exists_bounds {x : ℝ} :
    IsComputable x ↔ ∃ l u : ℕ → ℚ, Computable l ∧ Computable u ∧ (∀ n, (l n : ℝ) ≤ x) ∧
      (∀ n, x ≤ u n) ∧ ∀ k, ∃ n, u n - l n ≤ ((2 : ℚ) ^ k)⁻¹ := by
  rw [Real.isComputable_iff_computableRealOn, computableRealOn_iff_exists_bounds]
  constructor
  · rintro ⟨l, u, hl, hu, hlf, hfu, hgap⟩
    exact ⟨fun n => l () n, fun n => u () n,
      hl.comp (Computable.const ()) Computable.id,
      hu.comp (Computable.const ()) Computable.id,
      fun n => hlf () (Set.mem_univ _) n, fun n => hfu () (Set.mem_univ _) n,
      fun k => hgap () k⟩
  · rintro ⟨l, u, hl, hu, hlf, hfu, hgap⟩
    exact ⟨fun _ n => l n, fun _ n => u n, hl.comp Computable.snd, hu.comp Computable.snd,
      fun _ _ n => hlf n, fun _ _ n => hfu n, fun _ k => hgap k⟩
