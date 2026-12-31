/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence

/-!
# Mixing two independent words along a decision tree

Let `ω` and `η` be independent words with the same Bernoulli product law. A reader takes the
coordinates one after the other. Which coordinate comes next may depend on everything that has been
read in both words. Before reading the coordinate `i` the reader decides which one of the two bits
`ω i`, `η i` is put into a new word `ζ`; the other one is put into `ζ'`. Then `ζ` and `ζ'` are
independent, and both have the law of `ω`.

* `exchange s ω η`: the word with the bits of `η` where `s` is `true`, and the bits of `ω`
  elsewhere. So `ζ = exchange s ω η` and `ζ' = exchange s η ω`, where `s` is the word of the
  decisions.
* `IsExchangeRule s`: the decisions `s ω η` are made in this way, by a decision tree that reads both
  words.
* `IsExchangeRule.bernExp_exchange`: **the law of the pair does not change.**
* `IsExchangeRule.bernExp_exchange_mul`, `IsExchangeRule.bernExp_exchange_left`: the two new words
  are independent with the original law.

Source: *Monotone Functions of Independent Bits*, the chapter on networks with several terminals.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-- The word with the bits of `η` where `s` is `true`, and with the bits of `ω` elsewhere. -/
def exchange (s ω η : ι → Bool) (i : ι) : Bool :=
  if s i = true then η i else ω i

/-- Unfolding of `exchange`. -/
theorem exchange_apply (s ω η : ι → Bool) (i : ι) :
    exchange s ω η i = if s i = true then η i else ω i :=
  rfl

/-- To exchange the same bits twice changes nothing. -/
@[simp]
theorem exchange_exchange (s ω η : ι → Bool) :
    exchange s (exchange s ω η) (exchange s η ω) = ω := by
  funext i
  by_cases h : s i = true <;> simp [exchange, h]

variable [DecidableEq ι]

/-- One bit of `exchange`. -/
theorem exchange_update (s ω η : ι → Bool) (i : ι) (c a b : Bool) :
    exchange (Function.update s i c) (Function.update ω i a) (Function.update η i b) =
      Function.update (exchange s ω η) i (if c = true then b else a) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [exchange]
  · simp [exchange, h]

/-- **A rule of exchange.** The word `s ω η` says at which coordinates the bits of `ω` and `η` are
exchanged. The decisions are made one after the other: a leaf makes all of them at once, without
looking at the words; a node makes the decision `c` about one coordinate `i`, then reads the bits
`ω i` and `η i`, and follows one of four rules, according to these bits. These rules do not look at
the coordinate `i` any more. -/
inductive IsExchangeRule : ((ι → Bool) → (ι → Bool) → ι → Bool) → Prop
  /-- A leaf makes all decisions in advance. -/
  | const (s : ι → Bool) : IsExchangeRule fun _ _ => s
  /-- A node decides about the coordinate `i`, reads it, and goes on. -/
  | node {s : (ι → Bool) → (ι → Bool) → ι → Bool}
      {t : Bool → Bool → (ι → Bool) → (ι → Bool) → ι → Bool} (i : ι) (c : Bool)
      (ht : ∀ a b, IsExchangeRule (t a b))
      (hti : ∀ a b ω η a' b', t a b (Function.update ω i a') (Function.update η i b') = t a b ω η)
      (hs : ∀ ω η, s ω η = Function.update (t (ω i) (η i) ω η) i c) : IsExchangeRule s

variable [Fintype ι] (p : ι → ℝ)

omit [DecidableEq ι] in
/-- A pair of words and the pair after a fixed exchange have the same weight. -/
theorem bernWeight_exchange_mul (s ω η : ι → Bool) :
    bernWeight p (exchange s ω η) * bernWeight p (exchange s η ω) =
      bernWeight p ω * bernWeight p η := by
  simp only [bernWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : s i = true
  · simp only [exchange, h, ↓reduceIte]
    exact mul_comm _ _
  · simp only [exchange, h, Bool.false_eq_true, ↓reduceIte]

/-- The mean over two independent words, with one bit of each of them taken out. -/
private theorem bernExp_split₂ (F : (ι → Bool) → (ι → Bool) → ℝ) (i : ι) :
    (bernExp p fun ω => bernExp p (F ω)) =
      p i * (p i * (bernExp p fun ω => bernExp p fun η =>
        F (Function.update ω i true) (Function.update η i true)) +
          (1 - p i) * (bernExp p fun ω => bernExp p fun η =>
            F (Function.update ω i true) (Function.update η i false))) +
        (1 - p i) * (p i * (bernExp p fun ω => bernExp p fun η =>
          F (Function.update ω i false) (Function.update η i true)) +
            (1 - p i) * (bernExp p fun ω => bernExp p fun η =>
              F (Function.update ω i false) (Function.update η i false))) := by
  rw [bernExp_split p _ i]
  simp only [bernExp_split p (F _) i, bernExp_add, bernExp_const_mul]

variable {p}

/-- **Mixing two words.** Let `ω` and `η` be independent with the law of the biases `p`, and let the
decisions `s ω η` be made by a rule of exchange. Then the pair of the words `exchange s ω η` and
`exchange s η ω` has the law of the pair `(ω, η)`. -/
theorem IsExchangeRule.bernExp_exchange {s : (ι → Bool) → (ι → Bool) → ι → Bool}
    (hs : IsExchangeRule s) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => F (exchange (s ω η) ω η) (exchange (s ω η) η ω)) =
      bernExp p fun ω => bernExp p (F ω) := by
  induction hs generalizing F with
  | const s =>
    -- a fixed exchange is a bijection of the pairs that keeps the weight
    have hsum : ∀ H : (ι → Bool) → (ι → Bool) → ℝ, (bernExp p fun ω => bernExp p (H ω)) =
        ∑ x : (ι → Bool) × (ι → Bool), bernWeight p x.1 * bernWeight p x.2 * H x.1 x.2 := by
      intro H
      rw [Fintype.sum_prod_type]
      simp only [bernExp, mul_sum, mul_assoc]
    rw [hsum F, hsum fun ω η => F (exchange s ω η) (exchange s η ω)]
    let Φ : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun x =>
      (exchange s x.1 x.2, exchange s x.2 x.1)
    have hΦ : Function.Involutive Φ := fun x => by simp [Φ]
    exact Fintype.sum_equiv hΦ.toPerm _ _ fun x => by
      change _ = bernWeight p (exchange s x.1 x.2) * bernWeight p (exchange s x.2 x.1) * _
      rw [bernWeight_exchange_mul]
      rfl
  | @node s t i c _ hti hs ih =>
    -- fix the two bits at `i`, and use the rule that follows
    have key : ∀ a b, (bernExp p fun ω => bernExp p fun η =>
        F (exchange (s (Function.update ω i a) (Function.update η i b)) (Function.update ω i a)
            (Function.update η i b))
          (exchange (s (Function.update ω i a) (Function.update η i b)) (Function.update η i b)
            (Function.update ω i a))) =
        bernExp p fun ω => bernExp p fun η =>
          F (Function.update ω i (if c = true then b else a))
            (Function.update η i (if c = true then a else b)) := by
      intro a b
      refine Eq.trans ?_ (ih a b fun z z' => F (Function.update z i (if c = true then b else a))
        (Function.update z' i (if c = true then a else b)))
      refine bernExp_congr p fun ω => bernExp_congr p fun η => ?_
      rw [hs, Function.update_self, Function.update_self, hti, exchange_update, exchange_update]
    rw [bernExp_split₂ p (fun ω η => F (exchange (s ω η) ω η) (exchange (s ω η) η ω)) i,
      bernExp_split₂ p F i, key, key, key, key]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      ring

/-- **The two mixtures are independent**, and both have the law of `ω`. -/
theorem IsExchangeRule.bernExp_exchange_mul {s : (ι → Bool) → (ι → Bool) → ι → Bool}
    (hs : IsExchangeRule s) (f g : (ι → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η =>
      f (exchange (s ω η) ω η) * g (exchange (s ω η) η ω)) = bernExp p f * bernExp p g := by
  rw [hs.bernExp_exchange fun ω η => f ω * g η]
  simp only [bernExp_const_mul]
  rw [mul_comm, ← bernExp_const_mul]
  exact bernExp_congr p fun ω => mul_comm _ _

/-- The first mixture has the law of `ω`. -/
theorem IsExchangeRule.bernExp_exchange_left {s : (ι → Bool) → (ι → Bool) → ι → Bool}
    (hs : IsExchangeRule s) (f : (ι → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => f (exchange (s ω η) ω η)) = bernExp p f := by
  simpa [bernExp_const] using hs.bernExp_exchange_mul (p := p) f fun _ => 1

/-- **The law of the pair, for words.** The mixtures are `z` and `z'` with the product of the
probabilities of `z` and of `z'`. -/
theorem IsExchangeRule.bernExp_exchange_eq {s : (ι → Bool) → (ι → Bool) → ι → Bool}
    (hs : IsExchangeRule s) (z z' : ι → Bool) :
    (bernExp p fun ω => bernExp p fun η =>
      (if exchange (s ω η) ω η = z then 1 else 0) * if exchange (s ω η) η ω = z' then 1 else 0) =
        bernWeight p z * bernWeight p z' := by
  rw [hs.bernExp_exchange_mul (fun x => if x = z then 1 else 0) fun x => if x = z' then 1 else 0,
    bernExp_ite_eq, bernExp_ite_eq]

end BernoulliCube
