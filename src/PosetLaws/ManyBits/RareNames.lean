/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenBits
public import PosetLaws.ManyBits.ComparisonTable
public import PosetLaws.ManyBits.NameReport
public import PosetLaws.Tools.Combinatorics.FinThree

/-!
# The report of rare names

Consider the experiment with `n` names (`nameReport`), when all bits have the same small bias `p`.
The number of present names of all types is at least `m` with probability at most
`(3 n choose m) p ^ m` (`BernoulliCube.bernProb_le_card_le`). So up to an error of higher order in
`p` a report has the smallest number of names that can produce it.

* `three_le_card_of_shows`: a report with two different signs between two types needs at least three
  names.
* `exists_names_of_shows`: a report with the signs of a pattern `s` between all types comes from one
  name of every type, with the pattern `s`, or from at least four names. So its probability is at
  most `n ^ 3 π p ^ 3 + (3 n choose 4) p ^ 4`, where `π` is the probability of the pattern in the
  standard table of size `n` (`bernProb_shows_le`).
* `exists_names_of_shows_leap`: let type `i` leap from the pattern `s` to the pattern `s'`. A report
  with all signs of `s` and of `s'` comes from two names of type `i` and one name of either other
  type, which show the leap, or from at least five names. So its probability is at most
  `n ^ 4 ρ p ^ 4 + (3 n choose 5) p ^ 5`, where `ρ` is the probability of the leap in the standard
  table (`bernProb_shows_leap_le`).

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

namespace PosetLaws.ManyBits

open Finset Function BernoulliCube

/-! ### The names behind a report -/

variable {n : ℕ} {x : Fin 3 × Fin n → Bool}

/-- Two different signs between two types need at least three names. -/
theorem three_le_card_of_shows {i j : Fin 3} {σ σ' : Ordering} (hσ : σ ≠ σ')
    (h : Shows (nameReport x) i j σ) (h' : Shows (nameReport x) i j σ') :
    3 ≤ #{e | x e = true} := by
  obtain ⟨a, b, ha, hb, rfl, hab⟩ := shows_nameReport.1 h
  obtain ⟨a', b', ha', hb', rfl, hab'⟩ := shows_nameReport.1 h'
  have hij : i ≠ j := fun hij => hσ (by rw [hab hij, hab' hij, cmp_self_eq_eq, cmp_self_eq_eq])
  by_contra! hlt
  -- otherwise the two names of the first sign are all names
  have hS : ({(i, a), (j, b)} : Finset (Fin 3 × Fin n)) = ({e | x e = true} : Finset _) :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb])
      (by rw [card_pair (by simp [hij])]; omega)
  have h₁ : (i, a') ∈ ({(i, a), (j, b)} : Finset (Fin 3 × Fin n)) := by simp [hS, ha']
  have h₂ : (j, b') ∈ ({(i, a), (j, b)} : Finset (Fin 3 × Fin n)) := by simp [hS, hb']
  simp only [mem_insert, mem_singleton, Prod.mk.injEq, hij, hij.symm, true_and, false_and,
    or_false, false_or] at h₁ h₂
  exact hσ (by rw [h₁, h₂])

/-- One name of every type: the set of the bits. -/
def nameSet (a : Fin 3 → Fin n) : Finset (Fin 3 × Fin n) := univ.image fun l => (l, a l)

/-- One name of every type makes three names. -/
theorem card_nameSet (a : Fin 3 → Fin n) : #(nameSet a) = 3 := by
  rw [nameSet, card_image_of_injective _ fun l l' h => (Prod.ext_iff.1 h).1, card_univ,
    Fintype.card_fin]

/-- Membership in the set of the bits of one name of every type. -/
theorem mem_nameSet {a : Fin 3 → Fin n} {e : Fin 3 × Fin n} : e ∈ nameSet a ↔ a e.1 = e.2 := by
  simp only [nameSet, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨l, rfl⟩; rfl, fun h => ⟨e.1, by rw [h]⟩⟩

/-- The number of present names, sorted by type. -/
private theorem card_eq_add_add {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin 3 × Fin n → Bool) : #{e | x e = true} =
      #{a | x (i, a) = true} + #{a | x (j, a) = true} + #{a | x (k, a) = true} := by
  rw [← Fin.sum_univ_three_of_ne hij hik hjk fun l => #{a | x (l, a) = true}]
  simp only [card_filter, Fintype.sum_prod_type]

/-- The sign of a larger name is not lower. -/
private theorem not_rises_cmp {u v c : Fin n} (huv : u < v) : ¬Rises (cmp v c) (cmp u c) := by
  rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact h' ((cmp_eq_lt_iff _ _).2 (huv.trans ((cmp_eq_lt_iff _ _).1 h)))
  · exact h ((cmp_eq_gt_iff _ _).2 (((cmp_eq_gt_iff _ _).1 h').trans huv))

variable [NeZero n]

/-- **A pattern in a report** comes from one name of every type or from at least four names. -/
theorem exists_names_of_shows {s : Pattern}
    (h : ∀ i j, Shows (nameReport x) i j (s i j)) (hx : #{e | x e = true} < 4) :
    ∃ a : Fin 3 → Fin n, (standardTable n).pattern a = s ∧ ∀ e ∈ nameSet a, x e = true := by
  have hp (l : Fin 3) : ∃ a, x (l, a) = true := by
    obtain ⟨a, -, ha, -⟩ := shows_nameReport.1 (h l l)
    exact ⟨a, ha⟩
  choose a ha using hp
  have hsub : nameSet a ⊆ ({e | x e = true} : Finset _) := fun e he => by
    rw [mem_filter, ← ha e.1, mem_nameSet.1 he]
    exact ⟨mem_univ _, rfl⟩
  have hS := eq_of_subset_of_card_le hsub (by rw [card_nameSet]; omega)
  have huniq {l : Fin 3} {b : Fin n} (hb : x (l, b) = true) : a l = b :=
    mem_nameSet.1 (hS ▸ mem_filter.2 ⟨mem_univ _, hb⟩ : (l, b) ∈ nameSet a)
  refine ⟨a, funext fun i => funext fun j => ?_, fun e he => (mem_filter.1 (hsub he)).2⟩
  obtain ⟨b, c, hb, hc, hs, -⟩ := shows_nameReport.1 (h i j)
  rw [← hs, ← huniq hb, ← huniq hc]
  rfl

/-- **A leap in a report.** Let type `i` leap from the pattern `s` to the pattern `s'`. A report
with all signs of `s` and of `s'` comes from two names of type `i` and one name of either other
type, which show the leap, or from at least five names. -/
theorem exists_names_of_shows_leap {i : Fin 3} {s s' : Pattern} (hleap : IsLeap i s s')
    (hs : ∀ j l, s l j = (s j l).swap) (hs' : ∀ j l, s' l j = (s' j l).swap)
    (h : ∀ j l, Shows (nameReport x) j l (s j l)) (h' : ∀ j l, Shows (nameReport x) j l (s' j l))
    (hx : #{e | x e = true} < 5) :
    ∃ (a : Fin 3 → Fin n) (b : Fin n), (standardTable n).pattern a = s ∧
      (standardTable n).pattern (update a i b) = s' ∧
        ∀ e ∈ insert (i, b) (nameSet a), x e = true := by
  obtain ⟨j, k, hij, hik, hjk⟩ := Fin.exists_ne_ne_ne i
  have hp (l : Fin 3) : ∃ a, x (l, a) = true := by
    obtain ⟨a, -, ha, -⟩ := shows_nameReport.1 (h l l)
    exact ⟨a, ha⟩
  have hpos (l : Fin 3) : 0 < #{a | x (l, a) = true} := by
    obtain ⟨a, ha⟩ := hp l
    exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩⟩
  -- with only one name of type `i` there are two names of every other type
  have htwo (hi : #{a | x (i, a) = true} ≤ 1) {l : Fin 3} (hl : l ≠ i) :
      1 < #{a | x (l, a) = true} := by
    obtain ⟨a, b, ha, hb, hab, -⟩ := shows_nameReport.1 (h i l)
    obtain ⟨a', b', ha', hb', hab', -⟩ := shows_nameReport.1 (h' i l)
    refine one_lt_card.2 ⟨b, by simp [hb], b', by simp [hb'], ?_⟩
    rintro rfl
    obtain rfl := card_le_one.1 hi a (by simp [ha]) a' (by simp [ha'])
    have := hleap l hl
    rw [← hab, ← hab'] at this
    exact not_rises_self _ this
  have hcard := card_eq_add_add hij hik hjk x
  have hi : 1 < #{a | x (i, a) = true} := by
    by_contra! hi
    have := htwo hi hij.symm
    have := htwo hi hik.symm
    have := hpos i
    omega
  have hj := hpos j
  have hk := hpos k
  -- the two names of type `i`
  obtain ⟨u, v, huv, hiuv⟩ : ∃ u v, u < v ∧ ∀ b, x (i, b) = true → b = u ∨ b = v := by
    obtain ⟨u, v, huv, hiuv⟩ := card_eq_two.1 (by omega : #{a | x (i, a) = true} = 2)
    have hb (b) (hb : x (i, b) = true) : b = u ∨ b = v := by
      have : b ∈ ({a | x (i, a) = true} : Finset (Fin n)) := by simp [hb]
      simpa [hiuv] using this
    rcases lt_or_gt_of_ne huv with h | h
    exacts [⟨u, v, h, hb⟩, ⟨v, u, h, fun b h => (hb b h).symm⟩]
  -- the single names of the other types
  choose a ha using hp
  have huniq {l : Fin 3} (hl : l ≠ i) {b : Fin n} (hb : x (l, b) = true) : b = a l := by
    refine card_le_one.1 (?_ : #{a | x (l, a) = true} ≤ 1) b (by simp [hb]) _ (by simp [ha l])
    obtain rfl | rfl : l = j ∨ l = k := by omega
    all_goals omega
  -- the smaller name of type `i` shows the lower signs
  have hsign {l : Fin 3} (hl : l ≠ i) : (x (i, u) = true ∧ cmp u (a l) = s i l) ∧
      x (i, v) = true ∧ cmp v (a l) = s' i l := by
    obtain ⟨b, c, hb, hc, hbc, -⟩ := shows_nameReport.1 (h i l)
    obtain ⟨b', c', hb', hc', hbc', -⟩ := shows_nameReport.1 (h' i l)
    obtain rfl := huniq hl hc
    obtain rfl := huniq hl hc'
    have hr := hleap l hl
    rw [← hbc, ← hbc'] at hr
    rcases hiuv b hb with rfl | rfl <;> rcases hiuv b' hb' with rfl | rfl
    exacts [absurd hr (not_rises_self _), ⟨⟨hb, hbc⟩, hb', hbc'⟩, absurd hr (not_rises_cmp huv),
      absurd hr (not_rises_self _)]
  have hpat {w : Fin n} {s : Pattern} (hs : ∀ j l, s l j = (s j l).swap)
      (h : ∀ j l, Shows (nameReport x) j l (s j l)) (hw : ∀ l ≠ i, cmp w (a l) = s i l) :
      (standardTable n).pattern (update a i w) = s := by
    funext l m
    change cmp (update a i w l) (update a i w m) = s l m
    by_cases hl : l = i <;> by_cases hm : m = i
    · obtain ⟨b, c, -, -, hbc, hc⟩ := shows_nameReport.1 (h l m)
      rw [← hbc, hc (hl.trans hm.symm), hl, hm, cmp_self_eq_eq, cmp_self_eq_eq]
    · rw [hl, update_self, update_of_ne hm, hw m hm]
    · rw [hm, update_self, update_of_ne hl, ← cmp_swap, hw l hl, ← hs]
    · obtain ⟨b, c, hb, hc, hbc, -⟩ := shows_nameReport.1 (h l m)
      rw [update_of_ne hl, update_of_ne hm, ← hbc, huniq hl hb, huniq hm hc]
  refine ⟨update a i u, v, hpat hs h fun l hl => (hsign hl).1.2, ?_, fun e he => ?_⟩
  · rw [update_idem]
    exact hpat hs' h' fun l hl => (hsign hl).2.2
  · obtain ⟨l, b⟩ := e
    rcases mem_insert.1 he with he | he
    · rw [he]
      exact (hsign hij.symm).2.1
    · obtain rfl : update a i u l = b := mem_nameSet.1 he
      rcases eq_or_ne l i with rfl | hl
      · rw [update_self]
        exact (hsign hij.symm).1.1
      · rw [update_of_ne hl]
        exact ha l

/-! ### The probabilities of the reports -/

/-- **The probability of a pattern in a report.** -/
theorem bernProb_shows_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (s : Pattern) :
    bernProb (fun _ : Fin 3 × Fin n => p) {x | ∀ i j, Shows (nameReport x) i j (s i j)} ≤
      n ^ 3 * (standardTable n).patternProb s * p ^ 3 + (3 * n).choose 4 * p ^ 4 := by
  have hc : #{a : Fin 3 → Fin n | (standardTable n).pattern a = s} =
      n ^ 3 * (standardTable n).patternProb s := by
    have hn : (n : ℝ) ≠ 0 := NeZero.ne _
    simp only [ComparisonTable.patternProb, ComparisonTable.prob, standardTable, prod_const,
      card_univ, Fintype.card_fin, ← sum_filter, sum_const, nsmul_eq_mul]
    field_simp
    rfl
  have h₁ := bernProb_exists_forall_le (ι := Fin 3 × Fin n) hp
    ({a | (standardTable n).pattern a = s} : Finset (Fin 3 → Fin n)) nameSet
    fun a _ => card_nameSet a
  have h₂ := bernProb_le_card_le (ι := Fin 3 × Fin n) hp 4
  rw [hc] at h₁
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₂
  refine le_trans (bernProb_mono (fun _ => hp) fun x hx => ?_)
    ((bernProb_union_le (fun _ => hp) _ _).trans (add_le_add h₁ h₂))
  by_cases h4 : 4 ≤ #{e | x e = true}
  · exact .inr h4
  · obtain ⟨a, ha, hx⟩ := exists_names_of_shows hx (not_le.1 h4)
    exact .inl ⟨a, by simp [ha], hx⟩

/-- **The probability of a leap in a report.** -/
theorem bernProb_shows_leap_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {i : Fin 3} {s s' : Pattern}
    (hleap : IsLeap i s s') (hs : ∀ j l, s l j = (s j l).swap)
    (hs' : ∀ j l, s' l j = (s' j l).swap) :
    bernProb (fun _ : Fin 3 × Fin n => p) {x | (∀ j l, Shows (nameReport x) j l (s j l)) ∧
        ∀ j l, Shows (nameReport x) j l (s' j l)} ≤
      n ^ 4 * (standardTable n).twoChoiceProb i s s' * p ^ 4 + (3 * n).choose 5 * p ^ 5 := by
  let S : Finset ((Fin 3 → Fin n) × Fin n) := {z | (standardTable n).pattern z.1 = s ∧
    (standardTable n).pattern (update z.1 i z.2) = s'}
  have hc : #S = n ^ 4 * (standardTable n).twoChoiceProb i s s' := by
    have hn : (n : ℝ) ≠ 0 := NeZero.ne _
    rw [ComparisonTable.twoChoiceProb, ← Fintype.sum_prod_type' fun a b =>
      if (standardTable n).pattern a = s ∧ (standardTable n).pattern (update a i b) = s' then
        (standardTable n).prob a * (standardTable n).weight i b else 0]
    simp only [ComparisonTable.prob, standardTable, prod_const, card_univ, Fintype.card_fin,
      ← sum_filter, sum_const, nsmul_eq_mul]
    field_simp
    rfl
  have h₁ := bernProb_exists_forall_le (ι := Fin 3 × Fin n) hp S
    (fun z => insert (i, z.2) (nameSet z.1)) (c := 4) fun z hz => by
      rw [card_insert_of_notMem, card_nameSet]
      intro hi
      -- the two names of type `i` are different
      obtain ⟨h, h'⟩ := (mem_filter.1 hz).2
      rw [← (mem_nameSet.1 hi : z.1 i = z.2), update_eq_self, h] at h'
      exact hleap.ne h'
  have h₂ := bernProb_le_card_le (ι := Fin 3 × Fin n) hp 5
  rw [hc] at h₁
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₂
  refine le_trans (bernProb_mono (fun _ => hp) fun x hx => ?_)
    ((bernProb_union_le (fun _ => hp) _ _).trans (add_le_add h₁ h₂))
  by_cases h5 : 5 ≤ #{e | x e = true}
  · exact .inr h5
  · obtain ⟨a, b, ha, hb, hx⟩ := exists_names_of_shows_leap hleap hs hs' hx.1 hx.2 (not_le.1 h5)
    exact .inl ⟨(a, b), by simp [S, ha, hb], hx⟩

end PosetLaws.ManyBits
