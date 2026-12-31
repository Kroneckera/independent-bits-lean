/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Dichotomy
public import PosetLaws.Laws.OrderedMixtures
public import PosetLaws.Mk.Association

/-!
# Ordered mixtures on the star

On the star `Mₖ` the principle of `Laws/OrderedMixtures` (a property that holds for the point masses
and survives ordered mixtures holds for all image laws) proves exactly the consequences of
Gladkov's inequality: the laws with `H ≥ 0` form the least set of laws that contains the point
masses and all ordered mixtures of its members (`isLeast_setOf_H_nonneg`). The proof builds every
law with `H ≥ 0` from laws with at most two colors: two masses move upward at the same time, one
from the bottom to a color and one from another color to the top, in a proportion that keeps
`H = 0`.

On the way: a law with `H ≥ 0` is associated (`isAssociated_of_H_nonneg`), and with at most two
colors it is the law of an increasing map of independent bits
(`mem_finiteImageLaws_of_card_le_two`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

variable {k : ℕ}

/-- The laws on the star with `H ≥ 0` contain the point masses and all ordered mixtures. -/
theorem isMixtureClosed_setOf_H_nonneg (k : ℕ) :
    IsMixtureClosed {ν : Mk k → ℝ | ν ∈ simplex (Mk k) ∧ 0 ≤ Mk.H ν} := by
  refine ⟨fun v => ⟨⟨fun w => ?_, ?_⟩, ?_⟩, fun ν hν ν' hν' ⟨μ, h0, h1, hf, hs⟩ p hp =>
    ⟨⟨fun v => ?_, ?_⟩, ?_⟩⟩
  · rw [Pi.single_apply]
    split_ifs <;> norm_num
  · exact Fintype.sum_pi_single' v 1
  · have h : (Pi.single v 1 : Mk k → ℝ) = fun w => if v = w then 1 else 0 := funext fun w => by
      rw [Pi.single_apply]
      simp only [eq_comm]
    rw [h, Mk.H_ite_eq]
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hp.2) (hν.1.1 v)) (mul_nonneg hp.1 (hν'.1.1 v))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hν.1.2, hν'.1.2]
    ring
  · have h := Mk.H_mixture_eq_add_moveGain h1 p
    rw [hf, hs] at h
    rw [h]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hp.2) hν.2) (mul_nonneg hp.1 hν'.2))
      (mul_nonneg (mul_nonneg hp.1 (sub_nonneg.2 hp.2)) (Mk.moveGain_nonneg h0))

/-- A law on the star with `H ≥ 0` is associated: Gladkov's inequality is stronger than all
inequalities of Harris. -/
theorem isAssociated_of_H_nonneg {ν : Mk k → ℝ} (hν : ν ∈ simplex (Mk k)) (hH : 0 ≤ Mk.H ν) :
    IsAssociated ν := by
  rw [Mk.isAssociated_iff_cuts hν]
  intro S
  have h1 := Mk.two_mul_e_two ν
  have h2 := sq_sum_eq_add_two_mul_sum_powersetCard S fun i => ν (.atom i)
  have h3 := sq_sum_eq_add_two_mul_sum_powersetCard Sᶜ fun i => ν (.atom i)
  have h4 := sum_add_sum_compl S fun i => ν (.atom i)
  have h5 := sum_add_sum_compl S fun i => ν (.atom i) ^ 2
  have h6 : ∀ T : Finset (Fin k), 0 ≤ ∑ t ∈ T.powersetCard 2, ∏ i ∈ t, ν (.atom i) := fun T =>
    sum_nonneg fun t _ => prod_nonneg fun i _ => hν.1 _
  rw [Mk.H] at hH
  rw [← h4, ← h5] at h1
  linarith [h6 S, h6 Sᶜ]

/-- A law on the star with `H ≥ 0` and at most two colors of positive mass is the law of an
increasing map of independent bits. -/
theorem mem_finiteImageLaws_of_card_le_two {ν : Mk k → ℝ} (hν : ν ∈ simplex (Mk k))
    (hH : 0 ≤ Mk.H ν) (hc : #{i | ν (.atom i) ≠ 0} ≤ 2) : ν ∈ finiteImageLaws (Mk k) := by
  classical
  refine finiteImageLawsDim_subset _ (mem_finiteImageLawsDim_of_hasTwoRows_support hν
    (isAssociated_of_H_nonneg hν hH) ?_)
  -- one of the two colors belongs to the upper row
  obtain ⟨a, b, hb, hab⟩ : ∃ a b : Mk k, (b = .top ∨ ∃ j, b = .atom j) ∧
      ∀ i, ν (.atom i) ≠ 0 → Mk.atom i = a ∨ Mk.atom i = b := by
    set T : Finset (Fin k) := {i | ν (.atom i) ≠ 0} with hT
    have hmem : ∀ i, ν (.atom i) ≠ 0 → i ∈ T := fun i hi => by simpa [hT] using hi
    rcases Nat.lt_or_ge #T 2 with h | h
    · rcases T.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
      · exact ⟨.top, .top, Or.inl rfl, fun i hi => absurd (h0 ▸ hmem i hi) (notMem_empty i)⟩
      · exact ⟨.top, .atom i, Or.inr ⟨i, rfl⟩, fun j hj => Or.inr (congrArg _
          (card_le_one.1 (Nat.le_of_lt_succ h) j (hmem j hj) i hi))⟩
    · obtain ⟨i, j, -, hij⟩ := card_eq_two.1 (le_antisymm hc h)
      exact ⟨.atom i, .atom j, Or.inr ⟨j, rfl⟩, fun l hl => by simpa [hij] using hmem l hl⟩
  have hbtop : ∀ v : Mk k, b ≤ v → v = .top ∨ v = b := fun v hv => by
    rcases hb with rfl | ⟨j, rfl⟩
    · exact Or.inl ((Mk.top_le_iff' v).1 hv)
    · exact ((Mk.atom_le_iff j v).1 hv).symm
  have hlow : ∀ v : {v // v ∈ univ.filter (ν · ≠ 0)}, ¬(v.1 = .top ∨ v.1 = b) →
      v.1 = .bot ∨ v.1 = a := fun ⟨v, hv⟩ h => by
    rcases v with _ | i | _
    · exact Or.inl rfl
    · exact Or.inr ((hab i (mem_filter.1 hv).2).resolve_right fun h' => h (Or.inr h'))
    · exact absurd (Or.inl rfl) h
  have hbot : ∀ v : Mk k, .bot ≤ v := fun v => Or.inl rfl
  have htop : ∀ v : Mk k, v ≤ .top := fun v => Or.inr (Or.inl rfl)
  refine ⟨{v | v.1 = .top ∨ v.1 = b}, fun v w hvw hv => ?_, fun v hv w hw _ => ?_,
    fun v hv w hw _ => ?_⟩
  · rcases hv with hv | hv
    · exact Or.inl ((Mk.top_le_iff' w.1).1 (hv ▸ hvw))
    · exact hbtop w.1 (hv ▸ hvw)
  · rcases hv with hv | hv
    · exact Or.inr (show w.1 ≤ v.1 from hv ▸ htop _)
    · rcases hw with hw | hw
      · exact Or.inl (show v.1 ≤ w.1 from hw ▸ htop _)
      · exact Or.inl (hv.trans hw.symm).le
  · rcases hlow v hv with hv | hv
    · exact Or.inl (show v.1 ≤ w.1 from hv ▸ hbot _)
    · rcases hlow w hw with hw | hw
      · exact Or.inr (show w.1 ≤ v.1 from hw ▸ hbot _)
      · exact Or.inl (hv.trans hw.symm).le

/-! ### The motion with `H = 0` -/

/-- Move the mass `y` from the bottom to the color `i` and the mass `z` from the color `j` to
the top. -/
def move (ν : Mk k → ℝ) (i j : Fin k) (y z : ℝ) : Mk k → ℝ
  | .bot => ν .bot - y
  | .atom l => ν (.atom l) + (if l = i then y else 0) - if l = j then z else 0
  | .top => ν .top + z

/-- A move keeps the total mass. -/
theorem sum_move (ν : Mk k → ℝ) (i j : Fin k) (y z : ℝ) :
    ∑ v, move ν i j y z v = ∑ v, ν v := by
  rw [Mk.sum_univ_mk, Mk.sum_univ_mk]
  simp only [move, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The slack after a move. Write `ℓ` for the mass of all points that the second motion does not
touch, and `u` for the mass of those that the first one does not touch. Then the slack changes by
`ℓ z - u y`. -/
theorem H_move {ν : Mk k → ℝ} (h1 : ∑ v, ν v = 1) {i j : Fin k} (hij : i ≠ j) (y z : ℝ) :
    Mk.H (move ν i j y z) = Mk.H ν + (1 - ν .top - ν (.atom j)) * z -
      (1 - ν .bot - ν (.atom i)) * y := by
  rw [Mk.sum_univ_mk] at h1
  have e0 := Mk.two_mul_e_two ν
  have e1 := Mk.two_mul_e_two (move ν i j y z)
  have e2 : ∑ l, move ν i j y z (.atom l) = ∑ l, ν (.atom l) + y - z := by
    simp only [move, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have e3 : ∑ l, move ν i j y z (.atom l) ^ 2 = ∑ l, ν (.atom l) ^ 2 +
      (2 * ν (.atom i) * y + y ^ 2) - (2 * ν (.atom j) * z - z ^ 2) := by
    have h : ∀ l, move ν i j y z (.atom l) ^ 2 = ν (.atom l) ^ 2 +
        (if l = i then 2 * ν (.atom i) * y + y ^ 2 else 0) -
          if l = j then 2 * ν (.atom j) * z - z ^ 2 else 0 := fun l => by
      simp only [move]
      by_cases hi : l = i
      · subst hi
        simp only [hij, ite_true, ite_false]
        ring
      · by_cases hj : l = j
        · subst hj
          simp only [hi, ite_true, ite_false]
          ring
        · simp only [hi, hj, ite_false]
          ring
    simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hb : (move ν i j y z) .bot = ν .bot - y := rfl
  have ht : (move ν i j y z) .top = ν .top + z := rfl
  rw [Mk.H, Mk.H, hb, ht]
  rw [e2, e3] at e1
  have hs : ∑ l, ν (.atom l) = 1 - ν .bot - ν .top := by linarith
  rw [hs] at e0 e1
  linear_combination (-1 / 2) * e1 + 1 / 2 * e0

/-- Moving more mass gives a higher law. -/
theorem stochLE_move {ν : Mk k → ℝ} {i j : Fin k} (hij : i ≠ j) {y y' z z' : ℝ} (hy : y ≤ y')
    (hz : z ≤ z') (h : ∀ v, 0 ≤ move ν i j y z v) (h' : ∀ v, 0 ≤ move ν i j y' z' v) :
    StochLE (move ν i j y z) (move ν i j y' z') := by
  -- the mass that does not move
  let ρ : Mk k → ℝ
    | .bot => ν .bot - y'
    | .atom l => ν (.atom l) + (if l = i then y else 0) - if l = j then z' else 0
    | .top => ν .top + z
  have hρ : ∀ v, 0 ≤ ρ v := by
    rintro (_ | l | _)
    · exact h' .bot
    · have h1 := h (.atom l)
      have h2 := h' (.atom l)
      simp only [move] at h1 h2
      simp only [ρ]
      by_cases hi : l = i
      · subst hi
        simpa only [hij, ite_true, ite_false] using h1
      · simpa only [hi, ite_false] using h2
    · exact h .top
  have key := ((StochLE.refl hρ).add (stochLE_single (x := (.bot : Mk k)) (y := .atom i)
    (Or.inl rfl) (sub_nonneg.2 hy))).add (stochLE_single (x := (.atom j : Mk k)) (y := .top)
    (Or.inr (Or.inl rfl)) (sub_nonneg.2 hz))
  convert key using 1 <;> funext v <;> rcases v with _ | l | _ <;>
    simp only [move, ρ, Pi.single_apply, reduceCtorEq, ite_true, ite_false, Mk.atom.injEq] <;>
    (try split_ifs) <;> ring

/-- **What two laws can prove, the case of slack zero**: a mixture-closed set contains every law on
the star with `H = 0`. Induction on the number of colors: such a law with three colors lies between
two laws with `H = 0` and fewer colors, one below the other. -/
theorem IsMixtureClosed.mem_of_H_eq_zero {C : Set (Mk k → ℝ)} (hC : IsMixtureClosed C) :
    ∀ (n : ℕ) (ν : Mk k → ℝ), ν ∈ simplex (Mk k) → Mk.H ν = 0 → #{i | ν (.atom i) ≠ 0} ≤ n →
      ν ∈ C := by
  classical
  intro n
  induction n with
  | zero =>
    exact fun ν hν hH hc => hC.finiteImageLaws_subset
      (mem_finiteImageLaws_of_card_le_two hν hH.ge (hc.trans (Nat.zero_le _)))
  | succ n ih =>
    intro ν hν hH hc
    rcases Nat.lt_or_ge 2 #{i | ν (.atom i) ≠ 0} with h3 | h3
    swap
    · exact hC.finiteImageLaws_subset (mem_finiteImageLaws_of_card_le_two hν hH.ge h3)
    obtain ⟨i, hi, j, hj, _, -, hij, -, -⟩ := two_lt_card.1 h3
    have hnn := hν.1
    have hi0 := (hnn (.atom i)).lt_of_ne' (mem_filter.1 hi).2
    have hj0 := (hnn (.atom j)).lt_of_ne' (mem_filter.1 hj).2
    -- the masses that the two motions do not touch
    have hsum := hν.2
    rw [Mk.sum_univ_mk, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)] at hsum
    have hrest : 0 ≤ ∑ l ∈ (univ.erase i).erase j, ν (.atom l) := sum_nonneg fun l _ => hnn _
    set ℓ := 1 - ν .top - ν (.atom j) with hℓ
    set u := 1 - ν .bot - ν (.atom i) with hu
    have hℓ0 : 0 < ℓ := by linarith [hnn .bot]
    have hu0 : 0 < u := by linarith [hnn .top]
    let N : ℝ → Mk k → ℝ := fun s => move ν i j (s * ℓ) (s * u)
    have hNH : ∀ s, Mk.H (N s) = 0 := fun s => by
      simp only [N]
      rw [H_move hν.2 hij, hH]
      ring
    -- a vector on the line whose colors are nonnegative is a law as soon as one pole is positive
    have hpole : ∀ s, (∀ l, 0 ≤ N s (.atom l)) → 0 ≤ N s .bot * N s .top := fun s hs => by
      have h1 := hNH s
      rw [Mk.H, sub_eq_zero] at h1
      rw [h1]
      exact sum_nonneg fun T _ => prod_nonneg fun l _ => hs l
    have hNl : ∀ s l, N s (.atom l) =
        ν (.atom l) + (if l = i then s * ℓ else 0) - if l = j then s * u else 0 := fun _ _ => rfl
    -- the color `i` is empty at `a`, the color `j` at `b`
    set a := -(ν (.atom i) / ℓ) with ha
    set b := ν (.atom j) / u with hb
    have haℓ : a * ℓ = -ν (.atom i) := by rw [ha, neg_mul, div_mul_cancel₀ _ hℓ0.ne']
    have hbu : b * u = ν (.atom j) := div_mul_cancel₀ _ hu0.ne'
    have ha0 : a < 0 := neg_lt_zero.2 (div_pos hi0 hℓ0)
    have hb0 : 0 < b := div_pos hj0 hu0
    have hNa : ∀ l, 0 ≤ N a (.atom l) := fun l => by
      rw [hNl, haℓ]
      by_cases hli : l = i
      · subst hli
        simp [hij]
      · simp only [hli, ite_false, add_zero]
        split_ifs
        · linarith [hnn (.atom l), mul_neg_of_neg_of_pos ha0 hu0]
        · linarith [hnn (.atom l)]
    have hNb : ∀ l, 0 ≤ N b (.atom l) := fun l => by
      rw [hNl, hbu]
      by_cases hlj : l = j
      · subst hlj
        simp [hij.symm]
      · simp only [hlj, ite_false, sub_zero]
        split_ifs
        · linarith [hnn (.atom l), mul_pos hb0 hℓ0]
        · linarith [hnn (.atom l)]
    have hNas : N a ∈ simplex (Mk k) := by
      have h1 : 0 < N a .bot := by
        change 0 < ν .bot - a * ℓ
        rw [haℓ]
        linarith [hnn .bot]
      have h2 := nonneg_of_mul_nonneg_right (hpole a hNa) h1
      refine ⟨?_, (sum_move ν i j _ _).trans hν.2⟩
      rintro (_ | l | _)
      exacts [h1.le, hNa l, h2]
    have hNbs : N b ∈ simplex (Mk k) := by
      have h1 : 0 < N b .top := by
        change 0 < ν .top + b * u
        rw [hbu]
        linarith [hnn .top]
      have h2 := nonneg_of_mul_nonneg_left (hpole b hNb) h1
      refine ⟨?_, (sum_move ν i j _ _).trans hν.2⟩
      rintro (_ | l | _)
      exacts [h2, hNb l, h1.le]
    -- each end has fewer colors
    have hcard : ∀ s, ∀ l₀, ν (.atom l₀) ≠ 0 → N s (.atom l₀) = 0 →
        #{l | N s (.atom l) ≠ 0} ≤ n := fun s l₀ h0 h1 => by
      have hsub : (univ.filter fun l => N s (.atom l) ≠ 0) ⊆
          (univ.filter fun l => ν (.atom l) ≠ 0).erase l₀ := fun l hl => by
        rw [mem_filter] at hl
        refine mem_erase.2 ⟨fun h => hl.2 (h ▸ h1), mem_filter.2 ⟨mem_univ l, fun h => hl.2 ?_⟩⟩
        have hli : l ≠ i := fun h' => hi0.ne' (h' ▸ h)
        have hlj : l ≠ j := fun h' => hj0.ne' (h' ▸ h)
        rw [hNl]
        simp [hli, hlj, h]
      have h2 := card_le_card hsub
      have h4 : l₀ ∈ univ.filter fun l => ν (.atom l) ≠ 0 := by simpa using h0
      rw [card_erase_of_mem h4] at h2
      omega
    have hCa := ih (N a) hNas (hNH a) (hcard a i hi0.ne' (by rw [hNl, haℓ]; simp [hij]))
    have hCb := ih (N b) hNbs (hNH b) (hcard b j hj0.ne' (by rw [hNl, hbu]; simp [hij.symm]))
    have hle : StochLE (N a) (N b) := stochLE_move hij
      (mul_le_mul_of_nonneg_right (ha0.trans hb0).le hℓ0.le)
      (mul_le_mul_of_nonneg_right (ha0.trans hb0).le hu0.le) hNas.1 hNbs.1
    -- `ν` lies between the two ends
    have hba : 0 < b - a := by linarith
    have h := hC.2 _ hCa _ hCb hle (-a / (b - a))
      ⟨div_nonneg (neg_nonneg.2 ha0.le) hba.le, (div_le_one hba).2 (by linarith)⟩
    convert h using 1
    have hp : -a / (b - a) * (b - a) = -a := div_mul_cancel₀ _ hba.ne'
    funext v
    rcases v with _ | l | _
    · change ν .bot = (1 - -a / (b - a)) * (ν .bot - a * ℓ) +
        -a / (b - a) * (ν .bot - b * ℓ)
      linear_combination ℓ * hp
    · rw [hNl, hNl]
      by_cases hli : l = i
      · subst hli
        simp only [hij, ite_true, ite_false]
        linear_combination -ℓ * hp
      · by_cases hlj : l = j
        · subst hlj
          simp only [hli, ite_true, ite_false]
          linear_combination u * hp
        · simp only [hli, hlj, ite_false]
          ring
    · change ν .top = (1 - -a / (b - a)) * (ν .top + a * u) +
        -a / (b - a) * (ν .top + b * u)
      linear_combination -u * hp

/-- **What two laws can prove**: a set that contains the point masses and all ordered mixtures of
its members contains every law on the star with `H ≥ 0`. -/
theorem IsMixtureClosed.mem_of_H_nonneg {C : Set (Mk k → ℝ)} (hC : IsMixtureClosed C)
    {ν : Mk k → ℝ} (hν : ν ∈ simplex (Mk k)) (hH : 0 ≤ Mk.H ν) : ν ∈ C := by
  classical
  rcases Nat.lt_or_ge 2 #{i | ν (.atom i) ≠ 0} with h3 | h3
  swap
  · exact hC.finiteImageLaws_subset (mem_finiteImageLaws_of_card_le_two hν hH h3)
  obtain ⟨i, hi, j, hj, _, -, hij, -, -⟩ := two_lt_card.1 h3
  have hnn := hν.1
  have hi0 := (hnn (.atom i)).lt_of_ne' (mem_filter.1 hi).2
  have hj0 := (hnn (.atom j)).lt_of_ne' (mem_filter.1 hj).2
  have he : 0 < Mk.e 2 ν := sum_pos' (fun T _ => prod_nonneg fun l _ => hnn _)
    ⟨{i, j}, mem_powersetCard.2 ⟨subset_univ _, card_pair hij⟩, by
      rw [prod_pair hij]
      exact mul_pos hi0 hj0⟩
  have hsum := hν.2
  rw [Mk.sum_univ_mk] at hsum
  have hx : 0 < ∑ l, ν (.atom l) := sum_pos' (fun l _ => hnn _) ⟨i, mem_univ i, hi0⟩
  have hx1 : ∑ l, ν (.atom l) ≤ 1 := by linarith [hnn .bot, hnn .top]
  set o := ν .bot with ho
  set w := ν .top with hw
  have how : Mk.e 2 ν ≤ o * w := by
    rw [Mk.H] at hH
    linarith
  -- take away the same proportion `1 - c` of both poles, so that nothing is left of the slack
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c ^ 2 * (o * w) = Mk.e 2 ν := by
    have h1 : 0 < o * w := he.trans_le how
    refine ⟨√(Mk.e 2 ν / (o * w)), Real.sqrt_nonneg _,
      Real.sqrt_le_one.2 ((div_le_one h1).2 how), ?_⟩
    rw [Real.sq_sqrt (div_nonneg he.le h1.le), div_mul_cancel₀ _ h1.ne']
  have hco := mul_nonneg hc0 (hnn .bot)
  have hcw := mul_nonneg hc0 (hnn .top)
  have hco1 := mul_nonneg (sub_nonneg.2 hc1) (hnn .bot)
  have hcw1 := mul_nonneg (sub_nonneg.2 hc1) (hnn .top)
  rw [← ho] at hco hco1
  rw [← hw] at hcw hcw1
  set L := c * o + ∑ l, ν (.atom l) + c * w with hL
  have hL0 : 0 < L := by linarith
  let κ : Mk k → ℝ
    | .bot => c * o / L
    | .atom l => ν (.atom l) / L
    | .top => c * w / L
  have hκ : κ ∈ simplex (Mk k) := by
    refine ⟨?_, ?_⟩
    · rintro (_ | l | _)
      exacts [div_nonneg hco hL0.le, div_nonneg (hnn _) hL0.le, div_nonneg hcw hL0.le]
    · rw [Mk.sum_univ_mk]
      simp only [κ]
      rw [← sum_div, ← add_div, ← add_div, div_self hL0.ne']
  have hκH : Mk.H κ = 0 := by
    have h1 : Mk.e 2 κ = Mk.e 2 ν / L ^ 2 := by
      rw [Mk.e, Mk.e, sum_div]
      refine sum_congr rfl fun T hT => ?_
      rw [← (mem_powersetCard.1 hT).2, ← prod_const, ← prod_div_distrib]
    rw [Mk.H, h1, ← hc]
    simp only [κ]
    field_simp
    ring
  have hκC := hC.mem_of_H_eq_zero _ κ hκ hκH le_rfl
  -- mix with the point mass at the bottom, and then with the point mass at the top
  have hbot : ∀ v : Mk k, .bot ≤ v := fun v => Or.inl rfl
  have htop : ∀ v : Mk k, v ≤ .top := fun v => Or.inr (Or.inl rfl)
  set D := 1 - (1 - c) * w with hD
  have hDL : D = (1 - c) * o + L := by rw [hD, hL]; linarith
  have hD0 : 0 < D := by linarith
  have h1 := hC.2 _ (hC.1 .bot) _ hκC (single_stochLE hbot hκ) (L / D)
    ⟨div_nonneg hL0.le hD0.le, (div_le_one hD0).2 (by linarith)⟩
  have h1s : (fun v => (1 - L / D) * (Pi.single .bot 1 : Mk k → ℝ) v + L / D * κ v) ∈
      simplex (Mk k) := by
    refine ⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one hD0).2 (by linarith))) ?_)
      (mul_nonneg (div_nonneg hL0.le hD0.le) (hκ.1 v)), ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hκ.2, Fintype.sum_pi_single']
      ring
  have h2 := hC.2 _ h1 _ (hC.1 .top) (stochLE_top_single htop h1s) ((1 - c) * w)
    ⟨hcw1, by linarith⟩
  convert h2 using 1
  have hDD : D * (L / D) = L := mul_div_cancel₀ _ hD0.ne'
  funext v
  rw [← hD]
  rcases v with _ | l | _ <;>
    simp only [Pi.single_apply, reduceCtorEq, ite_true, ite_false, κ, mul_zero, mul_one, zero_add,
      add_zero]
  · have h4 : L * (c * o / L) = c * o := mul_div_cancel₀ _ hL0.ne'
    linear_combination (1 - c * o / L) * hDD - h4 - hDL
  · have h4 : L * (ν (.atom l) / L) = ν (.atom l) := mul_div_cancel₀ _ hL0.ne'
    linear_combination -(ν (.atom l) / L) * hDD - h4
  · have h4 : L * (c * w / L) = c * w := mul_div_cancel₀ _ hL0.ne'
    linear_combination -(c * w / L) * hDD - h4

/-- **What two laws can prove**: the laws on the star `Mₖ` with `H ≥ 0` form the least set that
contains the point masses and all ordered mixtures of its members. So everything that can be proved
about image laws by revealing one bit and comparing the two laws is a consequence of Gladkov's
inequality. -/
theorem isLeast_setOf_H_nonneg (k : ℕ) :
    IsLeast {C : Set (Mk k → ℝ) | IsMixtureClosed C} {ν | ν ∈ simplex (Mk k) ∧ 0 ≤ Mk.H ν} :=
  ⟨isMixtureClosed_setOf_H_nonneg k, fun _ hC _ hν => hC.mem_of_H_nonneg hν.1 hν.2⟩

end PosetLaws.Laws
