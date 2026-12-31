/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Association
public import PosetLaws.Sahi.Orders.Enlargement
public import PosetLaws.Sahi.Orders.Scale

/-!
# Order four does not follow from orders two and three

The *four-color law* `starFourLaw` on the star `M₄` has the masses `3/9` at the bottom, `1/9` at
each of the four colors and `2/9` at the top.

* `isAssociated_starFourLaw`: it is associated, so `E₂ ≥ 0` for increasing functions.
* `sahiThree_starFourLaw_indicator_nonneg`: `E₃ ≥ 0` for any three up-sets. By
  `sahiThree_indicator_anti` the up-sets may be enlarged until every color is missing in at most
  one of them; then `E₃` is a polynomial in the numbers of the missing colors.
* `sahi_starFourLaw_upperOf_compl`: the four up-sets "top or a color other than `i`" have
  `E₄ = -85/6561`.
* `exists_associated_sahiThree_nonneg_sahi_neg`: so association and `E₃ ≥ 0` for up-sets do not
  imply `Eₙ ≥ 0` for up-sets, for any `n ≥ 4`.

See `GUIDE.md` §13.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Nat PosetLaws.Laws

/-! ### The law -/

/-- The **four-color law** on the star `M₄`: the masses are `1/3` at the bottom, `1/9` at each of
the four colors and `2/9` at the top. -/
noncomputable def starFourLaw : Mk 4 → ℝ
  | .bot => 1 / 3
  | .atom _ => 1 / 9
  | .top => 2 / 9

/-- The four-color law is a probability vector. -/
theorem starFourLaw_mem_simplex : starFourLaw ∈ simplex (Mk 4) := by
  refine ⟨fun v => by cases v <;> norm_num [starFourLaw], ?_⟩
  rw [Mk.sum_univ_mk]
  norm_num [starFourLaw]

/-- The four-color law is associated. -/
theorem isAssociated_starFourLaw : IsAssociated starFourLaw := by
  rw [Mk.isAssociated_iff_cuts starFourLaw_mem_simplex]
  intro S
  have h : (#S : ℝ) + #Sᶜ = 4 := by exact_mod_cast (card_add_card_compl S).trans (by simp)
  simp only [starFourLaw, sum_const, nsmul_eq_mul]
  linarith [four_mul_le_sq_add (#S : ℝ) #Sᶜ, congrArg (· ^ 2) h]

/-! ### Events with missing colors -/

/-- The up-sets of the star that miss the bottom and the colors in `D j`, `j ∈ B`, have as their
intersection the up-set that misses all these colors. -/
private theorem prod_indicator_upperOf_compl {ι : Type*} {k : ℕ} {B : Finset ι} (hB : B.Nonempty)
    (D : ι → Finset (Fin k)) :
    ∏ j ∈ B, (Mk.upperOf (D j)ᶜ : Set (Mk k)).indicator (1 : Mk k → ℝ) =
      (Mk.upperOf (B.biUnion D)ᶜ : Set (Mk k)).indicator 1 := by
  classical
  funext v
  simp only [Finset.prod_apply, Set.indicator_apply, Pi.one_apply, prod_boole]
  cases v with
  | bot => simpa [Finset.Nonempty] using hB
  | top => simp
  | atom c => simp

/-- If no color is missing twice, then the probability that all the events occur is
`(6 - d) / 9`, where `d` is the number of the missing colors. -/
private theorem mean_starFourLaw_prod {ι : Type*} {B : Finset ι} (hB : B.Nonempty)
    {D : ι → Finset (Fin 4)} (hD : (B : Set ι).PairwiseDisjoint D) :
    mean starFourLaw (∏ j ∈ B, (Mk.upperOf (D j)ᶜ : Set (Mk 4)).indicator 1) =
      (6 - ∑ j ∈ B, (#(D j) : ℝ)) / 9 := by
  have h : (#(B.biUnion D) : ℝ) + #(B.biUnion D)ᶜ = 4 := by
    exact_mod_cast (card_add_card_compl _).trans (Fintype.card_fin 4)
  rw [card_biUnion hD, cast_sum] at h
  rw [prod_indicator_upperOf_compl hB D, mean_indicator_one, Mk.sum_upperOf]
  simp only [starFourLaw, sum_const, nsmul_eq_mul]
  linarith

/-! ### Order three -/

/-- The polynomial inequality behind `E₃ ≥ 0`, for the numbers `a, b, c` of the missing colors. -/
private theorem six_sub_poly_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c ≤ 4) :
    0 ≤ 2 * ((6 - (a + b + c)) / 9) - (6 - (a + b)) / 9 * ((6 - c) / 9) -
      (6 - (a + c)) / 9 * ((6 - b) / 9) - (6 - (b + c)) / 9 * ((6 - a) / 9) +
        (6 - a) / 9 * ((6 - b) / 9) * ((6 - c) / 9) := by
  have h0 : 0 ≤ a + b + c := by positivity
  have h2 : 3 * (a * b + a * c + b * c) ≤ (a + b + c) ^ 2 := by
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have h3 : 9 * (a * b * c) ≤ (a + b + c) * (a * b + a * c + b * c) := by
    linarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
      mul_nonneg hc (sq_nonneg (a - b))]
  have h4 : (a + b + c) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ h0 h 2
  have h5 : (a + b + c) * (a * b + a * c + b * c) ≤ 4 * (a * b + a * c + b * c) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  linarith

/-- `E₃ ≥ 0` if no color is missing twice. -/
private theorem sahi_starFourLaw_nonneg_of_disjoint {D : Fin 3 → Finset (Fin 4)}
    (hD : Pairwise (Function.onFun Disjoint D)) :
    0 ≤ sahi starFourLaw fun i => (Mk.upperOf (D i)ᶜ : Set (Mk 4)).indicator 1 := by
  have hm : ∀ B : Finset (Fin 3), B.Nonempty →
      mean starFourLaw (∏ j ∈ B, (Mk.upperOf (D j)ᶜ : Set (Mk 4)).indicator 1) =
        (6 - ∑ j ∈ B, (#(D j) : ℝ)) / 9 := fun B hB =>
    mean_starFourLaw_prod hB fun i _ j _ hij => hD hij
  have hcard : (#(D 0) : ℝ) + #(D 1) + #(D 2) ≤ 4 := by
    have h := card_le_univ (univ.biUnion D)
    rw [card_biUnion fun i _ j _ hij => hD hij, Fin.sum_univ_three, Fintype.card_fin] at h
    exact_mod_cast h
  have key := six_sub_poly_nonneg (cast_nonneg #(D 0)) (cast_nonneg #(D 1)) (cast_nonneg #(D 2))
    hcard
  rw [sahi_def, show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
    sahiSum_triple (by decide) (by decide) (by decide), hm _ (by simp), hm _ (by simp),
    hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp),
    sum_insert (by decide), sum_pair (by decide), sum_pair (by decide), sum_pair (by decide),
    sum_singleton, sum_singleton, sum_singleton, ← add_assoc]
  exact key

/-- `E₃ ≥ 0` for up-sets that are neither empty nor everything. -/
private theorem sahi_starFourLaw_upperOf_nonneg (S : Fin 3 → Finset (Fin 4)) :
    0 ≤ sahi starFourLaw fun i => (Mk.upperOf (S i) : Set (Mk 4)).indicator 1 := by
  -- every color is kept missing only once
  obtain ⟨D, hle, hsup, hD⟩ := Fintype.exists_disjointed_le fun i => (S i)ᶜ
  refine (sahi_starFourLaw_nonneg_of_disjoint hD).trans ?_
  rw [sahi_fin_three, sahi_fin_three]
  refine sahiThree_indicator_anti starFourLaw_mem_simplex isAssociated_starFourLaw
    (A := fun i => (Mk.upperOf (S i) : Set (Mk 4)))
    (B := fun i => (Mk.upperOf (D i)ᶜ : Set (Mk 4)))
    (fun i => Mk.isUpperSet_upperOf _) (fun i => Mk.isUpperSet_upperOf _) (fun i v hv => ?_)
    fun v hv => Set.mem_iInter.2 fun i => ?_
  · cases v with
    | bot => simp at hv
    | top => simp
    | atom c =>
      simp only [SetLike.mem_coe, Mk.atom_mem_upperOf, mem_compl] at hv ⊢
      exact fun hc => mem_compl.1 (hle i hc) hv
  · have hv' := fun j => Set.mem_iInter.1 hv j
    cases v with
    | bot => simp at hv'
    | top => simp
    | atom c =>
      simp only [SetLike.mem_coe, Mk.atom_mem_upperOf, mem_compl] at hv' ⊢
      by_contra hc
      have h1 : c ∈ univ.sup fun i => (S i)ᶜ := mem_sup.2 ⟨i, mem_univ i, mem_compl.2 hc⟩
      rw [← hsup] at h1
      obtain ⟨j, -, hj⟩ := mem_sup.1 h1
      exact hv' j hj

/-- **Order three**: any three up-sets of `M₄` satisfy Sahi's inequality `E₃ ≥ 0` under the
four-color law. -/
theorem sahiThree_starFourLaw_indicator_nonneg {A B C : Set (Mk 4)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hC : IsUpperSet C) :
    0 ≤ sahiThree starFourLaw (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  -- one of the events is empty or everything
  have h0 : ∀ X Y : Mk 4 → ℝ, 0 ≤ sahiThree starFourLaw ((∅ : Set (Mk 4)).indicator 1) X Y :=
    fun X Y => by simp [sahiThree, mean]
  have h1 : ∀ {X Y : Set (Mk 4)}, IsUpperSet X → IsUpperSet Y →
      0 ≤ sahiThree starFourLaw ((Set.univ : Set (Mk 4)).indicator 1) (X.indicator 1)
        (Y.indicator 1) := fun hX hY => by
    rw [Set.indicator_univ, sahiThree_one_left starFourLaw_mem_simplex.2]
    exact cov_nonneg isAssociated_starFourLaw starFourLaw_mem_simplex.2 hX.monotone_indicator_one
      hY.monotone_indicator_one
  have hup : ∀ {X : Set (Mk 4)}, IsUpperSet X →
      X = ∅ ∨ X = Set.univ ∨ ∃ S : Finset (Fin 4), X = (Mk.upperOf S : Set (Mk 4)) := by
    intro X hX
    classical
    lift X to Finset (Mk 4) using X.toFinite
    simpa only [coe_eq_empty, coe_eq_univ, coe_inj] using Mk.eq_upperOf_of_isUpperSet hX
  obtain rfl | rfl | ⟨S, rfl⟩ := hup hA
  · exact h0 _ _
  · exact h1 hB hC
  obtain rfl | rfl | ⟨T, rfl⟩ := hup hB
  · rw [sahiThree_swap_left]; exact h0 _ _
  · rw [sahiThree_swap_left]; exact h1 hA hC
  obtain rfl | rfl | ⟨U, rfl⟩ := hup hC
  · rw [sahiThree_swap_right, sahiThree_swap_left]; exact h0 _ _
  · rw [sahiThree_swap_right, sahiThree_swap_left]; exact h1 hA hB
  · simpa [sahi_fin_three] using sahi_starFourLaw_upperOf_nonneg ![S, T, U]

/-! ### Order four -/

/-- Recursion for the functional if the numbers `m T` and the functionals on smaller sets depend
only on the numbers of elements. -/
private theorem sahiSum_insert_of_card {ι R : Type*} [DecidableEq ι] [CommRing R]
    {m : Finset ι → R} {S : Finset ι} {x : ι} (hx : x ∉ S) {g c : ℕ → R}
    (hm : ∀ T ⊆ S, m (insert x T) = g #T) (hc : ∀ T ⊆ S, sahiSum m T = c #T) :
    sahiSum m (insert x S) =
      -∑ k ∈ range (#S + 1), (#S).choose k * ((k ! : R) * g k * c (#S - k)) := by
  rw [sahiSum_insert hx]
  have h : ∀ T ∈ S.powerset, ((#T)! : R) * m (insert x T) * sahiSum m (S \ T) =
      (#T)! * g #T * c (#S - #T) := fun T hT => by
    rw [hm T (mem_powerset.1 hT), hc _ sdiff_subset, card_sdiff_of_subset (mem_powerset.1 hT)]
  rw [sum_congr rfl h, sum_powerset_apply_card fun k => (k ! : R) * g k * c (#S - k)]
  simp only [nsmul_eq_mul]

/-- The values of the functional on the first `k` of the four events of
`sahi_starFourLaw_upperOf_compl`. -/
private noncomputable def starFourValue : ℕ → ℝ
  | 0 => -1
  | 1 => 5 / 9
  | 2 => 11 / 81
  | 3 => 71 / 729
  | _ => -(85 / 6561)

/-- If `m B = (6 - |B|) / 9` for the nonempty sets of at most four indices, then the functional is
`starFourValue`. -/
private theorem sahiSum_eq_starFourValue {m : Finset (Fin 4) → ℝ}
    (hm : ∀ B : Finset (Fin 4), B.Nonempty → m B = (6 - #B) / 9) (S : Finset (Fin 4)) :
    sahiSum m S = starFourValue #S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · simp [starFourValue]
    obtain ⟨T, hT, rfl⟩ : ∃ T, x ∉ T ∧ insert x T = S := ⟨_, notMem_erase x S, insert_erase hx⟩
    have h4 : #T ≤ 3 := by
      have := card_le_univ (insert x T)
      rwa [card_insert_of_notMem hT, Fintype.card_fin, Nat.add_le_add_iff_right (n := 1)] at this
    rw [sahiSum_insert_of_card hT (g := fun k => (5 - (k : ℝ)) / 9) (c := starFourValue)
      (fun U hU => ?_) fun U hU => ih U (hU.trans_ssubset (ssubset_insert hT)),
      card_insert_of_notMem hT]
    · interval_cases #T <;> norm_num [sum_range_succ, starFourValue, Nat.choose, Nat.factorial]
    · rw [hm _ (insert_nonempty x U), card_insert_of_notMem fun h => hT (hU h)]
      push_cast
      ring

/-- **Order four**: under the four-color law the four up-sets "the top or a color other than `i`"
have `E₄ = -85/6561`. -/
theorem sahi_starFourLaw_upperOf_compl :
    sahi starFourLaw (fun i => ((Mk.upperOf {i}ᶜ : Finset (Mk 4)) : Set (Mk 4)).indicator 1) =
      -(85 / 6561) := by
  refine (sahiSum_eq_starFourValue (fun B hB => ?_) univ).trans (by simp [starFourValue])
  refine (mean_starFourLaw_prod hB (D := fun i => {i}) fun i _ j _ hij => ?_).trans (by simp)
  exact disjoint_singleton.2 hij

/-- **Order four does not follow from orders two and three.** There is an associated law on the star
`M₄` with `E₃ ≥ 0` for any three up-sets, such that for every `n ≥ 4` there are `n` up-sets with
`Eₙ < 0`. -/
theorem exists_associated_sahiThree_nonneg_sahi_neg :
    ∃ ν ∈ simplex (Mk 4), IsAssociated ν ∧
      (∀ A B C : Set (Mk 4), IsUpperSet A → IsUpperSet B → IsUpperSet C →
        0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1)) ∧
      ∀ n, 4 ≤ n → ∃ A : Fin n → Set (Mk 4), (∀ i, IsUpperSet (A i)) ∧
        sahi ν (fun i => (A i).indicator 1) < 0 := by
  refine ⟨starFourLaw, starFourLaw_mem_simplex, isAssociated_starFourLaw,
    fun _ _ _ => sahiThree_starFourLaw_indicator_nonneg, fun n hn => ?_⟩
  simp only [← sahiPower_zero]
  refine exists_sahiPower_indicator_neg_of_le starFourLaw_mem_simplex.2 (by norm_num) hn
    (fun i => Mk.isUpperSet_upperOf {i}ᶜ) ?_
  rw [sahiPower_zero, sahi_starFourLaw_upperOf_compl]
  norm_num

end PosetLaws.Sahi
