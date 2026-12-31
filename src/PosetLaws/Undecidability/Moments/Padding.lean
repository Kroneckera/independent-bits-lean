/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.PushForward
public import PosetLaws.Undecidability.CubeLaws
public import PosetLaws.Undecidability.Moments.Scaling

/-!
# Padding moment polynomials with singleton blocks

Passing from `k` to `m ≥ k` functions by singleton blocks (GUIDE.md §10.7).

Statements in words: `padPoly r P` lifts the factors of every monomial of `P` from `Cube k` to
`Cube m` (`Cube.pad`) and appends `r` copies of each singleton `{j}`, `k ≤ j < m`. It keeps the
incidence vector `r` (`hasIncidence_padPoly`), is primitive recursive (`primrec_padPoly`) and
keeps validity on the moment sets in both directions
(`valid_padPoly_iff`): its value at the moment vector of `f₁, …, f_m` is the value of `P` at the
moments of `f₁, …, f_k` times `∏_{j ≥ k} (E f_j)^r ≥ 0`, and the constant functions `1` for the
extra indices give back the value of `P`.

Adding singleton blocks preserves validity in both directions: for the converse the additional
functions are constants one.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {k m : ℕ}

/-- The singleton blocks `{j}`, `k ≤ j < m`, each repeated `r` times. -/
def padSingles (r k m : ℕ) : List (Cube m) :=
  List.flatMap (fun j : Fin m => List.replicate r (Cube.single j))
    ((List.finRange m).filter fun j : Fin m => k ≤ (j : ℕ))

/-- The padding of a moment polynomial on `k` functions to `m` functions. -/
def padPoly (r : ℕ) (P : MomentPoly k) : MomentPoly m :=
  P.map fun t => (t.1, t.2.map Cube.pad ++ padSingles r k m)

/-- The moments of the padded blocks are the moments of the first `k` functions. -/
theorem momentOf_pad {ι : Type*} [Fintype ι] [DecidableEq ι] (hkm : k ≤ m) (q : ι → ℝ)
    (f : Fin m → (ι → Bool) → ℝ) (S : Cube k) :
    momentOf q f (Cube.pad S) = momentOf q (fun i => f (Fin.castLE hkm i)) S := by
  unfold momentOf
  refine bernExp_congr q fun x => (Fintype.prod_of_injective (Fin.castLE hkm)
    (Fin.castLE_injective hkm) _ _ (fun j hj => ?_) fun i => ?_).symm
  · have hjk : ¬(j : ℕ) < k := fun h => hj ⟨⟨j, h⟩, Fin.ext rfl⟩
    simp [Cube.pad, hjk]
  · simp [Cube.pad]

/-- The value of a padded polynomial. -/
theorem eval_padPoly (r : ℕ) (P : MomentPoly k) (K : Cube m → ℝ) :
    (padPoly (m := m) r P).eval K =
      ((padSingles r k m).map K).prod * P.eval fun S => K (Cube.pad S) := by
  induction P with
  | nil => simp [padPoly]
  | cons t P ih =>
    simp only [padPoly, List.map_cons] at ih ⊢
    rw [PolyList.eval_cons, PolyList.eval_cons, ih, List.map_append, List.prod_append,
      List.map_map]
    simp only [Function.comp_def]
    ring

/-- The singleton blocks contain the index `j` exactly `r` times if `k ≤ j`, else never. -/
theorem countP_padSingles (r : ℕ) (j : Fin m) :
    (padSingles r k m).countP (· j) = if k ≤ (j : ℕ) then r else 0 := by
  have hnd : ((List.finRange m).filter fun j : Fin m => k ≤ (j : ℕ)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [padSingles, List.countP_flatMap, ← List.sum_toFinset _ hnd]
  simp only [Function.comp_def, List.countP_replicate, Cube.single, decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  simp

theorem hasIncidence_padPoly {r : ℕ} (hkm : k ≤ m) {P : MomentPoly k}
    (hP : P.HasIncidence fun _ => r) : (padPoly (m := m) r P).HasIncidence fun _ => r := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  obtain ⟨hne, hcount⟩ := hP s hs
  refine ⟨fun S hS => ?_, fun j => ?_⟩
  · rcases List.mem_append.1 hS with hS | hS
    · obtain ⟨S', hS', rfl⟩ := List.mem_map.1 hS
      obtain ⟨i, hi⟩ := hne S' hS'
      exact ⟨Fin.castLE hkm i, by simpa [Cube.pad] using hi⟩
    · obtain ⟨j, -, hjS⟩ := List.mem_flatMap.1 hS
      obtain rfl := List.eq_of_mem_replicate hjS
      exact ⟨j, by simp [Cube.single]⟩
  · rw [List.countP_append, countP_padSingles, List.countP_map]
    by_cases hj : (j : ℕ) < k
    · have h := hcount ⟨j, hj⟩
      simp only [Function.comp_def, Cube.pad, hj, dite_true, not_le.2 hj, ite_false,
        add_zero]
      exact h
    · simp only [Function.comp_def, Cube.pad, hj, dite_false, not_lt.1 hj, ite_true]
      simp

theorem valid_padPoly_iff {r : ℕ} (hkm : k ≤ m) {P : MomentPoly k} :
    (padPoly (m := m) r P).Valid (momentSet m) ↔ P.Valid (momentSet k) := by
  constructor
  · intro h K' hK'
    obtain ⟨N, p, f', hf', hV', rfl⟩ := hK'
    let f : Fin m → Cube N → ℝ := fun j x => if hj : (j : ℕ) < k then f' ⟨j, hj⟩ x else 1
    have hK : momentOf (fun j => (p j : ℝ)) f ∈ momentSet m := by
      refine momentOf_mem_momentSetIn (isBias_coe p) (fun j x y hxy => ?_)
        fun j x => ?_
      · by_cases hj : (j : ℕ) < k
        · simpa [f, hj] using hf' ⟨j, hj⟩ hxy
        · simp [f, hj]
      · by_cases hj : (j : ℕ) < k
        · simpa [f, hj] using hV' ⟨j, hj⟩ x
        · simp [f, hj]
    have h1 := h _ hK
    rw [eval_padPoly] at h1
    have hpad : (fun S => momentOf (fun j => (p j : ℝ)) f (Cube.pad S)) = momentVec p f' := by
      funext S
      rw [momentOf_pad hkm, momentVec_eq_momentOf]
      congr 1
      funext i x
      simp [f, Fin.castLE, i.isLt]
    have hone : ((padSingles r k m).map (momentOf (fun j => (p j : ℝ)) f)).prod = 1 := by
      refine List.prod_eq_one fun c hc => ?_
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hc
      obtain ⟨j, hj, hjS⟩ := List.mem_flatMap.1 hS
      obtain rfl := List.eq_of_mem_replicate hjS
      have hkj : k ≤ (j : ℕ) := by simpa using (List.mem_filter.1 hj).2
      unfold momentOf
      refine (bernExp_congr _ (g := fun _ => (1 : ℝ)) fun x => prod_eq_one fun i _ => ?_).trans
        (bernExp_const _ 1)
      by_cases hij : i = j
      · subst hij
        simp [Cube.single, f, not_lt.2 hkj]
      · simp [Cube.single, hij]
    rwa [hpad, hone, one_mul] at h1
  · intro h K hK
    obtain ⟨N, p, f, hf, hV, rfl⟩ := hK
    rw [eval_padPoly]
    refine mul_nonneg (List.prod_nonneg fun c hc => ?_) (h _ ?_)
    · obtain ⟨S, -, rfl⟩ := List.mem_map.1 hc
      exact nonneg_of_mem_momentSet ⟨N, p, f, hf, hV, rfl⟩ S
    · simp only [momentVec_eq_momentOf, momentOf_pad hkm]
      exact momentOf_mem_momentSetIn (isBias_coe p)
        (fun i => hf _) fun i x => hV _ x

theorem primrec_padPoly (r : ℕ) : Primrec (padPoly (k := k) (m := m) r) :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp
        (Primrec.list_map (Primrec.snd.comp Primrec.snd)
          ((Primrec.dom_finite (Cube.pad : Cube k → Cube m)).comp Primrec.snd).to₂)
        (Primrec.const _))).to₂

end PosetLaws.Undecidability
