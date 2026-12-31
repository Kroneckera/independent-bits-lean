/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.SamplerDefs
public import PosetLaws.Undecidability.FourPortPrice.Basic

/-!
# The charged representation

The charged representation `E.charge` of a representation `E` (`Wildness/SamplerDefs.lean`)
adds the unknowns `S, J, J₂, J₄` with the forms `n₀ S - n₀² - ∑_{a ≤ k} n₀ n_a`,
`n₀ J - n₂ (2S + n₀)`, `n₀ J₂ - J²`, `n₀ J₄ - J₂²`. At `n₀ = 1` they force
`S = 1 + ∑ n_a`, `J = B (2S + 1)`, `J₂ = J²`, `J₄ = J⁴`, with `B = n₂` the second port. So the
charged representation represents the same set, and for a quadruple `j` with a certificate and
`B = j 1 ≥ 1` the least charged height is `[B (2 S_j + 1)]⁴`, where `S_j` is the least witness
sum of `j` under `E` (`leastSum`). Also `S_j ≥ 1 + j 3`.

Outline: GUIDE.md §11.8.
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice.Representation

open Finset

variable (E : Representation)

/-- The witness sum `1 + n₁ + ⋯ + n_k` of a vector. -/
def witnessSum (n : Fin (E.k + 1) → ℕ) : ℕ :=
  1 + ∑ a : Fin E.k, n a.succ

/-- The values `S, J, J², J⁴` of the new unknowns of the charged representation at the extension
of `n`: `S = 1 + ∑ n_a` and `J = n₂ (2S + 1)`. -/
def chargeVal (n : Fin (E.k + 1) → ℕ) : Fin 4 → ℕ :=
  ![E.witnessSum n, n (E.port 1) * (2 * E.witnessSum n + 1),
    (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 2, (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 4]

/-- The extension of a vector of `E` to the unknowns of the charged representation. -/
def chargeExtend (n : Fin (E.k + 1) → ℕ) (i : Fin (E.k + 4 + 1)) : ℕ :=
  if h : (i : ℕ) < E.k + 1 then n ⟨i, h⟩ else E.chargeVal n ⟨i - (E.k + 1), by omega⟩

@[simp]
theorem chargeExtend_chargeOld (n : Fin (E.k + 1) → ℕ) (i : Fin (E.k + 1)) :
    E.chargeExtend n (E.chargeOld i) = n i := by
  have h : ((E.chargeOld i : Fin (E.k + 4 + 1)) : ℕ) < E.k + 1 := i.isLt
  unfold chargeExtend
  rw [dite_eq_left h]
  rfl

@[simp]
theorem chargeExtend_chargeNew (n : Fin (E.k + 1) → ℕ) (r : Fin 4) :
    E.chargeExtend n (E.chargeNew r) = E.chargeVal n r := by
  have h : ¬ ((E.chargeNew r : Fin (E.k + 4 + 1)) : ℕ) < E.k + 1 := by
    simp only [chargeNew]
    omega
  unfold chargeExtend
  rw [dite_eq_right h]
  congr 1
  ext
  simp [chargeNew]

/-- The ports of the charged representation are the old ports. -/
theorem charge_port (i : Fin 4) : E.charge.port i = E.chargeOld (E.port i) := rfl

/-- The extension of a certificate is a certificate of the charged representation. -/
theorem IsCertificate.chargeExtend {j : Fin 4 → ℕ} {n : Fin (E.k + 1) → ℕ}
    (hn : E.IsCertificate j n) : E.charge.IsCertificate j (E.chargeExtend n) := by
  have h0 : E.chargeExtend n 0 = 1 := by
    have key := chargeExtend_chargeOld E n 0
    rw [show E.chargeOld 0 = 0 from Fin.ext (by simp [chargeOld])] at key
    rw [key, hn.1]
  have hS2 : E.chargeExtend n (E.chargeNew 0) = E.witnessSum n := by
    simp [chargeExtend_chargeNew, chargeVal]
  have hJ : E.chargeExtend n (E.chargeNew 1) = n (E.port 1) * (2 * E.witnessSum n + 1) := by
    simp [chargeExtend_chargeNew, chargeVal]
  have hJ2 : E.chargeExtend n (E.chargeNew 2) =
      (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 2 := by
    simp [chargeExtend_chargeNew, chargeVal]
  have hJ4 : E.chargeExtend n (E.chargeNew 3) =
      (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 4 := by
    simp [chargeExtend_chargeNew, chargeVal]
  refine ⟨h0, fun i => ?_, fun F hF => ?_⟩
  · rw [charge_port, chargeExtend_chargeOld]
    exact hn.port_eq i
  · have hall : ∀ F : MvPolynomial (Fin (E.k + 4 + 1)) ℤ, F ∈ E.charge.forms →
        MvPolynomial.eval (fun a : Fin (E.k + 4 + 1) => ((E.chargeExtend n a : ℕ) : ℤ)) F = 0 := by
      intro F hF
      rcases List.mem_append.1 hF with h1 | h2
      · obtain ⟨F', hF', rfl⟩ := List.mem_map.1 h1
        have hf : ((fun a : Fin (E.k + 4 + 1) => ((E.chargeExtend n a : ℕ) : ℤ)) ∘ E.chargeOld) =
            fun a : Fin (E.k + 1) => ((n a : ℕ) : ℤ) := by
          funext a
          simp
        rw [MvPolynomial.eval_rename, hf]
        exact hn.2.2 F' hF'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow, map_sum,
            h0, hS2, witnessSum, chargeExtend_chargeOld, Nat.cast_one,
            one_mul, one_pow]
          push_cast
          ring
        · simp only [MvPolynomial.eval_X, map_sub, map_mul, map_add,
            MvPolynomial.eval_C, h0, hJ, hS2, chargeExtend_chargeOld, Nat.cast_one,
            one_mul]
          push_cast
          ring
        · simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow,
            h0, hJ, hJ2, Nat.cast_one,
            one_mul]
          push_cast
          ring
        · simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow,
            h0, hJ2, hJ4, Nat.cast_one,
            one_mul]
          push_cast
          ring
    exact hall F hF

/-- The restriction of a certificate of the charged representation is a certificate. -/
theorem IsCertificate.charge_restrict {j : Fin 4 → ℕ} {n : Fin (E.k + 4 + 1) → ℕ}
    (hn : E.charge.IsCertificate j n) : E.IsCertificate j (n ∘ E.chargeOld) := by
  have h0 : E.chargeOld 0 = 0 := Fin.ext (by simp [chargeOld])
  refine ⟨?_, fun i => ?_, fun F hF => ?_⟩
  · change n (E.chargeOld 0) = 1
    rw [h0]
    exact hn.1
  · change n (E.chargeOld (E.port i)) = j i
    rw [← charge_port]
    exact hn.2.1 i
  · have hmem : MvPolynomial.rename E.chargeOld F ∈ E.charge.forms :=
      List.mem_append_left _ (List.mem_map.2 ⟨F, hF, rfl⟩)
    have h := hn.2.2 _ hmem
    have key : MvPolynomial.eval (fun a : Fin (E.k + 4 + 1) => ((n a : ℕ) : ℤ))
        (MvPolynomial.rename E.chargeOld F) =
        MvPolynomial.eval (fun a : Fin (E.k + 1) => ((n (E.chargeOld a) : ℕ) : ℤ)) F :=
      MvPolynomial.eval_rename E.chargeOld _ _
    exact key.symm.trans h

/-- A certificate of the charged representation is the extension of its restriction. -/
theorem IsCertificate.eq_chargeExtend {j : Fin 4 → ℕ} {n : Fin (E.k + 4 + 1) → ℕ}
    (hn : E.charge.IsCertificate j n) : n = E.chargeExtend (n ∘ E.chargeOld) := by
  have hc : ∀ F : MvPolynomial (Fin (E.k + 4 + 1)) ℤ, F ∈ E.charge.forms →
      MvPolynomial.eval (fun a : Fin (E.k + 4 + 1) => ((n a : ℕ) : ℤ)) F = 0 :=
    fun F hF => hn.2.2 F hF
  have hn0 : n (0 : Fin (E.k + 4 + 1)) = 1 := hn.1
  have e1 : (n (E.chargeNew 0) : ℤ) = 1 + ∑ a : Fin E.k, (n (E.chargeOld a.succ) : ℤ) := by
    have h := hc (MvPolynomial.X 0 * MvPolynomial.X (E.chargeNew 0)
      - MvPolynomial.X 0 ^ 2 -
        ∑ a : Fin E.k, MvPolynomial.X 0 * MvPolynomial.X (E.chargeOld a.succ))
      (List.mem_append_right _ (by simp))
    simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow,
      map_sum, hn0, Nat.cast_one, one_mul, one_pow] at h
    linarith
  have e2 : (n (E.chargeNew 1) : ℤ) =
      (n (E.chargeOld (E.port 1)) : ℤ) * (2 * (n (E.chargeNew 0) : ℤ) + 1) := by
    have h := hc (MvPolynomial.X 0 * MvPolynomial.X (E.chargeNew 1)
      - MvPolynomial.X (E.chargeOld (E.port 1)) *
        (MvPolynomial.C 2 * MvPolynomial.X (E.chargeNew 0) + MvPolynomial.X 0))
      (List.mem_append_right _ (by simp))
    simp only [MvPolynomial.eval_X, MvPolynomial.eval_C, map_sub, map_mul, map_add,
      hn0, Nat.cast_one, one_mul] at h
    linarith
  have e3 : (n (E.chargeNew 2) : ℤ) = (n (E.chargeNew 1) : ℤ) ^ 2 := by
    have h := hc (MvPolynomial.X 0 * MvPolynomial.X (E.chargeNew 2)
      - MvPolynomial.X (E.chargeNew 1) ^ 2) (List.mem_append_right _ (by simp))
    simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow,
      hn0, Nat.cast_one, one_mul] at h
    linarith
  have e4 : (n (E.chargeNew 3) : ℤ) = (n (E.chargeNew 2) : ℤ) ^ 2 := by
    have h := hc (MvPolynomial.X 0 * MvPolynomial.X (E.chargeNew 3)
      - MvPolynomial.X (E.chargeNew 2) ^ 2) (List.mem_append_right _ (by simp))
    simp only [MvPolynomial.eval_X, map_sub, map_mul, map_pow,
      hn0, Nat.cast_one, one_mul] at h
    linarith
  have hS : n (E.chargeNew 0) = 1 + ∑ a : Fin E.k, n (E.chargeOld a.succ) := by
    exact_mod_cast e1
  have hJ : n (E.chargeNew 1) = n (E.chargeOld (E.port 1)) * (2 * n (E.chargeNew 0) + 1) := by
    exact_mod_cast e2
  have hJ2 : n (E.chargeNew 2) = n (E.chargeNew 1) ^ 2 := by
    exact_mod_cast e3
  have hJ4 : n (E.chargeNew 3) = n (E.chargeNew 2) ^ 2 := by
    exact_mod_cast e4
  funext i
  by_cases h : (i : ℕ) < E.k + 1
  · unfold Representation.chargeExtend
    rw [dite_eq_left h]
    rfl
  · have hi := i.isLt
    obtain ⟨r, rfl⟩ : ∃ r : Fin 4, i = E.chargeNew r :=
      ⟨⟨(i : ℕ) - (E.k + 1), by omega⟩, Fin.ext (by
        change (i : ℕ) = E.k + 1 + ((i : ℕ) - (E.k + 1))
        omega)⟩
    rw [chargeExtend_chargeNew]
    fin_cases r
    · change n (E.chargeNew 0) = 1 + ∑ a : Fin E.k, n (E.chargeOld a.succ)
      exact hS
    · change n (E.chargeNew 1) = n (E.chargeOld (E.port 1)) *
        (2 * (1 + ∑ a : Fin E.k, n (E.chargeOld a.succ)) + 1)
      rw [hJ, hS]
    · change n (E.chargeNew 2) = (n (E.chargeOld (E.port 1)) *
        (2 * (1 + ∑ a : Fin E.k, n (E.chargeOld a.succ)) + 1)) ^ 2
      rw [hJ2, hJ, hS]
    · change n (E.chargeNew 3) = (n (E.chargeOld (E.port 1)) *
        (2 * (1 + ∑ a : Fin E.k, n (E.chargeOld a.succ)) + 1)) ^ 4
      rw [hJ4, hJ2, hJ, hS]
      ring

/-- The charged representation represents the same set. -/
theorem Represents.charge {W : Set (Fin 4 → ℕ)} (hE : E.Represents W) :
    E.charge.Represents W := by
  intro j
  constructor
  · intro hj
    obtain ⟨n, hn⟩ := (hE j).1 hj
    exact ⟨_, hn.chargeExtend⟩
  · rintro ⟨n, hn⟩
    exact (hE j).2 ⟨_, hn.charge_restrict⟩

/-- The least witness sum is at most the witness sum of any certificate. -/
theorem leastSum_le {j : Fin 4 → ℕ} {n : Fin (E.k + 1) → ℕ} (hn : E.IsCertificate j n) :
    E.leastSum j ≤ E.witnessSum n :=
  Nat.sInf_le ⟨n, hn, rfl⟩

/-- A quadruple with a certificate has a certificate of least witness sum. -/
theorem exists_witnessSum_eq_leastSum {j : Fin 4 → ℕ} (hj : ∃ n, E.IsCertificate j n) :
    ∃ n, E.IsCertificate j n ∧ E.witnessSum n = E.leastSum j := by
  obtain ⟨n0, hn0⟩ := hj
  obtain ⟨n, hn, h⟩ := Nat.sInf_mem
    (s := {s | ∃ n, E.IsCertificate j n ∧ s = 1 + ∑ a : Fin E.k, n a.succ})
    ⟨_, n0, hn0, rfl⟩
  exact ⟨n, hn, h.symm⟩

/-- The height of the extension of a certificate of `j` with `j 1 ≥ 1` is
`[j₁ (2 S + 1)]⁴`. -/
theorem height_chargeExtend {j : Fin 4 → ℕ} {n : Fin (E.k + 1) → ℕ}
    (hn : E.IsCertificate j n) (hj : 1 ≤ j 1) :
    E.charge.height (E.chargeExtend n) = (j 1 * (2 * E.witnessSum n + 1)) ^ 4 := by
  have hB : n (E.port 1) = j 1 := hn.port_eq 1
  obtain ⟨x, hx⟩ : ∃ x, x = j 1 * (2 * E.witnessSum n + 1) := ⟨_, rfl⟩
  rw [← hx]
  have hW : E.witnessSum n = 1 + ∑ a : Fin E.k, n a.succ := rfl
  have h3 : 2 * E.witnessSum n + 1 ≤ x := by
    rw [hx]
    exact le_mul_of_one_le_left (by positivity) hj
  have hxx : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) x
  have hx2 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hb : ∀ b : Fin (E.k + 1), n b ≤ x := by
    intro b
    refine Fin.cases ?_ (fun a => ?_) b
    · rw [hn.1]
      omega
    · have h1 : n a.succ ≤ ∑ a' : Fin E.k, n a'.succ :=
        Finset.single_le_sum (f := fun a' : Fin E.k => n a'.succ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      omega
  have hV : ∀ r : Fin 4, E.chargeVal n r ≤ x ^ 4 := by
    intro r
    fin_cases r
    · change E.witnessSum n ≤ x ^ 4
      exact le_trans (by omega) hxx
    · change n (E.port 1) * (2 * E.witnessSum n + 1) ≤ x ^ 4
      rw [hB, ← hx]
      exact hxx
    · change (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 2 ≤ x ^ 4
      rw [hB, ← hx]
      exact hx2
    · change (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 4 ≤ x ^ 4
      rw [hB, ← hx]
  have hval : E.chargeExtend n (E.chargeNew 3) = x ^ 4 := by
    rw [chargeExtend_chargeNew]
    change (n (E.port 1) * (2 * E.witnessSum n + 1)) ^ 4 = x ^ 4
    rw [hB, ← hx]
  apply le_antisymm
  · refine (height_le_iff (E := E.charge)).2 ?_
    intro a
    unfold chargeExtend
    split_ifs with h
    · exact le_trans (hb _) hxx
    · exact hV _
  · rw [← hval]
    exact le_height (E := E.charge) _ _

/-- **The charged height**: for `j` with a certificate and `j 1 ≥ 1`, the least height under the
charged representation is `[j₁ (2 S_j + 1)]⁴`. -/
theorem leastHeight_charge {j : Fin 4 → ℕ} (hj : ∃ n, E.IsCertificate j n) (hj1 : 1 ≤ j 1) :
    E.charge.leastHeight j = (j 1 * (2 * E.leastSum j + 1)) ^ 4 := by
  obtain ⟨n, hn, hS⟩ := E.exists_witnessSum_eq_leastSum hj
  have hcharge : ∃ m, E.charge.IsCertificate j m := ⟨_, hn.chargeExtend⟩
  apply le_antisymm
  · calc E.charge.leastHeight j ≤ E.charge.height (E.chargeExtend n) :=
          leastHeight_le hn.chargeExtend
      _ = (j 1 * (2 * E.witnessSum n + 1)) ^ 4 := E.height_chargeExtend hn hj1
      _ = (j 1 * (2 * E.leastSum j + 1)) ^ 4 := by rw [hS]
  · obtain ⟨m, hm, hmh⟩ := exists_height_eq_leastHeight (E := E.charge) hcharge
    rw [← hmh]
    have hmr : E.IsCertificate j (m ∘ E.chargeOld) := hm.charge_restrict
    have hle : E.leastSum j ≤ E.witnessSum (m ∘ E.chargeOld) := E.leastSum_le hmr
    calc (j 1 * (2 * E.leastSum j + 1)) ^ 4
        ≤ (j 1 * (2 * E.witnessSum (m ∘ E.chargeOld) + 1)) ^ 4 := by gcongr
      _ = E.charge.height (E.chargeExtend (m ∘ E.chargeOld)) :=
          (E.height_chargeExtend hmr hj1).symm
      _ = E.charge.height m := (congrArg E.charge.height hm.eq_chargeExtend).symm

end PosetLaws.Undecidability.FourPortPrice.Representation
