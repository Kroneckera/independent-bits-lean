/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.CenterChecks
public import Percolation.Influence.LowerBound.Schedule

/-!
# Bounds on the output law and response matrices at the centre

The elimination invariant converts the integer evaluations into rational error bounds.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open MaskPartition

/-- Expected output code for final state `u : Fin 5` inside `keep = 7` (`{0, 1, 2}`). -/
private def outCode : Fin 5 → ℕ
  | 0 => 0
  | 1 => 6
  | 2 => 5
  | 3 => 3
  | 4 => 7

private theorem unpack_single (c : ℕ) (hc : c ≠ 0) (h : c >>> 12 = 0) :
    unpack c = [c &&& 4095] := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  simp only [unpack]
  simp [h]

private theorem unpack_double (c : ℕ) (hc : c ≠ 0) (h : c >>> 12 ≠ 0) :
    ∃ l, unpack c = (c &&& 4095) :: ((c >>> 12) &&& 4095) :: l := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  simp only [unpack]
  split_ifs with h1
  · exact absurd (beq_iff_eq.1 h1) h
  all_goals exact ⟨_, rfl⟩

/-- Two masks inside `{0,1,2}` with at least two bits each always share a bit. -/
private theorem two_masks_false (a b : ℕ) (ha : a &&& 7 = a) (hb : b &&& 7 = b)
    (ha2 : a &&& (a - 1) ≠ 0) (hb2 : b &&& (b - 1) ≠ 0) (hab : a &&& b = 0) : False := by
  have key : ∀ x : Fin 8, ∀ y : Fin 8, (x : ℕ) &&& 7 = x → (y : ℕ) &&& 7 = y →
      (x : ℕ) &&& ((x : ℕ) - 1) ≠ 0 → (y : ℕ) &&& ((y : ℕ) - 1) ≠ 0 →
      (x : ℕ) &&& (y : ℕ) ≠ 0 := by
    decide
  have ha8 : a < 8 := by
    have h8 : a &&& 7 ≤ 7 := Nat.and_le_right
    rw [ha] at h8
    omega
  have hb8 : b < 8 := by
    have h8 : b &&& 7 ≤ 7 := Nat.and_le_right
    rw [hb] at h8
    omega
  exact key ⟨a, ha8⟩ ⟨b, hb8⟩ ha hb ha2 hb2 hab

/-- A valid code whose masks lie in `{0,1,2}` is one of the codes `0, 3, 5, 6, 7`. -/
private theorem key_small (c : ℕ) (hV : ValidMasks (unpack c)) (h7 : ∀ m ∈ unpack c, m &&& 7 = m) :
    c = 0 ∨ c = 3 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  by_cases h12 : c >>> 12 = 0
  · rw [unpack_single c hc h12] at hV h7
    have hm : (c &&& 4095) &&& 7 = c &&& 4095 := h7 (c &&& 4095) (List.mem_singleton_self _)
    have hm2 : (c &&& 4095) &&& ((c &&& 4095) - 1) ≠ 0 :=
      (hV.2.1 (c &&& 4095) (List.mem_singleton_self _)).2
    have hcl : c < 4096 := by
      have h' : c / 4096 = 0 := by
        rw [← h12, Nat.shiftRight_eq_div_pow]
      omega
    have hcc : c &&& 4095 = c := by
      have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
      rw [e]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (by norm_num; omega)
    rw [hcc] at hm hm2
    have hlt : c < 8 := by
      have h8 : c &&& 7 ≤ 7 := Nat.and_le_right
      rw [hm] at h8
      omega
    have key : ∀ a < 8, a &&& 7 = a → a &&& (a - 1) ≠ 0 →
        a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    exact Or.inr (key c hlt hm hm2)
  · obtain ⟨l, hl⟩ := unpack_double c hc h12
    rw [hl] at hV h7
    have ha7 : (c &&& 4095) &&& 7 = c &&& 4095 := h7 (c &&& 4095) (by simp)
    have hb7 : ((c >>> 12) &&& 4095) &&& 7 = (c >>> 12) &&& 4095 :=
      h7 ((c >>> 12) &&& 4095) (by simp)
    have ha2 : (c &&& 4095) &&& ((c &&& 4095) - 1) ≠ 0 :=
      (hV.2.1 (c &&& 4095) (by simp)).2
    have hb2 : ((c >>> 12) &&& 4095) &&& (((c >>> 12) &&& 4095) - 1) ≠ 0 :=
      (hV.2.1 ((c >>> 12) &&& 4095) (by simp)).2
    have hab : (c &&& 4095) &&& ((c >>> 12) &&& 4095) = 0 :=
      (List.pairwise_cons.1 hV.2.2).1 _ (by simp)
    exact (two_masks_false _ _ ha7 hb7 ha2 hb2 hab).elim

private theorem outerInc_inj (x y : Fin 3) : outerInc x = outerInc y ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem threeStateToSetoid_inj (a b : Fin 5) :
    threeStateToSetoid a = threeStateToSetoid b ↔ a = b :=
  ⟨fun h => threeStateEquiv.injective h, fun h => by rw [h]⟩

private theorem codeToSetoid_of_single (c m : ℕ) (h : unpack c = [m]) :
    codeToSetoid c = Setoid.block {v : Fin 12 | m.testBit v.val = true} := by
  simp [codeToSetoid, h, listToSetoid, maskBlock]

private theorem comap_code_zero : (codeToSetoid 0).comap outerInc = threeStateToSetoid 0 := by
  rw [show codeToSetoid 0 = ⊥ from rfl, show threeStateToSetoid 0 = ⊥ from rfl]
  ext x y
  simp [outerInc_inj]

private theorem comap_code_three : (codeToSetoid 3).comap outerInc = threeStateToSetoid 3 := by
  rw [codeToSetoid_of_single 3 3 (by decide),
    show threeStateToSetoid 3 = Percolation.alone 2 from rfl]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Setoid.comap_rel, Setoid.block_rel, outerInc, Percolation.alone_rel,
      Set.mem_ofPred_eq] <;> decide

private theorem comap_code_five : (codeToSetoid 5).comap outerInc = threeStateToSetoid 2 := by
  rw [codeToSetoid_of_single 5 5 (by decide),
    show threeStateToSetoid 2 = Percolation.alone 1 from rfl]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Setoid.comap_rel, Setoid.block_rel, outerInc, Percolation.alone_rel,
      Set.mem_ofPred_eq] <;> decide

private theorem comap_code_six : (codeToSetoid 6).comap outerInc = threeStateToSetoid 1 := by
  rw [codeToSetoid_of_single 6 6 (by decide),
    show threeStateToSetoid 1 = Percolation.alone 0 from rfl]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Setoid.comap_rel, Setoid.block_rel, outerInc, Percolation.alone_rel,
      Set.mem_ofPred_eq] <;> decide

private theorem comap_code_seven : (codeToSetoid 7).comap outerInc = threeStateToSetoid 4 := by
  rw [codeToSetoid_of_single 7 7 (by decide),
    show threeStateToSetoid 4 = Setoid.block (Set.univ : Set (Fin 3)) by
      rw [Setoid.block_univ]; rfl]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Setoid.comap_rel, Setoid.block_rel, outerInc, Set.mem_ofPred_eq,
      Set.mem_univ, and_self, or_true] <;> decide

open scoped Classical in
/-- The outer indicator of a small code is the code's state, compared with `u`. -/
private theorem indicator_code (u : Fin 5) (c : ℕ) (hc : c = 0 ∨ c = 3 ∨ c = 5 ∨ c = 6 ∨ c = 7) :
    (if (codeToSetoid c).comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0) =
      if c = outCode u then 1 else 0 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · rw [comap_code_zero]
    fin_cases u <;> simp only [threeStateToSetoid_inj] <;> simp [outCode]
  · rw [comap_code_three]
    fin_cases u <;> simp only [threeStateToSetoid_inj] <;> simp [outCode]
  · rw [comap_code_five]
    fin_cases u <;> simp only [threeStateToSetoid_inj] <;> simp [outCode]
  · rw [comap_code_six]
    fin_cases u <;> simp only [threeStateToSetoid_inj] <;> simp [outCode]
  · rw [comap_code_seven]
    fin_cases u <;> simp only [threeStateToSetoid_inj] <;> simp [outCode]

private theorem lookupOut_cons_hit (u : Fin 5) (p : ℕ × ℕ) (st : List (ℕ × ℕ))
    (h : p.1 = outCode u) : lookupOut (p :: st) u = p.2 := by
  unfold lookupOut
  fin_cases u <;> simp_all [outCode]

private theorem lookupOut_cons_miss (u : Fin 5) (p : ℕ × ℕ) (st : List (ℕ × ℕ))
    (h : ¬p.1 = outCode u) : lookupOut (p :: st) u = lookupOut st u := by
  unfold lookupOut
  fin_cases u <;> simp_all [outCode]

private theorem evalList_zero_of_keys (st : List (ℕ × ℕ)) (f : Setoid (Fin 12) → ℝ)
    (h : ∀ p ∈ st, f (codeToSetoid p.1) = 0) : evalList st f = 0 := by
  induction st with
  | nil => exact evalList_nil_eq f
  | cons p st ih =>
    rw [evalList_cons_eq, h p (List.mem_cons_self), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    ring

open scoped Classical in
/-- On the small codes the lookup of output `u` is the outer-indicator evaluation. -/
private theorem lookupOut_eq_evalList (u : Fin 5) : ∀ st : List (ℕ × ℕ),
    st.Pairwise (fun p q => p.1 < q.1) →
    (∀ p ∈ st, p.1 = 0 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 6 ∨ p.1 = 7) →
    (lookupOut st u : ℝ) =
      evalList st (fun s => if s.comap outerInc = threeStateToSetoid u then 1 else 0)
  | [], _, _ => by simp [lookupOut, evalList_nil_eq]
  | p :: st, hs, hk => by
    have hlt : ∀ q ∈ st, p.1 < q.1 := (List.pairwise_cons.1 hs).1
    have hk' : ∀ q ∈ st, q.1 = 0 ∨ q.1 = 3 ∨ q.1 = 5 ∨ q.1 = 6 ∨ q.1 = 7 :=
      fun q hq => hk q (List.mem_cons_of_mem _ hq)
    have hp := indicator_code u p.1 (hk p List.mem_cons_self)
    simp only [evalList_cons_eq]
    by_cases hpc : p.1 = outCode u
    · have hzero : evalList st (fun s => if s.comap outerInc = threeStateToSetoid u then 1 else 0)
          = 0 := by
        apply evalList_zero_of_keys
        intro q hq
        have hne : q.1 ≠ outCode u := by
          have := hlt q hq
          omega
        change (if (codeToSetoid q.1).comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0)
          = 0
        rw [indicator_code u q.1 (hk' q hq)]
        simp [hne]
      have hp1 : (if (codeToSetoid p.1).comap outerInc = threeStateToSetoid u then (1 : ℝ) else 0)
          = 1 := by
        rw [hp]
        simp [hpc]
      rw [lookupOut_cons_hit u p st hpc]
      simp only [hp1, hzero, add_zero, mul_one]
    · have hp0 : (if (codeToSetoid p.1).comap outerInc = threeStateToSetoid u
          then (1 : ℝ) else 0)
          = 0 := by
        rw [hp]
        simp [hpc]
      rw [lookupOut_cons_miss u p st hpc, lookupOut_eq_evalList u st hs.of_cons hk']
      simp only [hp0, mul_zero, zero_add]

/-- Reading the output code evaluates the corresponding terminal partition indicator. -/
theorem lookupOut_runCond_eq (j : Fin 10) (v u : Fin 5) :
    (lookupOut (runCond j.val v.val) u : ℝ) =
      (D0Nat : ℝ) ^ 9 * tenCopyCondProb a0 b0 j u v := by
  obtain ⟨hV, he⟩ := validState_evalList_runCond j v u
  have hkeys : ∀ p ∈ runCond j.val v.val,
      p.1 = 0 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 6 ∨ p.1 = 7 :=
    fun p hp => key_small p.1 (hV.2 p hp).1 (hV.2 p hp).2
  rw [lookupOut_eq_evalList u _ hV.1 hkeys, he]
  unfold tenCopyCondProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ k ∈ univ.erase j, symThreeWeight a0 b0 (σ k) =
      (∏ k ∈ univ.erase j, (centerWeightNat (σ k) : ℝ)) / (D0Nat : ℝ) ^ 9 := by
    simp only [symThreeWeight_a0_b0]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hD : (D0Nat : ℝ) ≠ 0 := by norm_num [D0Nat]
  field_simp

/-! ### Main numerical bounds at the rational center -/

/-- Exact value of `tenCopyCondProb a0 b0` for the 18 evaluated `(r, v)` pairs. -/
private theorem tenCopyCondProb_eq_expected (r : Fin 4) (v u : Fin 5)
    (h : r ≠ 0 ∨ v = 0 ∨ v = 1 ∨ v = 4) :
    tenCopyCondProb a0 b0 (roleIndex r) u v =
      (lookupOut (expectedOut r v) u : ℝ) / (D0Nat : ℝ) ^ 9 := by
  have hD : (D0Nat : ℝ) ^ 9 ≠ 0 := pow_ne_zero 9 (by norm_num [D0Nat])
  rw [eq_div_iff hD, mul_comm, ← lookupOut_runCond_eq]
  congr 2
  fin_cases r
  · rcases h with hne | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact dp_C_0
    · exact dp_C_1
    · exact dp_C_4
  · fin_cases v
    · exact dp_U0_0
    · exact dp_U0_1
    · exact dp_U0_2
    · exact dp_U0_3
    · exact dp_U0_4
  · fin_cases v
    · exact dp_V0_0
    · exact dp_V0_1
    · exact dp_V0_2
    · exact dp_V0_3
    · exact dp_V0_4
  · fin_cases v
    · exact dp_W0_0
    · exact dp_W0_1
    · exact dp_W0_2
    · exact dp_W0_3
    · exact dp_W0_4

/-- **Transfer matrix approximation at the rational center**: every entry of the four
representative transfer matrices `H_C, H_{U₀}, H_{V₀}, H_{W₀}` at `(a₀, b₀)` lies within
`5 · 10⁻⁷` of the displayed matrix `K_r`. -/
theorem abs_tenCopyMat_a0_b0_sub_K_le (r u v : Fin 4) :
    |tenCopyMat a0 b0 (roleIndex r) u v - KMat r u v| ≤ 1 / (2 * (10 ^ 6 : ℝ)) := by
  -- Reduce `C` columns `v = 1, 2` (`Fin 5` states `2, 3`) to column `v = 0` (`Fin 5` state `1`)
  -- by cyclic rotation invariance of `C` and `KInt 0`!
  have hcheck : ∀ r u v : Fin 4, (r ≠ 0 ∨ v = 0 ∨ v = 3) →
      2 * ((10 ^ 6 : ℤ) * diffInt r u v - KInt r u v * (D0Nat : ℤ) ^ 9).natAbs ≤
        D0Nat ^ 9 := by
    intro r' u' v' hr'
    have h0 := checkAllK_eq_true
    unfold checkAllK at h0
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      decide_eq_true_eq] at h0
    fin_cases r'
    · rcases hr' with hne | rfl | rfl
      · exact absurd rfl hne
      · exact (h0 u').1.1
      · exact (h0 u').1.2
    · exact ((h0 u').2 v').1.1
    · exact ((h0 u').2 v').1.2
    · exact ((h0 u').2 v').2
  have hmain : ∀ r u v : Fin 4, (r ≠ 0 ∨ v = 0 ∨ v = 3) →
      |tenCopyMat a0 b0 (roleIndex r) u v - KMat r u v| ≤ 1 / (2 * (10 ^ 6 : ℝ)) := by
    intro r' u' v' hr'
    have hr5 : r' ≠ 0 ∨ v'.succ = 0 ∨ v'.succ = 1 ∨ v'.succ = 4 := by
      rcases hr' with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h1 := tenCopyCondProb_eq_expected r' v'.succ u'.succ hr5
    have h0 := tenCopyCondProb_eq_expected r' 0 u'.succ (Or.inr (Or.inl rfl))
    have hbd : (2 : ℝ) * |(10 ^ 6 : ℝ) * (diffInt r' u' v' : ℝ) -
        (KInt r' u' v' : ℝ) * (D0Nat : ℝ) ^ 9| ≤ (D0Nat : ℝ) ^ 9 := by
      have hnat : ((2 * ((10 ^ 6 : ℤ) * diffInt r' u' v' -
          KInt r' u' v' * (D0Nat : ℤ) ^ 9).natAbs : ℕ) : ℝ) ≤
          ((D0Nat ^ 9 : ℕ) : ℝ) := by
        exact_mod_cast hcheck r' u' v' hr'
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs] at hnat
      push_cast at hnat
      simpa [show (1000000 : ℝ) = 10 ^ 6 by norm_num] using hnat
    rw [tenCopyMat, h1, h0, KMat]
    have hD0 : (0 : ℝ) < (D0Nat : ℝ) := by norm_num [D0Nat]
    have hD : (0 : ℝ) < (D0Nat : ℝ) ^ 9 := pow_pos hD0 9
    have h10 : (0 : ℝ) < (10 ^ 6 : ℝ) := by norm_num
    have hdiff : ((lookupOut (expectedOut r' v'.succ) u'.succ : ℝ) / (D0Nat : ℝ) ^ 9 -
        (lookupOut (expectedOut r' 0) u'.succ : ℝ) / (D0Nat : ℝ) ^ 9) -
        (KInt r' u' v' : ℝ) / (10 ^ 6 : ℝ) =
        ((10 ^ 6 : ℝ) * (diffInt r' u' v' : ℝ) - (KInt r' u' v' : ℝ) * (D0Nat : ℝ) ^ 9) /
          ((10 ^ 6 : ℝ) * (D0Nat : ℝ) ^ 9) := by
      simp only [diffInt, Int.cast_sub, Int.cast_natCast]
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos h10 hD),
      div_le_div_iff₀ (mul_pos h10 hD) (by positivity)]
    linarith
  by_cases hr : r = 0
  · subst hr
    have hKrot : ∀ u' v' : Fin 4, KInt 0 (rot4 u') (rot4 v') = KInt 0 u' v' := by decide
    fin_cases v
    · exact hmain 0 u 0 (Or.inr (Or.inl rfl))
    · have := hmain 0 (rot4.symm u) 0 (Or.inr (Or.inl rfl))
      have hH := tenCopyMat_rot_zero a0 b0 (rot4.symm u) 0
      have hK := hKrot (rot4.symm u) 0
      have h01 : rot4 0 = 1 := rfl
      rw [Equiv.apply_symm_apply, h01] at hH hK
      simpa [roleIndex, KMat, hH, hK] using this
    · have := hmain 0 (rot4.symm (rot4.symm u)) 0 (Or.inr (Or.inl rfl))
      have hH1 := tenCopyMat_rot_zero a0 b0 (rot4.symm (rot4.symm u)) 0
      have hH2 := tenCopyMat_rot_zero a0 b0 (rot4.symm u) 1
      have hK1 := hKrot (rot4.symm (rot4.symm u)) 0
      have hK2 := hKrot (rot4.symm u) 1
      have h01 : rot4 0 = 1 := rfl
      have h12 : rot4 1 = 2 := rfl
      rw [Equiv.apply_symm_apply, h01] at hH1 hK1
      rw [Equiv.apply_symm_apply, h12] at hH2 hK2
      rw [hH1] at hH2; rw [hK1] at hK2
      simpa [roleIndex, KMat, hH2, hK2] using this
    · exact hmain 0 u 3 (Or.inr (Or.inr rfl))
  · exact hmain r u v (Or.inl hr)

/-- **Approximate fixed point in `a`**: `|F_a(a₀, b₀) - a₀| ≤ 10⁻¹¹`. -/
theorem abs_tenCopyProb_a0_sub_le : |tenCopyProb a0 b0 4 - a0| ≤ (10 : ℝ) ^ (-11 : ℤ) := by
  have hc := checkFixedCenter_eq_true
  unfold checkFixedCenter at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hA1 : a0Nat * D0Nat ^ 9 ≤
      b0Nat * lookupOut outCState0 4 + 3 * c0Nat * lookupOut outCState1 4 +
        a0Nat * lookupOut outCState4 4 + D0Nat ^ 9 := hc.1.1.1.1
  have hA2 : b0Nat * lookupOut outCState0 4 + 3 * c0Nat * lookupOut outCState1 4 +
      a0Nat * lookupOut outCState4 4 ≤ a0Nat * D0Nat ^ 9 + D0Nat ^ 9 := hc.1.1.1.2
  have hprob : tenCopyProb a0 b0 4 =
      ((b0Nat * lookupOut outCState0 4 + 3 * c0Nat * lookupOut outCState1 4 +
        a0Nat * lookupOut outCState4 4 : ℕ) : ℝ) / (D0Nat : ℝ) ^ 10 := by
    rw [tenCopyProb_eq_sum_condProb a0 b0 0 4, Fin.sum_univ_five]
    have hc2 : tenCopyCondProb a0 b0 0 4 2 = tenCopyCondProb a0 b0 0 4 1 := by
      have := tenCopyCondProb_rot a0 b0 0 4 1
      simpa [rot10, rot5] using this
    have hc3 : tenCopyCondProb a0 b0 0 4 3 = tenCopyCondProb a0 b0 0 4 2 := by
      have := tenCopyCondProb_rot a0 b0 0 4 2
      simpa [rot10, rot5] using this
    rw [hc3, hc2]
    have h0 := tenCopyCondProb_eq_expected 0 0 4 (Or.inr (Or.inl rfl))
    have h1 := tenCopyCondProb_eq_expected 0 1 4 (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := tenCopyCondProb_eq_expected 0 4 4 (Or.inr (Or.inr (Or.inr rfl)))
    simp only [roleIndex, expectedOut] at h0 h1 h4
    rw [h0, h1, h4, symThreeWeight_a0_b0 0, symThreeWeight_a0_b0 1, symThreeWeight_a0_b0 2,
      symThreeWeight_a0_b0 3, symThreeWeight_a0_b0 4]
    simp only [centerWeightNat]
    push_cast
    ring
  rw [hprob, a0]
  push_cast
  have h1r : ((a0Nat * D0Nat ^ 9 : ℕ) : ℝ) ≤
      ((b0Nat * lookupOut outCState0 4 + 3 * c0Nat * lookupOut outCState1 4 +
        a0Nat * lookupOut outCState4 4 + D0Nat ^ 9 : ℕ) : ℝ) := by exact_mod_cast hA1
  have h2r : ((b0Nat * lookupOut outCState0 4 + 3 * c0Nat * lookupOut outCState1 4 +
      a0Nat * lookupOut outCState4 4 : ℕ) : ℝ) ≤
      ((a0Nat * D0Nat ^ 9 + D0Nat ^ 9 : ℕ) : ℝ) := by exact_mod_cast hA2
  push_cast at h1r h2r
  have hD0 : (0 : ℝ) < (D0Nat : ℝ) := by norm_num [D0Nat]
  have hD9 : (0 : ℝ) < (D0Nat : ℝ) ^ 9 := pow_pos hD0 9
  have hD10 : (0 : ℝ) < (D0Nat : ℝ) ^ 10 := pow_pos hD0 10
  have hD10_eq : (D0Nat : ℝ) ^ 10 = (D0Nat : ℝ) * (D0Nat : ℝ) ^ 9 := by ring
  have hpow : (10 : ℝ) ^ (-11 : ℤ) = (D0Nat : ℝ) ^ 9 / (D0Nat : ℝ) ^ 10 := by
    rw [hD10_eq, mul_comm (D0Nat : ℝ), div_mul_eq_div_div, div_self hD9.ne', one_div, zpow_neg]
    norm_num [D0Nat]
  have ha : (a0Nat : ℝ) / (D0Nat : ℝ) =
      (a0Nat : ℝ) * (D0Nat : ℝ) ^ 9 / (D0Nat : ℝ) ^ 10 := by
    rw [hD10_eq, mul_div_mul_right _ _ hD9.ne']
  rw [hpow, ha, abs_le]
  constructor
  · have hle : (a0Nat : ℝ) * (D0Nat : ℝ) ^ 9 - (D0Nat : ℝ) ^ 9 ≤
        (b0Nat : ℝ) * (lookupOut outCState0 4 : ℝ) +
          3 * (c0Nat : ℝ) * (lookupOut outCState1 4 : ℝ) +
          (a0Nat : ℝ) * (lookupOut outCState4 4 : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hD10.le
    rw [sub_div] at hdiv
    linarith
  · rw [sub_le_iff_le_add, ← add_div]
    have h2r' : (b0Nat : ℝ) * (lookupOut outCState0 4 : ℝ) +
        3 * (c0Nat : ℝ) * (lookupOut outCState1 4 : ℝ) +
        (a0Nat : ℝ) * (lookupOut outCState4 4 : ℝ) ≤
        (D0Nat : ℝ) ^ 9 + (a0Nat : ℝ) * (D0Nat : ℝ) ^ 9 := by linarith
    exact div_le_div_of_nonneg_right h2r' hD10.le

/-- **Approximate fixed point in `b`**: `|F_b(a₀, b₀) - b₀| ≤ 10⁻¹¹`. -/
theorem abs_tenCopyProb_b0_sub_le : |tenCopyProb a0 b0 0 - b0| ≤ (10 : ℝ) ^ (-11 : ℤ) := by
  have hc := checkFixedCenter_eq_true
  unfold checkFixedCenter at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hB1 : b0Nat * D0Nat ^ 9 ≤
      b0Nat * lookupOut outCState0 0 + 3 * c0Nat * lookupOut outCState1 0 +
        a0Nat * lookupOut outCState4 0 + D0Nat ^ 9 := hc.1.1.2
  have hB2 : b0Nat * lookupOut outCState0 0 + 3 * c0Nat * lookupOut outCState1 0 +
      a0Nat * lookupOut outCState4 0 ≤ b0Nat * D0Nat ^ 9 + D0Nat ^ 9 := hc.1.2
  have hprob : tenCopyProb a0 b0 0 =
      ((b0Nat * lookupOut outCState0 0 + 3 * c0Nat * lookupOut outCState1 0 +
        a0Nat * lookupOut outCState4 0 : ℕ) : ℝ) / (D0Nat : ℝ) ^ 10 := by
    rw [tenCopyProb_eq_sum_condProb a0 b0 0 0, Fin.sum_univ_five]
    have hc2 : tenCopyCondProb a0 b0 0 0 2 = tenCopyCondProb a0 b0 0 0 1 := by
      have := tenCopyCondProb_rot a0 b0 0 0 1
      simpa [rot10, rot5] using this
    have hc3 : tenCopyCondProb a0 b0 0 0 3 = tenCopyCondProb a0 b0 0 0 2 := by
      have := tenCopyCondProb_rot a0 b0 0 0 2
      simpa [rot10, rot5] using this
    rw [hc3, hc2]
    have h0 := tenCopyCondProb_eq_expected 0 0 0 (Or.inr (Or.inl rfl))
    have h1 := tenCopyCondProb_eq_expected 0 1 0 (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := tenCopyCondProb_eq_expected 0 4 0 (Or.inr (Or.inr (Or.inr rfl)))
    simp only [roleIndex, expectedOut] at h0 h1 h4
    rw [h0, h1, h4, symThreeWeight_a0_b0 0, symThreeWeight_a0_b0 1, symThreeWeight_a0_b0 2,
      symThreeWeight_a0_b0 3, symThreeWeight_a0_b0 4]
    simp only [centerWeightNat]
    push_cast
    ring
  rw [hprob, b0]
  push_cast
  have h1r : ((b0Nat * D0Nat ^ 9 : ℕ) : ℝ) ≤
      ((b0Nat * lookupOut outCState0 0 + 3 * c0Nat * lookupOut outCState1 0 +
        a0Nat * lookupOut outCState4 0 + D0Nat ^ 9 : ℕ) : ℝ) := by exact_mod_cast hB1
  have h2r : ((b0Nat * lookupOut outCState0 0 + 3 * c0Nat * lookupOut outCState1 0 +
      a0Nat * lookupOut outCState4 0 : ℕ) : ℝ) ≤
      ((b0Nat * D0Nat ^ 9 + D0Nat ^ 9 : ℕ) : ℝ) := by exact_mod_cast hB2
  push_cast at h1r h2r
  have hD0 : (0 : ℝ) < (D0Nat : ℝ) := by norm_num [D0Nat]
  have hD9 : (0 : ℝ) < (D0Nat : ℝ) ^ 9 := pow_pos hD0 9
  have hD10 : (0 : ℝ) < (D0Nat : ℝ) ^ 10 := pow_pos hD0 10
  have hD10_eq : (D0Nat : ℝ) ^ 10 = (D0Nat : ℝ) * (D0Nat : ℝ) ^ 9 := by ring
  have hpow : (10 : ℝ) ^ (-11 : ℤ) = (D0Nat : ℝ) ^ 9 / (D0Nat : ℝ) ^ 10 := by
    rw [hD10_eq, mul_comm (D0Nat : ℝ), div_mul_eq_div_div, div_self hD9.ne', one_div, zpow_neg]
    norm_num [D0Nat]
  have hb : (b0Nat : ℝ) / (D0Nat : ℝ) =
      (b0Nat : ℝ) * (D0Nat : ℝ) ^ 9 / (D0Nat : ℝ) ^ 10 := by
    rw [hD10_eq, mul_div_mul_right _ _ hD9.ne']
  rw [hpow, hb, abs_le]
  constructor
  · have hle : (b0Nat : ℝ) * (D0Nat : ℝ) ^ 9 - (D0Nat : ℝ) ^ 9 ≤
        (b0Nat : ℝ) * (lookupOut outCState0 0 : ℝ) +
          3 * (c0Nat : ℝ) * (lookupOut outCState1 0 : ℝ) +
          (a0Nat : ℝ) * (lookupOut outCState4 0 : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hD10.le
    rw [sub_div] at hdiv
    linarith
  · rw [sub_le_iff_le_add, ← add_div]
    have h2r' : (b0Nat : ℝ) * (lookupOut outCState0 0 : ℝ) +
        3 * (c0Nat : ℝ) * (lookupOut outCState1 0 : ℝ) +
        (a0Nat : ℝ) * (lookupOut outCState4 0 : ℝ) ≤
        (D0Nat : ℝ) ^ 9 + (b0Nat : ℝ) * (D0Nat : ℝ) ^ 9 := by linarith
    exact div_le_div_of_nonneg_right h2r' hD10.le

end Percolation.Influence.LowerBound
