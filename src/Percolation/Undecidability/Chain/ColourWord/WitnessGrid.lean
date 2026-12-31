/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Capacity

/-!
# A six-piece realisation of a proper word

See `GUIDE.md` §10. In each cell just the named channel varies. Its two heights are the
neighbouring midpoints, clipped at the endpoints. The split is in halves in the interior
and in thirds at the ends. Properness ensures monotonicity between cells.
-/

@[expose] public section

namespace Percolation.BondChain

open WordCode Finset

namespace ColourWord

variable {k : ℕ}

/-- An unselected channel stays at the midpoint. -/
theorem height_inactive {w : Fin k → ℕ} {l : Fin k} {i : Fin 4} (hi : w l ≠ i.val + 1)
    (p : Fin 6) : height w l i p = center l := ite_eq_right hi

/-- The two heights bound every channel in a cell. -/
theorem height_bounds (w : Fin k → ℕ) (l : Fin k) (i : Fin 4) (p : Fin 6) :
    height w l i p ∈ Set.Icc (center l - leftSpan l) (center l + rightSpan l) := by
  unfold height
  split_ifs <;> constructor <;> linarith only [(span_pos l).1, (span_pos l).2]

/-- The probability law of the six pieces in a cell of the word. -/
noncomputable def wordCell (w : Fin k → ℕ) (l : Fin k) : Cell 6 where
  wt := fun _ => 1 / 6
  v := height w l
  nn := fun _ => by norm_num
  mass := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  mem := fun i p => ⟨(span_bounds l).1.trans (height_bounds w l i p).1,
    (height_bounds w l i p).2.trans (span_bounds l).2⟩
  mono := by
    intro i p q hpq
    unfold height
    split_ifs <;> first | exact le_rfl | omega | linarith only [(span_pos l).1, (span_pos l).2]

/-- Adjacent cells cannot both use the same channel. -/
theorem ordered_wordCell {w : Fin k → ℕ} (hw : IsProperWord w) : OrderedCells (wordCell w) := by
  intro l m hlm i p q
  change height w l i p ≤ height w m i q
  have hleft := (height_bounds w l i p).2
  have hright := (height_bounds w m i q).1
  by_cases h : l.val + 1 = m.val
  · obtain ⟨ha, hb⟩ := adjacent h
    have hne : w l ≠ w m := by
      have h' := hw.2 l.val (by omega)
      rwa [show (⟨l.val + 1, by omega⟩ : Fin k) = m from Fin.ext h] at h'
    by_cases hi : w l = i.val + 1
    · rw [height_inactive (show w m ≠ i.val + 1 from fun h => hne (hi.trans h.symm))]
      exact hleft.trans_eq ha
    · rw [height_inactive hi]
      exact hb.symm.le.trans hright
  · have hm : l.val + 2 ≤ m.val := by omega
    have hm' : (l.val : ℝ) + 2 ≤ m.val := by exact_mod_cast hm
    refine hleft.trans (le_trans ?_ hright)
    rw [rightSpan, leftSpan, ite_eq_right (show l.val + 1 ≠ k by omega),
      ite_eq_right (show m.val ≠ 0 by omega), center, center]
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hm']) (by positivity)

private theorem six_average (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) (x y : ℝ) :
    lawExp (fun _ : Fin 6 => (1 / 6 : ℝ)) (fun p => if p.val < r then x else y) =
      (r * x + (6 - r) * y) / 6 := by
  rw [lawExp_apply, Fin.sum_univ_six]
  rcases hr with rfl | rfl | rfl <;> norm_num <;> ring

private theorem split_cases (l : Fin k) : splitAt l = 2 ∨ splitAt l = 3 ∨ splitAt l = 4 := by
  unfold splitAt
  split_ifs <;> simp

/-- Every channel in every cell has the prescribed mean. -/
theorem wordCell_mean (hk : 4 ≤ k) (w : Fin k → ℕ) (l : Fin k) (i : Fin 4) :
    (wordCell w l).mean i = center l := by
  by_cases hi : w l = i.val + 1
  · change lawExp (fun _ : Fin 6 => (1 / 6 : ℝ)) (height w l i) = _
    unfold height
    simp only [hi, ite_true]
    rw [six_average _ (split_cases l)]
    unfold splitAt leftSpan rightSpan
    split_ifs <;> first | omega | push_cast; ring
  · have he : (wordCell w l).v i = fun _ => center l := funext (height_inactive hi)
    rw [Cell.mean, he, Cell.avg_const]

private theorem active_rise {w : Fin k → ℕ} {l : Fin k} {i : Fin 4} (hi : w l = i.val + 1)
    (p q : Fin 6) : (wordCell w l).rise i p q =
      if p.val < splitAt l then (if q.val < splitAt l then 0 else leftSpan l + rightSpan l)
      else 0 := by
  change max (height w l i q - height w l i p) 0 = _
  simp only [height, hi, ite_true]
  split_ifs <;> try simp only [sub_self, max_self]
  · rw [max_eq_right (by linarith only [(span_pos l).1, (span_pos l).2])]
  · rw [max_eq_left (by linarith only [(span_pos l).1, (span_pos l).2])]; ring

/-- The diagonal increment equals the letter signal, including the two end weights. -/
theorem wordCell_inc (hk : 4 ≤ k) (w : Fin k → ℕ) (l : Fin k) (i : Fin 4) :
    (wordCell w l).inc i = signal w i l := by
  rw [signal]
  by_cases hi : w l = i.val + 1
  · rw [ite_eq_left hi, Cell.inc]
    have hinner (p) : lawExp (wordCell w l).wt ((wordCell w l).rise i p) =
        if p.val < splitAt l then
          ((splitAt l : ℝ) * 0 + (6 - splitAt l) * (leftSpan l + rightSpan l)) / 6 else 0 := by
      rw [show (wordCell w l).rise i p = _ from funext (active_rise hi p)]
      by_cases hp : p.val < splitAt l
      · simp only [hp, ite_true]
        exact six_average _ (split_cases l) _ _
      · simp only [hp, ite_false, Cell.avg_const]
    simp_rw [hinner]
    change lawExp (fun _ : Fin 6 => (1 / 6 : ℝ)) _ = _
    rw [six_average _ (split_cases l)]
    unfold capacity wordWeight splitAt leftSpan rightSpan
    split_ifs <;> first | omega | push_cast; ring
  · have he : (wordCell w l).v i = fun _ => center l := funext (height_inactive hi)
    have hr (p) : (wordCell w l).rise i p = fun _ => 0 := by
      funext q; simp only [Cell.rise, he, sub_self, max_self]
    simp only [Cell.inc, hr, Cell.avg_const, hi, ite_false]

/-- In the ideal cell the near-constant estimates hold with zero error. -/
theorem wordCell_near (hk : 4 ≤ k) (w : Fin k → ℕ) (l : Fin k) :
    (wordCell w l).Near (center l) 0 := by
  refine ⟨center_mem _, le_rfl, fun i => by rw [wordCell_mean hk, sub_self, abs_zero], ?_⟩
  intro i j hij
  rw [wordCell_inc hk, wordCell_inc hk, signal, signal]
  by_cases h : w l = i.val + 1
  · exact .inr (le_of_eq (ite_eq_right (show w l ≠ j.val + 1 by omega)))
  · exact .inl (le_of_eq (ite_eq_right h))

end ColourWord

open ColourWord

/-- The array stays within the unit interval even without properness. -/
theorem colourWordGrid_mem_Icc {k : ℕ} (w : Fin k → ℕ) (i : Fin 4) (r : Fin (6 * k)) :
    colourWordGrid w i r ∈ Set.Icc (0 : ℝ) 1 :=
  (wordCell w ⟨r.val / 6, by omega⟩).mem i ⟨r.val % 6, by omega⟩

/-- The equal-grid witness is nondecreasing for every proper word. -/
theorem colourWordGrid_monotone {k : ℕ} {w : Fin k → ℕ} (hw : IsProperWord w) (i : Fin 4) :
    Monotone (colourWordGrid w i) := by
  intro p q hpq
  let l : Fin k := ⟨p.val / 6, by omega⟩
  let m : Fin k := ⟨q.val / 6, by omega⟩
  let r : Fin 6 := ⟨p.val % 6, by omega⟩
  let t : Fin 6 := ⟨q.val % 6, by omega⟩
  change (wordCell w l).v i r ≤ (wordCell w m).v i t
  rcases lt_or_eq_of_le (show l ≤ m from Nat.div_le_div_right hpq) with hl | hl
  · exact ordered_wordCell hw l m hl i r t
  · have hrt : r ≤ t := by
      have h' : p.val / 6 = q.val / 6 := congrArg Fin.val hl
      rw [Fin.le_def]; dsimp [r, t]; omega
    rw [hl]
    exact (wordCell w m).mono i hrt

namespace ColourWord

/-- The step profiles of the six-piece array. -/
noncomputable def wordProfiles {k : ℕ} (w : Fin k → ℕ) (i : Fin 4) :=
  stepProfileOfDiscrete (fun _ : Fin (6 * k) => ((6 * k : ℕ) : ℝ)⁻¹) (colourWordGrid w i)

/-- The weights of the six-piece array are normalised. -/
theorem uniform_mass {k : ℕ} (hk : 0 < k) :
    (∑ _ : Fin (6 * k), ((6 * k : ℕ) : ℝ)⁻¹) = 1 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

private theorem cum_uniform {n : ℕ} {r : ℕ} (hr : r ≤ n) :
    cumWeight (fun _ : Fin n => (n : ℝ)⁻¹) r = r / (n : ℝ) := by
  induction r with
  | zero => rw [cumWeight_zero, Nat.cast_zero, zero_div]
  | succ r ih =>
    rw [cumWeight_succ _ (⟨r, hr⟩ : Fin n), ih (by omega), Nat.cast_succ]; ring

/-- The uniform discrete lift has precisely the conditional laws of the six-piece cells. -/
theorem represents_word {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) :
    Represents (wordCell w) (wordProfiles w) := by
  intro l F
  let u (r : ℕ) : ℝ := ((6 * l.val + r : ℕ) : ℝ) / ((6 * k : ℕ) : ℝ)
  let g (t : ℝ) := F fun i => wordProfiles w i t
  let z (r : Fin 6) := F fun i => height w l i r
  have h0 : u 0 = cut l.castSucc := by simp [u, cut, mul_div_mul_left]
  have h6 : u 6 = cut l.succ := by
    simp only [u, cut, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hle (r : ℕ) : u r ≤ u (r + 1) := by unfold u; gcongr; omega
  have hc (r : Fin 6) (t) (ht : t ∈ Set.Ioo (u r.val) (u (r.val + 1))) : g t = z r := by
    let p : Fin (6 * k) := ⟨6 * l.val + r.val, by omega⟩
    apply congrArg F
    funext i
    have h₁ : cumWeight (fun _ : Fin (6 * k) => ((6 * k : ℕ) : ℝ)⁻¹) p.val ≤ t := by
      rw [cum_uniform p.isLt.le]; exact ht.1.le
    have h₂ : t < cumWeight (fun _ : Fin (6 * k) => ((6 * k : ℕ) : ℝ)⁻¹) (p.val + 1) := by
      rw [cum_uniform p.isLt, Nat.succ_eq_add_one,
        show p.val + 1 = 6 * l.val + (r.val + 1) from Nat.add_assoc ..]
      exact ht.2
    rw [wordProfiles, stepProfileOfDiscrete_eq_of_mem_Ico (fun _ => by positivity)
      (uniform_mass hk) h₁ h₂, colourWordGrid]
    exact congrArg₂ (fun a b => height w a i b) (Fin.ext (by dsimp [p]; omega))
      (Fin.ext (by dsimp [p]; omega))
  have hi (r : ℕ) (hr : r < 6) := grid_intervalIntegrable_of_const (hle r) (hc ⟨r, hr⟩)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := u) hi
  rw [h0, h6, ← Fin.sum_univ_eq_sum_range] at hsum
  change (k : ℝ) * (∫ t in cut l.castSucc..cut l.succ, g t) = ∑ r, 1 / 6 * z r
  rw [← hsum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [grid_integral_of_const (hle r.val) (hc r)]
  simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

end ColourWord

end Percolation.BondChain
