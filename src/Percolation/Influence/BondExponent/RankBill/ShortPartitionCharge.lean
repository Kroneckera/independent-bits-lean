/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Reach
public import Percolation.Influence.BondExponent.Scan.Defs

/-!
# Charging a partition at the short-step threshold

Count initial classes rather than vertices. Charge each block its size capped at `s + 1`,
charging the full cap for a terminal block. Coarsening decreases the total cost. When only
reached blocks merge, the deficit from the cap is unchanged, so each lost class saves exactly
`s + 1`. See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.BondExponent.Short

variable {V E : Type*} [Fintype V] (π : Setoid V) (a b : V) (s : ℝ)

open Classical in
/-- One initial class's share of the capped rank of a nonterminal component. -/
noncomputable def share (S : Finset V) : ℝ :=
  let y := Clock.scanEqvClassCard π S - 1
  if a ∉ S ∧ b ∉ S then min (y : ℝ) s / (y + 1 : ℝ) else 0

open Classical in
/-- Formula for the deduction seen by a scan of `S`. -/
theorem share_apply (S : Finset V) : share π a b s S =
    let y := Clock.scanEqvClassCard π S - 1
    if a ∉ S ∧ b ∉ S then min (y : ℝ) s / (y + 1 : ℝ) else 0 := rfl

/-- For nonnegative threshold the deduction can be used as a nonnegative scan payoff. -/
theorem share_nonneg (hs : 0 ≤ s) (S : Finset V) : 0 ≤ share π a b s S := by
  rw [share_apply]
  dsimp only
  split <;> positivity

open Classical in
/-- Capped ranks of all nonterminal components, distributed among their initial classes. -/
noncomputable def deduction (G : Network V E) (π : Setoid V) (a b : V) (s : ℝ)
    (O : E → Bool) : ℝ :=
  ∑ q : Quotient π, share π a b s (univ.filter fun w => (π ⊔ G.conn O) q.out w)

open Classical in
/-- The deduction is a sum of component payoffs, one for each starting class. -/
theorem deduction_apply (G : Network V E) (O : E → Bool) : deduction G π a b s O =
    ∑ q : Quotient π, share π a b s (univ.filter fun w => (π ⊔ G.conn O) q.out w) := rfl

private noncomputable def proj (P Q : Setoid V) (c : Quotient P) : Quotient Q :=
  Quotient.mk Q c.out

omit [Fintype V] in
private theorem proj_mk {P Q : Setoid V} (h : P ≤ Q) (v : V) :
    proj P Q (Quotient.mk P v) = Quotient.mk Q v := Quotient.sound (h (Quotient.mk_out v))

open Classical in
private noncomputable def width (P : Setoid V) (c : Quotient P) : ℕ :=
  #{q : Quotient π | proj π P q = c}

private theorem width_pos {P : Setoid V} (h : π ≤ P) (c : Quotient P) :
    0 < width π P c := by
  classical
  exact card_pos.mpr ⟨Quotient.mk π c.out,
    mem_filter.mpr ⟨mem_univ _, (proj_mk h _).trans c.out_eq⟩⟩

open Classical in
private theorem width_mk (P : Setoid V) (v : V) :
    width π P (Quotient.mk P v) = #{q : Quotient π | P v q.out} := by
  unfold width proj
  congr 1
  ext q
  simp only [mem_filter, Quotient.eq, P.comm' (x := q.out)]

open Classical in
private theorem sum_width {P Q : Setoid V} (h : P ≤ Q) (c : Quotient Q) :
    ∑ d : Quotient P with proj P Q d = c, (width π P d : ℝ) = width π Q c := by
  suffices ∑ d : Quotient P with proj P Q d = c, width π P d = width π Q c by
    exact_mod_cast this
  symm
  let A := univ.filter fun q : Quotient π => proj π Q q = c
  have hp (q : Quotient π) : proj P Q (proj π P q) = proj π Q q := proj_mk h _
  have hm : (A : Set (Quotient π)).MapsTo (proj π P)
      (univ.filter fun d => proj P Q d = c) := fun q hq =>
    mem_filter.mpr ⟨mem_univ _, (hp q).trans (mem_filter.mp hq).2⟩
  refine (card_eq_sum_card_fiberwise hm).trans (sum_congr rfl fun d hd => ?_)
  unfold width
  apply congrArg card
  ext q
  simp only [A, mem_filter, mem_univ, true_and]
  exact and_iff_right_of_imp fun he => (hp q).symm.trans ((congrArg (proj P Q) he).trans
    (mem_filter.mp hd).2)

open Classical in
private theorem distribute {P : Setoid V} (h : π ≤ P) (f : Quotient P → ℝ) :
    ∑ q : Quotient π, f (proj π P q) / width π P (proj π P q) = ∑ c, f c := by
  rw [← sum_fiberwise univ (proj π P)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl (g := fun _ => f c / width π P c) (fun q hq => by
    rw [(mem_filter.mp hq).2]), sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (width_pos π h c).ne')

open Classical in
private noncomputable def cost (P : Setoid V) (c : Quotient P) : ℝ :=
  if c = Quotient.mk P a ∨ c = Quotient.mk P b then s + 1
  else min (width π P c : ℝ) (s + 1)

open Classical in
private noncomputable def total (P : Setoid V) : ℝ := ∑ c, cost π a b s P c

private theorem cost_le_cap (P : Setoid V) (c : Quotient P) : cost π a b s P c ≤ s + 1 := by
  classical
  unfold cost
  split
  · exact le_rfl
  · exact min_le_right ..

private theorem total_anti (hs : 0 ≤ s) {P Q : Setoid V} (h : P ≤ Q) :
    total π a b s Q ≤ total π a b s P := by
  classical
  unfold total
  rw [← sum_fiberwise univ (proj P Q) (cost π a b s P)]
  refine sum_le_sum fun c _ => ?_
  by_cases hex : ∃ d, proj P Q d = c ∧ cost π a b s P d = s + 1
  · obtain ⟨d, hd, hc⟩ := hex
    refine (cost_le_cap π a b s Q c).trans (hc.ge.trans ?_)
    exact single_le_sum (f := cost π a b s P) (fun x _ => by unfold cost; split <;> positivity)
      (mem_filter.mpr ⟨mem_univ d, hd⟩)
  have hn (d : Quotient P) (hd : proj P Q d = c) : cost π a b s P d ≠ s + 1 :=
    fun he => hex ⟨d, hd, he⟩
  have hc : ¬(c = Quotient.mk Q a ∨ c = Quotient.mk Q b) := by
    rintro (rfl | rfl)
    · exact hn _ (proj_mk h a) (ite_eq_left (.inl rfl))
    · exact hn _ (proj_mk h b) (ite_eq_left (.inr rfl))
  have he : ∀ d ∈ univ.filter (fun d => proj P Q d = c), cost π a b s P d = width π P d := by
    intro d hd
    have hn' := hn d (mem_filter.mp hd).2
    unfold cost at hn' ⊢
    split at hn' <;> rename_i hd'
    · exact (hn' rfl).elim
    rw [ite_eq_right hd', min_eq_left (le_of_not_ge fun he => hn' (min_eq_right he))]
  rw [sum_congr rfl he, sum_width π h, cost, ite_eq_right hc]
  exact min_le_left ..

open Classical in
private theorem sum_width_all (P : Setoid V) :
    ∑ c : Quotient P, (width π P c : ℝ) = Nat.card (Quotient π) := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact_mod_cast (card_eq_sum_card_fiberwise (f := proj π P) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

open Classical in
private theorem sum_rank (G : Network V E) (O : E → Bool) :
    ∑ c, ((width π (π ⊔ G.conn O) c : ℝ) - 1) = openRank G π O := by
  let P := π ⊔ G.conn O
  have h : Function.Surjective (proj π P) := fun c =>
    ⟨Quotient.mk π c.out, (proj_mk (show π ≤ P from le_sup_left) _).trans c.out_eq⟩
  rw [sum_sub_distrib, sum_width_all, sum_const, card_univ, nsmul_eq_mul, mul_one,
    openRank_eq_card, Nat.cast_sub (Nat.card_le_card_of_surjective _ h), Nat.card_eq_fintype_card
      (α := Quotient P)]

open Classical in
private noncomputable def capped (P : Setoid V) (c : Quotient P) : ℝ :=
  if c = Quotient.mk P a ∨ c = Quotient.mk P b then 0 else min ((width π P c : ℝ) - 1) s

open Classical in
private theorem deduction_eq (G : Network V E) (O : E → Bool) :
    deduction G π a b s O = ∑ c, capped π a b s (π ⊔ G.conn O) c := by
  let P := π ⊔ G.conn O
  have h : π ≤ P := le_sup_left
  rw [← distribute π h (capped π a b s P), deduction_apply]
  refine sum_congr rfl fun q _ => ?_
  have hn := width_pos π h (Quotient.mk P q.out)
  rw [width_mk] at hn
  simp only [share, Clock.scanEqvClassCard, capped, proj, width_mk, Quotient.eq, mem_filter,
    mem_univ, true_and, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, ← not_or, P]
  rw [ite_not, ite_div, zero_div]

/-- The nonterminal deduction lies between zero and the total rank. -/
theorem deduction_mem (G : Network V E) (hs : 0 ≤ s) (O : E → Bool) :
    deduction G π a b s O ∈ Set.Icc 0 (openRank G π O : ℝ) := by
  classical
  refine ⟨sum_nonneg fun _ _ => share_nonneg π a b s hs _, ?_⟩
  rw [deduction_eq, ← sum_rank]
  refine sum_le_sum fun c _ => ?_
  unfold capped
  split
  · exact sub_nonneg.mpr (by exact_mod_cast width_pos π (show π ≤ π ⊔ G.conn O from le_sup_left) c)
  · exact min_le_left ..

private theorem total_bounds (G : Network V E) (hs : 0 ≤ s) (O : E → Bool) :
    let P := π ⊔ G.conn O
    let d := deduction G π a b s O
    total π a b s P ∈ Set.Icc ((Nat.card (Quotient P) : ℝ) + d + s)
      (Nat.card (Quotient P) + d + 2 * s) := by
  let P := π ⊔ G.conn O
  classical
  let u (v : V) (c : Quotient P) : ℝ := if c = Quotient.mk P v then s else 0
  have hu (v : V) : ∑ c, u v c = s := by simp [u]
  have h1 : ∑ _ : Quotient P, (1 : ℝ) = Nat.card (Quotient P) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  let bonus (c : Quotient P) : ℝ :=
    if c = Quotient.mk P a ∨ c = Quotient.mk P b then s else 0
  have hcost (c : Quotient P) :
      cost π a b s P c = 1 + capped π a b s P c + bonus c := by
    unfold cost capped bonus
    split
    · rw [add_zero, add_comm]
    · rw [add_zero, add_min, add_sub_cancel, add_comm 1 s]
  have hlo : s ≤ ∑ c, bonus c := by
    rw [← hu a]
    refine sum_le_sum fun c _ => ?_
    unfold u bonus
    split
    · rename_i ha
      exact le_of_eq (ite_eq_left (.inl ha)).symm
    · split <;> positivity
  have hhi : ∑ c, bonus c ≤ 2 * s := by
    refine le_trans (b := ∑ c, (u a c + u b c)) (sum_le_sum fun c _ => ?_) ?_
    · unfold bonus u
      split
      · rename_i hc
        rcases hc with ha | hb
        · rw [ite_eq_left ha]
          exact le_add_of_nonneg_right (by split <;> positivity)
        · rw [ite_eq_left hb]
          exact le_add_of_nonneg_left (by split <;> positivity)
      · exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    · rw [sum_add_distrib, hu, hu, two_mul]
  change total π a b s P ∈ _
  rw [deduction_eq, total, sum_congr rfl (fun c _ => hcost c), sum_add_distrib,
    sum_add_distrib, h1]
  exact ⟨add_le_add_right hlo _, add_le_add_right hhi _⟩

private theorem cost_mk (G : Network V E) (O : E → Bool) (v : V) :
    cost π a b s (π ⊔ G.conn O) (Quotient.mk _ v) = s + 1 ↔ wbReached G π a b O s v := by
  classical
  simp only [cost, width_mk, Quotient.eq, wbReached_iff, wbRank_def]
  split
  · rename_i h
    exact iff_of_true rfl (h.imp_right Or.inl)
  · rename_i h
    rw [min_eq_right_iff, or_assoc.symm, or_iff_right h, le_sub_iff_add_le]

private theorem deficit_eq (G : Network V E) {X Y : E → Bool}
    (hY : ∀ e, Y e = true → wbEdge G π a b X s e) :
    let P := π ⊔ G.conn X
    let Q := π ⊔ G.conn (X ⊔ Y)
    (Nat.card (Quotient P) : ℝ) * (s + 1) - total π a b s P =
      (Nat.card (Quotient Q) : ℝ) * (s + 1) - total π a b s Q := by
  classical
  have hd (P : Setoid V) (h : π ≤ P) :
      (Nat.card (Quotient P) : ℝ) * (s + 1) - total π a b s P =
        ∑ q : Quotient π, (s + 1 - cost π a b s P (proj π P q)) / width π P (proj π P q) := by
    rw [distribute π h (fun c => s + 1 - cost π a b s P c), sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, total]
  dsimp only
  rw [hd _ le_sup_left, hd _ le_sup_left]
  refine sum_congr rfl fun q _ => ?_
  unfold proj
  by_cases hx : wbReached G π a b X s q.out
  · have hy := wbReached_mono G π a b (show X ≤ X ⊔ Y from le_sup_left) le_rfl hx
    rw [(cost_mk π a b s G X _).mpr hx, (cost_mk π a b s G (X ⊔ Y) _).mpr hy,
      sub_self, zero_div, zero_div]
  · simp only [cost, width_mk, Quotient.eq, wb_component_of_not_reached G π a b hx hY]

omit [Fintype V] in
private theorem rank_cast [Finite V] (G : Network V E) (O : E → Bool) :
    (openRank G π O : ℝ) = (Nat.card (Quotient π) : ℝ) - Nat.card (Quotient (π ⊔ G.conn O)) := by
  rw [openRank_eq_card, Nat.cast_sub]
  exact Nat.card_le_card_of_surjective (proj π _) fun c =>
    ⟨Quotient.mk π c.out, (proj_mk (show π ≤ π ⊔ G.conn O from le_sup_left) _).trans c.out_eq⟩

/-- The gain from the initial cut to completion pays for the residual rank. There is at
most one extra terminal component at the cut. No restriction on edge size is needed. -/
theorem rank_charge_le (G : Network V E) (hs : 0 ≤ s) {C X Y : E → Bool} (hC : C ≤ X)
    (hY : ∀ e, Y e = true → wbEdge G π a b X s e) :
    s * openRank G (π ⊔ G.conn X) Y + ((openRank G π C : ℝ) - deduction G π a b s C) ≤
      (openRank G π (X ⊔ Y) : ℝ) - deduction G π a b s (X ⊔ Y) + s := by
  have h := total_anti π a b s hs (sup_le_sup_left (G.conn_mono hC) π)
  have hd := deficit_eq π a b s G hY
  have hc := (total_bounds π a b s G hs C).2
  have hy := (total_bounds π a b s G hs (X ⊔ Y)).1
  have h0 := Nat.cast_nonneg (α := ℝ) (openRank G (π ⊔ G.conn X) Y)
  rw [rank_cast, sup_assoc, ← Network.conn_sup] at h0
  rw [rank_cast, rank_cast, rank_cast, sup_assoc, ← Network.conn_sup, mul_comm s, sub_mul]
  dsimp only at hd hc hy
  simp only [mul_add, mul_one] at hd
  linarith only [h, hd, hc, hy, h0]

end Percolation.Influence.BondExponent.Short
