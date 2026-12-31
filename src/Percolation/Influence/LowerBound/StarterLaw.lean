/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.Center
public import Percolation.Network.CompleteGraph
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The six-vertex hidden network and its outlet law

We compute the probabilities of isolation and full separation from complete-graph laws.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

/-- The complete-graph starter network on `6` hidden vertices and `3` outlets. -/
abbrev starterNet : Network (Fin 6 ⊕ Fin 3) (Sym2 (Fin 6) ⊕ Fin 6 × Fin 3) :=
  completeNetwork (Fin 6) (Fin 3)

/-- The starter edge bias: hidden edges open with probability `p`, spokes closed with `x`. -/
noncomputable def starterBias (p x : ℝ) : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → ℝ :=
  completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x)

/-- Rational evaluation of the complete-graph connectivity recursion. -/
def completeConnQ (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => 1 - ((List.finRange n).map fun i =>
      (n.choose i.val : ℚ) * completeConnQ q (i.val + 1) * q ^ ((i.val + 1) * (n - i.val))).sum

/-- Computable rational `completeSep` for `f(x^k) = 3 x^(2k) - 2 x^(3k)` (`B`) or
`g(x^k) = x^k + x^(2k) - x^(3k)` (`Y`). -/
def completeSepFunQ (q : ℚ) (bf : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((List.finRange (n + 1)).map fun i =>
      (n.choose i.val : ℚ) * completeConnQ q (i.val + 1) * q ^ ((i.val + 1) * (n - i.val)) *
        bf (i.val + 1) * completeSepFunQ q bf (n - i.val)).sum

/-- Exact polynomial `B(p, x) = completeSep (1 - p) (fun _ : Fin 3 => x) 6`. -/
def starterBQ (p x : ℚ) : ℚ :=
  completeSepFunQ (1 - p) (fun k => 3 * x ^ (2 * k) - 2 * x ^ (3 * k)) 6
/-- Real three-outlet all-separated probability `B(p, x)` of the complete-graph starter. -/
noncomputable def starterB (p x : ℝ) : ℝ := completeSep (1 - p) (fun _ : Fin 3 => x) 6

/-- Exact polynomial `Y(p, x) = completeSep (1 - p) ![x, x^2] 6`. -/
def starterYQ (p x : ℚ) : ℚ :=
  completeSepFunQ (1 - p) (fun k => x ^ k + x ^ (2 * k) - x ^ (3 * k)) 6
/-- Real two-block separation probability `Y(p, x)` of the complete-graph starter. -/
noncomputable def starterY (p x : ℝ) : ℝ := completeSep (1 - p) ![x, x ^ 2] 6

/-- Agreement of computable `completeConnQ` with `completeConn`. -/
theorem completeConnQ_eq (q : ℚ) (n : ℕ) : completeConnQ q n = completeConn q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [completeConnQ.eq_1, completeConn.eq_1]
    | succ n =>
      rw [completeConnQ.eq_2, completeConn.eq_2]
      congr 1
      rw [← Fin.sum_univ_def]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (i.val + 1) (by omega)]

/-- Agreement of computable `starterBQ` with `completeSep` in `ℚ`. -/
theorem starterBQ_eq (p x : ℚ) :
    starterBQ p x = completeSep (1 - p) (fun _ : Fin 3 => x) 6 := by
  have hgen : ∀ n : ℕ, completeSepFunQ (1 - p) (fun k => 3 * x ^ (2 * k) - 2 * x ^ (3 * k)) n =
      completeSep (1 - p) (fun _ : Fin 3 => x) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [completeSepFunQ.eq_1, completeSep.eq_1]
      | succ n =>
        rw [completeSepFunQ.eq_2, completeSep.eq_2, ← Fin.sum_univ_def]
        refine sum_congr rfl fun i _ => ?_
        rw [completeConnQ_eq, ih (n - i.val) (by omega)]
        congr 2
        simp only [blockFactor, Fin.sum_univ_three, Fin.prod_univ_three,
          Fintype.card_fin]
        have he0 : (univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
        have he1 : (univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
        have he2 : (univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
        rw [he0, he1, he2]
        simp only [prod_pair (by decide : (1 : Fin 3) ≠ 2),
          prod_pair (by decide : (0 : Fin 3) ≠ 2), prod_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num [pow_mul, sq]
        ring
  exact hgen 6

/-- Agreement of computable `starterYQ` with `completeSep` in `ℚ`. -/
theorem starterYQ_eq (p x : ℚ) :
    starterYQ p x = completeSep (1 - p) ![x, x ^ 2] 6 := by
  have hgen : ∀ n : ℕ, completeSepFunQ (1 - p) (fun k => x ^ k + x ^ (2 * k) - x ^ (3 * k)) n =
      completeSep (1 - p) ![x, x ^ 2] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [completeSepFunQ.eq_1, completeSep.eq_1]
      | succ n =>
        rw [completeSepFunQ.eq_2, completeSep.eq_2, ← Fin.sum_univ_def]
        refine sum_congr rfl fun i _ => ?_
        rw [completeConnQ_eq, ih (n - i.val) (by omega)]
        congr 2
        simp only [blockFactor, Fin.sum_univ_two, Fin.prod_univ_two, Fintype.card_fin]
        have he0 : (univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
        have he1 : (univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
        rw [he0, he1]
        simp only [prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num [pow_mul, pow_succ, sq]
        ring
  exact hgen 6

/-- Explicit step-by-step evaluation of `completeConnQ q k` for `k = 1, ..., 6`. -/
private theorem completeConnQ_eval (q : ℚ) :
    completeConnQ q 1 = 1 ∧
    completeConnQ q 2 = 1 - q ∧
    completeConnQ q 3 = 1 - (q ^ 2 + 2 * completeConnQ q 2 * q ^ 2) ∧
    completeConnQ q 4 = 1 - (q ^ 3 + 3 * completeConnQ q 2 * q ^ 4 +
      3 * completeConnQ q 3 * q ^ 3) ∧
    completeConnQ q 5 = 1 - (q ^ 4 + 4 * completeConnQ q 2 * q ^ 6 +
      6 * completeConnQ q 3 * q ^ 6 + 4 * completeConnQ q 4 * q ^ 4) ∧
    completeConnQ q 6 = 1 - (q ^ 5 + 5 * completeConnQ q 2 * q ^ 8 +
      10 * completeConnQ q 3 * q ^ 9 + 10 * completeConnQ q 4 * q ^ 8 +
      5 * completeConnQ q 5 * q ^ 5) := by
  have c1 : completeConnQ q 1 = 1 := by
    rw [completeConnQ.eq_2]; simp
  have c2 : completeConnQ q 2 = 1 - q := by
    rw [completeConnQ.eq_2, List.finRange_succ]; simp [c1]
  refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩ <;>
  · conv_lhs => rw [completeConnQ.eq_2]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_succ, c1, add_assoc]
    norm_num [Nat.choose]

/-- Explicit step-by-step evaluation of `completeSepFunQ q bf k` for `k = 0, ..., 6`. -/
private theorem completeSepFunQ_eval (q : ℚ) (bf : ℕ → ℚ) :
    completeSepFunQ q bf 0 = 1 ∧
    completeSepFunQ q bf 1 = bf 1 ∧
    completeSepFunQ q bf 2 = q * bf 1 * completeSepFunQ q bf 1 +
      completeConnQ q 2 * bf 2 ∧
    completeSepFunQ q bf 3 = q ^ 2 * bf 1 * completeSepFunQ q bf 2 +
      2 * completeConnQ q 2 * q ^ 2 * bf 2 * completeSepFunQ q bf 1 +
      completeConnQ q 3 * bf 3 ∧
    completeSepFunQ q bf 4 = q ^ 3 * bf 1 * completeSepFunQ q bf 3 +
      3 * completeConnQ q 2 * q ^ 4 * bf 2 * completeSepFunQ q bf 2 +
      3 * completeConnQ q 3 * q ^ 3 * bf 3 * completeSepFunQ q bf 1 +
      completeConnQ q 4 * bf 4 ∧
    completeSepFunQ q bf 5 = q ^ 4 * bf 1 * completeSepFunQ q bf 4 +
      4 * completeConnQ q 2 * q ^ 6 * bf 2 * completeSepFunQ q bf 3 +
      6 * completeConnQ q 3 * q ^ 6 * bf 3 * completeSepFunQ q bf 2 +
      4 * completeConnQ q 4 * q ^ 4 * bf 4 * completeSepFunQ q bf 1 +
      completeConnQ q 5 * bf 5 ∧
    completeSepFunQ q bf 6 = q ^ 5 * bf 1 * completeSepFunQ q bf 5 +
      5 * completeConnQ q 2 * q ^ 8 * bf 2 * completeSepFunQ q bf 4 +
      10 * completeConnQ q 3 * q ^ 9 * bf 3 * completeSepFunQ q bf 3 +
      10 * completeConnQ q 4 * q ^ 8 * bf 4 * completeSepFunQ q bf 2 +
      5 * completeConnQ q 5 * q ^ 5 * bf 5 * completeSepFunQ q bf 1 +
      completeConnQ q 6 * bf 6 := by
  have c1 := (completeConnQ_eval q).1
  have s0 : completeSepFunQ q bf 0 = 1 := completeSepFunQ.eq_1 q bf
  refine ⟨s0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · conv_lhs => rw [completeSepFunQ.eq_2]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_succ, c1, s0, add_assoc]
    norm_num [Nat.choose, s0]

/-- Exact rational probe checks at `(0.12, 0.782544)` and `(1, 0.856355)` in `ℚ`. -/
theorem starter_rat_probes :
    let a0q : ℚ := (a0Nat : ℚ) / (D0Nat : ℚ)
    let b0q : ℚ := (b0Nat : ℚ) / (D0Nat : ℚ)
    let rho : ℚ := 1 / 10 ^ 9
    let bHi : ℚ := b0q + rho
    let bLo : ℚ := b0q - rho
    let yLo : ℚ := (1 - a0q + 2 * b0q) / 3 - rho
    let yHi : ℚ := (1 - a0q + 2 * b0q) / 3 + rho
    let p1 : ℚ := 12 / 100
    let x1 : ℚ := 782544 / 10 ^ 6
    let p2 : ℚ := 1
    let x2 : ℚ := 856355 / 10 ^ 6
    bHi < starterBQ p1 x1 ∧ starterYQ p1 x1 < yLo ∧
    starterBQ p2 x2 < bLo ∧ yHi < starterYQ p2 x2 ∧
    (7 / 10 : ℚ) ^ 18 < bLo ∧
    (3 * (7 / 10 : ℚ) ^ 2 - 2 * (7 / 10 : ℚ) ^ 3) ^ 6 < bLo ∧
    bHi < (95 / 100 : ℚ) ^ 18 := by
  have hc1 := completeConnQ_eval (1 - 12 / 100 : ℚ)
  have hc2 := completeConnQ_eval (1 - 1 : ℚ)
  have hsB1 := completeSepFunQ_eval (1 - 12 / 100 : ℚ)
    (fun k => 3 * (782544 / 10 ^ 6 : ℚ) ^ (2 * k) - 2 * (782544 / 10 ^ 6 : ℚ) ^ (3 * k))
  have hsY1 := completeSepFunQ_eval (1 - 12 / 100 : ℚ)
    (fun k => (782544 / 10 ^ 6 : ℚ) ^ k + (782544 / 10 ^ 6 : ℚ) ^ (2 * k) -
      (782544 / 10 ^ 6 : ℚ) ^ (3 * k))
  have hsB2 := completeSepFunQ_eval (1 - 1 : ℚ)
    (fun k => 3 * (856355 / 10 ^ 6 : ℚ) ^ (2 * k) - 2 * (856355 / 10 ^ 6 : ℚ) ^ (3 * k))
  have hsY2 := completeSepFunQ_eval (1 - 1 : ℚ)
    (fun k => (856355 / 10 ^ 6 : ℚ) ^ k + (856355 / 10 ^ 6 : ℚ) ^ (2 * k) -
      (856355 / 10 ^ 6 : ℚ) ^ (3 * k))
  simp only [starterBQ, starterYQ]
  rw [hsB1.2.2.2.2.2.2, hsB1.2.2.2.2.2.1, hsB1.2.2.2.2.1, hsB1.2.2.2.1, hsB1.2.2.1, hsB1.2.1,
    hsY1.2.2.2.2.2.2, hsY1.2.2.2.2.2.1, hsY1.2.2.2.2.1, hsY1.2.2.2.1, hsY1.2.2.1, hsY1.2.1,
    hsB2.2.2.2.2.2.2, hsB2.2.2.2.2.2.1, hsB2.2.2.2.2.1, hsB2.2.2.2.1, hsB2.2.2.1, hsB2.2.1,
    hsY2.2.2.2.2.2.2, hsY2.2.2.2.2.2.1, hsY2.2.2.2.2.1, hsY2.2.2.2.1, hsY2.2.2.1, hsY2.2.1,
    hc1.2.2.2.2.2, hc1.2.2.2.2.1, hc1.2.2.2.1, hc1.2.2.1, hc1.2.1,
    hc2.2.2.2.2.2, hc2.2.2.2.2.1, hc2.2.2.2.1, hc2.2.2.1, hc2.2.1]
  norm_num [a0Nat, b0Nat, D0Nat]

/-- Rational-to-real cast of `completeConn`. -/
theorem completeConn_ratCast (q : ℚ) (n : ℕ) :
    ((completeConn q n : ℚ) : ℝ) = completeConn (q : ℝ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [completeConn.eq_1, completeConn.eq_1, Rat.cast_one]
    | succ n =>
      rw [completeConn.eq_2, completeConn.eq_2]
      simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_pow]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [ih (i.val + 1) (by omega)]

/-- Rational-to-real cast of `completeSep`. -/
theorem completeSep_ratCast {J : Type*} [Fintype J] [DecidableEq J]
    (q : ℚ) (t : J → ℚ) (n : ℕ) :
    ((completeSep q t n : ℚ) : ℝ) = completeSep (q : ℝ) (fun j => (t j : ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [completeSep.eq_1, completeSep.eq_1, Rat.cast_one]
    | succ n =>
      rw [completeSep.eq_2, completeSep.eq_2]
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [completeConn_ratCast, ih (n - i.val) (by omega)]
      simp only [blockFactor, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_prod, Rat.cast_natCast, Rat.cast_one]

/-! ### Shared facts about `Fin 3` and the starter -/

/-- The other two outlets are the two nonzero cyclic translates. -/
theorem fin3_key : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ j = i + 2 := by decide

/-- The three cyclic translates of an outlet are pairwise distinct. -/
theorem fin3_key' : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide

/-- A spoke joins its hidden vertex to the designated outlet. -/
theorem mem_starterNet_spoke (v : Fin 6) (j : Fin 3) (x : Fin 6 ⊕ Fin 3) :
    x ∈ starterNet.members (.inr (v, j)) ↔ x = .inl v ∨ x = .inr j := by
  simp [starterNet, completeNetwork]

/-- A partition of two terminals is `⊥` exactly when the two terminals are not joined. -/
private theorem setoid_fin_two_eq_bot_iff (π : Setoid (Fin 2)) : π = ⊥ ↔ ¬ π 0 1 := by
  constructor
  · rintro rfl h
    exact absurd h (by simp)
  · intro h
    have h10 : ¬ π 1 0 := fun h' => h (Setoid.symm' π h')
    ext x y
    change π x y ↔ x = y
    fin_cases x <;> fin_cases y
    · exact ⟨fun _ => rfl, fun _ => Setoid.refl' π _⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd h' (by decide)⟩
    · exact ⟨fun h' => absurd h' h10, fun h' => absurd h' (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => Setoid.refl' π _⟩

/-- Alone-partitions are the states `threeStateToSetoid (i + 1)`. -/
theorem alone_eq_threeState (i : Fin 3) : alone i = threeStateToSetoid i.castSucc.succ := by
  fin_cases i <;> rfl

/-- The collapse of the complete-graph starter onto two blocks: block `0` is the outlet `i`, and
block `1` is the merged outlets `i + 1` and `i + 2`. -/
private def collapse2 (i : Fin 3) (ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool) :
    Sym2 (Fin 6) ⊕ Fin 6 × Fin 2 → Bool
  | .inl e => ω (.inl e)
  | .inr (v, b) => if b = 0 then ω (.inr (v, i)) else ω (.inr (v, i + 1)) || ω (.inr (v, i + 2))

/-- The block of a starter edge in the collapse onto two blocks. -/
private def blockOf (i : Fin 3) : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Sym2 (Fin 6) ⊕ Fin 6 × Fin 2
  | .inl e => .inl e
  | .inr (v, j) => .inr (v, if j = i then 0 else 1)

/-- The complete graph on six hidden vertices and two blocks of outside points. -/
private abbrev twoNet : Network (Fin 6 ⊕ Fin 2) (Sym2 (Fin 6) ⊕ Fin 6 × Fin 2) :=
  completeNetwork (Fin 6) (Fin 2)

private theorem mem_twoNet_spoke (v : Fin 6) (b : Fin 2) (y : Fin 6 ⊕ Fin 2) :
    y ∈ twoNet.members (.inr (v, b)) ↔ y = .inl v ∨ y = .inr b := by
  simp [twoNet, completeNetwork]

/-- Outlets `i` and `j ≠ i` joined in the starter give a connection between the two blocks. -/
private theorem twoNet_conn_of_starter (i : Fin 3) (ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool)
    {j : Fin 3} (hj : j ≠ i) (hc : starterNet.conn ω (.inr i) (.inr j)) :
    twoNet.conn (collapse2 i ω) (.inr 0) (.inr 1) := by
  let ρ : Fin 6 ⊕ Fin 3 → Fin 6 ⊕ Fin 2 :=
    Sum.elim (fun v => .inl v) (fun k => .inr (if k = i then 0 else 1))
  have hle : starterNet.conn ω ≤ (twoNet.conn (collapse2 i ω)).comap ρ := by
    refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
    change twoNet.conn (collapse2 i ω) (ρ a) (ρ b)
    rcases e with e0 | ⟨v, k⟩
    · have ha' : a ∈ e0.toFinset.map .inl := ha
      have hb' : b ∈ e0.toFinset.map .inl := hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb'
      exact Network.conn_of_mem_members (G := twoNet) (e := .inl e0) he
        (Finset.mem_map.2 ⟨x, hx, rfl⟩) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    · have hblk : collapse2 i ω (.inr (v, if k = i then 0 else 1)) = true := by
        by_cases hk : k = i
        · subst hk
          simpa [collapse2] using he
        · rcases fin3_key i k (Ne.symm hk) with rfl | rfl
          · simp [collapse2, hk, he]
          · simp [collapse2, hk, he]
      have hmem : ∀ y ∈ starterNet.members (.inr (v, k)),
          ρ y ∈ twoNet.members (.inr (v, if k = i then 0 else 1)) := by
        intro y hy
        rcases (mem_starterNet_spoke v k y).1 hy with rfl | rfl
        · exact (mem_twoNet_spoke v _ _).2 (Or.inl rfl)
        · exact (mem_twoNet_spoke v _ _).2 (Or.inr rfl)
      exact Network.conn_of_mem_members (G := twoNet) hblk (hmem a ha) (hmem b hb)
  have h : twoNet.conn (collapse2 i ω) (ρ (.inr i)) (ρ (.inr j)) := hle hc
  have hi : ρ (.inr i) = .inr 0 := by simp [ρ]
  have hj' : ρ (.inr j) = .inr 1 := by simp [ρ, hj]
  rwa [hi, hj'] at h

/-- If `i` is joined to no other outlet in the starter, then the two blocks are not joined. -/
private theorem not_twoNet_conn_of_starter (i : Fin 3) (ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool)
    (H : ∀ j, starterNet.conn ω (.inr i) (.inr j) → j = i) :
    ¬ twoNet.conn (collapse2 i ω) (.inr 0) (.inr 1) := by
  intro hc
  let Q : Fin 6 ⊕ Fin 2 → Prop := fun z =>
    Sum.elim (fun v => starterNet.conn ω (.inr i) (.inl v)) (fun b => b = 0) z
  have hclosed : ∀ e, collapse2 i ω e = true → ∀ a ∈ twoNet.members e, Q a →
      ∀ b ∈ twoNet.members e, Q b := by
    intro e he a ha hQa b hb
    rcases e with e0 | ⟨v, c⟩
    · have ha' : a ∈ e0.toFinset.map .inl := ha
      have hb' : b ∈ e0.toFinset.map .inl := hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb'
      have hQa' : starterNet.conn ω (.inr i) (.inl x) := hQa
      have hedge : starterNet.conn ω (.inl x) (.inl y) :=
        Network.conn_of_mem_members (G := starterNet) (e := .inl e0) he
          (Finset.mem_map.2 ⟨x, hx, rfl⟩) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
      exact Setoid.trans' _ hQa' hedge
    · by_cases hc0 : c = 0
      · subst hc0
        have hw : ω (.inr (v, i)) = true := by simpa [collapse2] using he
        have hvi : starterNet.conn ω (.inl v) (.inr i) :=
          Network.conn_of_mem_members (G := starterNet) (e := .inr (v, i)) hw
            ((mem_starterNet_spoke v i _).2 (Or.inl rfl))
            ((mem_starterNet_spoke v i _).2 (Or.inr rfl))
        rw [mem_twoNet_spoke] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hQa
        · rfl
        · exact Setoid.symm' _ hvi
        · rfl
      · exfalso
        have hor : ω (.inr (v, i + 1)) = true ∨ ω (.inr (v, i + 2)) = true := by
          simpa [collapse2, hc0] using he
        rw [mem_twoNet_spoke] at ha
        rcases ha with rfl | rfl
        · have hQa' : starterNet.conn ω (.inr i) (.inl v) := hQa
          rcases hor with hw | hw
          · have hvj : starterNet.conn ω (.inl v) (.inr (i + 1)) :=
              Network.conn_of_mem_members (G := starterNet) (e := .inr (v, i + 1)) hw
                ((mem_starterNet_spoke v (i + 1) _).2 (Or.inl rfl))
                ((mem_starterNet_spoke v (i + 1) _).2 (Or.inr rfl))
            exact (fin3_key' i).1 (H (i + 1) (Setoid.trans' _ hQa' hvj)).symm
          · have hvj : starterNet.conn ω (.inl v) (.inr (i + 2)) :=
              Network.conn_of_mem_members (G := starterNet) (e := .inr (v, i + 2)) hw
                ((mem_starterNet_spoke v (i + 2) _).2 (Or.inl rfl))
                ((mem_starterNet_spoke v (i + 2) _).2 (Or.inr rfl))
            exact (fin3_key' i).2.1 (H (i + 2) (Setoid.trans' _ hQa' hvj)).symm
        · exact hc0 hQa
  have hstart : Q (.inr 0) := rfl
  have h1 : Q (.inr 1) := Network.mem_of_conn (W := {z | Q z}) hclosed hc hstart
  have h1' : (1 : Fin 2) = 0 := h1
  exact absurd h1' (by decide)

private theorem isol_iff_twoNet (i : Fin 3) (ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool) :
    (∀ j, starterNet.conn ω (.inr i) (.inr j) → j = i) ↔
      ¬ twoNet.conn (collapse2 i ω) (.inr 0) (.inr 1) := by
  refine ⟨not_twoNet_conn_of_starter i ω, fun hn j hj => ?_⟩
  by_contra hne
  exact hn (twoNet_conn_of_starter i ω hne hj)

private theorem collapse2_dependsOn (i : Fin 3) (k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 2) :
    DependsOn (fun ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool => collapse2 i ω k)
      {e | blockOf i e = k} := by
  have hi1 : i + 1 ≠ i := fun h' => (fin3_key' i).1 h'.symm
  have hi2 : i + 2 ≠ i := fun h' => (fin3_key' i).2.1 h'.symm
  intro ω ω' h
  rcases k with e0 | ⟨v, b⟩
  · exact h (.inl e0) rfl
  · rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
    · change ω (.inr (v, i)) = ω' (.inr (v, i))
      exact h (.inr (v, i)) (by simp [blockOf])
    · change (ω (.inr (v, i + 1)) || ω (.inr (v, i + 2))) =
        (ω' (.inr (v, i + 1)) || ω' (.inr (v, i + 2)))
      rw [h (.inr (v, i + 1)) (by simp [blockOf, hi1]),
        h (.inr (v, i + 2)) (by simp [blockOf, hi2])]

private theorem collapse2_marg (p x : ℝ) (i : Fin 3) (k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 2) :
    bernProb (starterBias p x) {ω | collapse2 i ω k = true} =
      completeBias (Fin 6) (1 - p) ![x, x ^ 2] k := by
  rcases k with e0 | ⟨v, b⟩
  · change bernProb (starterBias p x) {ω | ω (.inl e0) = true} =
      completeBias (Fin 6) (1 - p) ![x, x ^ 2] (.inl e0)
    rw [bernProb_eq_true]
    simp [starterBias, completeBias]
  · rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
    · change bernProb (starterBias p x) {ω | ω (.inr (v, i)) = true} =
        completeBias (Fin 6) (1 - p) ![x, x ^ 2] (.inr (v, 0))
      rw [bernProb_eq_true]
      simp [starterBias, completeBias]
    · have hi12 : i + 1 ≠ i + 2 := (fin3_key' i).2.2
      have hset : {ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool |
          collapse2 i ω (.inr (v, 1)) = true} =
          {ω | ∀ k ∈ ({.inr (v, i + 1), .inr (v, i + 2)} : Finset (Sym2 (Fin 6) ⊕ Fin 6 × Fin 3)),
            ω k = false}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq]
        change (ω (.inr (v, i + 1)) || ω (.inr (v, i + 2))) = true ↔
          ¬ (ω (.inr (v, i + 1)) = false ∧ ω (.inr (v, i + 2)) = false)
        generalize ω (.inr (v, i + 1)) = p1
        generalize ω (.inr (v, i + 2)) = p2
        cases p1 <;> cases p2 <;> simp
      rw [hset, bernProb_compl, bernProb_forall_mem_false, Finset.prod_pair
        (by simp [hi12])]
      simp [starterBias, completeBias]
      ring

/-- The probability that the outlet `i` is joined to no other outlet, under the starter. -/
private theorem isol_prob (p x : ℝ) (i : Fin 3) :
    bernProb (starterBias p x) {ω | ∀ j, starterNet.conn ω (.inr i) (.inr j) → j = i} =
      starterY p x := by
  classical
  let A : Set (Sym2 (Fin 6) ⊕ Fin 6 × Fin 2 → Bool) :=
    {c | ¬ twoNet.conn c (.inr 0) (.inr 1)}
  have hset : {ω | ∀ j, starterNet.conn ω (.inr i) (.inr j) → j = i} =
      {ω | (fun ω => collapse2 i ω) ω ∈ A} := by
    ext ω
    exact isol_iff_twoNet i ω
  have hD : Pairwise (Function.onFun Disjoint fun k : Sym2 (Fin 6) ⊕ Fin 6 × Fin 2 =>
      {e : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 | blockOf i e = k}) := fun k k' hkk' =>
    Set.disjoint_left.2 fun e h1 h2 =>
      hkk' ((show blockOf i e = k from h1).symm.trans (show blockOf i e = k' from h2))
  have hcomp : bernProb (starterBias p x) {ω | collapse2 i ω ∈ A} =
      bernProb (completeBias (Fin 6) (1 - p) ![x, x ^ 2]) A := by
    have h := bernExp_comp_of_dependsOn (starterBias p x) (fun ω => collapse2 i ω) hD
      (fun k => collapse2_dependsOn i k) (A.indicator 1)
    have hfun : (fun k => bernProb (starterBias p x) {ω | collapse2 i ω k = true}) =
        completeBias (Fin 6) (1 - p) ![x, x ^ 2] := funext fun k => collapse2_marg p x i k
    have hpre : bernProb (starterBias p x) {ω | collapse2 i ω ∈ A} =
        bernExp (starterBias p x) (fun ω => (A.indicator 1) (collapse2 i ω)) :=
      bernExp_congr _ fun ω => by simp [Set.indicator_apply]
    rw [hpre, h, hfun]
    rfl
  have hsetA : {c : Sym2 (Fin 6) ⊕ Fin 6 × Fin 2 → Bool |
      twoNet.termPartition .inr c = ⊥} = A := by
    ext c
    change twoNet.termPartition .inr c = ⊥ ↔ ¬ twoNet.conn c (.inr 0) (.inr 1)
    rw [setoid_fin_two_eq_bot_iff, Network.termPartition_apply]
  have hA : twoNet.termLaw .inr (completeBias (Fin 6) (1 - p) ![x, x ^ 2]) ⊥ =
      bernProb (completeBias (Fin 6) (1 - p) ![x, x ^ 2]) A := by
    rw [Network.termLaw_apply, hsetA]
  rw [hset, hcomp, ← hA, termLaw_completeNetwork_bot, Fintype.card_fin]
  rfl

/-- `starterNet` has symmetric terminal law with `⊥`-mass `starterB p x` and
`0`-isolation mass `starterY p x`. -/
theorem termLaw_starterNet_eq {p x a b : ℝ}
    (hB : starterB p x = b) (hY : starterY p x = (1 - a + 2 * b) / 3) :
    starterNet.termLaw .inr (starterBias p x) = symThreeLaw a b := by
  have hiso : ∀ i : Fin 3, starterNet.termLaw .inr (starterBias p x) ⊥ +
      starterNet.termLaw .inr (starterBias p x) (alone i) = (1 - a + 2 * b) / 3 := by
    intro i
    have h := isolProb_fin_three (starterNet.termLaw .inr (starterBias p x)) i
    rw [isolProb_termLaw, isol_prob, hY] at h
    exact h.symm
  have hbot : starterNet.termLaw .inr (starterBias p x) ⊥ = b := by
    have h := termLaw_completeNetwork_bot (V := Fin 6) (J := Fin 3) (1 - p) (fun _ : Fin 3 => x)
    rw [Fintype.card_fin] at h
    rw [← hB]
    exact h
  have hsum : starterNet.termLaw .inr (starterBias p x) ⊥ +
      (starterNet.termLaw .inr (starterBias p x) ⊤ +
        ∑ i : Fin 3, starterNet.termLaw .inr (starterBias p x) (alone i)) = 1 := by
    have h := Network.sum_termLaw_eq_one starterNet .inr (starterBias p x)
    rw [sum_setoid_fin_three] at h
    exact h
  have hA : ∀ i : Fin 3, starterNet.termLaw .inr (starterBias p x) (alone i) =
      (1 - a - b) / 3 := by
    intro i
    have h := hiso i
    rw [hbot] at h
    linarith
  have hsumA : ∑ i : Fin 3, starterNet.termLaw .inr (starterBias p x) (alone i) =
      1 - a - b := by
    rw [Fin.sum_univ_three, hA 0, hA 1, hA 2]
    ring
  have htop : starterNet.termLaw .inr (starterBias p x) ⊤ = a := by
    rw [hbot, hsumA] at hsum
    linarith
  have hsymA : ∀ i : Fin 3, symThreeLaw a b (alone i) = (1 - a - b) / 3 := by
    intro i
    rw [alone_eq_threeState, symThreeLaw_threeStateToSetoid]
    fin_cases i <;> rfl
  funext π
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · have h0 : symThreeLaw a b ⊥ = b := symThreeLaw_threeStateToSetoid a b 0
    exact hbot.trans h0.symm
  · have h4 : symThreeLaw a b ⊤ = a := symThreeLaw_threeStateToSetoid a b 4
    exact htop.trans h4.symm
  · rw [hA i, hsymA i]

end Percolation.Influence.LowerBound
