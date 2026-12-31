/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Line.Reduction

/-!
# Undecidable inequalities for the line, with the bias visible

* `lineEquationReduction`: the statement `LineEquationReduction`, for the function `Line.equation`.
* `Line.rePred_exists_not_valid`: the inequalities that fail for some bias `p ∈ [0, 1]` form a
  computably enumerable set.
* `Line.complete`: if the equations of degree at most `δ` in `b ≤ n` unknowns describe all
  computably enumerable sets, then for the inequalities of degree at most `2 δ + 2` for `n + 1`
  sites the violated ones form a c.e.-complete set, and validity is not decidable.
* `lineValidityUndecidable`: the statement `LineValidityUndecidable`, with the equations in nine
  unknowns and with the equations of degree four in `58` unknowns.
* `Line.exists_inequality_of_program`: every program as an inequality of degree at most `10` for
  `59` sites.
-/

@[expose] public section

open Nat.Partrec (Code)
open Filter Topology
open PosetLaws

namespace Percolation

/-- **Equations become inequalities for the line.** -/
theorem lineEquationReduction : LineEquationReduction := fun n =>
  ⟨fun x => Line.equation n x.1 x.2.1 x.2.2, Primrec.to_comp (by primrec),
    fun _ _ hb hg₁ _ hP hg =>
      ⟨Line.degree_polynomial_le _ hg, Line.tfae_equation hb hP hg₁ hg⟩⟩

namespace Line

open Percolation.Lattice

variable {n b δ : ℕ}

/-! ### The violated inequalities -/

/-- The exact value of a polynomial at the bias `q` and the distances `d 0, …, d (n - 1)`, given as
a list. -/
def evalAt (f : PolyList (Fin (n + 1))) (q : ℚ) (d : List ℕ) : ℚ :=
  (f.map fun m => (m.1 : ℚ) *
    (m.2.map fun i : Fin (n + 1) =>
      if (i : ℕ) = 0 then q else q ^ d.getD ((i : ℕ) - 1) 0).prod).sum

/-- `evalAt` is primitive recursive. -/
@[fun_prop]
theorem primrec_evalAt {α : Type*} [Primcodable α] {f : α → PolyList (Fin (n + 1))} {q : α → ℚ}
    {d : α → List ℕ} (hf : Primrec f) (hq : Primrec q) (hd : Primrec d) :
    Primrec fun x => evalAt (f x) (q x) (d x) := by
  have h₁ : Primrec fun y : (α × (ℤ × List (Fin (n + 1)))) × Fin (n + 1) => (y.2 : ℕ) :=
    Primrec.fin_val.comp Primrec.snd
  have h₂ : Primrec fun y : (α × (ℤ × List (Fin (n + 1)))) × Fin (n + 1) =>
      (d y.1.1).getD ((y.2 : ℕ) - 1) 0 := (Primrec.list_getD 0).comp (by primrec) (by primrec)
  have h₃ : Primrec fun y : α × (ℤ × List (Fin (n + 1))) => (y.2.2.map fun i : Fin (n + 1) =>
      if (i : ℕ) = 0 then q y.1 else q y.1 ^ (d y.1).getD ((i : ℕ) - 1) 0).prod :=
    Primrec.rat_list_prod.comp (by primrec)
  unfold evalAt
  primrec

/-- The value of a polynomial at the reading of a rational bias. -/
theorem cast_evalAt (f : PolyList (Fin (n + 1))) {p : unitInterval} {q : ℚ} (hq : (q : ℝ) = p)
    (a : Fin (n + 1) → Site 1) :
    (evalAt f q (List.ofFn fun i : Fin n => (a i.succ 0 - a 0 0).natAbs) : ℝ) =
      f.eval (reading p a) := by
  rw [evalAt, Rat.cast_list_sum, List.map_map, PolyList.eval]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [Function.comp_apply, Rat.cast_mul, Rat.cast_intCast, Rat.cast_list_prod, List.map_map]
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun i _ => ?_))
  rw [Function.comp_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [reading_zero, hq]
  · simp [reading, twoPoint_line, hq]

/-- The value of a polynomial at a reading is continuous in the bias. -/
theorem continuous_eval_reading (f : PolyList (Fin (n + 1))) (a : Fin (n + 1) → Site 1) :
    Continuous fun p : unitInterval => f.eval (reading p a) := by
  refine (PolyList.continuous_eval f).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_subtypeVal
  · simp only [reading, Fin.cons_succ, twoPoint_line]
    fun_prop

/-- **The inequalities that fail** for some bias `p ∈ [0, 1]` and some positions of the sites form a
computably enumerable set. -/
theorem rePred_exists_not_valid (n : ℕ) :
    REPred fun f : PolyList (Fin (n + 1)) => ∃ p, ¬Valid p f := by
  have h : ComputablePred fun x : PolyList (Fin (n + 1)) × ℕ × ℕ × List ℕ =>
      x.2.1 ≤ x.2.2.1 + 1 ∧ evalAt x.1 ((x.2.1 : ℚ) / ((x.2.2.1 + 1 : ℕ) : ℚ)) x.2.2.2 < 0 := by
    refine PrimrecPred.computablePred (PrimrecPred.and ?_ ?_)
    · exact Primrec.nat_le.comp (f := fun x : PolyList (Fin (n + 1)) × ℕ × ℕ × List ℕ => x.2.1)
        (g := fun x => x.2.2.1 + 1) (by primrec) (by primrec)
    · exact Primrec.rat_lt.comp (f := fun x : PolyList (Fin (n + 1)) × ℕ × ℕ × List ℕ =>
        evalAt x.1 ((x.2.1 : ℚ) / ((x.2.2.1 + 1 : ℕ) : ℚ)) x.2.2.2) (by primrec) (.const 0)
  refine (REPred.exists (p := fun (f : PolyList (Fin (n + 1))) (x : ℕ × ℕ × List ℕ) =>
    x.1 ≤ x.2.1 + 1 ∧ evalAt f ((x.1 : ℚ) / ((x.2.1 + 1 : ℕ) : ℚ)) x.2.2 < 0) h.to_re).of_eq
      fun f => ⟨?_, ?_⟩
  · rintro ⟨⟨u, v, d⟩, huv, hneg⟩
    -- the site number `i + 1` has the distance `d i` from the site number `0`
    let p : unitInterval := ⟨(u : ℝ) / ((v + 1 : ℕ) : ℝ), by positivity,
      (div_le_one (by positivity)).2 (by exact_mod_cast huv)⟩
    let a : Fin (n + 1) → Site 1 := Fin.cons 0 fun i _ => (d.getD i 0 : ℤ)
    refine ⟨p, fun hv => (hv a).not_gt ?_⟩
    have hd : evalAt f ((u : ℚ) / ((v + 1 : ℕ) : ℚ)) (List.ofFn fun i : Fin n =>
        (a i.succ 0 - a 0 0).natAbs) = evalAt f ((u : ℚ) / ((v + 1 : ℕ) : ℚ)) d := by
      refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
      refine congrArg _ (congrArg List.prod (List.map_congr_left fun i _ => ?_))
      refine Fin.cases rfl (fun i => ?_) i
      simp [a]
    rw [← cast_evalAt f (q := (u : ℚ) / ((v + 1 : ℕ) : ℚ)) (by simp [p]) a, hd]
    exact_mod_cast hneg
  · rintro ⟨p, hp⟩
    obtain ⟨a, ha⟩ := not_forall.1 hp
    -- a rational bias close to `p`
    have hlim : Tendsto (fun G : ℕ => (⌊(p : ℝ) * (G + 1)⌋₊ : ℝ) / (G + 1)) atTop (𝓝 (p : ℝ)) :=
      (tendsto_nat_floor_mul_div_atTop p.property.1).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hle (G : ℕ) : ⌊(p : ℝ) * (G + 1)⌋₊ ≤ G + 1 := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_left (by positivity) p.property.2)
    let r : ℕ → unitInterval := fun G => ⟨(⌊(p : ℝ) * (G + 1)⌋₊ : ℝ) / (G + 1), by positivity,
      (div_le_one (by positivity)).2 (by exact_mod_cast hle G)⟩
    have hr : Tendsto r atTop (𝓝 p) := tendsto_subtype_rng.2 hlim
    obtain ⟨G, hG⟩ := (((continuous_eval_reading f a).tendsto p).comp hr).eventually
      (gt_mem_nhds (not_le.1 ha)) |>.exists
    refine ⟨(⌊(p : ℝ) * (G + 1)⌋₊, G, List.ofFn fun i : Fin n => (a i.succ 0 - a 0 0).natAbs),
      hle G, ?_⟩
    rw [Function.comp_apply, ← cast_evalAt f
      (q := (⌊(p : ℝ) * (G + 1)⌋₊ : ℚ) / ((G + 1 : ℕ) : ℚ)) (by simp [r]) a] at hG
    exact_mod_cast hG

/-! ### Undecidability -/

/-- **Validity on the line is undecidable.** Let the equations of degree at most `δ`, `δ ≥ 1`, in
`b ≤ n` unknowns describe all computably enumerable sets, and consider the polynomials of degree at
most `2 δ + 2` for `n + 1` sites. Those that fail for some bias of `[0, 1]` form a c.e.-complete
set; those that are valid for all biases do not form a computably enumerable set, and validity is
not decidable. -/
theorem complete (hU : EquationsUniversal b δ) (hb : b ≤ n) (hδ : 1 ≤ δ) :
    (REPred fun f : PolyList (Fin (n + 1)) => f.degree ≤ 2 * δ + 2 ∧ ∃ p, ¬Valid p f) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun f : PolyList (Fin (n + 1)) => f.degree ≤ 2 * δ + 2 ∧ ∃ p, ¬Valid p f) ∧
      (¬REPred fun f : PolyList (Fin (n + 1)) => f.degree ≤ 2 * δ + 2 ∧ ∀ p, Valid p f) ∧
      ¬ComputablePred fun f : PolyList (Fin (n + 1)) => ∀ p, Valid p f := by
  have h := (isEquationReduction hb hδ (I := Set.univ) fun ε hε =>
    (exists_between hε).imp fun p hp => ⟨trivial, hp⟩).complete
      (primrec_equation (.const b) (.const δ) .id).to_comp hU
  simp only [Set.mem_univ, true_and, not_exists, not_not] at h
  exact ⟨(Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const _)).computablePred.to_re.and
    (rePred_exists_not_valid n), h.1, h.2.1, h.2.2.2⟩

/-- **Every program as an inequality for the line**: one algorithm turns a program `c` into an
integer polynomial of degree at most `10` in the bias and the connection probabilities of `a 0` with
the sites `a 1, …, a 58`, which is nonnegative for all biases and all positions exactly if `c` does
not halt on the input `0`. -/
theorem exists_inequality_of_program : ∃ F : Code → PolyList (Fin 59), Computable F ∧
    ∀ c, (F c).degree ≤ 10 ∧ ((∀ p, Valid p (F c)) ↔ ¬(c.eval 0).Dom) := by
  obtain ⟨F, hF, h⟩ := (isEquationReduction (n := 58) (b := 58) (δ := 4) le_rfl (by norm_num)
    (I := Set.univ) fun ε hε => (exists_between hε).imp fun p hp => ⟨trivial, hp⟩).exists_program
      (primrec_equation (.const 58) (.const 4) .id).to_comp equationsUniversal_fiftyEight
  refine ⟨F, hF, fun c => ⟨(h c).1, ?_⟩⟩
  rw [← (h c).2]
  simp

end Line

/-- **Undecidable inequalities for the line, with the bias visible.** -/
theorem lineValidityUndecidable : LineValidityUndecidable := by
  have key {b g n : ℕ} (hU : EquationsUniversal b g) (hb : b ≤ n) (hg : 1 ≤ g)
      (I : Set unitInterval) (hI : ∀ ε < 1, ∃ p ∈ I, ε < p ∧ p < 1) :
      (¬REPred fun f : PolyList (Fin (n + 1)) =>
        f.degree ≤ 2 * g + 2 ∧ ∀ p ∈ I, Line.Valid p f) ∧
        ¬ComputablePred fun f : PolyList (Fin (n + 1)) =>
          f.degree ≤ 2 * g + 2 ∧ ∀ p ∈ I, Line.Valid p f := by
    have h := (Line.isEquationReduction hb hg hI).complete
      (Line.primrec_equation (.const b) (.const g) .id).to_comp hU
    simp only [not_exists, not_and, not_not] at h
    exact ⟨h.2.1, h.2.2.1⟩
  constructor
  · obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
    exact ⟨2 * (g + 1) + 2, fun n hn I hI => key (hU.mono g.le_succ) hn g.succ_pos I hI⟩
  · exact fun n hn I hI => key equationsUniversal_fiftyEight hn (by norm_num) I hI

end Percolation
