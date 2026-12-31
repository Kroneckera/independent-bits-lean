/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.ConnFormula
public import Percolation.Undecidability.Site.Defs

/-!
# The conditions on the register of 156 ports as executable rows of formulas

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Every condition of `SiteRegister.IsRegisterLaw` bounds a linear form in the masses whose
coefficients are polynomials in `s` and `t` with rational coefficients; multiplied by `6` they are
integers. This file lists these rows by an algorithm, with a formula (`ConnFormula`) for every
event.

* `SiteRows.high`: the precise rows, for the guards and the insensitivity of the local tests;
* `SiteRows.low`: the rows of the tables (`SiteRows.tableF`), each with its order;
* `SiteRows.isRegisterLaw_iff_rows`: the conditions hold exactly when these rows are small.
-/

@[expose] public section

open PosetLaws.Tools (rankSign pairWeight IsRanking orderWeight₃ doubleReports doubleWeight)
open Finset
open scoped Percolation.Partitions

namespace Percolation.SiteRows

open SiteRegister ConnFormula

/-! ### Lists of ports -/

/-- The indices of the ports of a chunk. -/
def residues : List (ZMod 13) :=
  (List.range 13).map fun k => (k : ZMod 13)

/-- Every residue is in the list. -/
theorem mem_residues (r : ZMod 13) : r ∈ residues := by
  revert r
  decide

/-- The list of the `156` ports. -/
def ports : List Port :=
  (List.finRange 4).flatMap fun g => (List.finRange 3).flatMap fun c =>
    residues.map fun r => (g, c, r)

/-- Every port is in the list. -/
@[simp]
theorem mem_ports (x : Port) : x ∈ ports :=
  List.mem_flatMap.2 ⟨x.1, List.mem_finRange _, List.mem_flatMap.2 ⟨x.2.1, List.mem_finRange _,
    List.mem_map.2 ⟨x.2.2, mem_residues _, rfl⟩⟩⟩

/-! ### Formulas -/

/-- The formula of `guard x`. -/
def guardF (x : Port) : ConnFormula RegTerminal :=
  conn (x, false) (x, true)

/-- The formula of `link x y`. -/
def linkF (x y : Port) : ConnFormula RegTerminal :=
  conn (x, false) (y, false)

/-- The formula of `signBit x g a`. -/
def signF (x : Port) (g : Fin 4) (a : Fin 3) : ConnFormula RegTerminal :=
  linkF x (mate x g a)

/-- The formula of `matching g g' a`. -/
def matchingF (g g' : Fin 4) (a : Fin 3) : ConnFormula RegTerminal :=
  all ((ports.filter fun x => x.1 = g ∧ Opponent x g').map fun x => signF x g' a)

/-- The formula of `collapse g`. -/
def collapseF (g : Fin 4) : ConnFormula RegTerminal :=
  all ((List.finRange 3).map fun c => any ((ports.filter fun x => x.1 = g ∧ x.2.1 = c).flatMap
    fun x => (ports.filter fun y => y.1 = g ∧ y.2.1 ≠ c).map fun y => linkF x y))

/-- The formula of `activePattern A`. -/
def patternF (A : Finset Port) : ConnFormula RegTerminal :=
  all (ports.map fun x => if x ∈ A then guardF x else not (guardF x))

/-- The formula of `reports x g a`. -/
def reportsF (x : Port) (g : Fin 4) (a : Fin 3) : ConnFormula RegTerminal :=
  all ((List.finRange 3).map fun b => if b = a then signF x g b else not (signF x g b))

/-- The formula of `groupReports g g' a`. -/
def groupReportsF (g g' : Fin 4) (a : Fin 3) : ConnFormula RegTerminal :=
  all ((ports.filter fun x => x.1 = g ∧ Opponent x g').map fun x => reportsF x g' a)

/-- The formula of `matchingReports g g' a`. -/
def matchingReportsF (g g' : Fin 4) (a : Fin 3) : ConnFormula RegTerminal :=
  all ((List.finRange 3).map fun b => if b = a then matchingF g g' b else not (matchingF g g' b))

/-- The formula of `display S`. -/
def displayF (S : Finset (Fin 4)) : ConnFormula RegTerminal :=
  all (((List.finRange 4).filter fun g => g ∈ S).map fun g => not (collapseF g))

/-- The formula of the event of a local test. -/
def testF : LocalTest → ConnFormula RegTerminal
  | .collapse₁ g => collapseF g
  | .collapse₂ g g' => or (collapseF g) (collapseF g')
  | .matched g g' a => or (or (collapseF g) (collapseF g')) (matchingF g g' a)
  | .centered _ g => collapseF g
  | .signed x g a => or (collapseF g) (signF x g a)

section Events

theorem event_guardF (x : Port) : (guardF x).event = guard x :=
  rfl

theorem event_signF (x : Port) (g : Fin 4) (a : Fin 3) : (signF x g a).event = signBit x g a :=
  rfl

theorem event_and (φ ψ : ConnFormula RegTerminal) : (and φ ψ).event = φ.event ∩ ψ.event :=
  rfl

theorem event_or (φ ψ : ConnFormula RegTerminal) : (or φ ψ).event = φ.event ∪ ψ.event :=
  Set.ext fun _ => holds_or

theorem event_matchingF (g g' : Fin 4) (a : Fin 3) :
    (matchingF g g' a).event = matching g g' a := by
  ext π
  simp only [mem_event, matchingF, holds_all, List.forall_mem_map, List.mem_filter, mem_ports,
    true_and, decide_eq_true_eq, and_imp]
  rfl

theorem event_collapseF (g : Fin 4) : (collapseF g).event = collapse g := by
  ext π
  simp only [mem_event, collapseF, holds_all, List.forall_mem_map, List.mem_finRange, true_implies]
  simp only [holds_any, List.mem_flatMap, List.mem_map, List.mem_filter, mem_ports, true_and,
    decide_eq_true_eq]
  refine forall_congr' fun c => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, rfl⟩, h⟩
    exact ⟨x, y, hx, hx', hy, hy', h⟩
  · rintro ⟨x, y, hx, hx', hy, hy', h⟩
    exact ⟨_, ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, rfl⟩, h⟩

theorem event_patternF (A : Finset Port) : (patternF A).event = activePattern A := by
  ext π
  simp only [mem_event, patternF, holds_all, List.forall_mem_map, mem_ports, true_implies]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ A <;> simp only [hx, ite_true, ite_false, iff_true, iff_false] <;> rfl

theorem event_reportsF (x : Port) (g : Fin 4) (a : Fin 3) :
    (reportsF x g a).event = reports x g a := by
  ext π
  simp only [mem_event, reportsF, holds_all, List.forall_mem_map, List.mem_finRange, true_implies]
  refine forall_congr' fun b => ?_
  by_cases hb : b = a <;> simp only [hb, ite_true, ite_false, iff_true, iff_false] <;> rfl

theorem event_groupReportsF (g g' : Fin 4) (a : Fin 3) :
    (groupReportsF g g' a).event = groupReports g g' a := by
  ext π
  simp only [mem_event, groupReportsF, holds_all, List.forall_mem_map, List.mem_filter, mem_ports,
    true_and, decide_eq_true_eq, and_imp]
  refine forall₃_congr fun x _ _ => ?_
  rw [← event_reportsF, mem_event]

theorem event_matchingReportsF (g g' : Fin 4) (a : Fin 3) :
    (matchingReportsF g g' a).event = matchingReports g g' a := by
  ext π
  simp only [mem_event, matchingReportsF, holds_all, List.forall_mem_map, List.mem_finRange,
    true_implies]
  refine forall_congr' fun b => ?_
  rw [← event_matchingF, mem_event]
  by_cases hb : b = a <;> simp only [hb, ite_true, ite_false, iff_true, iff_false, holds_not]

theorem event_displayF (S : Finset (Fin 4)) : (displayF S).event = display S := by
  ext π
  simp only [mem_event, displayF, holds_all, List.forall_mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, holds_not]
  refine forall₂_congr fun g _ => ?_
  rw [← event_collapseF, mem_event]

theorem event_testF (J : LocalTest) : (testF J).event = J.event := by
  cases J <;> simp only [testF, LocalTest.event, event_or, event_collapseF, event_matchingF,
    event_signF]

end Events

/-! ### Rows -/

section Rows

variable {μ : Setoid RegTerminal → ℝ} {s t : ℝ}

/-- The row of a formula with the target `t ^ j`. -/
def powF (φ : ConnFormula RegTerminal) (j : ℕ) : FormulaRow RegTerminal :=
  [((1, 0, 0), φ), ((-1, 0, j), top)]

/-- The row `t P(φ) - (1 - t) P(ψ)`. -/
def ratioF (φ ψ : ConnFormula RegTerminal) : FormulaRow RegTerminal :=
  [((1, 0, 1), φ), ((-1, 0, 0), ψ), ((1, 0, 1), ψ)]

/-- The row of a table with the order `e`: six times the summed probability of the formulas `φs`,
minus `t ^ e s ^ i p(s)`, where `p` is a list of integer coefficients with their exponents. -/
def tableF (φs : List (ConnFormula RegTerminal)) (e i : ℕ) (p : List (ℤ × ℕ)) :
    FormulaRow RegTerminal × ℕ :=
  (φs.map (fun φ => ((6, 0, 0), φ)) ++ p.map fun c => ((-c.1, i + c.2, e), top), e)

/-- The sure formula has the probability one. -/
private theorem lawProb_event_top (hμ : ∑ π, μ π = 1) : lawProb μ top.event = 1 :=
  (lawProb_univ μ).trans hμ

/-- The value of `powF φ j` at a law with total mass one. -/
theorem eval_powF (hμ : ∑ π, μ π = 1) (φ : ConnFormula RegTerminal) (j : ℕ) :
    (powF φ j).eval s t μ = lawProb μ φ.event - t ^ j := by
  simp [FormulaRow.eval, powF, lawProb_event_top hμ, sub_eq_add_neg]

/-- The value of `ratioF φ ψ`. -/
theorem eval_ratioF (φ ψ : ConnFormula RegTerminal) :
    (ratioF φ ψ).eval s t μ = t * lawProb μ φ.event - (1 - t) * lawProb μ ψ.event := by
  simp only [FormulaRow.eval, ratioF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- The value of the row of a table at a law with total mass one. -/
theorem eval_tableF (hμ : ∑ π, μ π = 1) (φs : List (ConnFormula RegTerminal)) (e i : ℕ)
    (p : List (ℤ × ℕ)) : (tableF φs e i p).1.eval s t μ =
      6 * (φs.map fun φ => lawProb μ φ.event).sum -
        t ^ e * s ^ i * (p.map fun c => (c.1 : ℝ) * s ^ c.2).sum := by
  rw [sub_eq_add_neg, ← neg_mul]
  simp only [tableF, FormulaRow.eval, List.map_append, List.sum_append, List.map_map,
    ← List.sum_map_mul_left, Function.comp_def, lawProb_event_top hμ]
  congr 2
  · exact List.map_congr_left fun φ _ => by simp
  · refine List.map_congr_left fun c _ => ?_
    push_cast
    ring

/-- **A row of a table** with the polynomial `6 W` is at most `6 η t ^ e` exactly when the summed
probability of its formulas is within `η t ^ e` of the target `t ^ e s ^ i W`. -/
theorem abs_eval_tableF_le_iff (hμ : ∑ π, μ π = 1) {p : List (ℤ × ℕ)} {W : ℝ}
    (hW : (p.map fun c => (c.1 : ℝ) * s ^ c.2).sum = 6 * W) (φs : List (ConnFormula RegTerminal))
    (e i : ℕ) (η : ℝ) :
    |(tableF φs e i p).1.eval s t μ| ≤ 6 * (η * t ^ (tableF φs e i p).2) ↔
      |(φs.map fun φ => lawProb μ φ.event).sum - t ^ e * s ^ i * W| ≤ η * t ^ e := by
  rw [eval_tableF hμ, hW, tableF, mul_left_comm (t ^ e * s ^ i), ← mul_sub, abs_mul,
    abs_of_pos (by norm_num), mul_le_mul_iff_right₀ (by norm_num)]

end Rows

/-! ### The targets of the tables as polynomials -/

/-- The polynomial `6 pairWeight s a`. -/
def pairPoly (a : Fin 3) : List (ℤ × ℕ) :=
  ![[(3, 0), (-3, 1)], [(6, 1)], [(3, 0), (-3, 1)]] a

/-- The value of `pairPoly a`. -/
theorem sum_pairPoly (s : ℝ) (a : Fin 3) :
    ((pairPoly a).map fun c => (c.1 : ℝ) * s ^ c.2).sum = 6 * pairWeight s a := by
  fin_cases a <;> simp [pairPoly, pairWeight] <;> ring

/-- The polynomial `6 orderWeight₃ s o` for a weak order with `r` distinct ranks. -/
def orderPoly (r : ℕ) : List (ℤ × ℕ) :=
  if r = 1 then [(6, 2)] else if r = 2 then [(3, 1), (-3, 2)] else [(1, 0), (-3, 1), (2, 2)]

/-- The value of `orderPoly` at the number of ranks of `o`. -/
theorem sum_orderPoly (s : ℝ) (o : Fin 3 → Fin 3) :
    ((orderPoly #(univ.image o)).map fun c => (c.1 : ℝ) * s ^ c.2).sum = 6 * orderWeight₃ s o := by
  have h₀ : 0 < #(univ.image o) := card_pos.2 ⟨o 0, mem_image_of_mem o (mem_univ 0)⟩
  have h₃ : #(univ.image o) ≤ 3 := card_image_le
  unfold orderWeight₃
  generalize #(univ.image o) = r at h₀ h₃ ⊢
  interval_cases r <;> simp [orderPoly, prod_range_succ, Nat.factorial] <;> ring

/-- The polynomial `6 doubleWeight s`. -/
def doublePoly : List (ℤ × ℕ) :=
  [(1, 0), (-7, 2), (6, 3)]

/-- The value of `doublePoly`. -/
theorem sum_doublePoly (s : ℝ) :
    (doublePoly.map fun c => (c.1 : ℝ) * s ^ c.2).sum = 6 * doubleWeight s := by
  simp [doublePoly, doubleWeight]
  ring

/-- The degree of `pairPoly a` is at most `3`. -/
theorem snd_le_of_mem_pairPoly {a : Fin 3} {c : ℤ × ℕ} (hc : c ∈ pairPoly a) : c.2 ≤ 3 := by
  revert c
  revert a
  decide

/-- The degree of `orderPoly r` is at most `3`. -/
theorem snd_le_of_mem_orderPoly {r : ℕ} {c : ℤ × ℕ} (hc : c ∈ orderPoly r) : c.2 ≤ 3 := by
  unfold orderPoly at hc
  split_ifs at hc <;> simp at hc <;> aesop

/-- The degree of `doublePoly` is at most `3`. -/
theorem snd_le_of_mem_doublePoly {c : ℤ × ℕ} (hc : c ∈ doublePoly) : c.2 ≤ 3 := by
  revert c
  decide

/-! ### The rows of the register -/

/-- The admissible local tests. -/
def tests : List LocalTest :=
  let G := List.finRange 4
  let S := List.finRange 3
  G.map .collapse₁ ++
    G.flatMap (fun g => (G.filter fun g' => g ≠ g').map fun g' => .collapse₂ g g') ++
    G.flatMap (fun g => (G.filter fun g' => g ≠ g').flatMap fun g' => S.map fun a =>
      .matched g g' a) ++
    ports.flatMap (fun x => (G.filter fun g => Opponent x g).map fun g => .centered x g) ++
    ports.flatMap fun x => (G.filter fun g => Opponent x g).flatMap fun g => S.map fun a =>
      .signed x g a

/-- The list `tests` consists of the admissible local tests. -/
theorem mem_tests {J : LocalTest} : J ∈ tests ↔ J.Admissible := by
  simp only [tests, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, mem_ports, decide_eq_true_eq]
  cases J <;> simp [LocalTest.Admissible]

/-- **The precise rows**: the guards and the insensitivity of the local tests. -/
def high : List (FormulaRow RegTerminal) :=
  ports.map (fun x => powF (guardF x) 1) ++
    ports.flatMap (fun x => (ports.filter fun y => x ≠ y).map fun y =>
      powF (and (guardF x) (guardF y)) 2) ++
    tests.flatMap fun J => (ports.filter fun y => y ∉ J.active).map fun y =>
      ratioF (and (patternF J.active) (testF J)) (and (patternF (insert y J.active)) (testF J))

/-- The maps from `Fin 3` to `Fin k`. -/
def maps₃ (k : ℕ) : List (Fin 3 → Fin k) :=
  (List.finRange k).flatMap fun a => (List.finRange k).flatMap fun b =>
    (List.finRange k).map fun c => ![a, b, c]

/-- Every map is in the list. -/
@[simp]
theorem mem_maps₃ {k : ℕ} (f : Fin 3 → Fin k) : f ∈ maps₃ k := by
  simp only [maps₃, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨f 0, f 1, f 2, funext fun i => ?_⟩
  fin_cases i <;> rfl

/-- The weak orders of three names, as ranks. -/
def rankings : List (Fin 3 → Fin 3) :=
  (maps₃ 3).filter fun o => IsRanking o

/-- The choices of three different groups. -/
def triples : List (Fin 3 → Fin 4) :=
  (maps₃ 4).filter fun g => Function.Injective g

/-- The pairs of different groups. -/
def pairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun g => ((List.finRange 4).filter fun g' => g ≠ g').map fun g' =>
    (g, g')

/-- The ports with two different opponents. -/
def portPairs : List (Port × Fin 4 × Fin 4) :=
  ports.flatMap fun x => (pairs.filter fun q => Opponent x q.1 ∧ Opponent x q.2).map fun q => (x, q)

theorem mem_pairs {q : Fin 4 × Fin 4} : q ∈ pairs ↔ q.1 ≠ q.2 := by
  obtain ⟨g, g'⟩ := q
  simp [pairs]

theorem mem_portPairs {q : Port × Fin 4 × Fin 4} :
    q ∈ portPairs ↔ q.2.1 ≠ q.2.2 ∧ Opponent q.1 q.2.1 ∧ Opponent q.1 q.2.2 := by
  obtain ⟨x, g, g'⟩ := q
  simp only [portPairs, List.mem_flatMap, mem_ports, true_and, List.mem_map, List.mem_filter,
    mem_pairs, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨g, g'⟩, h, rfl, rfl, rfl⟩
    exact h
  · exact fun h => ⟨x, (g, g'), h, rfl, rfl⟩

/-- A statement about all pairs of different groups. -/
theorem forall_mem_pairs {Q : Fin 4 × Fin 4 → Prop} :
    (∀ q ∈ pairs, Q q) ↔ ∀ g g', g ≠ g' → Q (g, g') := by
  simp only [mem_pairs, Prod.forall]

/-- A statement about all ports with two different opponents. -/
theorem forall_mem_portPairs {Q : Port × Fin 4 × Fin 4 → Prop} : (∀ q ∈ portPairs, Q q) ↔
    ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' → Q (x, g, g') :=
  ⟨fun h _ _ _ h₁ h₂ h₃ => h _ (mem_portPairs.2 ⟨h₁, h₂, h₃⟩), fun h q hq =>
    have hq := mem_portPairs.1 hq
    h q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2⟩

theorem mem_rankings {o : Fin 3 → Fin 3} : o ∈ rankings ↔ IsRanking o := by
  simp [rankings]

theorem mem_triples {g : Fin 3 → Fin 4} : g ∈ triples ↔ g.Injective := by
  simp [triples]

/-- The pattern of the ports in `A` with the display of the groups in `S`. -/
def shownF (A : Finset Port) (S : Finset (Fin 4)) : ConnFormula RegTerminal :=
  and (patternF A) (displayF S)

theorem event_shownF (A : Finset Port) (S : Finset (Fin 4)) :
    (shownF A S).event = activePattern A ∩ display S := by
  rw [shownF, event_and, event_patternF, event_displayF]

/-- The reports of three groups with the ranks `o`. -/
def threeReportsF (g : Fin 3 → Fin 4) (o : Fin 3 → Fin 3) : ConnFormula RegTerminal :=
  all ((List.finRange 3).flatMap fun i => ((List.finRange 3).filter fun j => i ≠ j).map fun j =>
    groupReportsF (g i) (g j) (rankSign (o i) (o j)))

theorem event_threeReportsF (g : Fin 3 → Fin 4) (o : Fin 3 → Fin 3) : (threeReportsF g o).event =
    {π | ∀ i j, i ≠ j → π ∈ groupReports (g i) (g j) (rankSign (o i) (o j))} := by
  ext π
  simp only [mem_event, threeReportsF, holds_all, List.forall_mem_flatMap, List.forall_mem_map,
    List.mem_filter, List.mem_finRange, true_and, true_implies, decide_eq_true_eq,
    Set.mem_ofPred_eq]
  refine forall₃_congr fun i j _ => ?_
  rw [← event_groupReportsF, mem_event]

/-- All reports of the four groups are equalities. -/
def fourReportsF : ConnFormula RegTerminal :=
  all (pairs.map fun q => groupReportsF q.1 q.2 1)

theorem event_fourReportsF :
    fourReportsF.event = {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1} := by
  ext π
  simp only [mem_event, fourReportsF, holds_all, List.forall_mem_map, mem_pairs, Prod.forall,
    Set.mem_ofPred_eq]
  refine forall₃_congr fun i j _ => ?_
  rw [← event_groupReportsF, mem_event]

/-- The reports of a port and two of its opponents with the ranks `o`. -/
def portReportsF (x : Port) (g g' : Fin 4) (o : Fin 3 → Fin 3) : ConnFormula RegTerminal :=
  and (and (and (shownF (insert x (groupPorts {g, g'})) {g, g'})
    (reportsF x g (rankSign (o 0) (o 1)))) (reportsF x g' (rankSign (o 0) (o 2))))
      (matchingReportsF g g' (rankSign (o 1) (o 2)))

/-- A double report of a port and two of its opponents. -/
def doubleF (x : Port) (g g' : Fin 4) (q : Fin 3 × Fin 3 × Fin 3) : ConnFormula RegTerminal :=
  and (and (and (shownF (insert x (groupPorts {g, g'})) {g, g'}) (matchingF g g' q.1))
    (signF x g q.2.1)) (signF x g' q.2.2)

/-- **The rows of the tables**, each with its order. -/
def low : List (FormulaRow RegTerminal × ℕ) :=
  (List.finRange 4).map (fun g => tableF [shownF (groupPorts {g}) {g}] 39 38 [(6, 0)]) ++
    pairs.map (fun q => tableF [shownF (groupPorts {q.1, q.2}) {q.1}] 78 38 [(6, 0)]) ++
    pairs.map (fun q => tableF [shownF (groupPorts {q.1, q.2}) {q.1, q.2}] 78 76 [(6, 0)]) ++
    pairs.flatMap (fun q => (List.finRange 3).map fun a => tableF [and
      (shownF (groupPorts {q.1, q.2}) {q.1, q.2}) (groupReportsF q.1 q.2 a)] 78 76 (pairPoly a)) ++
    triples.flatMap (fun g => rankings.map fun o => tableF [and
      (shownF (groupPorts (univ.image g)) (univ.image g)) (threeReportsF g o)] 117 114
        (orderPoly #(univ.image o))) ++
    [tableF [and (shownF univ univ) fourReportsF] 156 155 [(6, 0)]] ++
    ports.flatMap (fun x => ((List.finRange 4).filter fun g => Opponent x g).flatMap fun g =>
      (List.finRange 3).map fun a => tableF [and (shownF (insert x (groupPorts {g})) {g})
        (reportsF x g a)] 40 38 (pairPoly a)) ++
    portPairs.flatMap (fun q => rankings.map fun o => tableF [portReportsF q.1 q.2.1 q.2.2 o] 79 76
      (orderPoly #(univ.image o))) ++
    portPairs.map fun q => tableF (doubleReports.map (doubleF q.1 q.2.1 q.2.2)) 80 76 doublePoly

/-! ### The conditions of the register -/

/-- The reports of the tables as formulas. -/
private theorem event_portReportsF (x : Port) (g g' : Fin 4) (o : Fin 3 → Fin 3) :
    (portReportsF x g g' o).event =
      activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩
        reports x g (rankSign (o 0) (o 1)) ∩ reports x g' (rankSign (o 0) (o 2)) ∩
          matchingReports g g' (rankSign (o 1) (o 2)) := by
  simp only [portReportsF, event_and, event_shownF, event_reportsF, event_matchingReportsF]

/-- The double reports of the last table as formulas. -/
private theorem event_doubleF (x : Port) (g g' : Fin 4) (q : Fin 3 × Fin 3 × Fin 3) :
    (doubleF x g g' q).event = activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩
      matching g g' q.1 ∩ signBit x g q.2.1 ∩ signBit x g' q.2.2 := by
  simp only [doubleF, event_and, event_shownF, event_matchingF, event_signF]

/-- **The conditions of a register as rows**: a law with total mass one satisfies them exactly when
its precise rows are at most `τ` and its rows of the order `e` are at most `6 η t ^ e`. -/
theorem isRegisterLaw_iff_rows {μ : Setoid RegTerminal → ℝ} {s t τ η : ℝ} (hμ : ∑ π, μ π = 1) :
    IsRegisterLaw μ s t τ η ↔ (∀ r ∈ high, |r.eval s t μ| ≤ τ) ∧
      ∀ q ∈ low, |q.1.eval s t μ| ≤ 6 * (η * t ^ q.2) := by
  have hone := abs_eval_tableF_le_iff (t := t) hμ (p := [(6, 0)]) (s := s) (W := 1) (by simp)
  have hpair (a : Fin 3) := abs_eval_tableF_le_iff (t := t) hμ (sum_pairPoly s a)
  have horder (o : Fin 3 → Fin 3) := abs_eval_tableF_le_iff (t := t) hμ (sum_orderPoly s o)
  have hdouble := abs_eval_tableF_le_iff (t := t) hμ (sum_doublePoly s)
  simp only [high, low, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    forall_mem_pairs, forall_mem_portPairs, List.mem_filter, List.mem_finRange,
    List.forall_mem_singleton, mem_ports, mem_tests, mem_triples, mem_rankings, decide_eq_true_eq,
    true_and, true_implies, eval_powF hμ, eval_ratioF, hone, hpair, horder, hdouble, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one, pow_one, event_and, event_guardF,
    event_patternF, event_testF, event_shownF, event_groupReportsF, event_threeReportsF,
    event_fourReportsF, event_reportsF, event_portReportsF, List.map_map, Function.comp_def,
    event_doubleF]
  exact ⟨fun h => ⟨⟨⟨h.guard_one, h.guard_two⟩, h.insensitive⟩, ⟨⟨⟨⟨⟨⟨⟨h.one_group, h.one_of_two⟩,
    h.two_display⟩, h.two_groups⟩, h.three_groups⟩, h.four_groups⟩, h.port_one⟩, h.port_two⟩,
      h.double⟩, fun ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨⟨⟨⟨⟨h₄, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩, h₁₁⟩, h₁₂⟩ =>
        ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩

/-! ### Degrees -/

/-- The degrees of the precise rows. -/
theorem degree_le_of_mem_high : ∀ r ∈ high, ∀ m ∈ r, m.1.2.1 ≤ 160 ∧ m.1.2.2 ≤ 160 := by
  simp only [high, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
  simp [powF, ratioF]

/-- The degrees of the row of a table in `s` are at most `160`, and the degrees in `t` are at most
its order. -/
theorem degree_le_of_mem_low : ∀ q ∈ low, q.2 ≤ 160 ∧ ∀ m ∈ q.1, m.1.2.1 ≤ 160 ∧ m.1.2.2 ≤ q.2 := by
  have key {φs : List (ConnFormula RegTerminal)} {e i : ℕ} {p : List (ℤ × ℕ)} (he : e ≤ 160)
      (hi : i ≤ 157) (hp : ∀ c ∈ p, c.2 ≤ 3) : (tableF φs e i p).2 ≤ 160 ∧
        ∀ m ∈ (tableF φs e i p).1, m.1.2.1 ≤ 160 ∧ m.1.2.2 ≤ (tableF φs e i p).2 := by
    refine ⟨he, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun φ _ => ?_,
      List.forall_mem_map.2 fun c hc => ⟨?_, le_rfl⟩⟩⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have := hp c hc
      dsimp only
      omega
  have hone : ∀ c ∈ [((6 : ℤ), 0)], c.2 ≤ 3 := by simp
  have hpair (a : Fin 3) : ∀ c ∈ pairPoly a, c.2 ≤ 3 := fun _ => snd_le_of_mem_pairPoly
  have horder (r : ℕ) : ∀ c ∈ orderPoly r, c.2 ≤ 3 := fun _ => snd_le_of_mem_orderPoly
  have hdouble : ∀ c ∈ doublePoly, c.2 ≤ 3 := fun _ => snd_le_of_mem_doublePoly
  simp only [low, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.forall_mem_singleton]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intros <;>
    exact key (by norm_num) (by norm_num) (by apply_assumption)

end Percolation.SiteRows
