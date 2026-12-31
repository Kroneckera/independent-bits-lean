/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.Views
public import Percolation.Undecidability.Ruler.Geometry

/-!
# Cut tests for the three-group ruler

See `GUIDE.md` §10. The tests compare separation probabilities for specified active views, with
different tolerances for first- and second-order readings. The hypotheses also control
covariances between environments.
-/

@[expose] public section

open Finset

namespace Percolation.SiteRuler

/-! ### Ruler parameters -/

/-- Symbolic exponent `2 ^ 20` for the admissible scale. -/
def rulerScaleExp : ℕ :=
  2 ^ 20

/-- Parameter assumptions of the name ruler:
`0 < a ≤ 2 ^ (-2 ^ 20)` and `a ^ (1 / 2 ^ 20) ≤ s ≤ 1` (stated algebraically without `rpow` as
`a * 2 ^ (2 ^ 20) ≤ 1` and `a ≤ s ^ (2 ^ 20)`). -/
structure RulerParams (a s : ℝ) : Prop where
  /-- The scale is positive. -/
  a_pos : 0 < a
  /-- The scale satisfies the uniform upper bound. -/
  a_le : a * (2 : ℝ) ^ rulerScaleExp ≤ 1
  /-- The parameter to be measured is positive. -/
  s_pos : 0 < s
  /-- The parameter is at most one. -/
  s_le_one : s ≤ 1
  /-- The scale is small compared with the parameter. -/
  a_le_s_pow : a ≤ s ^ rulerScaleExp

/-- The common guard rate is positive. -/
theorem RulerParams.t_pos {a s : ℝ} (hp : RulerParams a s) : 0 < a ^ 2 :=
  sq_pos_of_pos hp.a_pos

/-- The scale is strictly below one. -/
theorem RulerParams.a_lt_one {a s : ℝ} (hp : RulerParams a s) : a < 1 := by
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ rulerScaleExp := by
    have hge : 1 ≤ rulerScaleExp := by simp [rulerScaleExp]
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ rulerScaleExp := pow_le_pow_right₀ (by norm_num) hge
  have h2 : a * 2 ≤ 1 := by
    calc a * 2 ≤ a * (2 : ℝ) ^ rulerScaleExp := mul_le_mul_of_nonneg_left h1 hp.a_pos.le
      _ ≤ 1 := hp.a_le
  linarith

/-- The common guard rate is strictly below one. -/
theorem RulerParams.t_lt_one {a s : ℝ} (hp : RulerParams a s) : a ^ 2 < 1 := by
  nlinarith [hp.a_pos, hp.a_lt_one]

/-! ### Ruler cuts on a contact experiment -/

/-- A cut test on the 18 ports: an active `view`, a `red` subset, and a `blue` subset. -/
structure RulerCut where
  /-- Active ports forming the view `S`. -/
  view : Finset Port18
  /-- Red colored ports (subset of `view`). -/
  red : Finset Port18
  /-- Blue colored ports (subset of `view`, disjoint from `red`). -/
  blue : Finset Port18
  deriving DecidableEq

/-- Standard cut coloring `red` red and `view \ red` blue. -/
def RulerCut.ofRed (view red : Finset Port18) : RulerCut :=
  ⟨view, red, view \ red⟩

/-- The cut event on a port observation `y`: no red port is connected to any blue port. -/
def RulerCut.holds {L : Type*} (c : RulerCut) (y : PortObs 18 L) : Prop :=
  ∀ r ∈ c.red, ∀ b ∈ c.blue, ¬y.2 (.inr (port18Equiv r)) (.inr (port18Equiv b))

/-- `RulerCut.holds` is antitone in the observation `y`. -/
theorem RulerCut.holds_anti {L : Type*} (c : RulerCut) {y₁ y₂ : PortObs 18 L}
    (hle : y₁ ≤ y₂) (h : c.holds y₂) : c.holds y₁ :=
  fun r hr b hb hconn => h r hr b hb (hle.2 hconn)

/-- The image of a cut's view in `Fin 18`. -/
def RulerCut.viewFin (c : RulerCut) : Finset (Fin 18) :=
  c.view.map port18Equiv.toEmbedding

open scoped Classical in
/-- Within-environment conditional cut probability in a contact experiment. -/
noncomputable def condCutProb {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (c : RulerCut) (z : ce.Env) : ℝ :=
  ce.condPatternExp c.viewFin (fun y => if c.holds y then 1 else 0) z

/-- Unconditional cut probability in a contact experiment (averaged over environments). -/
noncomputable def cutProb {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (c : RulerCut) : ℝ :=
  ce.envExp (condCutProb ce c)

/-- Cut probability in a fixed environment lies in `[0, 1]`. -/
theorem condCutProb_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (c : RulerCut) (z : ce.Env) :
    condCutProb ce c z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold condCutProb ContactExperiment.condPatternExp
  have hw_nn : ∀ W : (i : Fin 18) → Finset (Fin (ce.numSites z i)),
      0 ≤ ∏ i, ce.activeWordProb z i (W i) := fun W =>
    prod_nonneg fun i _ => ce.activeWordProb_nonneg z i (ht i).le _
  have hw_sum : ∑ W : (i : Fin 18) → Finset (Fin (ce.numSites z i)),
      ∏ i, ce.activeWordProb z i (W i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (ht i)
  refine ⟨sum_nonneg fun W _ => mul_nonneg (hw_nn W) (by dsimp only; split_ifs <;> norm_num), ?_⟩
  calc ∑ W, (∏ i, ce.activeWordProb z i (W i)) *
        (if c.holds (ce.viewObs z c.viewFin W) then (1 : ℝ) else 0)
      ≤ ∑ W, (∏ i, ce.activeWordProb z i (W i)) * 1 :=
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw_nn W)
    _ = 1 := by simp [hw_sum]

/-- Cut probability lies in `[0, 1]`. -/
theorem cutProb_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (c : RulerCut) :
    cutProb ce c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ce.envExp_nonneg fun z => (condCutProb_mem_Icc ce ht c z).1, ?_⟩
  calc ce.envExp (condCutProb ce c) ≤ ce.envExp (fun _ => 1) :=
        ce.envExp_mono fun z => (condCutProb_mem_Icc ce ht c z).2
    _ = 1 := ce.envExp_const 1

/-! ### Explicit ruler cuts (Tests 1–5) -/

/-- Test 1: forbidden external pair separation cut. -/
def forbiddenPairCut (e : Port18 × Port18) : RulerCut :=
  ⟨{e.1, e.2}, {e.1}, {e.2}⟩

/-- Test 1: internal triple single-red cuts and uncolored two-port separation. -/
def tripleCut1 (u v w : Port18) : RulerCut := ⟨{u, v, w}, {u}, {v, w}⟩
/-- Isolate the second port in a three-port view. -/
def tripleCut2 (u v w : Port18) : RulerCut := ⟨{u, v, w}, {v}, {u, w}⟩
/-- Isolate the third port in a three-port view. -/
def tripleCut3 (u v w : Port18) : RulerCut := ⟨{u, v, w}, {w}, {u, v}⟩
/-- Separate the first two ports with the third present but uncoloured. -/
def tripleSepCut (u v w : Port18) : RulerCut := ⟨{u, v, w}, {u}, {v}⟩

/-- Test 1: one-group display cut `D_P^*` (chunk `false` red, chunk `true` blue). -/
def displayCut (P : Fin 3) : RulerCut :=
  ⟨groupPorts P, chunkPorts P false, chunkPorts P true⟩

/-- One board of two groups `P, Q`: chunk `c` of `P` together with its facing chunk in `Q`. -/
def board (P Q : Fin 3) (c : Bool) : Finset Port18 :=
  chunkPorts P c ∪ chunkPorts Q (facingChunk P Q c)

/-- Test 2: two-group display cut `D^*_{PQ}` (board `false` red, board `true` blue). -/
def twoGroupDisplayCut (P Q : Fin 3) : RulerCut :=
  ⟨groupPorts P ∪ groupPorts Q, board P Q false, board P Q true⟩

/-- Test 2: isolated-vertex cut on board `c` of `(P, Q)` (`v` red, rest of board `c` blue,
other board `!c` red). -/
def isolatedBoardCut (P Q : Fin 3) (c : Bool) (v : Port18) : RulerCut :=
  ⟨groupPorts P ∪ groupPorts Q, insert v (board P Q (!c)), (board P Q c).erase v⟩

/-- Test 2: spanning-tree edge cut for edge `e` of `P` and shift `r : ZMod 3` from `P` to `Q`. -/
def treeEdgeCut (P Q : Fin 3) (e : Port18 × Port18) (r : ZMod 3) : RulerCut :=
  RulerCut.ofRed (groupPorts P ∪ groupPorts Q)
    {e.1, e.2, matePort e.1 Q r, matePort e.2 Q r}

/-- Fixed spanning-tree edge `((P, false, 0), (P, true, 0))` used for `m_r`. -/
def fixedTreeEdge (P : Fin 3) : Port18 × Port18 :=
  ((P, false, 0), (P, true, 0))

/-- The distinguished edge belongs to the spanning tree. -/
theorem fixedTreeEdge_mem (P : Fin 3) : fixedTreeEdge P ∈ spanningTreeEdges P := by
  simp [fixedTreeEdge, spanningTreeEdges]

/-- Test 3: full three-group agreement cut (position `0` in every chunk red). -/
def fullAgreeCut : RulerCut :=
  RulerCut.ofRed univ (univ.filter fun x : Port18 => x.2.2 = 0)

/-- Test 4: one-opponent cut `K(S)` for center `x`, opponent `P`, and sign subset `S`. -/
def oneOppCut (x : Port18) (P : Fin 3) (S : Finset (ZMod 3)) : RulerCut :=
  RulerCut.ofRed (insert x (groupPorts P)) (S.image (matePort x P))

/-- Test 5: two-opponent cut `K_r(S, T)` for center `x`, opponents `(P, Q) = opponents x.1`,
shift `r` from `P` to `Q`, and sign subsets `S, T` (at least one nonempty). -/
def twoOppCut (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) : RulerCut :=
  let P := (opponents x.1).1
  let Q := (opponents x.1).2
  let redP := S.image (matePort x P)
  let redPQ := S.image fun u => matePort (matePort x P u) Q r
  let redQ := T.image (matePort x Q)
  let redQP := T.image fun u => matePort (matePort x Q u) P (-r)
  RulerCut.ofRed (insert x (groupPorts P ∪ groupPorts Q)) (redP ∪ redPQ ∪ redQ ∪ redQP)

/-- The `21` two-opponent `(r, S, T)` cut queries required for each center port `x` in Test 5. -/
def twoOppQueries : List (ZMod 3 × Finset (ZMod 3) × Finset (ZMod 3)) :=
  [ (0, {0}, ∅), (0, ∅, {0}), (0, {0}, {0}),
    (0, {1}, ∅), (0, ∅, {2}), (0, {1}, {2}),
    (0, {2}, ∅), (0, ∅, {1}), (0, {2}, {1}),
    (1, {1}, ∅), (1, ∅, {0, 2}), (1, {1}, {0, 2}),
    (1, {0, 1}, ∅), (1, ∅, {2}), (1, {0, 1}, {2}),
    (2, {0, 2}, ∅), (2, ∅, {1}), (2, {0, 2}, {1}),
    (2, {2}, ∅), (2, ∅, {0, 1}), (2, {2}, {0, 1}) ]

/-! ### Test 5 bracket functionals on any cut-reading function `val : RulerCut → ℝ` -/

/-- `m_r` for `(P, Q)` (`P < Q`) evaluated from a cut-reading function `val`. -/
def cutMr (val : RulerCut → ℝ) (P Q : Fin 3) (r : ZMod 3) : ℝ :=
  val (treeEdgeCut P Q (fixedTreeEdge P) r)

/-- `K_r(S, T)` evaluated from a cut-reading function `val` (using `m_r` when `S = T = ∅`). -/
def cutKr (val : RulerCut → ℝ) (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) : ℝ :=
  if S = ∅ ∧ T = ∅ then cutMr val (opponents x.1).1 (opponents x.1).2 r
  else val (twoOppCut x r S T)

/-- `[U_S]_r = m_r - K_r(S, ∅)`. -/
def brU (val : RulerCut → ℝ) (x : Port18) (r : ZMod 3) (S : Finset (ZMod 3)) : ℝ :=
  cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r S ∅

/-- `[V_T]_r = m_r - K_r(∅, T)`. -/
def brV (val : RulerCut → ℝ) (x : Port18) (r : ZMod 3) (T : Finset (ZMod 3)) : ℝ :=
  cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r ∅ T

/-- `[U_S V_T]_r = m_r - K_r(S, ∅) - K_r(∅, T) + K_r(S, T)`. -/
def brUV (val : RulerCut → ℝ) (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) : ℝ :=
  cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r S ∅ -
    cutKr val x r ∅ T + cutKr val x r S T

/-- The linear combination `J` of Test 5 at center `x`. -/
def rulerJ (val : RulerCut → ℝ) (x : Port18) : ℝ :=
  (brU val x 1 {1} + brV val x 1 {2}) +
    (brV val x 2 {1} + brU val x 2 {2}) +
    (brU val x 0 {1} + brU val x 0 {2})

/-- The quadratic combination `H` of Test 5 at center `x`. -/
def rulerH (val : RulerCut → ℝ) (x : Port18) : ℝ :=
  (brUV val x 1 {1} {0, 2} + brUV val x 1 {0, 1} {2}) +
    (brUV val x 2 {0, 2} {1} + brUV val x 2 {2} {0, 1}) +
    (brUV val x 0 {1} {2} + brUV val x 0 {2} {1})

/-! ### Complete ruler test predicate -/

/-- All cut tests (Tests 1–5) of the name ruler on a cut-reading function `val`
with tolerances `ε₁` (for `≃`, nominal `a`) and `ε₃` (for `≡`, nominal `a ^ 3`). -/
structure RulerCutBounds (val : RulerCut → ℝ) (a s ε₁ ε₃ : ℝ) : Prop where
  /-- Test 1a: forbidden external pairs are separated (`≡ 1`). -/
  forbidden : ∀ e ∈ nonfacingPairs, |val (forbiddenPairCut e) - 1| ≤ ε₃
  /-- Test 1b: internal triples have equal single-red and two-port separation cuts (`≡`). -/
  triple : ∀ t ∈ groupTriples,
    |val (tripleCut2 t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃ ∧
    |val (tripleCut3 t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃ ∧
    |val (tripleSepCut t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃
  /-- Test 1c: single-group displays `D_P^* ≃ s ^ 5`. -/
  display : ∀ P : Fin 3, |val (displayCut P) - s ^ 5| ≤ ε₁
  /-- Test 2a: two-group displays `D^*_{PQ} ≃ s ^ 10`. -/
  twoDisplay : ∀ P Q : Fin 3, P < Q → |val (twoGroupDisplayCut P Q) - s ^ 10| ≤ ε₁
  /-- Test 2b: isolated board vertices have probability `≡ 0`. -/
  isolated : ∀ P Q : Fin 3, P < Q → ∀ c : Bool, ∀ v ∈ board P Q c,
    |val (isolatedBoardCut P Q c v)| ≤ ε₃
  /-- Test 2c: tree-edge shift cuts sum to `D^*_{PQ}` (`≡`). -/
  treeSum : ∀ P Q : Fin 3, P < Q → ∀ e ∈ spanningTreeEdges P,
    |(∑ r : ZMod 3, val (treeEdgeCut P Q e r)) - val (twoGroupDisplayCut P Q)| ≤ ε₃
  /-- Test 2d: fixed tree-edge shift cuts `m_r ≃ s ^ 10 * π_r`. -/
  mr : ∀ P Q : Fin 3, P < Q → ∀ r : ZMod 3,
    |cutMr val P Q r - s ^ 10 * pairWeightZ s r| ≤ ε₁
  /-- Test 3: full three-group agreement cut `≃ s ^ 17`. -/
  fullAgree : |val fullAgreeCut - s ^ 17| ≤ ε₁
  /-- Test 4: one-opponent cuts `K(∅) - K(S) ≃ s ^ 5 * ∑_{u ∈ S} π_u`. -/
  oneOpp : ∀ (x : Port18) (P : Fin 3), P ≠ x.1 →
    ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
      |(val (displayCut P) - val (oneOppCut x P S)) - s ^ 5 * ∑ u ∈ S, pairWeightZ s u| ≤ ε₁
  /-- Test 5a: equality report `[U_0]_0 ≃ s ^ 12`. -/
  tieReport : ∀ x : Port18, |brU val x 0 {0} - s ^ 10 * s ^ 2| ≤ ε₁
  /-- Test 5b: equality mismatch `[U_0 + V_0 - 2 U_0 V_0]_0 ≃ 0`. -/
  tieMismatch : ∀ x : Port18,
    |brU val x 0 {0} + brV val x 0 {0} - 2 * brUV val x 0 {0} {0}| ≤ ε₁
  /-- Test 5c: quadratic second-hit relation `(1)` (`≡`). -/
  secondHit : ∀ x : Port18,
    |rulerH val x - a ^ 2 * (rulerJ val x - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))| ≤ ε₃

/-- Complete hypotheses of the name ruler: parameter bounds, all cut tests at `(a, a^3)`,
and environment covariance lower bound `-a` for every pair of cuts. -/
structure RulerHyp {L : Type*} {a s : ℝ} (ce : ContactExperiment 18 L (fun _ => a ^ 2)) : Prop where
  /-- Admissibility of the two parameters. -/
  params : RulerParams a s
  /-- All cut readings lie within the prescribed tolerances. -/
  cuts : RulerCutBounds (cutProb ce) a s a (a ^ 3)
  /-- Comparison of conditional cuts across environments. -/
  envCov_ge : ∀ c₁ c₂ : RulerCut, -a ≤ ce.envCov (condCutProb ce c₁) (condCutProb ce c₂)

open scoped Classical in
/-- Conditional probability of reaching an exterior terminal in a single-port view. -/
noncomputable def condOutputHit {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (l : L) (x : Port18) (z : ce.Env) : ℝ :=
  ce.condPatternExp {port18Equiv x}
    (fun y => if y.2 (.inl l) (.inr (port18Equiv x)) then 1 else 0) z

/-- Unconditional output hit probability `u = E[u_Z]` in single-port view `{x}`. -/
noncomputable def outputHit {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (l : L) (x : Port18) : ℝ :=
  ce.envExp (condOutputHit ce l x)

/-- The cut probability is the mean of the conditional readings. -/
theorem cutProb_def {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t) (c : RulerCut) :
    cutProb ce c = ce.envExp (condCutProb ce c) := rfl

/-- The hit probability is the mean of the single-port readings. -/
theorem outputHit_def {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (l : L) (x : Port18) : outputHit ce l x = ce.envExp (condOutputHit ce l x) := rfl

end Percolation.SiteRuler
