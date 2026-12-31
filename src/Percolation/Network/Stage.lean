/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.FreshExterior

/-!
# Stages of two independent copies

Outline: `GUIDE.md` §9.1.

A colouring `D = (red, blue)` is a pair of configurations of the hyperedges, weighted by two
independent Bernoulli copies (`Network.pairWeight`). A list of steps `(x₁, i₁), …, (xₘ, iₘ)`
explores, one after the other, the cluster of `xⱼ` in the colour `iⱼ` after the deletion of
everything explored before (`Network.explore`). A hyperedge has class `j` when the `j`-th explored
set is the first one it meets, and class `0` when it meets none (`Network.edgeClass`). The stage
with the classes `J` exchanges the two colours on the hyperedges whose class lies in `J`
(`Network.stage`).

* `Network.stage_flipSteps_stage`: the stage with the colour of the steps in `J` flipped undoes the
  stage. An `i`-cluster has no open `i`-hyperedge leaving it, so after the exchange it is the
  cluster of the other colour, and the image has the same explored sets.
* `Network.stage_bijective`, `Network.pairWeight_stage`, `Network.sum_pairWeight_comp_stage`: a
  stage is a bijection of the colourings that preserves the weight, so sums against the weight are
  invariant under it.
* `Network.sum_pairWeight_mul`: the weight of the colourings factors over the two colours.
* `Network.swapOn S`, `Network.swapAt e`: the exchange of the two colours on a set of hyperedges,
  and on one hyperedge. It is an involution that preserves the weight.

No `IsBond` hypothesis is needed: everything holds for hyperedges.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-- A colouring: a red configuration and a blue configuration (two independent copies). -/
abbrev Colouring (E : Type*) := (E → Bool) × (E → Bool)

/-- The configuration of the colour `i`: `true` is red, `false` is blue. -/
def colour (D : Colouring E) (i : Bool) : E → Bool :=
  if i then D.1 else D.2

/-- The weight of a colouring under two independent copies with probabilities `p`. -/
noncomputable def pairWeight [Fintype E] (p : E → ℝ) (D : Colouring E) : ℝ :=
  bernWeight p D.1 * bernWeight p D.2

/-- The steps of the inverse stage: the colour of the `j`-th step is flipped when `j ∈ J`. -/
def flipSteps (s : List (V × Bool)) (J : Finset ℕ) : List (V × Bool) :=
  s.mapIdx fun j xi => (xi.1, xor xi.2 (decide (j + 1 ∈ J)))

/-- Flipping the steps twice gives the steps back. -/
@[simp]
theorem flipSteps_flipSteps (s : List (V × Bool)) (J : Finset ℕ) :
    flipSteps (flipSteps s J) J = s := by
  simp [flipSteps, List.mapIdx_mapIdx, Function.comp_def, List.mapIdx_eq_iff]

/-- With the classes `{0}` no step is flipped. -/
@[simp]
theorem flipSteps_singleton_zero (s : List (V × Bool)) : flipSteps s {0} = s := by
  simp [flipSteps, List.mapIdx_eq_iff]

/-! ### Basic API -/

variable {G} in
/-- The red configuration. -/
@[simp]
theorem colour_true (D : Colouring E) : colour D true = D.1 :=
  rfl

variable {G} in
/-- The blue configuration. -/
@[simp]
theorem colour_false (D : Colouring E) : colour D false = D.2 :=
  rfl

section Stage

variable [Fintype V] [DecidableEq V]

/-- The sets explored by the steps `(x₁, i₁), …, (xₘ, iₘ)` after the set `U`: the cluster of `xⱼ` in
the colour `iⱼ` after the deletion of everything explored before it, or `∅` if `xⱼ` was explored
before. -/
noncomputable def explore : List (V × Bool) → Finset V → Colouring E → List (Finset V)
  | [], _, _ => []
  | (x, i) :: s, U, D =>
    (if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) ::
      explore s (U ∪ if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) D

/-- The class of a hyperedge under the steps `s`: the least `j ≥ 1` such that it meets the `j`-th
explored set, and `0` if it meets none. -/
noncomputable def edgeClass (s : List (V × Bool)) (D : Colouring E) (e : E) : ℕ :=
  ((G.explore s ∅ D).findIdx? fun K => decide ¬Disjoint (G.members e) K).elim 0 (· + 1)

/-- The stage with the steps `s` and the set of classes `J`: the two colours are exchanged on the
hyperedges whose class lies in `J`. -/
noncomputable def stage (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) : Colouring E :=
  (fun e => if G.edgeClass s D e ∈ J then D.2 e else D.1 e,
    fun e => if G.edgeClass s D e ∈ J then D.1 e else D.2 e)

/-- No steps explore nothing. -/
@[simp]
theorem explore_nil (U : Finset V) (D : Colouring E) : G.explore [] U D = [] :=
  rfl

/-- One more step: the cluster of its vertex in its colour after the deletion of `U`, or `∅`. -/
theorem explore_cons (x : V) (i : Bool) (s : List (V × Bool)) (U : Finset V) (D : Colouring E) :
    G.explore ((x, i) :: s) U D =
      (if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) ::
        G.explore s (U ∪ if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) D :=
  rfl

/-- A step at an unexplored vertex explores its cluster after the deletion of `U`. -/
theorem explore_cons_of_notMem {x : V} (i : Bool) (s : List (V × Bool)) {U : Finset V}
    (D : Colouring E) (hx : x ∉ U) :
    G.explore ((x, i) :: s) U D = G.cluster (G.avoid U (colour D i)) {x} ::
      G.explore s (U ∪ G.cluster (G.avoid U (colour D i)) {x}) D := by
  simp [explore_cons, hx]

/-- There is one explored set per step. -/
@[simp]
theorem length_explore (s : List (V × Bool)) (U : Finset V) (D : Colouring E) :
    (G.explore s U D).length = s.length := by
  induction s generalizing U with
  | nil => rfl
  | cons xi s ih =>
    obtain ⟨x, i⟩ := xi
    simp [explore_cons, ih]

/-- One step explores the cluster of its vertex in its colour. -/
@[simp]
theorem explore_singleton (x : V) (i : Bool) (D : Colouring E) :
    G.explore [(x, i)] ∅ D = [G.cluster (colour D i) {x}] := by
  simp [explore_cons, avoid_empty]

/-- Two steps explore the cluster `K` of the first vertex and then, unless the second vertex lies in
`K`, the cluster of the second vertex after the deletion of `K`. -/
theorem explore_pair (x y : V) (i j : Bool) (D : Colouring E) :
    G.explore [(x, i), (y, j)] ∅ D = [G.cluster (colour D i) {x},
      if y ∈ G.cluster (colour D i) {x} then ∅ else
        G.cluster (G.avoid (G.cluster (colour D i) {x}) (colour D j)) {y}] := by
  simp [explore_cons, avoid_empty]

/-- A hyperedge has class `0` exactly when it meets no explored set. -/
theorem edgeClass_eq_zero_iff {s : List (V × Bool)} {D : Colouring E} {e : E} :
    G.edgeClass s D e = 0 ↔ ∀ K ∈ G.explore s ∅ D, Disjoint (G.members e) K := by
  unfold edgeClass
  cases hf : (G.explore s ∅ D).findIdx? (fun K => decide ¬Disjoint (G.members e) K) with
  | none =>
    simp only [Option.elim_none, true_iff]
    intro K hK
    simpa using List.findIdx?_eq_none_iff.1 hf K hK
  | some j =>
    rw [List.findIdx?_eq_some_iff_getElem] at hf
    obtain ⟨hj, hp, -⟩ := hf
    simp only [Option.elim_some]
    exact iff_of_false (Nat.succ_ne_zero j) fun h =>
      (of_decide_eq_true hp) (h _ (List.getElem_mem hj))

/-- **The class of a hyperedge**: it is `j + 1` exactly when the hyperedge meets the `j`-th explored
set and none of the earlier ones. -/
theorem edgeClass_eq_succ_iff {s : List (V × Bool)} {D : Colouring E} {e : E} {j : ℕ} :
    G.edgeClass s D e = j + 1 ↔ ∃ h : j < s.length,
      ¬Disjoint (G.members e) ((G.explore s ∅ D)[j]'(by simpa using h)) ∧
        ∀ (i : ℕ) (hi : i < j),
          Disjoint (G.members e) ((G.explore s ∅ D)[i]'(by simp; omega)) := by
  have key : G.edgeClass s D e = j + 1 ↔
      (G.explore s ∅ D).findIdx? (fun K => decide ¬Disjoint (G.members e) K) = some j := by
    unfold edgeClass
    cases hf : (G.explore s ∅ D).findIdx? (fun K => decide ¬Disjoint (G.members e) K) <;> simp
  rw [key, List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h, hp, hlt⟩
    exact ⟨by simpa using h, by simpa using hp, fun i hi => by simpa using hlt i hi⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨by simpa using h, by simpa using h1, fun i hi => by simpa using h2 i hi⟩

/-- The red configuration after a stage. -/
@[simp]
theorem stage_fst_apply (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) (e : E) :
    (G.stage s J D).1 e = if G.edgeClass s D e ∈ J then D.2 e else D.1 e :=
  rfl

/-- The blue configuration after a stage. -/
@[simp]
theorem stage_snd_apply (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) (e : E) :
    (G.stage s J D).2 e = if G.edgeClass s D e ∈ J then D.1 e else D.2 e :=
  rfl

/-- The configuration of each colour after a stage. -/
theorem colour_stage (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) (i : Bool) (e : E) :
    colour (G.stage s J D) i e =
      if G.edgeClass s D e ∈ J then colour D (!i) e else colour D i e := by
  cases i <;> simp

/-! ### The inverse of a stage -/

/-- **The explored sets after an exchange.** Let the colours of `D'` be those of `D`, exchanged on
the hyperedges whose label `c` lies in `J`, and let every hyperedge that meets the `j`-th set
explored from `U`, but not `U` or an earlier set, have the label `k + j + 1`. Then the steps with
the colour of the `j`-th step flipped when `k + j + 1 ∈ J` explore from `U` the same sets in
`D'`. -/
theorem explore_mapIdx_flip {c : E → ℕ} {J : Finset ℕ} {D D' : Colouring E}
    (hD : ∀ i e, colour D' i e = if c e ∈ J then colour D (!i) e else colour D i e)
    (t : List (V × Bool)) (U : Finset V) (k : ℕ)
    (hc : ∀ e j, Disjoint (G.members e) U →
      (G.explore t U D).findIdx? (fun K => decide ¬Disjoint (G.members e) K) = some j →
        c e = k + j + 1) :
    G.explore (t.mapIdx fun j xi => (xi.1, xor xi.2 (decide (k + j + 1 ∈ J)))) U D' =
      G.explore t U D := by
  induction t generalizing U k with
  | nil => rfl
  | cons xi t ih =>
    obtain ⟨x, i⟩ := xi
    have hk : ∀ j : ℕ, k + (j + 1) + 1 = k + 1 + j + 1 := fun j => by omega
    have hhead : (if x ∈ U then ∅ else
          G.cluster (G.avoid U (colour D' (xor i (decide (k + 0 + 1 ∈ J))))) {x})
        = if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x} := by
      by_cases hx : x ∈ U
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        have hagree : ∀ e ∈ G.readSet U (G.cluster (G.avoid U (colour D i)) {x}),
            colour D' (xor i (decide (k + 0 + 1 ∈ J))) e = colour D i e := by
          intro e he
          rw [mem_readSet] at he
          have hce : c e = k + 0 + 1 := hc e 0 he.1 (by
            rw [G.explore_cons_of_notMem i t D hx, List.findIdx?_cons]
            simp [he.2])
          rw [hD, hce]
          by_cases hJ : k + 0 + 1 ∈ J
          · simp only [hJ, ↓reduceIte, decide_true, Bool.xor_true, Bool.not_not]
          · simp only [hJ, ↓reduceIte, decide_false, Bool.xor_false]
        have key := G.dependsOn_cluster_avoid_eq U {x} (G.cluster (G.avoid U (colour D i)) {x})
          hagree
        exact Eq.mp key.symm rfl
    have hc' : ∀ e j, Disjoint (G.members e)
          (U ∪ if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) →
        (G.explore t (U ∪ if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) D).findIdx?
          (fun K => decide ¬Disjoint (G.members e) K) = some j → c e = k + 1 + j + 1 := by
      intro e j hd hf
      obtain ⟨hdU, hdK⟩ := Finset.disjoint_union_right.1 hd
      have h1 := hc e (j + 1) hdU (by
        rw [G.explore_cons, List.findIdx?_cons, hf]
        simp [hdK])
      omega
    have htail := ih (U ∪ if x ∈ U then ∅ else G.cluster (G.avoid U (colour D i)) {x}) (k + 1) hc'
    simp only [List.mapIdx_cons, hk]
    rw [G.explore_cons, G.explore_cons, hhead, htail]

/-- The image of a stage explores, with the flipped steps, the same sets. -/
theorem explore_flipSteps_stage (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) :
    G.explore (flipSteps s J) ∅ (G.stage s J D) = G.explore s ∅ D := by
  have := G.explore_mapIdx_flip (c := G.edgeClass s D) (J := J) (D := D)
    (D' := G.stage s J D) (G.colour_stage s J D) s ∅ 0 fun e j _ hj => by
      rw [edgeClass, hj, Option.elim_some, Nat.zero_add]
  simpa [flipSteps] using this

/-- The stage with the classes `{0}` does not change the explored sets. -/
theorem explore_stage_singleton_zero (s : List (V × Bool)) (D : Colouring E) :
    G.explore s ∅ (G.stage s {0} D) = G.explore s ∅ D := by
  simpa using G.explore_flipSteps_stage s {0} D

/-- The stage with the classes `{0}` exchanges the colours off the explored sets: after the
deletion of a set that contains every explored set, the red configuration of the image is the blue
configuration. -/
theorem avoid_stage_singleton_zero_fst {s : List (V × Bool)} {W : Finset V} {D : Colouring E}
    (hW : ∀ K ∈ G.explore s ∅ D, K ⊆ W) :
    G.avoid W (G.stage s {0} D).1 = G.avoid W D.2 := by
  funext e
  by_cases h : Disjoint (G.members e) W
  · have : G.edgeClass s D e = 0 := G.edgeClass_eq_zero_iff.2 fun K hK => h.mono_right (hW K hK)
    simp [avoid_apply, this]
  · simp [avoid_apply, h]

/-- The image of a stage has, under the flipped steps, the same classes. -/
theorem edgeClass_flipSteps_stage (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) :
    G.edgeClass (flipSteps s J) (G.stage s J D) = G.edgeClass s D := by
  funext e
  simp only [edgeClass, explore_flipSteps_stage]

/-- **The inverse of a stage**: the stage with the flipped steps undoes it. The explored sets of the
image are those of the colouring, so the classes are the same. -/
theorem stage_flipSteps_stage (s : List (V × Bool)) (J : Finset ℕ) (D : Colouring E) :
    G.stage (flipSteps s J) J (G.stage s J D) = D := by
  ext e <;> by_cases h : G.edgeClass s D e ∈ J <;>
    simp [stage_fst_apply, stage_snd_apply, edgeClass_flipSteps_stage, h]

/-- A stage is a bijection of the colourings. -/
theorem stage_bijective (s : List (V × Bool)) (J : Finset ℕ) :
    Function.Bijective (G.stage s J) := by
  refine ⟨Function.LeftInverse.injective (G.stage_flipSteps_stage s J), fun D => ?_⟩
  exact ⟨_, by simpa using G.stage_flipSteps_stage (flipSteps s J) J D⟩

/-- A stage preserves the weight of two independent copies. -/
theorem pairWeight_stage [Fintype E] (p : E → ℝ) (s : List (V × Bool)) (J : Finset ℕ)
    (D : Colouring E) : pairWeight p (G.stage s J D) = pairWeight p D := by
  simp only [pairWeight, bernWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : G.edgeClass s D e ∈ J <;> simp [h, mul_comm]

variable [Fintype E] [DecidableEq E]

/-- Sums against the weight of two independent copies are invariant under a stage. -/
theorem sum_pairWeight_comp_stage (p : E → ℝ) (s : List (V × Bool)) (J : Finset ℕ)
    (f : Colouring E → ℝ) :
    ∑ D, pairWeight p D * f (G.stage s J D) = ∑ D, pairWeight p D * f D := by
  calc ∑ D, pairWeight p D * f (G.stage s J D)
      = ∑ D, pairWeight p (G.stage s J D) * f (G.stage s J D) := by
        simp only [pairWeight_stage]
    _ = ∑ D, pairWeight p D * f D :=
        (G.stage_bijective s J).sum_comp fun D => pairWeight p D * f D

end Stage

/-! ### Two independent copies -/

section Copies

variable [Fintype E]

/-- Under probabilities in `[0, 1]` the weights of the colourings are nonnegative. -/
theorem pairWeight_nonneg {p : E → ℝ} (hp : IsBias p) (D : Colouring E) : 0 ≤ pairWeight p D :=
  mul_nonneg (bernWeight_nonneg hp D.1) (bernWeight_nonneg hp D.2)

/-- The weight of two independent copies is symmetric in the two colours. -/
theorem pairWeight_swap (p : E → ℝ) (D : Colouring E) : pairWeight p D.swap = pairWeight p D :=
  mul_comm _ _

variable [DecidableEq E]

/-- The weight of two independent copies factors over the two colours. -/
theorem sum_pairWeight_mul (p : E → ℝ) (f g : (E → Bool) → ℝ) :
    ∑ D : Colouring E, pairWeight p D * (f D.1 * g D.2) = bernExp p f * bernExp p g := by
  rw [Fintype.sum_prod_type, bernExp, bernExp, Finset.sum_mul_sum]
  simp only [pairWeight]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Sums against the weight of two independent copies are invariant under the exchange of the
colours. -/
theorem sum_pairWeight_comp_swap (p : E → ℝ) (f : Colouring E → ℝ) :
    ∑ D, pairWeight p D * f D.swap = ∑ D, pairWeight p D * f D := by
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun D => ?_
  rw [Equiv.prodComm_apply, pairWeight_swap]

/-- The red copy has the law of one copy. -/
theorem sum_pairWeight_fst (p : E → ℝ) (f : (E → Bool) → ℝ) :
    ∑ D : Colouring E, pairWeight p D * f D.1 = bernExp p f := by
  simpa [bernExp_const] using sum_pairWeight_mul p f fun _ => 1

/-- The blue copy has the law of one copy. -/
theorem sum_pairWeight_snd (p : E → ℝ) (f : (E → Bool) → ℝ) :
    ∑ D : Colouring E, pairWeight p D * f D.2 = bernExp p f := by
  rw [← sum_pairWeight_comp_swap]
  exact sum_pairWeight_fst p f

end Copies

/-! ### Exchanging the colours on a set of hyperedges -/

section Exchange

variable [DecidableEq E]

/-- The colouring with the two colours exchanged on the hyperedges in `S`. -/
def swapOn (S : Finset E) (D : Colouring E) : Colouring E :=
  (S.piecewise D.2 D.1, S.piecewise D.1 D.2)

/-- The red configuration after an exchange on `S`. -/
@[simp]
theorem swapOn_fst_apply (S : Finset E) (D : Colouring E) (e : E) :
    (swapOn S D).1 e = if e ∈ S then D.2 e else D.1 e :=
  rfl

/-- The blue configuration after an exchange on `S`. -/
@[simp]
theorem swapOn_snd_apply (S : Finset E) (D : Colouring E) (e : E) :
    (swapOn S D).2 e = if e ∈ S then D.1 e else D.2 e :=
  rfl

/-- Exchanging twice on the same set gives the colouring back. -/
@[simp]
theorem swapOn_swapOn (S : Finset E) (D : Colouring E) : swapOn S (swapOn S D) = D := by
  ext e <;> simp only [swapOn_fst_apply, swapOn_snd_apply] <;> split_ifs <;> rfl

/-- An exchange keeps the hyperedges that are open in both colours. -/
theorem swapOn_fst_inf_snd (S : Finset E) (D : Colouring E) :
    (swapOn S D).1 ⊓ (swapOn S D).2 = D.1 ⊓ D.2 := by
  funext e
  simp only [Pi.inf_apply, swapOn_fst_apply, swapOn_snd_apply]
  split_ifs <;> first | exact inf_comm _ _ | rfl

/-- An exchange keeps the hyperedges that are open in one of the colours. -/
theorem swapOn_fst_sup_snd (S : Finset E) (D : Colouring E) :
    (swapOn S D).1 ⊔ (swapOn S D).2 = D.1 ⊔ D.2 := by
  funext e
  simp only [Pi.sup_apply, swapOn_fst_apply, swapOn_snd_apply]
  split_ifs <;> first | exact sup_comm _ _ | rfl

/-- The colouring in which the two colours of the hyperedge `e` are exchanged. -/
def swapAt (e : E) : Colouring E → Colouring E :=
  swapOn {e}

/-- The two configurations after the exchange of the colours of `e`. -/
theorem swapAt_eq (e : E) (D : Colouring E) :
    swapAt e D = (Function.update D.1 e (D.2 e), Function.update D.2 e (D.1 e)) :=
  Prod.ext (piecewise_singleton D.2 D.1 e) (piecewise_singleton D.1 D.2 e)

variable [Fintype E]

/-- An exchange keeps the weight of two independent copies. -/
@[simp]
theorem pairWeight_swapOn (p : E → ℝ) (S : Finset E) (D : Colouring E) :
    pairWeight p (swapOn S D) = pairWeight p D := by
  simp only [pairWeight, bernWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ S <;> simp [he, mul_comm]

/-- The exchange of the colours of one hyperedge keeps the weight of two independent copies. -/
@[simp]
theorem pairWeight_swapAt (p : E → ℝ) (e : E) (D : Colouring E) :
    pairWeight p (swapAt e D) = pairWeight p D :=
  pairWeight_swapOn p {e} D

/-- Sums against the weight of two independent copies are invariant under an exchange. -/
theorem sum_pairWeight_comp_swapOn (p : E → ℝ) (S : Finset E) (f : Colouring E → ℝ) :
    ∑ D, pairWeight p D * f (swapOn S D) = ∑ D, pairWeight p D * f D := by
  have hinv : Function.Involutive (swapOn S) := swapOn_swapOn S
  rw [← hinv.bijective.sum_comp fun D => pairWeight p D * f D]
  simp only [pairWeight_swapOn]

end Exchange

end Percolation.Network
