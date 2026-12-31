/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentScan

/-!
# Age bills and charges on atoms and components

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Expectation over the ordinary age experiment: uniform offset `b ∈ [12, 32]`, and duration
`v ~ Exp(α)` capped at `H = 3600 ln n`. -/
noncomputable def ordStepExp (n : ℝ) (f : ℝ → Bool → ℝ) : ℝ :=
  (1 / 20 : ℝ) * ∫ b in Set.Ioo (12 : ℝ) 32,
    ((∫ v in Set.Ioo (0 : ℝ) (stepCutoff n),
        hAlpha * Real.exp (-hAlpha * v) * f (b + v) false) +
      Real.exp (-hAlpha * stepCutoff n) * f (b + stepCutoff n) true)

/-- Averaged uncensored ordinary age density `p(L)` on `ℝ`. -/
noncomputable def ordDensity (n L : ℝ) : ℝ :=
  (1 / 20 : ℝ) * ∫ b in Set.Ioo (12 : ℝ) 32,
    if b < L ∧ L < b + stepCutoff n then hAlpha * Real.exp (-hAlpha * (L - b)) else 0

/-- Expected one-step bill `E[e^{2L} M' / M]` at fixed age `(L, cens)`. -/
noncomputable def fixedAgeBill (G : Network V E) (a b : V) (s : ClockState V E)
    (n L : ℝ) (cens : Bool) : ℝ :=
  markedPoissonExp s.rate fun _ π _ mark =>
    Real.exp (2 * L) * (∑ e, retFrac G a b s.eqv n L cens π mark e * s.rate e) / s.totalRate

/-- The uncensored part of the ordinary step bill. -/
noncomputable def uncensoredBill (G : Network V E) (a b : V) (s : ClockState V E) (n : ℝ) : ℝ :=
  (1 / 20 : ℝ) * ∫ b₀ in Set.Ioo (12 : ℝ) 32,
    ∫ v in Set.Ioo (0 : ℝ) (stepCutoff n),
      hAlpha * Real.exp (-hAlpha * v) * fixedAgeBill G a b s n (b₀ + v) false

/-- The censored part of the ordinary step bill. -/
noncomputable def censoredBill (G : Network V E) (a b : V) (s : ClockState V E) (n : ℝ) : ℝ :=
  (1 / 20 : ℝ) * ∫ b₀ in Set.Ioo (12 : ℝ) 32,
    Real.exp (-hAlpha * stepCutoff n) * fixedAgeBill G a b s n (b₀ + stepCutoff n) true

/-- Per-atom charge contribution at mass threshold `sThr`: `1` in a terminal component,
`(1 - sThr / y)₊` in a nonterminal component of mass `y`. -/
noncomputable def atomCharge (G : Network V E) (eqv : Setoid V) (a b : V) (sThr : ℝ)
    {m : ℕ} (π : Fin m → E) (k : Fin m) : ℝ := by
  classical
  exact if (G.members (π k)).Nonempty then
    if edgeCompHasTerm G eqv a b (edgeCompOpen G eqv (occupied π) (π k)) then 1
    else max (1 - sThr / (edgeCompMass G eqv π k : ℝ)) 0
  else 0

/-- Total charge of a configuration `(m, π)` at mass threshold `sThr`: sum of `(y - sThr)₊` over
nonterminal components, `y` over terminal components, plus bonus `sThr` if `a ~ b`. -/
noncomputable def totalCharge (G : Network V E) (eqv : Setoid V) (a b : V) (sThr : ℝ)
    {m : ℕ} (π : Fin m → E) : ℝ := by
  classical
  exact (∑ k : Fin m, atomCharge G eqv a b sThr π k) +
    if (eqv ⊔ G.conn (occupied π)) a b then sThr else 0

/-- Number of nonterminal components of atom mass at least `sThr` (written as an atom sum). -/
noncomputable def largeNonTermCount (G : Network V E) (eqv : Setoid V) (a b : V) (sThr : ℝ)
    {m : ℕ} (π : Fin m → E) : ℝ := by
  classical
  exact ∑ k : Fin m,
    if (G.members (π k)).Nonempty ∧
      ¬edgeCompHasTerm G eqv a b (edgeCompOpen G eqv (occupied π) (π k)) ∧
      sThr ≤ (edgeCompMass G eqv π k : ℝ) then
      (1 : ℝ) / (edgeCompMass G eqv π k : ℝ)
    else 0

/-- Normalized expected charge `G_t(s) = E_{(1-t)•r}[totalCharge] / M`. -/
noncomputable def chargeG (G : Network V E) (a b : V) (s : ClockState V E)
    (t sThr : ℝ) : ℝ :=
  (1 / s.totalRate) *
    markedPoissonExp (fun e => (1 - t) * s.rate e) (fun _ π _ _ => totalCharge G s.eqv a b sThr π)

/-- Expected count `N_t(s)` of nonterminal components of mass at least `s` at intensity `1 - t`. -/
noncomputable def largeCountN (G : Network V E) (a b : V) (s : ClockState V E)
    (t sThr : ℝ) : ℝ :=
  markedPoissonExp (fun e => (1 - t) * s.rate e)
    (fun _ π _ _ => largeNonTermCount G s.eqv a b sThr π)

/-- Mark-free Mellin bill contribution of atom `k` in a full-intensity configuration. -/
noncomputable def atomMellinBill (G : Network V E) (s : ClockState V E) {m : ℕ}
    (π : Fin m → E) (k : Fin m) : ℝ :=
  if (G.members (π k)).Nonempty then
    let y := edgeCompMass G s.eqv π k
    ∫ L in Set.Ioi (12 : ℝ),
      hDens L * hKernel (Real.exp (-L) * Real.sqrt y) *
        max (edgeCompLikelihood G s.eqv s.rate π k (Real.exp (-L)) - 1) 0
  else 0

/-- Whether atom `k`'s full-intensity component is large (`e^{-12} √y ≥ 0.03`). -/
def isLargeAtom (G : Network V E) (s : ClockState V E) {m : ℕ}
    (π : Fin m → E) (k : Fin m) : Prop :=
  (G.members (π k)).Nonempty ∧
    (3 / 100 : ℝ) ≤ Real.exp (-12) * Real.sqrt (edgeCompMass G s.eqv π k)

/-- Atom mass of vertex `u`'s component in `eqv ⊔ G.conn (occupied π)`. -/
noncomputable def vertCompMassOcc (G : Network V E) (eqv : Setoid V) {m : ℕ}
    (π : Fin m → E) (u : V) : ℕ := by
  classical
  exact #{k : Fin m | ∃ w ∈ G.members (π k), (eqv ⊔ G.conn (occupied π)) u w}

/-- Mark-free qualification predicate at threshold `sThr` for `(m, π)`. -/
def isQualOcc (G : Network V E) (eqv : Setoid V) (a b : V) (sThr : ℝ)
    {m : ℕ} (π : Fin m → E) (e : E) : Prop :=
  ∃ u ∈ G.members e, ∃ v ∈ G.members e,
    ¬(eqv ⊔ G.conn (occupied π)) u v ∧
    ((eqv ⊔ G.conn (occupied π)) u a ∨ (eqv ⊔ G.conn (occupied π)) u b ∨
      sThr ≤ (vertCompMassOcc G eqv π u : ℝ)) ∧
    ((eqv ⊔ G.conn (occupied π)) v a ∨ (eqv ⊔ G.conn (occupied π)) v b ∨
      sThr ≤ (vertCompMassOcc G eqv π v : ℝ))

variable (G : Network V E) (eqv : Setoid V) (a b : V) {m : ℕ}

/-- Indices of atoms in a vertex component of the completed partition. -/
noncomputable def compAtoms (π : Fin m → E) (u : V) : Finset (Fin m) := by
  classical
  exact univ.filter fun k => ∃ w ∈ G.members (π k), (eqv ⊔ G.conn (occupied π)) u w

omit [Fintype E] in
/-- Incidence at a single port suffices for membership in the component. -/
theorem mem_compAtoms (π : Fin m → E) (u : V) (j : Fin m) :
    j ∈ compAtoms G eqv π u ↔ ∃ w ∈ G.members (π j), (eqv ⊔ G.conn (occupied π)) u w := by
  simp only [compAtoms, mem_filter, mem_univ, true_and]

omit [Fintype E] in
/-- The vertex component mass is the size of its atom set. -/
theorem vertCompMassOcc_eq_card (π : Fin m → E) (u : V) :
    vertCompMassOcc G eqv π u = (compAtoms G eqv π u).card := rfl

omit [Fintype E] in
/-- A single atom cannot meet two distinct completed components. -/
theorem compAtoms_disjoint (π : Fin m → E) {u v : V} (huv : ¬(eqv ⊔ G.conn (occupied π)) u v) :
    Disjoint (compAtoms G eqv π u) (compAtoms G eqv π v) := by
  refine disjoint_left.mpr fun j hj hk => huv ?_
  obtain ⟨x, hx, hux⟩ := (mem_compAtoms G eqv π u j).mp hj
  obtain ⟨y, hy, hvy⟩ := (mem_compAtoms G eqv π v j).mp hk
  let R := eqv ⊔ G.conn (occupied π)
  have hxy : R x y := (le_sup_right : G.conn (occupied π) ≤ R)
    (Network.conn_of_mem_members (occupied_at_atom π j) hx hy)
  exact R.trans' hux (R.trans' hxy (R.symm' hvy))

/-- Scanning a component from any one of its atoms gives the same mass. -/
theorem edgeCompMass_eq_vertCompMassOcc (π : Fin m → E) {u : V} {k : Fin m}
    (hk : k ∈ compAtoms G eqv π u) : edgeCompMass G eqv π k = vertCompMassOcc G eqv π u := by
  obtain ⟨x, hx, hux⟩ := (mem_compAtoms G eqv π u k).mp hk
  rw [edgeCompMass_eq_card, vertCompMassOcc_eq_card]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_edgeCompInc, mem_compAtoms]
  let R := eqv ⊔ G.conn (occupied π)
  constructor
  · rintro ⟨y, hy, z, hz, hyz⟩
    have hxy : R x y := (le_sup_right : G.conn (occupied π) ≤ R)
      (Network.conn_of_mem_members (occupied_at_atom π k) hx hy)
    exact ⟨z, hz, R.trans' hux (R.trans' hxy hyz)⟩
  · rintro ⟨z, hz, huz⟩
    exact ⟨x, hx, z, hz, R.trans' (R.symm' hux) huz⟩

open scoped Classical in
/-- The charge is constant over the atoms in a vertex component. -/
theorem atomCharge_of_mem (s : ℝ) (π : Fin m → E) {u : V} {k : Fin m}
    (hk : k ∈ compAtoms G eqv π u) :
    atomCharge G eqv a b s π k =
      if (eqv ⊔ G.conn (occupied π)) u a ∨ (eqv ⊔ G.conn (occupied π)) u b then 1
      else max (1 - s / ((compAtoms G eqv π u).card : ℝ)) 0 := by
  obtain ⟨x, hx, hux⟩ := (mem_compAtoms G eqv π u k).mp hk
  let R := eqv ⊔ G.conn (occupied π)
  have h : ∀ y, R x y ↔ R u y := fun y =>
    ⟨R.trans' hux, R.trans' (R.symm' hux)⟩
  rw [atomCharge, ite_eq_left (show (G.members (π k)).Nonempty from ⟨x, hx⟩),
    edgeCompMass_eq_vertCompMassOcc G eqv π hk, vertCompMassOcc_eq_card]
  exact if_congr ((edgeCompHasTerm_iff G eqv a b (occupied_at_atom π k) hx).trans
    (or_congr (h a) (h b))) rfl rfl

/-- A charge never becomes negative, including on empty hyperedges. -/
theorem atomCharge_nonneg (s : ℝ) (π : Fin m → E) (k : Fin m) :
    0 ≤ atomCharge G eqv a b s π k := by
  unfold atomCharge
  split_ifs <;> first | exact zero_le_one | exact le_max_right _ _ | exact le_rfl

/-- At a nonnegative threshold a single atom costs at most one. -/
theorem atomCharge_le_one {s : ℝ} (hs : 0 ≤ s) (π : Fin m → E) (k : Fin m) :
    atomCharge G eqv a b s π k ≤ 1 := by
  unfold atomCharge
  split_ifs
  · exact le_rfl
  · exact max_le (sub_le_self _ (div_nonneg hs (Nat.cast_nonneg _))) zero_le_one
  · exact zero_le_one

/-- A component's total charge is its mass, less the capped nonterminal deduction. -/
theorem sum_atomCharge_of_nonterm {s : ℝ} (hs : 0 < s) (π : Fin m → E) {u : V}
    (ht : ¬((eqv ⊔ G.conn (occupied π)) u a ∨ (eqv ⊔ G.conn (occupied π)) u b))
    (hy : s ≤ (vertCompMassOcc G eqv π u : ℝ)) :
    ∑ k ∈ compAtoms G eqv π u, atomCharge G eqv a b s π k =
      (vertCompMassOcc G eqv π u : ℝ) - s := by
  rw [vertCompMassOcc_eq_card] at hy ⊢
  have hp := hs.trans_le hy
  have hb := sub_nonneg.mpr ((div_le_one hp).mpr hy)
  rw [sum_congr rfl fun k hk => (atomCharge_of_mem G eqv a b s π hk).trans (ite_eq_right ht),
    sum_const, nsmul_eq_mul, max_eq_left hb, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']

omit [DecidableEq E] in
/-- Summability of the scalar Poisson weights, directly from the exponential series. -/
theorem summable_poissonTerm_const {r : E → ℝ} :
    Summable (fun m : ℕ =>
      Real.exp (-∑ e, r e) * ((∑ e, r e) ^ m / (m.factorial : ℝ))) :=
  (Real.summable_pow_div_factorial _).mul_left _

end Percolation.Influence.HyperedgeClock
