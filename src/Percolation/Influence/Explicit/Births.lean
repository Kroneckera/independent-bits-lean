/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Russo
public import Percolation.Influence.Explicit.Potentials

/-!
# Births on a main scale: three potentials and the mean value theorem

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Give the vertices the masses `w = terminalMass x y m` and every hyperedge the mass `1`. A
hyperedge `i` with at least two contacts of mass `s` (`Network.contacts`, read with `i` closed)
either merges into a cluster of mass at most `T` (bounded by seed deletion, elsewhere), or one of
three potentials grows by a fixed amount when `i` opens. For thresholds `1 ≤ s ≤ d ≤ R ≤ m` and a
ratio `β > 1` with `R β ≤ T`:

* two contacts of mass `R`: the excess `G_R` (`Network.excessMass`) grows by at least `R`;
* a small side, at most one contact of mass `d`: the doubling potential
  `Ψ = ∑ₑ 1[ωₑ] ψ(Yₑ)`, `ψ(y) = ⌊log₂ (min y (2 d) / (s / 2))⌋₊`, grows by at least `s`, since
  each of the at least `s` hyperedges of the lightest side at least doubles its mass
  (`Network.le_coordDeriv_doubling`);
* a large jump, two contacts of mass `d`, at most one of mass `R`, merged mass above `T`: the
  jump potential `Θ = ∑ₑ 1[ωₑ] ⌊log_β (Yₑ / a)⌋₊`, with a base `a ≤ R`, grows by at least `d`
  (`Network.le_coordDeriv_jump`).

Here `Yₑ` is the mass of the cluster of `e`. So the birth potential
`Φ = G_R / R + Ψ / s + Θ / d` has `D_i Φ ≥ 1` on these births and `D_i Φ ≥ 0` everywhere
(`Network.one_le_coordDeriv_birthPotential`). By Russo's formula and the mean value theorem, some
level `u` of every window `(l, h)` has
`∑ᵢ P_u(k_{i,s} ≥ 2) ≤ A + (E_h Φ - E_l Φ) / (h - l)`, where `A` bounds the merged births of mass
at most `T` on `[l, h]` (`Network.exists_level_sum_bernProb_contacts_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
  {w : V → ℝ}

/-! ### The birth potential of a main scale -/

variable (G) in
/-- The birth potential `G_R / R + Ψ / s + Θ / d` of the thresholds `s ≤ d ≤ R` and the ratio
`β`, with unit hyperedge masses: `Ψ` is the edge potential of the doubling count of `s`, `d`, and
`Θ` that of the count of jumps `⌊log_β (· / a)⌋₊` from the base `a`. -/
noncomputable def birthPotential (w : V → ℝ) (s d R β a : ℝ) (ω : E → Bool) : ℝ :=
  G.excessMass w 1 R ω / R +
    G.edgePotential w 1 (fun t => (doublingCount s d t : ℝ)) ω / s +
      G.edgePotential w 1 (fun t => (logCount β a t : ℝ)) ω / d

/-- The three parts of the discrete derivative of the birth potential. -/
theorem coordDeriv_birthPotential (s d R β a : ℝ) (ω : E → Bool) (i : E) :
    coordDeriv (G.birthPotential w s d R β a) i ω =
      coordDeriv (G.excessMass w 1 R) i ω / R +
        coordDeriv (G.edgePotential w 1 (fun t => (doublingCount s d t : ℝ))) i ω / s +
          coordDeriv (G.edgePotential w 1 (fun t => (logCount β a t : ℝ))) i ω / d := by
  simp only [coordDeriv, birthPotential]
  ring

/-- The expectation of the birth potential is the sum of the expectations of its three parts. -/
theorem bernExp_birthPotential (p : E → ℝ) (s d R β a : ℝ) :
    bernExp p (G.birthPotential w s d R β a) =
      bernExp p (G.excessMass w 1 R) / R +
        bernExp p (G.edgePotential w 1 (fun t => (doublingCount s d t : ℝ))) / s +
          bernExp p (G.edgePotential w 1 (fun t => (logCount β a t : ℝ))) / d := by
  have h : G.birthPotential w s d R β a = fun ω =>
      R⁻¹ * G.excessMass w 1 R ω +
        s⁻¹ * G.edgePotential w 1 (fun t => (doublingCount s d t : ℝ)) ω +
          d⁻¹ * G.edgePotential w 1 (fun t => (logCount β a t : ℝ)) ω := by
    funext ω
    simp only [birthPotential, div_eq_inv_mul]
  rw [h, bernExp_add, bernExp_add, bernExp_const_mul, bernExp_const_mul, bernExp_const_mul]
  simp only [div_eq_inv_mul]

/-- **Small side.** If at least two clusters of mass `s` but at most one of mass `d` meet `i`,
then opening `i` raises the doubling potential by at least `s`: charge the lightest of the
clusters of mass `s`, whose at least `s` hyperedges at least double their mass. -/
theorem le_coordDeriv_doubling {x y : V} {m s d : ℝ} (hs : 0 < s) (hsd : s ≤ d) (hdm : d ≤ m)
    (ω : E → Bool) (i : E) (hk : 2 ≤ G.contacts (terminalMass x y m) 1 s ω i)
    (hkd : G.contacts (terminalMass x y m) 1 d ω i ≤ 1) :
    s ≤ coordDeriv (G.edgePotential (terminalMass x y m) 1 (fun t => (doublingCount s d t : ℝ)))
      i ω := by
  have hm : 0 ≤ m := by linarith
  have hw := terminalMass_nonneg (x := x) (y := y) hm
  have hν : ∀ e : E, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  set mass := G.clusterMass (terminalMass x y m) 1 (Function.update ω i false) with hmass
  set S := (G.adjClusters ω i).filter fun C => s ≤ mass C with hS
  have hS2 : 2 ≤ S.card := hk
  obtain ⟨C₂, hC₂, hmin⟩ := S.exists_min_image mass (card_pos.1 (by omega))
  obtain ⟨C₁, hC₁, hne⟩ := S.exists_mem_ne (by omega) C₂
  have hC₂d : mass C₂ < d := by
    by_contra hge
    have hsub : S ⊆ (G.adjClusters ω i).filter fun C => d ≤ mass C := fun C hC =>
      mem_filter.2 ⟨(mem_filter.1 hC).1, (not_lt.1 hge).trans (hmin C hC)⟩
    have := (card_le_card hsub).trans hkd
    omega
  have hsC₂ : s ≤ mass C₂ := (mem_filter.1 hC₂).2
  have hM : 2 * mass C₂ ≤
      G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) := by
    have h := add_clusterMass_le_of_mem_adjClusters hw hν (mem_filter.1 hC₁).1
      (mem_filter.1 hC₂).1 hne
    linarith [hmin C₁ hC₁]
  have hcard := card_openCluster_eq_clusterMass (G := G) (x := x) (y := y) hm
    (ω := Function.update ω i false) (U := C₂) (hC₂d.trans_le hdm)
  have hinc := doublingCount_add_one_le hs hsC₂ hC₂d hM
  have hcharge := card_mul_sub_le_coordDeriv_edgePotential hw hν
    (monotoneOn_doublingCount hs (hs.le.trans hsd)) (fun _ _ => Nat.cast_nonneg _) ω i
    (mem_filter.1 hC₂).1
  refine le_trans ?_ hcharge
  rw [hcard]
  have h1 : (1 : ℝ) ≤ (doublingCount s d
      (G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)) : ℝ) -
      doublingCount s d (mass C₂) := by
    have := (Nat.cast_le (α := ℝ)).2 hinc
    push_cast at this
    linarith
  nlinarith

/-- **Large jump.** If at least two clusters of mass `d` but at most one of mass `R` meet `i`
and the merged mass exceeds `T ≥ R β`, then opening `i` raises the jump potential by at least
`d`: charge a cluster of mass in `[d, R)`, whose at least `d` hyperedges gain a factor `β`. -/
theorem le_coordDeriv_jump {x y : V} {m d R β T a : ℝ} (ha : 0 < a) (haR : a ≤ R) (hRm : R ≤ m)
    (hβ : 1 < β) (hRT : R * β ≤ T) (ω : E → Bool) (i : E)
    (hkd : 2 ≤ G.contacts (terminalMass x y m) 1 d ω i)
    (hkR : G.contacts (terminalMass x y m) 1 R ω i ≤ 1)
    (hT : T < G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)) :
    d ≤ coordDeriv (G.edgePotential (terminalMass x y m) 1 (fun t => (logCount β a t : ℝ)))
      i ω := by
  have hm : 0 ≤ m := ha.le.trans (haR.trans hRm)
  have hw := terminalMass_nonneg (x := x) (y := y) hm
  have hν : ∀ e : E, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  set mass := G.clusterMass (terminalMass x y m) 1 (Function.update ω i false) with hmass
  set M := G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)
  set S := (G.adjClusters ω i).filter fun C => d ≤ mass C with hS
  have hS2 : 2 ≤ S.card := hkd
  obtain ⟨C, hC, hCR⟩ : ∃ C ∈ S, mass C < R := by
    by_contra! hall
    have hsub : S ⊆ (G.adjClusters ω i).filter fun C => R ≤ mass C := fun C hC =>
      mem_filter.2 ⟨(mem_filter.1 hC).1, hall C hC⟩
    have := (card_le_card hsub).trans hkR
    omega
  have hdC : d ≤ mass C := (mem_filter.1 hC).2
  have hC0 : 0 ≤ mass C := G.clusterMass_nonneg hw hν _ _
  have hcard := card_openCluster_eq_clusterMass (G := G) (x := x) (y := y) hm
    (ω := Function.update ω i false) (U := C) (hCR.trans_le hRm)
  have hinc : logCount β a (mass C) + 1 ≤ logCount β a M := by
    have hR0 : 0 ≤ R := ha.le.trans haR
    refine logCount_add_one_le hβ ha hC0 ?_ ?_
    · calc β * mass C ≤ β * R := by gcongr
        _ ≤ M := (mul_comm β R).trans_le (hRT.trans hT.le)
    · exact (mul_le_mul_of_nonneg_right haR (zero_le_one.trans hβ.le)).trans (hRT.trans hT.le)
  have hcharge := card_mul_sub_le_coordDeriv_edgePotential hw hν (monotoneOn_logCount hβ ha)
    (fun _ _ => Nat.cast_nonneg _) ω i (mem_filter.1 hC).1
  refine le_trans ?_ hcharge
  rw [hcard]
  have h1 : (1 : ℝ) ≤ (logCount β a M : ℝ) - logCount β a (mass C) := by
    have := (Nat.cast_le (α := ℝ)).2 hinc
    push_cast at this
    linarith
  nlinarith

omit [DecidableEq E] in
/-- The birth potential is monotone. -/
theorem monotone_birthPotential {x y : V} {m s d R β a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hsd : s ≤ d) (hR : 0 < R) (hβ : 1 < β) (ha : 0 < a) :
    Monotone (G.birthPotential (terminalMass x y m) s d R β a) := by
  have hw := terminalMass_nonneg (x := x) (y := y) hm
  have hν : ∀ e : E, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  intro ω ω' h
  have h1 := G.excessMass_mono hw hν hR.le h
  have h2 := monotone_edgePotential (G := G) hw hν
    (monotoneOn_doublingCount hs (hs.le.trans hsd)) (fun _ _ => Nat.cast_nonneg _) h
  have h3 := monotone_edgePotential (G := G) hw hν (monotoneOn_logCount hβ ha)
    (fun _ _ => Nat.cast_nonneg _) h
  have hd : 0 ≤ d := hs.le.trans hsd
  simp only [birthPotential]
  gcongr

/-- The birth potential never decreases. -/
theorem coordDeriv_birthPotential_nonneg {x y : V} {m s d R β a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hsd : s ≤ d) (hR : 0 < R) (hβ : 1 < β) (ha : 0 < a) (ω : E → Bool) (i : E) :
    0 ≤ coordDeriv (G.birthPotential (terminalMass x y m) s d R β a) i ω :=
  coordDeriv_nonneg (monotone_birthPotential hm hs hsd hR hβ ha) i ω

/-- **The birth potential grows on every birth of merged mass above `T`**: for thresholds
`1 ≤ s ≤ d ≤ R ≤ m` and `R β ≤ T`, `D_i Φ ≥ 1` when at least two clusters of mass `s` meet `i`
and opening `i` merges them into a cluster of mass above `T`. -/
theorem one_le_coordDeriv_birthPotential {x y : V} {m s d R β T a : ℝ} (hs : 1 ≤ s) (hsd : s ≤ d)
    (hdR : d ≤ R) (hRm : R ≤ m) (hβ : 1 < β) (hRT : R * β ≤ T) (ha : 0 < a) (haR : a ≤ R)
    (ω : E → Bool) (i : E)
    (hk : 2 ≤ G.contacts (terminalMass x y m) 1 s ω i)
    (hT : T < G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)) :
    1 ≤ coordDeriv (G.birthPotential (terminalMass x y m) s d R β a) i ω := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hd0 : 0 < d := hs0.trans_le hsd
  have hR0 : 0 < R := hd0.trans_le hdR
  have hm : 0 ≤ m := hR0.le.trans hRm
  have hw := terminalMass_nonneg (x := x) (y := y) hm
  have hν : ∀ e : E, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  have hG : 0 ≤ coordDeriv (G.excessMass (terminalMass x y m) 1 R) i ω :=
    coordDeriv_nonneg (G.excessMass_mono hw hν hR0.le) i ω
  have hΨ := coordDeriv_edgePotential_nonneg (G := G) hw hν
    (monotoneOn_doublingCount hs0 hd0.le) (fun _ _ => Nat.cast_nonneg _) ω i
  have hΘ := coordDeriv_edgePotential_nonneg (G := G) hw hν (monotoneOn_logCount hβ ha)
    (fun _ _ => Nat.cast_nonneg _) ω i
  rw [coordDeriv_birthPotential]
  have hΨ' := div_nonneg hΨ hs0.le
  have hΘ' := div_nonneg hΘ hd0.le
  have hG' := div_nonneg hG hR0.le
  by_cases hkR : 2 ≤ G.contacts (terminalMass x y m) 1 R ω i
  · have : 1 ≤ coordDeriv (G.excessMass (terminalMass x y m) 1 R) i ω / R :=
      (one_le_div hR0).2 (G.le_coordDeriv_of_two_le_contacts hw hν hR0.le hkR)
    linarith
  · by_cases hkd : 2 ≤ G.contacts (terminalMass x y m) 1 d ω i
    · have h := le_coordDeriv_jump ha haR hRm hβ hRT ω i hkd
        (by omega) hT
      have : 1 ≤ coordDeriv (G.edgePotential (terminalMass x y m) 1
          (fun t => (logCount β a t : ℝ))) i ω / d := (one_le_div hd0).2 h
      linarith
    · have h := le_coordDeriv_doubling hs0 hsd (hdR.trans hRm) ω i hk (by omega)
      have : 1 ≤ coordDeriv (G.edgePotential (terminalMass x y m) 1
          (fun t => (doublingCount s d t : ℝ))) i ω / s := (one_le_div hs0).2 h
      linarith

/-! ### Russo's formula and the mean value theorem -/

/-- **Births by the mean value theorem.** Let `A` bound, at every level of the window `[l, h]`,
the total probability of the births of merged mass at most `T`. Then some level `u ∈ (l, h)` has
`∑ᵢ P_u(k_{i,s} ≥ 2) ≤ A + (E_h Φ - E_l Φ) / (h - l)` for the birth potential `Φ`. -/
theorem exists_level_sum_bernProb_contacts_le {x y : V} {m s d R β T a l h A : ℝ} (hs : 1 ≤ s)
    (hsd : s ≤ d) (hdR : d ≤ R) (hRm : R ≤ m) (hβ : 1 < β) (hRT : R * β ≤ T) (ha : 0 < a)
    (haR : a ≤ R) (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1)
    (hA : ∀ u ∈ Set.Icc l h, ∑ i, bernProb (fun _ => u)
        {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
          G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T} ≤
        A) :
    ∃ u ∈ Set.Ioo l h,
      ∑ i, bernProb (fun _ => u) {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i} ≤
        A + (bernExp (fun _ => h) (G.birthPotential (terminalMass x y m) s d R β a) -
          bernExp (fun _ => l) (G.birthPotential (terminalMass x y m) s d R β a)) / (h - l) := by
  set Φ := G.birthPotential (terminalMass x y m) s d R β a with hΦ
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hR0 : 0 < R := hs0.trans_le (hsd.trans hdR)
  have hm : 0 ≤ m := hR0.le.trans hRm
  obtain ⟨u, hu, hslope⟩ := exists_mem_Ioo_mul_sum_bernProb_le_slope (Φ := Φ) (R := 1)
    (A := fun i => {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
      T < G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)})
    (fun i ω => by
      rw [one_mul]
      by_cases hω : ω ∈ {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
          T < G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)}
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        exact one_le_coordDeriv_birthPotential hs hsd hdR hRm hβ hRT ha haR ω i hω.1 hω.2
      · rw [Set.indicator_of_notMem hω]
        exact coordDeriv_birthPotential_nonneg hm hs0 hsd hR0 hβ ha ω i) hl hlh hh
  refine ⟨u, hu, ?_⟩
  rw [one_mul] at hslope
  have hbias : IsBias (fun _ : E => u) := fun _ => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsplit : ∀ i, bernProb (fun _ => u)
      {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i} ≤
      bernProb (fun _ => u) {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
          G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T} +
        bernProb (fun _ => u) {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
          T < G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i)} :=
    fun i => (bernProb_mono hbias fun ω hω => by
      by_cases hM : G.clusterMass (terminalMass x y m) 1 (Function.update ω i true)
          (G.members i) ≤ T
      · exact Or.inl ⟨hω, hM⟩
      · exact Or.inr ⟨hω, not_le.1 hM⟩).trans (bernProb_union_le hbias _ _)
  refine (sum_le_sum fun i _ => hsplit i).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (hA u (Set.Ioo_subset_Icc_self hu)) hslope

end Percolation.Network
