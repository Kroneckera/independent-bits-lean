/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import Percolation.Lattice.Arm
public import Percolation.Undecidability.Lattice.Statements

/-!
# Left continuity of connection probabilities

Outline: `GUIDE.md` §10.18. Finite subnetworks approximate a connection from below.
Thus pair-polynomial inequalities pass to the upper endpoint of a bias interval.
-/

@[expose] public section

open BernoulliCube Filter PosetLaws Topology

namespace Percolation.Network

variable {V E : Type*} (G : Network V E) (x y : V)

/-- On a finite network, connection is continuous in all edge biases jointly. -/
theorem continuous_connProb [Finite E] :
    Continuous fun p : E → unitInterval => G.connProb p x y := by
  classical
  let _ := Fintype.ofFinite E
  have hcoe : Continuous fun p : E → unitInterval => fun e => (p e : ℝ) :=
    continuous_pi fun e => continuous_subtypeVal.comp (continuous_apply e)
  have h : (fun p : E → unitInterval => G.connProb p x y) =
      fun p => bernProb (fun e => (p e : ℝ)) {ω | G.conn ω x y} :=
    funext fun p => G.connProb_eq_bernProb p x y
  rw [h]
  exact (continuous_bernProb _).comp hcoe

/-- Restricting to finitely many edges can only decrease the connection probability. -/
theorem connProb_comp_finset_le [Countable E] (F : Finset E) (p : E → unitInterval) :
    (G.comp ((↑) : F → E)).connProb (fun e => p e) x y ≤ G.connProb p x y :=
  connProb_le_connProb_of_hom (G := G.comp ((↑) : F → E)) (G' := G) id Subtype.val_injective
    (fun _ _ hv => hv) p x y

/-- Joint continuity from below, with the product topology on the space of edge biases. -/
theorem tendsto_connProb_left [Countable E] (p : E → unitInterval) :
    Tendsto (fun q => G.connProb q x y) (𝓝[≤] p) (𝓝 (G.connProb p x y)) := by
  classical
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨F, hF⟩ := ((tendsto_connProb_comp G p x y).eventually_const_lt ha).exists
    have hcont : Continuous fun q : E → unitInterval =>
        (G.comp ((↑) : F → E)).connProb (fun e => q e) x y :=
      (continuous_connProb (G.comp ((↑) : F → E)) x y).comp
        (continuous_pi fun e => continuous_apply (e : E))
    have ht : Tendsto (fun q : E → unitInterval =>
        (G.comp ((↑) : F → E)).connProb (fun e => q e) x y) (𝓝[≤] p)
        (𝓝 ((G.comp ((↑) : F → E)).connProb (fun e => p e) x y)) :=
      (hcont.tendsto p).mono_left nhdsWithin_le_nhds
    have ht := ht.eventually_const_lt hF
    filter_upwards [ht] with q hq
    exact lt_of_lt_of_le hq (connProb_comp_finset_le G x y F q)
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => ?_
    exact lt_of_le_of_lt (G.connProb_mono (Set.mem_Iic.mp hq) x y) hb

end Percolation.Network

namespace Percolation.Lattice

variable {d : ℕ}

/-- The lattice two-point function is continuous from the left at every bias. -/
theorem tendsto_twoPoint_left (p : unitInterval) (x y : Site d) :
    Tendsto (fun q => twoPoint q x y) (𝓝[≤] p) (𝓝 (twoPoint p x y)) := by
  refine ((network d).tendsto_connProb_left x y (fun _ => p)).comp ?_
  exact tendsto_nhdsWithin_iff.mpr ⟨(continuous_pi fun _ => continuous_id).continuousAt.tendsto
    |>.mono_left nhdsWithin_le_nhds,
    Filter.mem_of_superset self_mem_nhdsWithin fun _ h _ => h⟩

/-- Validity on an open interval from zero extends to its positive right endpoint. -/
theorem valid_of_forall_lt {p : unitInterval} (hp : 0 < p) {G : PolyList (ℕ × ℕ)}
    (h : ∀ q, 0 < q → q < p → Valid d q G) : Valid d p G := by
  have : (𝓝[<] p).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
  intro x
  have hpair : Tendsto (fun q => pairReading q x) (𝓝[<] p) (𝓝 (pairReading p x)) :=
    tendsto_pi_nhds.2 fun e => (tendsto_twoPoint_left p (x e.1) (x e.2)).mono_left
      (nhdsWithin_mono p Set.Iio_subset_Iic_self)
  refine ge_of_tendsto (((PolyList.continuous_eval G).tendsto _).comp hpair) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)]
    with q hq hq0 using h q hq0 hq x

/-- A pair polynomial valid at every positive subcritical bias is valid at criticality. -/
theorem valid_criticalBias_of_forall_lt {G : PolyList (ℕ × ℕ)}
    (h : ∀ p, 0 < p → p < criticalBias d → Valid d p G) : Valid d (criticalBias d) G :=
  valid_of_forall_lt (criticalBias_pos d) h

end Percolation.Lattice
