/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.CollapsedStars
public import Percolation.Undecidability.Pair.Bond.Step.Complete.Perturb

/-!
# Independent paths and the two scalar readings

The background consists of the old law with isolated centres. The path family is added on
the structural alphabet before attaching the two leaves at the first old label. The leaves
measure their biases and do not change any structural readings. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- Joining with an all-closed network has no effect. -/
theorem lawJoin_termLaw_zero {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (μ : Setoid V → ℝ) (N : Network V E) : lawJoin μ (N.termLaw id (fun _ => 0)) = μ := by
  classical
  let _ := Fintype.ofFinite V
  have h := N.termLaw_ite id (fun _ => false)
  rw [Network.termPartition, Network.conn_false, Setoid.comap_id] at h
  change N.termLaw id (fun _ => 0) = Pi.single ⊥ 1 at h
  rw [h, ← starLaw_zero]
  exact starOp_zero μ

namespace BondPair

namespace StepGeom

variable (G : StepGeom)

/-- The scalar star, with root the zeroth label of the distinguished marginal. -/
noncomputable def scalarEmb : Option (Fin 2) ↪ Fin G.n₀ where
  toFun := Option.elim' G.r₀ (fun i => G.layout (.inr i))
  inj' := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (Sum.inl_ne_inr (G.layout.injective h)).elim
    · exact (Sum.inr_ne_inl (G.layout.injective h)).elim
    · exact congrArg some (Sum.inr.inj (G.layout.injective h))

/-- No structural label is a leaf. -/
theorem scalarEmb_meet (x : G.Struct) (i : Option (Fin 2)) (h : G.structEmb x = G.scalarEmb i) :
    x = .inl (.inl (G.fA 0)) ∧ i = none := by
  cases i with
  | none => exact ⟨G.structEmb.injective h, rfl⟩
  | some i => exact (Sum.inl_ne_inr (G.layout.injective h)).elim

end StepGeom

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

/-- Equal biases on the three bonds of each arm. -/
noncomputable def pathBias (τ : ℝ) (a : G.PPath) (_ : Fin 3) := T.bias τ a

/-- Effective biases on the kept alphabet. -/
noncomputable def collapsedBias (τ : ℝ) (a : G.PPath) := T.bias τ a ^ 3

/-- These are precisely the rates used for calibration. -/
@[simp] theorem armRate_collapsedBias (τ : ℝ) (w : G.Center) :
    G.armRate (T.collapsedBias τ) w = T.rate w τ := rfl

/-- Interior path probabilities at positive scale. -/
theorem pathBias_interior {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (a : G.PPath) (j : Fin 3) :
    T.pathBias τ a j ∈ Set.Ioc (0 : ℝ) (1 / 16) :=
  ⟨mul_pos (T.pathD_pos _) hτ.1, (T.bias_mem_Icc ⟨hτ.1.le, hτ.2⟩ a).2.trans (by norm_num)⟩

/-- The path probabilities are valid also at zero scale. -/
theorem pathBias_isBias {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (a : G.PPath) :
    IsBias (T.pathBias τ a) := fun _ =>
  ⟨(T.bias_mem_Icc hτ a).1, (T.bias_mem_Icc hτ a).2.trans (by norm_num)⟩

/-- The collapsed biases are valid. -/
theorem collapsedBias_isBias {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsBias (T.collapsedBias τ) := fun a => T.rate_isBias a.1 hτ a.2

/-- Every configuration of the collapsed network has positive probability at positive scale. -/
theorem collapsedBias_fullSupport {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    FullSupport (T.collapsedBias τ) := by
  intro a
  obtain ⟨hl, hu⟩ := T.pathBias_interior hτ a 0
  exact ⟨pow_pos hl _, pow_lt_one₀ hl.le (hu.trans_lt (by norm_num)) (by decide : 3 ≠ 0)⟩

variable (μ : Setoid (Fin G.n) → ℝ)

/-- Structural law, without the scalar leaves. -/
noncomputable def cleanCore (τ : ℝ) : Setoid G.Struct → ℝ :=
  addPrivatePaths G.endB G.endW (T.pathBias τ) (lawMap Sum.inl μ)

/-- The clean witness with value leaf `v` and scale leaf `τ`. -/
noncomputable def cleanLaw (v τ : ℝ) : G.PreLaw :=
  attachLeaves G.structEmb G.scalarEmb (T.cleanCore μ τ) ![τ, v]

/-- Paths are closed at zero scale. -/
theorem cleanCore_zero : T.cleanCore μ 0 = lawMap Sum.inl
    (lawMap (Sum.inl : Fin G.n → G.KStruct) μ) := by
  have he : Function.uncurry (T.pathBias 0) = fun _ => 0 := by
    funext e
    exact mul_zero _
  rw [cleanCore, addPrivatePaths, privatePathsLaw, he, lawJoin_termLaw_zero]

/-- Continuous variation of the whole structural law. -/
theorem continuous_cleanCore : Continuous (T.cleanCore μ) := by
  have h : Continuous fun τ => Function.uncurry (T.pathBias τ) :=
    continuous_pi fun e => continuous_const.mul continuous_id
  have hb : Continuous fun _ : ℝ => lawMap (Sum.inl : G.KStruct → G.Struct)
      (lawMap Sum.inl μ) := continuous_const
  have hc := continuous_lawJoin.comp (hb.prodMk
    (((privatePathsNet G.endB G.endW).continuous_termLaw id).comp h))
  simp only [Function.comp_def] at hc
  exact hc

/-- The two leaves preserve continuity at every scale. -/
theorem continuous_cleanLaw (v : ℝ) : Continuous (T.cleanLaw μ v) := by
  have h : Continuous fun τ : ℝ => ![τ, v] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hs : Continuous (starCenterLaw (V := Fin 2)) := by
    change Continuous fun q => starCenterLaw q
    simp_rw [← termLaw_starNetwork_eq_starCenterLaw]
    exact Network.continuous_termLaw _ _
  have hc := continuous_lawJoin.comp (((continuous_lawMap G.structEmb).comp
    (T.continuous_cleanCore μ)).prodMk ((continuous_lawMap G.scalarEmb).comp (hs.comp h)))
  simp only [Function.comp_def] at hc
  exact hc

variable {μ} (hμ : μ ∈ bondLaws (Fin G.n))

include hμ

/-- Bond realizability of the structural network. -/
theorem cleanCore_mem {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    T.cleanCore μ τ ∈ bondLaws G.Struct :=
  addPrivatePaths_mem_bondLaws _ _ (T.pathBias_isBias hτ) (lawMap_mem_bondLaws _ hμ)

/-- Bond realizability of the witness. -/
theorem cleanLaw_mem {v τ : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    T.cleanLaw μ v τ ∈ bondLaws (Fin G.n₀) := by
  have hb : IsBias ![τ, v] := by
    intro i
    fin_cases i
    · exact hτ
    · exact hv
  exact lawJoin_mem_bondLaws (lawMap_mem_bondLaws _ (T.cleanCore_mem hμ hτ))
    (lawMap_mem_bondLaws _ (starCenterLaw_mem_bondLaws hb))

/-- The structural and scalar traces have their prescribed laws. -/
theorem cleanLaw_traces (v τ : ℝ) :
    lawComap G.structEmb (T.cleanLaw μ v τ) = T.cleanCore μ τ ∧
      lawComap G.scalarEmb (T.cleanLaw μ v τ) = starCenterLaw ![τ, v] := by
  have hm : ∑ π, T.cleanCore μ τ π = 1 := by
    rw [cleanCore, addPrivatePaths, privatePathsLaw, sum_lawJoin, sum_lawMap, sum_lawMap,
      sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ),
      Network.sum_termLaw_eq_one, one_mul]
  exact attachLeaves_traces G.structEmb.injective G.scalarEmb.injective G.scalarEmb_meet hm _

/-- The scale is read exactly. -/
theorem tau_cleanLaw (v τ : ℝ) : G.tau (T.cleanLaw μ v τ) = τ := by
  change connProb _ (G.scalarEmb none) (G.scalarEmb (some 0)) = _
  rw [← connProb_lawComap, (T.cleanLaw_traces hμ v τ).2, connProb_starCenterLaw_none]
  rfl

/-- The value is read exactly. -/
theorem valLeaf_cleanLaw (v τ : ℝ) : G.valLeaf (T.cleanLaw μ v τ) = v := by
  change connProb _ (G.scalarEmb none) (G.scalarEmb (some 1)) = _
  rw [← connProb_lawComap, (T.cleanLaw_traces hμ v τ).2, connProb_starCenterLaw_none]
  rfl

/-- Connections on the structural alphabet do not see the scalar leaves. -/
theorem cleanLaw_conn (v τ : ℝ) (x y : G.Struct) :
    connProb (T.cleanLaw μ v τ) (G.structEmb x) (G.structEmb y) =
      connProb (T.cleanCore μ τ) x y := by
  rw [← connProb_lawComap, (T.cleanLaw_traces hμ v τ).1]

/-- On kept labels, the clean witness consists of the background and all collapsed stars. -/
theorem cleanLaw_kept (v τ : ℝ) : lawComap G.kStructEmb (T.cleanLaw μ v τ) =
    G.without (lawMap Sum.inl μ) (T.collapsedBias τ) ∅ := by
  change lawComap (G.structEmb ∘ Sum.inl) _ = _
  rw [lawComap_comp, (T.cleanLaw_traces hμ v τ).1, cleanCore, G.trace_paths]
  have h (a) : T.pathBias τ a 0 * T.pathBias τ a 1 * T.pathBias τ a 2 = T.collapsedBias τ a := by
    rw [collapsedBias, pow_succ, sq]; rfl
  simp only [h]

/-- At scale zero the distinguished and all other old readings revert to their input. -/
theorem cleanLaw_old_zero (v : ℝ) : lawComap G.oldEmb (T.cleanLaw μ v 0) = μ := by
  change lawComap ((G.structEmb ∘ Sum.inl) ∘ Sum.inl) _ = _
  rw [lawComap_comp, lawComap_comp, (T.cleanLaw_traces hμ v 0).1, cleanCore_zero,
    lawComap_lawMap Sum.inl_injective, lawComap_lawMap Sum.inl_injective]

end StepTemplate

end BondPair

end Percolation
