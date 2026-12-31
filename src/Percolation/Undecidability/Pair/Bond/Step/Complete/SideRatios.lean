/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Complete.Domain

/-!
# Vanishing side ratios of a private path

The private-path split inequality bounds the ratio of two residuals by a quotient whose
numerator tends to zero and denominator tends to one. The first side ratio is controlled by
this residual ratio and an endpoint reading. See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

section Separation

variable {X : Type*} [Finite X] {L R : Setoid X → ℝ} {A B : Set X}

private theorem trace_on_subset {Y Z : Type*} [Finite Y] [Finite Z] {f : Y → X}
    (hf : Function.Injective f) (g : Z → Y) (h : ∀ y, f y ∈ A → y ∈ Set.range g)
    (hL : ∀ π, L π ≠ 0 → π ≤ Setoid.block A) :
    lawMap g (lawComap g (lawComap f L)) = lawComap f L := by
  apply lawMap_lawComap_of_support
  apply lawComap_support
  intro π hp x y hxy
  rcases Setoid.block_rel.mp (hL π hp hxy) with he | ⟨hx, hy⟩
  · exact .inl (hf he)
  · exact .inr ⟨h _ hx, h _ hy⟩

private theorem twoPiece_trace_le {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondLaws (Fin 4))
    {ν ρ : Setoid (Fin 3) → ℝ} (hν : ∑ π, ν π = 1) (hρ : ∑ π, ρ π = 1)
    (he : μ = lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) ν)
      (lawMap (![0, 1, 3] : Fin 3 → Fin 4) ρ)) :
    (1 - connProb μ 0 1 ^ 2) * twoAnchorY μ 0 2 3 ≤ twoAnchorY μ 0 2 1 * twoAnchorY μ 0 1 3 := by
  have hf := subset_closure (hyperLaws_subset_finiteImageLaws _ (bondLaws_subset_hyperLaws _ hμ))
  have hu := mul_nonneg (twoAnchorU_nonneg hf 1 0 2) (twoAnchorU_nonneg hf 1 0 3)
  have h := (twoAnchor_twoPiece_eq hν hρ).2.2
  rw [← he] at h
  rw [twoAnchorY_comm μ 0 1 3, connProb_comm μ 0 1, twoAnchorY_def μ 0 2 1,
    twoAnchorY_def μ 0 3 1, mul_comm (connProb μ 2 0), mul_comm (connProb μ 3 0)]
  exact sub_nonpos.mp ((le_add_of_nonneg_right hu).trans_eq h)

/-- Split inequality from the supports of two independent laws. The common part of their
supports may use only the two anchors. -/
theorem twoAnchorY_lawJoin_le (hL : ∀ π, L π ≠ 0 → π ≤ Setoid.block A)
    (hR : ∀ π, R π ≠ 0 → π ≤ Setoid.block B) (hl : ∑ π, L π = 1) (hr : ∑ π, R π = 1)
    (hμ : lawJoin L R ∈ bondLaws X) {x y i z : X} (hs : A ∩ B ⊆ {x, y})
    (hi : i ∉ B) (hz : z ∉ A) (hf : Function.Injective ![x, y, i, z]) :
    (1 - connProb (lawJoin L R) x y ^ 2) * twoAnchorY (lawJoin L R) x i z ≤
      twoAnchorY (lawJoin L R) x i y * twoAnchorY (lawJoin L R) x y z := by
  let f := ![x, y, i, z]
  let g := (![0, 1, 2] : Fin 3 → Fin 4)
  let k := (![0, 1, 3] : Fin 3 → Fin 4)
  have hl' := trace_on_subset hf g (A := A) (by
    intro j hj
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact (hz hj).elim) hL
  have hr' := trace_on_subset hf k (A := B) (by
    intro j hj
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact (hi hj).elim
    · exact ⟨2, rfl⟩) hR
  have hs' : A ∩ B ⊆ Set.range f := by
    intro a ha
    rcases hs ha with rfl | h
    · exact ⟨0, rfl⟩
    · exact ⟨1, (show a = y from h).symm⟩
  have h := twoPiece_trace_le (lawComap_mem_bondLaws f hμ)
    ((sum_lawComap g _).trans ((sum_lawComap f L).trans hl))
    ((sum_lawComap k _).trans ((sum_lawComap f R).trans hr)) (by
      rw [lawComap_lawJoin_of_inter_subset_range f hL hR hs', hl', hr'])
  simp only [twoAnchorY_def, connProb_lawComap] at h
  exact h

end Separation

namespace BondPair

section Bounds

variable {X : Type*} [Finite X] {ν : Setoid X → ℝ} {x y i z : X}

private theorem side_bounds (hν : ν ∈ bondLaws X) (hxy : 0 < 1 - connProb ν x y ^ 2)
    (hp : 0 < twoAnchorY ν x i y) (hs : (1 - connProb ν x y ^ 2) * twoAnchorY ν x i z ≤
      twoAnchorY ν x i y * twoAnchorY ν x y z) :
    let r := twoAnchorY ν x i z / twoAnchorY ν x i y
    r ∈ Set.Icc (0 : ℝ) (twoAnchorY ν x y z / (1 - connProb ν x y ^ 2)) ∧
      connProb ν i z / (connProb ν i x + connProb ν i y) ∈
        Set.Icc (0 : ℝ) (connProb ν x z + r) := by
  intro r
  have hf := subset_closure (hyperLaws_subset_finiteImageLaws _ (bondLaws_subset_hyperLaws _ hν))
  have hn (a b) := (connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν) a b).1
  have hr : 0 ≤ r := div_nonneg (twoAnchorY_nonneg hf x i z) hp.le
  have ha : twoAnchorY ν x i y ≤ connProb ν i y := sub_le_self _ (mul_nonneg (hn _ _) (hn _ _))
  have hsum := add_pos_of_nonneg_of_pos (hn i x) (hp.trans_le ha)
  refine ⟨⟨hr, (div_le_div_iff₀ hp hxy).mpr ?_⟩, div_nonneg (hn _ _) hsum.le,
    (div_le_iff₀ hsum).mpr ?_⟩
  · rwa [mul_comm, mul_comm (twoAnchorY ν x y z)]
  · rw [add_mul]
    calc
      _ = connProb ν x z * connProb ν i x + r * twoAnchorY ν x i y := by
        rw [show r * twoAnchorY ν x i y = twoAnchorY ν x i z from div_mul_cancel₀ _ hp.ne',
          twoAnchorY_def, connProb_comm ν z x, mul_comm (connProb ν x z), add_sub_cancel]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn i y)) (hn x z))
        (mul_le_mul_of_nonneg_left (ha.trans (le_add_of_nonneg_left (hn i x))) hr)

end Bounds

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G) {μ : Setoid (Fin G.n) → ℝ}

private theorem tendsto_cleanCore_conn_zero (μ : Setoid (Fin G.n) → ℝ) {x y : G.Struct}
    (hy : y ∉ Set.range (Sum.inl ∘ (Sum.inl : Fin G.n → G.KStruct))) (hne : y ≠ x) :
    Tendsto (fun τ => connProb (T.cleanCore μ τ) x y) (𝓝[>] 0) (𝓝 0) := by
  have hz := (connProb_comm _ x y).trans (T.cleanCore_zero_conn μ hy hne)
  have hc := (continuous_connProb x y).comp (T.continuous_cleanCore μ)
  simpa only [Function.comp_def, hz] using
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

/-- The endpoints of any given path disconnect in the zero-scale limit. -/
theorem tendsto_cleanCore_end (μ : Setoid (Fin G.n) → ℝ) (a : G.PPath) :
    Tendsto (fun τ => connProb (T.cleanCore μ τ) (.inl (G.endB a)) (.inl (G.endW a)))
      (𝓝[>] 0) (𝓝 0) :=
  T.tendsto_cleanCore_conn_zero μ (by simp [StepGeom.endW])
    (Sum.inl_injective.ne (G.endB_ne_endW a).symm)

variable (hμ : μ ∈ bondLaws (Fin G.n)) (hblock : ∀ S, 0 < μ (Setoid.block S))

include hμ hblock

private theorem tendsto_oriented {a : G.PPath} {x y i : G.KStruct} (s : Fin 2)
    (hxy : x ≠ y) (hix : i ≠ x) (hiy : i ≠ y) (he : s(x, y) = s(G.endB a, G.endW a)) :
    let ν := T.cleanCore μ
    let X : G.Struct := .inl x; let Y : G.Struct := .inl y
    let I : G.Struct := .inl i; let Z : G.Struct := .inr (a, s)
    Tendsto (fun τ => connProb (ν τ) I Z / (connProb (ν τ) I X + connProb (ν τ) I Y))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun τ => twoAnchorY (ν τ) X I Z * twoAnchorY (ν τ) X Y Z /
        ((1 - connProb (ν τ) X Z ^ 2) * twoAnchorY (ν τ) X I Y)) (𝓝[>] 0) (𝓝 0) := by
  intro ν X Y I Z
  have h₀ : Tendsto (fun τ => connProb (ν τ) X Y) (𝓝[>] 0) (𝓝 0) := by
    dsimp only [X, Y, ν]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.tendsto_cleanCore_end μ a
    · simp_rw [connProb_comm (T.cleanCore μ _) (.inl (G.endW a)) (.inl (G.endB a))]
      exact T.tendsto_cleanCore_end μ a
  have hZ : Z ∉ Set.range (Sum.inl ∘ (Sum.inl : Fin G.n → G.KStruct)) := by simp [Z]
  have hx := T.tendsto_cleanCore_conn_zero μ (x := X) hZ Sum.inr_ne_inl
  have hy := T.tendsto_cleanCore_conn_zero μ (x := Y) hZ Sum.inr_ne_inl
  have hY : Tendsto (fun τ => twoAnchorY (ν τ) X Y Z) (𝓝[>] 0) (𝓝 0) := by
    simp only [twoAnchorY_def, connProb_comm _ Y X, connProb_comm _ Z X]
    simpa only [mul_zero, sub_zero] using hy.sub (h₀.mul hx)
  have hden {f : ℝ → ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun τ => 1 - f τ ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using (h.pow 2).const_sub 1
  let R (τ : ℝ) := twoAnchorY (ν τ) X I Z / twoAnchorY (ν τ) X I Y
  have hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      R τ ∈ Set.Icc (0 : ℝ) (twoAnchorY (ν τ) X Y Z / (1 - connProb (ν τ) X Y ^ 2)) ∧
      connProb (ν τ) I Z / (connProb (ν τ) I X + connProb (ν τ) I Y) ∈
        Set.Icc (0 : ℝ) (connProb (ν τ) X Z + R τ) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, (hden h₀).eventually_const_lt zero_lt_one]
      with τ hτ hd
    have ht : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    exact side_bounds (T.cleanCore_mem hμ ht) hd (T.cleanCore_Y_pos hμ hblock hτ hix hxy.symm)
      (addPrivatePaths_split_le (lawMap_mem_bondLaws Sum.inl hμ) (T.pathBias_isBias ht)
        s hxy hix hiy he)
  have hr : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (hb.mono fun _ h => h.1.1) (hb.mono fun _ h => h.1.2) ?_
    simpa only [zero_div] using! hY.div (hden h₀) one_ne_zero
  constructor
  · refine squeeze_zero' (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2) ?_
    simpa only [add_zero] using hx.add hr
  · simpa only [R, Pi.div_apply, div_mul_div_comm, mul_comm (twoAnchorY _ X I Y), zero_mul]
      using hr.mul (hY.div (hden hx) one_ne_zero)

/-- All three ratios vanish, including when the other kept vertex is itself a centre. -/
theorem tendsto_sideRatio_cleanLaw (v : ℝ) (a : G.PPath) {k : G.KStruct} (hk : k ∈ G.others a) :
    Tendsto (fun τ => G.sideRatio (T.cleanLaw μ v τ) a k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hb, hw⟩ := G.mem_others.mp hk
  obtain ⟨hu, hu'⟩ := T.tendsto_oriented hμ hblock (a := a) 0 (G.endB_ne_endW a) hb hw rfl
  obtain ⟨hv, hv'⟩ := T.tendsto_oriented hμ hblock (a := a) 1 (G.endB_ne_endW a).symm hw hb
    Sym2.eq_swap
  simp_rw [add_comm (connProb (T.cleanCore μ _) (.inl k) (.inl (G.endW a)))] at hv
  have h := ((((hu.add hv).const_mul 6).pow 2).add (hu'.pow 2)).add (hv'.pow 2)
  simp only [add_zero, mul_zero, zero_pow two_ne_zero, ← add_div, ← mul_div_assoc] at h
  simp only [StepGeom.sideRatio, StepGeom.quad, StepGeom.kStructEmb, Function.Embedding.coeFn_mk,
    Function.comp_apply, twoAnchorY_def, T.cleanLaw_conn hμ]
  exact h

/-- The side sum has limit zero since the two alphabets are finite. -/
theorem tendsto_sideSum_cleanLaw (v : ℝ) :
    Tendsto (fun τ => G.sideSum (T.cleanLaw μ v τ)) (𝓝[>] 0) (𝓝 0) := by
  have h (a) := tendsto_finsetSum (a := fun _ => (0 : ℝ)) (G.others a)
    (fun k hk => T.tendsto_sideRatio_cleanLaw hμ hblock v a hk)
  simp only [sum_const_zero] at h
  simpa only [sum_const_zero, StepGeom.sideSum] using
    tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ (fun a _ => h a)

end StepTemplate

end BondPair

end Percolation
