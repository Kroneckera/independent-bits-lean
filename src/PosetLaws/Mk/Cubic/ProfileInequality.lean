/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.Elimination
public import PosetLaws.Mk.Cubic.ReceiverKernel
public import PosetLaws.Mk.Cubic.SourceDimension
public import PosetLaws.Tools.LinearAlgebra.CliffordSubspace

/-!
# The rank split of the cubic, for every profile

Let `f` be an increasing map from the subsets of a finite set `C` to the star `Mₖ`.

Statement in words (`exists_rankSplit_e3Count`): the coefficients `pairH f μ` of `H` can be divided
into two nonnegative parts `r μ` and `pairH f μ - r μ` such that for every profile `ν` the number
`e3Count f ν` of the triples with three colors in increasing order is at most the sum of
`r (ν - S)` over the sets `S ≤ ν` with the value `⊤` and of `(pairH f - r) (ν - S)` over the sets
`S ≤ ν` with the value `⊥`.

Here `r μ` is the dimension of `pairSubspace` on the face of `μ`, divided by `4 * d`, for a
half-space system of `k` subspaces of a space of dimension `4 * d`. For the proof, the source space
of `ν`, whose dimension is a count of triples (`finrank_sourceSubspace`), is mapped by `basisMap`.
The values at the triples with the values `⊤`, `⊥`, `⊤` lie in a space of a known dimension
(`basisMap_mem_enlargedPairSubspace`), and the functions for which these values vanish satisfy the
linear conditions of `Mk/Cubic/ReceiverKernel`.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

variable {k : ℕ} {C : Type*} [DecidableEq C] [Fintype C]

section Dimension

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
  {B : LinearMap.BilinForm (ZMod 2) L} {F : Fin k → Submodule (ZMod 2) L} {d : ℕ}

/-- **The dimension of the source space** is at most the dimension of the space of the values at the
triples with the values `⊤`, `⊥`, `⊤` and that of the solutions of the conditions. -/
theorem finrank_sourceSubspace_le (hF : IsHalfSpaceSystem B F d) {f : Finset C → Mk k}
    (hf : Monotone f) (ν : C → ℕ) :
    finrank (ZMod 2) (sourceSubspace F (fun i => B.orthogonal (F i)) f ν) ≤
      ∑ Z with (f Z = .top ∧ setProfile Z ≤ ν) ∧ IsPairProfile (ν - setProfile Z),
        finrank (ZMod 2) (enlargedPairSubspace F f (faceLow (ν - setProfile Z))
          (faceHigh (ν - setProfile Z))) +
      finrank (ZMod 2) (⨆ m ∈ ({m | (f m = .bot ∧ setProfile m ≤ ν) ∧
        IsPairProfile (ν - setProfile m)} : Finset (Finset C)),
          kernelTestSpace B F f ν m).dualCoannihilator := by
  classical
  set V := sourceSubspace F (fun i => B.orthogonal (F i)) f ν
  set T : Finset (Finset C) :=
    {Z | (f Z = .top ∧ setProfile Z ≤ ν) ∧ IsPairProfile (ν - setProfile Z)} with hT
  -- the values at the triples with the values `⊤`, `⊥`, `⊤`
  let Ψ : V →ₗ[ZMod 2] Finset C → Finset C → L := LinearMap.pi fun Z => LinearMap.pi fun m =>
    if Z ∈ T ∧ m ∈ pairReceivers f (faceLow (ν - setProfile Z)) (faceHigh (ν - setProfile Z)) then
      LinearMap.proj (profileCompl (ν - setProfile Z) m, m, Z) ∘ₗ basisMap f ∘ₗ V.subtype else 0
  have hΨ : ∀ c Z m, Ψ c Z m = if Z ∈ T ∧ m ∈ pairReceivers f (faceLow (ν - setProfile Z))
      (faceHigh (ν - setProfile Z)) then
        basisMap f c.val (profileCompl (ν - setProfile Z) m, m, Z) else 0 := by
    intro c Z m
    simp only [Ψ, LinearMap.pi_apply]
    split_ifs <;> rfl
  rw [← LinearMap.finrank_range_add_finrank_ker Ψ]
  refine Nat.add_le_add ?_ ?_
  · -- they lie in the enlarged subspaces of the faces
    let U (Z : Finset C) : Submodule (ZMod 2) (Finset C → L) := if Z ∈ T then
      enlargedPairSubspace F f (faceLow (ν - setProfile Z)) (faceHigh (ν - setProfile Z)) else ⊥
    have hUT : ∀ Z ∈ T, U Z = enlargedPairSubspace F f (faceLow (ν - setProfile Z))
        (faceHigh (ν - setProfile Z)) := fun Z hZ => ite_eq_left hZ
    have hUT' : ∀ Z ∉ T, U Z = ⊥ := fun Z hZ => ite_eq_right hZ
    have hU : LinearMap.range Ψ ≤ Submodule.pi Set.univ U := by
      rintro _ ⟨c, rfl⟩ Z -
      change Ψ c Z ∈ U Z
      by_cases hZ : Z ∈ T
      · have h := basisMap_mem_enlargedPairSubspace hf c.property (faceLow (ν - setProfile Z))
          (faceHigh (ν - setProfile Z)) Z
        have h1 : Ψ c Z = fun m => if m ∈ pairReceivers f (faceLow (ν - setProfile Z))
            (faceHigh (ν - setProfile Z)) then
              basisMap f c.val (profileCompl (ν - setProfile Z) m, m, Z) else 0 :=
          funext fun m => by simp only [hΨ, hZ, true_and]
        rw [h1, hUT Z hZ]
        exact h
      · have h1 : Ψ c Z = 0 := funext fun m => by simp [hΨ, hZ]
        rw [h1]
        exact Submodule.zero_mem _
    refine (Submodule.finrank_mono hU).trans (le_of_eq ?_)
    rw [finrank_pi_univ, ← sum_subset (subset_univ T) fun Z _ hZ => by rw [hUT' Z hZ, finrank_bot]]
    exact sum_congr rfl fun Z hZ => by rw [hUT Z hZ]
  · -- if they vanish, then the conditions hold for the representative
    have hsupp : ∀ c : LinearMap.ker Ψ,
        basisMap f c.val.val ∈ supportSubmodule (kernelTriples f ν) := by
      intro c s hs
      by_contra hcs
      obtain ⟨h1, h2, r, hr, hrs⟩ := exists_of_basisMap_ne_zero hf hcs
      have hν : multiplicity s = ν := hrs.trans (mem_sourceSubspace.1 c.val.property r hr).1
      by_cases h3 : f s.1 = .top
      · -- the value is one of those that vanish
        have h4 : setProfile s.2.2 + pairProfile s.2.1 s.1 = ν := by
          rw [← hν]
          funext x
          simp only [Pi.add_apply, setProfile, pairProfile, multiplicity]
          omega
        obtain ⟨hle, hp⟩ := setProfile_add_eq_iff.1 h4
        obtain ⟨hμ, hI, h5⟩ := pairProfile_eq_iff.1 hp
        have h6 := congrFun (congrFun (LinearMap.mem_ker.1 c.property) s.2.2) s.2.1
        rw [hΨ, ite_eq_left ⟨mem_filter.2 ⟨mem_univ _, ⟨h2, hle⟩, hμ⟩,
          mem_filter.2 ⟨hI, h1, (congrArg f h5).symm.trans h3⟩⟩, ← h5] at h6
        exact hcs h6
      · exact hs (mem_filter.2 ⟨mem_univ _, hν, h3, h1, h2⟩)
    let Φ : LinearMap.ker Ψ →ₗ[ZMod 2] supportSubmodule (L := L) (kernelTriples f ν) :=
      LinearMap.codRestrict _ (basisMap f ∘ₗ V.subtype ∘ₗ (LinearMap.ker Ψ).subtype) hsupp
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ Φ fun c => ?_)
      ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
    · rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      have hle : (⨆ m ∈ ({m | (f m = .bot ∧ setProfile m ≤ ν) ∧
          IsPairProfile (ν - setProfile m)} : Finset (Finset C)), kernelTestSpace B F f ν m) ≤
            LinearMap.ker (Dual.eval (ZMod 2) _ (Φ c)) := by
        refine iSup₂_le fun m hm => iSup₂_le fun y hy => ?_
        rintro _ ⟨h, hh, rfl⟩
        obtain ⟨⟨hfm, hmν⟩, hμ⟩ := (mem_filter.1 hm).2
        exact kernelTest_basisMap_eq_zero hf c.val.property hfm hmν hμ (mem_filter.1 hy).1
          (mem_filter.1 hy).2 hh
      exact hle hφ
    · have h0 : basisMap f c.val.val = 0 := congrArg (fun x => x.val.val) hc
      refine Subtype.ext (Subtype.ext (eq_zero_of_isKernelVector
        (fun i j hij => hF.disjoint i j hij) (fun i j hij => hF.disjoint_orthogonal_orthogonal hij)
        hF.disjoint_orthogonal hf ⟨c.val.property, fun t h1 h2 => ?_⟩))
      rw [← act_arrowMatrix_basisMap hf _ h1 h2, h0, map_zero, Pi.zero_apply]

/-- **The rank split of a profile, by dimensions.** -/
theorem e3Count_add_le (hF : IsHalfSpaceSystem B F d) {f : Finset C → Mk k} (hf : Monotone f)
    (ν : C → ℕ) :
    4 * d * e3Count f ν + 4 * d * ∑ S with f S = .bot ∧ setProfile S ≤ ν,
        pairColorCount f (ν - setProfile S) +
      ∑ S with f S = .bot ∧ setProfile S ≤ ν, pairRank F f (ν - setProfile S) ≤
    ∑ S with f S = .top ∧ setProfile S ≤ ν, pairRank F f (ν - setProfile S) +
      4 * d * ∑ S with f S = .bot ∧ setProfile S ≤ ν, pairPoleCount f (ν - setProfile S) := by
  have h1 := finrank_sourceSubspace_le hF hf ν
  have h2 := finrank_kernelTests_add_le hF hf ν
  -- the dimensions of the enlarged subspaces
  have h3 : ∑ Z with (f Z = .top ∧ setProfile Z ≤ ν) ∧ IsPairProfile (ν - setProfile Z),
      finrank (ZMod 2) (enlargedPairSubspace F f (faceLow (ν - setProfile Z))
        (faceHigh (ν - setProfile Z))) =
      ∑ S with f S = .top ∧ setProfile S ≤ ν, pairRank F f (ν - setProfile S) +
        4 * d * ∑ S with f S = .top ∧ setProfile S ≤ ν, pairColorCount f (ν - setProfile S) := by
    rw [sum_congr rfl fun Z hZ => finrank_enlargedPairSubspace_profile hF hf (mem_filter.1 hZ).2.2,
      mul_sum, ← sum_add_distrib, ← filter_filter]
    refine sum_filter_of_ne fun Z _ h => ?_
    by_contra hμ
    rw [pairRank, ite_eq_right hμ, pairColorCount_eq_zero f hμ, mul_zero, add_zero] at h
    exact h rfl
  -- the triples whose first set does not have the value `⊤`
  have h4 : #(kernelTriples f ν) =
      #{s : Triple C | multiplicity s = ν ∧
        (∃ j, f s.1 = .atom j) ∧ f s.2.1 = .bot ∧ f s.2.2 = .top} +
      ∑ S with f S = .bot ∧ setProfile S ≤ ν, pairPoleCount f (ν - setProfile S) := by
    simp only [pairPoleCount]
    rw [← card_filter_multiplicity_eq ν (fun S => f S = .bot) fun x y => f x = .bot ∧ f y = .top,
      ← card_union_of_disjoint]
    · congr 1
      ext s
      simp only [kernelTriples, mem_union, mem_filter, mem_univ, true_and]
      cases f s.1 <;> simp
    · refine disjoint_filter.2 fun s _ h h' => ?_
      obtain ⟨-, ⟨j, hj⟩, -⟩ := h
      exact nomatch hj.symm.trans h'.2.1
  rw [finrank_sourceSubspace hF, h3,
    card_filter_multiplicity_eq ν (fun S => f S = .top) fun x y => AtomLT (f x) (f y),
    card_filter_multiplicity_eq ν (fun S => f S = .bot) fun x y => AtomLT (f x) (f y)] at h1
  rw [h4] at h2
  change 4 * d * (_ + ∑ S with f S = .top ∧ setProfile S ≤ ν, pairColorCount f (ν - setProfile S) +
    ∑ S with f S = .bot ∧ setProfile S ≤ ν, pairColorCount f (ν - setProfile S) + e3Count f ν) ≤
      _ at h1
  rw [mul_add, mul_add, mul_add] at h1
  rw [mul_add] at h2
  omega

end Dimension

/-- **The rank split of the cubic, for every profile**: the coefficients of `H` have nonnegative
parts `r` and `pairH f - r` such that the coefficients of `e₃` are at most those of
`w r + o (H - r)`. -/
theorem exists_rankSplit_e3Count {f : Finset C → Mk k} (hf : Monotone f) :
    ∃ r : (C → ℕ) → ℝ, (∀ μ, 0 ≤ r μ ∧ r μ ≤ pairH f μ) ∧
      ∀ ν, (e3Count f ν : ℝ) ≤ profileConv f .top r ν + profileConv f .bot (pairH f - r) ν := by
  obtain ⟨L, _, _, _, B, F, d, hd, hF⟩ := exists_isHalfSpaceSystem (Fin k)
  have hd' : (0 : ℝ) < 4 * d := by positivity
  refine ⟨fun μ => pairRank F f μ / (4 * d), fun μ => ⟨by positivity, ?_⟩, fun ν => ?_⟩
  · have h : (pairRank F f μ : ℝ) + 4 * d * pairColorCount f μ ≤ 4 * d * pairPoleCount f μ := by
      exact_mod_cast pairRank_add_le hF hf μ
    rw [div_le_iff₀ hd', pairH]
    linarith
  · have h : (4 * d * e3Count f ν : ℝ) + 4 * d * ∑ S with f S = .bot ∧ setProfile S ≤ ν,
          (pairColorCount f (ν - setProfile S) : ℝ) +
        ∑ S with f S = .bot ∧ setProfile S ≤ ν, (pairRank F f (ν - setProfile S) : ℝ) ≤
      ∑ S with f S = .top ∧ setProfile S ≤ ν, (pairRank F f (ν - setProfile S) : ℝ) +
        4 * d * ∑ S with f S = .bot ∧ setProfile S ≤ ν,
          (pairPoleCount f (ν - setProfile S) : ℝ) := by
      exact_mod_cast e3Count_add_le hF hf ν
    refine le_of_mul_le_mul_left ?_ hd'
    simp only [profileConv, Pi.sub_apply, pairH, sum_sub_distrib, ← sum_div]
    rw [mul_add, mul_sub, mul_sub, mul_div_cancel₀ _ hd'.ne', mul_div_cancel₀ _ hd'.ne']
    linarith

end PosetLaws.Mk
