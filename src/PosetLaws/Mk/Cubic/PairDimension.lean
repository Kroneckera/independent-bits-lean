/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.PairSubspace
public import PosetLaws.Tools.LinearAlgebra.HalfSpaceSystem

/-!
# The dimension of the subspace of a face

Let `f` be an increasing map from the subsets of a finite set to the star `Mₖ`, and let `F` be a
half-space system of `k` subspaces of a space `L` of dimension `4 * d` over `ZMod 2`.

Statement in words (`finrank_pairSubspace_add_le`): on every face the dimension of `pairSubspace`
and `4 * d` times the number of the pairs of complements with two colors in increasing order add up
to at most `4 * d` times the number of the pairs with the values `(⊥, ⊤)`.

For the proof, let `y` and `y'` be sets of the face such that `y'` and its complement have different
colors and the complement of `y` does not have the value `⊤`. Then the row of `y`, tested with
`pairTest f D E y'`, gives `1` if `y = y'` and `0` otherwise, except when the color of `y` is that
of the complement of `y'` (`sum_pairRow_mul_pairTest`). In a half-space system different `F i` meet
only in `0`, so the pairs with two different colors contribute `2 * d` dimensions each to
`enlargedPairSubspace`, independently of `pairSubspace` and of one another
(`finrank_enlargedPairSubspace`).
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

/-- Let every subspace `W y`, `y ∈ S`, have a subspace `Z y` that meets `W y` only in `0` and
contains `V` and the other subspaces `W z`. Then the dimensions of `V` and of the subspaces `W y`
add up. -/
theorem finrank_sup_biSup_of_disjoint {K M Y : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {V : Submodule K M} {W Z : Y → Submodule K M} {S : Finset Y}
    (hV : ∀ y ∈ S, V ≤ Z y) (hW : ∀ y ∈ S, ∀ z ∈ S, z ≠ y → W z ≤ Z y)
    (hZ : ∀ y ∈ S, Disjoint (W y) (Z y)) :
    finrank K ↥(V ⊔ ⨆ y ∈ S, W y) = finrank K V + ∑ y ∈ S, finrank K (W y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show V ⊔ ⨆ y ∈ (∅ : Finset Y), W y = V by simp, sum_empty, add_zero]
  | insert y S hy ih =>
    have ih := ih (fun z hz => hV z (mem_insert_of_mem hz))
      (fun z hz x hx => hW z (mem_insert_of_mem hz) x (mem_insert_of_mem hx))
      (fun z hz => hZ z (mem_insert_of_mem hz))
    have hle : V ⊔ ⨆ z ∈ S, W z ≤ Z y :=
      sup_le (hV y (mem_insert_self y S)) (iSup₂_le fun z hz =>
        hW y (mem_insert_self y S) z (mem_insert_of_mem hz) fun h => hy (h ▸ hz))
    have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ ⨆ z ∈ S, W z) (W y)
    rw [((hZ y (mem_insert_self y S)).symm.mono_left hle).eq_bot, finrank_bot, add_zero, ih] at h
    rw [Finset.iSup_insert, sum_insert hy, sup_comm (W y), ← sup_assoc, h]
    ring

variable {k : ℕ} {C : Type*} [DecidableEq C]

/-- The test of the set `y'` of the face: the number, modulo 2, of the sets `b` between `m` and `y'`
whose complement has the value `⊤`. -/
def pairTest (f : Finset C → Mk k) (D E y' m : Finset C) : ZMod 2 :=
  #{b ∈ Icc m y' | f (faceCompl D E b) = .top}

/-- For sets `b` and `u` of a face, the number of the sets `b'` between `D` and `u` that meet `b`
only in `D` is odd if and only if `u ⊆ b`. -/
theorem natCast_card_filter_inter_eq {D b u : Finset C} (hb : D ⊆ b) (hu : D ⊆ u) :
    (#{b' ∈ Icc D u | b ∩ b' = D} : ZMod 2) = if u ⊆ b then 1 else 0 := by
  have h : ({b' ∈ Icc D u | b ∩ b' = D} : Finset _) = Icc D ((u \ b) ∪ D) := by
    ext b'
    simp only [mem_filter, mem_Icc, Finset.ext_iff, subset_iff, mem_inter, mem_union, mem_sdiff,
      ← forall_and]
    refine ⟨fun h c => ?_, fun h c => ?_⟩ <;> have h := h c <;> have hb := @hb c <;>
      have hu := @hu c <;> tauto
  rw [h, natCast_card_Icc_finset]
  refine if_congr ⟨fun h c hc => ?_, fun h => ?_⟩ rfl rfl
  · by_contra hcb
    exact hcb (hb (h ▸ mem_union_left D (mem_sdiff.2 ⟨hc, hcb⟩)))
  · rw [sdiff_eq_empty_iff_subset.2 h, empty_union]

/-- **Rows against tests**: let the complement of `y` not have the value `⊤`, and let `y'` and its
complement have the colors `i'` and `j'`, where `j'` is not the color of `y`. Then the row of `y`
gives `1` with the test of `y'` if `y = y'`, and `0` otherwise. -/
theorem sum_pairRow_mul_pairTest {f : Finset C → Mk k} (hf : Monotone f) {D E y y' : Finset C}
    (hy : y ∈ Icc D E) (hy' : y' ∈ Icc D E) {i i' j' : Fin k} (hfy : f y = .atom i)
    (hfx : f (faceCompl D E y) ≠ .top) (hfy' : f y' = .atom i')
    (hfx' : f (faceCompl D E y') = .atom j') (hij' : i ≠ j') :
    ∑ m ∈ pairReceivers f D E, pairRow f D E y m * pairTest f D E y' m =
      if y = y' then 1 else 0 := by
  obtain ⟨hDy, hyE⟩ := mem_Icc.1 hy
  obtain ⟨hDy', hyE'⟩ := mem_Icc.1 hy'
  -- the sets `b` below `y` with the value `⊥`, the sets `b'` below `y'` with a complement of the
  -- value `⊤`, and whether they meet only in `D`
  let P (b' : Finset C) : Prop := f (faceCompl D E b') = .top
  let g (b b' : Finset C) : ZMod 2 := if b ∩ b' = D then 1 else 0
  have hg : ∀ b u : Finset C, D ⊆ b → D ⊆ u → ∑ b' ∈ Icc D u, g b b' = if u ⊆ b then 1 else 0 :=
    fun b u hb hu => by rw [← natCast_card_filter_inter_eq hb hu, natCast_card_filter]
  have h1 : ∑ m ∈ pairReceivers f D E, pairRow f D E y m * pairTest f D E y' m =
      ∑ b ∈ Icc D y with f b = .bot, ∑ b' ∈ Icc D y' with P b', g b b' := by
    have hm : ∀ m ∈ pairReceivers f D E, pairRow f D E y m * pairTest f D E y' m =
        ∑ b ∈ Icc D y with f b = .bot, ∑ b' ∈ Icc D y' with P b',
          if m ⊆ b ∩ b' then 1 else 0 := fun m hm => by
      have hDm := (mem_Icc.1 (mem_filter.1 hm).1).1
      have hI : ∀ (u : Finset C) (Q : Finset C → Prop) [DecidablePred Q],
          (#{b ∈ Icc m u | Q b} : ZMod 2) = ∑ b ∈ Icc D u with Q b, if m ⊆ b then 1 else 0 := by
        intro u Q _
        rw [← natCast_card_filter, filter_filter]
        congr 2
        ext b
        simp only [mem_filter, mem_Icc]
        exact ⟨fun h => ⟨⟨hDm.trans h.1.1, h.1.2⟩, h.2, h.1.1⟩,
          fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1⟩⟩
      rw [pairRow, ite_eq_left hm, pairTest, hI, hI, sum_mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
      by_cases h : m ⊆ b <;> by_cases h' : m ⊆ b' <;> simp [subset_inter_iff, h, h']
    rw [sum_congr rfl hm, sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b' hb' => ?_
    obtain ⟨hb, hfb⟩ := mem_filter.1 hb
    obtain ⟨hb', hfb'⟩ := mem_filter.1 hb'
    rw [mem_Icc] at hb hb'
    -- every set of the face below `b ∩ b'` is a receiver
    have h : ({m ∈ pairReceivers f D E | m ⊆ b ∩ b'} : Finset _) = Icc D (b ∩ b') := by
      ext m
      simp only [pairReceivers, mem_filter, mem_Icc]
      refine ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h => ⟨⟨⟨h.1, ?_⟩, ?_, ?_⟩, h.2⟩⟩
      · exact h.2.trans (inter_subset_left.trans (hb.2.trans hyE))
      · exact (le_bot_iff' _).1 (hfb ▸ hf (h.2.trans inter_subset_left))
      · exact (top_le_iff' _).1
          (hfb' ▸ hf (faceCompl_subset_faceCompl D E (h.2.trans inter_subset_right)))
    rw [← natCast_card_filter, h, natCast_card_Icc_finset]
    exact if_congr eq_comm rfl rfl
  -- if all sets `b` below `y` are admitted, then the sum vanishes
  have h2 : ∑ b ∈ Icc D y, ∑ b' ∈ Icc D y' with P b', g b b' = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun b' hb' => ?_
    obtain ⟨hb', hfb'⟩ := mem_filter.1 hb'
    simp only [g, inter_comm _ b']
    refine (hg b' y (mem_Icc.1 hb').1 hDy).trans (ite_eq_right fun h => hfx ?_)
    exact (top_le_iff' _).1 (hfb' ▸ hf (faceCompl_subset_faceCompl D E h))
  -- if `b` does not have the value `⊥`, then all sets `b'` may be admitted
  have h3 : ∀ b ∈ {b ∈ Icc D y | ¬f b = .bot}, ∑ b' ∈ Icc D y' with P b', g b b' =
      if y' ⊆ b then 1 else 0 := by
    intro b hb
    obtain ⟨hb, hfb⟩ := mem_filter.1 hb
    rw [← hg b y' (mem_Icc.1 hb).1 hDy']
    refine sum_subset (filter_subset _ _) fun b' hb' hP => ite_eq_right fun h => hij' ?_
    have hP : f (faceCompl D E b') ≠ .top := fun h => hP (mem_filter.2 ⟨hb', h⟩)
    have hbE : b ∈ Icc D E := Icc_subset_Icc_right hyE hb
    have h4 := hf ((inter_eq_iff_subset_faceCompl hbE (Icc_subset_Icc_right hyE' hb')).1 h)
    rw [eq_atom_of_le_atom (hfy ▸ hf (mem_Icc.1 hb).2) hfb, eq_atom_of_atom_le
      (hfx' ▸ hf (faceCompl_subset_faceCompl D E (mem_Icc.1 hb').2)) hP] at h4
    simpa using (le_atom_iff _ _).1 h4
  -- a set `b` that contains `y'` does not have the value `⊥`
  have h4 : ∑ b ∈ Icc D y with ¬f b = .bot, (if y' ⊆ b then (1 : ZMod 2) else 0) =
      if y = y' then 1 else 0 := by
    rw [← natCast_card_filter, filter_filter]
    refine Eq.trans ?_ ((natCast_card_Icc_finset y' y).trans (if_congr eq_comm rfl rfl))
    congr 2
    ext b
    simp only [mem_filter, mem_Icc]
    refine ⟨fun h => ⟨h.2.2, h.1.2⟩, fun h => ⟨⟨hDy'.trans h.1, h.2⟩, fun hb => ?_, h.1⟩⟩
    have := hf h.1
    rw [hfy', hb] at this
    exact nomatch (le_bot_iff' _).1 this
  rw [← sum_filter_add_sum_filter_not _ (fun b => f b = .bot), ← h1, sum_congr rfl h3, h4] at h2
  exact CharTwo.add_eq_zero.1 h2

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] {B : LinearMap.BilinForm (ZMod 2) L}
  {F : Fin k → Submodule (ZMod 2) L} {d : ℕ}

/-- The two orders of two different colors occur equally often on a face. -/
theorem card_filter_atomLT_or_atomLT (f : Finset C → Mk k) (D E : Finset C) :
    #{y ∈ Icc D E | AtomLT (f y) (f (faceCompl D E y)) ∨ AtomLT (f (faceCompl D E y)) (f y)} =
      2 * #(faceColorPairs f D E) := by
  have h : #{y ∈ Icc D E | AtomLT (f (faceCompl D E y)) (f y)} = #(faceColorPairs f D E) := by
    refine card_nbij' (faceCompl D E) (faceCompl D E) ?_ ?_ ?_ ?_ <;> intro y hy <;>
      obtain ⟨hy, h⟩ := mem_filter.1 hy
    · exact mem_filter.2 ⟨faceCompl_mem_Icc hy, by rwa [faceCompl_faceCompl hy]⟩
    · exact mem_filter.2 ⟨faceCompl_mem_Icc hy, by rwa [faceCompl_faceCompl hy]⟩
    · exact faceCompl_faceCompl hy
    · exact faceCompl_faceCompl hy
  rw [filter_or, card_union_of_disjoint, h, faceColorPairs, two_mul]
  refine disjoint_filter.2 fun y _ h h' => ?_
  obtain ⟨i, j, hij, hi, hj⟩ := h
  rw [hi, hj, atomLT_atom_atom] at h'
  exact lt_asymm hij h'

/-- **The dimension of the enlarged subspace of a face**: every pair of complements with two colors
in increasing order contributes `4 * d` dimensions. -/
theorem finrank_enlargedPairSubspace [Finite C] [FiniteDimensional (ZMod 2) L]
    (hF : IsHalfSpaceSystem B F d) {f : Finset C → Mk k} (hf : Monotone f) (D E : Finset C) :
    finrank (ZMod 2) (enlargedPairSubspace F f D E) =
      finrank (ZMod 2) (pairSubspace F f D E) + 4 * d * #(faceColorPairs f D E) := by
  -- the reading of a function by the test of `y`
  let T (y : Finset C) : (Finset C → L) →ₗ[ZMod 2] L :=
    ∑ m ∈ pairReceivers f D E, pairTest f D E y m • LinearMap.proj m
  have hT : ∀ y z h, T y (pairGen f D E z h) =
      (∑ m ∈ pairReceivers f D E, pairRow f D E z m * pairTest f D E y m) • h := fun y z h => by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, pairGen_apply,
      smul_smul, sum_smul, mul_comm]
  set S : Finset (Finset C) := {y ∈ Icc D E | AtomLT (f y) (f (faceCompl D E y)) ∨
    AtomLT (f (faceCompl D E y)) (f y)} with hS
  have hSmem : ∀ y ∈ S, y ∈ Icc D E ∧
      ∃ i j : Fin k, i ≠ j ∧ f y = .atom i ∧ f (faceCompl D E y) = .atom j := fun y hy =>
    ⟨(mem_filter.1 hy).1, atomLT_or_atomLT_iff.1 (mem_filter.1 hy).2⟩
  -- the readings of the other rows lie in the subspace of the complement of `y`
  have hker : ∀ y ∈ S, ∀ z ∈ Icc D E, f (faceCompl D E z) ≠ .top → z ≠ y →
      (colorSpace F (f z)).map (pairGen f D E z) ≤
        (colorSpace F (f (faceCompl D E y))).comap (T y) := by
    intro y hy z hz hzx hzy
    obtain ⟨hy, i', j', -, hfy, hfx⟩ := hSmem y hy
    rw [Submodule.map_le_iff_le_comap]
    intro h hh
    rw [Submodule.mem_comap, Submodule.mem_comap, hT, hfx]
    cases hfz : f z with
    | bot => simp_all [colorSpace]
    | top => simp_all [colorSpace]
    | atom i =>
      rw [hfz] at hh
      by_cases hij : i = j'
      · exact Submodule.smul_mem _ _ (hij ▸ hh)
      · rw [sum_pairRow_mul_pairTest hf hz hy hfz hzx hfy hfx hij, ite_eq_right hzy, zero_smul]
        exact Submodule.zero_mem _
  -- the test of `y` recovers the vector from its product with the row of `y`
  have hself : ∀ y ∈ S, ∀ h : L, T y (pairGen f D E y h) = h := by
    intro y hy h
    obtain ⟨hy, i', j', hij, hfy, hfx⟩ := hSmem y hy
    rw [hT, sum_pairRow_mul_pairTest hf hy hy hfy (by simp [hfx]) hfy hfx hij, ite_eq_left rfl,
      one_smul]
  have hdim : ∀ y ∈ S, finrank (ZMod 2) ((colorSpace F (f y)).map (pairGen f D E y)) = 2 * d := by
    intro y hy
    obtain ⟨-, i, j, -, hfy, -⟩ := hSmem y hy
    have hinj : Function.Injective (pairGen f D E y : L →ₗ[ZMod 2] _) := fun h h' hh => by
      rw [← hself y hy h, hh, hself y hy h']
    rw [← hF.finrank_F i, hfy]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  rw [enlargedPairSubspace, ← hS, finrank_sup_biSup_of_disjoint
    (Z := fun y => (colorSpace F (f (faceCompl D E y))).comap (T y)), sum_congr rfl hdim,
    sum_const, hS, card_filter_atomLT_or_atomLT, smul_eq_mul]
  · ring
  · exact fun y hy => iSup₂_le fun z hz => by
      obtain ⟨hz, hzx⟩ := mem_filter.1 hz
      refine hker y hy z hz (by simp [hzx]) fun h => ?_
      obtain ⟨-, i, j, -, -, hfx⟩ := hSmem y hy
      simp [h, hfx] at hzx
  · intro y hy z hz hzy
    obtain ⟨hzI, i, j, -, -, hfx⟩ := hSmem z hz
    exact hker y hy z hzI (by simp [hfx]) hzy
  · intro y hy
    rw [Submodule.disjoint_def]
    rintro _ ⟨h, hh, rfl⟩ hh'
    rw [Submodule.mem_comap, hself y hy] at hh'
    obtain ⟨-, i, j, hij, hfy, hfx⟩ := hSmem y hy
    rw [SetLike.mem_coe, hfy] at hh
    rw [hfx] at hh'
    rw [Submodule.disjoint_def.1 (hF.disjoint i j hij) h hh hh', map_zero]

/-- **The dimension of the subspace of a face**: with `4 * d` for every pair of complements with two
colors in increasing order it is at most `4 * d` for every pair with the values `(⊥, ⊤)`. -/
theorem finrank_pairSubspace_add_le [Finite C] [FiniteDimensional (ZMod 2) L]
    (hF : IsHalfSpaceSystem B F d) {f : Finset C → Mk k} (hf : Monotone f) (D E : Finset C) :
    finrank (ZMod 2) (pairSubspace F f D E) + 4 * d * #(faceColorPairs f D E) ≤
      4 * d * #(pairReceivers f D E) := by
  rw [← finrank_enlargedPairSubspace hF hf, ← hF.finrank_eq, mul_comm, ← finrank_supportSubmodule]
  exact Submodule.finrank_mono (enlargedPairSubspace_le_supportSubmodule F f D E)

end PosetLaws.Mk
