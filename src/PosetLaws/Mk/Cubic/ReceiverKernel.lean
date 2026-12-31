/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.PairRank
public import PosetLaws.Mk.Cubic.ReceiverBasis

/-!
# Linear conditions on the representatives

Let `f` be an increasing map from the subsets of a finite set to the star `Mₖ`, and let `ν` be a
profile. Let `F` be a half-space system of `k` subspaces of a space of dimension `4 * d` over
`ZMod 2`, with the bilinear form `B`, and let `c` be a function in the source space of `ν`. The
representative `basisMap f c` vanishes outside of the triples of the profile `ν` whose second set
has the value `⊥` and whose third set has the value `⊤`.

Statement in words (`finrank_kernelTests_add_le`): suppose that `basisMap f c` vanishes also at the
triples whose first set has the value `⊤`. The functions with this property satisfy linear
conditions (`kernelTest`, `kernelTest_basisMap_eq_zero`), and the solutions of these conditions
form a space of dimension at most `4 * d` times the number of the remaining triples, minus the sum
of `pairRank F f (ν - m)` over the sets `m ≤ ν` with the value `⊥`.

For the proof, the conditions for the second set `m` see only values at triples whose second set
contains `m`. So they are independent for different `m`, and those for one `m` have the rank
`pairRank F f (ν - m)`, as one sees at the triples whose first set has the value `⊥`.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

/-- **Triangular families of subspaces**: let `P i` be a linear map that vanishes on all subspaces
`Λ j`, `j ≠ i`, with a rank `ρ j` that is not less than `ρ i`. Then the dimensions of the images of
the subspaces `Λ i` under the maps `P i` add up to at most the dimension of the sum of the
subspaces. -/
theorem sum_finrank_map_le_finrank_biSup {K M N I : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] (Λ : I → Submodule K M)
    (P : I → M →ₗ[K] N) (ρ : I → ℕ) (S : Finset I)
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ρ i ≤ ρ j → Λ j ≤ LinearMap.ker (P i)) :
    ∑ i ∈ S, finrank K ((Λ i).map (P i)) ≤ finrank K ↥(⨆ i ∈ S, Λ i) := by
  classical
  induction S using Finset.induction_on_min_value ρ with
  | empty => simp
  | insert i S hi hρ ih =>
    have ih := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    set W := ⨆ j ∈ S, Λ j
    have hW : W ≤ LinearMap.ker (P i) := iSup₂_le fun j hj =>
      h i (mem_insert_self i S) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) (hρ j hj)
    rw [sum_insert hi, Finset.iSup_insert]
    change _ ≤ finrank K ↥(Λ i ⊔ W)
    have h1 := LinearMap.finrank_range_add_finrank_ker ((P i).domRestrict (Λ i ⊔ W))
    rw [LinearMap.range_domRestrict, Submodule.map_sup, LinearMap.le_ker_iff_map.1 hW,
      sup_bot_eq] at h1
    have h2 : finrank K W ≤ finrank K (LinearMap.ker ((P i).domRestrict (Λ i ⊔ W))) := by
      refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _
        (Submodule.inclusion (le_sup_right : W ≤ Λ i ⊔ W)) fun w => hW w.property) fun v w hvw => ?_
      exact Submodule.inclusion_injective _ (congrArg Subtype.val hvw)
    omega

variable {k : ℕ} {C L : Type*} [DecidableEq C] [Fintype C] [AddCommGroup L] [Module (ZMod 2) L]
  {B : LinearMap.BilinForm (ZMod 2) L} {F : Fin k → Submodule (ZMod 2) L} {f : Finset C → Mk k}
  {ν : C → ℕ} {c : Triple C → L}

/-! ### The conditions -/

/-- The condition for the second set `m`, the profile `μ` of the other two sets, the set `y` of the
face of `μ` and the vector `h`: the sum of the values after two passes into the first set, at the
pairs of the face whose first set lies below `y` and has the value of `y`, paired with `h`. -/
def kernelTest (B : LinearMap.BilinForm (ZMod 2) L) (f : Finset C → Mk k) (μ : C → ℕ)
    (m y : Finset C) : L →ₗ[ZMod 2] (Triple C → L) →ₗ[ZMod 2] ZMod 2 :=
  ∑ X ∈ Icc (faceLow μ) y with f X = f y,
    B.compl₂ (LinearMap.proj (X, m, profileCompl μ X) ∘ₗ act (pass 1 0 * pass 2 0))

/-- The values of a condition. -/
theorem kernelTest_apply (μ : C → ℕ) (m y : Finset C) (h : L) (w : Triple C → L) :
    kernelTest B f μ m y h w = ∑ X ∈ Icc (faceLow μ) y with f X = f y,
      B h (act (pass 1 0 * pass 2 0) w (X, m, profileCompl μ X)) := by
  simp [kernelTest]

/-- The triples with the second set `m` whose other two sets are complements in the face of the
profile `ν - m` have the profile `ν`. -/
theorem multiplicity_profileCompl {m X : Finset C} (hm : setProfile m ≤ ν)
    (hμ : IsPairProfile (ν - setProfile m)) (hX : X ∈ profileFace (ν - setProfile m)) :
    multiplicity (X, m, profileCompl (ν - setProfile m) X) = ν := by
  have h := pairProfile_eq_iff.2 ⟨hμ, hX, rfl⟩
  refine Eq.trans (funext fun c => ?_) (setProfile_add_eq_iff.2 ⟨hm, h⟩)
  simp only [multiplicity, pairProfile, setProfile, Pi.add_apply]
  omega

/-- Two passes into the first set lead from one triple of the profile `ν` with the second set `m` to
another one if and only if the first set grows. -/
theorem pass_mul_pass_profileCompl {m X Y : Finset C} (hm : setProfile m ≤ ν)
    (hμ : IsPairProfile (ν - setProfile m)) (hX : X ∈ profileFace (ν - setProfile m))
    (hY : Y ∈ profileFace (ν - setProfile m)) :
    (pass 1 0 * pass 2 0 : TripleMatrix C) (X, m, profileCompl (ν - setProfile m) X)
      (Y, m, profileCompl (ν - setProfile m) Y) = if X ⊆ Y then 1 else 0 := by
  rw [pass_one_zero_mul_pass_two_zero_apply]
  refine if_congr ?_ rfl rfl
  rw [← faceCompl_subset_faceCompl_iff hX hY]
  exact ⟨fun h => h.2.2, fun h => ⟨congrFun ((multiplicity_profileCompl hm hμ hY).trans
    (multiplicity_profileCompl hm hμ hX).symm), Subset.rfl, h⟩⟩

/-- Let `s` be a triple of the profile `ν` whose first set does not have the value `⊥` and whose
third set does not have it either. If the set `y` of the face of `ν - m` has the color `i` and its
complement has the value `⊥`, then two passes into the first set lead from `s` to an even number of
the triples in the condition for `m` and `y`. -/
theorem sum_pass_mul_pass_eq_zero (hf : Monotone f) {m y : Finset C} {i : Fin k}
    (hm : setProfile m ≤ ν) (hμ : IsPairProfile (ν - setProfile m))
    (hy : y ∈ profileFace (ν - setProfile m)) (hfy : f y = .atom i)
    (hfx : f (profileCompl (ν - setProfile m) y) = .bot) {s : Triple C} (hs : multiplicity s = ν)
    (hX : f s.1 ≠ .bot) (hZ : f s.2.2 ≠ .bot) :
    ∑ X ∈ Icc (faceLow (ν - setProfile m)) y with f X = f y,
      (pass 1 0 * pass 2 0 : TripleMatrix C) s (X, m, profileCompl (ν - setProfile m) X) = 0 := by
  set μ := ν - setProfile m with hμν
  have hXE : ∀ X ∈ Icc (faceLow μ) y, X ∈ profileFace μ := fun X hX =>
    Icc_subset_Icc_right (mem_Icc.1 hy).2 hX
  by_cases h : m ⊆ s.2.1 ∧ faceLow μ ⊆ s.2.2
  swap
  · refine sum_eq_zero fun X _ => ?_
    rw [pass_one_zero_mul_pass_two_zero_apply]
    exact ite_eq_right fun h' => h ⟨h'.2.1, subset_union_right.trans h'.2.2⟩
  obtain ⟨hms, hDs⟩ := h
  -- the third set of `s` lies in the face, and its complement `a` contains the first set of `s`
  have hc : ∀ c, (c ∈ s.1 ∨ c ∈ s.2.2 → c ∈ faceHigh μ) ∧
      (c ∈ s.1 → c ∈ s.2.2 → c ∈ faceLow μ) := by
    intro c
    have h1 := congrFun hs c
    have h2 := hμ c
    have h3 := @hms c
    rw [mem_faceLow, mem_faceHigh]
    simp only [multiplicity] at h1
    simp only [hμν, Pi.sub_apply, setProfile] at h2 ⊢
    by_cases hm : c ∈ m <;> by_cases h4 : c ∈ s.1 <;> by_cases h5 : c ∈ s.2.1 <;>
      by_cases h6 : c ∈ s.2.2 <;> simp [hm, h4, h5, h6] at h1 h2 h3 ⊢ <;> omega
  have hsI : s.2.2 ∈ profileFace μ := mem_Icc.2 ⟨hDs, fun c h => (hc c).1 (.inr h)⟩
  set a := profileCompl μ s.2.2 with ha
  have haI : a ∈ profileFace μ := faceCompl_mem_Icc hsI
  have hsa : s.1 ⊆ a := fun c h => by
    by_cases h' : c ∈ s.2.2
    · exact mem_union_right _ ((hc c).2 h h')
    · exact mem_union_left _ (mem_sdiff.2 ⟨(hc c).1 (.inl h), h'⟩)
  -- so the triples in question are given by the sets between `a` and `y`
  have h1 : ∀ X ∈ ({X ∈ Icc (faceLow μ) y | f X = f y} : Finset _),
      (pass 1 0 * pass 2 0 : TripleMatrix C) s (X, m, profileCompl μ X) =
        if a ⊆ X then 1 else 0 := fun X hX => by
    have hX := hXE X (mem_filter.1 hX).1
    rw [pass_one_zero_mul_pass_two_zero_apply]
    refine if_congr ?_ rfl rfl
    rw [← faceCompl_subset_faceCompl_iff haI hX, ha, faceCompl_faceCompl hsI]
    exact ⟨fun h => h.2.2, fun h =>
      ⟨congrFun ((multiplicity_profileCompl hm hμ hX).trans hs.symm), hms, h⟩⟩
  have h2 : ({X ∈ {X ∈ Icc (faceLow μ) y | f X = f y} | a ⊆ X} : Finset _) = Icc a y := by
    ext X
    simp only [mem_filter, mem_Icc]
    refine ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨(mem_Icc.1 haI).1.trans h.1, h.2⟩, ?_⟩, h.1⟩⟩
    rw [hfy]
    refine eq_atom_of_le_atom (hfy ▸ hf h.2) fun hbot => hX ?_
    exact (le_bot_iff' _).1 (hbot ▸ hf (hsa.trans h.1))
  rw [sum_congr rfl h1, ← natCast_card_filter, h2, natCast_card_Icc_finset]
  refine ite_eq_right fun hay => hZ ?_
  rw [← hfx, ← hay, ha, profileCompl, profileCompl, faceCompl_faceCompl hsI]

/-- **The conditions hold** for the representative of a function in the source space. -/
theorem kernelTest_basisMap_eq_zero (hf : Monotone f)
    (hc : c ∈ sourceSubspace F (fun i => B.orthogonal (F i)) f ν) {m y : Finset C}
    (hfm : f m = .bot) (hm : setProfile m ≤ ν) (hμ : IsPairProfile (ν - setProfile m))
    (hy : y ∈ profileFace (ν - setProfile m)) (hfx : f (profileCompl (ν - setProfile m) y) = .bot)
    {h : L} (hh : h ∈ colorSpace F (f y)) :
    kernelTest B f (ν - setProfile m) m y h (basisMap f c) = 0 := by
  cases hfy : f y with
  | bot => simp_all [colorSpace]
  | top => simp_all [colorSpace]
  | atom i =>
    rw [hfy] at hh
    have horth : ∀ {W : Triple C → L} {M : TripleMatrix C} {t : Triple C},
        (∀ s, M s t ≠ 0 → W s ≠ 0 → B h (W s) = 0) → B h (act M W t) = 0 := fun hW =>
      LinearMap.mem_ker.1 (act_mem (W := LinearMap.ker (B h)) fun s h1 h2 => hW s h1 h2)
    -- `h` is orthogonal to the values at the triples whose third set has the color `i`
    have hG : ∀ s, c s ≠ 0 → f s.2.2 = .atom i → B h (c s) = 0 := fun s hs hi => by
      have h1 := (mem_sourceSubspace.1 hc s hs).2.2.2
      rw [hi] at h1
      exact LinearMap.BilinForm.mem_orthogonal_iff.1 h1 h hh
    -- the representative can be replaced by the function
    have h1 : ∀ X, f X = .atom i → ∀ Z, B h (act (pass 1 0 * pass 2 0) (basisMap f c) (X, m, Z)) =
        B h (act (pass 1 0 * pass 2 0) c (X, m, Z)) := by
      intro X hX Z
      rw [← arrowMatrix_mul_companionMatrix, act_mul, act_mul, ← sub_eq_zero, ← map_sub,
        ← Pi.sub_apply, ← map_sub]
      refine horth fun u hu _ => ?_
      obtain ⟨h2, h3⟩ := subset_of_companionMatrix_ne_zero hu
      have hu1 : f u.1 = .bot := (le_bot_iff' _).1 (hfm ▸ hf h2)
      have hu3 : .atom i ≤ f u.2.2 := hX ▸ hf h3
      rw [Pi.sub_apply, map_sub, sub_eq_zero]
      rcases (atom_le_iff _ _).1 hu3 with hu2 | hu2
      · rw [horth fun s hs hs' => ?_, horth fun s hs hs' => hG s hs' ?_]
        · refine eq_atom_of_le_atom (hu2 ▸ hf (subset_of_arrowMatrix_ne_zero hs).2) ?_
          obtain ⟨_, _, _, _, _, h, _⟩ := (mem_sourceSubspace.1 hc s hs').2.1
          exact h
        · have h4 := hf (subset_of_arrowMatrix_ne_zero hs).2
          rw [(exists_of_basisMap_ne_zero hf hs').2.1, hu2] at h4
          exact nomatch (top_le_iff' _).1 h4
      · rw [act_arrowMatrix_basisMap hf c hu1 hu2]
    rw [kernelTest_apply, sum_congr rfl fun X hX => h1 X ((mem_filter.1 hX).2.trans hfy) _]
    simp only [act_apply, map_sum, map_smul, smul_eq_mul]
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← sum_mul]
    by_cases hs : c s = 0
    · simp [hs]
    obtain ⟨hνs, ⟨j, hj, -, -, -, hbot, -⟩, -⟩ := mem_sourceSubspace.1 hc s hs
    rw [sum_pass_mul_pass_eq_zero hf hm hμ hy hfy hfx hνs (by simp [hj]) hbot, zero_mul]

/-! ### The conditions at one triple -/

omit [DecidableEq C] in
/-- The action of a matrix on a function with one nonzero value. -/
theorem act_single [DecidableEq (Triple C)] (M : TripleMatrix C) (s t : Triple C) (u : L) :
    act M (Pi.single s u) t = M s t • u := by
  rw [act_apply, sum_eq_single s (fun r _ hr => by simp [Pi.single_eq_of_ne hr])
    (fun h => (h (mem_univ s)).elim), Pi.single_eq_same]

/-- The condition for the second set `m` does not see the triples whose second set does not
contain `m`. -/
theorem kernelTest_single_of_not_subset {μ : C → ℕ} {m y : Finset C} {s : Triple C}
    (hs : ¬m ⊆ s.2.1) (h u : L) : kernelTest B f μ m y h (Pi.single s u) = 0 := by
  rw [kernelTest_apply]
  refine sum_eq_zero fun X _ => ?_
  rw [act_single, pass_one_zero_mul_pass_two_zero_apply, ite_eq_right fun h => hs h.2.1, zero_smul,
    map_zero]

/-- At a triple with the second set `m` whose first and third set have the values `⊥` and `⊤`, the
condition for `m` and a set `y` with a color sees the entry of the row of `y`. -/
theorem kernelTest_single (hf : Monotone f) {m y b : Finset C} {h : L} (hm : setProfile m ≤ ν)
    (hμ : IsPairProfile (ν - setProfile m))
    (hb : b ∈ pairReceivers f (faceLow (ν - setProfile m)) (faceHigh (ν - setProfile m)))
    (hy : y ∈ profileFace (ν - setProfile m)) (hh : h ∈ colorSpace F (f y)) (u : L) :
    kernelTest B f (ν - setProfile m) m y h
        (Pi.single (b, m, profileCompl (ν - setProfile m) b) u) =
      pairRow f (faceLow (ν - setProfile m)) (faceHigh (ν - setProfile m)) y b * B h u := by
  cases hfy : f y with
  | bot => simp_all [colorSpace]
  | top => simp_all [colorSpace]
  | atom i =>
    set μ := ν - setProfile m
    obtain ⟨hbI, hb1, hb2⟩ := mem_filter.1 hb
    rw [kernelTest_apply]
    simp only [act_single, map_smul, smul_eq_mul, ← sum_mul, hfy]
    congr 1
    -- the sets between `b` and `y` have the value `⊥` or the color of `y`, and their number is even
    have h2 : #{X ∈ {X ∈ Icc (faceLow μ) y | f X = .atom i} | b ⊆ X} +
        #{X ∈ Icc b y | f X = .bot} = #(Icc b y) := by
      rw [← card_filter_add_card_filter_not (s := Icc b y) (fun X => f X = .bot), add_comm]
      congr 2
      ext X
      simp only [mem_filter, mem_Icc]
      refine ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, by simp [h.1.2]⟩, fun h =>
        ⟨⟨⟨(mem_Icc.1 hbI).1.trans h.1.1, h.1.2⟩, eq_atom_of_le_atom (hfy ▸ hf h.1.2) h.2⟩, h.1.1⟩⟩
    rw [sum_congr rfl fun X hX => pass_mul_pass_profileCompl hm hμ hbI
      (Icc_subset_Icc_right (mem_Icc.1 hy).2 (mem_filter.1 hX).1), ← natCast_card_filter, pairRow,
      ite_eq_left hb]
    refine CharTwo.add_eq_zero.1 ?_
    rw [← Nat.cast_add, h2, natCast_card_Icc_finset]
    refine ite_eq_right fun h => ?_
    rw [h, hfy] at hb1
    exact nomatch hb1

/-! ### The rank of the conditions -/

/-- The triples of the profile `ν` whose second set has the value `⊥`, whose third set has the value
`⊤`, and whose first set does not have the value `⊤`. -/
def kernelTriples (f : Finset C → Mk k) (ν : C → ℕ) : Finset (Triple C) :=
  {s | multiplicity s = ν ∧ f s.1 ≠ .top ∧ f s.2.1 = .bot ∧ f s.2.2 = .top}

/-- The conditions for the second set `m`, as a subspace of the linear functionals on the functions
that vanish outside of `kernelTriples`. -/
def kernelTestSpace (B : LinearMap.BilinForm (ZMod 2) L) (F : Fin k → Submodule (ZMod 2) L)
    (f : Finset C → Mk k) (ν : C → ℕ) (m : Finset C) :
    Submodule (ZMod 2) (Dual (ZMod 2) (supportSubmodule (L := L) (kernelTriples f ν))) :=
  ⨆ y ∈ {y ∈ profileFace (ν - setProfile m) | f (profileCompl (ν - setProfile m) y) = .bot},
    (colorSpace F (f y)).map ((supportSubmodule (kernelTriples f ν)).subtype.dualMap ∘ₗ
      kernelTest B f (ν - setProfile m) m y)

/-- **The dimension of the space of solutions**: the functions that vanish outside of
`kernelTriples` and satisfy all conditions form a space of dimension at most `4 * d` times the
number of `kernelTriples`, minus the sum of `pairRank F f (ν - m)` over the sets `m ≤ ν` with the
value `⊥`. -/
theorem finrank_kernelTests_add_le [FiniteDimensional (ZMod 2) L] {d : ℕ}
    (hF : IsHalfSpaceSystem B F d) (hf : Monotone f) (ν : C → ℕ) :
    finrank (ZMod 2) (⨆ m ∈ ({m | (f m = .bot ∧ setProfile m ≤ ν) ∧
        IsPairProfile (ν - setProfile m)} : Finset (Finset C)),
          kernelTestSpace B F f ν m).dualCoannihilator +
      ∑ m with f m = .bot ∧ setProfile m ≤ ν, pairRank F f (ν - setProfile m) ≤
        4 * d * #(kernelTriples f ν) := by
  classical
  set A := supportSubmodule (L := L) (kernelTriples f ν) with hA
  set S : Finset (Finset C) :=
    {m | (f m = .bot ∧ setProfile m ≤ ν) ∧ IsPairProfile (ν - setProfile m)} with hS
  -- a functional, read at the triples with the second set `m` and the values `(⊥, ⊤)` of the other
  -- two sets
  let t (m b : Finset C) : Triple C := (b, m, profileCompl (ν - setProfile m) b)
  let R (m : Finset C) : Finset (Finset C) :=
    pairReceivers f (faceLow (ν - setProfile m)) (faceHigh (ν - setProfile m))
  let P (m : Finset C) : Dual (ZMod 2) A →ₗ[ZMod 2] Finset C → Dual (ZMod 2) L :=
    LinearMap.pi fun b => if hs : t m b ∈ kernelTriples f ν ∧ b ∈ R m then
      (LinearMap.codRestrict A (LinearMap.single (ZMod 2) (fun _ : Triple C => L) (t m b))
        fun u s hs' => Pi.single_eq_of_ne (fun h : s = t m b => hs' (h ▸ hs.1)) _).dualMap else 0
  have hP : ∀ m b u (φ : Dual (ZMod 2) (Triple C → L)), P m (A.subtype.dualMap φ) b u =
      if t m b ∈ kernelTriples f ν ∧ b ∈ R m then φ (Pi.single (t m b) u) else 0 := by
    intro m b u φ
    simp only [P, LinearMap.pi_apply]
    split_ifs <;> rfl
  -- the conditions for `m`, read there, are the products of the rows with the vectors
  have hdiag : ∀ m ∈ S, finrank (ZMod 2) ((kernelTestSpace B F f ν m).map (P m)) =
      pairRank F f (ν - setProfile m) := by
    intro m hm
    obtain ⟨⟨hfm, hmν⟩, hμ⟩ := (mem_filter.1 hm).2
    have hinj : Function.Injective (LinearMap.compLeft B (Finset C)) := fun v w hvw =>
      funext fun b => sub_eq_zero.1 (hF.nondegenerate.1 _ fun u => by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact LinearMap.congr_fun (congrFun hvw b) u)
    have hrow : ∀ y ∈ profileFace (ν - setProfile m), ∀ h ∈ colorSpace F (f y),
        P m (A.subtype.dualMap (kernelTest B f (ν - setProfile m) m y h)) =
          LinearMap.compLeft B (Finset C)
            (pairGen f (faceLow (ν - setProfile m)) (faceHigh (ν - setProfile m)) y h) := by
      intro y hy h hh
      funext b
      refine LinearMap.ext fun u => ?_
      rw [hP, LinearMap.compLeft_apply, Function.comp_apply, pairGen_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      by_cases hb : b ∈ R m
      · obtain ⟨hbI, hb1, hb2⟩ := mem_filter.1 hb
        rw [ite_eq_left ⟨mem_filter.2 ⟨mem_univ _, multiplicity_profileCompl hmν hμ hbI,
          by simp [t, hb1], hfm, hb2⟩, hb⟩]
        exact kernelTest_single hf hmν hμ hb hy hh u
      · rw [ite_eq_right fun h => hb h.2, pairRow, ite_eq_right hb, zero_mul]
    have h : (kernelTestSpace B F f ν m).map (P m) = (pairSubspace F f
        (faceLow (ν - setProfile m)) (faceHigh (ν - setProfile m))).map
          (LinearMap.compLeft B (Finset C)) := by
      simp only [pairSubspace, kernelTestSpace, Submodule.map_iSup, ← Submodule.map_comp]
      refine biSup_congr fun y hy => Submodule.ext fun φ => ?_
      exact exists_congr fun h => and_congr_right fun hh =>
        Eq.congr_left (hrow y (mem_filter.1 hy).1 h hh)
    rw [h, pairRank, ite_eq_left hμ]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  -- the conditions for other sets `m` that are not smaller do not see these triples
  have htri := sum_finrank_map_le_finrank_biSup (kernelTestSpace B F f ν) P card S
    fun m₀ _ m _ hne hcard => iSup₂_le fun y _ => by
      rintro _ ⟨h, -, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun b => LinearMap.ext fun u => (hP m₀ b u _).trans ?_)
      rw [kernelTest_single_of_not_subset fun hsub => hne (eq_of_subset_of_card_le hsub hcard)]
      exact ite_self 0
  rw [sum_congr rfl hdiag] at htri
  have hsum : ∑ m with f m = .bot ∧ setProfile m ≤ ν, pairRank F f (ν - setProfile m) =
      ∑ m ∈ S, pairRank F f (ν - setProfile m) := by
    rw [hS, ← filter_filter (fun m => f m = .bot ∧ setProfile m ≤ ν)]
    refine (sum_filter_of_ne fun m _ h => ?_).symm
    by_contra hμ
    exact h (ite_eq_right hμ)
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (⨆ m ∈ S, kernelTestSpace B F f ν m)
  rw [finrank_supportSubmodule, hF.finrank_eq, mul_comm] at hdim
  omega

end PosetLaws.Mk
