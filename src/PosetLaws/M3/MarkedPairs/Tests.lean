/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.M3.MarkedPairs.Marks
public import PosetLaws.Mk.Basic
public import PosetLaws.Mk.Passes

/-!
# Tests for the red and the green pairs

Let `f` be an increasing map from the subsets of a finite set to the star `M₃`, with the red and
the green pairs of `M3/MarkedPairs/Marks`. A *red source* is a triple `(X, Y, Z)` of sets in which
`Y` is any bottom set and the pair `(Z, X)` is red, a *green source* one in which `Z` is any top set
and the pair `(X, Y)` is green. The receivers are the triples with values `⊥` at the first place and
`⊤` at the third. A test writes a number modulo 2 on every receiver, and a triple reads the sum of
the numbers on the receivers to which arrows lead from it (`Mk.arrowRow`).

Statements in words:
* **red tests** (`exists_red_test`): every red source has a test from which it reads `1`, from which
  all strict triples read `0`, and from which another red source can read `1` only if its middle set
  is strictly larger;
* **green tests** (`exists_green_test`): every green source has a test from which it reads `1`, and
  all other green sources, all red sources and all strict triples read `0`.

The tests here are for the triples of all profiles together. An arrow does not change the profile,
so on every profile their restrictions are tests with the same readings.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset Matrix PosetLaws.Mk PosetLaws.Tools

variable {C : Type*} [DecidableEq C] {f : Finset C → Mk 3} {κ : Type*} [LinearOrder κ]
  {key : Finset C × Finset C → κ}

/-! ### The three families of sources -/

/-- Strict triples: in the row `⊤, 0, 1, 2, ⊥` the value of the third set comes first, that of the
first set next and that of the second set last. -/
abbrev IsStrictTriple (f : Finset C → Mk 3) (s : Finset C × Finset C × Finset C) : Prop :=
  rowIndex (f s.2.2) < rowIndex (f s.1) ∧ rowIndex (f s.1) < rowIndex (f s.2.1)

/-- Red sources: the second set is any bottom set, and the third and the first set form a red
pair. -/
abbrev IsRedSource (key : Finset C × Finset C → κ) (f : Finset C → Mk 3)
    (s : Finset C × Finset C × Finset C) : Prop :=
  f s.2.1 = .bot ∧ IsRed key f (s.2.2, s.1)

/-- Green sources: the third set is any top set, and the first and the second set form a green
pair. -/
abbrev IsGreenSource (key : Finset C × Finset C → κ) (f : Finset C → Mk 3)
    (s : Finset C × Finset C × Finset C) : Prop :=
  f s.2.2 = .top ∧ IsGreen key f (s.1, s.2.1)

variable [Fintype C]

omit [DecidableEq C] in
/-- A nonzero value after a move comes from a nonzero value at the end of a route. -/
theorem exists_ne_zero_of_mulVec_ne_zero {M : TripleMatrix C}
    {φ : Finset C × Finset C × Finset C → ZMod 2} {s : Finset C × Finset C × Finset C}
    (h : (M *ᵥ φ) s ≠ 0) : ∃ t, M s t ≠ 0 ∧ φ t ≠ 0 := by
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero (f := fun t => M s t * φ t) h
  exact ⟨t, mul_ne_zero_iff.1 ht⟩

/-! ### Red tests -/

/-- The triples `(X', c, Z')` for which `X'` has color `2` and the pair `(Z', X')` lies above `v` on
its face. -/
def redWeight (f : Finset C → Mk 3) (v : Finset C × Finset C) (c : Finset C)
    (s : Finset C × Finset C × Finset C) : ZMod 2 :=
  if s.2.1 = c ∧ face (s.2.2, s.1) = face v ∧ s.1 ⊆ v.2 ∧ f s.1 = .atom 2 then 1 else 0

/-- **No route is missing**: if the third set of `s` is neither a bottom set nor of color `2`, then
all routes from `s` to the triples of `redWeight` lead through receivers. -/
theorem arrowRow_dotProduct_companionMatrix (hf : Monotone f) {c : Finset C} (hc : f c = .bot)
    (v : Finset C × Finset C) {s : Finset C × Finset C × Finset C} (hs : f s.2.2 ≠ .bot)
    (hs' : f s.2.2 ≠ .atom 2) :
    arrowRow f s ⬝ᵥ (companionMatrix *ᵥ redWeight f v c) =
      ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v c) s := by
  rw [← arrowMatrix_mul_companionMatrix, ← mulVec_mulVec]
  refine sum_congr rfl fun t _ => ?_
  rw [arrowRow]
  split_ifs with ht
  · rfl
  · rw [zero_mul, eq_comm]
    by_contra hne
    obtain ⟨hA, hCw⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨s', hC, hw⟩ := exists_ne_zero_of_mulVec_ne_zero hCw
    obtain ⟨h1, -, -, h2⟩ := (ite_ne_right_iff.1 hw).1
    obtain ⟨hb, ht'⟩ := subset_of_companionMatrix_ne_zero hC
    exact ht ⟨(le_bot_iff' _).1 ((hf (h1 ▸ hb)).trans hc.le), eq_top_of_le_of_atom_le (i := 2)
      (hf (subset_of_arrowMatrix_ne_zero hA).2) (h2.ge.trans (hf ht')) hs hs'⟩

omit [Fintype C] in
/-- The pairs `u = (Z', X')` of the face of `v` for which `(X', c, Z')` arises from `s` by passes
into the first set: the elements of `Y \ c` have to pass, and then any elements of the third set
may. -/
theorem multiplicity_pair_iff (c : Finset C) (s : Finset C × Finset C × Finset C)
    {u v : Finset C × Finset C} (hu : face u = face v) :
    ((∀ x, PosetLaws.Mk.multiplicity (u.2, c, u.1) x = PosetLaws.Mk.multiplicity s x) ∧ c ⊆ s.2.1 ∧
      u.1 ⊆ s.2.2) ↔
      (c ⊆ s.2.1 ∧ Disjoint s.1 (s.2.1 \ c) ∧ face (s.2.2, s.1 ∪ s.2.1 \ c) = face v) ∧
        s.1 ∪ s.2.1 \ c ⊆ u.2 := by
  rw [← hu]
  simp only [face, Prod.mk.injEq, Finset.ext_iff, disjoint_left, subset_iff, mem_inter, mem_union,
    mem_sdiff, PosetLaws.Mk.multiplicity, ← forall_and]
  refine forall_congr' fun x => ?_
  by_cases hX : x ∈ s.1 <;> by_cases hY : x ∈ s.2.1 <;> by_cases hZ : x ∈ s.2.2 <;>
    by_cases hc : x ∈ c <;> by_cases h1 : x ∈ u.1 <;> by_cases h2 : x ∈ u.2 <;>
    simp [hX, hY, hZ, hc, h1, h2]

/-- **What is read**: first the elements of `Y \ c` pass from the second set to the first one, if
this is possible; then the passes from the third set to the first one lead to all pairs below. -/
theorem pass_mulVec_redWeight (v : Finset C × Finset C) (c : Finset C)
    (s : Finset C × Finset C × Finset C) :
    ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v c) s =
      if c ⊆ s.2.1 ∧ Disjoint s.1 (s.2.1 \ c) ∧ face (s.2.2, s.1 ∪ s.2.1 \ c) = face v then
        (#{x ∈ Icc (s.1 ∪ s.2.1 \ c) v.2 | f x = .atom 2} : ZMod 2) else 0 := by
  -- the triples with the middle set `c` are pairs `u = (Z', X')`
  have h1 : ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v c) s =
      ∑ u : Finset C × Finset C, (pass 1 0 * pass 2 0 : TripleMatrix C) s (u.2, c, u.1) *
        redWeight f v c (u.2, c, u.1) := by
    refine (Fintype.sum_of_injective (fun u : Finset C × Finset C => (u.2, c, u.1)) ?_ _ _ ?_
      fun _ => rfl).symm
    · rintro ⟨u1, u2⟩ ⟨w1, w2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1
    · intro t ht
      refine mul_eq_zero_of_right _ (ite_eq_right fun h => ht ⟨(t.2.2, t.1), ?_⟩)
      exact Prod.ext rfl (Prod.ext h.1.symm rfl)
  -- the sum over the pairs of the face
  set P : Prop := c ⊆ s.2.1 ∧ Disjoint s.1 (s.2.1 \ c) ∧ face (s.2.2, s.1 ∪ s.2.1 \ c) = face v
    with hP
  calc _ = ∑ u with face u = face v, if (P ∧ s.1 ∪ s.2.1 \ c ⊆ u.2) ∧ u.2 ⊆ v.2 ∧
          f u.2 = .atom 2 then (1 : ZMod 2) else 0 := by
        rw [h1, sum_filter]
        refine sum_congr rfl fun u _ => ?_
        rw [pass_one_zero_mul_pass_two_zero_apply, redWeight, ite_zero_mul_ite_zero, mul_one]
        by_cases hu : face u = face v
        · rw [ite_eq_left hu]
          exact if_congr (by rw [multiplicity_pair_iff c s hu, ← hP]; simp [hu]) rfl rfl
        · rw [ite_eq_right hu, ite_eq_right fun h => hu h.2.2.1]
    _ = ∑ y ∈ Icc (face v).1 (face v).2, if (P ∧ s.1 ∪ s.2.1 \ c ⊆ y) ∧ y ⊆ v.2 ∧
          f y = .atom 2 then 1 else 0 :=
        sum_face_snd (face v) fun y => if (P ∧ s.1 ∪ s.2.1 \ c ⊆ y) ∧ y ⊆ v.2 ∧
          f y = .atom 2 then (1 : ZMod 2) else 0
    _ = _ := by
        by_cases h : P
        · rw [ite_eq_left h, sum_boole]
          congr 2
          ext y
          simp only [mem_filter, mem_Icc_iff_subset, h, true_and]
          have h1 : (face v).1 ⊆ s.1 ∪ s.2.1 \ c := by rw [← h.2.2]; exact inter_subset_right
          have h2 : v.2 ⊆ (face v).2 := subset_union_right
          exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩,
            fun h => ⟨⟨h1.trans h.1.1, h.1.2.trans h2⟩, h.1.1, h.1.2, h.2⟩⟩
        · simp only [h, false_and, ite_false, sum_const_zero]
          exact (ite_eq_right h).symm

/-- Strict triples read `0` from the test of `v` and `c`. -/
theorem pass_mulVec_redWeight_of_isStrictTriple (hf : Monotone f) {v : Finset C × Finset C}
    (hv : IsShort f v) (c : Finset C) {s : Finset C × Finset C × Finset C}
    (hs : IsStrictTriple f s) :
    ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v c) s = 0 := by
  rw [pass_mulVec_redWeight]
  refine ite_eq_right_iff.2 fun h => ?_
  obtain ⟨-, -, hface⟩ := h
  obtain ⟨i, hi⟩ := exists_eq_atom_of_rowIndex hs.1 hs.2
  -- all sets of the interval have color `2`
  rw [filter_true_of_mem fun x hx => ?_, natCast_card_Icc, ite_eq_right fun h => ?_]
  · have hZ : f s.2.2 = .bot := by
      rw [← hv.1, ← congrArg Prod.fst (eq_of_face_eq hface h)]
    have h1 := hs.1
    have h2 := hs.2
    rw [hZ, hi] at h1
    have := i.isLt
    simp only [rowIndex] at h1
    omega
  · obtain ⟨h1, h2⟩ := mem_Icc_iff_subset.1 hx
    have h1 := hf (subset_union_left.trans h1)
    rw [hi] at h1
    refine ((le_atom_iff _ _).1 (hv.2 ▸ hf h2)).resolve_left fun h => ?_
    rw [h, le_bot_iff'] at h1
    cases h1

/-- A red source with the middle set `c` reads the entry `v` of the short column of its pair. -/
theorem pass_mulVec_redWeight_of_isTopBot (hf : Monotone f) {v : Finset C × Finset C}
    (hv : IsShort f v) {s : Finset C × Finset C × Finset C} (hs : IsTopBot f (s.2.2, s.1)) :
    ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v s.2.1) s =
      shortColumn f (s.2.2, s.1) v := by
  rw [pass_mulVec_redWeight, shortColumn, sees_eq_card_color hf hv.2 hs.2]
  simp only [sdiff_self, union_empty, subset_refl, disjoint_empty_right, true_and, bot_eq_empty]
  exact if_congr (eq_comm.trans (and_iff_left hv).symm) rfl rfl

/-- **Red tests**: every red source has a test from which it reads `1`, from which all strict
triples read `0`, and from which another red source can read `1` only if its middle set is strictly
larger. -/
theorem exists_red_test (hf : Monotone f) (hkey : Function.Injective key)
    {r : Finset C × Finset C × Finset C} (hr : IsRedSource key f r) :
    ∃ ψ : Finset C × Finset C × Finset C → ZMod 2, arrowRow f r ⬝ᵥ ψ = 1 ∧
      (∀ s, IsStrictTriple f s → arrowRow f s ⬝ᵥ ψ = 0) ∧
      ∀ s, IsRedSource key f s → s ≠ r → arrowRow f s ⬝ᵥ ψ ≠ 0 → r.2.1 ⊂ s.2.1 := by
  -- the short columns of all red pairs are independent
  have hli : LinearIndepOn (ZMod 2) (shortColumn f) {q | IsRed key f q} := by
    refine linearIndepOn_of_blocks (a := face) (b := face)
      (fun q v h => (ite_ne_right_iff.1 h).1.1.symm) fun q _ => ?_
    exact (linearIndepOn_shortColumn_isRed hkey (face q)).mono fun q' h => ⟨h.2, h.1⟩
  obtain ⟨w, hw, hw'⟩ := exists_dotProduct_eq_one hli (show (r.2.2, r.1) ∈ _ from hr.2)
  -- the reading of the sum of the tests with the coefficients `w`
  have hread : ∀ s : Finset C × Finset C × Finset C, f s.2.2 ≠ .bot → f s.2.2 ≠ .atom 2 →
      arrowRow f s ⬝ᵥ ∑ v with IsShort f v, w v • (companionMatrix *ᵥ redWeight f v r.2.1) =
        ∑ v with IsShort f v, w v *
          ((pass 1 0 * pass 2 0 : TripleMatrix C) *ᵥ redWeight f v r.2.1) s := fun s h h' => by
    rw [dotProduct_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [dotProduct_smul, arrowRow_dotProduct_companionMatrix hf hr.1 v h h', smul_eq_mul]
  -- a red source with the same middle set reads its short column
  have hred : ∀ s, IsRedSource key f s → s.2.1 = r.2.1 →
      arrowRow f s ⬝ᵥ ∑ v with IsShort f v, w v • (companionMatrix *ᵥ redWeight f v r.2.1) =
        shortColumn f (s.2.2, s.1) ⬝ᵥ w := fun s hs h => by
    have ht := hs.2.1.1
    rw [hread s (by simp [ht]) (by simp [ht]), dotProduct, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [← h, pass_mulVec_redWeight_of_isTopBot hf hv hs.2.1, mul_comm]
    · rw [shortColumn, ite_eq_right fun h => hv h.2, zero_mul]
  refine ⟨_, (hred r hr rfl).trans hw, fun s hs => ?_, fun s hs hne h => ?_⟩
  · have h1 := hs.1
    have h2 := hs.2
    obtain ⟨i, hi⟩ := exists_eq_atom_of_rowIndex hs.1 hs.2
    rw [hi] at h1 h2
    rw [hread s]
    · exact sum_eq_zero fun v hv => by
        rw [pass_mulVec_redWeight_of_isStrictTriple hf (mem_filter.1 hv).2 _ hs, mul_zero]
    · intro h
      rw [h] at h1
      simp only [rowIndex] at h1
      omega
    · intro h
      rw [h] at h1
      simp only [rowIndex, Fin.isValue, Fin.val_two] at h1
      omega
  · by_cases hmid : s.2.1 = r.2.1
    · refine absurd ((hred s hs hmid).trans (hw' _ hs.2 fun h' => hne ?_)) h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      exact Prod.ext h2 (Prod.ext hmid h1)
    · have ht := hs.2.1.1
      rw [hread s (by simp [ht]) (by simp [ht])] at h
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
      have hv := right_ne_zero_of_mul hv
      rw [pass_mulVec_redWeight] at hv
      exact (ite_ne_right_iff.1 hv).1.1.ssubset_of_ne fun h => hmid h.symm

/-! ### Green tests -/

/-- **Which readings we want**: for every green pair `q₀` there is a sum of columns `sees f · q`,
with the coefficient `1` for `q₀` and `0` for all other green pairs, that vanishes on the long
list. -/
theorem exists_green_relation {q₀ : Finset C × Finset C} (hq₀ : IsGreen key f q₀) :
    ∃ ε : Finset C × Finset C → ZMod 2, ε q₀ = 1 ∧
      (∀ q, ε q ≠ 0 → face q = face q₀ ∧ IsTopBot f q) ∧ (∀ q, IsGreen key f q → q ≠ q₀ → ε q = 0) ∧
      ∀ v, face v = face q₀ → IsShort f v ∨ IsColorPair f v → ∑ q, ε q * sees f v q = 0 := by
  classical
  have h := longColumn_mem_span key hq₀.1
  set N : Finset (Finset C × Finset C) :=
    {q | face q = face q₀ ∧ (IsRed key f q ∨ IsSpent key f q)}
  have hN : ∀ q, q ∈ N ↔ face q = face q₀ ∧ IsTopBot f q ∧ ¬IsGreen key f q := fun q => by
    simp [N, isRed_or_isSpent_iff]
  rw [show {q' | face q' = face q₀ ∧ (IsRed key f q' ∨ IsSpent key f q')} = (N : Set _) by
    ext q; simp [N], Submodule.mem_span_image_finset_iff_exists_fun'] at h
  obtain ⟨c, hc⟩ := h
  have h₀ : q₀ ∉ N := fun h => ((hN _).1 h).2.2 hq₀
  refine ⟨fun q => if q = q₀ then 1 else if q ∈ N then c q else 0, ite_eq_left rfl, fun q hq => ?_,
    fun q hq hne => ?_, fun v hv hv' => ?_⟩
  · by_cases h : q = q₀
    · exact ⟨h ▸ rfl, h ▸ hq₀.1⟩
    · have h' := (hN q).1 (ite_ne_right_iff.1 ((ite_eq_right h).symm.trans_ne hq)).1
      exact ⟨h'.1, h'.2.1⟩
  · exact (ite_eq_right hne).trans (ite_eq_right fun h => ((hN q).1 h).2.2 hq)
  · have hcol : ∀ q, face q = face q₀ → longColumn f q v = sees f v q := fun q hq =>
      ite_eq_left ⟨hv.trans hq.symm, hv'⟩
    have h1 := congrFun hc v
    rw [Finset.sum_apply, hcol q₀ rfl] at h1
    calc ∑ q, (if q = q₀ then 1 else if q ∈ N then c q else 0) * sees f v q
        = ∑ q, ((if q = q₀ then sees f v q else 0) + if q ∈ N then c q * sees f v q else 0) := by
          refine sum_congr rfl fun q _ => ?_
          by_cases h : q = q₀
          · simp [h, h₀]
          · by_cases h' : q ∈ N <;> simp [h, h']
      _ = sees f v q₀ + sees f v q₀ := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← sum_filter, ← h1]
          congr 1
          refine sum_congr (by simp) fun q hq => ?_
          rw [Pi.smul_apply, smul_eq_mul, hcol q ((hN q).1 (by simpa using hq)).1]
      _ = 0 := CharTwo.add_self_eq_zero _

/-- The readings that we want: on the triples with third set `t` whose first two sets lie on the
face of `q₀`, the sum of the columns `sees f · q` with the coefficients `ε`. -/
def greenWeight (f : Finset C → Mk 3) (ε : Finset C × Finset C → ZMod 2)
    (q₀ : Finset C × Finset C) (t : Finset C) (s : Finset C × Finset C × Finset C) : ZMod 2 :=
  if s.2.2 = t ∧ face (s.1, s.2.1) = face q₀ then ∑ q, ε q * sees f (s.1, s.2.1) q else 0

/-- The diagonal matrix that keeps the values at the triples whose third set is a top set. -/
def topCut (f : Finset C → Mk 3) : TripleMatrix C :=
  .diagonal fun s => if f s.2.2 = .top then 1 else 0

/-- **It is a test**: after a pass back from the second set to the first one the wanted readings
vanish at all triples whose first set is not a bottom set. -/
theorem pass_mulVec_greenWeight (hf : Monotone f) {ε : Finset C × Finset C → ZMod 2}
    {q₀ : Finset C × Finset C} (hε : ∀ q, ε q ≠ 0 → face q = face q₀ ∧ IsTopBot f q) (t : Finset C)
    {s : Finset C × Finset C × Finset C} (hs : f s.1 ≠ .bot) :
    (pass 0 1 *ᵥ greenWeight f ε q₀ t) s = 0 := by
  have h1 : (pass 0 1 *ᵥ greenWeight f ε q₀ t) s =
      ∑ u : Finset C × Finset C, pass 0 1 s (u.1, u.2, s.2.2) *
        greenWeight f ε q₀ t (u.1, u.2, s.2.2) := by
    refine (Fintype.sum_of_injective (fun u : Finset C × Finset C => (u.1, u.2, s.2.2)) ?_ _ _ ?_
      fun _ => rfl).symm
    · rintro ⟨u1, u2⟩ ⟨w1, w2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    · intro u hu
      refine mul_eq_zero_of_left ((pass_zero_one_apply _ _).trans (ite_eq_right fun h => ?_)) _
      exact hu ⟨(u.1, u.2.1), Prod.ext rfl (Prod.ext rfl h.2.2.2)⟩
  have h2 : ∀ u : Finset C × Finset C, pass 0 1 s (u.1, u.2, s.2.2) =
      if face u = face (s.1, s.2.1) ∧ s.2.1 ⊆ u.2 then 1 else 0 := fun u => by
    rw [pass_zero_one_apply]
    refine if_congr ?_ rfl rfl
    simp only [face, Prod.mk.injEq, and_true, and_assoc, eq_comm]
  have h3 : (pass 0 1 *ᵥ greenWeight f ε q₀ t) s =
      ∑ u with face u = face (s.1, s.2.1) ∧ s.2.1 ⊆ u.2,
        greenWeight f ε q₀ t (u.1, u.2, s.2.2) := by
    rw [h1, sum_filter]
    exact sum_congr rfl fun u _ => by rw [h2, ite_mul, one_mul, zero_mul]
  rw [h3]
  by_cases hst : s.2.2 = t ∧ face (s.1, s.2.1) = face q₀
  · calc _ = ∑ u with face u = face (s.1, s.2.1) ∧ s.2.1 ⊆ u.2, ∑ q, ε q * sees f u q :=
          sum_congr rfl fun u hu =>
            ite_eq_left ⟨hst.1, (mem_filter.1 hu).2.1.trans hst.2⟩
      _ = ∑ q, ε q * ∑ u with face u = face (s.1, s.2.1) ∧ s.2.1 ⊆ u.2, sees f u q := by
          rw [sum_comm]
          exact sum_congr rfl fun q _ => (mul_sum _ _ _).symm
      _ = 0 := sum_eq_zero fun q _ => by
          by_cases hq : ε q = 0
          · rw [hq, zero_mul]
          · rw [sum_sees_eq_zero hf (hst.2.trans (hε q hq).1.symm) hs, mul_zero]
  · exact sum_eq_zero fun u hu => ite_eq_right fun h =>
      hst ⟨h.1, (mem_filter.1 hu).2.1.symm.trans h.2⟩

/-- The cut and a pass from the first set to the second one may be exchanged. -/
theorem topCut_mul_pass (f : Finset C → Mk 3) :
    topCut f * pass 0 1 = pass 0 1 * topCut f := by
  ext s t
  rw [topCut, diagonal_mul, mul_diagonal, pass_zero_one_apply]
  split_ifs with h1 h2 h3 h3 <;> simp_all

/-- The test: undo the two passes of an arrow. -/
theorem arrowRow_dotProduct_green (hf : Monotone f) {ε : Finset C × Finset C → ZMod 2}
    {q₀ : Finset C × Finset C} (hε : ∀ q, ε q ≠ 0 → face q = face q₀ ∧ IsTopBot f q) (t : Finset C)
    (s : Finset C × Finset C × Finset C) :
    arrowRow f s ⬝ᵥ ((pass 1 2 * pass 0 1 : TripleMatrix C) *ᵥ greenWeight f ε q₀ t) =
      ((arrowMatrix * topCut f * (pass 1 2 * pass 0 1)) *ᵥ greenWeight f ε q₀ t) s := by
  rw [← mulVec_mulVec _ (arrowMatrix * topCut f)]
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [arrowRow, topCut, mul_diagonal]
  by_cases h2 : f u.2.2 = .top
  · by_cases h1 : f u.1 = .bot
    · simp only [h1, h2, and_self, ite_true, mul_one]
    · have h : ((pass 1 2 * pass 0 1 : TripleMatrix C) *ᵥ greenWeight f ε q₀ t) u = 0 := by
        rw [← mulVec_mulVec]
        by_contra hne
        obtain ⟨u', hu, hu'⟩ := exists_ne_zero_of_mulVec_ne_zero hne
        exact hu' (pass_mulVec_greenWeight hf hε t (fst_eq_of_pass_one_two_ne_zero hu ▸ h1))
      rw [h, mul_zero, mul_zero]
  · simp only [h2, and_false, ite_false, mul_zero, zero_mul]

/-- **A triple whose third set is a top set** reads the prescribed value. -/
theorem green_reading_of_top (hf : Monotone f) (χ : Finset C × Finset C × Finset C → ZMod 2)
    {s : Finset C × Finset C × Finset C} (hs : f s.2.2 = .top) :
    ((arrowMatrix * topCut f * (pass 1 2 * pass 0 1)) *ᵥ χ) s = χ s := by
  have h : arrowMatrix (C := C) * (pass 1 2 * pass 0 1) = 1 := by
    rw [arrowMatrix, mul_assoc, ← mul_assoc (pass 1 2), pass_mul_self (by decide), one_mul,
      pass_mul_self (by decide)]
  refine Eq.trans ?_ (congrFun ((mulVec_mulVec χ _ _).trans (h ▸ one_mulVec χ)) s)
  rw [← mulVec_mulVec χ (arrowMatrix * topCut f)]
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [topCut, mul_diagonal]
  by_cases hu : arrowMatrix s u = 0
  · rw [hu, zero_mul]
  · rw [ite_eq_left ((top_le_iff' _).1 (hs ▸ hf (subset_of_arrowMatrix_ne_zero hu).2)), mul_one]

/-- **Every other triple** can read only values at triples whose first two sets are smaller. -/
theorem exists_of_green_reading_ne_zero (χ : Finset C × Finset C × Finset C → ZMod 2)
    {s : Finset C × Finset C × Finset C}
    (hs : ((arrowMatrix * topCut f * (pass 1 2 * pass 0 1)) *ᵥ χ) s ≠ 0) :
    ∃ u, χ u ≠ 0 ∧ u.1 ⊆ s.1 ∧ u.2.1 ⊆ s.2.1 := by
  have h : arrowMatrix (C := C) * topCut f * (pass 1 2 * pass 0 1) =
      pass 0 2 * pass 1 2 * (topCut f * (pass 0 2 * pass 1 2)) := by
    rw [← pass_mul_pass_mul_pass, arrowMatrix]
    simp only [mul_assoc]
    rw [← mul_assoc (pass 0 1) (topCut f), ← topCut_mul_pass, mul_assoc (topCut f),
      ← mul_assoc (pass 0 1) (pass 0 1), pass_mul_self (by decide), one_mul]
  rw [h, ← mulVec_mulVec χ (pass 0 2 * pass 1 2)] at hs
  obtain ⟨t, ht, hs⟩ := exists_ne_zero_of_mulVec_ne_zero hs
  rw [← mulVec_mulVec χ (topCut f), topCut, mulVec_diagonal] at hs
  obtain ⟨u, hu, hs⟩ := exists_ne_zero_of_mulVec_ne_zero (right_ne_zero_of_mul hs)
  obtain ⟨h1, h2, -⟩ := subset_of_pass_mul_pass_ne_zero ht
  obtain ⟨h1', h2', -⟩ := subset_of_pass_mul_pass_ne_zero hu
  exact ⟨u, hs, h1'.trans h1, h2'.trans h2⟩

/-- **Green tests**: every green source has a test from which it reads `1`, and all other green
sources, all red sources and all strict triples read `0`. -/
theorem exists_green_test (hf : Monotone f) {r : Finset C × Finset C × Finset C}
    (hr : IsGreenSource key f r) :
    ∃ ψ : Finset C × Finset C × Finset C → ZMod 2, arrowRow f r ⬝ᵥ ψ = 1 ∧
      ∀ s, IsStrictTriple f s ∨ IsRedSource key f s ∨ IsGreenSource key f s → s ≠ r →
        arrowRow f s ⬝ᵥ ψ = 0 := by
  obtain ⟨ε, h1, hε, hgreen, hlong⟩ := exists_green_relation hr.2
  -- the wanted readings at a pair whose second set is a bottom set, and on the long list
  have hbot : ∀ s, f s.2.1 = .bot → greenWeight f ε (r.1, r.2.1) r.2.2 s =
      if s.2.2 = r.2.2 ∧ face (s.1, s.2.1) = face (r.1, r.2.1) then ε (s.1, s.2.1) else 0 := by
    intro s hs
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    rw [← Fintype.sum_ite_eq' (s.1, s.2.1) ε]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : ε q = 0
    · rw [hq, zero_mul, ite_self]
    · rw [sees_of_snd_eq_bot hf (h.2.trans (hε q hq).1.symm) hs, mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
  have hzero : ∀ s, f s.1 ≠ .top → (f s.2.1 = .bot ∨ IsShort f (s.1, s.2.1) ∨
      IsColorPair f (s.1, s.2.1)) → greenWeight f ε (r.1, r.2.1) r.2.2 s = 0 := by
    rintro s hs (h | h)
    · rw [hbot s h]
      refine ite_eq_right_iff.2 fun _ => ?_
      by_contra hne
      exact hs (hε _ hne).2.1
    · exact ite_eq_right_iff.2 fun h' => hlong _ h'.2 h
  refine ⟨_, (arrowRow_dotProduct_green hf hε r.2.2 r).trans ?_, fun s hs hne =>
    (arrowRow_dotProduct_green hf hε r.2.2 s).trans ?_⟩
  · rw [green_reading_of_top hf _ hr.1, hbot r hr.2.1.2, ite_eq_left ⟨rfl, rfl⟩, h1]
  · rcases hs with hs | hs | hs
    · by_cases ht : f s.2.2 = .top
      · rw [green_reading_of_top hf _ ht]
        have key : ∀ x y : Mk 3, 0 < rowIndex x → rowIndex x < rowIndex y → x ≠ .top ∧
            (y = .bot ∨ (x = .bot ∧ y = .atom 2) ∨ ∃ i j, i < j ∧ x = .atom i ∧ y = .atom j) := by
          decide
        have h := key _ _ (by simpa [ht, rowIndex] using hs.1) hs.2
        exact hzero s h.1 h.2
      · by_contra hread
        obtain ⟨u, hu, hu1, hu2⟩ := exists_of_green_reading_ne_zero _ hread
        have key : ∀ z x y a b : Mk 3, z ≠ .top → rowIndex z < rowIndex x →
            rowIndex x < rowIndex y → a ≤ x → b ≤ y → a ≠ .top ∧
            (b = .bot ∨ (a = .bot ∧ b = .atom 2) ∨ ∃ i j, i < j ∧ a = .atom i ∧ b = .atom j) := by
          decide +kernel
        have h := key _ _ _ _ _ ht hs.1 hs.2 (hf hu1) (hf hu2)
        exact hu (hzero u h.1 h.2)
    · rw [green_reading_of_top hf _ hs.2.1.1]
      exact hzero s (by simp [show f s.1 = .bot from hs.2.1.2]) (.inl hs.1)
    · rw [green_reading_of_top hf _ hs.1, hbot s hs.2.1.2]
      refine ite_eq_right_iff.2 fun h => hgreen _ hs.2 fun h' => hne ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      exact Prod.ext h1 (Prod.ext h2 h.1)

end PosetLaws.M3
