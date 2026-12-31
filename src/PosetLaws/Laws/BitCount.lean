/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import BernoulliCube.LatticeLaw
public import PosetLaws.Laws.PushForward
public import PosetLaws.Laws.Product

/-!
# Image laws with a given number of bits

Let `F_m(P)` be the set of the laws of increasing maps of `m` independent bits into the poset `P`
(`finiteImageLawsDim P m`).

* `F_m(P) ⊆ F_n(P)` for `m ≤ n` (`finiteImageLawsDim_mono`), and every `F_m(P)` is compact if `P` is
  finite (`isCompact_finiteImageLawsDim`).
* One more bit mixes the laws of two increasing maps `f ≤ g` of the same bits
  (`mixture_mem_finiteImageLawsDim`). So one more bit replaces a value `v` by a lower or by a higher
  value `g v` with a given probability (`mixture_pushMass_mem_finiteImageLawsDim_of_le`,
  `mixture_pushMass_mem_finiteImageLawsDim_of_ge`).
* Bits with a bias `0` or `1` can be forgotten (`exists_monotone_random_bits`).
* Dependent bits with the lattice condition produce no new laws: if a law `μ` on `n` bits satisfies
  `μ(x) μ(y) ≤ μ(x ⊓ y) μ(x ⊔ y)` and `f` is increasing, then the law of `f` under `μ` comes from
  `2ⁿ - 1` independent bits (`pushMass_mem_finiteImageLawsDim_of_lattice`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

variable {P : Type*} [PartialOrder P] [MeasurableSpace P]

/-- A map may ignore some of its bits: `F_m(P) ⊆ F_n(P)` for `m ≤ n`. -/
theorem finiteImageLawsDim_mono (P : Type*) [PartialOrder P] [MeasurableSpace P] :
    Monotone (finiteImageLawsDim P) := fun m n hmn ν hν => by
  classical
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
  exact readingLaw_mem_finiteImageLawsDim hp hf (by simpa using hmn)

/-- The laws of increasing maps of `m` bits into a finite poset form a compact set. -/
theorem isCompact_finiteImageLawsDim (P : Type*) [PartialOrder P] [MeasurableSpace P] [Finite P]
    (m : ℕ) : IsCompact (finiteImageLawsDim P m) := by
  classical
  have h : finiteImageLawsDim P m = ⋃ f ∈ {f : (Fin m → Bool) → P | Monotone f},
      (fun p => readingLaw p f) '' {p : Fin m → ℝ | IsBias p} := by
    ext ν
    simp only [mem_finiteImageLawsDim_iff_readingLaw, Set.mem_iUnion₂, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, f, hp, hf, h⟩ => ⟨f, hf, p, hp, h.symm⟩,
      fun ⟨f, hf, p, hp, h⟩ => ⟨p, f, hp, hf, h.symm⟩⟩
  rw [h]
  exact (Set.toFinite _).isCompact_biUnion fun f _ =>
    isCompact_setOf_isBias.image (continuous_readingLaw f)

omit [MeasurableSpace P] in
/-- **Only the random bits matter**: a law of an increasing map of independent bits is the law of an
increasing map of those bits whose bias lies strictly between `0` and `1`. The other bits are
fixed at their sure values. -/
theorem exists_monotone_random_bits [DecidableEq P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → P} (hf : Monotone f) :
    ∃ g : ({i // 0 < p i ∧ p i < 1} → Bool) → P,
      Monotone g ∧ readingLaw (fun i : {i // 0 < p i ∧ p i < 1} => p i) g = readingLaw p f := by
  let ext : ({i // 0 < p i ∧ p i < 1} → Bool) → ι → Bool := fun y i =>
    if h : 0 < p i ∧ p i < 1 then y ⟨i, h⟩ else decide (p i = 1)
  have hext : Monotone ext := fun y z hyz i => by
    simp only [ext]
    split_ifs with h
    exacts [hyz ⟨i, h⟩, le_rfl]
  refine ⟨f ∘ ext, hf.comp hext, funext fun v => ?_⟩
  have h := bernExp_comp_embedding (Function.Embedding.subtype fun i => 0 < p i ∧ p i < 1) p
    fun y => if f (ext y) = v then 1 else 0
  refine h.symm.trans (sum_congr rfl fun x _ => ?_)
  rcases eq_or_ne (bernWeight p x) 0 with hx | hx
  · rw [hx, zero_mul, zero_mul]
  -- a word of positive weight has the sure values at the other bits
  have hxe : ext (fun a => x a) = x := funext fun i => by
    have hi := prod_ne_zero_iff.1 hx i (mem_univ i)
    simp only [ext]
    split_ifs with h
    · rfl
    · cases hxi : x i
      · rw [hxi] at hi
        have h1 : p i ≠ 1 := fun h1 => hi (by simp [h1])
        simp [h1]
      · rw [hxi] at hi
        have h1 : p i = 1 := by
          by_contra h1
          exact h ⟨(hp i).1.lt_of_ne' (by simpa using hi), (hp i).2.lt_of_ne h1⟩
        simp [h1]
  change bernWeight p x * (if f (ext fun a => x a) = v then 1 else 0) = _
  rw [hxe]

/-- **One more bit mixes**: if `f ≤ g` are two increasing maps of the same independent bits, then
the mixture of their laws with the weights `1 - q` and `q` costs one more bit, which chooses between
`f` and `g`. -/
theorem mixture_mem_finiteImageLawsDim [DecidableEq P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → P} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    (fun v => (1 - q) * readingLaw p f v + q * readingLaw p g v) ∈
      finiteImageLawsDim P (m + 1) := by
  let F : (ι ⊕ Unit → Bool) → P := fun z =>
    if z (Sum.inr ()) then g (z ∘ Sum.inl) else f (z ∘ Sum.inl)
  have hF : Monotone F := fun z w hzw => by
    have h1 : z ∘ Sum.inl ≤ w ∘ Sum.inl := fun i => hzw (Sum.inl i)
    have h2 := hzw (Sum.inr ())
    simp only [F]
    cases hz : z (Sum.inr ()) <;> cases hw : w (Sum.inr ())
    · exact hf h1
    · exact (hfg _).trans (hg h1)
    · exact absurd (hw.symm.trans (Bool.le_iff_imp.1 h2 hz)) Bool.false_ne_true
    · exact hg h1
  have hlaw : readingLaw (Sum.elim p fun _ : Unit => q) F =
      fun v => (1 - q) * readingLaw p f v + q * readingLaw p g v := by
    have h : ∀ (X : (ι → Bool) → P) (v : P),
        bernExp (Sum.elim p fun _ : Unit => q) (fun z => if X (z ∘ Sum.inl) = v then 1 else 0) =
          readingLaw p X v := fun X v =>
      bernExp_comp_inl p (fun _ : Unit => q) fun x => if X x = v then 1 else 0
    funext v
    have hs := bernExp_split (Sum.elim p fun _ : Unit => q) (fun z => if F z = v then 1 else 0)
      (Sum.inr ())
    simp only [F, Sum.elim_inr, Function.update_self, ite_true, Bool.false_eq_true,
      ite_false] at hs
    refine hs.trans ?_
    rw [add_comm, ← h, ← h]
    rfl
  rw [← hlaw]
  exact readingLaw_mem_finiteImageLawsDim (hp.sumElim fun _ => hq) hF (by
    simpa using Nat.succ_le_succ hm)

/-- One more bit replaces the value `v` by a lower value `g v`, with the probability `1 - q`. -/
theorem mixture_pushMass_mem_finiteImageLawsDim_of_le [Fintype P] [DecidableEq P]
    {κ : P → ℝ} {n : ℕ} (hκ : κ ∈ finiteImageLawsDim P n) {g : P → P}
    (hg : Monotone g) (hle : ∀ v, g v ≤ v) {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    (fun v => (1 - q) * pushMass g κ v + q * κ v) ∈ finiteImageLawsDim P (n + 1) := by
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hκ
  rw [pushMass_readingLaw]
  exact mixture_mem_finiteImageLawsDim hp (hg.comp hf) hf (fun x => hle _) hq
    (Fintype.card_fin n).le

/-- One more bit replaces the value `v` by a higher value `g v`, with the probability `q`. -/
theorem mixture_pushMass_mem_finiteImageLawsDim_of_ge [Fintype P] [DecidableEq P]
    {κ : P → ℝ} {n : ℕ} (hκ : κ ∈ finiteImageLawsDim P n) {g : P → P}
    (hg : Monotone g) (hle : ∀ v, v ≤ g v) {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    (fun v => (1 - q) * κ v + q * pushMass g κ v) ∈ finiteImageLawsDim P (n + 1) := by
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hκ
  rw [pushMass_readingLaw]
  exact mixture_mem_finiteImageLawsDim hp hf (hg.comp hf) (fun x => hle _) hq
    (Fintype.card_fin n).le

/-- **Dependent bits with the lattice condition produce no new laws.** If a law `μ` on `n` bits
satisfies `μ(x) μ(y) ≤ μ(x ⊓ y) μ(x ⊔ y)` and `f` is increasing, then the law of `f` under `μ` is
the law of an increasing map of `2ⁿ - 1` independent bits. -/
theorem pushMass_mem_finiteImageLawsDim_of_lattice [DecidableEq P] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : (ι → Bool) → ℝ} (hμ : μ ∈ simplex (ι → Bool))
    (hlat : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) {f : (ι → Bool) → P} (hf : Monotone f) :
    pushMass f μ ∈ finiteImageLawsDim P (2 ^ Fintype.card ι - 1) := by
  obtain ⟨N, hN, q, F, hq, hF, hlaw⟩ := exists_monotone_bernProb_eq_of_lattice hμ.1 hμ.2 hlat
  have h : μ = readingLaw q F := funext fun x => (hlaw x).symm.trans (bernExp_ite_one q _).symm
  rw [h, pushMass_readingLaw]
  exact readingLaw_mem_finiteImageLawsDim hq.isBias (hf.comp hF) (by simpa using hN)

end PosetLaws.Laws
