/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Product
public import PosetLaws.Undecidability.CubeLaws
public import PosetLaws.Tools.Order.MonotoneGlue
public import PosetLaws.Tools.Combinatorics.SumSquareCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Bertrand

/-!
# Displays over fair tags

Displays on `d ≥ 4` tag bits, and the gluing of finite image laws of a payload cube over fair
tags.

A tag pattern `b ∈ B_d` is *near* a center `c` (`NearCenter c b`) when it arises from `c` by at most
one deletion and at most one addition; the *display* of `c` is the set of these patterns. It
contains `c` and all its tag neighbours and is order-convex. A *display system* is a family of
centers whose displays are pairwise cross-incomparable and miss the top pattern
(`IsDisplaySystem`).

Statements in words:
* existence (`exists_isDisplaySystem_of_prime`): if `p` is an odd prime, `4 ≤ d ≤ p` and
  `p² L ≤ C(d, d/2)`, there is a display system of `L` centers. Label the tags by the residues
  `0, …, d - 1` modulo `p` and take `L` sets of size `d/2` of one class of the sum and the sum of
  squares modulo `p` (pigeonhole over `p²` classes); two of them differ in at least three elements,
  so their displays are cross-incomparable; the top pattern has `d/2 ≥ 2` additions. With a prime
  `d < p ≤ 2d` (Bertrand): a display system of `L` centers exists if `4 d² L ≤ C(d, d/2)`
  (`exists_isDisplaySystem`);
* gluing (`IsDisplaySystem.exists_glued_law`): given finite image laws `ν i` on `B_l`, one per
  center, there is a finite image law `μ` on `B_{d+l}` whose `d` tag bits are fair, whose payload
  on every pattern of the display of `i` has law `ν i`, and whose top mass is `2^(-d)`. The payload
  is the reading of display `i` on the display of `i`, the top payload above the displays and the
  bottom payload elsewhere; it is monotone by the monotone glue of cross-incomparable order-convex
  pieces (`monotone_crossGlue`).

Outline: GUIDE.md §6.8 (the case `d = 22`) and §11.3.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Displays

open Finset BernoulliCube PosetLaws.Laws

variable {d : ℕ}

/-! ### Displays of a center -/

/-- The tag pattern `b` arises from the center `c` by at most one deletion and at most one
addition: `b` lies in the display of `c`. -/
def NearCenter (c b : Cube d) : Prop :=
  #{i | b i = true ∧ c i = false} ≤ 1 ∧ #{i | c i = true ∧ b i = false} ≤ 1

/-- Being near a center is decidable. -/
instance (c b : Cube d) : Decidable (NearCenter c b) := by
  unfold NearCenter
  infer_instance

/-- A center lies in its own display. -/
theorem nearCenter_self (c : Cube d) : NearCenter c c := by
  simp [NearCenter]

/-- The tag neighbours of a center lie in its display. -/
theorem nearCenter_update (c : Cube d) (i : Fin d) :
    NearCenter c (Function.update c i (!c i)) := by
  have key : ∀ s : Finset (Fin d), (∀ j ∈ s, j = i) → #s ≤ 1 := fun s hs =>
    Finset.card_le_one.2 fun a ha b hb => (hs a ha).trans (hs b hb).symm
  refine ⟨key _ ?_, key _ ?_⟩ <;>
  · intro j hj
    by_contra hji
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
    simp only [Function.update_of_ne hji] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)

/-- Displays are order-convex. -/
theorem NearCenter.of_le_of_le {c b₁ b b₂ : Cube d} (h₁ : NearCenter c b₁) (h₂ : NearCenter c b₂)
    (hb₁ : b₁ ≤ b) (hb₂ : b ≤ b₂) : NearCenter c b := by
  have key₁ : ∀ x y : Bool, x ≤ y → x = true → y = true := by decide
  have key₂ : ∀ x y : Bool, x ≤ y → y = false → x = false := by decide
  constructor
  · refine le_trans (Finset.card_le_card ?_) h₂.1
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨key₁ _ _ (hb₂ i) hi.1, hi.2⟩
  · refine le_trans (Finset.card_le_card ?_) h₁.2
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, key₂ _ _ (hb₁ i) hi.2⟩

/-- Displays are order-convex, as sets. -/
theorem ordConnected_nearCenter (c : Cube d) : {b | NearCenter c b}.OrdConnected :=
  ⟨fun _ h₁ _ h₂ _ hb => NearCenter.of_le_of_le h₁ h₂ hb.1 hb.2⟩

/-! ### Display systems -/

/-- A display system: a family of centers whose displays are pairwise cross-incomparable (no
pattern of one display lies below a pattern of another) and miss the top pattern. -/
structure IsDisplaySystem {ι : Type*} (c : ι → Cube d) : Prop where
  /-- No pattern of one display lies below a pattern of another display. -/
  crossIncomparable : CrossIncomparable fun i => {b | NearCenter (c i) b}
  /-- The top pattern lies in no display. -/
  not_nearCenter_top : ∀ i, ¬NearCenter (c i) ⊤

/-- The centers of a display system are distinct. -/
theorem IsDisplaySystem.injective {ι : Type*} {c : ι → Cube d} (hc : IsDisplaySystem c) :
    Function.Injective c := fun i j hij => by
  by_contra hne
  exact hc.crossIncomparable hne (c i) (nearCenter_self _) (c j) (nearCenter_self _) hij.le

/-- Patterns near the patterns of two sets, the first below the second, force the sets to differ
in at most two elements of the first. -/
theorem card_sdiff_le_two_of_nearCenter {A A' : Finset (Fin d)} {b b' : Cube d}
    (hb : NearCenter (onesPoint A) b) (hb' : NearCenter (onesPoint A') b') (hle : b ≤ b') :
    #(A \ A') ≤ 2 := by
  have hsub : A \ A' ⊆ ({i | onesPoint A i = true ∧ b i = false} : Finset (Fin d)) ∪
      ({i | b' i = true ∧ onesPoint A' i = false} : Finset (Fin d)) := by
    intro i hi
    obtain ⟨hA, hA'⟩ := Finset.mem_sdiff.1 hi
    cases hbi : b i
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp [onesPoint, hA, hbi]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Bool.le_iff_imp.1 (hle i) hbi, by simp [onesPoint, hA']⟩)
  have := hb.2
  have := hb'.1
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- The top pattern is not near a set of size `d/2` when `d ≥ 4`. -/
theorem not_nearCenter_top_of_card {A : Finset (Fin d)} (h4 : 4 ≤ d) (hA : #A = d / 2) :
    ¬NearCenter (onesPoint A) ⊤ := by
  intro h
  have hset : ({i | (⊤ : Cube d) i = true ∧ onesPoint A i = false} : Finset (Fin d)) = Aᶜ := by
    ext i
    simp [onesPoint]
  have h1 := h.1
  rw [hset, Finset.card_compl, hA, Fintype.card_fin] at h1
  omega

/-- Sets of size `d/2` with one code of sums and sums of squares of distinct residues modulo an
odd prime form a display system. -/
theorem isDisplaySystem_of_sumSqCode {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r : Fin d → ZMod p}
    (hr : Function.Injective r) (h4 : 4 ≤ d) {κ : ZMod p × ZMod p} {ι : Type*}
    {A : ι → Finset (Fin d)} (hA : Function.Injective A) (hcard : ∀ i, #(A i) = d / 2)
    (hcode : ∀ i, sumSqCode r (A i) = κ) : IsDisplaySystem fun i => onesPoint (A i) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨fun i j hij a ha b hb hab => hij (hA ?_),
    fun i => not_nearCenter_top_of_card h4 (hcard i)⟩
  exact Finset.eq_of_sumSqCode_eq h2 hr ((hcard i).trans (hcard j).symm)
    ((hcode i).trans (hcode j).symm) (card_sdiff_le_two_of_nearCenter ha hb hab)

/-- **Existence of display systems, for a given prime.** If `p` is an odd prime, `4 ≤ d ≤ p` and
`p² |ι| ≤ C(d, d/2)`, there is a display system indexed by `ι`: label the tags by the residues
`0, …, d - 1` modulo `p` and take sets of size `d/2` of one class of the sum and the sum of squares
(pigeonhole). -/
theorem exists_isDisplaySystem_of_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h4 : 4 ≤ d)
    (hdp : d ≤ p) {ι : Type*} [Fintype ι] (hL : p ^ 2 * Fintype.card ι ≤ d.choose (d / 2)) :
    ∃ c : ι → Cube d, IsDisplaySystem c := by
  let r : Fin d → ZMod p := fun i => ((i : ℕ) : ZMod p)
  have hr : Function.Injective r := fun i j h => Fin.ext <| by
    simpa only [r, ZMod.val_natCast_of_lt (i.isLt.trans_le hdp),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hdp)] using congrArg ZMod.val h
  obtain ⟨κ, hκ⟩ := Finset.exists_le_card_sumSqCode r (s := d / 2) (M := Fintype.card ι)
    (by rwa [ZMod.card, Fintype.card_fin])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι)
    (β := {A // A ∈ ({A ∈ Finset.powersetCard (d / 2) Finset.univ | sumSqCode r A = κ} :
      Finset (Finset (Fin d)))}) (by rwa [Fintype.card_coe])
  have he : ∀ i, (e i).val ∈ Finset.powersetCard (d / 2) Finset.univ ∧
      sumSqCode r (e i).val = κ := fun i => Finset.mem_filter.1 (e i).property
  exact ⟨_, isDisplaySystem_of_sumSqCode hp2 hr h4 (fun i j h => e.injective (Subtype.ext h))
    (fun i => (Finset.mem_powersetCard.1 (he i).1).2) fun i => (he i).2⟩

/-- **Existence of display systems.** For `d ≥ 4` and `4 d² |ι| ≤ C(d, d/2)` there is a display
system indexed by `ι`: take a prime `d < p ≤ 2d` (Bertrand) in
`exists_isDisplaySystem_of_prime`. -/
theorem exists_isDisplaySystem (h4 : 4 ≤ d) {ι : Type*} [Fintype ι]
    (hL : 4 * d ^ 2 * Fintype.card ι ≤ d.choose (d / 2)) :
    ∃ c : ι → Cube d, IsDisplaySystem c := by
  obtain ⟨p, hp, hdp, hp2d⟩ := Nat.exists_prime_lt_and_le_two_mul d (by omega)
  have := Fact.mk hp
  refine exists_isDisplaySystem_of_prime (by omega) h4 hdp.le (le_trans ?_ hL)
  calc p ^ 2 * Fintype.card ι ≤ (2 * d) ^ 2 * Fintype.card ι := by gcongr
    _ = 4 * d ^ 2 * Fintype.card ι := by ring

/-! ### Gluing over fair tags -/

section Glue

variable {ι : Type*} {l : ℕ} {N : ι → ℕ} (c : ι → Cube d)
  (g : (i : ι) → (Fin (N i) → Bool) → Cube l)

/-- The payload of the glued reading at the tag pattern `b`, reading the private inputs `ω`: the
reading `g i` of the block of `i` on the display of `i`, the top above the displays, the bottom
elsewhere. -/
noncomputable def gluePayload (b : Cube d) (ω : (Σ i, Fin (N i)) → Bool) : Cube l :=
  crossGlue (fun i => {b | NearCenter (c i) b} ×ˢ (Set.univ : Set ((Σ i, Fin (N i)) → Bool)))
    (fun i bω => g i fun j => bω.2 ⟨i, j⟩) (b, ω)

/-- The glued reading of `d` tag bits and the private blocks: the tags followed by the payload. -/
noncomputable def glueMap (x : Fin d ⊕ (Σ i, Fin (N i)) → Bool) : Cube (d + l) :=
  Fin.append (fun i => x (Sum.inl i)) (gluePayload c g (fun i => x (Sum.inl i)) fun j =>
    x (Sum.inr j))

/-- On the display of `i` the payload is the reading of `i`. -/
theorem gluePayload_of_nearCenter (hc : IsDisplaySystem c) {i : ι} {b : Cube d}
    (hb : NearCenter (c i) b) (ω : (Σ i, Fin (N i)) → Bool) :
    gluePayload c g b ω = g i fun j => ω ⟨i, j⟩ :=
  crossGlue_of_mem _ hc.crossIncomparable.prod_univ (a := (b, ω)) (i := i) ⟨hb, Set.mem_univ _⟩

/-- At the top pattern the payload is the top. -/
theorem gluePayload_top [Nonempty ι] (hc : IsDisplaySystem c) (ω : (Σ i, Fin (N i)) → Bool) :
    gluePayload c g ⊤ ω = ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold gluePayload
  refine crossGlue_of_le _ (a := (⊤, ω)) (fun j h => hc.not_nearCenter_top j h.1)
    (i := i) (b := (c i, ω)) ⟨nearCenter_self (c i), Set.mem_univ _⟩ ?_
  exact Prod.mk_le_mk.mpr ⟨le_top, le_rfl⟩

/-- The glued reading is monotone. -/
theorem monotone_glueMap (hc : IsDisplaySystem c) (hg : ∀ i, Monotone (g i)) :
    Monotone (glueMap c g) := by
  intro x x' hx
  have hpay := monotone_crossGlue (f := fun i (p : Cube d × ((Σ i, Fin (N i)) → Bool)) =>
      g i fun j => p.2 ⟨i, j⟩) hc.crossIncomparable.prod_univ
    (fun i => ⟨fun a ha b hb y hy => Set.mem_prod.mpr
      ⟨(ordConnected_nearCenter (c i)).out ha.1 hb.1
        ⟨(Prod.le_def.mp hy.1).1, (Prod.le_def.mp hy.2).1⟩, Set.mem_univ _⟩⟩)
    (fun i p _ q _ hpq => hg i fun j => hpq.2 ⟨i, j⟩)
  have hle : ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) ≤
      ((fun i => x' (Sum.inl i)), fun j => x' (Sum.inr j)) :=
    ⟨fun i => hx (Sum.inl i), fun j => hx (Sum.inr j)⟩
  have hB : gluePayload c g (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) ≤
      gluePayload c g (fun i => x' (Sum.inl i)) (fun j => x' (Sum.inr j)) := hpay hle
  have hA : (fun i => x (Sum.inl i)) ≤ (fun i => x' (Sum.inl i)) := fun i => hx (Sum.inl i)
  exact Cube.append_le_append_iff.2 ⟨hA, hB⟩

variable [Fintype ι] [DecidableEq ι]

/-- The mass of `Fin.append b y` under the glued law with fair tags: `2^(-d)` times the law of the
payload at `b`. -/
theorem readingLaw_glueMap (q : (Σ i, Fin (N i)) → ℝ) (b : Cube d) (y : Cube l) :
    readingLaw (Sum.elim (fun _ => (1 / 2 : ℝ)) q) (glueMap c g) (Fin.append b y) =
      (1 / 2) ^ d * bernExp q (fun ω => if gluePayload c g b ω = y then 1 else 0) := by
  have hsplit : ∀ {x b : Cube d} {w y : Cube l}, Fin.append x w = Fin.append b y →
      x = b ∧ w = y := by
    intro x b w y h
    constructor
    · funext i
      simpa using congrFun h (Fin.castAdd l i)
    · funext j
      simpa using congrFun h (Fin.natAdd d j)
  have hiff : ∀ x z, glueMap c g (Sum.elim x z) = Fin.append b y ↔
      x = b ∧ gluePayload c g x z = y := by
    intro x z
    change Fin.append x (gluePayload c g x z) = Fin.append b y ↔ _
    exact ⟨fun h => hsplit h, fun ⟨hx, hz⟩ => by rw [hz, hx]⟩
  have hG : ∀ x, bernExp q (fun z => if glueMap c g (Sum.elim x z) = Fin.append b y then (1 : ℝ)
      else 0) = bernExp q (fun ω => if gluePayload c g b ω = y then 1 else 0) *
        if x = b then 1 else 0 := by
    intro x
    simp only [hiff]
    split_ifs with hx <;> simp [hx, bernExp_const]
  rw [readingLaw, bernExp_sumElim]
  simp only [hG]
  rw [bernExp_const_mul, bernExp_ite_eq, bernWeight_half, Fintype.card_fin, mul_comm]

end Glue

/-- **Gluing display laws over fair tags.** Given finite image laws `ν i` on `B_l`, one for each
center of a display system, there is a finite image law `μ` on `B_{d+l}` with fair tags, whose
payload on every pattern of the display of `i` has the law `ν i`, and with top mass `2^(-d)`. -/
theorem IsDisplaySystem.exists_glued_law {ι : Type*} [Finite ι] [Nonempty ι]
    {c : ι → Cube d} (hc : IsDisplaySystem c) {l : ℕ} {ν : ι → Cube l → ℝ}
    (hν : ∀ i, ν i ∈ finiteImageLaws (Cube l)) :
    ∃ μ ∈ finiteImageLaws (Cube (d + l)),
      (∀ b, ∑ y, μ (Fin.append b y) = (2 ^ d)⁻¹) ∧
      (∀ i b, NearCenter (c i) b → ∀ y, μ (Fin.append b y) = (2 ^ d)⁻¹ * ν i y) ∧
      μ ⊤ = (2 ^ d)⁻¹ := by
  classical
  have := Fintype.ofFinite ι
  choose N p f hp hf hνf using fun i => exists_fullSupport_reading (hν i)
  have hbias : IsBias (Sum.elim (fun _ : Fin d => (1 / 2 : ℝ))
      fun c : Σ i, Fin (N i) => p c.1 c.2) := by
    intro i
    rcases i with j | c
    · simp only [Sum.elim_inl]
      norm_num
    · simp only [Sum.elim_inr]
      exact (hp c.1).isBias c.2
  refine ⟨readingLaw (Sum.elim (fun _ : Fin d => (1 / 2 : ℝ))
      fun c : Σ i, Fin (N i) => p c.1 c.2) (glueMap c f),
    readingLaw_mem_finiteImageLaws hbias (monotone_glueMap c f hc hf), ?_, ?_, ?_⟩
  · intro b
    simp only [readingLaw_glueMap]
    rw [← mul_sum, ← bernExp_finset_sum]
    simp only [sum_ite_eq, mem_univ, ite_true, bernExp_const, mul_one]
    rw [one_div, inv_pow]
  · intro i b hb y
    rw [readingLaw_glueMap, hνf i]
    simp only [gluePayload_of_nearCenter c f hc hb]
    have key : bernExp (fun c : Σ i, Fin (N i) => p c.1 c.2)
        (fun ω => if f i (fun j => ω ⟨i, j⟩) = y then 1 else 0) = readingLaw (p i) (f i) y :=
      bernExp_comp_embedding ⟨Sigma.mk i, sigma_mk_injective⟩
        (fun c : Σ i, Fin (N i) => p c.1 c.2) (fun z => if f i z = y then 1 else 0)
    rw [key, one_div, inv_pow]
  · have htop : (⊤ : Cube (d + l)) = Fin.append (⊤ : Cube d) (⊤ : Cube l) := by
      funext i
      induction i using Fin.addCases with
      | left j => simp
      | right j => simp
    rw [htop, readingLaw_glueMap]
    simp [gluePayload_top c f hc, bernExp_const, one_div, inv_pow]

end PosetLaws.Undecidability.Displays
