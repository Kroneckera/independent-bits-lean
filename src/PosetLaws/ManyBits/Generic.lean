/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Covariance
public import PosetLaws.ManyBits.Unbounded

/-!
# Generic laws that need many bits

The laws `nameLaw n p` need many bits, but they are special: many events are independent under them,
and many points have mass zero. This is not the reason why many bits are needed.

* `exists_generic_of_notMem_dim`: let `P` be a finite poset with a least and a greatest element. If
  some law of an increasing map of independent bits into `P` is not the law of an increasing map of
  `N` bits, then there is such a law for which every point of `P` has positive mass and any two
  up-sets other than `∅` and `P` have strictly positive covariance.
* `exists_generic_cube`: for every `m ≥ 12` and every `N` there is such a law on the cube with `m`
  coordinates.

The proof changes the map a little. Let `f` be an increasing map with the given law. Take new bits:
a bit `y q` for every point `q`, and a bit `z`. If `z` is on, the value is `f` when all `y q` are
off, and `⊤` otherwise. If `z` is off, the value is `⊥` when all `y q` are off, `q` when only `y q`
is on, and `⊤` otherwise (`perturb`). If `z` is on with probability near one and every `y q` with
probability near zero, then the law is near the law of `f`, and the laws of `N` bits form a closed
set.

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open BernoulliCube Filter Finset Function PosetLaws.Laws PosetLaws.Undecidability Topology

namespace PosetLaws.ManyBits

section Perturb

variable {P : Type*} [PartialOrder P] [BoundedOrder P] {ι : Type*}

open Classical in
/-- The point that the bits `y q` choose: `⊥` if all bits are off, `q` if only the bit of `q` is
on, and `⊤` otherwise. -/
noncomputable def choice (y : P → Bool) : P :=
  if y = ⊥ then ⊥ else if h : ∃ q, ∀ r, y r = true ↔ r = q then h.choose else ⊤

open Classical in
/-- The map `f` with new bits: the bit `none` and a bit `some q` for every point `q`. -/
noncomputable def perturb (f : (ι → Bool) → P) (x : ι ⊕ Option P → Bool) : P :=
  if x (.inr none) = true then
    if ∀ q, x (.inr (some q)) = false then f fun i => x (.inl i) else ⊤
  else choice fun q => x (.inr (some q))

/-- If all bits are off, then the least point is chosen. -/
theorem choice_bot : choice (⊥ : P → Bool) = ⊥ := ite_eq_left rfl

/-- If only the bit of `q` is on, then `q` is chosen. -/
theorem choice_eq {y : P → Bool} {q : P} (h : ∀ r, y r = true ↔ r = q) : choice y = q := by
  have h₀ : y ≠ ⊥ := fun h₀ => by simpa [h₀] using (h q).2 rfl
  have h₁ : ∃ q, ∀ r, y r = true ↔ r = q := ⟨q, h⟩
  rw [choice, ite_eq_right h₀, dite_eq_left h₁]
  exact ((h₁.choose_spec q).1 ((h q).2 rfl)).symm

/-- If at least two bits are on, then the greatest point is chosen. -/
theorem choice_eq_top {y : P → Bool} (h₀ : y ≠ ⊥) (h : ¬∃ q, ∀ r, y r = true ↔ r = q) :
    choice y = ⊤ := by
  rw [choice, ite_eq_right h₀, dite_eq_right h]

/-- The choice is increasing. -/
theorem monotone_choice : Monotone (choice (P := P)) := by
  intro y y' h
  have hle {r : P} (hr : y r = true) : y' r = true := Bool.eq_true_of_true_le (hr ▸ h r)
  by_cases hy : y = ⊥
  · rw [hy, choice_bot]
    exact bot_le
  obtain ⟨r, hr⟩ : ∃ r, y r = true := by
    by_contra! h
    exact hy (funext fun r => Bool.eq_false_iff.2 (h r))
  by_cases hs : ∃ q, ∀ r, y' r = true ↔ r = q
  · -- a nonzero word below a word with a single one is the same word
    obtain ⟨q, hq⟩ := hs
    obtain rfl := (hq r).1 (hle hr)
    exact ((choice_eq fun s => ⟨fun hs => (hq s).1 (hle hs), fun hs => hs ▸ hr⟩).trans
      (choice_eq hq).symm).le
  · have hy' : y' ≠ ⊥ := fun h' => by simpa [h'] using hle hr
    exact le_top.trans_eq (choice_eq_top hy' hs).symm

/-- The map with new bits is increasing. -/
theorem monotone_perturb {f : (ι → Bool) → P} (hf : Monotone f) : Monotone (perturb f) := by
  intro x x' h
  have hle {e : ι ⊕ Option P} (he : x' e = false) : x e = false :=
    Bool.eq_false_of_le_false (he ▸ h e)
  unfold perturb
  by_cases h' : ∀ q, x' (.inr (some q)) = false
  · have h₀ : (fun q => x (.inr (some q))) = ⊥ := funext fun q => hle (h' q)
    simp only [h', fun q => hle (h' q), implies_true, ite_true]
    split_ifs with hz hz' hz'
    · exact hf fun i => h _
    · exact absurd (hle (Bool.eq_false_iff.2 hz')) (by simp [hz])
    · exact (choice_bot (P := P)).trans_le bot_le
    · exact (choice_bot (P := P)).trans_le bot_le
  · simp only [h', ite_false]
    split_ifs with hz hz' hz' hz'
    all_goals first
      | exact le_top
      | exact monotone_choice fun q => h _
      | exact absurd (hle (Bool.eq_false_iff.2 hz')) (by simp [hz])

end Perturb

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P] [DecidableEq P]
  [MeasurableSpace P]

/-- **Generic laws.** If some law of an increasing map of independent bits into `P` is not the law
of an increasing map of `N` bits, then there is such a law for which every point has positive mass
and any two up-sets other than `∅` and `P` have strictly positive covariance. -/
theorem exists_generic_of_notMem_dim {N : ℕ} {ν₀ : P → ℝ} (h₀ : ν₀ ∈ finiteImageLaws P)
    (hN : ν₀ ∉ finiteImageLawsDim P N) :
    ∃ ν ∈ finiteImageLaws P, ν ∉ finiteImageLawsDim P N ∧ (∀ q, 0 < ν q) ∧
      ∀ A B : Finset P, IsUpperSet (A : Set P) → IsUpperSet (B : Set P) → A.Nonempty →
        A ≠ univ → B.Nonempty → B ≠ univ → 0 < setCov ν A B := by
  obtain ⟨k, q, f, hq, hf, rfl⟩ := exists_fullSupport_reading h₀
  have hg := monotone_perturb hf
  -- the biases of the new bits
  let b (ε : ℝ) : Fin k ⊕ Option P → ℝ := Sum.elim q fun o => o.elim (1 - ε) fun _ => ε
  have hb : Continuous b := continuous_pi fun e => by
    rcases e with i | _ | r
    exacts [continuous_const, continuous_const.sub continuous_id, continuous_id]
  have h0 : readingLaw (b 0) (perturb f) = readingLaw q f := by
    funext v
    have : (fun o : Option P => o.elim (1 - (0 : ℝ)) fun _ => 0) =
        fun o => if (o.isNone : Bool) then 1 else 0 := by
      funext o; cases o <;> simp
    rw [readingLaw, bernExp_sumElim, this]
    simp only [bernExp_ite_word]
    simp [readingLaw, perturb]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), readingLaw (b ε) (perturb f) ∉ finiteImageLawsDim P N :=
    ((continuous_readingLaw (perturb f)).comp hb).continuousAt.eventually_mem
      ((isCompact_finiteImageLawsDim P N).isClosed.isOpen_compl.mem_nhds (by
        simpa only [comp_apply, h0, Set.mem_compl_iff] using hN))
  obtain ⟨ε, hε, hε01⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).exists
  have hbε : FullSupport (b ε) := Sum.forall.2 ⟨hq, Option.forall.2
    ⟨⟨sub_pos.2 hε01.2, sub_lt_self 1 hε01.1⟩, fun _ => hε01⟩⟩
  refine ⟨_, readingLaw_mem_finiteImageLaws hbε.isBias hg, hε, fun r => ?_,
    fun A B hA hB hAn hAu hBn hBu => ?_⟩
  · refine (readingLaw_nonneg hbε.isBias _ r).lt_of_ne' fun h =>
      (readingLaw_eq_zero_iff hbε).1 h (Sum.elim ⊥ fun o => decide (o = some r)) ?_
    simpa [perturb] using choice_eq (y := fun s => decide (s = r)) (q := r) (by simp)
  · rw [setCov_readingLaw]
    have hup {A : Finset P} (hA : IsUpperSet (A : Set P)) : IsUpperSet (perturb f ⁻¹' A) :=
      hA.preimage hg
    refine (bernCov_nonneg hbε.isBias (hup hA).monotone_indicator_one
      (hup hB).monotone_indicator_one).lt_of_ne' fun h => ?_
    -- the bit of the greatest point decides both events when all other bits are off
    have hpiv {A : Finset P} (hA : IsUpperSet (A : Set P)) (hAn : A.Nonempty) (hAu : A ≠ univ) :
        IsPivotal (perturb f ⁻¹' A) (.inr (some ⊤)) ⊥ := by
      have hT : (⊤ : P) ∈ A := hAn.elim fun a ha => hA le_top ha
      have hB : (⊥ : P) ∉ A := fun hB => hAu (eq_univ_of_forall fun a => hA bot_le hB)
      have h₁ : perturb f (update ⊥ (.inr (some ⊤)) true) = ⊤ := by
        rw [perturb, ite_eq_right (by simp)]
        refine choice_eq fun r => ?_
        rcases eq_or_ne r ⊤ with rfl | hr <;> simp [*]
      have h₂ : perturb f (update ⊥ (.inr (some ⊤)) false) = ⊥ := by
        rw [show update (⊥ : Fin k ⊕ Option P → Bool) (.inr (some ⊤)) false = ⊥ from
          update_eq_self (Sum.inr (some ⊤)) ⊥, perturb, ite_eq_right (by simp)]
        exact choice_bot
      simp only [IsPivotal, Set.mem_preimage, h₁, h₂, mem_coe, hT, hB]
      decide
    exact ((bernCov_indicator_eq_zero_iff hbε (hup hA) (hup hB)).1 h (.inr (some ⊤))).elim
      (fun h => h _ (hpiv hA hAn hAu)) fun h => h _ (hpiv hB hBn hBu)

/-- **Generic laws that need many bits**: for `m ≥ 12` and every `N` there is a law of an increasing
map of independent bits into the cube with `m` coordinates that is not the law of an increasing map
of `N` independent bits, although every point has positive mass and any two up-sets other than `∅`
and the whole cube have strictly positive covariance. -/
theorem exists_generic_cube {m : ℕ} (hm : 12 ≤ m) (N : ℕ) :
    ∃ ν ∈ finiteImageLaws (Cube m), ν ∉ finiteImageLawsDim (Cube m) N ∧ (∀ q, 0 < ν q) ∧
      ∀ A B : Finset (Cube m), IsUpperSet (A : Set (Cube m)) → IsUpperSet (B : Set (Cube m)) →
        A.Nonempty → A ≠ univ → B.Nonempty → B ≠ univ → 0 < setCov ν A B := by
  obtain ⟨ν, hν, hν'⟩ := exists_mem_finiteImageLaws_notMem_dim N
  refine exists_generic_of_notMem_dim (pushMass_mem_finiteImageLaws Cube.monotone_pad hν)
    fun h => hν' ?_
  have h := pushMass_mem_finiteImageLawsDim (Cube.monotone_proj hm) h
  rwa [pushMass_pushMass, Cube.proj_comp_pad, pushMass_id] at h

end PosetLaws.ManyBits
