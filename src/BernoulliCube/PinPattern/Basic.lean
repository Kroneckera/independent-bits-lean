/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Coordinate
public import BernoulliCube.Pinned
public import BernoulliCube.Product

/-!
# Pin patterns and random restrictions

A *pin pattern* `π : ι → Option Bool` leaves the coordinates with `π e = none` free and fair and
pins the others to `true` (`some true`) or `false` (`some false`). Its law `pinBias π` is a product
law, and `lowerBias π u` is the same law with the free coordinates open with probability `u`.

A *random restriction* keeps some of the free coordinates and pins the others at random. All
restrictions use one randomness `r : ι ⊕ ι → Bool` of law `eraseBias τ`: the coordinate `e` is
*erased* (`r (.inl e)`) with probability `τ`, and has a fair value (`r (.inr e)`).

* **Resampling** (`bernExp_mul_bernExp_pinOff`): keep free a set `K r` of coordinates, chosen
  without reading their values, and pin the others to a word `w r` that has the fair values on
  `K r`. Given the pins, `w r` has the law of the pin pattern so obtained.
* **The lower word** (`lowerWord`): closing the erased coordinates in the fair word `fairWord` gives
  a word of the level `u = (1 - τ) / 2`, and the two words have the law of the monotone coupling
  `l ≤ l ⊔ y` of the levels `u` and `1/2` (`bernExp_lowerWord_fairWord`).

The restrictions that sort the erased coordinates into groups are in `PinPattern/Branches`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-! ### Pin patterns -/

/-- The bias of the pin pattern `π`: `1 / 2` on the free coordinates (`π e = none`), `1` on those
pinned open and `0` on those pinned closed. -/
noncomputable def pinBias (π : ι → Option Bool) (e : ι) : ℝ :=
  (π e).elim (1 / 2) fun b => if b then 1 else 0

/-- A free coordinate is fair. -/
@[simp]
theorem pinBias_of_eq_none {π : ι → Option Bool} {e : ι} (h : π e = none) :
    pinBias π e = 1 / 2 := by
  simp [pinBias, h]

/-- A coordinate pinned open has bias `1`. -/
@[simp]
theorem pinBias_of_eq_some_true {π : ι → Option Bool} {e : ι} (h : π e = some true) :
    pinBias π e = 1 := by
  simp [pinBias, h]

/-- A coordinate pinned closed has bias `0`. -/
@[simp]
theorem pinBias_of_eq_some_false {π : ι → Option Bool} {e : ι} (h : π e = some false) :
    pinBias π e = 0 := by
  simp [pinBias, h]

/-- The lower level `u` of a pin pattern: the free coordinates open with probability `u`, the pins
kept. -/
noncomputable def lowerBias (π : ι → Option Bool) (u : ℝ) (e : ι) : ℝ :=
  (π e).elim u fun b => if b then 1 else 0

/-- The level `1 / 2` of a pin pattern is its law. -/
theorem lowerBias_half (π : ι → Option Bool) : lowerBias π (1 / 2) = pinBias π :=
  rfl

/-- Without pins the lower level is the constant `u`. -/
@[simp]
theorem lowerBias_none (u : ℝ) : lowerBias (fun _ : ι => none) u = fun _ => u :=
  rfl

/-- Without pins the law is the fair one. -/
@[simp]
theorem pinBias_none : pinBias (fun _ : ι => none) = fun _ => 1 / 2 :=
  rfl

/-- The lower level is a vector of biases for `0 ≤ u ≤ 1`. -/
theorem isBias_lowerBias (π : ι → Option Bool) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsBias (lowerBias π u) := fun e => by
  rcases h : π e with _ | _ | _ <;> simp [lowerBias, h, hu0, hu1]

/-- The biases of a pin pattern lie in `[0, 1]`. -/
theorem isBias_pinBias (π : ι → Option Bool) : IsBias (pinBias π) :=
  isBias_lowerBias π (by norm_num) (by norm_num)

/-- `π'` refines `π`: it keeps every pin of `π`. -/
def Refines (π' π : ι → Option Bool) : Prop :=
  ∀ e b, π e = some b → π' e = some b

/-- Every pin pattern refines itself. -/
@[refl]
theorem Refines.refl (π : ι → Option Bool) : Refines π π := fun _ _ h => h

/-- Refinement is transitive. -/
theorem Refines.trans {π π' π'' : ι → Option Bool} (h₁ : Refines π'' π') (h₂ : Refines π' π) :
    Refines π'' π := fun e b h => h₁ e b (h₂ e b h)

section FreeCoords

variable [Fintype ι]

/-- The free coordinates of a pin pattern. -/
def freeCoords (π : ι → Option Bool) : Finset ι :=
  {e | π e = none}

/-- Membership in `freeCoords`. -/
@[simp]
theorem mem_freeCoords {π : ι → Option Bool} {e : ι} : e ∈ freeCoords π ↔ π e = none := by
  simp [freeCoords]

/-- Without pins every coordinate is free. -/
@[simp]
theorem freeCoords_none : freeCoords (fun _ : ι => none) = univ :=
  eq_univ_of_forall fun _ => mem_freeCoords.2 rfl

/-- A refinement has fewer free coordinates. -/
theorem Refines.freeCoords_subset {π π' : ι → Option Bool} (h : Refines π' π) :
    freeCoords π' ⊆ freeCoords π := fun e he => by
  rw [mem_freeCoords] at he ⊢
  cases hπ : π e with
  | none => rfl
  | some b => simp [h e b hπ] at he

/-- A sum over the free coordinates of a refinement, over the free coordinates of `π`. -/
theorem Refines.sum_freeCoords {π π' : ι → Option Bool} (h : Refines π' π) (g : ι → ℝ) :
    ∑ e ∈ freeCoords π', g e = ∑ e ∈ freeCoords π, if π' e = none then g e else 0 := by
  rw [← sum_filter]
  refine sum_congr (ext fun e => ?_) fun _ _ => rfl
  rw [mem_filter, mem_freeCoords (π := π')]
  exact ⟨fun he => ⟨h.freeCoords_subset (mem_freeCoords.2 he), he⟩, And.right⟩

end FreeCoords

/-- The word of the coordinates pinned open. -/
def openPins (π : ι → Option Bool) (e : ι) : Bool :=
  decide (π e = some true)

/-- The word of a pin pattern with the values of `z` on the free coordinates. -/
def fillPins (π : ι → Option Bool) (z : ι → Bool) (e : ι) : Bool :=
  (π e).getD (z e)

/-- The filled word has the values of `z` on the free coordinates. -/
@[simp]
theorem fillPins_of_eq_none {π : ι → Option Bool} {e : ι} (h : π e = none) (z : ι → Bool) :
    fillPins π z e = z e := by
  simp [fillPins, h]

/-- The filled word respects the pins. -/
@[simp]
theorem fillPins_of_eq_some {π : ι → Option Bool} {e : ι} {b : Bool} (h : π e = some b)
    (z : ι → Bool) : fillPins π z e = b := by
  simp [fillPins, h]

/-- The pin pattern that frees the coordinates of `K` and pins the others to the word `w`. -/
def pinOff [DecidableEq ι] (K : Finset ι) (w : ι → Bool) (e : ι) : Option Bool :=
  if e ∈ K then none else some (w e)

/-- The coordinates of `K` are free. -/
@[simp]
theorem pinOff_eq_none_iff [DecidableEq ι] {K : Finset ι} {w : ι → Bool} {e : ι} :
    pinOff K w e = none ↔ e ∈ K := by
  simp [pinOff]

/-- The free coordinates of `pinOff K w` are those of `K`. -/
@[simp]
theorem freeCoords_pinOff [Fintype ι] [DecidableEq ι] (K : Finset ι) (w : ι → Bool) :
    freeCoords (pinOff K w) = K := by
  ext e
  simp

variable [Fintype ι] [DecidableEq ι]

/-- A word of independent bits of probability `u` read through a pin pattern has the level `u`. -/
theorem bernExp_fillPins (π : ι → Option Bool) (u : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (fun _ => u) (fun z => f (fillPins π z)) = bernExp (lowerBias π u) f := by
  rw [bernExp_comp_of_dependsOn (D := fun e => {e}) (fun _ => u) (fillPins π)
    (fun _ _ h => Set.disjoint_singleton.2 h) (fun e x y h => by
      simp only [fillPins, h e (Set.mem_singleton e)]) f]
  congr 1
  funext e
  rcases h : π e with _ | _ | _
  · simpa [lowerBias, h] using bernProb_forall_mem (fun _ : ι => u) {e}
  · simp [lowerBias, h]
  · simp [lowerBias, h]

/-! ### Erasures and resampling -/

/-- The law of the randomness of the restrictions: a coordinate `e` is erased (`.inl e`) with
probability `τ`, and has a fair value (`.inr e`). -/
noncomputable def eraseBias (τ : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => τ) fun _ => 1 / 2

omit [Fintype ι] [DecidableEq ι] in
/-- The law of the restrictions is a vector of biases for `0 ≤ τ ≤ 1`. -/
theorem isBias_eraseBias {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : IsBias (eraseBias (ι := ι) τ) :=
  IsBias.sumElim (fun _ => ⟨h0, h1⟩) fun _ => ⟨by norm_num, by norm_num⟩

/-- A function of the fair values has its fair mean. -/
theorem bernExp_eraseBias_inr (τ : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => f fun e => r (.inr e)) = bernExp (fun _ => 1 / 2) f := by
  unfold eraseBias
  rw [bernExp_sumElim]
  simp only [Sum.elim_inr, bernExp_const]

/-- **Resampling the free coordinates.** For every `r` let `K r` be a set of coordinates and `w r` a
word with the fair values `r (.inr e)` on `K r`, such that changing these values changes neither
`K r` nor `w r` off `K r`, nor the function `Φ`. Then, given the pins `pinOff (K r) (w r)`, the word
`w r` has the law of this pin pattern. -/
theorem bernExp_mul_bernExp_pinOff (τ : ℝ) {K : (ι ⊕ ι → Bool) → Finset ι}
    {w : (ι ⊕ ι → Bool) → ι → Bool} (hw : ∀ r, ∀ e ∈ K r, w r e = r (.inr e))
    {Φ : (ι ⊕ ι → Bool) → ℝ}
    (hK : ∀ r r', (∀ e, r (.inl e) = r' (.inl e)) → (∀ e ∉ K r, r (.inr e) = r' (.inr e)) →
      K r' = K r ∧ (∀ e ∉ K r, w r' e = w r e) ∧ Φ r' = Φ r)
    (f : (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => Φ r * bernExp (pinBias (pinOff (K r) (w r))) f) =
      bernExp (eraseBias τ) fun r => Φ r * f (w r) := by
  -- the revealed bits form a stopping set
  let S : (ι ⊕ ι → Bool) → Finset (ι ⊕ ι) := fun r => ((K r).map Function.Embedding.inr)ᶜ
  have hmem : ∀ r x, x ∈ S r ↔ ∀ e ∈ K r, x ≠ .inr e := fun r x => by
    simp only [S, mem_compl, mem_map, Function.Embedding.inr_apply, not_exists, not_and, ne_eq,
      eq_comm]
  have hagree : ∀ r r', (∀ x ∈ S r, r x = r' x) →
      K r' = K r ∧ (∀ e ∉ K r, w r' e = w r e) ∧ Φ r' = Φ r :=
    fun r r' h => hK r r' (fun e => h _ ((hmem r _).2 fun _ _ => Sum.inl_ne_inr))
      fun e he => h _ ((hmem r _).2 fun e' he' heq => he (Sum.inr_injective heq ▸ he'))
  have hS : IsStoppingSet S := fun r r' h => by simp only [S, (hagree r r' h).1]
  symm
  refine (bernExp_stoppingSet (eraseBias τ) hS
    fun _ r => Φ r * f (w r)).trans (bernExp_congr _ fun r => ?_)
  -- given the revealed bits, the values on `K r` are fair
  have hres : ∀ r', Φ ((S r).piecewise r r') * f (w ((S r).piecewise r r')) =
      Φ r * f ((K r)ᶜ.piecewise (w r) fun e => r' (.inr e)) := fun r' => by
    obtain ⟨h1, h2, h3⟩ := hagree r ((S r).piecewise r r') fun x hx => by simp [hx]
    have hword : w ((S r).piecewise r r') = (K r)ᶜ.piecewise (w r) fun e => r' (.inr e) :=
      funext fun e => by
        by_cases he : e ∈ K r
        · have hnot : (.inr e : ι ⊕ ι) ∉ S r := fun h => (hmem r _).1 h e he rfl
          rw [hw _ e (h1 ▸ he), piecewise_eq_of_notMem _ _ _ hnot,
            piecewise_eq_of_notMem _ _ _ (by simpa using he)]
        · rw [h2 e he, piecewise_eq_of_mem _ _ _ (mem_compl.2 he)]
    rw [h3, hword]
  have hpins : (K r)ᶜ.piecewise (fun e => bitInd (w r e)) (fun _ => 1 / 2) =
      pinBias (pinOff (K r) (w r)) := funext fun e => by
    by_cases he : e ∈ K r
    · simp [he, pinOff, pinBias]
    · cases h : w r e <;> simp [he, pinOff, pinBias, bitInd, h]
  rw [condOn_apply, bernExp_congr _ hres, bernExp_const_mul]
  congr 1
  rw [← hpins, ← condOn_eq_bernExp_piecewise, condOn_apply]
  exact bernExp_eraseBias_inr τ fun z => f ((K r)ᶜ.piecewise (w r) z)

/-- A function that does not read whether `i` is erased is independent of it. -/
theorem bernExp_ite_erased_mul (τ : ℝ) (i : ι) {g : (ι ⊕ ι → Bool) → ℝ}
    (hg : DependsOn g ({.inl i}ᶜ : Set (ι ⊕ ι))) :
    bernExp (eraseBias τ) (fun r => (if r (.inl i) = true then 1 else 0) * g r) =
      τ * bernExp (eraseBias τ) g := by
  refine (bernExp_mul_of_dependsOn (eraseBias τ) disjoint_compl_right (f := fun r =>
    bitInd (r (.inl i))) (fun x y h => congrArg bitInd (h _ (Set.mem_singleton _))) hg).trans ?_
  rw [bernExp_bit]
  rfl

/-! ### The fair word and the lower word -/

/-- The **fair word** of a restriction of `π`: the fair values on the free coordinates. -/
def fairWord (π : ι → Option Bool) (r : ι ⊕ ι → Bool) : ι → Bool :=
  fillPins π fun e => r (.inr e)

/-- The **lower word** of a restriction of `π`: the fair word with the erased free coordinates
closed. -/
def lowerWord (π : ι → Option Bool) (r : ι ⊕ ι → Bool) : ι → Bool :=
  fillPins π fun e => !r (.inl e) && r (.inr e)

/-- The fair word has the law of the pin pattern. -/
theorem bernExp_fairWord (π : ι → Option Bool) (τ : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => f (fairWord π r)) = bernExp (pinBias π) f := by
  rw [← lowerBias_half, ← bernExp_fillPins]
  exact bernExp_eraseBias_inr τ fun z => f (fillPins π z)

/-- The erased coordinates are independent of the fair word. -/
theorem bernExp_erased_mul_fairWord (π : ι → Option Bool) (τ : ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => f (fun e => r (.inl e)) * g (fairWord π r)) =
      bernExp (fun _ => τ) f * bernExp (pinBias π) g := by
  rw [← lowerBias_half, ← bernExp_fillPins, eraseBias, bernExp_sumElim, mul_comm,
    ← bernExp_const_mul]
  refine bernExp_congr _ fun s => ?_
  rw [mul_comm, ← bernExp_const_mul]
  rfl

/-- The thinning bias of the level `u`: `(1 / 2 - u) / (1 - u)` on the free coordinates, `0` on the
pinned ones. A word of the level `u` joined with an independent word of this law is a fair word. -/
noncomputable def thinBias (π : ι → Option Bool) (u : ℝ) (e : ι) : ℝ :=
  (π e).elim ((1 / 2 - u) / (1 - u)) fun _ => 0

omit [Fintype ι] [DecidableEq ι] in
/-- Without pins the thinning bias is constant. -/
@[simp]
theorem thinBias_none (u : ℝ) :
    thinBias (fun _ : ι => none) u = fun _ => (1 / 2 - u) / (1 - u) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The thinning bias is a vector of biases for `u ≤ 1 / 2`. -/
theorem isBias_thinBias (π : ι → Option Bool) {u : ℝ} (hu : u ≤ 1 / 2) :
    IsBias (thinBias π u) := fun e => by
  have hpos : (0 : ℝ) < 1 - u := by linarith
  rcases h : π e with _ | b
  · simp only [thinBias, h, Option.elim_none]
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  · simp [thinBias, h]

/-- **The monotone coupling of the levels**: a word of the lower level joined with an independent
thinning word has the law of the pin pattern. -/
theorem bernExp_pinBias_eq_coupling (π : ι → Option Bool) {u : ℝ} (hu : u < 1)
    (f : (ι → Bool) → ℝ) :
    bernExp (pinBias π) f =
      bernExp (lowerBias π u) fun l => bernExp (thinBias π u) fun y => f (l ⊔ y) := by
  have hu' : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu).ne'
  rw [← bernExp_sup]
  congr 1
  funext e
  rcases h : π e with _ | _ | _
  · simp only [pinBias, lowerBias, thinBias, h, Option.elim_none]
    field_simp
    ring
  · simp [pinBias, lowerBias, thinBias, h]
  · simp [pinBias, lowerBias, thinBias, h]

/-- **The lower word and the fair word** of a restriction with erasure probability `τ = 1 - 2 u`
have the law of the monotone coupling of the levels `u` and `1/2`. -/
theorem bernExp_lowerWord_fairWord (π : ι → Option Bool) {τ u : ℝ} (hτ : τ = 1 - 2 * u)
    (hu : u < 1) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => F (lowerWord π r) (fairWord π r)) =
      bernExp (lowerBias π u) fun l => bernExp (thinBias π u) fun y => F l (l ⊔ y) := by
  have hdis : Pairwise (Function.onFun Disjoint fun e : ι => ({.inl e, .inr e} : Set (ι ⊕ ι))) := by
    intro e e' h
    simp [Function.onFun, Set.disjoint_left, h]
  have hu' : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu).ne'
  have hR : bernExp (lowerBias π u) (fun l => bernExp (thinBias π u) fun y => F l (l ⊔ y)) =
      bernExp (Sum.elim (lowerBias π u) (thinBias π u)) fun r =>
        F (fun e => r (.inl e)) fun e => r (.inl e) || r (.inr e) := by
    rw [bernExp_sumElim]
    rfl
  rw [hR]
  refine bernExp_comp_eq_of_dependsOn (γ := Bool × Bool) (eraseBias τ) _
    (X := fun e r => (lowerWord π r e, fairWord π r e))
    (X' := fun e r => (r (.inl e), r (.inl e) || r (.inr e))) hdis hdis ?_ ?_ ?_
    fun c => F (fun e => (c e).1) fun e => (c e).2
  · intro e x y h
    simp only [lowerWord, fairWord, fillPins, h (.inl e) (by simp), h (.inr e) (by simp)]
  · intro e x y h
    simp only [h (.inl e) (by simp), h (.inr e) (by simp)]
  · intro e c
    rw [← bernExp_ite_one, ← bernExp_ite_one]
    refine (bernExp_comp_apply_apply _ Sum.inl_ne_inr fun s z =>
      if (fillPins π (fun _ => !s && z) e, fillPins π (fun _ => z) e) = c then (1 : ℝ) else 0).trans
        (Eq.trans ?_ (bernExp_comp_apply_apply _ Sum.inl_ne_inr fun s z =>
          if (s, s || z) = c then (1 : ℝ) else 0).symm)
    obtain ⟨a, b⟩ := c
    subst hτ
    rcases h : π e with _ | _ | _ <;> cases a <;> cases b <;>
      simp only [eraseBias, lowerBias, thinBias, fillPins, h, Sum.elim_inl, Sum.elim_inr,
        Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_or,
        Bool.false_or, Prod.mk.injEq, reduceCtorEq, and_true, and_false, and_self, ite_true,
        ite_false, mul_one, mul_zero, add_zero, zero_add, sub_self, sub_zero] <;>
      first | (field_simp; done) | (field_simp; ring)

end BernoulliCube
