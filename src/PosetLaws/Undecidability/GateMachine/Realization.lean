/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Residuals
public import PosetLaws.Undecidability.CombLaw.Coefficients
public import PosetLaws.Undecidability.CombLaw.Realization

/-!
# Exact realization by the gate machine

Every realizable point `w` of a gate program at the parameter `t` is read exactly by a law of
`F(B_{d+12})` on which every residual form of the machine vanishes at `t`, with top mass `2^(-d)`
(`exists_realization`).

Write `x = w_x`, `vᵢ = nᵢ x` (`nᵢ = 0` in the zero type), `t = x^512`, `sᵢ = 1/(nᵢ + 8)` and
`qᵢ = D₀(sᵢ, t)^(-3)`. The extended slots take the values (`extVal`)
`ε_r = x^(2^r)`, `gᵢ = (vᵢ + 8x)/9`, `pᵢ = x/9`, `sᵢ`, `qᵢ` and `M^i_{aj} = qᵢ sᵢ^a t^j`, all in
`[0, 1]`, and satisfy every product of the extended program exactly. The display laws
(`dispLaw`) are the comparison law `w₁₂(sᵢ, t)` on the register display `Wᵢ` (the point mass at
`⊥` when `t = 0`), and Bernoulli laws on the home displays (bias the value of the slot at each
position) and on the gate displays (biases `w_a, 1 - w_a, w_b` on the quarter of the product
`(a, b, c)`). Gluing them on a display system (`IsDisplaySystem.exists_glued_law`) gives the law.

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Laws

/-! ### Bernoulli readings of bits -/

/-- The mass of the words with bit `j` set is the bias of `j`. -/
theorem sum_bitSet_bernWeight (p : Fin 12 → ℝ) (j : Fin 12) :
    ∑ y ∈ GateMachine.bitSet j, bernWeight p y = p j :=
  (bernProb_setOf_eq_sum p fun y => y j = true).symm.trans (bernProb_eq_true p j)

/-- The mass of the words with bits `j` and `j'` set is the product of their biases. -/
theorem sum_bitSet_inter_bernWeight (p : Fin 12 → ℝ) {j j' : Fin 12} (h : j ≠ j') :
    ∑ y ∈ GateMachine.bitSet j ∩ GateMachine.bitSet j', bernWeight p y = p j * p j' := by
  have hF := bernProb_forall_mem p ({j, j'} : Finset (Fin 12))
  rw [Finset.prod_pair h, bernProb_setOf_eq_sum] at hF
  rw [← hF]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp [GateMachine.bitSet]

namespace GateMachine

/-! ### The values of the extended slots -/

section Values

variable {V : Type*} {k : ℕ} (G : GateProgram V k) (w : V → ℝ) (n : Fin k → ℕ)

/-- The exposure `t = x^512` of the register laws. -/
noncomputable def regT : ℝ := w G.scale ^ 512

/-- The parameter `sᵢ = 1/(nᵢ + 8)` of the register law of register `i`. -/
noncomputable def regS (i : Fin k) : ℝ := 1 / ((n i + 8 : ℕ) : ℝ)

/-- The value `qᵢ = D₀(sᵢ, t)^(-3)`. -/
noncomputable def regQ (i : Fin k) : ℝ := (countNorm (regS n i) (regT G w) ^ 3)⁻¹

/-- The values of the extended slots. -/
noncomputable def extVal : ExtSlot V k → ℝ
  | .inl (.inl v) => w v
  | .inl (.inr (.inl r)) => w G.scale ^ 2 ^ ((r : ℕ) + 1)
  | .inl (.inr (.inr (i, .inl u))) =>
    ![(w (G.reg i) + 8 * w G.scale) / 9, regS n i, w G.scale / 9] u
  | .inl (.inr (.inr (i, .inr m))) =>
    regQ G w n i * regS n i ^ (m.val.1 : ℕ) * regT G w ^ (m.val.2 : ℕ)
  | .inr i => regQ G w n i

/-- A user slot takes its value. -/
theorem extVal_user (v : V) : extVal G w n (.user v) = w v := rfl

/-- The exposure slot `ε_r`, `r ≤ 9`, takes the value `x^(2^r)`. -/
theorem extVal_eps {r : ℕ} (hr : r ≤ 9) :
    extVal G w n (ExtSlot.eps G.scale r) = w G.scale ^ 2 ^ r := by
  cases r with
  | zero => change w G.scale = w G.scale ^ 2 ^ 0; simp
  | succ s =>
    have hs : s < 9 := by omega
    simp only [ExtSlot.eps, hs, ↓reduceDIte]
    rfl

/-- The monomial slot `M^i_{aj}` takes the value `qᵢ sᵢ^a t^j`. -/
theorem extVal_mono (i : Fin k) {a j : ℕ} (ha : a < 6) (hj : j < 10) :
    extVal G w n (ExtSlot.mono i a j) = regQ G w n i * regS n i ^ a * regT G w ^ j := by
  unfold ExtSlot.mono
  split
  · rfl
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 0 := by omega
    simp [ExtSlot.q, extVal]

variable {G w n}

/-- The extended values lie in `[0, 1]`. -/
theorem extVal_mem_Icc (hw : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (σ : ExtSlot V k) :
    extVal G w n σ ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 : 0 ≤ w G.scale := (hw G.scale).1
  have hx1 : w G.scale ≤ 1 := (hw G.scale).2
  have hT0 : 0 ≤ regT G w := pow_nonneg hx0 _
  have hT1 : regT G w ≤ 1 := pow_le_one₀ hx0 hx1
  have hS : ∀ i, 0 ≤ regS n i ∧ regS n i ≤ 1 := by
    intro i
    have h8 : (1 : ℝ) ≤ ((n i + 8 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n i + 8 by omega)
    refine ⟨?_, ?_⟩
    · unfold regS
      positivity
    · unfold regS
      exact (div_le_one₀ (by linarith)).mpr h8
  have hQ : ∀ i, 0 ≤ regQ G w n i ∧ regQ G w n i ≤ 1 := by
    intro i
    have hc : 1 ≤ countNorm (regS n i) (regT G w) := one_le_countNorm (hS i).2 hT0
    have hcpos := countNorm_pos (hS i).2 hT0
    refine ⟨?_, ?_⟩
    · unfold regQ
      have := pow_pos hcpos 3
      positivity
    · unfold regQ
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hc)
  have hM : ∀ i (a j : ℕ), regQ G w n i * regS n i ^ a * regT G w ^ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a j
    have hs0 : 0 ≤ regS n i ^ a := pow_nonneg (hS i).1 a
    have hs1 : regS n i ^ a ≤ 1 := pow_le_one₀ (hS i).1 (hS i).2
    have ht0 : 0 ≤ regT G w ^ j := pow_nonneg hT0 j
    have ht1 : regT G w ^ j ≤ 1 := pow_le_one₀ hT0 hT1
    have hq0 := (hQ i).1
    have hq1 := (hQ i).2
    have h1 : regQ G w n i * regS n i ^ a ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hq1 hs0
      linarith
    refine ⟨mul_nonneg (mul_nonneg hq0 hs0) ht0, ?_⟩
    have h2 := mul_le_mul_of_nonneg_right h1 ht0
    linarith
  have hG : ∀ i, (w (G.reg i) + 8 * w G.scale) / 9 ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hv := hw (G.reg i)
    exact ⟨div_nonneg (by linarith [hv.1]) (by norm_num),
      (div_le_one₀ (by norm_num)).mpr (by linarith [hv.2])⟩
  have hP : w G.scale / 9 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx0 (by norm_num), (div_le_one₀ (by norm_num)).mpr (by linarith)⟩
  rcases σ with ((v | r | ⟨i, u | m⟩) | ii)
  · exact hw v
  · exact ⟨pow_nonneg hx0 _, pow_le_one₀ hx0 hx1⟩
  · change ![(w (G.reg i) + 8 * w G.scale) / 9, regS n i, w G.scale / 9] u ∈ Set.Icc (0 : ℝ) 1
    fin_cases u
    · exact hG i
    · exact ⟨(hS i).1, (hS i).2⟩
    · exact hP
  · rcases m with ⟨⟨r, j⟩, _⟩
    exact hM i r j
  · exact hQ ii

/-- The extended values satisfy every product of the extended program. -/
theorem extVal_extProd (hp : ∀ p ∈ G.prods, w p.2.2 = w p.1 * w p.2.1)
    (hn : ∀ i, w (G.reg i) = n i * w G.scale) (e : ExtProd G.prods.length k) :
    extVal G w n (extProd G e).2.2 =
      extVal G w n (extProd G e).1 * extVal G w n (extProd G e).2.1 := by
  rcases e with u | r | ⟨i, _ | r | ⟨r, j⟩⟩
  · exact hp _ (List.getElem_mem _)
  · have h1 : (r : ℕ) + 1 ≤ 9 := by have := r.isLt; omega
    have h0 : (r : ℕ) ≤ 9 := by have := r.isLt; omega
    change extVal G w n (ExtSlot.eps G.scale ((r : ℕ) + 1)) =
      extVal G w n (ExtSlot.eps G.scale r) * extVal G w n (ExtSlot.eps G.scale r)
    rw [extVal_eps G w n h1, extVal_eps G w n h0, ← pow_add]
    congr 1
    ring
  · change w G.scale / 9 = regS n i * ((w (G.reg i) + 8 * w G.scale) / 9)
    have hn8 : ((n i + 8 : ℕ) : ℝ) = (n i : ℝ) + 8 := by push_cast; ring
    have hpos : (n i : ℝ) + 8 ≠ 0 := by positivity
    rw [hn i, regS, hn8]
    field_simp
  · have hr : (r : ℕ) < 5 := r.isLt
    have e1 := extVal_mono G w n i (show (r : ℕ) + 1 < 6 by omega) (show (0 : ℕ) < 10 by norm_num)
    have e2 := extVal_mono G w n i (show (r : ℕ) < 6 by omega) (show (0 : ℕ) < 10 by norm_num)
    have hreg1 : extVal G w n (ExtSlot.reg i 1) = regS n i := rfl
    change extVal G w n (ExtSlot.mono i ((r : ℕ) + 1) 0) =
      extVal G w n (ExtSlot.mono i r 0) * extVal G w n (ExtSlot.reg i 1)
    rw [e1, e2, hreg1]
    ring
  · have e1 := extVal_mono G w n i (show (r : ℕ) < 6 by omega) (show (j : ℕ) + 1 < 10 by omega)
    have e2 := extVal_mono G w n i (show (r : ℕ) < 6 by omega) (show (j : ℕ) < 10 by omega)
    have e3 := extVal_eps G w n (r := 9) (by norm_num)
    have h512 : w G.scale ^ 2 ^ 9 = regT G w := by
      rw [show (2 : ℕ) ^ 9 = 512 by norm_num]
      rfl
    change extVal G w n (ExtSlot.mono i r ((j : ℕ) + 1)) =
      extVal G w n (ExtSlot.mono i r j) * extVal G w n (ExtSlot.eps G.scale 9)
    rw [e1, e2, e3, h512]
    ring

/-- A realizable point has its registers natural multiples of the scale. -/
theorem GateProgram.Realizable.exists_nat [Fintype V] {t : ℝ} (hw : G.Realizable t w) :
    ∃ n : Fin k → ℕ, ∀ i, w (G.reg i) = n i * w G.scale := by
  obtain ⟨-, -, -, h⟩ := hw
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact ⟨fun _ => 0, fun i => by simp [h2 i]⟩
  · choose n hn using h2
    exact ⟨n, hn⟩

end Values

/-! ### The display laws -/

section Laws

variable {V : Type*} {k d hd gd : ℕ} (G : GateProgram V k)
  (L : Layout V k d hd gd G.prods.length) (w : V → ℝ) (n : Fin k → ℕ)

/-- The biases of the home displays: the value of the slot at each position, `0` if none. -/
noncomputable def homeBias : Fin hd × Fin 12 → ℝ :=
  Function.extend L.home (fun h => extVal G w n (.inl h)) 0

/-- The biases `w_a, 1 - w_a, w_b` of the gate quarter of the product `(a, b, c)`. -/
noncomputable def gateQuarter (e : ExtProd G.prods.length k) : Fin 3 → ℝ :=
  ![extVal G w n (extProd G e).1, 1 - extVal G w n (extProd G e).1,
    extVal G w n (extProd G e).2.1]

/-- The biases of the gate quarters, `0` on an unused quarter. -/
noncomputable def gateBias : Fin gd × Fin 4 → Fin 3 → ℝ :=
  Function.extend L.gate (gateQuarter G w n) 0

/-- The law of each display. -/
noncomputable def dispLaw : Disp k hd gd → Cube 12 → ℝ
  | .inl i => w12 (regS n i) (regT G w)
  | .inr (.inl h) => bernWeight fun j => homeBias G L w n (h, j)
  | .inr (.inr g) => bernWeight fun j : Fin 12 =>
    gateBias G L w n (g, ⟨j / 3, by omega⟩) ⟨j % 3, by omega⟩

variable {G w n}

/-- An extension `extend f g e'` takes its values in any set containing the values of `g` and
of `e'`. -/
theorem extend_mem {α β γ : Type*} {s : Set γ} (f : α → β) {g : α → γ} {e' : β → γ}
    (hg : ∀ a, g a ∈ s) (he : ∀ b, e' b ∈ s) (b : β) : Function.extend f g e' b ∈ s := by
  obtain ⟨a, ha⟩ | ⟨b', -, hb'⟩ := Set.range_extend_subset f g e' ⟨b, rfl⟩
  exacts [ha ▸ hg a, hb' ▸ he b']

/-- The quarter biases `w_a, 1 - w_a, w_b` lie in `[0, 1]`. -/
theorem gateQuarter_mem (hw : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (e : ExtProd G.prods.length k)
    (u : Fin 3) :
    gateQuarter G w n e u ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := extVal_mem_Icc (G := G) (n := n) hw (extProd G e).1
  have hb := extVal_mem_Icc (G := G) (n := n) hw (extProd G e).2.1
  fin_cases u
  · exact ha
  · exact Set.mem_Icc.2 ⟨by change (0 : ℝ) ≤ 1 - extVal G w n (extProd G e).1; linarith [ha.2],
      by change 1 - extVal G w n (extProd G e).1 ≤ (1 : ℝ); linarith [ha.1]⟩
  · exact hb

/-- The display laws are finite-image laws. -/
theorem dispLaw_mem (hw : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (D : Disp k hd gd) :
    dispLaw G L w n D ∈ finiteImageLaws (Cube 12) := by
  rcases D with i | h | g
  · have ht0 : 0 ≤ regT G w := pow_nonneg (hw G.scale).1 _
    have ht1 : regT G w ≤ 1 := pow_le_one₀ (hw G.scale).1 (hw G.scale).2
    change w12 (regS n i) (regT G w) ∈ finiteImageLaws (Cube 12)
    exact w12_mem_finiteImageLaws_of_nonneg (n := n i + 8) (by omega) ht0 ht1
  · have hp : ∀ j, homeBias G L w n (h, j) ∈ Set.Icc (0 : ℝ) 1 := fun j =>
      extend_mem _ (fun a => extVal_mem_Icc (G := G) (n := n) hw _) (fun _ => by simp) _
    change bernWeight (fun j => homeBias G L w n (h, j)) ∈ finiteImageLaws (Cube 12)
    exact bernWeight_mem_finiteImageLaws (fun j => Set.mem_Icc.1 (hp j))
  · have hp : ∀ j : Fin 12, gateBias G L w n (g, ⟨j / 3, by omega⟩) ⟨j % 3, by omega⟩ ∈
        Set.Icc (0 : ℝ) 1 := fun j =>
      extend_mem (s := {v : Fin 3 → ℝ | ∀ u, v u ∈ Set.Icc 0 1}) _
        (fun a u => gateQuarter_mem (n := n) hw a u) (fun _ _ => by simp) _ _
    change bernWeight (fun j : Fin 12 => gateBias G L w n (g, ⟨j / 3, by omega⟩) ⟨j % 3, by omega⟩)
      ∈ finiteImageLaws (Cube 12)
    exact bernWeight_mem_finiteImageLaws (fun j => Set.mem_Icc.1 (hp j))

/-- The home bias at the position of a home slot is its value. -/
theorem homeBias_home (h : HomeSlot V k) :
    homeBias G L w n (L.home h) = extVal G w n (.inl h) := by
  unfold homeBias
  exact Function.Injective.extend_apply L.home.injective _ _ h

/-- The gate bits of a product read its quarter biases. -/
theorem gateBias_gateBit (e : ExtProd G.prods.length k) (u : Fin 3) :
    (fun j : Fin 12 => gateBias G L w n ((L.gate e).1, ⟨j / 3, by omega⟩) ⟨j % 3, by omega⟩)
      (gateBit (L.gate e).2 u) = gateQuarter G w n e u := by
  have hq : ∀ (m : Fin 4) (u' : Fin 3), ((gateBit m u' : Fin 12) : ℕ) / 3 = (m : ℕ) ∧
      ((gateBit m u' : Fin 12) : ℕ) % 3 = (u' : ℕ) := by
    intro m u'
    have := m.isLt
    have := u'.isLt
    change (3 * (m : ℕ) + (u' : ℕ)) / 3 = (m : ℕ) ∧ (3 * (m : ℕ) + (u' : ℕ)) % 3 = (u' : ℕ)
    omega
  have h1 : (⟨((gateBit (L.gate e).2 u : Fin 12) : ℕ) / 3, by omega⟩ : Fin 4) = (L.gate e).2 :=
    Fin.ext (hq _ _).1
  have h2 : (⟨((gateBit (L.gate e).2 u : Fin 12) : ℕ) % 3, by omega⟩ : Fin 3) = u :=
    Fin.ext (hq _ _).2
  change gateBias G L w n ((L.gate e).1, ⟨((gateBit (L.gate e).2 u : Fin 12) : ℕ) / 3, by omega⟩)
    ⟨((gateBit (L.gate e).2 u : Fin 12) : ℕ) % 3, by omega⟩ = _
  rw [h1, h2]
  exact congrFun (Function.Injective.extend_apply L.gate.injective _ _ e) u

end Laws

/-! ### Readings of the glued law -/

section Readings

variable {V : Type*} {k d hd gd : ℕ} {G : GateProgram V k}
  {L : Layout V k d hd gd G.prods.length} {w : V → ℝ} {n : Fin k → ℕ} {μ : Cube (d + 12) → ℝ}

/-- The reading of an event near a display center is the mass of its payload set under the
display law. -/
theorem reading_evSet_of_nearCenter
    (hμ : ∀ D b, Displays.NearCenter (L.center D) b → ∀ y,
      μ (Fin.append b y) = (2 ^ d)⁻¹ * dispLaw G L w n D y)
    {D : Disp k hd gd} {b : Cube d} (hb : Displays.NearCenter (L.center D) b)
    (E : Finset (Cube 12)) :
    reading d (evSet (b, E)) μ = ∑ y ∈ E, dispLaw G L w n D y := by
  have h : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [reading_evSet]
  simp only [hμ D b hb]
  rw [← Finset.mul_sum]
  exact mul_inv_cancel_left₀ h _

/-- Every slot reads its extended value. -/
theorem reading_slotEv
    (hμ : ∀ D b, Displays.NearCenter (L.center D) b → ∀ y,
      μ (Fin.append b y) = (2 ^ d)⁻¹ * dispLaw G L w n D y)
    (σ : ExtSlot V k) :
    reading d (evSet (L.slotEv σ)) μ = extVal G w n σ := by
  rcases σ with h | i
  · change reading d (evSet (L.center (.inr (.inl (L.home h).1)), bitSet (L.home h).2)) μ = _
    rw [reading_evSet_of_nearCenter (D := .inr (.inl (L.home h).1)) hμ
      (Displays.nearCenter_self _)]
    simp only [dispLaw]
    rw [sum_bitSet_bernWeight]
    exact homeBias_home L h
  · change reading d (evSet (L.center (.inl i), {⊥})) μ = _
    have hs : 0 < regS n i := by unfold regS; positivity
    have hs6 : regS n i < 1 / 6 := by
      unfold regS
      apply one_div_lt_one_div_of_lt (by norm_num)
      have : (8 : ℝ) ≤ ((n i + 8 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 8 (n i)
      linarith
    rw [reading_evSet_of_nearCenter (D := .inl i) hμ (Displays.nearCenter_self _),
      Finset.sum_singleton]
    change w12 (regS n i) (regT G w) ⊥ = regQ G w n i
    rw [w12_bot hs hs6]
    rfl

/-- The gate bits of a product read `w_a, 1 - w_a, w_b`. -/
theorem reading_gateEv
    (hμ : ∀ D b, Displays.NearCenter (L.center D) b → ∀ y,
      μ (Fin.append b y) = (2 ^ d)⁻¹ * dispLaw G L w n D y)
    (e : ExtProd G.prods.length k) (u : Fin 3) :
    reading d (evSet (L.gateEv e u)) μ = gateQuarter G w n e u := by
  change reading d (evSet (L.center (.inr (.inr (L.gate e).1)),
    bitSet (gateBit (L.gate e).2 u))) μ = _
  rw [reading_evSet_of_nearCenter (D := .inr (.inr (L.gate e).1)) hμ (Displays.nearCenter_self _)]
  simp only [dispLaw]
  rw [sum_bitSet_bernWeight]
  exact gateBias_gateBit L e u

/-- The joint gate bits of a product read `w_a w_b` and `(1 - w_a) w_b`. -/
theorem reading_gateEv₃
    (hμ : ∀ D b, Displays.NearCenter (L.center D) b → ∀ y,
      μ (Fin.append b y) = (2 ^ d)⁻¹ * dispLaw G L w n D y)
    (e : ExtProd G.prods.length k) (u : Fin 3) (hu : u ≠ 2) :
    reading d (evSet (L.gateEv₃ e u)) μ = gateQuarter G w n e u * gateQuarter G w n e 2 := by
  have hne : gateBit (L.gate e).2 u ≠ gateBit (L.gate e).2 2 := by
    intro h
    have h' : 3 * ((L.gate e).2 : ℕ) + (u : ℕ) = 3 * ((L.gate e).2 : ℕ) + 2 :=
      congrArg Fin.val h
    have hu' : (u : ℕ) ≠ 2 := fun h'' => hu (Fin.ext h'')
    have := u.isLt
    omega
  change reading d (evSet (L.center (.inr (.inr (L.gate e).1)),
    bitSet (gateBit (L.gate e).2 u) ∩ bitSet (gateBit (L.gate e).2 2))) μ = _
  rw [reading_evSet_of_nearCenter (D := .inr (.inr (L.gate e).1)) hμ (Displays.nearCenter_self _)]
  simp only [dispLaw]
  rw [sum_bitSet_inter_bernWeight _ hne]
  exact congrArg₂ (· * ·) (gateBias_gateBit L e u) (gateBias_gateBit L e 2)

/-- Every internal constraint vanishes at the readings of the glued law. -/
theorem eval_internalConstrs_eq_zero
    (hw : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ p ∈ G.prods, w p.2.2 = w p.1 * w p.2.1)
    (hn : ∀ i, w (G.reg i) = n i * w G.scale)
    (hsum : ∀ b, ∑ y, μ (Fin.append b y) = (2 ^ d)⁻¹)
    (hμ : ∀ D b, Displays.NearCenter (L.center D) b → ∀ y,
      μ (Fin.append b y) = (2 ^ d)⁻¹ * dispLaw G L w n D y) (t : ℝ) :
    ∀ a ∈ internalConstrs G L, a.eval t (fun e => reading d (evSet e) μ) = 0 := by
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  refine forall_mem_internalConstrs G L
    (P := fun a => a.eval t (fun e => reading d (evSet e) μ) = 0) ?_ ?_ ?_ ?_ ?_
  · intro τ
    have h1 : reading d (evSet (τ, univ)) μ = 1 := by
      simp only [reading_evSet]
      rw [hsum τ, mul_inv_cancel₀ h2d]
    simp only [eval_tagConstr, h1, sub_self]
  · intro D i j
    have h1 : reading d (evSet (L.center D, bitSet j)) μ =
        ∑ y ∈ bitSet j, dispLaw G L w n D y :=
      reading_evSet_of_nearCenter (D := D) (b := L.center D) hμ
        (Displays.nearCenter_self _) (bitSet j)
    have h2 : reading d (evSet (Function.update (L.center D) i (!(L.center D i)), bitSet j)) μ =
        ∑ y ∈ bitSet j, dispLaw G L w n D y :=
      reading_evSet_of_nearCenter (D := D)
        (b := Function.update (L.center D) i (!(L.center D i))) hμ
        (Displays.nearCenter_update _ i) (bitSet j)
    simp only [eval_nbrConstr, h1, h2, sub_self]
  · intro e
    have g0 : reading d (evSet (L.gateEv e 0)) μ = extVal G w n (extProd G e).1 := by
      rw [reading_gateEv hμ]; rfl
    have g1 : reading d (evSet (L.gateEv e 1)) μ = 1 - extVal G w n (extProd G e).1 := by
      rw [reading_gateEv hμ]; rfl
    have g2 : reading d (evSet (L.gateEv e 2)) μ = extVal G w n (extProd G e).2.1 := by
      rw [reading_gateEv hμ]; rfl
    have g3 : reading d (evSet (L.gateEv₃ e 0)) μ =
        extVal G w n (extProd G e).1 * extVal G w n (extProd G e).2.1 := by
      rw [reading_gateEv₃ hμ e 0 (by decide)]; rfl
    have g4 : reading d (evSet (L.gateEv₃ e 1)) μ =
        (1 - extVal G w n (extProd G e).1) * extVal G w n (extProd G e).2.1 := by
      rw [reading_gateEv₃ hμ e 1 (by decide)]; rfl
    have s1 : reading d (evSet (L.slotEv (extProd G e).1)) μ = extVal G w n (extProd G e).1 :=
      reading_slotEv hμ _
    have s2 : reading d (evSet (L.slotEv (extProd G e).2.1)) μ =
        extVal G w n (extProd G e).2.1 := reading_slotEv hμ _
    have s3 : reading d (evSet (L.slotEv (extProd G e).2.2)) μ =
        extVal G w n (extProd G e).2.2 := reading_slotEv hμ _
    have hc := extVal_extProd hp hn e
    refine (forall_gateConstrs_iff (G := G) (L := L) (t := t)
      (w := fun e => reading d (evSet e) μ) e (fun r => r = 0)).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [g0, s1, sub_self]
    · simp only [g1, s1]; ring
    · simp only [g2, s2, sub_self]
    · simp only [g3, g4, g2]; ring
    · simp only [s3, hc, g3]; ring
  · intro i
    have r0 : extVal G w n (ExtSlot.reg i 0) = (w (G.reg i) + 8 * w G.scale) / 9 := rfl
    have r2 : extVal G w n (ExtSlot.reg i 2) = w G.scale / 9 := rfl
    have su : reading d (evSet (L.slotEv (ExtSlot.user (G.reg i)))) μ = w (G.reg i) := by
      rw [reading_slotEv hμ, extVal_user]
    have ss : reading d (evSet (L.slotEv (ExtSlot.user G.scale))) μ = w G.scale := by
      rw [reading_slotEv hμ, extVal_user]
    have s0 : reading d (evSet (L.slotEv (ExtSlot.reg i 0))) μ =
        (w (G.reg i) + 8 * w G.scale) / 9 := by
      rw [reading_slotEv hμ, r0]
    have s2 : reading d (evSet (L.slotEv (ExtSlot.reg i 2))) μ = w G.scale / 9 := by
      rw [reading_slotEv hμ, r2]
    refine (forall_regConstrs_iff (G := G) (L := L) (t := t)
      (w := fun e => reading d (evSet e) μ) i (fun r => r = 0)).2 ⟨?_, ?_⟩
    · simp only [s0, su, ss]; ring
    · simp only [s2, ss]; ring
  · intro i y
    have hreg' : reading d (evSet (L.regCenter i, {y})) μ = w12 (regS n i) (regT G w) y := by
      have h := reading_evSet_of_nearCenter (D := .inl i) (b := L.regCenter i) hμ
        (Displays.nearCenter_self (L.center (.inl i))) {y}
      rw [Finset.sum_singleton] at h
      exact h
    have hn8 : (8 : ℝ) ≤ ((n i + 8 : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i)]
    have hpos : (0 : ℝ) < ((n i + 8 : ℕ) : ℝ) := by linarith
    have hs0 : regS n i ≤ 1 := by
      unfold regS
      rw [div_le_one₀ hpos]
      linarith
    have hs1 : regS n i ≠ 1 := by
      unfold regS
      intro h
      rw [div_eq_one_iff_eq hpos.ne'] at h
      linarith
    have ht0 : 0 ≤ regT G w := pow_nonneg (hw G.scale).1 _
    have hD0 : countNorm (regS n i) (regT G w) ≠ 0 := (countNorm_pos hs0 ht0).ne'
    have hkey := w12_eq_combCoeff hs1 hD0 y
    have key : ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) *
        reading d (evSet (L.slotEv (ExtSlot.mono i a j))) μ =
        regQ G w n i * ∑ a ∈ range 6, ∑ j ∈ range 10,
          (combCoeff y a j : ℝ) * regS n i ^ a * regT G w ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [reading_slotEv hμ, extVal_mono G w n i (Finset.mem_range.1 ha) (Finset.mem_range.1 hj)]
      ring
    have hD3 : (countNorm (regS n i) (regT G w) ^ 3)⁻¹ * countNorm (regS n i) (regT G w) ^ 3
        = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hD0)
    simp only [eval_atomConstr]
    rw [key, hreg', ← hkey]
    unfold regQ
    linear_combination (-720 * w12 (regS n i) (regT G w) y) * hD3

end Readings

/-- **Exact realization.** On a display system, every realizable point at `t` is read exactly by
a law of `F(B_{d+12})` on which every residual of the machine vanishes at `t`, with top mass
`2^(-d)`. -/
theorem exists_realization {V : Type*} [Fintype V] {k d hd gd : ℕ}
    [NeZero k] {G : GateProgram V k} {L : Layout V k d hd gd G.prods.length}
    (hL : Displays.IsDisplaySystem L.center) {t : ℝ} {w : V → ℝ} (hw : G.Realizable t w) :
    ∃ μ ∈ finiteImageLaws (Cube (d + 12)), (∀ v, reading d (L.S v) μ = w v) ∧
      (∀ ρ ∈ machineForms G L, ρ.eval t μ = 0) ∧ μ ⊤ = (2 ^ d)⁻¹ := by
  obtain ⟨n, hn⟩ := hw.exists_nat
  have : Nonempty (Disp k hd gd) := ⟨.inl 0⟩
  obtain ⟨μ, hμF, hsum, hμ, htop⟩ :=
    hL.exists_glued_law (ν := dispLaw G L w n) (dispLaw_mem (n := n) L hw.1)
  have hS : ∀ v, reading d (L.S v) μ = w v := fun v => by
    change reading d (evSet (L.slotEv (.user v))) μ = w v
    rw [reading_slotEv hμ, extVal_user]
  have hfun : (fun v => reading d (L.S v) μ) = w := funext hS
  have hμ1 : ∑ y, μ y = 1 := sum_eq_one_of_mem_closure (subset_closure hμF)
  have huser : ∀ a ∈ G.affs, a.eval t (fun v => reading d (L.S v) μ) = 0 := by
    intro a ha
    rw [hfun]
    exact hw.2.2.1 a ha
  have hint := eval_internalConstrs_eq_zero hw.1 hw.2.1 hn hsum hμ t
  exact ⟨μ, hμF, hS, eval_eq_zero_of_forall G L t hμ1 huser hint, htop⟩

end GateMachine

end PosetLaws.Undecidability
