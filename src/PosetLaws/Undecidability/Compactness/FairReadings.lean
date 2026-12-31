/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CubeLaws
public import PosetLaws.Undecidability.CubeNumbering
public import PosetLaws.Laws.Reading
public import PosetLaws.Undecidability.Compactness.Statements

/-!
# Fair reading laws and their density in the closure of the finite image laws

Outline: GUIDE.md §6.10.

Statement in words: the fair image law
`#{ω | f ω = v} / 2 ^ k` of `f : Cube k → P` (`fairImageLaw`) is the
reading law of `f` under `k` independent fair bits (`fairImageLaw_eq_readingLaw`); for monotone
`f` it is a finite image law; padding by unused bits keeps it (`fairImageLaw_comp_proj`), and
every value of `f` has positive mass (`fairImageLaw_pos`). Every open set meeting the closure
`U(P)` of the finite image laws of a finite poset `P` contains the fair image law of a monotone
map (`exists_monotone_fairImageLaw_mem`). Route: an open set meeting `U(P)` meets `F(P)`, hence
contains the law of a monotone reading `f` of independent bits with biases `p`; the law is
continuous in `p` (`continuous_readingLaw`), so dyadic biases `jᵢ / 2 ^ N` close to `p` give a
law in the set; and a bit of bias `j / 2 ^ N` is the monotone reading `[2 ^ N ≤ x + j]` of the
binary number `x` of `N` fair bits (`dyadicBit`). Hence every law of `U(P)` is a limit of fair
image laws of monotone maps (`mem_closure_fairImageLaws`).
-/

@[expose] public section

open Finset BernoulliCube PosetLaws.Laws

namespace PosetLaws.Undecidability

/-! ### Fair reading laws -/

section Fair

variable {P : Type*} [DecidableEq P]

/-- The fair image law `#{ω | f ω = v} / 2 ^ k` is the reading law of `f` at bias `1/2`. -/
theorem fairImageLaw_eq_readingLaw {k : ℕ} (f : Cube k → P) :
    fairImageLaw f = readingLaw (fun _ => (1 / 2 : ℝ)) f := by
  funext v
  rw [readingLaw, bernExp_ite]
  simp only [fairImageLaw, bernWeight_half, sum_const, nsmul_eq_mul, Fintype.card_fin,
    one_div_pow, mul_one_div]

theorem fairImageLaw_mem_finiteImageLaws [PartialOrder P] [MeasurableSpace P] {k : ℕ}
    {f : Cube k → P} (hf : Monotone f) : fairImageLaw f ∈ finiteImageLaws P :=
  fairImageLaw_eq_readingLaw f ▸ readingLaw_mem_finiteImageLaws (fun _ => by norm_num) hf

/-- Fair bits indexed by a finite type are the fair bits of a cube, renumbered. -/
theorem exists_fairImageLaw_eq_readingLaw_half [Preorder P] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → Bool) → P} (hg : Monotone g) :
    ∃ (k : ℕ) (f : Cube k → P), Monotone f ∧
      fairImageLaw f = readingLaw (fun _ => (1 / 2 : ℝ)) g := by
  let e := Fintype.equivFin ι
  refine ⟨_, fun ω => g fun a => ω (e a), hg.comp fun _ _ h a => h _, ?_⟩
  rw [fairImageLaw_eq_readingLaw]
  funext v
  exact bernExp_comp_equiv e (fun _ => (1 / 2 : ℝ)) (fun x => if g x = v then 1 else 0)

/-- The fair law of `g` is the normalized count of the `ω` with `g ω = v`. -/
theorem fairImageLaw_eq_sum_ite {k : ℕ} (g : Cube k → P) (v : P) :
    fairImageLaw g v = (∑ ω, if g ω = v then (1 : ℝ) else 0) / 2 ^ k := by
  rw [fairImageLaw, sum_boole]

/-- Padding by unused bits does not change the fair law. -/
theorem fairImageLaw_comp_proj {n N : ℕ} (h : n ≤ N) (f : Cube n → P) :
    fairImageLaw (f ∘ Cube.proj h) = fairImageLaw f := by
  rw [fairImageLaw_eq_readingLaw, fairImageLaw_eq_readingLaw]
  exact funext fun v => bernExp_comp_embedding (Fin.castLEEmb h) (fun _ => (1 / 2 : ℝ))
    (fun y => if f y = v then 1 else 0)

/-- Every value of a map has positive fair mass. -/
theorem fairImageLaw_pos {N : ℕ} (g : Cube N → P) (ω : Cube N) : 0 < fairImageLaw g (g ω) := by
  rw [fairImageLaw]
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr
    ⟨ω, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)) (by positivity)

end Fair

/-! ### Dyadic biases from fair bits -/

/-- The bit `[2 ^ N ≤ x + j]`, `x` the binary number of `N` fair bits: it has bias `j / 2 ^ N`
for `j ≤ 2 ^ N`. -/
def dyadicBit (N j : ℕ) (x : Cube N) : Bool :=
  decide (2 ^ N ≤ (Cube.equivFin N x : ℕ) + j)

theorem monotone_dyadicBit (N j : ℕ) : Monotone (dyadicBit N j) := fun x y h =>
  Bool.le_iff_imp.2 fun hx => by
    have : (Cube.equivFin N x : ℕ) ≤ Cube.equivFin N y := Cube.monotone_equivFin N h
    simp only [dyadicBit, decide_eq_true_iff] at hx ⊢
    omega

/-- Of `N` fair bits the dyadic bit `dyadicBit N j` has bias `j / 2 ^ N`. -/
theorem bernProb_dyadicBit {N j : ℕ} (hj : j ≤ 2 ^ N) :
    bernProb (fun _ => (1 / 2 : ℝ)) {x | dyadicBit N j x = true} = j / 2 ^ N := by
  have hc : #{x : Cube N | dyadicBit N j x = true} = j := by
    rw [card_equiv ((Cube.equivFin N).trans Fin.revPerm)
      (t := {i : Fin (2 ^ N) | i < j}) fun x => by simp [dyadicBit]; omega,
      Fin.card_filter_val_lt, min_eq_right hj]
  have h := congrFun (fairImageLaw_eq_readingLaw (dyadicBit N j)) true
  rw [fairImageLaw, hc] at h
  exact (bernExp_ite_one _ _).symm.trans h.symm

section Dyadic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dyadic bits `dyadicBit N (j i)`, `i : ι`, each read from its own block of `N` fair bits. -/
def dyadicMap (N : ℕ) (j : ι → ℕ) (y : ι × Fin N → Bool) : ι → Bool :=
  fun i => dyadicBit N (j i) fun b => y (i, b)

omit [Fintype ι] [DecidableEq ι] in
theorem monotone_dyadicMap (N : ℕ) (j : ι → ℕ) : Monotone (dyadicMap N j) :=
  fun _ _ h i => monotone_dyadicBit _ _ fun b => h (i, b)

/-- Independent bits of dyadic biases are a monotone reading of fair bits. -/
theorem readingLaw_dyadicMap {P : Type*} [DecidableEq P] {N : ℕ} {j : ι → ℕ}
    (hj : ∀ i, j i ≤ 2 ^ N) (f : (ι → Bool) → P) :
    readingLaw (fun _ => (1 / 2 : ℝ)) (f ∘ dyadicMap N j) =
      readingLaw (fun i => (j i : ℝ) / 2 ^ N) f :=
  funext fun v => (bernExp_comp_blocks (fun _ => 1 / 2) (fun i => dyadicBit N (j i))
    fun x => if f x = v then 1 else 0).trans (by simp only [bernProb_dyadicBit (hj _)]; rfl)

end Dyadic

/-- Biases are approximated by dyadic biases `j i / 2 ^ N`, `j i ≤ 2 ^ N`. -/
theorem exists_dyadic_near {n : ℕ} {p : Fin n → ℝ} (hp : IsBias p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (j : Fin n → ℕ), (∀ i, j i ≤ 2 ^ N) ∧ ∀ i, |(j i : ℝ) / 2 ^ N - p i| < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨N, fun i => ⌊p i * 2 ^ N⌋₊, fun i => Nat.floor_le_of_le ?_, fun i => ?_⟩
  · exact_mod_cast mul_le_of_le_one_left h2.le (hp i).2
  · have h1 := Nat.floor_le (mul_nonneg (hp i).1 h2.le)
    have h3 := Nat.lt_floor_add_one (p i * 2 ^ N)
    rw [one_div_pow, div_lt_iff₀ h2] at hN
    have e : (⌊p i * 2 ^ N⌋₊ : ℝ) / 2 ^ N - p i = (⌊p i * 2 ^ N⌋₊ - p i * 2 ^ N) / 2 ^ N := by
      rw [sub_div, mul_div_cancel_right₀ _ h2.ne']
    rw [e, abs_div, abs_of_pos h2, div_lt_iff₀ h2, abs_sub_lt_iff]
    constructor <;> linarith

/-! ### Density -/

/-- **Fair readings are dense in `U(P)`**: an open set meeting the closure of the finite image
laws contains the fair reading law of a monotone map. -/
theorem exists_monotone_fairImageLaw_mem {P : Type*} [PartialOrder P] [DecidableEq P]
    [MeasurableSpace P] {U : Set (P → ℝ)} (hU : IsOpen U) {ν : P → ℝ}
    (hν : ν ∈ closure (finiteImageLaws P)) (hνU : ν ∈ U) :
    ∃ (k : ℕ) (f : Cube k → P), Monotone f ∧ fairImageLaw f ∈ U := by
  obtain ⟨ν', hν'U, hν'⟩ := mem_closure_iff.1 hν U hU hνU
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((continuous_readingLaw f).isOpen_preimage U hU)
    p hν'U
  obtain ⟨N, j, hj, hnear⟩ := exists_dyadic_near hp.isBias hδ
  have hq : readingLaw (fun i => (j i : ℝ) / 2 ^ N) f ∈ U :=
    hball ((dist_pi_lt_iff hδ).2 fun i => by rw [Real.dist_eq]; exact hnear i)
  rw [← readingLaw_dyadicMap hj] at hq
  obtain ⟨k, g, hg, hgq⟩ :=
    exists_fairImageLaw_eq_readingLaw_half (hf.comp (monotone_dyadicMap N j))
  exact ⟨k, g, hg, hgq ▸ hq⟩

/-- Every law of `U(P)` is a limit of fair laws of monotone maps. -/
theorem mem_closure_fairImageLaws {P : Type*} [PartialOrder P] [DecidableEq P]
    [MeasurableSpace P] {v : P → ℝ} (hv : v ∈ closure (finiteImageLaws P)) :
    v ∈ closure {u | ∃ (k : ℕ) (f : Cube k → P), Monotone f ∧ fairImageLaw f = u} := by
  rw [mem_closure_iff]
  intro U hU hvU
  obtain ⟨k, f, hf, hfU⟩ := exists_monotone_fairImageLaw_mem hU hv hvU
  exact ⟨fairImageLaw f, hfU, k, f, hf, rfl⟩

end PosetLaws.Undecidability
