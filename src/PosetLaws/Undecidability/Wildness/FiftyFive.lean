/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.SystemRepresentation
public import Mrdp.Jones.Main
public import Mrdp.NumberTheory.Dioph.Representation
public import Mrdp.Data.Nat.CantorPair

/-!
# The fifty-five-bit count

From Jones's universal pair `(58, 4)`, every computably enumerable set `W` of natural quadruples
has a representation whose charged representation admits the dimension `d = 40`
(`Wildness.exists_representation_admissibleDim_forty`). This gives the fixed-quadratic reader on
`B_55` with the cap `τ = 2^(-42)` (`fixedQuadraticReaderFiftyFive`, `Wildness/Main`).

Outline: GUIDE.md §11.14.

**The representation.** Code `j = (A, B, P, T)` by `π(j) = ⟨A, ⟨B, ⟨P, T⟩⟩⟩` with Cantor's
pairing (`quadCode`); its graph is given by three quadratic pairing equations in the auxiliary
unknowns `Y₁ = ⟨P, T⟩`, `Y₂ = ⟨B, Y₁⟩`, `X = ⟨A, Y₂⟩` (`cantorPairPoly`). Jones's universal pair
gives a polynomial `𝖯(x, z₁, …, z₅₈)` of total degree at most `4` with `π(j) ∈ π(W)` exactly when
`𝖯(π(j), z) = 0` for some natural `z`. The system of the three pairing equations and
`𝖯(X, z) = 0` has `65` variables (`fiftyFiveSystem`), and the register compiler
(`Representation.ofPolySystem`) turns it into a representation with
`k = 65 + #registers = 864500` and at most `1 + k + #registers = 1728936` pairs, where
`#registers = C(66, 2) + C(67, 3) + C(68, 4) = 864435`.

**The dimension.** The charge adds `4` unknowns and at most `k + 9` pairs, so its price program has
at most `L = 19307246` displays, and `4 · 40² · L ≤ C(40, 20) = 137846528820`.

Every monomial of degree `2, 3, 4` in all `65` variables of the system gets a register, which gives
one uniform compiler. Registers on the `595605` monomials in the `59` variables of `𝖯` and on the
nine pairing monomials would be enough (`k = 595684`, `N = 1191302`, `L = 13105038`), but the
dimension `d = 40` allows `L ≤ 21538520`, so the larger counts give the same `m = 55` and
`τ = 2^(-42)`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

namespace GateMachine

/-- The number of displays is monotone in the numbers of slots, products and registers. -/
theorem displayCount_mono {nV nV' nP nP' k k' : ℕ} (hV : nV ≤ nV') (hP : nP ≤ nP') (hk : k ≤ k') :
    displayCount nV nP k ≤ displayCount nV' nP' k' := by
  unfold displayCount
  simp only [Nat.ceilDiv_eq_add_pred_div]
  have h1 : (nV + 9 + 62 * k + 12 - 1) / 12 ≤ (nV' + 9 + 62 * k' + 12 - 1) / 12 :=
    Nat.div_le_div_right (by omega)
  have h2 : (nP + 9 + 60 * k + 4 - 1) / 4 ≤ (nP' + 9 + 60 * k' + 4 - 1) / 4 :=
    Nat.div_le_div_right (by omega)
  omega

/-- `d = 40` is admissible for at most `21538520` displays: `4 · 40² · 21538520 ≤ C(40, 20)`. -/
theorem admissibleDim_forty {L : ℕ} (hL : L ≤ 21538520) : AdmissibleDim 40 L := by
  refine ⟨⟨20, rfl⟩, by norm_num, ?_⟩
  have hc : (40 : ℕ).choose (40 / 2) = 137846528820 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [hc]
  have h6 : 4 * 40 ^ 2 * 21538520 ≤ 137846528820 := by norm_num
  exact le_trans (Nat.mul_le_mul_left _ hL) h6

end GateMachine

namespace Wildness

open MvPolynomial FourPortPrice GateMachine Finset

/-! ### Coding quadruples -/

/-- The code `π(A, B, P, T) = ⟨A, ⟨B, ⟨P, T⟩⟩⟩` of a quadruple, with Cantor's pairing. -/
def quadCode (j : Fin 4 → ℕ) : ℕ :=
  Nat.cantorPair (j 0) (Nat.cantorPair (j 1) (Nat.cantorPair (j 2) (j 3)))

/-- The quadruple of a code: the inverse of `quadCode`. -/
def quadDecode (x : ℕ) : Fin 4 → ℕ :=
  ![(Nat.cantorUnpair x).1, (Nat.cantorUnpair (Nat.cantorUnpair x).2).1,
    (Nat.cantorUnpair (Nat.cantorUnpair (Nat.cantorUnpair x).2).2).1,
    (Nat.cantorUnpair (Nat.cantorUnpair (Nat.cantorUnpair x).2).2).2]

/-- Decoding inverts the coding of quadruples. -/
@[simp]
theorem quadDecode_quadCode (j : Fin 4 → ℕ) : quadDecode (quadCode j) = j := by
  funext i
  fin_cases i <;> simp [quadDecode, quadCode, Nat.cantorUnpair_cantorPair]

/-- The decoding of codes is computable: its four components are compositions of the
primitive recursive unpairing. -/
theorem computable_quadDecode : Computable quadDecode := by
  have hA : Primrec fun x : ℕ => (Nat.cantorUnpair x).1 :=
    Primrec.fst.comp Primrec.cantorUnpair
  have hT : Primrec fun x : ℕ => (Nat.cantorUnpair x).2 :=
    Primrec.snd.comp Primrec.cantorUnpair
  have hc : ∀ i : Fin 4, Primrec fun x : ℕ => quadDecode x i := by
    intro i
    fin_cases i
    exacts [hA, hA.comp hT, hA.comp (hT.comp hT), hT.comp (hT.comp hT)]
  have h₂ : Primrec₂ fun (i : Fin 4) (x : ℕ) => quadDecode x i := Primrec.fin_curry₁.2 hc
  exact (Primrec.fin_curry.2 h₂.swap).to_comp

/-! ### The pairing equations -/

/-- The pairing equation `(a + b)(a + b + 1) + 2b - 2c = 0`, that is `c = ⟨a, b⟩`. -/
noncomputable def cantorPairPoly {σ : Type*} (a b c : σ) : MvPolynomial σ ℤ :=
  (X a + X b) * (X a + X b + 1) + 2 * X b - 2 * X c

/-- The pairing equation is quadratic. -/
theorem totalDegree_cantorPairPoly_le {σ : Type*} (a b c : σ) :
    (cantorPairPoly a b c).totalDegree ≤ 2 := by
  have hX : ∀ s : σ, (X s : MvPolynomial σ ℤ).totalDegree ≤ 1 := fun s => (totalDegree_X s).le
  have h1 : (1 : MvPolynomial σ ℤ).totalDegree ≤ 0 := totalDegree_one.le
  have h2 : (2 : MvPolynomial σ ℤ).totalDegree ≤ 0 := by
    have e : (2 : MvPolynomial σ ℤ) = 1 + 1 := by norm_num
    rw [e]
    exact (totalDegree_add _ _).trans (max_le h1 h1)
  have hS : (X a + X b : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (hX a) (hX b))
  have hT : (X a + X b + 1 : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le hS (h1.trans zero_le_one))
  have hP : ((X a + X b) * (X a + X b + 1) : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by omega)
  have hB : (2 * X b : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by have := hX b; omega)
  have hC : (2 * X c : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by have := hX c; omega)
  unfold cantorPairPoly
  exact (totalDegree_sub _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le hP (by omega))) (by omega))

/-- The pairing equation holds at natural values exactly when `c = ⟨a, b⟩`. -/
theorem eval_cantorPairPoly_eq_zero_iff {σ : Type*} (a b c : σ) (v : σ → ℕ) :
    eval (fun i => (v i : ℤ)) (cantorPairPoly a b c) = 0 ↔
      v c = Nat.cantorPair (v a) (v b) := by
  rw [Nat.eq_cantorPair_iff]
  simp only [cantorPairPoly, map_sub, map_add, map_mul, map_one, map_ofNat, eval_X]
  rw [← @Nat.cast_inj ℤ]
  push_cast
  constructor <;> intro h <;> linear_combination -h

/-! ### The system -/

/-- The variables `x, z₁, …, z₅₈` of Jones's polynomial among the `65` variables of the system:
`x` is `6` (the code `X`), `z_i` is `6 + i`. -/
def jonesVar (i : Fin 59) : Fin (4 + 61) :=
  ⟨i + 6, by omega⟩

/-- The system of the fifty-five-bit reader in the variables `A, B, P, T` (`0, …, 3`), `Y₁, Y₂`
(`4, 5`), `X` (`6`) and `z₁, …, z₅₈` (`7, …, 64`): `Y₁ = ⟨P, T⟩`, `Y₂ = ⟨B, Y₁⟩`, `X = ⟨A, Y₂⟩`
and `𝖯(X, z) = 0`. -/
noncomputable def fiftyFiveSystem (P : MvPolynomial (Fin 59) ℤ) :
    List (MvPolynomial (Fin (4 + 61)) ℤ) :=
  [cantorPairPoly 2 3 4, cantorPairPoly 1 4 5, cantorPairPoly 0 5 6, rename jonesVar P]

/-- The equations of the system have total degree at most `4`. -/
theorem totalDegree_fiftyFiveSystem_le {P : MvPolynomial (Fin 59) ℤ} (hP : P.totalDegree ≤ 4) :
    ∀ Q ∈ fiftyFiveSystem P, Q.totalDegree ≤ 4 := by
  intro Q hQ
  simp only [fiftyFiveSystem, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact (totalDegree_cantorPairPoly_le _ _ _).trans (by norm_num)
  · exact (totalDegree_cantorPairPoly_le _ _ _).trans (by norm_num)
  · exact (totalDegree_cantorPairPoly_le _ _ _).trans (by norm_num)
  · exact (totalDegree_rename_le _ _).trans hP

/-- The system has a natural solution with `A, B, P, T` given by `j` exactly when Jones's
polynomial `𝖯` vanishes at the code `π(j)` and some natural `z`. -/
theorem exists_fiftyFiveSystem_iff (P : MvPolynomial (Fin 59) ℤ) (j : Fin 4 → ℕ) :
    (∃ y : Fin 61 → ℕ, ∀ Q ∈ fiftyFiveSystem P,
        eval (fun i => ((Fin.append j y i : ℕ) : ℤ)) Q = 0) ↔
      ∃ z : Fin 58 → ℕ, eval (Fin.cons (quadCode j : ℤ) fun i => (z i : ℤ)) P = 0 := by
  -- the system, for any valuation `v` of its variables
  have hsys : ∀ v : Fin (4 + 61) → ℕ,
      (∀ Q ∈ fiftyFiveSystem P, eval (fun i => (v i : ℤ)) Q = 0) ↔
        (v 4 = Nat.cantorPair (v 2) (v 3) ∧ v 5 = Nat.cantorPair (v 1) (v 4) ∧
          v 6 = Nat.cantorPair (v 0) (v 5) ∧
          eval (fun i => (v (jonesVar i) : ℤ)) P = 0) := by
    intro v
    simp only [fiftyFiveSystem, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      eval_cantorPairPoly_eq_zero_iff, eval_rename, Function.comp_def,
      false_implies, forall_const, and_true]
  -- the functions of the representation agree: `jonesVar` reads `y 2` and then `y (k + 3)`
  have hkey : ∀ (y : Fin 61 → ℕ) (z : Fin 58 → ℕ), y 2 = quadCode j →
      (∀ k : Fin 58, y ⟨(k : ℕ) + 3, by have := k.isLt; omega⟩ = z k) →
      (Fin.cons (quadCode j : ℤ) fun i => (z i : ℤ)) =
        fun i => ((Fin.append j y (jonesVar i) : ℕ) : ℤ) := by
    intro y z hy2 hyz
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Fin.cons_zero]
      have e : jonesVar 0 = Fin.natAdd 4 (2 : Fin 61) := rfl
      rw [e, Fin.append_right, hy2]
    · rw [Fin.cons_succ]
      have e : jonesVar k.succ =
          Fin.natAdd 4 (⟨(k : ℕ) + 3, by have := k.isLt; omega⟩ : Fin 61) :=
        Fin.ext (by change (k : ℕ) + 1 + 6 = 4 + ((k : ℕ) + 3); omega)
      rw [e, Fin.append_right, hyz k]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h4, h5, h6, hP⟩ := (hsys (Fin.append j y)).1 hy
    have e0 : Fin.append j y 0 = j 0 := rfl
    have e1 : Fin.append j y 1 = j 1 := rfl
    have e2 : Fin.append j y 2 = j 2 := rfl
    have e3 : Fin.append j y 3 = j 3 := rfl
    have e4 : Fin.append j y 4 = y 0 := rfl
    have e5 : Fin.append j y 5 = y 1 := rfl
    have e6 : Fin.append j y 6 = y 2 := rfl
    simp only [e0, e1, e2, e3, e4, e5, e6] at h4 h5 h6
    have hq : y 2 = quadCode j := by
      unfold quadCode
      rw [h6, h5, h4]
    refine ⟨fun i => y ⟨(i : ℕ) + 3, by have := i.isLt; omega⟩, ?_⟩
    have hfun := hkey y (fun i => y ⟨(i : ℕ) + 3, by have := i.isLt; omega⟩) hq
      (fun k => rfl)
    change eval (Fin.cons (quadCode j : ℤ) fun i =>
      ((y ⟨(i : ℕ) + 3, by have := i.isLt; omega⟩ : ℕ) : ℤ)) P = 0
    rw [hfun]
    exact hP
  · rintro ⟨z, hz⟩
    let w : Fin 61 → ℕ :=
      Fin.append ![Nat.cantorPair (j 2) (j 3), Nat.cantorPair (j 1) (Nat.cantorPair (j 2) (j 3)),
        quadCode j] z
    have hw2 : w 2 = quadCode j := rfl
    have hwz : ∀ k : Fin 58, w ⟨(k : ℕ) + 3, by have := k.isLt; omega⟩ = z k := by
      intro k
      have e : (⟨(k : ℕ) + 3, by have := k.isLt; omega⟩ : Fin 61) = Fin.natAdd 3 k :=
        Fin.ext (by change (k : ℕ) + 3 = 3 + (k : ℕ); omega)
      rw [e]
      exact Fin.append_right _ _ k
    have hkey' := hkey w z hw2 hwz
    refine ⟨w, (hsys (Fin.append j w)).2 ⟨rfl, rfl, rfl, ?_⟩⟩
    rw [← hkey']
    exact hz

/-! ### The representation -/

/-- Jones's universal pair gives, for a computably enumerable set `W` of quadruples, a polynomial
`𝖯` of total degree at most `4` with `j ∈ W` exactly when `𝖯(π(j), z) = 0` for some natural `z`. -/
theorem exists_jones_quadCode {W : Set (Fin 4 → ℕ)} (hW : REPred (· ∈ W)) :
    ∃ P : MvPolynomial (Fin 59) ℤ, P.totalDegree ≤ 4 ∧ ∀ j,
      j ∈ W ↔ ∃ z : Fin 58 → ℕ, eval (Fin.cons (quadCode j : ℤ) fun i => (z i : ℤ)) P = 0 := by
  obtain ⟨P, hP, h⟩ := Mrdp.isUniversalPair_iff_forall.1 Mrdp.Jones.jonesUniversalPair
    {x | quadDecode x ∈ W} (hW.comp computable_quadDecode)
  refine ⟨P, hP, fun j => ?_⟩
  have hj : j ∈ W ↔ quadDecode (quadCode j) ∈ W := by rw [quadDecode_quadCode]
  exact hj.trans (h (quadCode j))

/-- The number of registers of the system: `C(66, 2) + C(67, 3) + C(68, 4) = 864435`. -/
theorem sum_choose_sixtyFive : ∑ t ∈ Icc 2 4, (4 + 61 + t - 1).choose t = 864435 := by
  rw [show Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  norm_num

/-- **The explicit representation**: a c.e. set of quadruples has a representation with
`k = 864500` unknowns besides `n₀` and at most `1728936` pairs. -/
theorem exists_representation_fiftyFive {W : Set (Fin 4 → ℕ)}
    (hW : REPred (· ∈ W)) :
    ∃ E : Representation, E.Represents W ∧ E.k = 864500 ∧ E.pairCount ≤ 1728936 := by
  obtain ⟨P, hP, hrep⟩ := exists_jones_quadCode hW
  refine ⟨Representation.ofPolySystem 61 4 (fiftyFiveSystem P) (totalDegree_fiftyFiveSystem_le hP),
    fun j => ?_, ?_, ?_⟩
  · rw [hrep, Representation.exists_isCertificate_ofPolySystem_iff, exists_fiftyFiveSystem_iff]
  · rw [Representation.ofPolySystem_k, sum_choose_sixtyFive]
  · refine Representation.pairCount_ofPolySystem_le.trans ?_
    rw [Representation.ofPolySystem_k, sum_choose_sixtyFive]

/-- **The dimension**: the price program of the charged representation has at most
`19307246` displays. -/
theorem priceDisplays_charge_le {E : Representation} (hk : E.k = 864500)
    (hN : E.pairCount ≤ 1728936) : E.charge.priceDisplays ≤ 19307246 := by
  have hC := Representation.pairCount_charge_le E
  have hkc : E.charge.k = E.k + 4 := rfl
  have h := displayCount_mono (nV := 2 * E.charge.k + E.charge.pairCount + 33)
    (nV' := 2 * 864504 + 2593445 + 33) (nP := E.charge.pairCount + 23) (nP' := 2593445 + 23)
    (k := E.charge.k) (k' := 864504) (by omega) (by omega) (by omega)
  unfold FourPortPrice.Representation.priceDisplays
  refine h.trans ?_
  norm_num [displayCount, Nat.ceilDiv_eq_add_pred_div]

/-- A c.e. set of quadruples has a representation whose charged representation admits `d = 40`. -/
theorem exists_representation_admissibleDim_forty
    {W : Set (Fin 4 → ℕ)} (hW : REPred (· ∈ W)) :
    ∃ E : Representation, E.Represents W ∧ AdmissibleDim 40 E.charge.priceDisplays := by
  obtain ⟨E, hE, hk, hN⟩ := exists_representation_fiftyFive hW
  exact ⟨E, hE, admissibleDim_forty ((priceDisplays_charge_le hk hN).trans (by norm_num))⟩

end Wildness

end PosetLaws.Undecidability
