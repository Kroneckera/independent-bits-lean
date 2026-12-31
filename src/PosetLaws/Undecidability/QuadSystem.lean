/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.GetD

/-!
# Systems of quadratic equations over the natural numbers, as syntax

Outline: GUIDE.md §6.3.

A `QuadEq` is an equation `∑ c · n i · n j + ∑ c · n i + c₀ = 0` with integer coefficients in
the unknowns `n 0, n 1, …`, given by its lists of quadratic terms `(c, i, j)` and linear terms
`(c, i)` and its constant; a `QuadSystem` is a list of them. `Soluble` asks for a solution in
natural numbers. `Small` is the size bound of the register compiler: unknowns below `475` and
at most `455` quadratic term occurrences in all (`small_iff`). It is the interface between the
register compiler (`Registers`) and the display construction (`QuadValidity/Construction`); the
two are put together in `Explicit/Cube`.

The basic API: the value of an equation at real unknowns (`QuadEq.evalR`, the integer value at
natural unknowns), a system holds at a point (`QuadSystem.Holds`), the bound on its unknowns
(`VarsLT`) and its count of quadratic terms (`products`), renaming of the unknowns, and
gadgets. A gadget is a system on local unknowns whose first unknowns are its inputs;
`assemble` places a list of gadgets after `N` main unknowns, each input read from a main
unknown and each gadget's own unknowns in a fresh block. `soluble_append_assemble`: the main
system together with the placed gadgets is soluble exactly when the main system holds at some
point at which every gadget holds at its inputs (`QuadSystem.HoldsAt`). The counts of `Small`
add up along the placement (`varsLT_append_assemble`, `products_append_assemble`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- A quadratic equation with integer coefficients in the unknowns `n 0, n 1, …`: quadratic terms
`(c, i, j)` for `c · n i · n j`, linear terms `(c, i)` for `c · n i`, and a constant. -/
abbrev QuadEq : Type := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ) × ℤ

/-- A finite system of quadratic equations. -/
abbrev QuadSystem : Type := List QuadEq

/-- The value of the left side of an equation at `n : ℕ → ℤ`. -/
def QuadEq.eval (q : QuadEq) (n : ℕ → ℤ) : ℤ :=
  (q.1.map fun t => t.1 * n t.2.1 * n t.2.2).sum + (q.2.1.map fun t => t.1 * n t.2).sum + q.2.2

/-- The system has a solution in natural numbers. -/
def QuadSystem.Soluble (S : QuadSystem) : Prop :=
  ∃ n : ℕ → ℕ, ∀ q ∈ S, q.eval (fun i => (n i : ℤ)) = 0

/-- The size bound of the register compiler: every unknown has index below `475`, and there are
at most `455` quadratic term occurrences in all equations together. -/
def QuadSystem.Small (S : QuadSystem) : Prop :=
  (∀ q ∈ S, (∀ t ∈ q.1, t.2.1 < 475 ∧ t.2.2 < 475) ∧ ∀ t ∈ q.2.1, t.2 < 475) ∧
    (S.map fun q => q.1.length).sum ≤ 455

/-- An equation `a = b` in natural numbers, written as the integer equation `e = 0` with
`e = a - b`. With `e` the value of a `QuadEq`, this turns a system holding at a natural point into
equations in natural numbers (`by push_cast; ring` proves the hypothesis). -/
theorem eq_zero_iff_of_eq_natCast_sub {e : ℤ} {a b : ℕ} (h : e = a - b) : e = 0 ↔ a = b := by
  omega

/-- The value of an equation depends only on the unknowns that occur in it. -/
theorem QuadEq.eval_congr {q : QuadEq} {n n' : ℕ → ℤ}
    (h₁ : ∀ t ∈ q.1, n t.2.1 = n' t.2.1 ∧ n t.2.2 = n' t.2.2) (h₂ : ∀ t ∈ q.2.1, n t.2 = n' t.2) :
    q.eval n = q.eval n' := by
  have e₁ : (q.1.map fun t => t.1 * n t.2.1 * n t.2.2) =
      q.1.map fun t => t.1 * n' t.2.1 * n' t.2.2 :=
    List.map_congr_left fun t ht => by rw [(h₁ t ht).1, (h₁ t ht).2]
  have e₂ : (q.2.1.map fun t => t.1 * n t.2) = q.2.1.map fun t => t.1 * n' t.2 :=
    List.map_congr_left fun t ht => by rw [h₂ t ht]
  rw [QuadEq.eval, QuadEq.eval, e₁, e₂]

/-- Renaming the unknowns of an equation: `n i` becomes `n (σ i)`. -/
def QuadEq.rename (σ : ℕ → ℕ) (q : QuadEq) : QuadEq :=
  (q.1.map fun t => (t.1, σ t.2.1, σ t.2.2), q.2.1.map fun t => (t.1, σ t.2), q.2.2)

theorem QuadEq.eval_rename (σ : ℕ → ℕ) (q : QuadEq) (n : ℕ → ℤ) :
    (q.rename σ).eval n = q.eval (n ∘ σ) := by
  simp [QuadEq.rename, QuadEq.eval, Function.comp_def]

/-- The value of the left side of an equation at real unknowns. -/
noncomputable def QuadEq.evalR (q : QuadEq) (u : ℕ → ℝ) : ℝ :=
  (q.1.map fun t => (t.1 : ℝ) * u t.2.1 * u t.2.2).sum +
    (q.2.1.map fun t => (t.1 : ℝ) * u t.2).sum + q.2.2

/-- At natural unknowns the real value of an equation is its integer value. -/
theorem QuadEq.evalR_natCast (q : QuadEq) (n : ℕ → ℕ) :
    q.evalR (fun i => (n i : ℝ)) = q.eval fun i => (n i : ℤ) := by
  simp [QuadEq.evalR, QuadEq.eval, Int.cast_list_sum, List.map_map, Function.comp_def]

namespace QuadSystem

/-! ### Truth at a point, unknowns and size -/

/-- Every equation of `S` vanishes at the natural point `n`. -/
def Holds (S : QuadSystem) (n : ℕ → ℕ) : Prop :=
  ∀ q ∈ S, q.eval (fun i => (n i : ℤ)) = 0

theorem soluble_iff_exists_holds (S : QuadSystem) : S.Soluble ↔ ∃ n, S.Holds n := Iff.rfl

theorem holds_append (S T : QuadSystem) (n : ℕ → ℕ) :
    Holds (S ++ T) n ↔ S.Holds n ∧ T.Holds n := by
  simp only [Holds, List.forall_mem_append]

/-- Every unknown occurring in `S` has index below `N`. -/
def VarsLT (S : QuadSystem) (N : ℕ) : Prop :=
  ∀ q ∈ S, (∀ t ∈ q.1, t.2.1 < N ∧ t.2.2 < N) ∧ ∀ t ∈ q.2.1, t.2 < N

instance (S : QuadSystem) (N : ℕ) : Decidable (S.VarsLT N) := by
  unfold VarsLT; infer_instance

/-- The number of quadratic term occurrences in `S`. -/
def products (S : QuadSystem) : ℕ :=
  (S.map fun q => q.1.length).sum

theorem small_iff (S : QuadSystem) : S.Small ↔ S.VarsLT 475 ∧ S.products ≤ 455 := Iff.rfl

theorem VarsLT.mono {S : QuadSystem} {N N' : ℕ} (h : S.VarsLT N) (hN : N ≤ N') :
    S.VarsLT N' := fun q hq =>
  ⟨fun t ht => ⟨((h q hq).1 t ht).1.trans_le hN, ((h q hq).1 t ht).2.trans_le hN⟩,
    fun t ht => ((h q hq).2 t ht).trans_le hN⟩

theorem varsLT_append {S T : QuadSystem} {N : ℕ} :
    (S ++ T).VarsLT N ↔ S.VarsLT N ∧ T.VarsLT N := by
  simp only [VarsLT, List.forall_mem_append]

theorem products_append (S T : QuadSystem) : (S ++ T).products = S.products + T.products := by
  simp [products]

/-- The truth of `S` depends only on the values of the unknowns below a bound on its indices. -/
theorem holds_congr {S : QuadSystem} {N : ℕ} (hS : S.VarsLT N) {n n' : ℕ → ℕ}
    (h : ∀ i < N, n i = n' i) : S.Holds n ↔ S.Holds n' := by
  refine forall₂_congr fun q hq => ?_
  rw [QuadEq.eval_congr (n' := fun i => (n' i : ℤ))
    (fun t ht => ⟨by rw [h _ ((hS q hq).1 t ht).1], by rw [h _ ((hS q hq).1 t ht).2]⟩)
    fun t ht => by rw [h _ ((hS q hq).2 t ht)]]

/-! ### Renaming -/

/-- Renaming the unknowns of a system. -/
def rename (σ : ℕ → ℕ) (S : QuadSystem) : QuadSystem :=
  S.map (QuadEq.rename σ)

theorem holds_rename (σ : ℕ → ℕ) (S : QuadSystem) (n : ℕ → ℕ) :
    (S.rename σ).Holds n ↔ S.Holds (n ∘ σ) := by
  simp only [Holds, rename, List.forall_mem_map, QuadEq.eval_rename]
  rfl

theorem products_rename (σ : ℕ → ℕ) (S : QuadSystem) : (S.rename σ).products = S.products := by
  simp [products, rename, QuadEq.rename, Function.comp_def]

theorem varsLT_rename {σ : ℕ → ℕ} {S : QuadSystem} {N N' : ℕ} (hS : S.VarsLT N)
    (hσ : ∀ i < N, σ i < N') : (S.rename σ).VarsLT N' := by
  simp only [VarsLT, rename, QuadEq.rename, List.forall_mem_map]
  exact fun q hq => ⟨fun t ht => ⟨hσ _ ((hS q hq).1 t ht).1, hσ _ ((hS q hq).1 t ht).2⟩,
    fun t ht => hσ _ ((hS q hq).2 t ht)⟩

/-! ### Gadgets -/

/-- The values `x` at the first `x.length` unknowns and `y` at the others. -/
def localVal (x : List ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < x.length then x.getD i 0 else y i

/-- `S` holds with the values `x` at its first `x.length` unknowns, for some values of the
others. -/
def HoldsAt (S : QuadSystem) (x : List ℕ) : Prop :=
  ∃ y : ℕ → ℕ, S.Holds (localVal x y)

/-- The global index of the local unknown `i` of a gadget with inputs `ins` whose own unknowns
start at `base`. -/
def placeIdx (ins : List ℕ) (base i : ℕ) : ℕ :=
  if i < ins.length then ins.getD i 0 else base + (i - ins.length)

/-- Placing gadgets `(S, w, ins)` (a system on `w` local unknowns, the first `ins.length` of them
inputs read at the indices `ins`) one after another, their own unknowns from `base` on. -/
def assemble : ℕ → List (QuadSystem × ℕ × List ℕ) → QuadSystem
  | _, [] => []
  | base, g :: gs => g.1.rename (placeIdx g.2.2 base) ++ assemble (base + (g.2.1 - g.2.2.length)) gs

/-- The number of unknowns used by the gadgets placed from `base` on. -/
def assembleEnd : ℕ → List (QuadSystem × ℕ × List ℕ) → ℕ
  | base, [] => base
  | base, g :: gs => assembleEnd (base + (g.2.1 - g.2.2.length)) gs

/-- The gadgets are well formed for the main unknowns below `N`: each holds on its `w` local
unknowns, has at most `w` inputs, and reads them below `N`. -/
def WellPlaced (N : ℕ) (gs : List (QuadSystem × ℕ × List ℕ)) : Prop :=
  ∀ g ∈ gs, g.1.VarsLT g.2.1 ∧ g.2.2.length ≤ g.2.1 ∧ ∀ i ∈ g.2.2, i < N

theorem WellPlaced.mono {N N' : ℕ} {gs : List (QuadSystem × ℕ × List ℕ)}
    (h : WellPlaced N gs) (hN : N ≤ N') : WellPlaced N' gs := fun g hg =>
  ⟨(h g hg).1, (h g hg).2.1, fun i hi => ((h g hg).2.2 i hi).trans_le hN⟩

theorem getD_mem {ins : List ℕ} {i : ℕ} (hi : i < ins.length) : ins.getD i 0 ∈ ins := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem localVal_map_placeIdx (n : ℕ → ℕ) (ins : List ℕ) (base : ℕ) :
    localVal (ins.map n) (fun i => n (base + (i - ins.length))) =
      fun i => n (placeIdx ins base i) := by
  funext i
  unfold localVal placeIdx
  split_ifs with hi hi' hi' <;> simp_all

theorem assemble_holdsAt (n : ℕ → ℕ) :
    ∀ (base : ℕ) (gs : List (QuadSystem × ℕ × List ℕ)),
      (assemble base gs).Holds n → ∀ g ∈ gs, g.1.HoldsAt (g.2.2.map n)
  | _, [], _, g, hg => absurd hg List.not_mem_nil
  | base, g :: gs, h, g', hg' => by
    rw [assemble, holds_append, holds_rename] at h
    rcases List.mem_cons.1 hg' with rfl | hmem
    · refine ⟨fun i => n (base + (i - g'.2.2.length)), ?_⟩
      rw [localVal_map_placeIdx]
      exact h.1
    · exact assemble_holdsAt n _ gs h.2 g' hmem

theorem exists_holds_assemble :
    ∀ {gs : List (QuadSystem × ℕ × List ℕ)} (N : ℕ) (r : ℕ → ℕ), WellPlaced N gs →
      (∀ g ∈ gs, g.1.HoldsAt (g.2.2.map r)) →
      ∃ n : ℕ → ℕ, (∀ i < N, n i = r i) ∧ (assemble N gs).Holds n
  | [], _, r, _, _ => ⟨r, fun _ _ => rfl, fun q hq => absurd hq List.not_mem_nil⟩
  | g :: gs, N, r, hgs, hH => by
    obtain ⟨hVg, hlen, hinp⟩ := hgs g List.mem_cons_self
    obtain ⟨y, hy⟩ := hH g List.mem_cons_self
    -- the own unknowns of `g` take the values `y` in the block after `N`
    let r' : ℕ → ℕ := fun i => if i < N then r i else y (g.2.2.length + (i - N))
    have hr' : ∀ i < N, r' i = r i := fun i hi => by simp only [r', hi, ↓reduceIte]
    obtain ⟨n, hn, hnH⟩ := exists_holds_assemble (N + (g.2.1 - g.2.2.length)) r'
      (WellPlaced.mono (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (by omega))
      fun g' hg' => by
        rw [List.map_congr_left fun i hi =>
          hr' i ((hgs g' (List.mem_cons_of_mem _ hg')).2.2 i hi)]
        exact hH g' (List.mem_cons_of_mem _ hg')
    refine ⟨n, fun i hi => (hn i (by omega)).trans (hr' i hi), ?_⟩
    rw [assemble, holds_append, holds_rename]
    refine ⟨(holds_congr hVg fun i hi => ?_).2 hy, hnH⟩
    change n (placeIdx g.2.2 N i) = localVal (g.2.2.map r) y i
    unfold placeIdx localVal
    by_cases hil : i < g.2.2.length
    · have hlt := hinp _ (getD_mem hil)
      simp only [hil, List.length_map, ↓reduceIte]
      rw [hn _ (by omega), hr' _ hlt, List.getD_eq_getElem _ _ hil,
        List.getD_eq_getElem _ _ (by simpa using hil), List.getElem_map]
    · simp only [hil, List.length_map, ↓reduceIte]
      rw [hn _ (by omega)]
      simp only [r', show ¬N + (i - g.2.2.length) < N by omega, ↓reduceIte]
      congr 1
      omega

/-- **Assembly.** The main system `main` on the unknowns below `N` together with the gadgets placed
after them is soluble exactly when `main` holds at some `r` at which every gadget holds at its
inputs. -/
theorem soluble_append_assemble {main : QuadSystem} {N : ℕ}
    {gs : List (QuadSystem × ℕ × List ℕ)} (hmain : main.VarsLT N) (hgs : WellPlaced N gs) :
    (main ++ assemble N gs).Soluble ↔
      ∃ r : ℕ → ℕ, main.Holds r ∧ ∀ g ∈ gs, g.1.HoldsAt (g.2.2.map r) := by
  rw [soluble_iff_exists_holds]
  constructor
  · rintro ⟨n, hn⟩
    rw [holds_append] at hn
    exact ⟨n, hn.1, assemble_holdsAt n N gs hn.2⟩
  · rintro ⟨r, hmr, hH⟩
    obtain ⟨n, hn, hnH⟩ := exists_holds_assemble N r hgs hH
    exact ⟨n, (holds_append _ _ _).2 ⟨(holds_congr hmain fun i hi => (hn i hi).symm).1 hmr, hnH⟩⟩

theorem le_assembleEnd :
    ∀ (gs : List (QuadSystem × ℕ × List ℕ)) (base : ℕ), base ≤ assembleEnd base gs
  | [], _ => le_rfl
  | _ :: gs, _ => (Nat.le_add_right _ _).trans (le_assembleEnd gs _)

theorem varsLT_assemble :
    ∀ (gs : List (QuadSystem × ℕ × List ℕ)) (base : ℕ), WellPlaced base gs →
      (assemble base gs).VarsLT (assembleEnd base gs)
  | [], _, _ => fun q hq => absurd hq List.not_mem_nil
  | g :: gs, base, hgs => by
    obtain ⟨hVg, hlen, hinp⟩ := hgs g List.mem_cons_self
    have hle := le_assembleEnd gs (base + (g.2.1 - g.2.2.length))
    rw [assemble, assembleEnd, varsLT_append]
    refine ⟨varsLT_rename hVg fun i hi => ?_, varsLT_assemble gs _
      (WellPlaced.mono (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (by omega))⟩
    unfold placeIdx
    split_ifs with hil
    · have := hinp _ (getD_mem hil)
      omega
    · omega

/-- **Assembly, variables.** The main system and the placed gadgets together use only the unknowns
below `assembleEnd N gs`. -/
theorem varsLT_append_assemble {main : QuadSystem} {N : ℕ}
    {gs : List (QuadSystem × ℕ × List ℕ)} (hmain : main.VarsLT N) (hgs : WellPlaced N gs) :
    (main ++ assemble N gs).VarsLT (assembleEnd N gs) :=
  varsLT_append.2 ⟨hmain.mono (le_assembleEnd gs N), varsLT_assemble gs N hgs⟩

theorem products_assemble :
    ∀ (gs : List (QuadSystem × ℕ × List ℕ)) (base : ℕ),
      (assemble base gs).products = (gs.map fun g => g.1.products).sum
  | [], _ => rfl
  | g :: gs, base => by
    rw [assemble, products_append, products_rename, products_assemble gs, List.map_cons,
      List.sum_cons]

/-- **Assembly, products.** The number of quadratic term occurrences adds up. -/
theorem products_append_assemble (main : QuadSystem) (N : ℕ)
    (gs : List (QuadSystem × ℕ × List ℕ)) :
    (main ++ assemble N gs).products = main.products + (gs.map fun g => g.1.products).sum := by
  rw [products_append, products_assemble gs N]

end QuadSystem

end PosetLaws.Undecidability
