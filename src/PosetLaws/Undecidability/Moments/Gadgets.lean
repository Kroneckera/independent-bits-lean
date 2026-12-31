/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.ListPieces
public import PosetLaws.Tools.Probability.FactorReplacement
public import PosetLaws.Undecidability.Moments.Basic
public import PosetLaws.Undecidability.Moments.Incidence

/-!
# The mask-correction gadgets

The moment polynomials of the multi-affine mask correction (GUIDE.md §10.6), on `2d` functions
`F₁, …, F_d, G₁, …, G_d`, indexed by `Fin (d + d)` (`F i` is index `castAdd d i`, `G i` is
`natAdd d i`).

The block `pairBlock A B` is the product of the `F`'s over `A` and the `G`'s over `B`. From a
point `K` of the moment coordinates on `Cube (d + d)` we read the quantities
`g_i = k_{G_i}` (`gK`), `h_i = k_{F_i G_i}` (`hK`),
`u_S = k_{F_S} ∏_{i ∈ S} g_i / h_i` (`uK`, the moment `E ∏_{i ∈ S} U_i` of `U_i = F_i g_i / h_i`),
`D_{i,A} = k_{F_i G_i F_A} / h_i ∏_{j ∈ A} g_j / h_j - u_A` (`DK`, the cost
`E[T_i ∏_{j ∈ A} U_j] - u_A` with `T_i = F_i G_i / h_i`), and `R = replaceBound D` (`RK`).

Multiplied by the products of the `h`'s of their indices, these quantities are integer moment
polynomials: `uNum S`, `dNum i A` and `rNum S` evaluate to `u_S ∏_{S} h`, `D_{i,A} ∏_{iA} h` and
`R_S ∏_S h` (`eval_uNum`, `eval_dNum`, `eval_rNum`), and every monomial of each of them contains
every index of `F_S` and of `G_S` exactly once (`hasIncidence_uNum`, ..., incidence vector
`pairCount S`). The partition gadget `partGadget S T` and the incidence-two gadget
`incGadget S T` fill the missing indices with the two-element blocks `F_i G_i`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Tools

variable {d n : ℕ}

/-! ### Blocks -/

/-- The block `F_A G_B`: the indices `castAdd d i`, `i ∈ A`, and `natAdd d i`, `i ∈ B`. -/
def pairBlock (A B : Finset (Fin d)) : Cube (d + d) :=
  Fin.append (fun i => decide (i ∈ A)) fun i => decide (i ∈ B)

/-- The incidence vector of the indices `F_A` and `G_A`. -/
def pairCount (A : Finset (Fin d)) : Fin (d + d) → ℕ :=
  Fin.append (fun i => if i ∈ A then 1 else 0) fun i => if i ∈ A then 1 else 0

/-- The block `F_A G_B` as a list of factors, omitted when empty. -/
def optBlock (A B : Finset (Fin d)) : List (Cube (d + d)) :=
  if A = ∅ ∧ B = ∅ then [] else [pairBlock A B]

/-- The singleton blocks `G_i`, `i ∈ A`. -/
def gSingles (A : Finset (Fin d)) : List (Cube (d + d)) :=
  A.sort.map fun i => pairBlock ∅ {i}

/-! ### The gadget polynomials -/

/-- The single monomial `k_{F_i G_i}`. -/
def hX (i : Fin d) : MomentPoly (d + d) :=
  [(1, [pairBlock {i} {i}])]

/-- The single monomial `∏_{i ∈ A} k_{F_i G_i}`. -/
def hProd (A : Finset (Fin d)) : MomentPoly (d + d) :=
  [(1, A.sort.map fun i => pairBlock {i} {i})]

/-- `u_S ∏_{i ∈ S} h_i = k_{F_S} ∏_{i ∈ S} k_{G_i}`. -/
def uNum (S : Finset (Fin d)) : MomentPoly (d + d) :=
  [(1, optBlock S ∅ ++ gSingles S)]

/-- `E[T_i ∏_{j ∈ A} U_j] h_i ∏_{j ∈ A} h_j = k_{F_i G_i F_A} ∏_{j ∈ A} k_{G_j}`. -/
def tNum (i : Fin d) (A : Finset (Fin d)) : MomentPoly (d + d) :=
  [(1, pairBlock (insert i A) {i} :: gSingles A)]

/-- `D_{i,A} ∏_{j ∈ insert i A} h_j`. -/
def dNum (i : Fin d) (A : Finset (Fin d)) : MomentPoly (d + d) :=
  tNum i A ++ PolyList.smul (-1) ((uNum A).mul (hX i))

/-- The numerator of the replacement bound with an explicit recursion depth. -/
def rNumAux : ℕ → Finset (Fin d) → MomentPoly (d + d)
  | 0, _ => []
  | k + 1, S => S.sort.flatMap fun i => dNum i (S.erase i) ++ (hX i).mul (rNumAux k (S.erase i))

/-- `R_S ∏_{i ∈ S} h_i`, by the recursion `R_S = ∑_{i ∈ S} (D_{i, S \ i} + R_{S \ i})`. -/
def rNum (S : Finset (Fin d)) : MomentPoly (d + d) :=
  rNumAux S.card S

theorem rNum_eq (S : Finset (Fin d)) :
    rNum S = S.sort.flatMap fun i => dNum i (S.erase i) ++ (hX i).mul (rNum (S.erase i)) := by
  unfold rNum
  rcases h : S.card with _ | k
  · rw [card_eq_zero.1 h]
    simp [rNumAux]
  · refine List.flatMap_congr fun i hi => ?_
    rw [card_erase_of_mem ((S.mem_sort _).1 hi), h, Nat.add_sub_cancel]

/-- The partition gadget: `u_S u_T` times the `h`'s of the indices outside `S ∪ T`. -/
def partGadget (S T : Finset (Fin d)) : MomentPoly (d + d) :=
  ((uNum S).mul (uNum T)).mul (hProd (univ \ (S ∪ T)))

/-- The partition error gadget: `R_S u_T + u_S R_T` times the `h`'s outside `S ∪ T`. -/
def partGadgetErr (S T : Finset (Fin d)) : MomentPoly (d + d) :=
  ((rNum S).mul (uNum T) ++ (uNum S).mul (rNum T)).mul (hProd (univ \ (S ∪ T)))

/-- The incidence-two gadget: `u_S ∏_{i ∉ S} h_i · u_T ∏_{i ∉ T} h_i`. -/
def incGadget (S T : Finset (Fin d)) : MomentPoly (d + d) :=
  ((uNum S).mul (hProd (univ \ S))).mul ((uNum T).mul (hProd (univ \ T)))

/-- The incidence-two error gadget. -/
def incGadgetErr (S T : Finset (Fin d)) : MomentPoly (d + d) :=
  ((rNum S).mul (hProd (univ \ S))).mul ((uNum T).mul (hProd (univ \ T))) ++
    ((uNum S).mul (hProd (univ \ S))).mul ((rNum T).mul (hProd (univ \ T)))

/-! ### The quantities read from a moment point -/

/-- `g_i = k_{G_i}`. -/
def gK (K : Cube (d + d) → ℝ) (i : Fin d) : ℝ :=
  K (pairBlock ∅ {i})

/-- `h_i = k_{F_i G_i}`. -/
def hK (K : Cube (d + d) → ℝ) (i : Fin d) : ℝ :=
  K (pairBlock {i} {i})

/-- `u_S = k_{F_S} ∏_{i ∈ S} g_i / h_i`. -/
noncomputable def uK (K : Cube (d + d) → ℝ) (S : Finset (Fin d)) : ℝ :=
  K (pairBlock S ∅) * ∏ i ∈ S, gK K i / hK K i

/-- `D_{i,A} = k_{F_i G_i F_A} / h_i ∏_{j ∈ A} g_j / h_j - u_A`. -/
noncomputable def DK (K : Cube (d + d) → ℝ) (i : Fin d) (A : Finset (Fin d)) : ℝ :=
  K (pairBlock (insert i A) {i}) / hK K i * ∏ j ∈ A, gK K j / hK K j - uK K A

/-- `R = replaceBound D`. -/
noncomputable def RK (K : Cube (d + d) → ℝ) : Finset (Fin d) → ℝ :=
  replaceBound (DK K)

/-- The moment of a block `F_A G_B` of the functions `Fin.append F G`. -/
theorem momentOf_append_pairBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (F G : Fin d → (ι → Bool) → ℝ) (A B : Finset (Fin d)) :
    momentOf q (Fin.append F G) (pairBlock A B) =
      bernExp q (fun x => (∏ i ∈ A, F i x) * ∏ i ∈ B, G i x) := by
  unfold momentOf
  refine bernExp_congr q fun x => ?_
  unfold pairBlock
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, decide_eq_true_eq, Finset.prod_ite_mem,
    Finset.univ_inter]

/-! ### Values -/

section Values

variable {K : Cube (d + d) → ℝ}

theorem pairBlock_empty_empty : pairBlock (∅ : Finset (Fin d)) ∅ = ⊥ := by
  funext i
  unfold pairBlock Fin.append Fin.addCases
  split <;> simp

theorem eval_hX (i : Fin d) : (hX i).eval K = hK K i := by
  simp [hX, hK, PolyList.eval_cons]

theorem eval_hProd (A : Finset (Fin d)) : (hProd A).eval K = ∏ i ∈ A, hK K i := by
  simp only [hProd, PolyList.eval_cons, PolyList.eval_nil, add_zero, Int.cast_one, one_mul,
    List.map_map, Function.comp_def, hK, Finset.prod_map_sort]

/-- The value of the list of singleton blocks `G_i`, `i ∈ A`, is `∏_{i ∈ A} g_i`. -/
theorem eval_gSingles_prod (A : Finset (Fin d)) :
    ((gSingles A).map K).prod = ∏ i ∈ A, gK K i := by
  simp only [gSingles, List.map_map, Function.comp_def, gK, Finset.prod_map_sort]

theorem eval_uNum (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) (S : Finset (Fin d)) :
    (uNum S).eval K = uK K S * ∏ i ∈ S, hK K i := by
  have hopt : ((optBlock S ∅).map K).prod = K (pairBlock S ∅) := by
    by_cases hS : S = ∅
    · subst hS
      simp [optBlock, pairBlock_empty_empty, hK1]
    · simp [optBlock, hS]
  have hprod : (∏ i ∈ S, hK K i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hh i
  rw [uNum, PolyList.eval_cons, PolyList.eval_nil, add_zero, Int.cast_one, one_mul,
    List.map_append, List.prod_append, hopt, eval_gSingles_prod, uK, Finset.prod_div_distrib,
    mul_assoc, div_mul_cancel₀ _ hprod]

theorem eval_dNum (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) {i : Fin d} {A : Finset (Fin d)}
    (hi : i ∉ A) : (dNum i A).eval K = DK K i A * ∏ j ∈ insert i A, hK K j := by
  have hA : (∏ i ∈ A, hK K i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hh j
  have hi0 : hK K i ≠ 0 := hh i
  rw [Finset.prod_insert hi]
  simp only [dNum, tNum, DK, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_mul,
    PolyList.eval_cons, PolyList.eval_nil, add_zero, Int.cast_one, one_mul, List.map_cons,
    List.prod_cons, eval_gSingles_prod, eval_uNum hK1 hh, eval_hX, Int.cast_neg]
  rw [Finset.prod_div_distrib]
  field_simp
  ring

theorem eval_rNum (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) (S : Finset (Fin d)) :
    (rNum S).eval K = RK K S * ∏ i ∈ S, hK K i := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have key : RK K S = ∑ i ∈ S, (DK K i (S.erase i) + RK K (S.erase i)) :=
      replaceBound_eq (DK K) S
    rw [rNum_eq, PolyList.eval_flatMap, Finset.sum_map_sort, key, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [PolyList.eval_append, eval_dNum hK1 hh (Finset.notMem_erase i S), PolyList.eval_mul,
      eval_hX, ih _ (Finset.erase_ssubset hi), Finset.insert_erase hi]
    rw [← Finset.mul_prod_erase S (hK K) hi]
    ring

theorem eval_partGadget (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) {S T : Finset (Fin d)}
    (hST : Disjoint S T) :
    (partGadget S T).eval K = (∏ i, hK K i) * (uK K S * uK K T) := by
  have hsplit := Finset.prod_sdiff (f := hK K) (Finset.subset_univ (S ∪ T))
  rw [Finset.prod_union hST] at hsplit
  unfold partGadget
  rw [PolyList.eval_mul, PolyList.eval_mul, eval_hProd, eval_uNum hK1 hh,
    eval_uNum hK1 hh]
  linear_combination (uK K S * uK K T) * hsplit

theorem eval_partGadgetErr (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) {S T : Finset (Fin d)}
    (hST : Disjoint S T) :
    (partGadgetErr S T).eval K = (∏ i, hK K i) * (RK K S * uK K T + uK K S * RK K T) := by
  have hsplit := Finset.prod_sdiff (f := hK K) (Finset.subset_univ (S ∪ T))
  rw [Finset.prod_union hST] at hsplit
  unfold partGadgetErr
  rw [PolyList.eval_mul, PolyList.eval_append, PolyList.eval_mul, PolyList.eval_mul,
    eval_hProd, eval_uNum hK1 hh, eval_uNum hK1 hh, eval_rNum hK1 hh, eval_rNum hK1 hh]
  linear_combination (RK K S * uK K T + uK K S * RK K T) * hsplit

theorem eval_incGadget (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) (S T : Finset (Fin d)) :
    (incGadget S T).eval K = (∏ i, hK K i) ^ 2 * (uK K S * uK K T) := by
  have hS : (∏ j ∈ univ \ S, hK K j) * ∏ j ∈ S, hK K j = ∏ j, hK K j :=
    Finset.prod_sdiff (Finset.subset_univ S)
  have hT : (∏ j ∈ univ \ T, hK K j) * ∏ j ∈ T, hK K j = ∏ j, hK K j :=
    Finset.prod_sdiff (Finset.subset_univ T)
  unfold incGadget
  rw [PolyList.eval_mul, PolyList.eval_mul, PolyList.eval_mul, eval_hProd, eval_hProd,
    eval_uNum hK1 hh, eval_uNum hK1 hh]
  linear_combination (uK K S * uK K T * ((∏ j ∈ T, hK K j) * ∏ j ∈ univ \ T, hK K j)) * hS
    + (uK K S * uK K T * ∏ j, hK K j) * hT

theorem eval_incGadgetErr (hK1 : K ⊥ = 1) (hh : ∀ i, hK K i ≠ 0) (S T : Finset (Fin d)) :
    (incGadgetErr S T).eval K = (∏ i, hK K i) ^ 2 * (RK K S * uK K T + uK K S * RK K T) := by
  have hS : (∏ j ∈ univ \ S, hK K j) * ∏ j ∈ S, hK K j = ∏ j, hK K j :=
    Finset.prod_sdiff (Finset.subset_univ S)
  have hT : (∏ j ∈ univ \ T, hK K j) * ∏ j ∈ T, hK K j = ∏ j, hK K j :=
    Finset.prod_sdiff (Finset.subset_univ T)
  unfold incGadgetErr
  rw [PolyList.eval_append, PolyList.eval_mul, PolyList.eval_mul, PolyList.eval_mul,
    PolyList.eval_mul, PolyList.eval_mul, PolyList.eval_mul, eval_hProd, eval_hProd,
    eval_uNum hK1 hh, eval_uNum hK1 hh, eval_rNum hK1 hh, eval_rNum hK1 hh]
  linear_combination (RK K S * uK K T + uK K S * RK K T) *
    (((∏ j ∈ T, hK K j) * ∏ j ∈ univ \ T, hK K j) * hS + (∏ j, hK K j) * hT)

end Values

/-! ### Incidence -/

/-- A single monomial `c · ∏ L` has incidence `r` when its factors are nonempty and the counts
of the indices match `r`. -/
theorem hasIncidence_single {m : ℕ} (r : Fin m → ℕ) (c : ℤ) (L : List (Cube m))
    (hne : ∀ S ∈ L, ∃ i, S i = true) (hc : ∀ i, L.countP (· i) = r i) :
    PolyList.HasIncidence r [(c, L)] := by
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  exact ⟨hne, hc⟩

/-- The value of a block at a coordinate of the first copy. -/
theorem pairBlock_castAdd (A B : Finset (Fin d)) (i : Fin d) :
    pairBlock A B (Fin.castAdd d i) = decide (i ∈ A) := by
  simp [pairBlock]

/-- The value of a block at a coordinate of the second copy. -/
theorem pairBlock_addNat (A B : Finset (Fin d)) (i : Fin d) :
    pairBlock A B (i.addNat d) = decide (i ∈ B) := by
  rw [← Fin.natAdd_eq_addNat]
  simp only [pairBlock, Fin.append_right]

/-- The incidence vector at a coordinate of the first copy. -/
theorem pairCount_castAdd (A : Finset (Fin d)) (i : Fin d) :
    pairCount A (Fin.castAdd d i) = if i ∈ A then 1 else 0 := by
  simp [pairCount]

/-- The incidence vector at a coordinate of the second copy. -/
theorem pairCount_addNat (A : Finset (Fin d)) (i : Fin d) :
    pairCount A (i.addNat d) = if i ∈ A then 1 else 0 := by
  rw [← Fin.natAdd_eq_addNat]
  simp only [pairCount, Fin.append_right]

/-- Counting a fixed index in the finite set `A`, listed. -/
theorem countP_sort_decide (A : Finset (Fin d)) (k : Fin d) :
    A.sort.countP (fun i => decide (k = i)) = if k ∈ A then 1 else 0 := by
  have h : A.sort.countP (fun i => decide (k = i)) = A.sort.count k := by
    rw [List.count_eq_countP]
    exact List.countP_congr fun i _ => by simp only [beq_iff_eq, decide_eq_true_eq]; exact eq_comm
  split_ifs with hk
  · rw [h, List.count_eq_one_of_mem (A.sort_nodup _) ((A.mem_sort _).2 hk)]
  · rw [h, List.count_eq_zero_of_not_mem (mt (A.mem_sort _).1 hk)]

/-- A block of the list `gSingles A` is nonempty. -/
theorem exists_true_of_mem_gSingles (A : Finset (Fin d)) {S : Cube (d + d)}
    (hS : S ∈ gSingles A) : ∃ i, S i = true := by
  unfold gSingles at hS
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
  exact ⟨Fin.natAdd d i, by simp [pairBlock_addNat]⟩

/-- A nonempty block `F_A G_B` has a `true` entry. -/
theorem exists_true_pairBlock (A B : Finset (Fin d)) (h : ¬(A = ∅ ∧ B = ∅)) :
    ∃ i, pairBlock A B i = true := by
  rcases not_and_or.1 h with h | h
  · obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.1 h
    exact ⟨Fin.castAdd d k, by simp [pairBlock_castAdd, hk]⟩
  · obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.1 h
    exact ⟨Fin.natAdd d k, by simp [pairBlock_addNat, hk]⟩

/-- A block of the list `optBlock A B` is nonempty. -/
theorem exists_true_of_mem_optBlock (A B : Finset (Fin d)) {S : Cube (d + d)}
    (hS : S ∈ optBlock A B) : ∃ i, S i = true := by
  unfold optBlock at hS
  split_ifs at hS with h
  · simp at hS
  · rw [List.mem_singleton] at hS
    subst hS
    exact exists_true_pairBlock A B h

theorem pairCount_union {S T : Finset (Fin d)} (hST : Disjoint S T) :
    pairCount (S ∪ T) = pairCount S + pairCount T := by
  have key : ∀ k : Fin d, (if k ∈ S ∪ T then 1 else 0) =
      (if k ∈ S then 1 else 0) + (if k ∈ T then 1 else 0) := by
    intro k
    by_cases h1 : k ∈ S
    · have h2 : k ∉ T := Finset.disjoint_left.1 hST h1
      simp [h1, h2]
    · by_cases h2 : k ∈ T <;> simp [h1, h2]
  funext j
  induction j using Fin.addCases with
  | left k => simp only [Pi.add_apply, pairCount_castAdd]; exact key k
  | right k => simp only [Pi.add_apply, Fin.natAdd_eq_addNat, pairCount_addNat]; exact key k

theorem pairCount_univ : pairCount (univ : Finset (Fin d)) = fun _ => 1 := by
  funext j
  induction j using Fin.addCases with
  | left k => simp [pairCount_castAdd]
  | right k => simp [pairCount_addNat]

theorem hasIncidence_hX (i : Fin d) : (hX i).HasIncidence (pairCount {i}) := by
  unfold hX
  refine hasIncidence_single _ _ _ ?_ ?_
  · intro S hS
    rw [List.mem_singleton] at hS
    exact ⟨Fin.castAdd d i, by simp [hS, pairBlock_castAdd]⟩
  · intro j
    induction j using Fin.addCases with
    | left k => simp [pairBlock_castAdd, pairCount_castAdd]
    | right k => simp [pairBlock_addNat, pairCount_addNat]

theorem hasIncidence_hProd (A : Finset (Fin d)) : (hProd A).HasIncidence (pairCount A) := by
  unfold hProd
  refine hasIncidence_single _ _ _ ?_ ?_
  · intro S hS
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
    exact ⟨Fin.castAdd d i, by simp [pairBlock_castAdd]⟩
  · intro j
    induction j using Fin.addCases with
    | left k =>
      simp [List.countP_map, Function.comp_def, pairBlock_castAdd, pairCount_castAdd,
        countP_sort_decide]
    | right k =>
      simp [List.countP_map, Function.comp_def, pairBlock_addNat, pairCount_addNat,
        countP_sort_decide]

theorem hasIncidence_uNum (S : Finset (Fin d)) : (uNum S).HasIncidence (pairCount S) := by
  unfold uNum
  refine hasIncidence_single _ _ _ ?_ ?_
  · intro T hT
    rcases List.mem_append.1 hT with hT | hT
    · exact exists_true_of_mem_optBlock S ∅ hT
    · exact exists_true_of_mem_gSingles S hT
  · intro j
    induction j using Fin.addCases with
    | left k =>
      by_cases hS : S = ∅ <;>
        simp [optBlock, gSingles, hS, pairBlock_castAdd, pairCount_castAdd, List.countP_map,
          Function.comp_def, List.countP_cons]
    | right k =>
      by_cases hS : S = ∅ <;>
        simp [optBlock, gSingles, hS, pairBlock_addNat, pairCount_addNat,
          List.countP_map, Function.comp_def, countP_sort_decide]

theorem hasIncidence_tNum {i : Fin d} {A : Finset (Fin d)} (hi : i ∉ A) :
    (tNum i A).HasIncidence (pairCount (insert i A)) := by
  unfold tNum
  refine hasIncidence_single _ _ _ ?_ ?_
  · intro T hT
    rcases List.mem_cons.1 hT with hT | hT
    · exact ⟨Fin.castAdd d i, by simp [hT, pairBlock_castAdd]⟩
    · exact exists_true_of_mem_gSingles A hT
  · intro j
    induction j using Fin.addCases with
    | left k =>
      simp [gSingles, pairBlock_castAdd, pairCount_castAdd, List.countP_cons, List.countP_map,
        Function.comp_def]
    | right k =>
      by_cases hk : k = i
      · subst hk
        simp [gSingles, hi, pairBlock_addNat, pairCount_addNat,
          List.countP_map, Function.comp_def, countP_sort_decide]
      · simp [gSingles, hk, pairBlock_addNat, pairCount_addNat,
          List.countP_map, Function.comp_def, countP_sort_decide]

theorem hasIncidence_dNum {i : Fin d} {A : Finset (Fin d)} (hi : i ∉ A) :
    (dNum i A).HasIncidence (pairCount (insert i A)) := by
  have hr : pairCount (insert i A) = pairCount A + pairCount {i} := by
    rw [Finset.insert_eq, pairCount_union (Finset.disjoint_singleton_left.2 hi)]
    exact add_comm _ _
  have hs := PolyList.HasIncidence.smul
    (PolyList.HasIncidence.mul (hasIncidence_uNum A) (hasIncidence_hX i)) (-1)
  rw [← hr] at hs
  unfold dNum
  exact PolyList.HasIncidence.append (hasIncidence_tNum hi) hs

theorem hasIncidence_rNum (S : Finset (Fin d)) : (rNum S).HasIncidence (pairCount S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [rNum_eq]
    refine PolyList.HasIncidence.flatMap fun i hi => ?_
    have hiS : i ∈ S := (S.mem_sort _).1 hi
    have hsplit : pairCount S = pairCount {i} + pairCount (S.erase i) := by
      rw [← pairCount_union (Finset.disjoint_singleton_left.2 (Finset.notMem_erase i S)),
        ← Finset.insert_eq, Finset.insert_erase hiS]
    refine PolyList.HasIncidence.append ?_ ?_
    · have h1 := hasIncidence_dNum (Finset.notMem_erase i S)
      rw [Finset.insert_erase hiS] at h1
      exact h1
    · have h2 := PolyList.HasIncidence.mul (hasIncidence_hX i)
        (ih (S.erase i) (Finset.erase_ssubset hiS))
      rw [← hsplit] at h2
      exact h2

/-- The incidence vectors of `S`, `T` and the complement of `S ∪ T` add to `1`. -/
theorem pairCount_partition {S T : Finset (Fin d)} (hST : Disjoint S T) :
    pairCount S + pairCount T + pairCount (univ \ (S ∪ T)) = fun _ => 1 := by
  calc pairCount S + pairCount T + pairCount (univ \ (S ∪ T))
      = pairCount (S ∪ T) + pairCount (univ \ (S ∪ T)) := by rw [pairCount_union hST]
    _ = pairCount (univ : Finset (Fin d)) := by
      rw [← pairCount_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_univ _)]
    _ = fun _ => 1 := pairCount_univ

/-- The incidence vectors of `S` and of its complement add to `1`. -/
theorem pairCount_add_compl (S : Finset (Fin d)) :
    pairCount S + pairCount (univ \ S) = fun _ => 1 := by
  calc pairCount S + pairCount (univ \ S) = pairCount (S ∪ (univ \ S)) :=
        (pairCount_union Finset.disjoint_sdiff).symm
    _ = pairCount (univ : Finset (Fin d)) := by rw [Finset.union_sdiff_of_subset (subset_univ S)]
    _ = fun _ => 1 := pairCount_univ

/-- The incidence vectors of `S`, of its complement, of `T` and of its complement add to `2`. -/
theorem pairCount_add_compl_add (S T : Finset (Fin d)) :
    pairCount S + pairCount (univ \ S) + (pairCount T + pairCount (univ \ T)) = fun _ => 2 := by
  rw [pairCount_add_compl S, pairCount_add_compl T]
  funext j
  rfl

theorem isPartition_partGadget {S T : Finset (Fin d)} (hST : Disjoint S T) :
    (partGadget S T).IsPartition := by
  have h := PolyList.HasIncidence.mul
    (PolyList.HasIncidence.mul (hasIncidence_uNum S) (hasIncidence_uNum T))
    (hasIncidence_hProd (univ \ (S ∪ T)))
  rw [pairCount_partition hST] at h
  exact (PolyList.isPartition_iff_hasIncidence _).2 h

theorem isPartition_partGadgetErr {S T : Finset (Fin d)} (hST : Disjoint S T) :
    (partGadgetErr S T).IsPartition := by
  have hA : ((rNum S).mul (uNum T) ++ (uNum S).mul (rNum T)).HasIncidence
      (pairCount S + pairCount T) :=
    PolyList.HasIncidence.append
      (PolyList.HasIncidence.mul (hasIncidence_rNum S) (hasIncidence_uNum T))
      (PolyList.HasIncidence.mul (hasIncidence_uNum S) (hasIncidence_rNum T))
  have h := PolyList.HasIncidence.mul hA (hasIncidence_hProd (univ \ (S ∪ T)))
  rw [pairCount_partition hST] at h
  exact (PolyList.isPartition_iff_hasIncidence _).2 h

theorem hasIncidence_incGadget (S T : Finset (Fin d)) :
    (incGadget S T).HasIncidence fun _ => 2 := by
  have h := PolyList.HasIncidence.mul
    (PolyList.HasIncidence.mul (hasIncidence_uNum S) (hasIncidence_hProd (univ \ S)))
    (PolyList.HasIncidence.mul (hasIncidence_uNum T) (hasIncidence_hProd (univ \ T)))
  rwa [pairCount_add_compl_add] at h

theorem hasIncidence_incGadgetErr (S T : Finset (Fin d)) :
    (incGadgetErr S T).HasIncidence fun _ => 2 := by
  have hA := PolyList.HasIncidence.mul
    (PolyList.HasIncidence.mul (hasIncidence_rNum S) (hasIncidence_hProd (univ \ S)))
    (PolyList.HasIncidence.mul (hasIncidence_uNum T) (hasIncidence_hProd (univ \ T)))
  have hB := PolyList.HasIncidence.mul
    (PolyList.HasIncidence.mul (hasIncidence_uNum S) (hasIncidence_hProd (univ \ S)))
    (PolyList.HasIncidence.mul (hasIncidence_rNum T) (hasIncidence_hProd (univ \ T)))
  rw [pairCount_add_compl_add] at hA hB
  exact PolyList.HasIncidence.append hA hB

end PosetLaws.Undecidability
