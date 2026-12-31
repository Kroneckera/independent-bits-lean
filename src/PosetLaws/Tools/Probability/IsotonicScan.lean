/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.LinearAlgebra.GreedyScan
public import PosetLaws.Tools.LinearAlgebra.TriangularIndependent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.PiLex

/-!
# The rank scan of comparability rows in an interval of the cube

Mathlib-only tool. Outline: GUIDE.md §6.5, the probabilistic toolbox of the display construction.

Statement in words: let `H` be increasing on the cube `ι → Bool` and `U` an up-set. On an
interval `[b, c]`, scan the rows `x ∈ [b, c]` of the comparability matrix with columns
`y ∈ U ∩ [b, c]` and entries `1_{x ≤ y}`, in the order of decreasing `H` with ties broken
lexicographically, and keep a row when it is outside the span of the earlier rows. Along a tied
cover edge `x < x + j`, keeping `x + j` in the interval with top raised at `j`, or with bottom
raised at `j`, forces keeping `x` in the interval itself. The kept rows in an up-set `G` number
at most `|U ∩ [b, c] ∩ G|`, at least `|U ∩ [b, c] ∩ T|` on an initial segment `T` of the scan,
and at least the number of `x ∈ [b, c] ∩ G` whose reflection `b ⊔ c ⊓ xᶜ` lies in `U` (the
zeta vectors `1_{[x, c]}` of those `x` lie in the column space and are triangular).
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rank scan -/

/-- The comparability row of `x` for the interval with top `c`: the indicator of the columns
`y ∈ U` with `x ≤ y ≤ c`. -/
noncomputable def scanRow (U : Set (ι → Bool)) (c x : ι → Bool) : (ι → Bool) → ℝ :=
  {y | y ∈ U ∧ y ≤ c ∧ x ≤ y}.indicator 1

/-- The scan order: decreasing `H`, ties broken lexicographically. -/
noncomputable def scanKey (H : (ι → Bool) → ℝ) (x : ι → Bool) :
    Lex (ℝᵒᵈ × Lex (Fin (Fintype.card ι) → Bool)) :=
  toLex (OrderDual.toDual (H x), toLex (x ∘ (Fintype.equivFin ι).symm))

/-- The rows of the interval `[b, c]` kept by the rank scan. -/
noncomputable def scanKept (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ) (b c : ι → Bool) :
    Set (ι → Bool) :=
  greedyKept ℝ (scanKey H) (scanRow U c) (Set.Icc b c)

variable {U : Set (ι → Bool)} {H : (ι → Bool) → ℝ}

omit [DecidableEq ι] in
theorem scanKey_injective (H : (ι → Bool) → ℝ) : Injective (scanKey H) := by
  intro x z h
  simp only [scanKey, toLex_inj, Prod.mk.injEq] at h
  funext i
  simpa using congrFun h.2 (Fintype.equivFin ι i)

omit [DecidableEq ι] in
theorem le_of_scanKey_lt {z x : ι → Bool} (h : scanKey H z < scanKey H x) : H x ≤ H z := by
  unfold scanKey at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact (OrderDual.toDual_lt_toDual.1 h).le
  · exact (OrderDual.toDual_inj.1 h).ge

/-- Raising a free bit of a word along a tie moves it later in the scan. -/
theorem scanKey_lt_update {x : ι → Bool} {j : ι} (hx : x j = false)
    (htie : H (update x j true) = H x) : scanKey H x < scanKey H (update x j true) := by
  unfold scanKey
  rw [Prod.Lex.toLex_lt_toLex]
  right
  refine ⟨by rw [htie], ?_⟩
  rw [update_comp_equiv, Equiv.symm_symm]
  exact Pi.lt_toLex_update_self_iff.2 (by simp [hx])

/-- Raising a bit `k` that is `false` in `b` keeps the lexicographic order of `a < b`. -/
theorem toLex_update_true_lt {n : ℕ} {a b : Fin n → Bool} {k : Fin n} (hb : b k = false)
    (h : toLex a < toLex b) : toLex (update a k true) < toLex (update b k true) := by
  obtain ⟨i, hi, hlt⟩ : ∃ i, (∀ m, m < i → a m = b m) ∧ a i < b i := h
  have hik : i ≠ k := by
    rintro rfl
    rw [hb] at hlt
    revert hlt
    cases a i <;> decide
  have key : ∃ i, (∀ m, m < i → update a k true m = update b k true m) ∧
      update a k true i < update b k true i := by
    refine ⟨i, fun m hm => ?_, ?_⟩
    · by_cases hmk : m = k
      · subst hmk
        simp
      · rw [Function.update_of_ne hmk, Function.update_of_ne hmk]
        exact hi m hm
    · rw [Function.update_of_ne hik, Function.update_of_ne hik]
      exact hlt
  exact key

/-- Raising the same bit keeps the scan order below a tied pair. -/
theorem scanKey_update_lt_update (hH : Monotone H) {x z : ι → Bool} {j : ι} (hx : x j = false)
    (htie : H (update x j true) = H x) (hz : scanKey H z < scanKey H x) :
    scanKey H (update z j true) < scanKey H (update x j true) := by
  have hzu : z ≤ update z j true := fun i => by by_cases hi : i = j <;> simp [hi]
  have hle : H (update x j true) ≤ H (update z j true) := by
    rw [htie]
    exact (le_of_scanKey_lt hz).trans (hH hzu)
  rcases hle.lt_or_eq with hlt | heq
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (OrderDual.toDual_lt_toDual.2 hlt))
  · have hzx : H z = H x := by linarith [le_of_scanKey_lt hz, hH hzu]
    have hsec : toLex (z ∘ (Fintype.equivFin ι).symm) <
        toLex (x ∘ (Fintype.equivFin ι).symm) := by
      unfold scanKey at hz
      rw [Prod.Lex.toLex_lt_toLex] at hz
      rcases hz with hz | ⟨-, hz⟩
      · exact absurd (OrderDual.toDual_lt_toDual.1 hz) (by linarith)
      · exact hz
    unfold scanKey
    rw [Prod.Lex.toLex_lt_toLex]
    right
    refine ⟨by rw [heq], ?_⟩
    rw [update_comp_equiv, update_comp_equiv, Equiv.symm_symm]
    exact toLex_update_true_lt (by simpa using hx) hsec

omit [Fintype ι] in
theorem update_true_le_iff {z y : ι → Bool} {j : ι} (hy : y j = true) :
    update z j true ≤ y ↔ z ≤ y := by
  constructor
  · intro h i
    rcases eq_or_ne i j with rfl | hi
    · simp [hy]
    · have := h i
      rwa [Function.update_of_ne hi] at this
  · intro h i
    rcases eq_or_ne i j with rfl | hi
    · simp [hy]
    · rw [Function.update_of_ne hi]
      exact h i

omit [Fintype ι] in
theorem le_update_true_iff {y c : ι → Bool} {j : ι} (hy : y j = false) :
    y ≤ update c j true ↔ y ≤ c := by
  constructor
  · intro h i
    rcases eq_or_ne i j with rfl | hi
    · simp [hy]
    · have := h i
      rwa [Function.update_of_ne hi] at this
  · intro h i
    rcases eq_or_ne i j with rfl | hi
    · simp [hy]
    · rw [Function.update_of_ne hi]
      exact h i

omit [Fintype ι] in
theorem not_update_true_le_of_false {z y : ι → Bool} {j : ι} (hy : y j = false) :
    ¬ update z j true ≤ y := by
  intro h
  have := h j
  simp [hy, Bool.le_iff_imp] at this

omit [Fintype ι] [DecidableEq ι] in
theorem not_le_of_true {c y : ι → Bool} {j : ι} (hc : c j = false) (hy : y j = true) :
    ¬ y ≤ c := by
  intro h
  have := h j
  simp [hy, hc, Bool.le_iff_imp] at this

omit [Fintype ι] in
/-- A row of the interval with a raised top splits into its lower and upper halves. -/
theorem scanRow_update_top (U : Set (ι → Bool)) {c z : ι → Bool} {j : ι} (hc : c j = false) :
    scanRow U (update c j true) z =
      scanRow U c z + scanRow U (update c j true) (update z j true) := by
  classical
  funext y
  simp only [scanRow, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  cases hy : y j
  · simp [le_update_true_iff hy, not_update_true_le_of_false hy]
  · simp [update_true_le_iff hy, not_le_of_true hc hy]

omit [Fintype ι] in
/-- Raising bit `j` of the row index keeps the columns with `y j = true` only. -/
theorem scanRow_update_row (U : Set (ι → Bool)) (c z : ι → Bool) (j : ι) :
    scanRow U c (update z j true) = fun y => if y j = true then scanRow U c z y else 0 := by
  classical
  funext y
  simp only [scanRow, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  cases hy : y j
  · simp [not_update_true_le_of_false hy]
  · simp [update_true_le_iff hy]

/-- Pinned to `0` versus free: a tied raised row kept in the free interval forces the lower row
to be kept in the interval pinned to `0`. -/
theorem mem_scanKept_of_update_top (hH : Monotone H) {b c x : ι → Bool} {j : ι}
    (hc : c j = false) (hbx : b ≤ x) (hxc : x ≤ c) (hx : x j = false)
    (htie : H (update x j true) = H x)
    (h : update x j true ∈ scanKept U H b (update c j true)) : x ∈ scanKept U H b c := by
  obtain ⟨-, h⟩ := h
  refine ⟨⟨hbx, hxc⟩, fun hmem => h ?_⟩
  set V := Submodule.span ℝ (scanRow U (update c j true) '' {z | z ∈ Set.Icc b (update c j true) ∧
    scanKey H z < scanKey H (update x j true)})
  -- the rows of the interval `[b, c]` below `x` lie in `V`
  have hgen : ∀ z ∈ Set.Icc b c, scanKey H z < scanKey H x → scanRow U c z ∈ V := by
    intro z hz hzx
    have hA : scanRow U (update c j true) z ∈ V :=
      Submodule.subset_span ⟨z, ⟨⟨hz.1, hz.2.trans (le_update_self_iff.2 le_top)⟩,
        lt_trans hzx (scanKey_lt_update hx htie)⟩, rfl⟩
    have hB : scanRow U (update c j true) (update z j true) ∈ V :=
      Submodule.subset_span ⟨update z j true, ⟨⟨hz.1.trans (le_update_self_iff.2 le_top),
        update_le_update_iff.2 ⟨le_rfl, fun i _ => hz.2 i⟩⟩,
        scanKey_update_lt_update hH hx htie hzx⟩, rfl⟩
    rw [eq_sub_of_add_eq (scanRow_update_top U (z := z) hc).symm]
    exact V.sub_mem hA hB
  have hle : Submodule.span ℝ (scanRow U c '' {z | z ∈ Set.Icc b c ∧ scanKey H z < scanKey H x})
      ≤ V := Submodule.span_le.2 (by rintro v ⟨z, hz, rfl⟩; exact hgen z hz.1 hz.2)
  have hxT : scanRow U (update c j true) x ∈ V :=
    Submodule.subset_span ⟨x, ⟨⟨hbx, hxc.trans (le_update_self_iff.2 le_top)⟩,
      scanKey_lt_update hx htie⟩, rfl⟩
  have hd : scanRow U (update c j true) (update x j true) =
      scanRow U (update c j true) x - scanRow U c x := by
    rw [scanRow_update_top U (z := x) hc]
    abel
  rw [hd]
  exact V.sub_mem hxT (hle hmem)

/-- Free versus pinned to `1`: a tied raised row kept in the interval pinned to `1` forces the
lower row to be kept in the free interval. -/
theorem mem_scanKept_of_update_bot (hH : Monotone H) {b c x : ι → Bool} {j : ι}
    (hc : c j = true) (hbx : b ≤ x) (hxc : x ≤ c) (hx : x j = false)
    (htie : H (update x j true) = H x)
    (h : update x j true ∈ scanKept U H (update b j true) c) : x ∈ scanKept U H b c := by
  let P : ((ι → Bool) → ℝ) →ₗ[ℝ] ((ι → Bool) → ℝ) :=
    { toFun := fun f y => if y j = true then f y else 0
      map_add' := fun f g => by
        funext y
        by_cases hy : y j = true <;> simp [hy]
      map_smul' := fun r f => by
        funext y
        by_cases hy : y j = true <;> simp [hy] }
  have hP : ∀ z, P (scanRow U c z) = scanRow U c (update z j true) :=
    fun z => (scanRow_update_row U c z j).symm
  obtain ⟨-, h⟩ := h
  refine ⟨⟨hbx, hxc⟩, fun hmem => h ?_⟩
  have hle : Submodule.span ℝ
      (scanRow U c '' {z | z ∈ Set.Icc b c ∧ scanKey H z < scanKey H x})
      ≤ (Submodule.span ℝ (scanRow U c '' {z | z ∈ Set.Icc (update b j true) c ∧
        scanKey H z < scanKey H (update x j true)})).comap P := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hP z]
    exact Submodule.subset_span ⟨update z j true,
      ⟨⟨update_le_update_iff.2 ⟨le_rfl, fun i _ => hz.1.1 i⟩,
        update_le_iff.2 ⟨hc.ge, fun i _ => hz.1.2 i⟩⟩,
      scanKey_update_lt_update hH hx htie hz.2⟩, rfl⟩
  rw [← hP x]
  exact hle hmem

/-! ### Counting kept rows in one interval -/

omit [Fintype ι] [DecidableEq ι] in
theorem linearIndepOn_scanRow [Finite ι] (U : Set (ι → Bool)) (c : ι → Bool) {R : Set (ι → Bool)}
    (hR : ∀ x ∈ R, x ∈ U ∧ x ≤ c) : LinearIndepOn ℝ (scanRow U c) R := by
  refine linearIndepOn_of_triangular (fun x hx => ?_) (fun z x hzx => ?_)
  · have hm : x ∈ {y | y ∈ U ∧ y ≤ c ∧ x ≤ y} := ⟨(hR x hx).1, (hR x hx).2, le_rfl⟩
    change {y | y ∈ U ∧ y ≤ c ∧ x ≤ y}.indicator (1 : (ι → Bool) → ℝ) x ≠ 0
    rw [Set.indicator_of_mem hm]
    simp
  · by_contra hn
    apply hzx
    have hm : x ∉ {y | y ∈ U ∧ y ≤ c ∧ z ≤ y} := fun h => hn h.2.2
    simp only [scanRow]
    exact Set.indicator_of_notMem hm _

omit [DecidableEq ι] in
/-- Kept rows in an up-set `G` are at most the columns in `G`. -/
theorem ncard_scanKept_inter_le (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ)
    {G : Set (ι → Bool)} (hG : IsUpperSet G) (b c : ι → Bool) :
    (scanKept U H b c ∩ G).ncard ≤ (U ∩ Set.Icc b c ∩ G).ncard := by
  refine ncard_le_ncard_of_linearIndepOn_support
    ((linearIndepOn_greedyKept (scanKey_injective H)).mono Set.inter_subset_left) ?_
  intro x hx y hy
  simp only [scanRow, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, Pi.one_apply,
    one_ne_zero, imp_false]
  rintro ⟨hyU, hyc, hxy⟩
  exact hy ⟨⟨hyU, le_trans hx.1.1.1 hxy, hyc⟩, hG hxy hx.2⟩

omit [DecidableEq ι] in
/-- On an initial segment `T` of the scan, kept rows are at least the columns in `T`. -/
theorem ncard_le_ncard_scanKept_inter (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ)
    (b c : ι → Bool) {T : Set (ι → Bool)}
    (hT : ∀ x z, x ∈ T → scanKey H z < scanKey H x → z ∈ T) :
    (U ∩ Set.Icc b c ∩ T).ncard ≤ (scanKept U H b c ∩ T).ncard := by
  have h := ncard_le_ncard_greedyKept_inter (s := Set.Icc b c) (v := scanRow U c)
    (scanKey_injective H) (t := Set.Icc b c ∩ T) (R := U ∩ Set.Icc b c ∩ T)
    (fun x hx z hz hzx => ⟨hz, hT x z hx.2 hzx⟩) Set.inter_subset_left
    (fun x hx => ⟨hx.1.2, hx.2⟩)
    (linearIndepOn_scanRow U c (fun x hx => ⟨hx.1.1, hx.1.2.2⟩))
  have he : scanKept U H b c ∩ T =
      greedyKept ℝ (scanKey H) (scanRow U c) (Set.Icc b c) ∩ (Set.Icc b c ∩ T) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1.1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  rw [he]
  exact h

/-- A combination of the columns vanishing on the kept rows vanishes on the whole interval. -/
theorem sum_mul_scanRow_eq_zero (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ) {b c : ι → Bool}
    (a : (ι → Bool) → ℝ) (ha : ∀ x ∈ scanKept U H b c, ∑ y, a y * scanRow U c x y = 0)
    {x : ι → Bool} (hx : x ∈ Set.Icc b c) : ∑ y, a y * scanRow U c x y = 0 := by
  let ℓ : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ y, a y * f y
      map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring }
  exact eq_zero_of_forall_greedyKept (key := scanKey H) (v := scanRow U c) (s := Set.Icc b c)
    ℓ ha hx

omit [Fintype ι] [DecidableEq ι] in
/-- The zeta vectors `1_{[S, c]}` are linearly independent. -/
theorem linearIndepOn_zeta [Finite ι] (c : ι → Bool) {F : Set (ι → Bool)} (hF : ∀ S ∈ F, S ≤ c) :
    LinearIndepOn ℝ (fun S => (Set.Icc S c).indicator (1 : (ι → Bool) → ℝ)) F := by
  refine linearIndepOn_of_triangular (fun S hS => ?_) (fun S T hST => ?_)
  · rw [Set.indicator_of_mem (show S ∈ Set.Icc S c from ⟨le_rfl, hF S hS⟩)]
    simp
  · by_contra hn
    apply hST
    exact Set.indicator_of_notMem (show T ∉ Set.Icc S c from fun hm => hn hm.1) _

/-- Induction on the number of bits of `S` above `b`, for all tops `c' ≤ c`. -/
private theorem exists_zeta_aux (hU : IsUpperSet U) {b c : ι → Bool} :
    ∀ n : ℕ, ∀ S c' : ι → Bool,
      (Finset.univ.filter (fun i => S i = true ∧ b i = false)).card = n →
      b ≤ S → S ≤ c' → c' ≤ c → b ⊔ c' ⊓ Sᶜ ∈ U →
      ∃ a : (ι → Bool) → ℝ, ∀ x, b ≤ x →
        (Set.Icc S c').indicator (1 : (ι → Bool) → ℝ) x = ∑ y, a y * scanRow U c x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S c' hn hbS hSc' hc'c hS
  by_cases hD : ∃ i, S i = true ∧ b i = false
  · obtain ⟨i, hSi, hbi⟩ := hD
    -- `S0` and `c0` are `S` and `c'` with the free bit `i` cleared
    obtain ⟨S0, hS0j, hS0i⟩ : ∃ S0 : ι → Bool, (∀ j, j ≠ i → S0 j = S j) ∧ S0 i = false :=
      ⟨update S i false, fun j hj => update_of_ne hj _ _, update_self _ _ _⟩
    obtain ⟨c0, hc0j, hc0i⟩ : ∃ c0 : ι → Bool, (∀ j, j ≠ i → c0 j = c' j) ∧ c0 i = false :=
      ⟨update c' i false, fun j hj => update_of_ne hj _ _, update_self _ _ _⟩
    have hc'i : c' i = true := by
      have h := hSc' i
      rw [hSi] at h
      exact Bool.le_iff_imp.mp h rfl
    have hle_of : ∀ f g : ι → Bool, (∀ j, j ≠ i → f j ≤ g j) → f i ≤ g i → f ≤ g :=
      fun f g h1 h2 j => if hj : j = i then (by rw [hj]; exact h2) else h1 j hj
    have hS0S : S0 ≤ S := hle_of _ _ (fun j hj => (hS0j j hj).le) (by simp [hS0i, hSi])
    have hbS0 : b ≤ S0 := hle_of _ _ (fun j hj => by rw [hS0j j hj]; exact hbS j)
      (by simp [hS0i, hbi])
    have hS0c0 : S0 ≤ c0 :=
      hle_of _ _ (fun j hj => by rw [hS0j j hj, hc0j j hj]; exact hSc' j) (by simp [hS0i, hc0i])
    have hc0c' : c0 ≤ c' := hle_of _ _ (fun j hj => by rw [hc0j j hj]) (by simp [hc0i])
    have hsub : Finset.univ.filter (fun j => S0 j = true ∧ b j = false) ⊂
        Finset.univ.filter (fun j => S j = true ∧ b j = false) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, by simp [hSi, hbi], by simp [hS0i]⟩
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨h1, h2⟩
      by_cases hj : j = i
      · simp [hj, hS0i] at h1
      · rw [hS0j j hj] at h1
        exact ⟨h1, h2⟩
    have hlt := Finset.card_lt_card hsub
    have hU1 : b ⊔ c' ⊓ S0ᶜ ∈ U :=
      hU (sup_le_sup_left (inf_le_inf_left _ (compl_le_compl hS0S)) b) hS
    have e : b ⊔ c0 ⊓ S0ᶜ = b ⊔ c' ⊓ Sᶜ := by
      funext j
      by_cases hj : j = i
      · simp [hj, hbi, hc0i, hS0i, hSi]
      · simp [hc0j j hj, hS0j j hj]
    have hU2 : b ⊔ c0 ⊓ S0ᶜ ∈ U := by rw [e]; exact hS
    -- the identity `1_{[S, c']} = 1_{[S0, c']} - 1_{[S0, c0]}`, checked on the bit `i`
    have key : ∀ x, (Set.Icc S c').indicator (1 : (ι → Bool) → ℝ) x =
        (Set.Icc S0 c').indicator (1 : (ι → Bool) → ℝ) x -
          (Set.Icc S0 c0).indicator (1 : (ι → Bool) → ℝ) x := by
      intro x
      have e1 : S ≤ x ↔ (∀ j, j ≠ i → S j ≤ x j) ∧ x i = true :=
        ⟨fun h => ⟨fun j _ => h j, by
            have h' := h i
            rw [hSi] at h'
            revert h'
            cases hxi : x i <;> simp⟩,
          fun ⟨h1, h2⟩ j => if hj : j = i then by simp [hj, hSi, h2] else h1 j hj⟩
      have e2 : S0 ≤ x ↔ ∀ j, j ≠ i → S j ≤ x j :=
        ⟨fun h j hj => by rw [← hS0j j hj]; exact h j,
          fun h j => if hj : j = i then by simp [hj, hS0i] else by rw [hS0j j hj]; exact h j hj⟩
      have e3 : x ≤ c' ↔ ∀ j, j ≠ i → x j ≤ c' j :=
        ⟨fun h j _ => h j, fun h j => if hj : j = i then by simp [hj, hc'i] else h j hj⟩
      have e4 : x ≤ c0 ↔ (∀ j, j ≠ i → x j ≤ c' j) ∧ x i = false :=
        ⟨fun h => ⟨fun j hj => by rw [← hc0j j hj]; exact h j, by
            have h' := h i
            rw [hc0i] at h'
            revert h'
            cases hxi : x i <;> simp⟩,
          fun ⟨h1, h2⟩ j => if hj : j = i then by simp [hj, hc0i, h2]
            else by rw [hc0j j hj]; exact h1 j hj⟩
      simp only [Set.indicator_apply, Set.mem_Icc, Pi.one_apply, e1, e2, e3, e4]
      cases hxi : x i <;> by_cases hA : ∀ j, j ≠ i → S j ≤ x j <;>
        by_cases hB : ∀ j, j ≠ i → x j ≤ c' j <;> simp [hA, hB]
    obtain ⟨a1, ha1⟩ := ih _ (by rw [← hn]; exact hlt) S0 c' rfl hbS0 (hS0S.trans hSc') hc'c hU1
    obtain ⟨a2, ha2⟩ := ih _ (by rw [← hn]; exact hlt) S0 c0 rfl hbS0 hS0c0
      (hc0c'.trans hc'c) hU2
    refine ⟨fun y => a1 y - a2 y, fun x hbx => ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [key x, ha1 x hbx, ha2 x hbx]
  · have hD' : ∀ j, S j = true → b j = true := fun j h => by
      by_contra hb
      exact hD ⟨j, h, by simpa using hb⟩
    have hSeq : S = b := le_antisymm (fun j => Bool.le_iff_imp.mpr (hD' j)) hbS
    subst hSeq
    have e : S ⊔ c' ⊓ Sᶜ = c' := by rw [← sdiff_eq, sup_sdiff_cancel_right hSc']
    rw [e] at hS
    refine ⟨fun y => if y = c' then 1 else 0, fun x hbx => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hxc : x ≤ c'
    · simp [scanRow, hS, hc'c, hbx, hxc]
    · simp [scanRow, hxc]

/-- The zeta vector of `S ∈ [b, c]` whose reflection lies in `U` is a combination of the columns
of the interval, on the words above `b`. -/
theorem exists_zeta_eq_sum_scanRow (hU : IsUpperSet U) {b c S : ι → Bool} (hbS : b ≤ S)
    (hSc : S ≤ c) (hS : b ⊔ c ⊓ Sᶜ ∈ U) :
    ∃ a : (ι → Bool) → ℝ, ∀ x, b ≤ x →
      (Set.Icc S c).indicator (1 : (ι → Bool) → ℝ) x = ∑ y, a y * scanRow U c x y :=
  exists_zeta_aux hU _ S c rfl hbS hSc le_rfl hS

omit [DecidableEq ι] in
/-- A combination of zeta vectors of words `x ∈ [b, c] ∩ G` with reflection in `U`, vanishing on
the kept rows in `G`, vanishes. -/
theorem eq_zero_of_mem_span_zeta (hU : IsUpperSet U) (H : (ι → Bool) → ℝ)
    {G : Set (ι → Bool)} (hG : IsUpperSet G) {b c : ι → Bool} {w : (ι → Bool) → ℝ}
    (hw : w ∈ Submodule.span ℝ ((fun S => (Set.Icc S c).indicator (1 : (ι → Bool) → ℝ)) ''
      ({x | x ∈ Set.Icc b c ∧ b ⊔ c ⊓ xᶜ ∈ U} ∩ G)))
    (h0 : ∀ x ∈ scanKept U H b c ∩ G, w x = 0) : w = 0 := by
  classical
  rw [Submodule.mem_span_image_iff_exists_fun] at hw
  obtain ⟨t, ht, α, hwα⟩ := hw
  have ht' : ∀ i ∈ t, i ∈ Set.Icc b c ∧ i ∈ G := fun i hi =>
    ⟨(ht (Finset.mem_coe.mpr hi)).1.1, (ht (Finset.mem_coe.mpr hi)).2⟩
  have hex : ∀ S ∈ t, ∃ a : (ι → Bool) → ℝ, ∀ x, b ≤ x →
      (Set.Icc S c).indicator (1 : (ι → Bool) → ℝ) x = ∑ y, a y * scanRow U c x y := by
    intro S hS
    obtain ⟨⟨hSI, hSU⟩, -⟩ := ht (Finset.mem_coe.mpr hS)
    exact exists_zeta_eq_sum_scanRow hU hSI.1 hSI.2 hSU
  choose! a ha using hex
  set β : (ι → Bool) → ℝ := fun y => ∑ i : t, α i * a i y with hβ
  have hZ : ∀ x, w x = ∑ i : t, α i * (Set.Icc (i : ι → Bool) c).indicator
      (1 : (ι → Bool) → ℝ) x := by
    intro x
    rw [← hwα]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hid : ∀ x, b ≤ x → w x = ∑ y, β y * scanRow U c x y := by
    intro x hbx
    rw [hZ x]
    calc ∑ i : t, α i * (Set.Icc (i : ι → Bool) c).indicator (1 : (ι → Bool) → ℝ) x
        = ∑ i : t, α i * ∑ y, a i y * scanRow U c x y :=
          Finset.sum_congr rfl fun i _ => by rw [ha _ i.property x hbx]
      _ = ∑ y, ∑ i : t, α i * (a i y * scanRow U c x y) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ y, β y * scanRow U c x y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hβ, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  -- a word outside every interval `[i, c]`, `i ∈ t`, has all these zeta vectors zero
  have hzero : ∀ x, (∀ i ∈ t, x ∉ Set.Icc (i : ι → Bool) c) → w x = 0 := by
    intro x hx
    rw [hZ x]
    exact Finset.sum_eq_zero fun i hi => by
      rw [Set.indicator_of_notMem (hx i i.property), mul_zero]
  have ha' : ∀ x ∈ scanKept U H b c, ∑ y, β y * scanRow U c x y = 0 := by
    intro x hx
    have hbx : b ≤ x := (greedyKept_subset ℝ (scanKey H) (scanRow U c) (Set.Icc b c) hx).1
    rw [← hid x hbx]
    by_cases hxG : x ∈ G
    · exact h0 x ⟨hx, hxG⟩
    · exact hzero x fun i hi hm => hxG (hG hm.1 (ht' i hi).2)
  refine funext fun x => ?_
  rw [Pi.zero_apply]
  by_cases hx : x ∈ Set.Icc b c
  · rw [hid x hx.1]
    exact sum_mul_scanRow_eq_zero U H β ha' hx
  · exact hzero x fun i hi hm => hx ⟨le_trans (ht' i hi).1.1 hm.1, hm.2⟩

omit [DecidableEq ι] in
/-- Kept rows in an up-set `G` are at least the words of `G` whose reflection lies in `U`. -/
theorem ncard_le_ncard_scanKept_inter_refl (hU : IsUpperSet U) (H : (ι → Bool) → ℝ)
    {G : Set (ι → Bool)} (hG : IsUpperSet G) (b c : ι → Bool) :
    ({x | x ∈ Set.Icc b c ∧ b ⊔ c ⊓ xᶜ ∈ U} ∩ G).ncard ≤ (scanKept U H b c ∩ G).ncard := by
  set F := {x | x ∈ Set.Icc b c ∧ b ⊔ c ⊓ xᶜ ∈ U} ∩ G
  set A := scanKept U H b c ∩ G
  let ρ : ((ι → Bool) → ℝ) →ₗ[ℝ] ((ι → Bool) → ℝ) :=
    { toFun := fun f y => A.indicator (1 : (ι → Bool) → ℝ) y * f y
      map_add' := fun f g => by
        funext y
        simp [mul_add]
      map_smul' := fun r f => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hli : LinearIndepOn ℝ
      (ρ ∘ fun S => (Set.Icc S c).indicator (1 : (ι → Bool) → ℝ)) F := by
    have hF : ∀ S ∈ F, S ≤ c := fun S hS => hS.1.1.2
    refine (linearIndepOn_zeta c hF).map_injOn ρ ?_
    intro w₁ hw₁ w₂ hw₂ he
    refine sub_eq_zero.mp (eq_zero_of_mem_span_zeta hU H hG (Submodule.sub_mem _ hw₁ hw₂) ?_)
    intro x hx
    simpa [ρ, Set.indicator_of_mem (show x ∈ A from hx), sub_eq_zero] using congrFun he x
  refine ncard_le_ncard_of_linearIndepOn_support hli ?_
  intro S _ y hy
  simp [ρ, Set.indicator_of_notMem hy]

end PosetLaws.Tools
