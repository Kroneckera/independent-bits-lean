/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Defs

/-!
# Ordered masses of a partition

Outline: `GUIDE.md` §8.1. Source: the deterministic rank identities and merger caps of the bound
for the variance of the `k` largest clusters (§3 of its proof).

Let `r` be a partition of a finite set `V` with nonnegative weights `w`, and let
`S_k = Setoid.topMass r w k` and `L_k = Setoid.nthMass r w k` be the masses of `Giant/Defs`.

* A new class adds its mass to a set of roots (`Setoid.mass_insert`); a class that is present adds
  nothing (`Setoid.mass_insert_of_rel`).
* The masses `L_k` decrease (`Setoid.nthMass_succ_le`, `Setoid.nthMass_anti`). Hence
  `S_k = L₁ + ⋯ + L_k` (`Setoid.topMass_eq_sum_nthMass`), `k L_{k+1} ≤ S_k`
  (`Setoid.mul_nthMass_le_topMass`) and `(k + 1) L_{k+1} ≤ ∑ w`
  (`Setoid.succ_mul_nthMass_le_sum`).
  For `s > 0`, `s ≤ L_{k+1}` exactly when `k + 1` different classes have mass at least `s`
  (`Setoid.le_nthMass_succ_iff`).
* Single classes: `w(K_v) = ∑_u [r v u] w u` (`Setoid.mass_singleton_eq_sum_ite`), a vertex weighs
  at most its class (`Setoid.le_mass_singleton`), and the classes add up to the total weight
  (`Setoid.sum_mass_out`).
* The finest and the coarsest partition (`Setoid.mass_bot`, `Setoid.topMass_top`, ...).
* Bounds for `L₁` and `L₂` when all classes but one are small (`Setoid.topMass_one_le_max`,
  `Setoid.nthMass_two_le`), and `L_{k+1} ≤ 1 / (k + 1)` for a probability weight
  (`Setoid.nthMass_succ_le_inv`).

Mergers, sums over the classes and the penalized mass are in `Giant/Merger`.
-/

@[expose] public section

open Finset

namespace Setoid

variable {V : Type*} [Fintype V] {r : Setoid V} {w : V → ℝ}

/-! ### Masses of sets of roots -/

/-- Two sets of roots that meet the same classes have the same mass. -/
theorem mass_congr {s : Setoid V} {U W : Finset V}
    (h : ∀ v, (∃ u ∈ U, r u v) ↔ ∃ u ∈ W, s u v) : r.mass w U = s.mass w W := by
  classical
  unfold mass
  exact sum_congr (filter_congr fun v _ => h v) fun _ _ => rfl

open Classical in
/-- The mass of the class of `v`. -/
theorem mass_singleton (v : V) : r.mass w {v} = ∑ u with r v u, w u := by
  classical
  rw [mass_def]
  exact sum_congr (filter_congr fun u _ => by simp) fun _ _ => rfl

/-- Equivalent vertices have the same class. -/
theorem mass_singleton_congr {u v : V} (h : r u v) : r.mass w {u} = r.mass w {v} :=
  mass_congr fun z => by
    simp only [mem_singleton, exists_eq_left]
    exact ⟨r.trans' (r.symm' h), r.trans' h⟩

/-- All classes together have the total mass. -/
@[simp]
theorem mass_univ : r.mass w univ = ∑ v, w v := by
  classical
  rw [mass_def]
  exact sum_congr (filter_true_of_mem fun v _ => ⟨v, mem_univ v, r.refl' v⟩) fun _ _ => rfl

open Classical in
/-- The mass of the class of `v` as a sum over all vertices. -/
theorem mass_singleton_eq_sum_ite (v : V) : r.mass w {v} = ∑ u, if r v u then w u else 0 := by
  rw [mass_singleton, sum_filter]

variable (r) in
/-- A vertex weighs at most its class. -/
theorem le_mass_singleton (hw : ∀ v, 0 ≤ w v) (v : V) : w v ≤ r.mass w {v} := by
  classical
  rw [mass_singleton]
  exact single_le_sum (fun u _ => hw u) (mem_filter.2 ⟨mem_univ v, r.refl v⟩)

/-- The mass of a class in the form used by `Setoid.classSum`. -/
theorem mass_singleton_eq_sum_quotient [DecidableEq (Quotient r)] (v : V) :
    r.mass w {v} = ∑ u with Quotient.mk r u = Quotient.mk r v, w u := by
  classical
  rw [mass_singleton]
  exact sum_congr (filter_congr fun u _ => by rw [Quotient.eq]; exact ⟨r.symm', r.symm'⟩)
    fun _ _ => rfl

open Classical in
/-- The masses of the classes add up to the total weight. -/
theorem sum_mass_out : ∑ a : Quotient r, r.mass w {a.out} = ∑ v, w v := by
  simp only [mass_singleton_eq_sum_quotient, Quotient.out_eq]
  exact sum_fiberwise univ (Quotient.mk r) w

/-- Two different classes of `r` inside one class of a coarser partition `s` have total mass at
most the mass of that class. -/
theorem mass_singleton_add_le {s : Setoid V} (hw : ∀ v, 0 ≤ w v) (hrs : r ≤ s) {x y : V}
    (hxy : ¬r x y) (hs : s x y) : r.mass w {x} + r.mass w {y} ≤ s.mass w {x} := by
  classical
  simp only [mass_def, Finset.mem_singleton, exists_eq_left]
  rw [← sum_union (disjoint_filter.2 fun v _ h1 h2 => hxy (r.trans' h1 (r.symm' h2)))]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hw v
  intro v hv
  simp only [mem_union, mem_filter, mem_univ, true_and] at hv ⊢
  rcases hv with h | h
  · exact hrs h
  · exact s.trans' hs (hrs h)

/-- A new class adds its mass. -/
theorem mass_insert [DecidableEq V] {U : Finset V} {u : V} (h : ∀ x ∈ U, ¬r x u) :
    r.mass w (insert u U) = r.mass w U + r.mass w {u} := by
  classical
  simp only [mass_def, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h2 : r u v
  · have h1 : ¬∃ x ∈ U, r x v := fun ⟨x, hx, hxv⟩ => h x hx (r.trans' hxv (r.symm' h2))
    simp [h1, h2]
  · by_cases h1 : ∃ x ∈ U, r x v <;> simp [h1, h2]

/-- A vertex of a class that is present changes nothing. -/
theorem mass_insert_of_rel [DecidableEq V] {U : Finset V} {u x : V} (hx : x ∈ U) (h : r x u) :
    r.mass w (insert u U) = r.mass w U :=
  mass_congr fun v => by
    rw [exists_mem_insert]
    exact or_iff_right_of_imp fun huv => ⟨x, hx, r.trans' h huv⟩

variable (r w) in
/-- The mass is subadditive: a vertex adds at most the mass of its class. -/
theorem mass_insert_le [DecidableEq V] (hw : ∀ v, 0 ≤ w v) (U : Finset V) (u : V) :
    r.mass w (insert u U) ≤ r.mass w U + r.mass w {u} := by
  classical
  simp only [mass_def, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : ∃ x ∈ U, r x v <;> by_cases h2 : r u v <;> simp [h1, h2, hw v]

/-- Roots in the classes of other roots add no mass. -/
theorem mass_le_mass_of_forall (hw : ∀ v, 0 ≤ w v) {U W : Finset V}
    (h : ∀ u ∈ U, ∃ x ∈ W, r x u) : r.mass w U ≤ r.mass w W := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hw v
  obtain ⟨u, hu, huv⟩ := (mem_filter.1 hv).2
  obtain ⟨x, hx, hxu⟩ := h u hu
  exact mem_filter.2 ⟨mem_univ v, x, hx, r.trans' hxu huv⟩

/-! ### The finest and the coarsest partition -/

section Extremes

variable (w)

/-- In the finest partition the mass of `U` is the weight of `U`. -/
theorem mass_bot (U : Finset V) : (⊥ : Setoid V).mass w U = ∑ v ∈ U, w v := by
  rw [Setoid.mass_def]
  congr 1
  ext v
  simp only [Setoid.bot_def, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- In the coarsest partition every nonempty set has the total mass. -/
theorem mass_top {U : Finset V} (hU : U.Nonempty) : (⊤ : Setoid V).mass w U = ∑ v, w v := by
  classical
  rw [Setoid.mass_def]
  congr 1
  refine Finset.filter_true_of_mem fun v _ => ?_
  obtain ⟨u, hu⟩ := hU
  exact ⟨u, hu, trivial⟩

variable {w}

/-- With one class, `S_k` is the total weight for `k ≥ 1`. -/
theorem topMass_top [Nonempty V] (hw : ∀ v, 0 ≤ w v) {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Setoid V).topMass w k = ∑ v, w v := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm (topMass_le_iff.2 fun U _ => mass_le_sum hw U) ?_
  have h1 : #({v} : Finset V) ≤ k := by rw [card_singleton]; exact hk
  exact (mass_top w (singleton_nonempty v)).symm.le.trans (mass_le_topMass h1)

/-- With singletons of equal weight `c ≥ 0`, the largest mass is `c`. -/
theorem topMass_bot_one [Nonempty V] {c : ℝ} (hc : 0 ≤ c) :
    (⊥ : Setoid V).topMass (fun _ => c) 1 = c := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm ?_ ?_
  · refine topMass_le_iff.2 fun U hU => ?_
    have h1 : (#U : ℝ) ≤ 1 := by exact_mod_cast hU
    rw [mass_bot, sum_const, nsmul_eq_mul]
    calc (#U : ℝ) * c ≤ 1 * c := mul_le_mul_of_nonneg_right h1 hc
      _ = c := one_mul c
  · have h1 : #({v} : Finset V) ≤ 1 := by rw [card_singleton]
    have h2 := mass_le_topMass (r := (⊥ : Setoid V)) (w := fun _ => c) h1
    rwa [mass_bot, sum_singleton] at h2

end Extremes

/-! ### The ordered masses -/

/-- `S_k` is the sum `L₁ + ⋯ + L_k` of the ordered masses. -/
theorem topMass_eq_sum_nthMass (k : ℕ) :
    r.topMass w k = ∑ i ∈ range k, r.nthMass w (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← ih, nthMass_succ, add_sub_cancel]

/-- The masses are ordered: `L_{k+2} ≤ L_{k+1}`. -/
theorem nthMass_succ_le (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    r.nthMass w (k + 2) ≤ r.nthMass w (k + 1) := by
  classical
  rw [show k + 2 = k + 1 + 1 from rfl, nthMass_succ, nthMass_succ]
  -- an exchange between an optimal set for `S_{k+2}` and one for `S_k`
  obtain ⟨U, hU, hUS⟩ := r.exists_mass_eq_topMass w (k + 2)
  obtain ⟨W, hW, hWS⟩ := r.exists_mass_eq_topMass w k
  suffices r.mass w U + r.mass w W ≤ 2 * r.topMass w (k + 1) by linarith
  by_cases h : ∀ u ∈ U, ∃ x ∈ W, r x u
  · have h1 := mass_le_mass_of_forall hw h
    have h2 : r.mass w W ≤ r.topMass w (k + 1) := mass_le_topMass (by omega)
    linarith
  · push Not at h
    obtain ⟨u, hu, hu'⟩ := h
    have h1 := mass_insert (w := w) hu'
    have h2 := mass_insert_le r w hw (U.erase u) u
    rw [insert_erase hu] at h2
    have h3 : r.mass w (U.erase u) ≤ r.topMass w (k + 1) :=
      mass_le_topMass (by rw [card_erase_of_mem hu]; omega)
    have h4 : r.mass w (insert u W) ≤ r.topMass w (k + 1) :=
      mass_le_topMass ((card_insert_le _ _).trans (by omega))
    linarith

/-- The masses `L_k`, `k ≥ 1`, decrease. -/
theorem nthMass_anti (hw : ∀ v, 0 ≤ w v) {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) :
    r.nthMass w l ≤ r.nthMass w k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih =>
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    exact (nthMass_succ_le hw j).trans ih

/-- `k L_{k+1} ≤ S_k`. -/
theorem mul_nthMass_le_topMass (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    k * r.nthMass w (k + 1) ≤ r.topMass w k := by
  rw [topMass_eq_sum_nthMass]
  calc (k : ℝ) * r.nthMass w (k + 1) = ∑ _i ∈ range k, r.nthMass w (k + 1) := by simp
    _ ≤ _ := sum_le_sum fun i hi => nthMass_anti hw (by omega) (by rw [mem_range] at hi; omega)

/-- `(k + 1) L_{k+1} ≤ ∑ w`. -/
theorem succ_mul_nthMass_le_sum (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    (k + 1) * r.nthMass w (k + 1) ≤ ∑ v, w v := by
  refine le_trans ?_ (topMass_le_sum (r := r) hw (k + 1))
  rw [topMass_eq_sum_nthMass]
  calc ((k : ℝ) + 1) * r.nthMass w (k + 1) = ∑ _i ∈ range (k + 1), r.nthMass w (k + 1) := by
        simp
    _ ≤ _ := sum_le_sum fun i hi => nthMass_anti hw (by omega) (by rw [mem_range] at hi; omega)

/-- Beyond `S_k`, every further root adds at most `L_{k+1}`: `S_{k+m} ≤ S_k + m L_{k+1}`. -/
theorem topMass_add_le (hw : ∀ v, 0 ≤ w v) (k m : ℕ) :
    r.topMass w (k + m) ≤ r.topMass w k + m * r.nthMass w (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := nthMass_anti (r := r) hw (k := k + 1) (l := k + m + 1) (by omega) (by omega)
    rw [nthMass_succ] at h
    rw [← add_assoc]
    push_cast
    linarith

/-- If `L_{k+1} = 0`, then the `k` largest classes carry all the mass. -/
theorem topMass_eq_sum_of_nthMass_eq_zero (hw : ∀ v, 0 ≤ w v) {k : ℕ}
    (h : r.nthMass w (k + 1) = 0) : r.topMass w k = ∑ v, w v := by
  refine le_antisymm (topMass_le_sum hw k) ?_
  have h1 := topMass_add_le (r := r) hw k (Fintype.card V)
  have h2 : r.mass w univ ≤ r.topMass w (k + Fintype.card V) :=
    mass_le_topMass (by rw [card_univ]; omega)
  rw [h, mul_zero, add_zero] at h1
  rw [mass_univ] at h2
  linarith

/-- Check of the definition: `L_{k+1} ≥ s > 0` exactly when `k + 1` different classes have mass
`≥ s`. -/
theorem le_nthMass_succ_iff (hw : ∀ v, 0 ≤ w v) {k : ℕ} {s : ℝ} (hs : 0 < s) :
    s ≤ r.nthMass w (k + 1) ↔ ∃ U : Finset V, #U = k + 1 ∧
      (∀ x ∈ U, ∀ y ∈ U, r x y → x = y) ∧ ∀ x ∈ U, s ≤ r.mass w {x} := by
  classical
  rw [nthMass_succ]
  constructor
  · intro h
    obtain ⟨U, hU, hUS⟩ := r.exists_mass_eq_topMass w (k + 1)
    -- removing a root of an optimal set loses at least `L_{k+1}`
    have herase : ∀ u ∈ U, r.mass w U ≤ r.topMass w k + r.mass w {u} := fun u hu => by
      have h1 := mass_insert_le r w hw (U.erase u) u
      rw [insert_erase hu] at h1
      have h2 : r.mass w (U.erase u) ≤ r.topMass w k :=
        mass_le_topMass (by rw [card_erase_of_mem hu]; omega)
      linarith
    refine ⟨U, le_antisymm hU (not_lt.1 fun hlt => ?_), fun x hx y hy hxy => ?_,
      fun x hx => by linarith [herase x hx]⟩
    · have : r.mass w U ≤ r.topMass w k := mass_le_topMass (by omega)
      linarith
    · by_contra hne
      have h1 : r.mass w U = r.mass w (U.erase x) := by
        conv_lhs => rw [← insert_erase hx]
        exact mass_insert_of_rel (mem_erase.2 ⟨Ne.symm hne, hy⟩) (r.symm' hxy)
      have h2 : r.mass w (U.erase x) ≤ r.topMass w k :=
        mass_le_topMass (by rw [card_erase_of_mem hx]; omega)
      linarith
  · rintro ⟨U, hU, hinj, hmass⟩
    obtain ⟨W, hW, hWS⟩ := r.exists_mass_eq_topMass w k
    -- some class of `U` is not met by an optimal set for `S_k`
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ U, ∀ x ∈ W, ¬r x u := by
      by_contra! hcon
      choose! f hfW hf using hcon
      obtain ⟨a, ha, b, hb, hab, hfab⟩ :=
        exists_ne_map_eq_of_card_lt_of_maps_to (t := W) (by omega) fun a ha => hfW a ha
      exact hab (hinj a ha b hb (r.trans' (r.symm' (hf a ha)) (hfab ▸ hf b hb)))
    have h1 := mass_insert (w := w) hu'
    have h2 : r.mass w (insert u W) ≤ r.topMass w (k + 1) :=
      mass_le_topMass ((card_insert_le _ _).trans (by omega))
    linarith [hmass u hu]

/-- Every class weighs at most `L₁`. -/
theorem mass_singleton_le_topMass_one (v : V) : r.mass w {v} ≤ r.topMass w 1 :=
  mass_le_topMass (by simp)

/-- Some vertex lies in a class of the largest mass `L₁`. -/
theorem exists_mass_singleton_eq_nthMass_one [Nonempty V] (hw : ∀ v, 0 ≤ w v) :
    ∃ z, r.mass w {z} = r.nthMass w 1 := by
  obtain ⟨U, hU, hmass⟩ := r.exists_mass_eq_topMass w 1
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.1 hU
  refine ⟨x, ?_⟩
  have h1 : r.mass w {x} ≤ r.topMass w 1 := mass_le_topMass (by simp)
  have h2 : r.mass w U ≤ r.mass w {x} := mass_mono hw le_rfl hx
  rw [nthMass_one]
  refine le_antisymm h1 ?_
  rw [← hmass]
  exact h2

/-- If every class except the class of `h` has mass at most `m`, then `L₁` is at most the larger
of `m` and the mass of the class of `h`. -/
theorem topMass_one_le_max (hw : ∀ v, 0 ≤ w v) {h : V} {m : ℝ}
    (hm : ∀ v, ¬r v h → r.mass w {v} ≤ m) : r.topMass w 1 ≤ max (r.mass w {h}) m := by
  refine topMass_le_iff.2 fun U hU => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hU with hU | hU
  · rw [card_eq_zero.1 hU, mass_empty]
    exact le_max_of_le_left (mass_nonneg hw _)
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hU
    by_cases hv : r v h
    · exact (mass_singleton_congr hv).trans_le (le_max_left _ _)
    · exact (hm v hv).trans (le_max_right _ _)

/-- If every class except the class of `h` has mass at most `m ≥ 0`, then `L₂ ≤ m`. -/
theorem nthMass_two_le (hw : ∀ v, 0 ≤ w v) {h : V} {m : ℝ} (hm₀ : 0 ≤ m)
    (hm : ∀ v, ¬r v h → r.mass w {v} ≤ m) : r.nthMass w 2 ≤ m := by
  classical
  rw [show r.nthMass w 2 = r.topMass w 2 - r.topMass w 1 from rfl, sub_le_iff_le_add]
  have h₁ : ∀ x : V, r.mass w {x} ≤ r.topMass w 1 := mass_singleton_le_topMass_one
  refine topMass_le_iff.2 fun U hU => ?_
  rcases Nat.lt_or_ge #U 2 with h₂ | h₂
  · exact (mass_le_topMass (by omega)).trans (le_add_of_nonneg_left hm₀)
  obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (le_antisymm hU h₂)
  by_cases hxy : r x y
  · rw [show ({x, y} : Finset V) = insert x {y} from rfl,
      mass_insert_of_rel (mem_singleton_self y) (r.symm' hxy), ← mass_singleton_congr hxy]
    exact (h₁ x).trans (le_add_of_nonneg_left hm₀)
  refine (mass_insert_le r w hw {y} x).trans ?_
  by_cases hx : r x h
  · have hy : ¬r y h := fun hy => hxy (r.trans' hx (r.symm' hy))
    linarith [h₁ x, hm y hy]
  · linarith [h₁ y, hm x hx]

/-- `L_{k+1} ≤ 1 / (k + 1)` for a probability weight. -/
theorem nthMass_succ_le_inv (hw : Percolation.IsProbWeight w) (k : ℕ) :
    r.nthMass w (k + 1) ≤ 1 / (k + 1) := by
  have h := succ_mul_nthMass_le_sum (r := r) hw.nonneg k
  rw [hw.sum_eq_one] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

end Setoid
