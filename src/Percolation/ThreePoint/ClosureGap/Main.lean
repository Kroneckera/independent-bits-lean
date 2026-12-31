/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Order.Compact
public import Percolation.ThreePoint.ClosureGap.ExtremeMasses

/-!
# The laws of finite bond networks form a closed set only for at most two terminals

Outline: `GUIDE.md` §7.8. Source: the closure gap for three terminals, Proof §4.

* For at most two terminals every partition is `⊥` or `⊤`, and every point of the closed law space
  is the law of one edge that joins all terminals (`bondClosure_subset_bondLaws_of_card_le_two`).
* For three terminals the closed law space is compact, so if the laws of finite networks formed a
  closed set, `min (μ ⊥) (μ ⊤)` would attain its maximum at the law of a network, which no finite
  network attains by `exists_mem_bondLaws_bot_lt_top_lt` (`not_isClosed_bondLaws_fin_three`).
* A closed set of laws for the terminals `T` pulls back to a closed set for any subset of `T`, by
  `lawMap` and `lawComap` along an injection (`isClosed_bondLaws_of_injective`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### At most two terminals -/

/-- For at most two terminals every point of the closed law space is the law of one edge that
joins all terminals. -/
theorem bondClosure_subset_bondLaws_of_card_le_two {T : Type*} [Finite T]
    (hT : Nat.card T ≤ 2) : bondClosure T ⊆ bondLaws T := by
  classical
  have := Fintype.ofFinite T
  intro μ hμ
  have hnn := nonneg_of_mem_bondClosure hμ
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hq : μ ⊤ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hnn ⊤, (Finset.single_le_sum (fun π _ => hnn π) (Finset.mem_univ _)).trans_eq hsum⟩
  have hall := Setoid.eq_bot_or_eq_top_of_card_le_two hT
  suffices hμeq : μ = hyperedgeLaw Finset.univ (μ ⊤) from by
    rw [hμeq]
    exact hyperedgeLaw_mem_bondLaws _ hq (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  funext π
  rw [hyperedgeLaw_apply, Finset.coe_univ, Setoid.block_univ]
  by_cases hbt : (⊥ : Setoid T) = ⊤
  · have hT' : ∀ π : Setoid T, π = ⊤ := fun π => (hall π).elim (·.trans hbt) id
    have h1 : μ ⊤ = 1 := by
      rw [← hsum, Finset.sum_eq_single ⊤ (fun b _ hb => absurd (hT' b) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    simp [hT' π, hbt, h1]
  · have huniv : (Finset.univ : Finset (Setoid T)) = {⊥, ⊤} := by
      ext σ
      simpa using hall σ
    rw [huniv, Finset.sum_pair hbt] at hsum
    rcases hall π with rfl | rfl
    · rw [ite_eq_right (Ne.symm hbt), ite_eq_left rfl]
      linarith
    · rw [ite_eq_left (rfl : (⊤ : Setoid T) = ⊤), ite_eq_right hbt]
      ring

/-- **For at most two terminals the laws of finite bond networks form a closed set.** -/
theorem isClosed_bondLaws_of_card_le_two {T : Type*} [Finite T] (hT : Nat.card T ≤ 2) :
    IsClosed (bondLaws T) := by
  rw [show bondLaws T = bondClosure T from
    (bondLaws_subset_bondClosure T).antisymm (bondClosure_subset_bondLaws_of_card_le_two hT)]
  exact isClosed_bondClosure T

/-! ### At least three terminals -/

/-- A law of a bond network on three terminals with positive probabilities of `⊥` and `⊤`: two
edges `{0, 1}` and `{0, 2}` of probability `1 / 2`. -/
theorem exists_mem_bondLaws_bot_pos_top_pos :
    ∃ μ ∈ bondLaws (Fin 3), 0 < μ ⊥ ∧ 0 < μ ⊤ := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨pathLaw 0 1 2 (1 / 2) (1 / 2), pathLaw_mem_bondLaws 0 1 2 h h, ?_, ?_⟩
  · rw [pathLaw_bot (by decide) (by decide)]
    norm_num
  · rw [pathLaw_top (by decide) (by decide) (by decide)]
    norm_num

/-- **For three terminals the laws of finite bond networks do not form a closed set**: otherwise
`min (μ ⊥) (μ ⊤)` would attain its maximum on them. -/
theorem not_isClosed_bondLaws_fin_three : ¬IsClosed (bondLaws (Fin 3)) := by
  intro hcl
  have hcpt : IsCompact (bondLaws (Fin 3)) := by
    rw [← hcl.closure_eq]
    exact isCompact_bondClosure (Fin 3)
  obtain ⟨μ₀, hμ₀, h0, h1⟩ := exists_mem_bondLaws_bot_pos_top_pos
  obtain ⟨μ, hμ, hmax⟩ := hcpt.exists_isMaxOn ⟨μ₀, hμ₀⟩
    (f := fun ν => min (ν ⊥) (ν ⊤)) (by fun_prop)
  have hpos : 0 < min (μ ⊥) (μ ⊤) := (lt_min h0 h1).trans_le (hmax hμ₀)
  obtain ⟨ν, hν, hbot, htop⟩ :=
    exists_mem_bondLaws_bot_lt_top_lt hμ (lt_min_iff.1 hpos).1 (lt_min_iff.1 hpos).2
  exact (not_lt.2 (hmax hν)) (lt_min_iff.2 ⟨(min_le_left _ _).trans_lt hbot,
    (min_le_right _ _).trans_lt htop⟩)

/-- **Restriction to fewer terminals.** If the laws of finite bond networks with the terminals `T`
form a closed set, then so do those with the terminals `S`, for an injection `S → T`. -/
theorem isClosed_bondLaws_of_injective {S T : Type*} [Finite S] [Finite T] {ι : S → T}
    (hι : ι.Injective) (h : IsClosed (bondLaws T)) : IsClosed (bondLaws S) := by
  refine isClosed_of_closure_subset fun ν hν => ?_
  have hmap : lawMap ι ν ∈ bondLaws T := h.closure_subset
    (map_mem_closure (continuous_lawMap ι) hν fun _ h' => lawMap_mem_bondLaws ι h')
  rw [← lawComap_lawMap hι ν]
  exact lawComap_mem_bondLaws ι hmap

/-- **The laws of finite bond networks form a closed set exactly for at most two terminals.** -/
theorem isClosed_bondLaws_iff (T : Type*) [Finite T] :
    IsClosed (bondLaws T) ↔ Nat.card T ≤ 2 := by
  refine ⟨fun h => ?_, isClosed_bondLaws_of_card_le_two⟩
  by_contra hT
  have := Fintype.ofFinite T
  obtain ⟨ι⟩ : Nonempty (Fin 3 ↪ T) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega)
  exact not_isClosed_bondLaws_fin_three (isClosed_bondLaws_of_injective ι.injective h)

end Percolation
