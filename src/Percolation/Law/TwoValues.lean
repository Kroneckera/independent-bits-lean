/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.FourTerminals
public import Percolation.Law.HyperedgeRank

/-!
# Laws with two values

Let `σ ≠ π` be partitions of a finite set `T` of terminals and `0 < t < 1`. The law `coinLaw t σ π`
has the mass `1 - t` at `σ` and the mass `t` at `π`. When is it the law of an increasing function of
independent bits, of a network, or of a network whose hyperedges have at most `k` members? In each
case the answer is the same for the laws themselves and for their limits.

* `coinLaw_mem_closure_finiteImageLaws_iff`: increasing functions of independent bits. One of the
  partitions has to be finer than the other.
* `coinLaw_mem_closure_hyperLaws_iff`: networks. One of the partitions has to arise from the other
  by uniting some of its blocks to one block, `π = σ ⊔ Setoid.block S`.
* `coinLaw_mem_closure_rankLaws_iff`: networks whose hyperedges have at most `k ≥ 2` members. One of
  the partitions has to arise from the other by uniting at most `k` blocks, `#S ≤ k`.

If the condition holds, one random bit, or one random hyperedge together with sure edges, is enough
(`coinLaw_mem_finiteImageLaws`, `coinLaw_sup_block_mem_rankLaws`).
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Undecidability PosetLaws.Laws
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {T : Type*} [Finite T] {t : ℝ} {σ π : Setoid T}

/-! ### The conditions are sufficient -/

/-- A point mass is the law of a network with sure edges. -/
theorem single_mem_rankLaws {k : ℕ} (hk : 2 ≤ k) (σ : Setoid T) : Pi.single σ 1 ∈ rankLaws T k := by
  classical
  have := Fintype.ofFinite T
  -- an edge for every pair, which is open when the two points are joined by `σ`
  let G : Network T (T × T) := ⟨fun x => {x.1, x.2}⟩
  let ω : T × T → Bool := fun x => decide (σ x.1 x.2)
  have hσ : G.termPartition id ω = σ := by
    refine le_antisymm (Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_) fun x y hxy =>
      Network.conn_of_mem_members (e := (x, y)) (by simpa [ω] using hxy) (by simp [G])
        (by simp [G])
    have he' : σ e.1 e.2 := by simpa [ω] using he
    simp only [G, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [σ.refl' _, he', σ.symm' he', σ.refl' _]
  rw [← hσ, ← G.termLaw_ite]
  exact G.termLaw_mem_rankLaws hk (fun _ => card_le_two.trans hk) id fun e => by
    split_ifs <;> simp

/-- **One random hyperedge**: if `π` arises from `σ` by uniting the blocks that meet a set `S` of at
most `k` points, the law with the values `σ` and `π` is the law of a network with one random
hyperedge, with the members `S`, and with sure edges. -/
theorem coinLaw_sup_block_mem_rankLaws (ht : t ∈ Set.Icc 0 1) {k : ℕ} (hk : 2 ≤ k) (σ : Setoid T)
    {S : Finset T} (hS : #S ≤ k) : coinLaw t σ (σ ⊔ Setoid.block S) ∈ rankLaws T k := by
  classical
  have h : lawJoin (Pi.single σ 1) (hyperedgeLaw S t) = coinLaw t σ (σ ⊔ Setoid.block S) := by
    funext ρ
    rw [lawJoin_apply, sum_eq_single_of_mem σ (mem_univ σ) fun σ' _ hσ' => by simp [hσ']]
    have h1 : ∑ τ, (if σ ⊔ τ = ρ then hyperedgeLaw S t τ else 0) =
        lawProb (hyperedgeLaw S t) {τ | σ ⊔ τ = ρ} := by
      simp only [lawProb_def, Set.indicator_apply, Set.mem_ofPred_eq]
    simp only [Pi.single_eq_same, one_mul]
    rw [h1, lawProb_hyperedgeLaw]
    simp only [Set.mem_ofPred_eq, sup_bot_eq]
    rw [← lawProb_singleton (coinLaw _ _ _), lawProb_coinLaw]
    simp only [Set.mem_singleton_iff]
    exact add_comm _ _
  rw [← h]
  exact lawJoin_mem_rankLaws (single_mem_rankLaws hk σ) (hyperedgeLaw_mem_rankLaws S ht hS)

/-! ### The conditions are necessary -/

/-- **Increasing functions of independent bits**: the two values are comparable. -/
theorem le_or_le_of_coinLaw_mem (ht0 : 0 < t) (ht1 : t < 1)
    (h : coinLaw t σ π ∈ closure (finiteImageLaws (Setoid T))) : σ ≤ π ∨ π ≤ σ := by
  classical
  by_contra! hno
  have key := lawProb_mul_le_lawProb_inter h (IsUpperSet.Ici σ) (IsUpperSet.Ici π)
  simp only [lawProb_coinLaw, Set.mem_inter_iff, Set.mem_Ici, le_refl, hno.1, hno.2, and_false,
    false_and, ite_true, ite_false, add_zero, zero_add] at key
  exact absurd key (not_le.2 (mul_pos (sub_pos.2 ht1) ht0))

/-- **Networks**: two pairs that are joined by `π` and not by the finer partition `σ` lie in one
block of `π`. -/
theorem rel_of_coinLaw_mem (ht0 : 0 < t) (ht1 : t < 1) (hle : σ ≤ π)
    (h : coinLaw t σ π ∈ closure (hyperLaws T)) {a b c d : T} (hab : π a b) (hab' : ¬σ a b)
    (hcd : π c d) (hcd' : ¬σ c d) : π a c := by
  classical
  by_contra hac
  have hac' : ¬σ a c := fun h' => hac (hle h')
  have key := sqrt_lawProb_add_sqrt_lawProb_le_one h a b c d
  simp only [lawProb_coinLaw, Set.mem_ofPred_eq, hab, hab', hcd, hcd', hac, hac', not_true_eq_false,
    not_false_eq_true, and_true, and_false, ite_true, ite_false, add_zero, zero_add] at key
  -- `√t + √(1 - t) > 1`
  have h1 := Real.sq_sqrt ht0.le
  have h2 := Real.sq_sqrt (sub_pos.2 ht1).le
  have h3 := mul_pos (Real.sqrt_pos.2 ht0) (Real.sqrt_pos.2 (sub_pos.2 ht1))
  nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (1 - t)]

/-- `Setoid.exists_eq_sup_block` for a finite set of terminals. -/
private theorem exists_finset_eq_sup_block (hle : σ ≤ π)
    (h : ∀ a b c d, π a b → ¬σ a b → π c d → ¬σ c d → π a c) :
    ∃ S : Finset T, π = σ ⊔ Setoid.block S ∧ (∀ x ∈ S, ∀ y ∈ S, π x y) ∧
      ∀ x ∈ S, ∀ y ∈ S, σ x y → x = y := by
  obtain ⟨S, hS⟩ := Setoid.exists_eq_sup_block hle h
  lift S to Finset T using S.toFinite
  exact ⟨S, hS⟩

/-- **Laws with two values, for increasing functions of independent bits.** -/
theorem coinLaw_mem_closure_finiteImageLaws_iff (ht0 : 0 < t) (ht1 : t < 1) :
    coinLaw t σ π ∈ closure (finiteImageLaws (Setoid T)) ↔ σ ≤ π ∨ π ≤ σ := by
  refine ⟨le_or_le_of_coinLaw_mem ht0 ht1, ?_⟩
  rintro (h | h)
  · exact subset_closure (coinLaw_mem_finiteImageLaws ⟨ht0.le, ht1.le⟩ h)
  · rw [coinLaw_comm]
    exact subset_closure (coinLaw_mem_finiteImageLaws ⟨by linarith, by linarith⟩ h)

/-- **Laws with two values, for networks.** The law with the masses `1 - t` at `σ` and `t` at `π` is
the law of a network, or a limit of such laws, exactly when one of the partitions arises from the
other by uniting some of its blocks to one block. -/
theorem coinLaw_mem_closure_hyperLaws_iff (ht0 : 0 < t) (ht1 : t < 1) :
    coinLaw t σ π ∈ closure (hyperLaws T) ↔
      ∃ S : Finset T, π = σ ⊔ Setoid.block S ∨ σ = π ⊔ Setoid.block S := by
  constructor
  · intro h
    rcases le_or_le_of_coinLaw_mem ht0 ht1
      (closure_mono (hyperLaws_subset_finiteImageLaws T) h) with hle | hle
    · obtain ⟨S, hS, -⟩ := exists_finset_eq_sup_block hle fun a b c d =>
        rel_of_coinLaw_mem ht0 ht1 hle h
      exact ⟨S, .inl hS⟩
    · rw [coinLaw_comm] at h
      obtain ⟨S, hS, -⟩ := exists_finset_eq_sup_block hle fun a b c d =>
        rel_of_coinLaw_mem (sub_pos.2 ht1) (sub_lt_self 1 ht0) hle h
      exact ⟨S, .inr hS⟩
  · have key : ∀ {t : ℝ} (σ : Setoid T) (S : Finset T), t ∈ Set.Icc 0 1 →
        coinLaw t σ (σ ⊔ Setoid.block S) ∈ closure (hyperLaws T) := fun σ S ht =>
      subset_closure (rankLaws_subset_hyperLaws T _
        (coinLaw_sup_block_mem_rankLaws ht (le_max_left 2 #S) σ (le_max_right 2 #S)))
    rintro ⟨S, h | h⟩
    · exact h ▸ key σ S ⟨ht0.le, ht1.le⟩
    · rw [coinLaw_comm, h]
      exact key π S ⟨by linarith, by linarith⟩

/-- **Bounded hyperedges**: if the hyperedges have at most `k ≥ 2` members, then at most `k` points
that are pairwise joined by `π` can be pairwise separated by the finer partition `σ`. -/
theorem card_le_of_coinLaw_mem (ht0 : 0 < t) (ht1 : t < 1) {k : ℕ} (hk : 2 ≤ k)
    (h : coinLaw t σ π ∈ closure (rankLaws T k)) {S : Finset T}
    (hπ : ∀ x ∈ S, ∀ y ∈ S, π x y) (hσ : ∀ x ∈ S, ∀ y ∈ S, σ x y → x = y) : #S ≤ k := by
  classical
  by_contra! hlt
  -- forget all terminals except `k + 1` points of `S`
  obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq (n := k + 1) hlt
  have hc : Fintype.card S' = k + 1 := by rw [Fintype.card_coe, hcard]
  have hmem : lawComap ((↑) : S' → T) (coinLaw t σ π) ∈
      closure (rankLaws S' (Fintype.card S' - 1)) := by
    rw [hc, Nat.add_sub_cancel]
    exact map_mem_closure (continuous_lawComap _) h fun _ => lawComap_mem_rankLaws _ hk
  have key := mul_le_of_mem_closure_rankLaws (by omega) hmem
  have hσ' : σ.comap ((↑) : S' → T) = ⊥ := le_antisymm (fun (x y : S') hxy =>
    Subtype.ext (hσ x (hS' x.property) y (hS' y.property) hxy)) bot_le
  have hπ' : π.comap ((↑) : S' → T) = ⊤ := Setoid.eq_top_iff.2 fun x y =>
    hπ x (hS' x.property) y (hS' y.property)
  have hne : (⊥ : Setoid S') ≠ ⊤ := by
    have : Nontrivial S' := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact bot_ne_top
  simp only [lawComap_apply_eq_lawProb, lawProb_coinLaw, Set.mem_ofPred_eq, hσ', hπ', hne, hne.symm,
    ite_true, ite_false, add_zero, zero_add] at key
  rw [sub_sub_cancel, sub_self, mul_zero] at key
  exact absurd key (not_le.2 (mul_pos (sub_pos.2 ht1) ht0))

/-- **Laws with two values, for networks with bounded hyperedges.** The law with the masses `1 - t`
at `σ` and `t` at `π` is the law of a network whose hyperedges have at most `k ≥ 2` members, or a
limit of such laws, exactly when one of the partitions arises from the other by uniting at most `k`
of its blocks to one block. -/
theorem coinLaw_mem_closure_rankLaws_iff (ht0 : 0 < t) (ht1 : t < 1) {k : ℕ} (hk : 2 ≤ k) :
    coinLaw t σ π ∈ closure (rankLaws T k) ↔
      ∃ S : Finset T, #S ≤ k ∧ (π = σ ⊔ Setoid.block S ∨ σ = π ⊔ Setoid.block S) := by
  constructor
  · intro h
    have h' := closure_mono (rankLaws_subset_hyperLaws T k) h
    rcases le_or_le_of_coinLaw_mem ht0 ht1
      (closure_mono (hyperLaws_subset_finiteImageLaws T) h') with hle | hle
    · obtain ⟨S, hS, hπ, hσ⟩ := exists_finset_eq_sup_block hle fun a b c d =>
        rel_of_coinLaw_mem ht0 ht1 hle h'
      exact ⟨S, card_le_of_coinLaw_mem ht0 ht1 hk h hπ hσ, .inl hS⟩
    · rw [coinLaw_comm] at h h'
      obtain ⟨S, hS, hσ, hπ⟩ := exists_finset_eq_sup_block hle fun a b c d =>
        rel_of_coinLaw_mem (sub_pos.2 ht1) (sub_lt_self 1 ht0) hle h'
      exact ⟨S, card_le_of_coinLaw_mem (sub_pos.2 ht1) (sub_lt_self 1 ht0) hk h hσ hπ, .inr hS⟩
  · rintro ⟨S, hS, h | h⟩
    · exact h ▸ subset_closure (coinLaw_sup_block_mem_rankLaws ⟨ht0.le, ht1.le⟩ hk σ hS)
    · rw [coinLaw_comm, h]
      exact subset_closure
        (coinLaw_sup_block_mem_rankLaws ⟨by linarith, by linarith⟩ hk π hS)

end Percolation
