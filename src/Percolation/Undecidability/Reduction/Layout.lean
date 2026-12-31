/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Register

/-!
# Registers and leaves among numbered terminals

The explicit tests use `b` registers of `R` terminals, a root and `L` leaves. The register `i` has
the terminals `R i, …, R i + R - 1`, the root is the terminal `R b`, and the leaf `j` is the
terminal `R b + 1 + j`; so `R b + 1 + L` terminals are used (`layoutMap`). A leaf stores the
probability that it is joined to the root.

* `leafPairs R b J`: the leaves of the list `J` are joined to the root.
* `connReading_witness`: under the law of independent leaves with the probabilities `q j` and
  independent registers with the laws `ρ i`, the leaves of `J` and a connection event of a register
  have the product of the probabilities.
* `connReading_witness_leafPairs`, `connReading_witness_shiftPairs`: the leaves and a register
  alone.
* `leak_witness`: under this law the registers are not joined to other terminals.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {R b L n : ℕ}

/-- The numbers of the terminals of the registers, the root and the leaves. -/
def layoutMap (h : R * b + 1 + L ≤ n) : (Fin b × Fin R) ⊕ Option (Fin L) ↪ Fin n where
  toFun
    | .inl (i, a) => ⟨R * i + a, by
        have h₁ : R * (i + 1) ≤ R * b := Nat.mul_le_mul_left R i.isLt
        have h₂ := a.isLt
        rw [Nat.mul_succ] at h₁
        omega⟩
    | .inr none => ⟨R * b, by omega⟩
    | .inr (some j) => ⟨R * b + 1 + j, by omega⟩
  inj' := by
    have hlt (i : Fin b) (a : Fin R) : R * (i : ℕ) + a < R * b := by
      have h₁ : R * (i + 1) ≤ R * b := Nat.mul_le_mul_left R i.isLt
      have h₂ := a.isLt
      rw [Nat.mul_succ] at h₁
      omega
    rintro (⟨i, a⟩ | _ | j) (⟨i', a'⟩ | _ | j') h <;> simp only [Fin.mk.injEq] at h
    · have hR : 0 < R := (Nat.zero_le _).trans_lt a.isLt
      have h₁ : (i : ℕ) = i' := by
        have := congrArg (· / R) h
        simpa [Nat.mul_add_div hR, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt a'.isLt] using this
      obtain rfl := Fin.ext h₁
      rw [Fin.ext (Nat.add_left_cancel h)]
    · have := hlt i a
      omega
    · have := hlt i a
      omega
    · have := hlt i' a'
      omega
    · rfl
    · omega
    · have := hlt i' a'
      omega
    · omega
    · rw [Fin.ext (by omega : (j : ℕ) = j')]

/-- The leaves of the list `J` are joined to the root. -/
def leafPairs (R b : ℕ) (J : List ℕ) : List (ℕ × ℕ) :=
  J.map fun j => (R * b, R * b + 1 + j)

/-- `leafPairs` is primitive recursive. -/
@[fun_prop]
theorem primrec_leafPairs {α : Type*} [Primcodable α] {R b : α → ℕ} {J : α → List ℕ}
    (hR : Primrec R) (hb : Primrec b) (hJ : Primrec J) :
    Primrec fun a => leafPairs (R a) (b a) (J a) := by
  unfold leafPairs
  primrec

section Events

variable (h : R * b + 1 + L ≤ n)

/-- The event that the leaves of `J` are joined to the root, as an event of the trace on the root
and the leaves. -/
private theorem connEvent_leafPairs {J : List ℕ} (hJL : ∀ j ∈ J, j < L) :
    connEvent n (leafPairs R b J) = {π | π.comap (fun c => layoutMap h (.inr c)) ∈
      {σ : Setoid (Option (Fin L)) |
        ∀ j ∈ univ.filter fun j : Fin L => (j : ℕ) ∈ J, σ none (some j)}} := by
  ext π
  simp only [mem_connEvent, leafPairs, List.forall_mem_map, Set.mem_ofPred_eq, mem_filter, mem_univ,
    true_and]
  exact ⟨fun h' j hj => h' j hj (by omega) (by omega), fun h' j hj _ _ => h' ⟨j, hJL j hj⟩ hj⟩

/-- A connection event of the register `i`, as an event of the trace on the register. -/
private theorem connEvent_shiftPairs (i : Fin b) {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, e.1 < R ∧ e.2 < R) : connEvent n (shiftPairs (R * i) l) =
      {π | π.comap (fun a => layoutMap h (.inl (i, a))) ∈ connEvent R l} := by
  have hi : R * (i : ℕ) + R ≤ R * b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left R i.isLt
  ext π
  simp only [mem_connEvent, shiftPairs, List.forall_mem_map, Set.mem_ofPred_eq]
  refine forall₂_congr fun e he => ?_
  have h₁ := (hl e he).1
  have h₂ := (hl e he).2
  exact ⟨fun h' _ _ => h' (by omega) (by omega), fun h' _ _ => h' h₁ h₂⟩

/-- A product over the leaves of a list without repetitions. -/
private theorem prod_filter_mem (q : ℕ → ℝ) {J : List ℕ} (hJ : J.Nodup) (hJL : ∀ j ∈ J, j < L) :
    ∏ j ∈ univ.filter fun j : Fin L => (j : ℕ) ∈ J, q j = (J.map q).prod := by
  rw [← List.prod_toFinset _ hJ]
  refine prod_bij (fun j _ => (j : ℕ)) (fun j hj => ?_) (fun _ _ _ _ => Fin.ext) (fun j hj => ?_)
    fun _ _ => rfl
  · simpa using hj
  · rw [List.mem_toFinset] at hj
    exact ⟨⟨j, hJL j hj⟩, by simpa using hj, rfl⟩

end Events

section Witness

variable (h : R * b + 1 + L ≤ n) (q : ℕ → ℝ) {ρ : Fin b → Setoid (Fin R) → ℝ}

/-- **No leaks**: the registers are not joined to other terminals. -/
theorem leak_witness {n₀ : ℕ} (hn₀ : n₀ ≤ n) (i : Fin b) :
    leak n₀ (R * i) R (witnessLaw (layoutMap h) (fun j : Fin L => q j) ρ) = 0 := by
  have hi : R * (i : ℕ) + R ≤ R * b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left R i.isLt
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_leakPairs.1 he
  refine lawProb_witnessLaw_eq_zero _ _ _ fun π hπ => ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩,
    hπ e (List.mem_singleton_self e) (by omega) (by omega), ?_, ?_⟩
  · rw [ne_eq, Fin.mk.injEq]
    omega
  -- the first terminal belongs to the register `i` only
  rintro (_ | i') ⟨c, hc⟩
  · have hc' := congrArg Fin.val hc
    rcases c with _ | j
    · change R * b = e.1 at hc'
      omega
    · change R * b + 1 + j = e.1 at hc'
      omega
  · change Fin R at c
    have hc' : R * (i' : ℕ) + c = e.1 := congrArg Fin.val hc
    have hR : 0 < R := (Nat.zero_le _).trans_lt c.isLt
    have hii' : (i' : ℕ) = i := by
      have h₅ : e.1 / R = i' := by
        rw [← hc', Nat.mul_add_div hR, Nat.div_eq_of_lt c.isLt, add_zero]
      have h₆ : e.1 / R = i := Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by
        rw [mul_comm, Nat.mul_succ]
        exact h₂)
      omega
    rintro ⟨d, hd⟩
    change Fin R at d
    have hd' : R * (i' : ℕ) + d = e.2 := congrArg Fin.val hd
    have := d.isLt
    rw [hii'] at hd'
    omega

variable (hρ : ∀ i, ∑ σ, ρ i σ = 1)
include hρ

/-- The probability that the leaves of `J` are joined to the root. -/
theorem connReading_witness_leafPairs {J : List ℕ} (hJ : J.Nodup) (hJL : ∀ j ∈ J, j < L) :
    connReading (witnessLaw (layoutMap h) (fun j : Fin L => q j) ρ) (leafPairs R b J) =
      (J.map q).prod := by
  rw [connReading_def, connEvent_leafPairs h hJL, ← lawProb_lawComap,
    lawComap_witnessLaw_leaves _ _ hρ, lawProb_leafLaw_forall, prod_filter_mem q hJ hJL]

/-- **The probabilities under independent leaves and registers**: the leaves of `J` are joined to
the root and the connection event `l` of the register `i` occurs with the product of the
probabilities. -/
theorem connReading_witness {J : List ℕ} (hJ : J.Nodup) (hJL : ∀ j ∈ J, j < L) (i : Fin b)
    {l : List (ℕ × ℕ)} (hl : ∀ e ∈ l, e.1 < R ∧ e.2 < R) :
    connReading (witnessLaw (layoutMap h) (fun j : Fin L => q j) ρ)
      (leafPairs R b J ++ shiftPairs (R * i) l) = (J.map q).prod * connReading (ρ i) l := by
  rw [connReading_def, connEvent_append, connEvent_leafPairs h hJL, connEvent_shiftPairs h i hl,
    lawProb_witnessLaw_inter _ _ hρ, lawProb_leafLaw_forall, prod_filter_mem q hJ hJL,
    connReading_def]

/-- The probability of a connection event of a register. -/
theorem connReading_witness_shiftPairs (i : Fin b) {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, e.1 < R ∧ e.2 < R) :
    connReading (witnessLaw (layoutMap h) (fun j : Fin L => q j) ρ) (shiftPairs (R * i) l) =
      connReading (ρ i) l := by
  simpa [leafPairs] using connReading_witness h q hρ List.nodup_nil (by simp) i hl

end Witness

end Percolation
