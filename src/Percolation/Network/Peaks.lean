/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Fresh
public import Percolation.Network.Cluster

/-!
# Two peaks and their common neighbours

The network `Network.peaks κ` has two peaks and the middle vertices `k : κ`, and every middle vertex
is joined to both peaks by an edge. Let every edge be open with probability `p`, let `b` be a middle
vertex, and let `π = 1 - (1 - p²) ^ (|κ| - 1)` be the probability that one of the other middle
vertices joins the peaks. Then the peak `a` is joined to the other peak `a'` and to its neighbour
`b` with probabilities whose difference is `(1 - p) (π - p)` (`Network.bernProb_peaks_sub`). So the
other peak, at distance `2`, beats the neighbour exactly when `π > p`.

Source: the chapter on percolation on graphs of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {κ : Type*} [DecidableEq κ]

/-- **Two peaks**: the peaks are `inl false` and `inl true`, and the edge `(i, k)` joins the peak
`i` to the middle vertex `inr k`. -/
def peaks (κ : Type*) [DecidableEq κ] : Network (Bool ⊕ κ) (Bool × κ) where
  members e := {.inl e.1, .inr e.2}

/-- The ends of an edge. -/
@[simp]
theorem members_peaks (e : Bool × κ) : (peaks κ).members e = {.inl e.1, .inr e.2} :=
  rfl

/-- The network is a bond network. -/
theorem isBond_peaks : (peaks κ).IsBond := fun _ => card_le_two

variable {ω : Bool × κ → Bool}

private theorem peaks_conn_edge {i : Bool} {k : κ} (h : ω (i, k) = true) :
    (peaks κ).conn ω (.inl i) (.inr k) :=
  conn_of_mem_members h (by simp) (by simp)

/-- The peaks are joined exactly when some middle vertex has two open edges. -/
theorem conn_peaks_inl_iff : (peaks κ).conn ω (.inl false) (.inl true) ↔
    ∃ k, ω (false, k) = true ∧ ω (true, k) = true := by
  refine ⟨fun h => ?_, fun ⟨k, h1, h2⟩ =>
    Setoid.trans' _ (peaks_conn_edge h1) (Setoid.symm' _ (peaks_conn_edge h2))⟩
  by_contra! hno
  -- the first peak and its open neighbours are closed under the open edges
  have := (peaks κ).mem_of_conn
    (W := {v | v = .inl false ∨ ∃ k, v = .inr k ∧ ω (false, k) = true})
    (fun ⟨i, k⟩ he x hx hxW y hy => by
      obtain rfl : i = false := by
        by_contra hi
        obtain rfl : i = true := by simpa using hi
        simp only [members_peaks, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp at hxW
        · exact hno k (by simpa using hxW) he
      simp only [members_peaks, mem_insert, mem_singleton] at hy
      exact hy.imp id fun hy => ⟨k, hy, he⟩) h (.inl rfl)
  simp at this

/-- The first peak is joined to the middle vertex `b` exactly when their edge is open, or the other
edge at `b` is open and another middle vertex joins the peaks. -/
theorem conn_peaks_inr_iff {b : κ} : (peaks κ).conn ω (.inl false) (.inr b) ↔
    ω (false, b) = true ∨
      ω (true, b) = true ∧ ∃ k ≠ b, ω (false, k) = true ∧ ω (true, k) = true := by
  constructor
  · intro h
    by_contra! hno
    obtain ⟨h1, h2⟩ := hno
    by_cases hb : ω (true, b) = true
    · -- the first peak and its open neighbours are closed under the open edges
      have := (peaks κ).mem_of_conn
        (W := {v | v = .inl false ∨ ∃ k, v = .inr k ∧ ω (false, k) = true})
        (fun ⟨i, k⟩ he x hx hxW y hy => by
          obtain rfl : i = false := by
            by_contra hi
            obtain rfl : i = true := by simpa using hi
            simp only [members_peaks, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp at hxW
            · have hk : ω (false, k) = true := by simpa using hxW
              exact h2 hb k (fun hkb => h1 (hkb ▸ hk)) hk he
          simp only [members_peaks, mem_insert, mem_singleton] at hy
          exact hy.imp id fun hy => ⟨k, hy, he⟩) h (.inl rfl)
      exact h1 (by simpa using this)
    · -- both edges at `b` are closed
      have := (peaks κ).mem_of_conn (W := {v | v ≠ .inr b}) (fun ⟨i, k⟩ he x _ _ y hy => by
        simp only [members_peaks, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp
        · rintro hk
          obtain rfl := Sum.inr_injective hk
          cases i
          exacts [h1 he, hb he]) h (by simp)
      exact this rfl
  · rintro (h | ⟨h, k, -, h1, h2⟩)
    · exact peaks_conn_edge h
    · exact Setoid.trans' _ (conn_peaks_inl_iff.2 ⟨k, h1, h2⟩) (peaks_conn_edge h)

variable [Fintype κ]

/-- **The other peak against a neighbour**: if every edge is open with probability `p` and
`π = 1 - (1 - p²) ^ (|κ| - 1)`, then `P(a ↔ a') - P(a ↔ b) = (1 - p) (π - p)` for the peaks `a`,
`a'` and every middle vertex `b`. -/
theorem bernProb_peaks_sub (p : ℝ) (b : κ) :
    bernProb (fun _ => p) {ω | (peaks κ).conn ω (.inl false) (.inl true)} -
        bernProb (fun _ => p) {ω | (peaks κ).conn ω (.inl false) (.inr b)} =
      (1 - p) * (1 - (1 - p ^ 2) ^ (Fintype.card κ - 1) - p) := by
  classical
  -- the indicators of the edges and of the event `J` that no other middle vertex joins the peaks
  set X : Bool → (Bool × κ → Bool) → ℝ := fun i ω => if ω (i, b) = true then 1 else 0 with hX
  set J : (Bool × κ → Bool) → ℝ := fun ω => ∏ k ∈ univ.erase b,
    (1 - (if ω (false, k) = true then 1 else 0) * if ω (true, k) = true then 1 else 0) with hJ
  have hXd (i : Bool) : DependsOn (X i) {(i, b)} := fun ω ω' h => by simp [hX, h (i, b) rfl]
  have hE (e : Bool × κ) :
      bernExp (fun _ => p) (fun ω => if ω e = true then (1 : ℝ) else 0) = p := by
    have h := bernProb_forall_mem (fun _ : Bool × κ => p) {e}
    rw [prod_singleton, ← bernExp_ite_one] at h
    exact (bernExp_congr _ fun ω => if_congr (by simp) rfl rfl).trans h
  have hpair {e e' : Bool × κ} (h : e ≠ e') : bernExp (fun _ => p) (fun ω =>
      (if ω e = true then (1 : ℝ) else 0) * if ω e' = true then 1 else 0) = p ^ 2 := by
    rw [bernExp_mul_of_dependsOn _ (s := {e}) (t := {e'}) (by simpa using h)
      (fun ω ω' h => by simp [h e rfl]) fun ω ω' h => by simp [h e' rfl], hE, hE, sq]
  have hJE : bernExp (fun _ => p) J = (1 - p ^ 2) ^ (Fintype.card κ - 1) := by
    rw [hJ, bernExp_prod_of_dependsOn _ (D := fun k => {(false, k), (true, k)})]
    · simp only [bernExp_sub, bernExp_const]
      rw [prod_congr rfl fun k _ => by rw [hpair (by simp : (false, k) ≠ (true, k))], prod_const,
        card_erase_of_mem (mem_univ b), card_univ]
    · intro k _ k' _ hkk'
      simpa [Set.disjoint_left] using hkk'
    · intro k _ ω ω' h
      simp [h (false, k) (by simp), h (true, k) (by simp)]
  have hJ1 {ω : Bool × κ → Bool}
      (h : ∃ k ≠ b, ω (false, k) = true ∧ ω (true, k) = true) : J ω = 0 := by
    obtain ⟨k, hkb, h1, h2⟩ := h
    exact prod_eq_zero (mem_erase.2 ⟨hkb, mem_univ k⟩) (by simp [h1, h2])
  have hJ0 {ω : Bool × κ → Bool}
      (h : ¬∃ k ≠ b, ω (false, k) = true ∧ ω (true, k) = true) : J ω = 1 :=
    prod_eq_one fun k hk => by
      push Not at h
      by_cases h1 : ω (false, k) = true
      · simp [h k (mem_erase.1 hk).1 h1]
      · simp [h1]
  have hJd : DependsOn J {e | e.2 ≠ b} := fun ω ω' h => prod_congr rfl fun k hk => by
    rw [h (false, k) (mem_erase.1 hk).1, h (true, k) (mem_erase.1 hk).1]
  -- the difference of the two indicators
  have hpt : bernProb (fun _ => p) {ω | (peaks κ).conn ω (.inl false) (.inl true)} -
      bernProb (fun _ => p) {ω | (peaks κ).conn ω (.inl false) (.inr b)} =
        bernExp (fun _ => p) fun ω => 1 - J ω - X false ω - X true ω + X false ω * X true ω +
          J ω * X true ω := by
    rw [← bernExp_ite_one, ← bernExp_ite_one, ← bernExp_sub]
    refine bernExp_congr _ fun ω => ?_
    have hiff : (∃ k, ω (false, k) = true ∧ ω (true, k) = true) ↔
        (∃ k ≠ b, ω (false, k) = true ∧ ω (true, k) = true) ∨
          ω (false, b) = true ∧ ω (true, b) = true := by
      constructor
      · rintro ⟨k, hk⟩
        rcases eq_or_ne k b with rfl | hkb
        exacts [.inr hk, .inl ⟨k, hkb, hk⟩]
      · rintro (⟨k, -, hk⟩ | hb)
        exacts [⟨k, hk⟩, ⟨b, hb⟩]
    simp only [conn_peaks_inl_iff, conn_peaks_inr_iff, hiff, hX]
    by_cases h : ∃ k ≠ b, ω (false, k) = true ∧ ω (true, k) = true
    · rw [hJ1 h]
      by_cases h0 : ω (false, b) = true <;> by_cases h1 : ω (true, b) = true <;>
        simp [h, h0, h1]
    · rw [hJ0 h]
      by_cases h0 : ω (false, b) = true <;> by_cases h1 : ω (true, b) = true <;>
        simp [h, h0, h1]
  have hJX : bernExp (fun _ => p) (fun ω => J ω * X true ω) =
      (1 - p ^ 2) ^ (Fintype.card κ - 1) * p := by
    rw [bernExp_mul_of_dependsOn _ (by simp) hJd (hXd true), hJE]
    exact congrArg _ (hE (true, b))
  have hXX : bernExp (fun _ => p) (fun ω => X false ω * X true ω) = p ^ 2 := hpair (by simp)
  have hX1 (i : Bool) : bernExp (fun _ => p) (X i) = p := hE (i, b)
  rw [hpt, bernExp_add, bernExp_add, bernExp_sub, bernExp_sub, bernExp_sub, bernExp_const, hJX, hXX,
    hJE, hX1, hX1]
  ring

end Percolation.Network
