/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Monitor.AnchorSound
public import Percolation.Undecidability.Reduction.Monitor.Forbidden
public import Percolation.Undecidability.Reduction.Monitor.Penalty
public import Percolation.Undecidability.Reduction.Monitor.Wiring

/-!
# One extra terminal for the anchor face

Two thinned fans share their last terminal. Wiring either arm to the anchor
recovers the reading of the other, up to two independent bonds.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

open Monitor

/-- Wiring and reading a triple preserves bond realizability. -/
theorem wireTripleMap_mem_bondLaws {n : ℕ} (a b u v : Fin (n + 1))
    {ρ : Setoid (Fin (n + 1)) → ℝ} (hρ : ρ ∈ bondLaws (Fin (n + 1))) :
    pushMass (wireTripleMap a b u v) ρ ∈ bondLaws (Fin 3) := by
  have h := lawComap_mem_bondLaws (![a, u, v] : Fin 3 → Fin (n + 1))
    (lawMap_mem_bondLaws (fun x => if x = b then a else x) hρ)
  rwa [lawComap_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass] at h

/-- Positive bottom mass permits a pair of thinned fans to witness the anchor test. -/
theorem exists_bondLaws_anchorMonitorPoly_pos {n : ℕ} (H : ℕ) (hH : 1 ≤ H)
    {a b u1 u2 : Fin n} (hinj : Function.Injective ![a, b, u1, u2])
    (P : PolyList (Setoid (Fin n))) {μ₀ : Setoid (Fin n) → ℝ}
    (hμ₀ : μ₀ ∈ bondLaws (Fin n)) (hZ0 : μ₀ ∈ zeroFace (anchorForbiddenEvent a b))
    (hO : 0 < μ₀ ⊥) (hP : 0 < P.eval μ₀) :
    ∃ μ ∈ bondLaws (Fin (n + 1)), 0 < (anchorMonitorPoly n H a b u1 u2 P).eval μ := by
  have hau1 : a ≠ u1 := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
  have hau2 : a ≠ u2 := hinj.ne (by decide : (0 : Fin 4) ≠ 3)
  have hbu1 : b ≠ u1 := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
  have hbu2 : b ≠ u2 := hinj.ne (by decide : (1 : Fin 4) ≠ 3)
  have hu12 : u1 ≠ u2 := hinj.ne (by decide : (2 : Fin 4) ≠ 3)
  classical
  obtain ⟨hμ0n, hμ0s⟩ := bondClosure_subset_simplex (subset_closure hμ₀)
  set P0 : ℝ := P.eval μ₀ with hP0def
  set L : ℝ := (penaltyScale P : ℝ) with hLdef
  set s : ℝ := ((H * penaltyScale P : ℕ) : ℝ) with hsdef
  have hL0 : (0 : ℝ) < L := by
    rw [hLdef]
    exact_mod_cast penaltyScale_pos P
  have hs0 : 0 < s := by
    rw [hsdef]
    exact_mod_cast Nat.mul_pos (by omega) (penaltyScale_pos P)
  set q : ℝ := min (1 / 2) (P0 / (16 * L)) with hqdef
  have hq0 : 0 < q := lt_min (by norm_num) (div_pos hP (mul_pos (by norm_num) hL0))
  have hq1 : q ≤ 1 / 2 := min_le_left _ _
  have hqL : L * (4 * q) ≤ P0 / 4 := by
    have h : q * (16 * L) ≤ P0 :=
      (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hL0)).1 (min_le_right _ _)
    linarith
  obtain ⟨μ1, hμ1, hd1pos, hc1gt, hb1, ht1⟩ := exists_thin_fan (4 * s / P0) hq0 hq1
  obtain ⟨hμ1n, hμ1s⟩ := bondClosure_subset_simplex (subset_closure hμ1)
  -- the monitor probabilities of the two wirings depend on `μ₀` only
  obtain ⟨p1, _, hp1F, _, hp1b, _⟩ :=
    monitor_pushMass a u1 u2 hau1 hau2 hu12 hμ₀ hμ1 hμ1
  obtain ⟨p2, _, hp2F, _, hp2b, _⟩ :=
    monitor_pushMass a u2 u1 hau2 hau1 (Ne.symm hu12) hμ₀ hμ1 hμ1
  have hp1n : 0 ≤ p1 := by
    rw [hp1F]
    exact lawComap_nonneg _ (lawMap_nonneg _ hμ0n) _
  have hp2n : 0 ≤ p2 := by
    rw [hp2F]
    exact lawComap_nonneg _ (lawMap_nonneg _ hμ0n) _
  have hp1lt : p1 < 1 := by linarith
  have hp2lt : p2 < 1 := by linarith
  -- the second fan is chosen after the first one and the two monitor probabilities
  set t1 : ℝ := μ1 ⊤ + μ1 (alone 0) + μ1 (alone 1) with ht1def
  have ht1nn : 0 ≤ t1 := by
    rw [ht1def]
    have := hμ1n ⊤
    have := hμ1n (alone 0)
    have := hμ1n (alone 1)
    linarith
  have ht1le : t1 ≤ 1 / 2 := le_trans ht1 hq1
  set d1 : ℝ := μ1 (alone 0) with hd1def
  set B : ℝ := (1 - t1) * (1 - p2) with hBdef
  have hB : 0 < B := mul_pos (by linarith) (by linarith)
  set A1' : ℝ := (1 / 2) * (1 - p1) with hA1'def
  have hA1' : 0 < A1' := mul_pos (by norm_num) (by linarith)
  set ρ2 : ℝ := 2 * (1 + 1 / B) / (A1' * d1) with hρ2def
  have hρ2A : ρ2 * (A1' * d1) = 2 * (1 + 1 / B) :=
    div_mul_cancel₀ _ (mul_pos hA1' hd1pos).ne'
  obtain ⟨μ2, hμ2, hd2pos, hc2gt, hb2, ht2⟩ := exists_thin_fan ρ2 hq0 hq1
  obtain ⟨hμ2n, hμ2s⟩ := bondClosure_subset_simplex (subset_closure hμ2)
  set t2 : ℝ := μ2 ⊤ + μ2 (alone 0) + μ2 (alone 1) with ht2def
  have ht2nn : 0 ≤ t2 := by
    rw [ht2def]
    have := hμ2n ⊤
    have := hμ2n (alone 0)
    have := hμ2n (alone 1)
    linarith
  have ht2le : t2 ≤ 1 / 2 := le_trans ht2 hq1
  set d2 : ℝ := μ2 (alone 0) with hd2def
  -- the two monitor laws
  obtain ⟨p1', t2', hp1F', hmon1, _, ht2'⟩ :=
    monitor_pushMass a u1 u2 hau1 hau2 hu12 hμ₀ hμ1 hμ2
  obtain ⟨p2', t1', hp2F', hmon2', _, ht1'⟩ :=
    monitor_pushMass a u2 u1 hau2 hau1 (Ne.symm hu12) hμ₀ hμ2 hμ1
  have hp1eq : p1' = p1 := hp1F'.trans hp1F.symm
  have hp2eq : p2' = p2 := hp2F'.trans hp2F.symm
  have ht2eq : t2' = t2 := ht2'
  have ht1eq : t1' = t1 := ht1'
  rw [hp1eq, ht2eq] at hmon1
  rw [hp2eq, ht1eq] at hmon2'
  have hswap : lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
      (lawMap (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ1))
      (lawMap (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ2) =
      lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
        (lawMap (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ2))
        (lawMap (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ1) := by
    rw [lawJoin_assoc, lawJoin_comm (lawMap (![a.castSucc, u1.castSucc, Fin.last n] :
      Fin 3 → Fin (n + 1)) μ1) (lawMap (![a.castSucc, u2.castSucc, Fin.last n] :
      Fin 3 → Fin (n + 1)) μ2), ← lawJoin_assoc]
  have hmon2 : pushMass (wireTripleMap a.castSucc u1.castSucc u2.castSucc (Fin.last n))
      (lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
        (lawMap (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ1))
        (lawMap (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ2)) =
      lawJoin (lawJoin μ2 (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p2))
        (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t1) := by
    rw [hswap]
    exact hmon2'
  set ρ := lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
      (lawMap (![a.castSucc, u1.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ1))
      (lawMap (![a.castSucc, u2.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μ2) with hρdef
  have hρbond : ρ ∈ bondLaws (Fin (n + 1)) :=
    lawJoin_mem_bondLaws (lawJoin_mem_bondLaws (lawMap_mem_bondLaws _ hμ₀)
      (lawMap_mem_bondLaws _ hμ1)) (lawMap_mem_bondLaws _ hμ2)
  -- the monitor values
  obtain ⟨hv1a, hv1b⟩ := monitor_values hμ1n hμ1s hp1n hp1lt.le ht2nn (by linarith)
  obtain ⟨hv2a, hv2b⟩ := monitor_values hμ2n hμ2s hp2n hp2lt.le ht1nn (by linarith)
  set M1 := lawJoin (lawJoin μ1 (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p1))
    (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t2) with hM1
  set M2 := lawJoin (lawJoin μ2 (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p2))
    (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t1) with hM2
  -- the anchor polynomial at `ρ`
  refine ⟨ρ, hρbond, ?_⟩
  unfold anchorMonitorPoly
  rw [eval_monitorPoly, hmon1, hmon2]
  -- the glued partition is close to `μ₀` on `Fin n`
  have hbd : ∀ π, |lawComap Fin.castSucc ρ π - μ₀ π| ≤ 4 * q := fun π =>
    glue_close hμ0n hμ0s hμ1n hμ1s hμ2n hμ2s (inj3 hau1) (inj3 hau2) hb1 hb2 π
  have hρle := abs_le_one_of_mem_bondClosure
    (lawComap_mem_bondClosure Fin.castSucc (subset_closure hρbond))
  have hμ0le := abs_le_one_of_mem_bondClosure (subset_closure hμ₀)
  have hPclose : |P.eval (lawComap Fin.castSucc ρ) - P0| ≤ L * (4 * q) :=
    abs_eval_sub_le_penaltyScale P hρle hμ0le (by positivity) hbd
  have hP'half : P0 / 2 ≤ P.eval (lawComap Fin.castSucc ρ) := by
    have := (abs_le.1 hPclose).1
    linarith
  have hZ : lawProb (lawComap Fin.castSucc ρ) (anchorForbiddenEvent a b) ≤ d2 :=
    lawProb_glue_le hau1 hau2 hbu1 hbu2 hu12 hμ₀ hZ0 hμ1 hμ2
  have hD1 : M1 (alone 0) = (1 - t2) * (1 - p1) * d1 := by
    rw [hv1a, hd1def]
    ring
  have hC1 : (1 - t2) * (1 - p1) * rootCov μ1 0 1 2 ≤ rootCov M1 0 1 2 := by
    rw [mul_assoc]
    exact hv1b
  have hD2 : M2 (alone 0) = B * d2 := by
    rw [hv2a, hd2def, hBdef]
    ring
  have hC2 : B * rootCov μ2 0 1 2 ≤ rootCov M2 0 1 2 := by
    rw [hBdef, mul_assoc]
    exact hv2b
  have hA1lo : A1' ≤ (1 - t2) * (1 - p1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hA1pos : 0 < (1 - t2) * (1 - p1) := mul_pos (by linarith) (by linarith)
  exact final_ineq hs0 hP hP'half hd1pos hd2pos hB hA1' hA1lo hA1pos hD1 hC1 hc1gt
    hD2 hC2 hc2gt hρ2A hZ

/-- On the anchor face one additional terminal suffices, provided the input vanishes
at probability laws giving zero mass to the discrete partition. -/
theorem exists_anchor_monitor (n : ℕ) (hn : 4 ≤ n) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {a b u₁ u₂ : Fin n}, Function.Injective ![a, b, u₁, u₂] →
      ∀ P : PolyList (Setoid (Fin n)),
        (∀ μ ∈ simplex (Setoid (Fin n)), μ ⊥ = 0 → P.eval μ = 0) →
        ((∃ μ ∈ bondLaws (Fin n), μ ∈ zeroFace (anchorForbiddenEvent a b) ∧ 0 < P.eval μ) ↔
          ∃ ρ ∈ bondLaws (Fin (n + 1)), 0 < (anchorMonitorPoly n H a b u₁ u₂ P).eval ρ) := by
  obtain ⟨H, hH, hc⟩ := exists_face_witness_of_tiny_zeroFace n (by omega)
  refine ⟨H, by omega, fun {a b u₁ u₂} hinj P hbot => ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ, hz, hp⟩
    have h := bondClosure_subset_simplex (subset_closure hμ)
    exact exists_bondLaws_anchorMonitorPoly_pos H (by omega) hinj P hμ hz
      ((h.1 ⊥).lt_of_ne fun he => hp.ne (hbot μ h he.symm).symm) hp
  · rintro ⟨ρ, hρ, hp⟩
    unfold anchorMonitorPoly at hp
    rw [eval_monitorPoly] at hp
    exact Monitor.recover hH hc _ P (lawComap_mem_bondClosure _ (subset_closure hρ))
      (subset_closure (wireTripleMap_mem_bondLaws _ _ _ _ hρ))
      (subset_closure (wireTripleMap_mem_bondLaws _ _ _ _ hρ)) hp

end Percolation
