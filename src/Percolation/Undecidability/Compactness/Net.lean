/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Partrec
public import ComputableAnalysis.Computability.Primrec.Nat
public import PosetLaws.Laws.TotalVariation
public import Percolation.Undecidability.Compactness.Rate
public import Percolation.Undecidability.Enumeration.GridLaws

/-!
# Grid laws and computable nets of the closed law spaces

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1, part 1.

A law with at most `N` random hyperedges is the law of a network on `Fin n ⊕ Fin (2 ^ N)` with
`N + n` hyperedges. Rounding its probabilities to multiples of `1 / (g + 1)` moves the law by at
most `(N + n) / (g + 1)` in total variation, and the rational laws of all such networks form a
computable list (`gridLaws`). The uniform nets of `LawSpacesComputablyCompact`, with their sizes
from the explicit influence bound, are in `Percolation.Undecidability.Compactness.ExplicitNet`.

* `Network.tvDist_termLaw_le`: total variation at most `∑ e, |p e - p' e|` between the laws of one
  network with two vectors of probabilities; `Network.exists_grid_tvDist_le`: rounding the
  probabilities.
* `exists_grid_of_mem_randomRankLaws`: a law with at most `N` random hyperedges is near a grid law.
* `isComputablyCompact_of_net`: computable nets for a fixed number of terminals give computable
  compactness.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-! ### Rounding the probabilities -/

/-- **The law is Lipschitz in the probabilities**: for two vectors of probabilities the laws are
within total variation `∑ e, |p e - p' e|` (change one coordinate at a time). -/
theorem Network.tvDist_termLaw_le {V T E : Type*} [Finite T] [Fintype E] [DecidableEq E]
    (G : Network V E) (t : T → V) {p p' : E → ℝ}
    (hp : IsBias p) (hp' : IsBias p') :
    tvDist (G.termLaw t p) (G.termLaw t p') ≤ ∑ e, |p e - p' e| := by
  classical
  let r (s : Finset E) : E → ℝ := fun e => if e ∈ s then p' e else p e
  have hr (s : Finset E) : IsBias (r s) := fun e => by
    simp only [r]
    split_ifs
    exacts [hp' e, hp e]
  have key (s : Finset E) :
      tvDist (G.termLaw t p) (G.termLaw t (r s)) ≤ ∑ e ∈ s, |p e - p' e| := by
    induction s using Finset.induction_on with
    | empty => simp [r, tvDist]
    | insert a s ha ih =>
      have hra : r (insert a s) = Function.update (r s) a (p' a) := by
        funext e
        rcases eq_or_ne e a with rfl | he
        · simp [r]
        · simp [r, he]
      have hstep : tvDist (G.termLaw t (r s)) (G.termLaw t (r (insert a s))) ≤ |p a - p' a| := by
        have hras : r s a = p a := by simp [r, ha]
        rw [hra, G.termLaw_update_eq_add_sub_smul_lawDiff t (r s) a (p' a), hras]
        unfold tvDist
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel_left, abs_neg, abs_mul,
          ← Finset.mul_sum]
        rw [mul_div_assoc, abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (by linarith [G.sum_abs_lawDiff_le_two t (hr s) a])
      calc tvDist (G.termLaw t p) (G.termLaw t (r (insert a s)))
          ≤ tvDist (G.termLaw t p) (G.termLaw t (r s)) +
              tvDist (G.termLaw t (r s)) (G.termLaw t (r (insert a s))) :=
            PosetLaws.Laws.tvDist_triangle _ _ _
        _ ≤ ∑ e ∈ s, |p e - p' e| + |p a - p' a| := add_le_add ih hstep
        _ = ∑ e ∈ insert a s, |p e - p' e| := by rw [Finset.sum_insert ha, add_comm]
  have hru : r Finset.univ = p' := funext fun e => by simp [r]
  simpa [hru] using key Finset.univ

/-- **Rounding the probabilities** to multiples of `1 / (g + 1)` moves the law by at most
`|E| / (g + 1)` in total variation. -/
theorem Network.exists_grid_tvDist_le {V T E : Type*} [Finite T] [Fintype E] [DecidableEq E]
    (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p) (g : ℕ) :
    ∃ a : E → ℕ, (∀ e, a e ≤ g + 1) ∧
      tvDist (G.termLaw t p) (G.termLaw t fun e => (a e : ℝ) / (g + 1)) ≤
        Fintype.card E / (g + 1) := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hx (e : E) : 0 ≤ p e * (g + 1) := mul_nonneg (hp e).1 hg.le
  refine ⟨fun e => ⌊p e * (g + 1)⌋₊, fun e => Nat.floor_le_of_le ?_, ?_⟩
  · push_cast
    exact mul_le_of_le_one_left hg.le (hp e).2
  · refine (G.tvDist_termLaw_le t hp (isBias_natCast_div fun e => Nat.floor_le_of_le ?_)).trans ?_
    · push_cast
      exact mul_le_of_le_one_left hg.le (hp e).2
    calc ∑ e, |p e - (⌊p e * (g + 1)⌋₊ : ℝ) / (g + 1)| ≤ ∑ _e : E, 1 / ((g : ℝ) + 1) :=
          Finset.sum_le_sum fun e _ => by
            have h1 := Nat.floor_le (hx e)
            have h2 := Nat.lt_floor_add_one (p e * (g + 1))
            have heq : p e - (⌊p e * (g + 1)⌋₊ : ℝ) / (g + 1) =
                (p e * (g + 1) - ⌊p e * (g + 1)⌋₊) / (g + 1) := by
              field_simp
            rw [heq, abs_of_nonneg (div_nonneg (by linarith) hg.le)]
            exact div_le_div_of_nonneg_right (by linarith) hg.le
      _ = Fintype.card E / (g + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- A law with at most `N` random hyperedges of at most `k` members is within `1 / (2 (j + 1))` of
the law of a network on `Fin n ⊕ Fin (2 ^ N)` with `N + n` hyperedges of at most `k` members, with
probabilities that are multiples of `1 / (g + 1)`, once `2 (j + 1) (N + n) ≤ g`. -/
theorem exists_grid_of_mem_randomRankLaws {n k N j g : ℕ} {ν : Setoid (Fin n) → ℝ}
    (hν : ν ∈ randomRankLaws (Fin n) k N) (hg : 2 * (j + 1) * (N + n) ≤ g) :
    ∃ (G : Network (Fin n ⊕ Fin (2 ^ N)) (Fin (N + n))) (a : Fin (N + n) → ℕ),
      (∀ e, (G.members e).card ≤ k) ∧ (∀ e, a e ≤ g + 1) ∧
        tvDist ν (G.termLaw Sum.inl fun e => (a e : ℝ) / (g + 1)) ≤ 1 / (2 * (j + 1)) := by
  obtain ⟨G, p, hG, hp, -, rfl⟩ := exists_shape_of_mem_randomRankLaws (M := N + n) (by simp) hν
  obtain ⟨a, ha, htv⟩ := G.exists_grid_tvDist_le Sum.inl hp g
  refine ⟨G, a, hG, ha, htv.trans ?_⟩
  have hg' : (2 * (j + 1) * (N + n) : ℝ) ≤ g := by exact_mod_cast hg
  rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

/-! ### Nets for a fixed number of terminals -/

/-- **Nets for a fixed number of terminals** from computable lists of vectors on `ℕ`, read through
`partitionCode`. -/
theorem isComputablyCompact_of_net {n : ℕ} {K : Set (Setoid (Fin n) → ℝ)} (hK : IsCompact K)
    {net : ℕ → List (RatVec ℕ)} (hnet : Computable net)
    (hmem : ∀ j, ∀ q ∈ net j, q.onPartitions n ∈ K)
    (hcov : ∀ j, ∀ μ ∈ K, ∃ q ∈ net j, tvDist μ (q.onPartitions n) ≤ 1 / (j + 1)) :
    IsComputablyCompact K := by
  refine ⟨hK, fun j => (net j).map (RatVec.comap partitionCode), Computable.list_map hnet
    ((PosetLaws.Undecidability.primrec_ratVec_comap partitionCode).to_comp.comp
      Computable.snd).to₂, fun j => ⟨?_, ?_⟩⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    rw [RatVec.toFun_comap_partitionCode]
    exact hmem j q hq
  · intro μ hμ
    obtain ⟨q, hq, h⟩ := hcov j μ hμ
    exact ⟨_, List.mem_map_of_mem hq, by rwa [RatVec.toFun_comap_partitionCode]⟩

end Percolation
