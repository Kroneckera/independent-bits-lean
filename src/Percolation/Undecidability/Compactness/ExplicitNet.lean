/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairBudget
public import PosetLaws.Undecidability.Compactness.RationalTest
public import Percolation.Undecidability.Compactness.Net
public import Percolation.Undecidability.Statements

/-!
# Computable nets from a summable influence bound

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1, part 1.

Let `M m` bound the weighted influences `∑ i, min (p i) (1 - p i) I_i` on the connection of two
terminals in every network with `m` random hyperedges (`WeightedInfluenceBound`). If
`∑ (M m / m) ²` converges, a limit of laws of `n` terminals is within squared Euclidean distance
`2 (n choose 2) ² ∑_{m > N} (M m / m) ² ≤ 4 n⁴ ∑_{m > N} (M m / m) ²` of a law with at most `N`
random hyperedges (`Percolation.Undecidability.Compactness.Rate`). So a computable size `N n j`
whose tail is small enough gives uniform computable nets
(`lawSpacesComputablyCompact_of_tail`). With a tail at most `c / ln B` beyond `2 ^ (32 B)` for
`B ≥ b₀`, which the explicit thinned-arm bound gives, the tower `2 ^ (32 B)`,
`B = b₀ + 2 ^ (8 c n⁴ 2 ^ (n n) (j + 1) ²)`, is such a size (`explicitNetSize`). The tower is
never evaluated: every estimate on it is symbolic (`Real.log_pow`, monotonicity).

* `WeightedInfluenceBound.exists_mem_randomRankLaws_sum_sq_le`,
  `WeightedInfluenceBound.exists_mem_randomHyperLaws_sum_sq_le`: a law with at most `N` random
  hyperedges near a limit of laws.
* `rankNetOfSize`, `hyperNetOfSize`: the nets for a size function;
  `lawSpacesComputablyCompact_of_tail`.
* `explicitNetSize`, `lawSpacesComputablyCompact_of_le_div_log`: the tower-sized nets.
* `LawSpacesComputablyCompact.isComputablyCompact_closure_rankLaws`,
  `LawSpacesComputablyCompact.isComputablyCompact_closure_hyperLaws`: the nets for a fixed number
  of terminals.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-! ### Laws with few random hyperedges near a limit of laws -/

namespace WeightedInfluenceBound

variable {T : Type*} [Fintype T] {M : ℕ → ℝ}

/-- The steps beyond `N` sum to at most `4 |T|⁴ ∑_{m > N} (M m / m) ²`. -/
private theorem tsum_ite_choose_le (T : Type*) [Fintype T] (f : ℕ → ℝ) (N : ℕ) :
    ∑' m : ℕ, (if N < m then 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * f m ^ 2 else 0) ≤
      4 * (Fintype.card T : ℝ) ^ 4 * ∑' m : ℕ, if N < m then f m ^ 2 else 0 := by
  have hc : 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 ≤ 4 * (Fintype.card T : ℝ) ^ 4 := by
    have h : ((Fintype.card T).choose 2 : ℝ) ≤ (Fintype.card T : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow _ 2
    calc 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 ≤ 4 * ((Fintype.card T : ℝ) ^ 2) ^ 2 := by
          gcongr
          norm_num
      _ = 4 * (Fintype.card T : ℝ) ^ 4 := by ring
  calc _ = 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * ∑' m : ℕ, if N < m then f m ^ 2 else 0 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m => by split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (tsum_nonneg fun m => by split_ifs <;> positivity)

/-- **Approximation in squared Euclidean distance**, hyperedges of at most `k` members: if
`∑ (M m / m) ²` converges, every law of the closure is within squared distance
`4 |T|⁴ ∑_{m > N} (M m / m) ²` of a law with at most `N` random hyperedges. -/
theorem exists_mem_randomRankLaws_sum_sq_le (hI : WeightedInfluenceBound T M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (k N : ℕ) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (rankLaws T k)) :
    ∃ ν ∈ randomRankLaws T k N, ∑ π, (ν π - μ π) ^ 2 ≤
      4 * (Fintype.card T : ℝ) ^ 4 * ∑' m : ℕ, if N < m then (M m / m) ^ 2 else 0 := by
  obtain ⟨ν, hν, hνμ⟩ := exists_sqInfDist_eq (isCompact_randomRankLaws (T := T) k N)
    (randomRankLaws_nonempty T k N) μ
  exact ⟨ν, hν, hνμ.trans_le <|
    (hI.sqInfDist_randomRankLaws_le_tsum hM k N hμ).trans (tsum_ite_choose_le T _ N)⟩

/-- **Approximation in squared Euclidean distance**, hyperedge networks. -/
theorem exists_mem_randomHyperLaws_sum_sq_le (hI : WeightedInfluenceBound T M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (N : ℕ) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hyperLaws T)) :
    ∃ ν ∈ randomHyperLaws T N, ∑ π, (ν π - μ π) ^ 2 ≤
      4 * (Fintype.card T : ℝ) ^ 4 * ∑' m : ℕ, if N < m then (M m / m) ^ 2 else 0 := by
  obtain ⟨ν, hν, hνμ⟩ := exists_sqInfDist_eq (isCompact_randomHyperLaws (T := T) N)
    (randomHyperLaws_nonempty T N) μ
  exact ⟨ν, hν, hνμ.trans_le <|
    (hI.sqInfDist_randomHyperLaws_le_tsum hM N hμ).trans (tsum_ite_choose_le T _ N)⟩

end WeightedInfluenceBound

/-! ### Nets of a given size -/

/-- **Total variation from the squared distance** on `n` terminals: if
`∑ π, (ν π - μ π) ^ 2 ≤ S` and `2 ^ (n n) S ≤ (1 / (j + 1)) ^ 2`, then `μ` and `ν` are within
`1 / (2 (j + 1))`, since there are at most `2 ^ (n n)` partitions. -/
theorem tvDist_le_one_div_of_sum_sq_le {n j : ℕ} {μ ν : Setoid (Fin n) → ℝ} {S : ℝ}
    (h : ∑ π, (ν π - μ π) ^ 2 ≤ S) (hS : 2 ^ (n * n) * S ≤ (1 / (j + 1)) ^ 2) :
    tvDist μ ν ≤ 1 / (2 * (j + 1)) := by
  have hK : (Fintype.card (Setoid (Fin n)) : ℝ) ≤ 2 ^ (n * n) := by
    rw [Fintype.card_eq_nat_card]
    exact_mod_cast (Setoid.natCard_le_two_pow (V := Fin n)).trans_eq (by rw [Nat.card_fin])
  have hKS : (Fintype.card (Setoid (Fin n)) : ℝ) * ∑ π, (ν π - μ π) ^ 2 ≤ (1 / (j + 1)) ^ 2 :=
    (mul_le_mul hK h (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans hS
  calc tvDist μ ν = tvDist ν μ := PosetLaws.Laws.tvDist_comm μ ν
    _ ≤ √(Fintype.card (Setoid (Fin n))) / 2 * √(∑ π, (ν π - μ π) ^ 2) :=
        PosetLaws.Laws.tvDist_le_sqrt_mul ν μ
    _ = √((Fintype.card (Setoid (Fin n)) : ℝ) * ∑ π, (ν π - μ π) ^ 2) / 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
    _ ≤ √((1 / (j + 1)) ^ 2) / 2 := by gcongr
    _ = 1 / (2 * (j + 1)) := by
        rw [Real.sqrt_sq (by positivity), div_div, mul_comm]

/-- The uniform nets with `N n j` random hyperedges for hyperedges of at most `k` members on `n`
terminals at accuracy `1 / (j + 1)`, argument `(n, k, j)`: the grid laws of the networks on
`Fin n ⊕ Fin (2 ^ N n j)` with `N n j + n` hyperedges and probabilities that are multiples of
`1 / (g + 1)`, `g = 2 (j + 1) (N n j + n)`. -/
def rankNetOfSize (N : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : List (RatVec ℕ) :=
  gridLaws (x.1, x.2.1, 2 ^ N x.1 x.2.2, N x.1 x.2.2 + x.1,
    2 * (x.2.2 + 1) * (N x.1 x.2.2 + x.1))

/-- The uniform nets with `N n j` random hyperedges for hyperedge networks on `n` terminals at
accuracy `1 / (j + 1)`, argument `(n, j)`: as `rankNetOfSize`, with hyperedges of at most
`n + 2 ^ N n j` members. -/
def hyperNetOfSize (N : ℕ → ℕ → ℕ) (x : ℕ × ℕ) : List (RatVec ℕ) :=
  gridLaws (x.1, x.1 + 2 ^ N x.1 x.2, 2 ^ N x.1 x.2, N x.1 x.2 + x.1,
    2 * (x.2 + 1) * (N x.1 x.2 + x.1))

/-- The grid `2 (j + 1) (N n j + n)` of the nets is computable in `(n, j)`. -/
private theorem computable_netGrid {N : ℕ → ℕ → ℕ} {α : Type*} [Primcodable α] {n j : α → ℕ}
    (hN : Computable₂ N) (hn : Computable n) (hj : Computable j) :
    Computable fun x => 2 * (j x + 1) * (N (n x) (j x) + n x) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Computable.succ.comp hj)) (Primrec.nat_add.to_comp.comp (hN.comp hn hj) hn)

/-- The nets of a computable size are computable. -/
theorem computable_rankNetOfSize {N : ℕ → ℕ → ℕ} (hN : Computable₂ N) :
    Computable (rankNetOfSize N) := by
  have hn : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have hS : Computable fun x : ℕ × ℕ × ℕ => N x.1 x.2.2 := hN.comp hn hj
  exact primrec_gridLaws.to_comp.comp (hn.pair (hk.pair
    ((Primrec.nat_pow.to_comp.comp (Computable.const 2) hS).pair
      ((Primrec.nat_add.to_comp.comp hS hn).pair (computable_netGrid hN hn hj)))))

/-- The nets of a computable size are computable, hyperedge networks. -/
theorem computable_hyperNetOfSize {N : ℕ → ℕ → ℕ} (hN : Computable₂ N) :
    Computable (hyperNetOfSize N) := by
  have hn : Computable fun x : ℕ × ℕ => x.1 := Computable.fst
  have hj : Computable fun x : ℕ × ℕ => x.2 := Computable.snd
  have hS : Computable fun x : ℕ × ℕ => N x.1 x.2 := hN.comp hn hj
  have h2S : Computable fun x : ℕ × ℕ => 2 ^ N x.1 x.2 :=
    Primrec.nat_pow.to_comp.comp (Computable.const 2) hS
  exact primrec_gridLaws.to_comp.comp (hn.pair ((Primrec.nat_add.to_comp.comp hn h2S).pair
    (h2S.pair ((Primrec.nat_add.to_comp.comp hS hn).pair (computable_netGrid hN hn hj)))))

section Cover

variable {M : ℕ → ℝ} {N : ℕ → ℕ → ℕ} {n : ℕ}

/-- Two halves `1 / (2 (j + 1))` of a triangle make `1 / (j + 1)`. -/
private theorem tvDist_le_of_le_half {P : Type*} [Fintype P] {μ ν ρ : P → ℝ}
    {j : ℕ} (h₁ : tvDist μ ν ≤ 1 / (2 * (j + 1))) (h₂ : tvDist ν ρ ≤ 1 / (2 * (j + 1))) :
    tvDist μ ρ ≤ 1 / (j + 1) :=
  (PosetLaws.Laws.tvDist_triangle μ ν ρ).trans <| (add_le_add h₁ h₂).trans_eq <| by
    field_simp
    ring

/-- **The nets of a given size cover the closure**, hyperedges of at most `k` members: if the
tail beyond `N n j` is small, every law of the closure is within `1 / (j + 1)` of a vector of
`rankNetOfSize N (n, k, j)`. -/
theorem exists_mem_rankNetOfSize_tvDist_le (hI : WeightedInfluenceBound (Fin n) M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (k j : ℕ)
    (htail : 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 *
      ∑' m : ℕ, if N n j < m then (M m / m) ^ 2 else 0) ≤ (1 / (j + 1)) ^ 2)
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ closure (rankLaws (Fin n) k)) :
    ∃ r ∈ rankNetOfSize N (n, k, j), tvDist μ (r.onPartitions n) ≤ 1 / (j + 1) := by
  obtain ⟨ν, hν, hsq⟩ := hI.exists_mem_randomRankLaws_sum_sq_le hM k (N n j) hμ
  rw [Fintype.card_fin] at hsq
  obtain ⟨G, a, hG, ha, h⟩ :=
    exists_grid_of_mem_randomRankLaws hν (le_refl (2 * (j + 1) * (N n j + n)))
  obtain ⟨r, hr, hra⟩ := exists_mem_gridLaws G a hG ha
  exact ⟨r, hr, hra ▸ tvDist_le_of_le_half (tvDist_le_one_div_of_sum_sq_le hsq htail) h⟩

/-- **The nets of a given size cover the closure**, hyperedge networks. -/
theorem exists_mem_hyperNetOfSize_tvDist_le (hI : WeightedInfluenceBound (Fin n) M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (j : ℕ)
    (htail : 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 *
      ∑' m : ℕ, if N n j < m then (M m / m) ^ 2 else 0) ≤ (1 / (j + 1)) ^ 2)
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ closure (hyperLaws (Fin n))) :
    ∃ r ∈ hyperNetOfSize N (n, j), tvDist μ (r.onPartitions n) ≤ 1 / (j + 1) := by
  obtain ⟨ν, hν, hsq⟩ := hI.exists_mem_randomHyperLaws_sum_sq_le hM (N n j) hμ
  rw [Fintype.card_fin] at hsq
  rw [randomHyperLaws_eq_randomRankLaws, Fintype.card_fin] at hν
  obtain ⟨G, a, hG, ha, h⟩ :=
    exists_grid_of_mem_randomRankLaws hν (le_refl (2 * (j + 1) * (N n j + n)))
  obtain ⟨r, hr, hra⟩ := exists_mem_gridLaws G a hG ha
  exact ⟨r, hr, hra ▸ tvDist_le_of_le_half (tvDist_le_one_div_of_sum_sq_le hsq htail) h⟩

end Cover

/-- **Uniform computable nets from a computable tail**: if `M` bounds the weighted influences for
every number of terminals, `∑ (M m / m) ²` converges, and a computable `N n j` makes
`2 ^ (n n) 4 n⁴ ∑_{m > N n j} (M m / m) ² ≤ 1 / (j + 1) ²`, then the closures of the law spaces
are uniformly computably compact. -/
theorem lawSpacesComputablyCompact_of_tail {M : ℕ → ℝ}
    (hI : ∀ n, WeightedInfluenceBound (Fin n) M) (hM : Summable fun m : ℕ => (M m / m) ^ 2)
    {N : ℕ → ℕ → ℕ} (hN : Computable₂ N)
    (htail : ∀ n j : ℕ, 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 *
      ∑' m : ℕ, if N n j < m then (M m / m) ^ 2 else 0) ≤ (1 / (j + 1)) ^ 2) :
    LawSpacesComputablyCompact :=
  ⟨⟨rankNetOfSize N, computable_rankNetOfSize hN, fun n k j =>
    ⟨fun _ hr => onPartitions_mem_rankLaws_of_mem_gridLaws hr, fun _ hμ =>
      exists_mem_rankNetOfSize_tvDist_le (hI n) hM k j (htail n j) hμ⟩⟩,
    hyperNetOfSize N, computable_hyperNetOfSize hN, fun n j =>
    ⟨fun _ hr => rankLaws_subset_hyperLaws _ _ (onPartitions_mem_rankLaws_of_mem_gridLaws hr),
      fun _ hμ => exists_mem_hyperNetOfSize_tvDist_le (hI n) hM j (htail n j) hμ⟩⟩

/-! ### The tower-sized nets -/

/-- The scale of the explicit nets for `n` terminals at accuracy `1 / (j + 1)`, given a threshold
`b₀` and a constant `c` of the tail: `B = b₀ + 2 ^ (8 c n⁴ 2 ^ (n n) (j + 1) ²)`. -/
def explicitNetScale (b₀ c n j : ℕ) : ℕ :=
  b₀ + 2 ^ (8 * c * n ^ 4 * 2 ^ (n * n) * (j + 1) ^ 2)

/-- The size of the explicit nets: `2 ^ (32 B)` random hyperedges, `B = explicitNetScale`. -/
def explicitNetSize (b₀ c n j : ℕ) : ℕ :=
  2 ^ (32 * explicitNetScale b₀ c n j)

/-- The scale of the explicit nets is at least the threshold. -/
theorem le_explicitNetScale (b₀ c n j : ℕ) : b₀ ≤ explicitNetScale b₀ c n j :=
  Nat.le_add_right _ _

/-- The size of the explicit nets is primitive recursive. -/
theorem primrec_explicitNetSize (b₀ c : ℕ) : Primrec₂ (explicitNetSize b₀ c) := by
  have hn4 : Primrec fun x : ℕ × ℕ => x.1 ^ 4 := Primrec.nat_pow.comp Primrec.fst (Primrec.const 4)
  have h2n : Primrec fun x : ℕ × ℕ => 2 ^ (x.1 * x.1) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  have hj2 : Primrec fun x : ℕ × ℕ => (x.2 + 1) ^ 2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 2)
  have hK : Primrec fun x : ℕ × ℕ => 8 * c * x.1 ^ 4 * 2 ^ (x.1 * x.1) * (x.2 + 1) ^ 2 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const (8 * c)) hn4)
      h2n) hj2
  have hB : Primrec fun x : ℕ × ℕ => explicitNetScale b₀ c x.1 x.2 :=
    Primrec.nat_add.comp (Primrec.const b₀) (Primrec.nat_pow.comp (Primrec.const 2) hK)
  exact Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 32) hB)

/-- `8 c n⁴ 2 ^ (n n) (j + 1) ² ln 2 ≤ ln B` at the explicit scale `B`, from `2 ^ K ≤ B`. -/
private theorem mul_log_two_le_log_explicitNetScale (b₀ c n j : ℕ) :
    ((8 * c * n ^ 4 * 2 ^ (n * n) * (j + 1) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (explicitNetScale b₀ c n j) := by
  have h2K : ((2 ^ (8 * c * n ^ 4 * 2 ^ (n * n) * (j + 1) ^ 2) : ℕ) : ℝ) ≤
      (explicitNetScale b₀ c n j : ℝ) :=
    Nat.cast_le.2 (Nat.le_add_left _ _)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h2K
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h2K

/-- **The explicit size suffices**: if the tail of `f` beyond `2 ^ (32 B)` is at most `c / ln B`
for every `B ≥ b₀`, then `2 ^ (n n) 4 n⁴ ∑_{m > N} f m ≤ 1 / (j + 1) ²` at
`N = explicitNetSize b₀ c n j`, since `ln B ≥ 8 c n⁴ 2 ^ (n n) (j + 1) ² ln 2` and
`ln 2 ≥ 1 / 2`. -/
theorem two_pow_mul_tsum_ite_explicitNetSize_le {f : ℕ → ℝ} {b₀ c : ℕ}
    (ht : ∀ B : ℕ, b₀ ≤ B →
      ∑' m : ℕ, (if 2 ^ (32 * B) < m then f m else 0) ≤ c / Real.log B) (n j : ℕ) :
    2 ^ (n * n) * (4 * (n : ℝ) ^ 4 *
      ∑' m : ℕ, if explicitNetSize b₀ c n j < m then f m else 0) ≤ (1 / (j + 1)) ^ 2 := by
  set L := Real.log (explicitNetScale b₀ c n j)
  set X : ℝ := 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 * c) with hXdef
  have hX : 0 ≤ X := by positivity
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))]
  -- `X (j + 1) ² = K / 2 ≤ K ln 2 ≤ ln B` with `K = 8 c n⁴ 2 ^ (n n) (j + 1) ²`
  have hXL : X * (j + 1) ^ 2 ≤ L := by
    have hK : (0 : ℝ) ≤ ((8 * c * n ^ 4 * 2 ^ (n * n) * (j + 1) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have h := mul_le_mul_of_nonneg_left hlog2 hK
    have hK2 : X * (j + 1) ^ 2 =
        ((8 * c * n ^ 4 * 2 ^ (n * n) * (j + 1) ^ 2 : ℕ) : ℝ) * (1 / 2) := by
      simp only [hXdef]
      push_cast
      ring
    linarith [mul_log_two_le_log_explicitNetScale b₀ c n j]
  have hL : 0 ≤ L := (mul_nonneg hX (by positivity)).trans hXL
  calc 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 *
        ∑' m : ℕ, if explicitNetSize b₀ c n j < m then f m else 0)
      ≤ 2 ^ (n * n) * (4 * (n : ℝ) ^ 4 * (c / L)) := by
        gcongr
        exact ht _ (le_explicitNetScale b₀ c n j)
    _ = X / L := by simp only [hXdef]; ring
    _ ≤ (1 / (j + 1)) ^ 2 := by
        refine div_le_of_le_mul₀ hL (by positivity) ?_
        calc X = (1 / (j + 1)) ^ 2 * (X * (j + 1) ^ 2) := by field_simp
          _ ≤ (1 / (j + 1)) ^ 2 * L := by gcongr

/-- **Uniform computable nets from a logarithmic tail**: if `M` bounds the
weighted influences for every number of terminals, `∑ (M m / m) ²` converges, and its tail beyond
`2 ^ (32 B)` is at most `c / ln B` for every `B ≥ b₀`, then the nets of `explicitNetSize b₀ c`
random hyperedges show that the closures of the law spaces are uniformly computably compact. -/
theorem lawSpacesComputablyCompact_of_le_div_log {M : ℕ → ℝ}
    (hI : ∀ n, WeightedInfluenceBound (Fin n) M) (hM : Summable fun m : ℕ => (M m / m) ^ 2)
    {b₀ c : ℕ} (ht : ∀ B : ℕ, b₀ ≤ B →
      ∑' m : ℕ, (if 2 ^ (32 * B) < m then (M m / m) ^ 2 else 0) ≤ c / Real.log B) :
    LawSpacesComputablyCompact :=
  lawSpacesComputablyCompact_of_tail hI hM (primrec_explicitNetSize b₀ c).to_comp
    (two_pow_mul_tsum_ite_explicitNetSize_le ht)

/-! ### Nets for a fixed number of terminals -/

namespace LawSpacesComputablyCompact

/-- **The closure of the laws of hyperedges of at most `k` members on `n` terminals is computably
compact**, given uniform computable nets. -/
theorem isComputablyCompact_closure_rankLaws (h : LawSpacesComputablyCompact) (n k : ℕ) :
    IsComputablyCompact (closure (rankLaws (Fin n) k)) := by
  obtain ⟨⟨net, hnet, hcl⟩, -⟩ := h
  exact isComputablyCompact_of_net
    (isCompact_closure_of_subset_hyperLaws (rankLaws_subset_hyperLaws _ k))
    (hnet.comp (Computable.pair (Computable.const n) (Computable.pair (Computable.const k)
      Computable.id))) (fun j q hq => subset_closure ((hcl n k j).1 q hq))
    (fun j μ hμ => (hcl n k j).2 μ hμ)

/-- **The closure of the laws of hyperedge networks on `n` terminals is computably compact**,
given uniform computable nets. -/
theorem isComputablyCompact_closure_hyperLaws (h : LawSpacesComputablyCompact) (n : ℕ) :
    IsComputablyCompact (closure (hyperLaws (Fin n))) := by
  obtain ⟨-, net, hnet, hcl⟩ := h
  exact isComputablyCompact_of_net (isCompact_closure_of_subset_hyperLaws subset_rfl)
    (hnet.comp (Computable.pair (Computable.const n) Computable.id))
    (fun j q hq => subset_closure ((hcl n j).1 q hq)) (fun j μ hμ => (hcl n j).2 μ hμ)

end LawSpacesComputablyCompact

end Percolation
