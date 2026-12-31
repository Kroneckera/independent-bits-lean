/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Reduction.Monitor.Polynomial
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# Wiring one arm to the anchor

Folding the second triple onto the anchor produces two independent root bonds.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

namespace Monitor

/-- A partition of three terminals in which `i` is isolated is `⊥` or `alone i`. -/
private theorem eq_bot_or_alone_of_isolated (i : Fin 3) {τ : Setoid (Fin 3)}
    (h : ∀ j, j ≠ i → ¬τ i j) : τ = ⊥ ∨ τ = alone i := by
  rcases setoid_fin_three_cases τ with rfl | rfl | ⟨l, rfl⟩
  · exact .inl rfl
  · obtain ⟨j, hj⟩ := exists_ne i
    exact absurd (trivial : (⊤ : Setoid (Fin 3)) i j) (h j hj)
  · by_cases hl : l = i
    · exact .inr (by rw [hl])
    · obtain ⟨j, hji, hjl⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ l := by
        have key : ∀ i l : Fin 3, i ≠ l → ∃ j : Fin 3, j ≠ i ∧ j ≠ l := by decide
        exact key i l (Ne.symm hl)
      exact absurd (alone_rel.2 (.inr ⟨Ne.symm hl, hjl⟩)) (h j hji)

/-- A law on three terminals supported on `⊥` and `alone i` is the law of one hyperedge `{j, k}`
(whose block is `alone i`) with the probability `L (alone i)`. -/
private theorem eq_hyperedgeLaw {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {L : Setoid (Fin 3) → ℝ} (hsum : ∑ π, L π = 1)
    (hsupp : ∀ π, π ≠ ⊥ → π ≠ alone i → L π = 0) :
    L = hyperedgeLaw ({j, k} : Finset (Fin 3)) (L (alone i)) := by
  have hLbot : L ⊥ = 1 - L (alone i) := by
    have hs := hsum
    rw [sum_setoid_fin_three_of_ne L hij hik hjk,
      hsupp ⊤ top_ne_bot (alone_fin_three_ne_top i).symm,
      hsupp (alone j) (alone_fin_three_ne_bot j)
        (alone_fin_three_injective.ne (Ne.symm hij)),
      hsupp (alone k) (alone_fin_three_ne_bot k)
        (alone_fin_three_injective.ne (Ne.symm hik))] at hs
    linarith
  funext π
  rw [hyperedgeLaw_apply, coe_pair, block_pair_fin_three hjk (Ne.symm hij) (Ne.symm hik)]
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨l, rfl⟩
  · simp [hLbot, alone_fin_three_ne_bot]
  · rw [hsupp ⊤ top_ne_bot (alone_fin_three_ne_top i).symm]
    simp [alone_fin_three_ne_top, bot_ne_top]
  · by_cases hl : l = i
    · subst hl
      simp [Ne.symm (alone_fin_three_ne_bot l)]
    · rw [hsupp (alone l) (alone_fin_three_ne_bot l) (fun h => hl (alone_fin_three_injective h))]
      simp [Ne.symm hl, alone_fin_three_injective.eq_iff, Ne.symm (alone_fin_three_ne_bot l)]

/-- Image of `⊤` under `(![0, 0, 2] : Fin 3 → Fin 3)`: the terminals `0`, `2` are joined
and `1` is alone. -/
private theorem map_top : (⊤ : Setoid (Fin 3)).map (![0, 0, 2] : Fin 3 → Fin 3) = alone 1 := by
  have e : Setoid.block ({0, 2} : Set (Fin 3)) = alone 1 :=
    block_pair_fin_three (by decide) (by decide) (by decide)
  rw [← Setoid.block_univ, Setoid.map_block, ← e]
  congr 1
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    fin_cases y <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩

/-- Image of `alone 0` under `(![0, 0, 2] : Fin 3 → Fin 3)`. -/
private theorem map_alone_zero :
    (alone 0 : Setoid (Fin 3)).map (![0, 0, 2] : Fin 3 → Fin 3) = alone 1 := by
  have e1 : Setoid.block ({1, 2} : Set (Fin 3)) = alone 0 :=
    block_pair_fin_three (by decide) (by decide) (by decide)
  have e2 : Setoid.block ({0, 2} : Set (Fin 3)) = alone 1 :=
    block_pair_fin_three (by decide) (by decide) (by decide)
  rw [← e1, Setoid.map_block, ← e2]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩

/-- Image of `alone 1` under `(![0, 0, 2] : Fin 3 → Fin 3)`. -/
private theorem map_alone_one :
    (alone 1 : Setoid (Fin 3)).map (![0, 0, 2] : Fin 3 → Fin 3) = alone 1 := by
  have e : Setoid.block ({0, 2} : Set (Fin 3)) = alone 1 :=
    block_pair_fin_three (by decide) (by decide) (by decide)
  rw [← e, Setoid.map_block]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩

/-- Image of `alone 2` under `(![0, 0, 2] : Fin 3 → Fin 3)`: the terminals `0`, `1`
are identified, so the image is
the finest partition. -/
private theorem map_alone_two :
    (alone 2 : Setoid (Fin 3)).map (![0, 0, 2] : Fin 3 → Fin 3) = ⊥ := by
  have e : Setoid.block ({0, 1} : Set (Fin 3)) = alone 2 :=
    block_pair_fin_three (by decide) (by decide) (by decide)
  rw [← e, Setoid.map_block, ← Setoid.block_singleton (0 : Fin 3)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨0, by simp, rfl⟩

/-- Every partition has image `⊥` or `alone 1` under `(![0, 0, 2] : Fin 3 → Fin 3)`. -/
private theorem map_zero_zero_two_cases (σ : Setoid (Fin 3)) :
    σ.map (![0, 0, 2] : Fin 3 → Fin 3) = ⊥ ∨ σ.map (![0, 0, 2] : Fin 3 → Fin 3) = alone 1 := by
  rcases setoid_fin_three_cases σ with rfl | rfl | ⟨l, rfl⟩
  · exact .inl (Setoid.map_bot _)
  · exact .inr map_top
  · fin_cases l
    · exact .inr map_alone_zero
    · exact .inr map_alone_one
    · exact .inl map_alone_two

/-- The image law of `(![0, 0, 2] : Fin 3 → Fin 3)`: its mass at `⊥` is
`μ ⊥ + μ (alone 2)`, its mass at `alone 1`
is `μ ⊤ + μ (alone 0) + μ (alone 1)`, and it is concentrated on `⊥` and `alone 1`. -/
private theorem lawMap_zero_zero_two (μ : Setoid (Fin 3) → ℝ) :
    lawMap (![0, 0, 2] : Fin 3 → Fin 3) μ ⊥ = μ ⊥ + μ (alone 2) ∧
      lawMap (![0, 0, 2] : Fin 3 → Fin 3) μ (alone 1) = μ ⊤ + μ (alone 0) + μ (alone 1) ∧
      ∀ π, π ≠ ⊥ → π ≠ alone 1 → lawMap (![0, 0, 2] : Fin 3 → Fin 3) μ π = 0 := by
  refine ⟨?_, ?_, fun π h0 h1 => ?_⟩
  · rw [lawMap_apply, sum_setoid_fin_three, Fin.sum_univ_three]
    simp [map_top, map_alone_zero, map_alone_one, map_alone_two,
      alone_fin_three_ne_bot]
  · rw [lawMap_apply, sum_setoid_fin_three, Fin.sum_univ_three]
    simp [map_top, map_alone_zero, map_alone_one, map_alone_two,
      fun i => (alone_fin_three_ne_bot i).symm]
    ring
  · rw [lawMap_apply]
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right fun hπ => ?_
    rcases map_zero_zero_two_cases σ with h | h
    · exact h0 (hπ.symm.trans h)
    · exact h1 (hπ.symm.trans h)

/-- The mass of `alone 2` under a one-hyperedge law on the pair `{0, 1}`. -/
private theorem hyperedge_alone_two (p : ℝ) :
    hyperedgeLaw ({0, 1} : Finset (Fin 3)) p (alone 2) = p := by
  rw [hyperedgeLaw_apply, coe_pair, block_pair_fin_three (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)]
  simp [fun i => (alone_fin_three_ne_bot i).symm]

/-- The image of a law lives on the range of the map. -/
private theorem le_block_of_lawMap {S T : Type*} [Finite S] (f : S → T)
    (μ : Setoid S → ℝ) {b : Setoid T} (hb : lawMap f μ b ≠ 0) :
    b ≤ Setoid.block (Set.range f) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Setoid S, σ.map f = b := by
    by_contra hcon
    exact hb (Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => hcon ⟨σ, h⟩)
  rw [← hσ]
  exact Setoid.map_le_block_range σ f

/-- The trace of the finest partition along an injective map is the finest partition. -/
private theorem comap_bot_of_injective {S T : Type*} {g : T → S}
    (hg : Function.Injective g) : (⊥ : Setoid S).comap g = ⊥ :=
  Setoid.ext fun a b => by
    change (⊥ : Setoid S) (g a) (g b) ↔ (⊥ : Setoid T) a b
    exact hg.eq_iff

/-- The mass of `⊥` of a trace along an injective map is at least the mass of `⊥` of the law. -/
private theorem bot_le_lawComap {S T : Type*} [Finite S] {g : T → S}
    (hg : Function.Injective g) {ν : Setoid S → ℝ} (hν : ∀ σ, 0 ≤ ν σ) :
    ν ⊥ ≤ lawComap g ν ⊥ := by
  rw [lawComap_apply]
  have h := Finset.single_le_sum (f := fun σ : Setoid S => if σ.comap g = ⊥ then ν σ else 0)
    (fun σ _ => by split_ifs <;> simp [hν σ]) (Finset.mem_univ (⊥ : Setoid S))
  simpa [comap_bot_of_injective hg] using h

/-- The mass of `⊥` of an image law is at least the mass of `⊥` of the law. -/
private theorem bot_le_lawMap {S T : Type*} [Finite S] (f : S → T)
    {ν : Setoid S → ℝ} (hν : ∀ σ, 0 ≤ ν σ) : ν ⊥ ≤ lawMap f ν ⊥ := by
  rw [lawMap_apply]
  have h := Finset.single_le_sum (f := fun σ : Setoid S => if σ.map f = ⊥ then ν σ else 0)
    (fun σ _ => by split_ifs <;> simp [hν σ]) (Finset.mem_univ (⊥ : Setoid S))
  simpa [Setoid.map_bot] using h

/-- The trace along `mx` of a partition lying below the block of the range of `k` (which misses
the last terminal) isolates the index `2`. -/
private theorem comap_two_isolated {n : ℕ} {k : Fin n → Fin (n + 1)}
    (hk : ∀ z, k z ≠ Fin.last n) {σ : Setoid (Fin (n + 1))}
    (hσ : σ ≤ Setoid.block (Set.range k)) {mx : Fin 3 → Fin (n + 1)}
    (hmx : ∀ j, mx j = Fin.last n ↔ j = 2) :
    σ.comap mx = ⊥ ∨ σ.comap mx = alone 2 := by
  refine eq_bot_or_alone_of_isolated 2 fun j hj h => ?_
  have h' : σ (mx 2) (mx j) := h
  have hb := Setoid.le_def.1 hσ h'
  rw [Setoid.block_rel] at hb
  rcases hb with e | ⟨⟨z, hz⟩, -⟩
  · exact absurd ((hmx j).1 (e.symm.trans ((hmx 2).2 rfl))) hj
  · exact hk z (hz.trans ((hmx 2).2 rfl))

/-- **The monitor of the glued law.** Gluing a fan `μx` on `(a, x, last)` and a fan `μy` on
`(a, y, last)` to the base law `μ₀`, the monitor which wires `y` to `a` and reads `(a, x, last)`
has the law of the join of `μx` with two independent hyperedges, whose probabilities are the
masses of `alone 2` and of the trace `![0, 0, 2]`-image of `μy`. -/
theorem monitor_pushMass {n : ℕ} (a x y : Fin n) (hax : a ≠ x) (hay : a ≠ y)
    (hxy : x ≠ y) {μ₀ : Setoid (Fin n) → ℝ} (hμ₀ : μ₀ ∈ bondLaws (Fin n))
    {μx μy : Setoid (Fin 3) → ℝ} (hμx : μx ∈ bondLaws (Fin 3)) (hμy : μy ∈ bondLaws (Fin 3)) :
    ∃ p t : ℝ,
      p = lawComap (![a.castSucc, x.castSucc, Fin.last n] : Fin 3 → Fin (n + 1))
          (lawMap (fun z : Fin n => if Fin.castSucc z = y.castSucc then a.castSucc
            else Fin.castSucc z) μ₀) (alone 2) ∧
      pushMass (wireTripleMap a.castSucc y.castSucc x.castSucc (Fin.last n))
          (lawJoin (lawJoin (lawMap Fin.castSucc μ₀)
            (lawMap (![a.castSucc, x.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μx))
            (lawMap (![a.castSucc, y.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) μy)) =
        lawJoin (lawJoin μx (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p))
          (hyperedgeLaw ({0, 2} : Finset (Fin 3)) t) ∧
      p ≤ 1 - μ₀ ⊥ ∧ t = μy ⊤ + μy (alone 0) + μy (alone 1) := by
  obtain ⟨hμ0nn, hμ0s⟩ := bondClosure_subset_simplex (subset_closure hμ₀)
  obtain ⟨hμxn, hμxs⟩ := bondClosure_subset_simplex (subset_closure hμx)
  obtain ⟨hμyn, hμys⟩ := bondClosure_subset_simplex (subset_closure hμy)
  have hay' : a.castSucc ≠ y.castSucc := fun h => hay (Fin.castSucc_injective _ h)
  have hxy' : x.castSucc ≠ y.castSucc := fun h => hxy (Fin.castSucc_injective _ h)
  have hlast_y : Fin.last n ≠ y.castSucc := (Fin.castSucc_lt_last y).ne'
  have h2 : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
  have h3 : x.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last x).ne
  have hax' : a.castSucc ≠ x.castSucc := fun h => hax (Fin.castSucc_injective _ h)
  have hmx : Function.Injective (![a.castSucc, x.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h2, Ne.symm h3]
  have hmx_last : ∀ j : Fin 3,
      (![a.castSucc, x.castSucc, Fin.last n] : Fin 3 → Fin (n + 1)) j = Fin.last n ↔ j = 2 := by
    intro j
    fin_cases j <;> simp [h2, h3]
  have hk : ∀ z : Fin n, (fun u : Fin (n + 1) => if u = y.castSucc then a.castSucc else u)
      (Fin.castSucc z) ≠ Fin.last n := by
    intro z
    dsimp only
    split_ifs
    · exact h2
    · exact (Fin.castSucc_lt_last z).ne
  unfold wireTripleMap
  set w : Fin (n + 1) → Fin (n + 1) := fun u => if u = y.castSucc then a.castSucc else u
    with hw
  set mx : Fin 3 → Fin (n + 1) := ![a.castSucc, x.castSucc, Fin.last n] with hmx_def
  set my : Fin 3 → Fin (n + 1) := ![a.castSucc, y.castSucc, Fin.last n] with hmy_def
  set g : Fin 3 → Fin 3 := ![0, 0, 2] with hg_def
  have hF1 : w ∘ mx = mx := by
    funext i
    fin_cases i <;> simp [hw, hmx_def, hxy', hlast_y]
  have hF2 : w ∘ my = mx ∘ g := by
    funext i
    fin_cases i <;> simp [hw, hmx_def, hmy_def, hg_def, hlast_y]
  have hA : lawMap w (lawMap Fin.castSucc μ₀) = lawMap (fun z => w (Fin.castSucc z)) μ₀ :=
    (lawMap_comp w Fin.castSucc μ₀).symm
  have hB : lawMap w (lawMap mx μx) = lawMap mx μx := by
    rw [← lawMap_comp, hF1]
  have hC : lawMap w (lawMap my μy) = lawMap mx (lawMap g μy) := by
    rw [← lawMap_comp, ← lawMap_comp, hF2]
  have hpush : ∀ ν : Setoid (Fin (n + 1)) → ℝ,
      pushMass (fun σ => (σ.map w).comap mx) ν = lawComap mx (lawMap w ν) := by
    intro ν
    rw [lawComap_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass]
    rfl
  have hmapρ : lawMap w (lawJoin (lawJoin (lawMap Fin.castSucc μ₀) (lawMap mx μx))
      (lawMap my μy)) = lawJoin (lawJoin (lawMap (fun z => w (Fin.castSucc z)) μ₀)
        (lawMap mx μx)) (lawMap mx (lawMap g μy)) := by
    rw [lawMap_lawJoin, lawMap_lawJoin, hA, hB, hC]
  have hJ : lawComap mx (lawJoin (lawJoin (lawMap (fun z => w (Fin.castSucc z)) μ₀)
      (lawMap mx μx)) (lawMap mx (lawMap g μy))) =
        lawJoin (lawJoin (lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀)) μx)
          (lawMap g μy) := by
    rw [lawJoin_comm _ (lawMap mx (lawMap g μy)), lawComap_lawJoin_lawMap hmx,
      lawJoin_comm _ (lawMap mx μx), lawComap_lawJoin_lawMap hmx, lawJoin_comm (lawMap g μy),
      lawJoin_comm μx]
  -- the two hyperedge identifications
  have hsumL : ∑ π, lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) π = 1 := by
    rw [sum_lawComap, sum_lawMap, hμ0s]
  have hsuppL : ∀ π, π ≠ ⊥ → π ≠ alone 2 →
      lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) π = 0 := by
    intro π h0 h2'
    rw [lawComap_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_contra hne
      rcases comap_two_isolated hk (le_block_of_lawMap _ μ₀ hne) hmx_last with h | h
      · exact h0 (hσ.symm.trans h)
      · exact h2' (hσ.symm.trans h)
    · rfl
  have hL := eq_hyperedgeLaw (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    hsumL hsuppL
  have hsumR : ∑ π, lawMap g μy π = 1 := by
    rw [sum_lawMap, hμys]
  have hR := eq_hyperedgeLaw (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    hsumR (lawMap_zero_zero_two μy).2.2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) =
      hyperedgeLaw ({0, 1} : Finset (Fin 3)) p := ⟨_, hL⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, lawMap g μy = hyperedgeLaw ({0, 2} : Finset (Fin 3)) t :=
    ⟨_, hR⟩
  refine ⟨p, t, ?_, ?_, ?_, ?_⟩
  · change p = lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) (alone 2)
    rw [hp, hyperedge_alone_two]
  · rw [hpush, hmapρ, hJ, hp, ht, lawJoin_comm (hyperedgeLaw ({0, 1} : Finset (Fin 3)) p) μx]
  · have hbot : lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) ⊥ = 1 - p := by
      rw [hp]
      exact hyperedgeLaw_bot (by decide) p
    have hlow : μ₀ ⊥ ≤ lawComap mx (lawMap (fun z => w (Fin.castSucc z)) μ₀) ⊥ :=
      (bot_le_lawMap (fun z => w (Fin.castSucc z)) hμ0nn).trans
        (bot_le_lawComap hmx (lawMap_nonneg (fun z => w (Fin.castSucc z)) hμ0nn))
    linarith
  · have h1 : lawMap g μy (alone 1) = μy ⊤ + μy (alone 0) + μy (alone 1) :=
      (lawMap_zero_zero_two μy).2.1
    have h2 : hyperedgeLaw ({0, 2} : Finset (Fin 3)) t (alone 1) = t := by
      rw [hyperedgeLaw_apply, coe_pair,
        block_pair_fin_three (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (2 : Fin 3) ≠ 1)]
      simp [fun i => (alone_fin_three_ne_bot i).symm]
    have e := congrFun ht (alone 1)
    rw [h2] at e
    rw [← e]
    exact h1

end Monitor

end Percolation
