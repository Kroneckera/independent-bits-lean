/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import Percolation.Law.FourTerminals
public import Percolation.Undecidability.GroupProduct
public import Percolation.Undecidability.Hub.StarPresentation

/-!
# Groups of terminals of a hub network

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §3 (separation), catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

Colour the terminals by `g : T → G`. In a family of independent stars, the *modified restriction*
of the class of `γ` keeps only the arms of the stars to terminals of colour `γ`. The modified
restrictions read disjoint arms, so they are independent, and their join has the law
`groupProduct g ν` of their laws. If no block of the actual partition meets two colours, the actual
partition is this join. Hence the total variation distance from the law to `groupProduct g ν` is
at most the leakage, the probability that some block meets two colours
(`tvDist_starFamilyLaw_groupProduct_le`). By compactness the same holds on the closure of the hub
laws, with laws of the closures of the hub laws of the classes
(`exists_tvDist_groupProduct_le_leakage`).

* Two readings of the cube have laws within total variation the probability that they differ
  (`PosetLaws`'s coupling inequality `PosetLaws.Laws.tvDist_bernProb_le`).
* `exists_mem_hubLaws_abs_lawProb_sub_le`, `exists_mem_closure_hubLaws_abs_lawProb_sub_le`: if the
  terminals of a part of `T` are rarely joined to the others, then the trace of a hub law on this
  part, or of a limit of hub laws, is close to a hub law of the part, or to a limit of such laws.
* `abs_pairCov_sub_le_three_mul`: then the covariances of two connections are close, too.
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Laws (continuous_tvDist tvDist tvDist_bernProb_le)
open scoped Percolation.Partitions

namespace Percolation

/-! ### Finite families of stars -/

section Finite

/-- On the event that no block meets two colours, the partition of independent stars is the
partition `Setoid.ofFibers` of the partitions of the modified restrictions. -/
theorem iSup_block_eq_ofFibers {T G H : Type*} (g : T → G) {z : H × T → Bool}
    (hz : ∀ i j, (⨆ h, Setoid.block {k | z (h, k) = true}) i j → g i = g j) :
    ⨆ h, Setoid.block {k | z (h, k) = true} =
      Setoid.ofFibers g fun γ => ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true} := by
  rw [← Setoid.iSup_iSup_block_image_val fun γ h => {k : {k // g k = γ} | z (h, k) = true},
    iSup_comm]
  refine le_antisymm (iSup_mono fun h => Setoid.block_le_iff.2 fun x hx y hy => ?_)
    (iSup_mono fun h => iSup_le fun γ =>
      Setoid.block_mono (Set.image_subset_iff.2 fun k hk => hk))
  have hxy := hz x y (le_iSup (fun h => Setoid.block {k | z (h, k) = true}) h
    (Setoid.block_rel.2 (Or.inr ⟨hx, hy⟩)))
  exact le_iSup (fun γ => Setoid.block (Subtype.val '' {k : {k // g k = γ} | z (h, k) = true}))
    (g x) (Setoid.block_rel.2 (Or.inr ⟨⟨⟨x, rfl⟩, hx, rfl⟩, ⟨y, hxy.symm⟩, hy, rfl⟩))

variable {T G H : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] (g : T → G)

/-- **Groups of a family of stars** (source §3): the law of independent stars is within total
variation the leakage of the product of the laws of the modified restrictions of the colour
classes, which keep the arms of each class only. -/
theorem tvDist_starFamilyLaw_groupProduct_le (p : H → T → ℝ) (hp : ∀ h i, p h i ∈ Set.Icc 0 1) :
    tvDist (starFamilyLaw p)
        (groupProduct g fun γ => starFamilyLaw fun h (i : {i // g i = γ}) => p h i) ≤
      leakage g (starFamilyLaw p) := by
  -- reindex the cube of arms by the pairs (colour, arm of that colour)
  let e : (Σ γ : G, H × {i // g i = γ}) ≃ H × T :=
    (Equiv.sigmaCongrRight fun γ => Equiv.prodComm H _).trans <|
      (((Equiv.sigmaProdDistrib (fun γ => {i // g i = γ}) H).symm.trans
        ((Equiv.sigmaFiberEquiv g).prodCongr (Equiv.refl H)))).trans (Equiv.prodComm T H)
  have hb : IsBias (fun e : H × T => p e.1 e.2) := fun e => hp e.1 e.2
  -- the law of the join of the modified restrictions
  have ha : ∀ π, groupProduct g (fun γ => starFamilyLaw fun h (i : {i // g i = γ}) => p h i) π =
      bernProb (fun e : H × T => p e.1 e.2) {z | (Setoid.ofFibers g fun γ =>
        ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true}) = π} := by
    intro π
    have hν : (fun γ => starFamilyLaw fun h (i : {i // g i = γ}) => p h i) =
        fun γ σ => bernProb (fun b : H × {i // g i = γ} => p b.1 b.2.val)
          {y | (⨆ h, Setoid.block {k | y (h, k) = true}) = σ} :=
      funext fun γ => funext fun σ =>
        starFamilyLaw_apply (fun h (i : {i // g i = γ}) => p h i) σ
    rw [hν]
    have key := bernProb_ofFibers_eq g (β := fun γ : G => H × {i // g i = γ})
      (fun s => p s.2.1 s.2.2.val) (fun γ y => ⨆ h, Setoid.block {k | y (h, k) = true}) π
    exact key.symm.trans (bernProb_comp_equiv e (fun e : H × T => p e.1 e.2) _).symm
  have hY : groupProduct g (fun γ => starFamilyLaw fun h (i : {i // g i = γ}) => p h i) =
      fun π => bernProb (fun e : H × T => p e.1 e.2) {z | (Setoid.ofFibers g fun γ =>
        ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true}) = π} :=
    funext ha
  have hX : starFamilyLaw p = fun π => bernProb (fun e : H × T => p e.1 e.2)
      {z | (⨆ h, Setoid.block {i | z (h, i) = true}) = π} :=
    funext fun π => starFamilyLaw_apply p π
  -- off the event that some block meets two colours, the two partitions agree
  have hsub : {z : H × T → Bool | (⨆ h, Setoid.block {i | z (h, i) = true}) ≠
      Setoid.ofFibers g fun γ => ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true}} ⊆
      {z | ∃ i j, (⨆ h, Setoid.block {k | z (h, k) = true}) i j ∧ g i ≠ g j} := by
    refine fun z hz => ?_
    by_contra hc
    exact hz (iSup_block_eq_ofFibers g (z := z) fun i j hij => not_not.1 fun h => hc ⟨i, j, hij, h⟩)
  calc tvDist (starFamilyLaw p) (groupProduct g fun γ => starFamilyLaw fun h (i : {i // g i = γ}) =>
        p h i)
      = tvDist (fun π => bernProb (fun e : H × T => p e.1 e.2)
          {z | (⨆ h, Setoid.block {i | z (h, i) = true}) = π})
          (fun π => bernProb (fun e : H × T => p e.1 e.2) {z | (Setoid.ofFibers g fun γ =>
            ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true}) = π}) := by
        rw [hX, hY]
    _ ≤ bernProb (fun e : H × T => p e.1 e.2) {z | (⨆ h, Setoid.block {i | z (h, i) = true}) ≠
          Setoid.ofFibers g fun γ => ⨆ h, Setoid.block {k : {k // g k = γ} | z (h, k) = true}} :=
        tvDist_bernProb_le hb _ _
    _ ≤ bernProb (fun e : H × T => p e.1 e.2) {z | ∃ i j,
          (⨆ h, Setoid.block {k | z (h, k) = true}) i j ∧ g i ≠ g j} := bernProb_mono hb hsub
    _ = leakage g (starFamilyLaw p) := by
        simp only [leakage_def, starFamilyLaw_def, lawProb_termLaw, Set.mem_ofPred_eq,
          Network.termPartition_starFamily]

end Finite

/-! ### Hub laws and their closure -/

section Closure

variable {T G : Type*} [Finite T] [Fintype G] (g : T → G)

/-- **Groups of a hub law**: a hub law is within total variation its leakage of the product of hub
laws of the colour classes. -/
theorem exists_tvDist_groupProduct_le_leakage_of_mem_hubLaws {μ : Setoid T → ℝ}
    (hμ : μ ∈ hubLaws T) : ∃ ν : (γ : G) → Setoid {i // g i = γ} → ℝ,
      (∀ γ, ν γ ∈ hubLaws {i // g i = γ}) ∧ tvDist μ (groupProduct g ν) ≤ leakage g μ := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨h, p, hp, rfl⟩ := exists_starFamilyLaw_eq hμ
  exact ⟨_, fun γ => starFamilyLaw_mem_hubLaws _ fun a i => hp a i,
    tvDist_starFamilyLaw_groupProduct_le g p hp⟩

/-- **Groups** (source §3): a law of the closure of the hub laws is within total variation
`leakage g μ` of the product of laws of the closures of the hub laws of the colour classes. -/
theorem exists_tvDist_groupProduct_le_leakage {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hubLaws T)) : ∃ ν : (γ : G) → Setoid {i // g i = γ} → ℝ,
      (∀ γ, ν γ ∈ closure (hubLaws {i // g i = γ})) ∧
        tvDist μ (groupProduct g ν) ≤ leakage g μ := by
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 hμ
  choose ν hν1 hν2 using fun n => exists_tvDist_groupProduct_le_leakage_of_mem_hubLaws g (hu n)
  have hmemK : ∀ n, ν n ∈ Set.univ.pi fun γ => closure (hubLaws {i // g i = γ}) :=
    fun n => Set.mem_univ_pi.2 fun γ => subset_closure (hν1 n γ)
  obtain ⟨νlim, hK, φ, hφ, hνlim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_closure_of_subset_hyperLaws
      ((hubLaws_subset_bondLaws _).trans (bondLaws_subset_hyperLaws _))).tendsto_subseq hmemK
  have hμlim : Filter.Tendsto (fun n => u (φ n)) Filter.atTop (nhds μ) :=
    hulim.comp hφ.tendsto_atTop
  have hcont : Continuous fun q : (Setoid T → ℝ) × ((γ : G) → Setoid {i // g i = γ} → ℝ) =>
      tvDist q.1 (groupProduct g q.2) :=
    continuous_tvDist.comp (continuous_fst.prodMk (continuous_groupProduct.comp continuous_snd))
  have hf := (hcont.tendsto (μ, νlim)).comp (hμlim.prodMk_nhds hνlim)
  have hc : Continuous fun m : Setoid T → ℝ => leakage g m := by
    simp only [leakage_def]
    exact continuous_lawProb _
  have hb := (hc.tendsto μ).comp hμlim
  exact ⟨νlim, fun γ => Set.mem_univ_pi.1 hK γ, le_of_tendsto_of_tendsto' hf hb fun n => hν2 (φ n)⟩

end Closure

/-! ### A part of the terminals -/

section Part

variable {R T : Type*} [Finite R] [Finite T]

/-- If `μ` is close to a product of laws of the terminals in `ι(R)` and of the others, then the
first of these laws, read on `R`, is close to the trace of `μ`. -/
private theorem abs_lawProb_lawComap_sub_le (ι : R ↪ T) {μ : Setoid T → ℝ}
    {ν : (γ : Prop) → Setoid {i // (i ∈ Set.range ι) = γ} → ℝ} (hμ : ∑ π, μ π = 1)
    (hν : ∀ γ, ∑ σ, ν γ σ = 1)
    (h : tvDist μ (groupProduct (· ∈ Set.range ι) ν) ≤ leakage (· ∈ Set.range ι) μ)
    (e : R ≃ {i // (i ∈ Set.range ι) = True}) (he : ∀ a, (e a : T) = ι a) (A : Set (Setoid R)) :
    |lawProb (lawComap e (ν True)) A - lawProb (lawComap ι μ) A| ≤
      lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} := by
  have hleak : leakage (· ∈ Set.range ι) μ =
      lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} := by
    rw [leakage_def]
    congr 1
    ext π
    simp only [Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
    constructor
    · rintro ⟨i, j, hij, h⟩
      by_cases hi : i ∈ Set.range ι
      · exact ⟨i, hi, j, fun hj => h (iff_of_true hi hj), hij⟩
      · exact ⟨j, by_contra fun hj => h (iff_of_false hi hj), i, hi, π.symm' hij⟩
    · rintro ⟨i, hi, j, hj, hij⟩
      exact ⟨i, j, hij, fun h => hj (h.1 hi)⟩
  have hsum : ∑ π, μ π = ∑ π, groupProduct (· ∈ Set.range ι) ν π := by
    rw [hμ, sum_groupProduct hν]
  have hset : {π : Setoid T | π.comap ι ∈ A} =
      {π | π.comap (Subtype.val : {i // (i ∈ Set.range ι) = True} → T) ∈ {σ | σ.comap e ∈ A}} := by
    ext π
    have : (π.comap (Subtype.val : {i // (i ∈ Set.range ι) = True} → T)).comap e = π.comap ι :=
      Setoid.ext fun i j => by simp only [Setoid.comap_rel, he]
    simp only [Set.mem_ofPred_eq, this]
  rw [lawProb_lawComap, lawProb_lawComap, hset,
    ← lawProb_groupProduct_comap (g := (· ∈ Set.range ι)) hν True, abs_sub_comm, ← hleak]
  exact (abs_lawProb_sub_le_tvDist hsum _).trans h

/-- The terminals of `R` as the class `True` of the colouring `i ↦ (i ∈ ι(R))`. -/
private noncomputable def equivClass (ι : R ↪ T) : R ≃ {i // (i ∈ Set.range ι) = True} :=
  (Equiv.ofInjective ι ι.injective).trans (Equiv.subtypeEquivRight fun i => by simp)

/-- Total mass one for the limits of hub laws. -/
private theorem sum_eq_one_of_mem_closure_hubLaws {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hubLaws T)) : ∑ π, μ π = 1 :=
  PosetLaws.Laws.sum_eq_one_of_mem_closure (closure_hubLaws_subset_closure_finiteImageLaws _ hμ)

/-- **A part of the terminals.** Let `μ` be the law of a hub network on the terminals `T`, let `ι`
embed the set `R` into `T`, and let `ℓ` be the probability that some terminal of `ι(R)` is joined to
some other terminal. Then some hub law on `R` gives every event about the partition of `R` the same
probability as `μ` up to `ℓ`. (Forgetting terminals turns them into hidden vertices, so the trace of
`μ` on `R` need not be a hub law.) -/
theorem exists_mem_hubLaws_abs_lawProb_sub_le (ι : R ↪ T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ hubLaws T) : ∃ ν ∈ hubLaws R, ∀ A : Set (Setoid R),
      |lawProb ν A - lawProb (lawComap ι μ) A| ≤
        lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} := by
  obtain ⟨ν, hν, h⟩ := exists_tvDist_groupProduct_le_leakage_of_mem_hubLaws (· ∈ Set.range ι) hμ
  exact ⟨_, lawComap_mem_hubLaws (equivClass ι) (hν True), abs_lawProb_lawComap_sub_le ι
    (sum_eq_one_of_mem_closure_hubLaws (subset_closure hμ))
    (fun γ => sum_eq_one_of_mem_closure_hubLaws (subset_closure (hν γ))) h _ fun _ => rfl⟩

/-- **A part of the terminals, for limits of laws.** Let `μ` be a law of the closure of the hub laws
on the terminals `T`, let `ι` embed the set `R` into `T`, and let `ℓ` be the probability that some
terminal of `ι(R)` is joined to some other terminal. Then some law of the closure of the hub laws on
`R` gives every event about the partition of `R` the same probability as `μ` up to `ℓ`. -/
theorem exists_mem_closure_hubLaws_abs_lawProb_sub_le (ι : R ↪ T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hubLaws T)) : ∃ ν ∈ closure (hubLaws R), ∀ A : Set (Setoid R),
      |lawProb ν A - lawProb (lawComap ι μ) A| ≤
        lawProb μ {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j} := by
  obtain ⟨ν, hν, h⟩ := exists_tvDist_groupProduct_le_leakage (· ∈ Set.range ι) hμ
  exact ⟨_, lawComap_mem_closure_hubLaws (equivClass ι) (hν True), abs_lawProb_lawComap_sub_le ι
    (sum_eq_one_of_mem_closure_hubLaws hμ) (fun γ => sum_eq_one_of_mem_closure_hubLaws (hν γ)) h _
    fun _ => rfl⟩

/-- **Covariances.** If a law `ν` on `R` gives every event about the partition of `R` the same
probability up to `ℓ` as the law `μ` on `T`, read through a map `ι : R → T`, then the covariances of
the connections `a ∼ b` and `c ∼ d` differ by at most `3 ℓ`. -/
theorem abs_pairCov_sub_le_three_mul (ι : R → T) {μ : Setoid T → ℝ} {ν : Setoid R → ℝ} {ℓ : ℝ}
    (hμ : ∀ i j, connProb μ i j ∈ Set.Icc 0 1) (hν : ∀ i j, connProb ν i j ∈ Set.Icc 0 1)
    (h : ∀ A : Set (Setoid R), |lawProb ν A - lawProb (lawComap ι μ) A| ≤ ℓ) (a b c d : R) :
    |pairCov ν a b c d - pairCov μ (ι a) (ι b) (ι c) (ι d)| ≤ 3 * ℓ := by
  simp only [lawProb_lawComap] at h
  have h₁ : |lawProb ν {π | π a b ∧ π c d} - lawProb μ {π | π (ι a) (ι b) ∧ π (ι c) (ι d)}| ≤ ℓ :=
    h {π | π a b ∧ π c d}
  have h₂ (i j : R) : |connProb ν i j - connProb μ (ι i) (ι j)| ≤ ℓ := h {π | π i j}
  have hprod : |connProb ν a b * connProb ν c d -
      connProb μ (ι a) (ι b) * connProb μ (ι c) (ι d)| ≤ 2 * ℓ := by
    rw [show connProb ν a b * connProb ν c d - connProb μ (ι a) (ι b) * connProb μ (ι c) (ι d) =
      (connProb ν a b - connProb μ (ι a) (ι b)) * connProb ν c d +
        connProb μ (ι a) (ι b) * (connProb ν c d - connProb μ (ι c) (ι d)) by ring, two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hν c d).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hν c d).2).trans (h₂ a b)
    · rw [abs_mul, abs_of_nonneg (hμ _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hμ _ _).2).trans (h₂ c d)
  rw [pairCov_def, pairCov_def, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ hprod).trans_eq (by ring))

end Part

end Percolation
