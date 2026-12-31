/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import BernoulliCube.Gadget
public import BernoulliCube.Product

/-!
# Disjoint occurrence at one fixed bias

Outline: `GUIDE.md` §16.

Every Bernoulli product on a finite cube, with arbitrary biases, is approximated by the image of a
cube whose coordinates all have the same bias `p ∈ (0, 1)`, under a monotone map that also respects
disjoint occurrences of increasing events (`exists_monotone_abs_bernProb_boxAll_sub_le`). So a
strict inequality between continuous functions of such probabilities passes to the fixed bias `p`
(`exists_monotone_bernProb_boxAll_mem`), and an inequality `0 ≤ Φ` between the probabilities of
finitely many disjoint occurrences, with a continuous `Φ`, needs to be checked for one coin only
(`nonneg_of_forall_const_bias`).

*Block maps.* On a cube indexed by a disjoint union of blocks, `blockMap G` opens the coordinate `i`
when the block `i` lies in `G i`. For increasing `G i` this is an extension of the cube with the
biases `P (G i)` (`isCubeExt_blockMap`). The preimage of a disjoint occurrence is contained in the
disjoint occurrence of the preimages (`preimage_blockMap_boxAll_subset`). Conversely, a point of the
latter outside the former has a block in which `G i` occurs twice disjointly
(`boxAll_preimage_blockMap_subset`). The gadgets of `BernoulliCube.Gadget` make this improbable.
-/

@[expose] public section

open Finset Topology

namespace BernoulliCube

universe u v w

variable {κ : Type u} {β : κ → Type v}

/-! ### Block maps -/

open Classical in
/-- The block map of a family of events: the coordinate `i` of the image is open when the block `i`
of the word lies in `G i`. -/
noncomputable def blockMap (G : ∀ i, Set (β i → Bool)) (y : (Σ i, β i) → Bool) (i : κ) : Bool :=
  decide ((fun b => y ⟨i, b⟩) ∈ G i)

/-- A coordinate of the image of a block map is open when the block lies in its event. -/
theorem blockMap_eq_true_iff {G : ∀ i, Set (β i → Bool)} {y : (Σ i, β i) → Bool} {i : κ} :
    blockMap G y i = true ↔ (fun b => y ⟨i, b⟩) ∈ G i := by
  simp only [blockMap, decide_eq_true_eq]

/-- The block map of a family of increasing events is increasing. -/
theorem monotone_blockMap {G : ∀ i, Set (β i → Bool)} (hG : ∀ i, IsUpperSet (G i)) :
    Monotone (blockMap G) := fun y z hyz i => by
  rw [Bool.le_iff_imp, blockMap_eq_true_iff, blockMap_eq_true_iff]
  exact hG i fun b => hyz ⟨i, b⟩

/-- Under a block map the coordinates are independent, and `i` is open with the probability of
`G i`. -/
theorem isCubeExt_blockMap [Fintype κ] [DecidableEq κ] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (q : (Σ i, β i) → ℝ) {G : ∀ i, Set (β i → Bool)}
    (hG : ∀ i, IsUpperSet (G i)) :
    IsCubeExt q (fun i => bernProb (fun b => q ⟨i, b⟩) (G i)) (blockMap G) := by
  refine ⟨monotone_blockMap hG, fun φ => ?_⟩
  rw [bernExp_comp_of_dependsOn q (blockMap G) (D := fun i => {c | c.1 = i})
    (fun i j hij => Set.disjoint_left.2 fun c hi hj => hij (hi.symm.trans hj))
    (fun i y y' h => by simp only [blockMap]; congr 2; exact funext fun b => h ⟨i, b⟩ rfl) φ]
  congr 1
  funext i
  simp only [blockMap_eq_true_iff]
  exact bernProb_comp_embedding ⟨Sigma.mk i, sigma_mk_injective⟩ q (G i)

/-- Disjoint occurrence in the image of a block map gives disjoint occurrence of the preimages: a
certificate is the union of the blocks of a certificate in the image. -/
theorem preimage_blockMap_boxAll_subset [∀ i, Finite (β i)] (G : ∀ i, Set (β i → Bool))
    {J : Type w} (A : J → Set (κ → Bool)) :
    blockMap G ⁻¹' boxAll A ⊆ boxAll fun j => blockMap G ⁻¹' A j := by
  have (i : κ) := Fintype.ofFinite (β i)
  rintro y ⟨K, hK, h⟩
  refine ⟨fun j => (K j).sigma fun _ => univ, fun a b hab => ?_, fun j z hz => ?_⟩
  · refine disjoint_left.2 fun c hc hc' => ?_
    exact disjoint_left.1 (hK hab) (mem_sigma.1 hc).1 (mem_sigma.1 hc').1
  · refine h j _ fun i hi => ?_
    have : (fun b => z ⟨i, b⟩) = fun b => y ⟨i, b⟩ :=
      funext fun b => hz _ (mem_sigma.2 ⟨hi, mem_univ b⟩)
    rw [Bool.eq_iff_iff, blockMap_eq_true_iff, blockMap_eq_true_iff, this]

/-- Where the preimages of increasing events under a block map occur disjointly, either the events
occur disjointly in the image, or some `G i` occurs twice disjointly in its block. -/
theorem boxAll_preimage_blockMap_subset [Finite κ] {G : ∀ i, Set (β i → Bool)}
    (hG : ∀ i, IsUpperSet (G i)) {J : Type w} {A : J → Set (κ → Bool)}
    (hA : ∀ j, IsUpperSet (A j)) :
    (boxAll fun j => blockMap G ⁻¹' A j) ⊆
      blockMap G ⁻¹' boxAll A ∪ ⋃ i, {y | (fun b => y ⟨i, b⟩) ∈ box (G i) (G i)} := by
  classical
  cases nonempty_fintype κ
  rintro y ⟨L, hL, h⟩
  refine or_iff_not_imp_right.2 fun hy => ?_
  -- `x j` is the word with only the coordinates of `y` in the certificate `L j` left open
  set x : J → (Σ i, β i) → Bool := fun j c => decide (c ∈ L j) && y c
  have hx : ∀ j, blockMap G (x j) ∈ A j := fun j =>
    (((hA j).preimage (monotone_blockMap hG)).certifies_iff _ _).1 (h j)
  have hxy : ∀ j, x j ≤ y := fun j c => Bool.and_le_right _ _
  refine ⟨fun j => univ.filter fun i => blockMap G (x j) i = true, fun a b hab => ?_,
    fun j => ((hA j).certifies_iff _ _).2 (hA j (fun i => ?_) (hx j))⟩
  · refine disjoint_left.2 fun i ha hb => hy (Set.mem_iUnion.2 ⟨i, ?_⟩)
    have key : ∀ j, blockMap G (x j) i = true →
        Certifies (G i) ((L j).preimage (Sigma.mk i) sigma_mk_injective.injOn)
          fun b => y ⟨i, b⟩ := fun j hj => by
      simpa only [(hG i).certifies_iff, mem_preimage] using blockMap_eq_true_iff.1 hj
    refine ⟨_, _, disjoint_left.2 fun c hc hc' => ?_, key a (mem_filter.1 ha).2,
      key b (mem_filter.1 hb).2⟩
    exact disjoint_left.1 (hL hab) (mem_preimage.1 hc) (mem_preimage.1 hc')
  · refine Bool.le_iff_imp.2 fun hi => ?_
    simp [hi, Bool.le_iff_imp.1 (monotone_blockMap hG (hxy j) i) hi]

/-! ### The transfer -/

variable [Fintype κ] [DecidableEq κ]

/-- Biases close to `r` give all events of a finite cube nearly the same probability, uniformly in
the events. -/
theorem exists_pos_forall_abs_bernProb_sub_le (r : κ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r' : κ → ℝ, (∀ i, |r' i - r i| ≤ δ) →
      ∀ E : Set (κ → Bool), |bernProb r' E - bernProb r E| ≤ ε := by
  have h : ∀ᶠ r' in 𝓝 r, ∀ E : Set (κ → Bool), |bernProb r' E - bernProb r E| < ε :=
    Filter.eventually_all.2 fun E => by
      simpa only [Real.dist_eq] using
        Metric.tendsto_nhds.1 ((continuous_bernProb E).tendsto r) ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, half_pos hδ, fun r' hr' E => (h ?_ E).le⟩
  exact ((dist_pi_le_iff (half_pos hδ).le).2 hr').trans_lt (half_lt_self hδ)

/-- **Transfer to one fixed bias.** Disjoint occurrences of increasing events under any Bernoulli
product are approximated, uniformly in the events, by those of their preimages under one monotone
map from a cube whose coordinates all have the same bias `p`. -/
theorem exists_monotone_abs_bernProb_boxAll_sub_le {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {r : κ → ℝ}
    (hr : IsBias r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → κ → Bool), Monotone g ∧
      ∀ {J : Type w} {A : J → Set (κ → Bool)}, (∀ j, IsUpperSet (A j)) →
        |bernProb (fun _ => p) (boxAll fun j => g ⁻¹' A j) - bernProb r (boxAll A)| ≤ ε := by
  classical
  obtain ⟨δ, hδ, hcont⟩ := exists_pos_forall_abs_bernProb_sub_le r (half_pos hε)
  -- one gadget for every coordinate
  set η : ℝ := min δ (ε / (2 * (Fintype.card κ + 1)))
  have hη : 0 < η := lt_min hδ (by positivity)
  have hcard : Fintype.card κ * η ≤ ε / 2 := by
    calc Fintype.card κ * η ≤ (Fintype.card κ + 1) * (ε / (2 * (Fintype.card κ + 1))) := by
          gcongr
          exacts [le_add_of_nonneg_right zero_le_one, min_le_right _ _]
      _ = ε / 2 := by field_simp
  choose s G hG hGr hGbox using fun i => exists_isUpperSet_bernProb_box_le hp (hr i) hη
  let e := Fintype.equivFin (Σ i, Fin (s i))
  have hb : IsBias fun _ : Σ i, Fin (s i) => p := fun _ => ⟨hp.1.le, hp.2.le⟩
  refine ⟨_, fun x => blockMap G (x ∘ e), (monotone_blockMap hG).comp fun x y h i => h (e i),
    fun {J A} hA => ?_⟩
  have hlaw : ∀ E : Set (κ → Bool), bernProb (fun _ => p) (blockMap G ⁻¹' E) =
      bernProb (fun i => bernProb (fun _ => p) (G i)) E := fun E =>
    (isCubeExt_blockMap (fun _ : Σ i, Fin (s i) => p) hG).2 (E.indicator 1)
  have hbad : bernProb (fun _ => p) (⋃ i, {y : (Σ i, Fin (s i)) → Bool |
      (fun b => y ⟨i, b⟩) ∈ box (G i) (G i)}) ≤ ε / 2 := by
    refine (bernProb_iUnion_le hb _).trans (le_trans (sum_le_card_nsmul _ _ η fun i _ => ?_) ?_)
    · exact (bernProb_comp_embedding (.sigmaMk i) (fun _ => p) _).trans_le (hGbox i)
    · rwa [card_univ, nsmul_eq_mul]
  have h1 := bernProb_mono hb (preimage_blockMap_boxAll_subset G A)
  have h2 := (bernProb_mono hb (boxAll_preimage_blockMap_subset hG hA)).trans
    (bernProb_union_le hb _ _)
  have h3 := abs_sub_le_iff.1 (hcont _ (fun i => (hGr i).trans (min_le_left _ _)) (boxAll A))
  have h4 : bernProb (fun _ => p) (boxAll fun j => (fun x => blockMap G (x ∘ e)) ⁻¹' A j) =
      bernProb (fun _ => p) (boxAll fun j => blockMap G ⁻¹' A j) :=
    (congrArg (bernProb _) (boxAll_preimage_comp_equiv e fun j => blockMap G ⁻¹' A j)).trans
      (bernProb_comp_equiv e (fun _ => p) _)
  rw [h4, abs_sub_le_iff]
  rw [hlaw] at h1 h2
  constructor <;> linarith

/-- **Strict inequalities pass to one fixed bias.** If the probabilities of finitely many disjoint
occurrences of increasing events under some Bernoulli product lie in an open set `U`, then so do
those of the preimages of the events under some monotone map from a cube whose coordinates all have
the bias `p`. -/
theorem exists_monotone_bernProb_boxAll_mem {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {r : κ → ℝ}
    (hr : IsBias r) {σ : Type*} [Finite σ] {J : σ → Type w} {A : ∀ a, J a → Set (κ → Bool)}
    (hA : ∀ a j, IsUpperSet (A a j)) {U : Set (σ → ℝ)} (hU : IsOpen U)
    (h : (fun a => bernProb r (boxAll (A a))) ∈ U) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → κ → Bool), Monotone g ∧
      (fun a => bernProb (fun _ => p) (boxAll fun j => g ⁻¹' A a j)) ∈ U := by
  cases nonempty_fintype σ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ h
  obtain ⟨n, g, hg, hle⟩ := exists_monotone_abs_bernProb_boxAll_sub_le hp hr (half_pos hε)
  refine ⟨n, g, hg, hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (half_lt_self hε)))⟩
  exact (dist_pi_le_iff (half_pos hε).le).2 fun a => hle (hA a)

/-- **One coin is enough.** Let `Φ` be continuous on `[0, 1] ^ σ`, and let `L a j`, `j ∈ J a`, be
the indices of the events whose disjoint occurrence is the event with the number `a ∈ σ`. If
`0 ≤ Φ` holds at the probabilities of these disjoint occurrences for all increasing events of
finitely many bits of the common bias `q ∈ (0, 1)`, then it holds for all increasing events of
finitely many independent bits with any biases in `[0, 1]`. -/
theorem nonneg_of_forall_const_bias {r : κ → ℝ} {σ M : Type*} [Finite σ] {J : σ → Type w}
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {Φ : (σ → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (Set.univ.pi fun _ => Set.Icc 0 1)) (L : ∀ a, J a → M)
    (h : ∀ (n : ℕ) (A : M → Set (Fin n → Bool)), (∀ j, IsUpperSet (A j)) →
      0 ≤ Φ fun a => bernProb (fun _ => q) (boxAll fun j => A (L a j)))
    (hr : IsBias r) {A : M → Set (κ → Bool)} (hA : ∀ j, IsUpperSet (A j)) :
    0 ≤ Φ fun a => bernProb r (boxAll fun j => A (L a j)) := by
  by_contra! hneg
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hΦ (Set.Iio 0) isOpen_Iio
  have h1 := hUe.subset ⟨hneg, fun a _ => ⟨bernProb_nonneg hr _, bernProb_le_one hr _⟩⟩
  obtain ⟨n, g, hg, h2⟩ := exists_monotone_bernProb_boxAll_mem hq hr
    (A := fun a j => A (L a j)) (fun a j => hA _) hU h1.1
  have hq' : IsBias fun _ : Fin n => q := fun _ => ⟨hq.1.le, hq.2.le⟩
  have h3 := hUe.superset ⟨h2, fun a _ => ⟨bernProb_nonneg hq' _, bernProb_le_one hq' _⟩⟩
  exact (h n (fun j => g ⁻¹' A j) fun j => (hA j).preimage hg).not_gt h3.1

end BernoulliCube
