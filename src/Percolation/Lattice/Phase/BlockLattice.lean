/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.StoppingLaw
public import Percolation.Lattice.Peierls.Main
public import Percolation.Lattice.Phase.BlockExploration
public import Percolation.Lattice.Phase.BlockGeometry

/-!
# The lattice of blocks

Outline: `GUIDE.md` §12.15.

Let `h = 2 g + 1`. The blocks `Lattice.block g a v`, `v ∈ ℤ^n`, are the cubes of the side `5 h` with
the centres `5 h ∑ₖ vₖ e_{a k}`, where `a` is an injective choice of `n` directions of `ℤ^d`. They
are disjoint, and the blocks of neighbouring sites `v` are adjoining.

* `Lattice.half_le_bernProb_hitEvent_core`: at a scale `h` at which `Lattice.FaceBound` holds with a
  small constant, `0` is joined to the core of every block of a two-dimensional lattice of blocks
  with probability at least `1 / 2`, if all bonds inside the block around `0` are open.
* `Lattice.bernProb_hitEvent_le_sum`: if the bonds inside a finite set `Q ∋ o` are open, then `o` is
  joined to a finite set `T` with probability at most the sum of `τ(x, y)` over `x ∈ Q`, `y ∈ T`.
-/

@[expose] public section

open BernoulliCube MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {d n : ℕ}

/-! ### The Peierls estimate in a finite box -/

/-- Independent site percolation of the density `19 / 20` on the box of `ℤ^n`, `n ≥ 2`, of the
radius `‖v‖₁` joins `0` to `v` with probability at least `1 / 2`. -/
theorem half_le_bernProb_openPath (hn : 2 ≤ n) (v : Site n)
    (h0 : 0 ∈ (box n (oneNorm v) : Set (Site n))) (hv : v ∈ (box n (oneNorm v) : Set (Site n))) :
    1 / 2 ≤ bernProb (fun _ => 1 - 1 / 20)
      (openPath ((graph n).induce (box n (oneNorm v) : Set (Site n))) ⟨0, h0⟩ ⟨v, hv⟩) := by
  let p : unitInterval := ⟨1 - 1 / 20, by norm_num, by norm_num⟩
  have hmp : MeasurePreserving (fun ω : Site n → Bool => ω ∘ Subtype.val) (bernMeasure fun _ => p)
      (bernMeasure fun _ : (box n (oneNorm v) : Set (Site n)) => p) :=
    measurePreserving_bernMeasure_comp _ Subtype.val_injective
  refine (half_le_measureReal_exists_open_walk hn (p := fun _ => p)
    (fun _ => by norm_num [p]) 0 v).trans ?_
  rw [show bernProb _ _ = _ from (measureReal_bernMeasure (fun _ => p) _).symm,
    ← hmp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ω ⟨w, hw⟩
  simp only [sub_zero] at hw
  refine mem_openPath_of_walk (w.induce _ fun u hu => (hw u hu).1) fun u hu => ?_
  rw [Walk.support_induce] at hu
  exact (hw u (by simpa using hu)).2

/-- Every site of `ℤ^n` has at most `2 n` neighbours in a finite set of sites. -/
theorem card_adj_induce_le (I : Finset (Site n))
    [DecidableRel ((graph n).induce (I : Set (Site n))).Adj] (u : (I : Set (Site n))) :
    (Finset.univ.filter fun v => ((graph n).induce (I : Set (Site n))).Adj u v).card ≤ 2 * n := by
  have h : ∀ v ∈ Finset.univ.filter fun v => ((graph n).induce (I : Set (Site n))).Adj u v,
      (v : Site n) ∈ Finset.univ.image (fun i => (u : Site n) + step i) ∪
        Finset.univ.image fun i => (u : Site n) - step i := fun v hv => by
    obtain ⟨i, hi | hi⟩ := graph_adj.1 (comap_adj.1 (Finset.mem_filter.1 hv).2)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi.symm⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, sub_eq_iff_eq_add.2 hi⟩)
  refine (Finset.card_le_card_of_injOn _ h Subtype.val_injective.injOn).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  gcongr <;> exact Finset.card_image_le.trans_eq (by simp)

/-! ### Blocks -/

/-- The number of the sites of a cube of radius `w`. -/
theorem card_cuboid_const (x : Site d) (w : ℕ) :
    (cuboid x fun _ => w).card = (2 * w + 1) ^ d := by
  have h : ∀ i, (x i + w + 1 - (x i - w)).toNat = 2 * w + 1 := fun i => by omega
  simp [cuboid, Pi.card_Icc, h]

section Block

variable {g R : ℕ} {a : Fin n → Fin d} {v w : Site n}

/-- The centre `5 h ∑ₖ vₖ e_{a k}`, `h = 2 g + 1`, of the block with the number `v ∈ ℤ^n`. -/
def blockCenter (g : ℕ) (a : Fin n → Fin d) (v : Site n) : Site d :=
  ((5 * (2 * g + 1) : ℕ) : ℤ) • ∑ k, v k • step (a k)

/-- Unfolding of `Lattice.blockCenter`. -/
theorem blockCenter_def (g : ℕ) (a : Fin n → Fin d) (v : Site n) :
    blockCenter g a v = ((5 * (2 * g + 1) : ℕ) : ℤ) • ∑ k, v k • step (a k) :=
  rfl

/-- The block with the number `0` has the centre `0`. -/
@[simp]
theorem blockCenter_zero (g : ℕ) (a : Fin n → Fin d) : blockCenter g a 0 = 0 := by
  simp [blockCenter]

/-- The coordinates of the centre of a block in the directions of the lattice of blocks. -/
theorem blockCenter_apply (ha : a.Injective) (k : Fin n) :
    blockCenter g a v (a k) = ((5 * (2 * g + 1) : ℕ) : ℤ) * v k := by
  simp [blockCenter, Finset.sum_apply, step_apply, ha.eq_iff]

/-- The centres of the blocks of neighbouring sites differ by `5 h` in one coordinate. -/
theorem exists_blockCenter_eq_of_adj (g : ℕ) (a : Fin n → Fin d) (h : (graph n).Adj v w) :
    ∃ i, ∃ σ : ℤˣ, blockCenter g a w =
      blockCenter g a v + ((σ : ℤ) * (5 * (2 * g + 1))) • step i := by
  have hadd : ∀ (u : Site n) (k : Fin n), blockCenter g a (u + step k) =
      blockCenter g a u + ((5 * (2 * g + 1) : ℕ) : ℤ) • step (a k) := fun u k => by
    simp [blockCenter, add_smul, Finset.sum_add_distrib, step_apply]
  obtain ⟨k, rfl | rfl⟩ := graph_adj.1 h
  · exact ⟨a k, 1, by simp [hadd]⟩
  · exact ⟨a k, -1, by simp [hadd]⟩

/-- The block with the number `v`: the cube of the side `5 h`, `h = 2 g + 1`, around
`Lattice.blockCenter g a v`. -/
def block (g : ℕ) (a : Fin n → Fin d) (v : Site n) : Finset (Site d) :=
  cuboid (blockCenter g a v) fun _ => 5 * g + 2

/-- Membership in a block. -/
@[simp]
theorem mem_block {x : Site d} :
    x ∈ block g a v ↔ ∀ j, (x j - blockCenter g a v j).natAbs ≤ 5 * g + 2 :=
  mem_cuboid

/-- Different blocks are disjoint. -/
theorem disjoint_block (ha : a.Injective) (h : v ≠ w) : Disjoint (block g a v) (block g a w) := by
  refine Finset.disjoint_left.2 fun x hx hx' => h (funext fun k => ?_)
  have h₁ := mem_block.1 hx (a k)
  have h₂ := mem_block.1 hx' (a k)
  rw [blockCenter_apply ha] at h₁ h₂
  have h₃ : ((5 * (2 * g + 1) : ℕ) : ℤ) * (v k - w k) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (dvd_mul_right _ _) ?_
    rw [mul_sub, Int.abs_eq_natAbs]
    omega
  exact sub_eq_zero.1 ((mul_eq_zero_iff_left (by positivity)).1 h₃)

/-- A finite set of bonds that contains all bonds inside the union of the blocks with the numbers in
`I`. -/
def blockBonds (g : ℕ) (a : Fin n → Fin d) (I : Finset (Site n)) : Finset (Bond d) :=
  I.biUnion (block g a) ×ˢ Finset.univ

/-- The bonds inside the union of two blocks belong to `Lattice.blockBonds`. -/
theorem mem_blockBonds {I : Finset (Site n)} (hv : v ∈ I) (hw : w ∈ I) {e : Bond d}
    (he : ((network d).members e : Set (Site d)) ⊆ block g a v ∪ block g a w) :
    e ∈ blockBonds g a I := by
  have h : e.1 ∈ (block g a v : Set (Site d)) ∪ block g a w := he (by simp [members_network])
  refine Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ?_, Finset.mem_univ _⟩
  exact h.elim (fun h => ⟨v, hv, h⟩) fun h => ⟨w, hw, h⟩

variable {p : unitInterval} {c : ℝ}

/-- **Neighbouring blocks**, `Lattice.bernProb_core_sdiff_core_le` in the lattice of blocks. -/
theorem bernProb_core_sdiff_core_le_of_adj {I : Finset (Site n)} {q : blockBonds g a I → ℝ}
    (hq : IsBias q) (hc : 0 ≤ c) (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3))
    (hR : 4 * (d + 5) * R ≤ 2 * g) (hv : v ∈ I) (hw : w ∈ I) (hvw : (graph n).Adj v w)
    (hpq : ∀ e : blockBonds g a I, ((network d).members e : Set (Site d)) ⊆
      block g a v ∪ block g a w → (p : ℝ) ≤ q e) {o : Site d}
    (ho : o ∉ (block g a v ∪ block g a w : Set (Site d)) ∨ o = blockCenter g a v ∧
      ∀ e : blockBonds g a I, ((network d).members e : Set (Site d)) ⊆ block g a v → q e = 1) :
    bernProb q ((bondNetwork _).hitEvent (cuboid (blockCenter g a v) fun _ => coreRadius d g R) o \
      (bondNetwork _).hitEvent (cuboid (blockCenter g a w) fun _ => coreRadius d g R) o) ≤
        (d + 5) * c := by
  obtain ⟨i, σ, hz⟩ := exists_blockCenter_eq_of_adj g a hvw
  exact bernProb_core_sdiff_core_le hq hc hface hR _ i σ hz (Finset.coe_union _ _).symm
    (fun _ => mem_blockBonds hv hw) hpq ho

end Block

/-! ### Connections to the cores of all blocks -/

section Core

variable {p : unitInterval} {g R : ℕ} {c : ℝ}

open Classical in
/-- The biases on a finite set `F` of bonds for which the bonds inside the set `Q` are open and all
others have the bias `p`. -/
noncomputable def openBias (p : unitInterval) (Q : Set (Site d)) (F : Finset (Bond d)) (e : F) :
    ℝ :=
  if ((network d).members e : Set (Site d)) ⊆ Q then 1 else p

/-- The bias `1` of the bonds inside `Q`. -/
theorem openBias_of_subset {Q : Set (Site d)} {F : Finset (Bond d)} {e : F}
    (he : ((network d).members e : Set (Site d)) ⊆ Q) : openBias p Q F e = 1 :=
  ite_eq_left he

/-- The bias `p` of the bonds that are not inside `Q`. -/
theorem openBias_of_not_subset {Q : Set (Site d)} {F : Finset (Bond d)} {e : F}
    (he : ¬((network d).members e : Set (Site d)) ⊆ Q) : openBias p Q F e = p :=
  ite_eq_right he

/-- The biases `Lattice.openBias` are at least `p`. -/
theorem le_openBias (Q : Set (Site d)) (F : Finset (Bond d)) (e : F) :
    (p : ℝ) ≤ openBias p Q F e := by
  unfold openBias
  split_ifs
  exacts [p.property.2, le_rfl]

/-- `Lattice.openBias` is a bias vector. -/
theorem isBias_openBias (Q : Set (Site d)) (F : Finset (Bond d)) : IsBias (openBias p Q F) :=
  fun e => ⟨p.property.1.trans (le_openBias Q F e), by
    unfold openBias
    split_ifs
    exacts [le_rfl, p.property.2]⟩

open Classical in
/-- Let the bonds inside the block around `0` be open, and let the others have the bias `p`. Then
`0` is joined to the core of an adjoining block inside the union of the two blocks, except with a
probability at most `(d + 5) c`. -/
theorem le_bernProb_inside_core (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    {a : Fin n → Fin d} {I : Finset (Site n)} {v : Site n} (h0 : 0 ∈ I) (hv : v ∈ I)
    (h : (graph n).Adj 0 v) :
    1 - (d + 5) * c ≤ bernProb (openBias p (block g a 0) (blockBonds g a I))
      ((bondNetwork _).inside (block g a 0 ∪ block g a v) ⁻¹'
        (bondNetwork _).hitEvent (cuboid (blockCenter g a v) fun _ => coreRadius d g R) 0) := by
  rw [Network.bernProb_preimage_inside]
  set q : blockBonds g a I → ℝ := fun e => if ((bondNetwork _).members e : Set (Site d)) ⊆
    block g a 0 ∪ block g a v then openBias p (block g a 0) (blockBonds g a I) e else 0
  have hqW : ∀ e : blockBonds g a I, ((network d).members e : Set (Site d)) ⊆
      block g a 0 ∪ block g a v → q e = openBias p (block g a 0) (blockBonds g a I) e :=
    fun e he => ite_eq_left he
  have hq : IsBias q := fun e => by
    unfold q
    split_ifs
    exacts [isBias_openBias _ _ e, ⟨le_rfl, zero_le_one⟩]
  have hstart := bernProb_core_sdiff_core_le_of_adj hq hc hface hR h0 hv h
    (fun e he => (le_openBias _ _ e).trans_eq (hqW e he).symm) (o := 0) <| .inr
      ⟨(blockCenter_zero g a).symm, fun e he =>
        (hqW e (he.trans Set.subset_union_left)).trans (openBias_of_subset he)⟩
  have huniv : (bondNetwork (blockBonds g a I)).hitEvent
      (cuboid (blockCenter g a 0) fun _ => coreRadius d g R) 0 = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨0, by simp, (Network.conn _ ω).refl' 0⟩
  rw [huniv, ← Set.compl_eq_univ_sdiff, bernProb_compl] at hstart
  linarith

/-- **Connections to the cores of all blocks.** Let `Lattice.FaceBound` hold with the radius
`h = 2 g + 1` and a small constant. In a two-dimensional lattice of blocks let the bonds inside the
block around `0` be open, and let the others have the bias `p`. Then `0` is joined to the core of
every block with probability at least `1 / 2`. -/
theorem half_le_bernProb_hitEvent_core (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (hdc : (d + 5) * c ≤ 1 / 6400) {a : Fin 2 → Fin d} (ha : a.Injective) (v : Site 2) :
    1 / 2 ≤ bernProb (openBias p (block g a 0) (blockBonds g a (box 2 (oneNorm v))))
      ((bondNetwork _).hitEvent (cuboid (blockCenter g a v) fun _ => coreRadius d g R) 0) := by
  classical
  set I : Finset (Site 2) := box 2 (oneNorm v)
  set q := openBias p (block g a 0) (blockBonds g a I)
  have h0 : (0 : Site 2) ∈ (I : Set (Site 2)) := by simp [I]
  have hv : v ∈ (I : Set (Site 2)) := by simpa [I] using supNorm_le_oneNorm v
  have h0b : (0 : Site d) ∈ block g a (0 : Site 2) := by simp
  refine (half_le_bernProb_openPath le_rfl v h0 hv).trans ?_
  refine (bondNetwork (blockBonds g a I)).bernProb_openPath_le_hitEvent
    (Q := fun u : (I : Set (Site 2)) => (block g a u : Set (Site d)))
    (K := fun u => (cuboid (blockCenter g a u) fun _ => coreRadius d g R : Finset (Site d)))
    (fun u w huw => Finset.disjoint_coe.2 (disjoint_block ha (Subtype.coe_ne_coe.2 huw)))
    (fun e => ⟨e.val.1, by simp [members_network]⟩) (Δ := 4) (card_adj_induce_le I)
    (isBias_openBias _ _) (by simp) (fun e he => openBias_of_subset he)
    (ζ := 1 / 40) (η := 1 / 6400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => ?_) (fun u w huw hu hw q' hq' hqq' => ?_) ⟨v, hv⟩
  · have h := le_bernProb_inside_core hc hface hR (a := a) h0 u.property hu
    unfold Network.reachIn
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    exact le_trans (by linarith) h
  · refine (bernProb_core_sdiff_core_le_of_adj hq' hc hface hR u.property w.property huw
      (fun e he => (le_openBias _ _ e).trans_eq (hqq' e he).symm) (.inl ?_)).trans hdc
    rintro (h | h)
    · exact Finset.disjoint_left.1 (disjoint_block ha fun h => hu (Subtype.ext h)) h h0b
    · exact Finset.disjoint_left.1 (disjoint_block ha fun h => hw (Subtype.ext h)) h h0b

/-- If the bonds inside a finite set `Q ∋ o` are open and all others have the bias `p`, then `o` is
joined to the finite set `T` with probability at most the sum of `τ(x, y)` over `x ∈ Q` and
`y ∈ T`. -/
theorem bernProb_hitEvent_le_sum (p : unitInterval) (F : Finset (Bond d)) {Q : Finset (Site d)}
    (T : Finset (Site d)) {o : Site d} (ho : o ∈ Q) :
    bernProb (openBias p Q F) ((bondNetwork F).hitEvent T o) ≤
      ∑ z ∈ Q ×ˢ T, twoPoint p z.1 z.2 := by
  classical
  let S : Finset F := {e | ¬((network d).members e : Set (Site d)) ⊆ Q}
  have hS : ∀ {e}, e ∈ S ↔ ¬((network d).members e : Set (Site d)) ⊆ Q := by simp [S]
  have hsub : (bondNetwork F).hitEvent T o ⊆
      ⋃ z ∈ Q ×ˢ T,
        {ω | S.piecewise ω (fun _ => false) ∈ {ω | (bondNetwork F).conn ω z.1 z.2}} := by
    rintro ω ⟨y, hy, hω⟩
    obtain ⟨x, hx, hxy⟩ := Network.exists_mem_conn_of_conn (Q := Q)
      (ω' := S.piecewise ω fun _ => false) (fun e he heQ => by simp [hS.2 heQ, he]) ho hω
    exact Set.mem_iUnion₂.2 ⟨(x, y), Finset.mk_mem_product hx hy, hxy⟩
  refine (bernProb_mono (isBias_openBias _ _) hsub).trans
    ((bernProb_biUnion_le (isBias_openBias _ _) _ _).trans (Finset.sum_le_sum fun z _ => ?_))
  calc bernProb (openBias p Q F)
        {ω | S.piecewise ω (fun _ => false) ∈ {ω | (bondNetwork F).conn ω z.1 z.2}}
      = bernProb (S.piecewise (openBias p Q F) 0) {ω | (bondNetwork F).conn ω z.1 z.2} :=
        (bernProb_piecewise_zero _ _ _).symm
    _ ≤ bernProb (fun _ => (p : ℝ)) {ω | (bondNetwork F).conn ω z.1 z.2} := by
        have hle : ∀ e, 0 ≤ S.piecewise (openBias p Q F) 0 e ∧
            S.piecewise (openBias p Q F) 0 e ≤ p := fun e => by
          by_cases he : e ∈ S
          · simp [he, openBias_of_not_subset (hS.1 he), p.property.1]
          · simp [he, p.property.1]
        exact bernProb_mono_bias (fun e => ⟨(hle e).1, (hle e).2.trans p.property.2⟩)
          (fun _ => p.property) (fun e => (hle e).2) ((bondNetwork F).isUpperSet_setOf_conn _ _)
    _ = (bondNetwork F).connProb (fun _ => p) z.1 z.2 :=
        ((bondNetwork F).connProb_eq_bernProb _ _ _).symm
    _ ≤ twoPoint p z.1 z.2 :=
        Network.connProb_le_connProb_of_hom (G' := network d) id Subtype.val_injective
          (fun _ _ h => h) (fun _ => p) z.1 z.2

end Core

end Percolation.Lattice
