/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Probability

/-!
# Transforms of terminal-partition laws

Outline: `GUIDE.md` §3.5.

Two more operations act on functions `μ : Setoid T → ℝ` for finite `T`, besides the join and the
trace of `Percolation.Law.Algebra`. Each is a push-forward of mass vectors, and each keeps the laws
of bond networks.

* `lawMap f μ` is the law of the image partition `σ.map f` along `f : T → T'`: relabelling,
  identification of terminals, and new isolated terminals. On a network it moves the terminals
  along `f`. Along an injective map the trace undoes it (`lawComap_lawMap`).
* `lawThin i q μ` is the law after the terminal `i` has been moved to the end of a new edge of
  probability `q`: with probability `1 - q` the terminal `i` is cut off (`detach i σ`). On a network
  this is a new edge at the terminal `i`.

On three terminals the masses of a thinned law have closed forms
(`Percolation.ThreePoint.Laws.PathLaw`). The realization of these operations by networks and the
closure of the law classes under them are in `Percolation.Law.TransformClasses`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T T' T'' : Type*}

/-! ### Image laws -/

section LawMap

variable [Finite T]

/-- The law of the image partition under `f : T → T'`: relabelling, identification of terminals, and
new isolated terminals. -/
noncomputable def lawMap (f : T → T') (μ : Setoid T → ℝ) (π : Setoid T') : ℝ :=
  ∑ σ : Setoid T, if σ.map f = π then μ σ else 0

/-- Unfolding of `lawMap`. -/
theorem lawMap_apply (f : T → T') (μ : Setoid T → ℝ) (π : Setoid T') :
    lawMap f μ π = ∑ σ : Setoid T, if σ.map f = π then μ σ else 0 :=
  rfl

/-- The image law is the push-forward under `σ ↦ σ.map f`. -/
theorem lawMap_eq_pushMass (f : T → T') : lawMap f = pushMass fun σ : Setoid T => σ.map f :=
  funext fun μ => funext fun π => (pushMass_eq_sum_ite _ μ π).symm

/-- The mean of `φ` under an image law. -/
theorem sum_lawMap_mul [Finite T'] (f : T → T') (μ : Setoid T → ℝ) (φ : Setoid T' → ℝ) :
    ∑ π, lawMap f μ π * φ π = ∑ σ, μ σ * φ (σ.map f) := by
  rw [lawMap_eq_pushMass, sum_pushMass_mul]

/-- The image law keeps the total mass. -/
theorem sum_lawMap [Finite T'] (f : T → T') (μ : Setoid T → ℝ) :
    ∑ π, lawMap f μ π = ∑ σ, μ σ := by
  rw [lawMap_eq_pushMass, sum_pushMass]

/-- The probability of an event under an image law. -/
theorem lawProb_lawMap [Finite T'] (f : T → T') (μ : Setoid T → ℝ) (A : Set (Setoid T')) :
    lawProb (lawMap f μ) A = lawProb μ ((fun σ => σ.map f) ⁻¹' A) := by
  simp only [lawProb_eq_sum_mul, sum_lawMap_mul]
  rfl

/-- The image along the identity is the identity. -/
@[simp]
theorem lawMap_id (μ : Setoid T → ℝ) : lawMap id μ = μ := by
  rw [lawMap_eq_pushMass, show (fun σ : Setoid T => σ.map id) = id from funext Setoid.map_id,
    pushMass_id]

/-- Images compose. -/
theorem lawMap_comp [Finite T'] (g : T' → T'') (f : T → T') (μ : Setoid T → ℝ) :
    lawMap (g ∘ f) μ = lawMap g (lawMap f μ) := by
  simp only [lawMap_eq_pushMass, pushMass_pushMass]
  congr 1
  exact funext fun σ => (Setoid.map_map f g σ).symm

/-- The image law is additive in the law. -/
theorem lawMap_add (f : T → T') (μ ν : Setoid T → ℝ) :
    lawMap f (μ + ν) = lawMap f μ + lawMap f ν := by
  funext π
  simp only [lawMap_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by split_ifs <;> simp

/-- The image law is homogeneous in the law. -/
theorem lawMap_smul (f : T → T') (c : ℝ) (μ : Setoid T → ℝ) :
    lawMap f (c • μ) = c • lawMap f μ := by
  funext π
  simp only [lawMap_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun σ _ => by split_ifs <;> ring

/-- The image law is continuous in the law. -/
theorem continuous_lawMap (f : T → T') : Continuous (lawMap f : (Setoid T → ℝ) → _) := by
  rw [lawMap_eq_pushMass]
  exact continuous_pushMass _

/-- **The trace undoes an injective image.** -/
theorem lawComap_lawMap [Finite T'] {f : T → T'} (hf : f.Injective) (μ : Setoid T → ℝ) :
    lawComap f (lawMap f μ) = μ := by
  rw [lawComap_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass,
    show (Setoid.comap f ∘ fun σ : Setoid T => σ.map f) = id from
      funext fun σ => Setoid.comap_map_eq f σ hf, pushMass_id]

end LawMap

/-! ### Cutting off a terminal -/

section Detach

/-- The partition `σ` after the terminal `i` has been cut off. -/
def detach (i : T) (σ : Setoid T) : Setoid T :=
  σ ⊓ (Setoid.block {i}ᶜ)

/-- Two terminals are joined after `i` has been cut off when they are equal, or both differ from
`i` and were joined. -/
@[simp]
theorem detach_rel {i x y : T} {σ : Setoid T} :
    detach i σ x y ↔ σ x y ∧ (x = y ∨ x ≠ i ∧ y ≠ i) := by
  change (σ ⊓ Setoid.block {i}ᶜ) x y ↔ _
  rw [Setoid.inf_iff_and, Setoid.block_rel, Set.mem_compl_singleton_iff,
    Set.mem_compl_singleton_iff]

/-- Cutting off a terminal gives a finer partition. -/
theorem detach_le (i : T) (σ : Setoid T) : detach i σ ≤ σ :=
  inf_le_left

/-- Cutting off a terminal is `· ⊓ alone i`. -/
theorem detach_eq_inf_alone (i : T) (σ : Setoid T) : detach i σ = σ ⊓ alone i :=
  rfl

/-- After `i` has been cut off, it is isolated. -/
theorem detach_rel_self_left {i y : T} {σ : Setoid T} (h : detach i σ i y) : y = i :=
  ((detach_rel.1 h).2.elim Eq.symm fun h' => absurd rfl h'.1)

/-- The finest partition stays the finest. -/
@[simp]
theorem detach_bot (i : T) : detach i ⊥ = ⊥ :=
  bot_inf_eq _

/-- Cutting `i` off the coarsest partition leaves `i` alone. -/
@[simp]
theorem detach_top (i : T) : detach i ⊤ = alone i :=
  top_inf_eq _

/-- Cutting `i` off `alone i` changes nothing. -/
@[simp]
theorem detach_alone_self (i : T) : detach i (alone i) = alone i :=
  inf_idem _

/-- `detach i σ` is the finest partition exactly when `σ` is the finest partition or joins `i` to
one other terminal only. -/
theorem detach_eq_bot_iff {i : T} {σ : Setoid T} :
    detach i σ = ⊥ ↔ σ = ⊥ ∨ ∃ j ≠ i, σ = Setoid.block {i, j} := by
  constructor
  · intro h
    -- a pair related by `σ` and distinct meets `i`, else it is related by `detach i σ`
    have key : ∀ x y, σ x y → x = y ∨ x = i ∨ y = i := by
      intro x y hxy
      by_contra hc
      simp only [not_or] at hc
      have h' : detach i σ x y := detach_rel.2 ⟨hxy, .inr ⟨hc.2.1, hc.2.2⟩⟩
      rw [h, Setoid.bot_def] at h'
      exact hc.1 h'
    by_cases hj : ∃ j, j ≠ i ∧ σ i j
    · obtain ⟨j, hji, hσ⟩ := hj
      -- every partner of `i` is `i` or `j`
      have aux : ∀ y, σ i y → y = i ∨ y = j := by
        intro y hy
        by_contra hc
        simp only [not_or] at hc
        have hjy : σ j y := σ.trans' (σ.symm' hσ) hy
        rcases key j y hjy with h1 | h1 | h1
        · exact hc.2 h1.symm
        · exact hji h1
        · exact hc.1 h1
      have mem : ∀ z, (z = i ∨ z = j) → z ∈ ({i, j} : Set T) := fun z hz => by
        rcases hz with h1 | h1 <;> simp [h1]
      right
      refine ⟨j, hji, le_antisymm (fun x y hxy => ?_) (Setoid.block_le_iff.2 fun x hx y hy => ?_)⟩
      · rcases key x y hxy with h1 | h1 | h1
        · exact Setoid.block_rel.2 (.inl h1)
        · rw [h1] at hxy
          exact Setoid.block_rel.2 (.inr ⟨mem x (Or.inl h1), mem y (aux y hxy)⟩)
        · rw [h1] at hxy
          exact Setoid.block_rel.2 (.inr ⟨mem x (aux x (σ.symm' hxy)), mem y (Or.inl h1)⟩)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        all_goals first | exact σ.refl' _ | exact hσ | exact σ.symm' hσ
    · left
      have hno : ∀ j, σ i j → j = i := fun j hij => by
        by_contra hc
        exact hj ⟨j, hc, hij⟩
      refine le_antisymm (fun x y hxy => ?_) bot_le
      change x = y
      rcases key x y hxy with h1 | h1 | h1
      · exact h1
      · rw [h1] at hxy
        exact h1.trans (hno y hxy).symm
      · rw [h1] at hxy
        exact (hno x (σ.symm' hxy)).trans h1.symm
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact detach_bot i
    · refine le_antisymm (fun x y hxy => ?_) bot_le
      change x = y
      obtain ⟨h1, h2⟩ := detach_rel.1 hxy
      rcases h2 with h2 | ⟨hx', hy'⟩
      · exact h2
      rcases Setoid.block_rel.1 h1 with h3 | ⟨hx, hy⟩
      · exact h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx
      · exact absurd hx hx'
      rcases hy with hy | hy
      · exact absurd hy hy'
      rw [hx, hy]

/-- `detach i σ = alone i` exactly when `σ` lies above `alone i`. -/
theorem detach_eq_alone_iff {i : T} {σ : Setoid T} : detach i σ = alone i ↔ alone i ≤ σ := by
  rw [detach_eq_inf_alone, inf_eq_right]

end Detach

/-! ### Moving a terminal to the end of a new edge -/

section LawThin

variable [Finite T]

/-- The law after the terminal `i` has been moved to the end of a new edge of probability `q`. -/
noncomputable def lawThin (i : T) (q : ℝ) (μ : Setoid T → ℝ) (π : Setoid T) : ℝ :=
  q * μ π + (1 - q) * ∑ σ, if detach i σ = π then μ σ else 0

/-- Unfolding of `lawThin`. -/
theorem lawThin_apply (i : T) (q : ℝ) (μ : Setoid T → ℝ) (π : Setoid T) :
    lawThin i q μ π = q * μ π + (1 - q) * ∑ σ, if detach i σ = π then μ σ else 0 :=
  rfl

/-- The thinned law is a mixture of the law and of its push-forward under `detach i`. -/
theorem lawThin_eq_pushMass (i : T) (q : ℝ) (μ : Setoid T → ℝ) :
    lawThin i q μ = q • μ + (1 - q) • pushMass (detach i) μ :=
  funext fun π => by simp [lawThin_apply, pushMass_eq_sum_ite]

/-- The mean of `φ` under a thinned law. -/
theorem sum_lawThin_mul (i : T) (q : ℝ) (μ φ : Setoid T → ℝ) :
    ∑ π, lawThin i q μ π * φ π =
      q * ∑ π, μ π * φ π + (1 - q) * ∑ σ, μ σ * φ (detach i σ) := by
  simp only [lawThin_eq_pushMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    sum_add_distrib, mul_assoc, ← mul_sum, sum_pushMass_mul]

/-- The probability of an event under a thinned law. -/
theorem lawProb_lawThin (i : T) (q : ℝ) (μ : Setoid T → ℝ) (A : Set (Setoid T)) :
    lawProb (lawThin i q μ) A = q * lawProb μ A + (1 - q) * lawProb μ (detach i ⁻¹' A) := by
  simp only [lawProb_eq_sum_mul, sum_lawThin_mul]
  rfl

/-- Thinning keeps the total mass. -/
theorem sum_lawThin (i : T) (q : ℝ) (μ : Setoid T → ℝ) : ∑ π, lawThin i q μ π = ∑ π, μ π := by
  have h := sum_lawThin_mul i q μ 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h]
  ring

/-- After the terminal `i` has been moved to the end of a new edge of probability `q`, it is joined
to `j` with `q` times the probability. -/
theorem connProb_lawThin_left {i j : T} (hij : i ≠ j) (q : ℝ) (μ : Setoid T → ℝ) :
    connProb (lawThin i q μ) i j = q * connProb μ i j := by
  have hpre : detach i ⁻¹' {π : Setoid T | π i j} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun σ hσ =>
      hij (detach_rel_self_left (show detach i σ i j from hσ)).symm
  simp only [connProb_def, lawProb_lawThin, hpre, lawProb_empty, mul_zero, add_zero]

/-- The same as `connProb_lawThin_left`, with the terminals in the other order. -/
theorem connProb_lawThin_right {i j : T} (hij : i ≠ j) (q : ℝ) (μ : Setoid T → ℝ) :
    connProb (lawThin i q μ) j i = q * connProb μ j i := by
  rw [connProb_comm, connProb_lawThin_left hij, connProb_comm]

/-- Moving the terminal `i` does not change the connections of the other terminals. -/
theorem connProb_lawThin_of_ne {i j k : T} (hj : j ≠ i) (hk : k ≠ i) (q : ℝ)
    (μ : Setoid T → ℝ) : connProb (lawThin i q μ) j k = connProb μ j k := by
  have hpre : detach i ⁻¹' {π : Setoid T | π j k} = {π | π j k} := Set.ext fun σ => by
    change detach i σ j k ↔ σ j k
    rw [detach_rel]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr ⟨hj, hk⟩⟩⟩
  simp only [connProb_def, lawProb_lawThin, hpre]
  ring

/-- An edge of probability one changes nothing. -/
@[simp]
theorem lawThin_one (i : T) (μ : Setoid T → ℝ) : lawThin i 1 μ = μ :=
  funext fun π => by simp [lawThin_apply]

/-- The thinned law is jointly continuous in the probability of the edge and in the law. -/
theorem continuous_lawThin (i : T) :
    Continuous fun x : ℝ × (Setoid T → ℝ) => lawThin i x.1 x.2 := by
  simp only [lawThin_eq_pushMass]
  have := continuous_pushMass (detach i : Setoid T → Setoid T)
  fun_prop

/-- In a partition in which `i` is joined to another terminal, the thinned law has the mass `q μ π`:
the new edge must be open. -/
theorem lawThin_apply_of_rel {i j : T} (hj : j ≠ i) {π : Setoid T} (h : π i j) (q : ℝ)
    (μ : Setoid T → ℝ) : lawThin i q μ π = q * μ π := by
  have h0 : ∀ σ, detach i σ ≠ π := fun σ hσ => hj (detach_rel_self_left (by rw [hσ]; exact h))
  rw [lawThin_apply, sum_eq_zero fun σ _ => by simp [h0 σ], mul_zero, add_zero]

/-- **The mass of the finest partition after thinning**: it gains the masses of the partitions in
which `i` is joined to one other terminal only. -/
theorem lawThin_apply_bot [Fintype T] [DecidableEq T] (i : T) (q : ℝ) (μ : Setoid T → ℝ) :
    lawThin i q μ ⊥ = μ ⊥ + (1 - q) * ∑ j ∈ univ.erase i, μ (Setoid.block {i, j}) := by
  have hS : univ.filter (fun σ : Setoid T => detach i σ = ⊥) =
      insert ⊥ ((univ.erase i).image fun j => Setoid.block {i, j}) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase, detach_eq_bot_iff, and_true]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact .inl h
      · exact .inr ⟨j, hj, h.symm⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact .inl h
      · exact .inr ⟨j, hj, h.symm⟩
  have hinj : Set.InjOn (fun j => Setoid.block ({i, j} : Set T)) (univ.erase i : Set T) := by
    intro j hj j' hj' h
    have h' : Setoid.block ({i, j} : Set T) = Setoid.block ({i, j'} : Set T) := h
    have hr : Setoid.block ({i, j'} : Set T) i j' :=
      Setoid.block_rel.2 (.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)
    rw [← h'] at hr
    rcases Setoid.block_rel.1 hr with h1 | ⟨-, h2⟩
    · exact absurd h1.symm (Finset.ne_of_mem_erase (Finset.mem_coe.1 hj'))
    · rcases Set.mem_insert_iff.1 h2 with h3 | h3
      · exact absurd h3 (Finset.ne_of_mem_erase (Finset.mem_coe.1 hj'))
      · exact (Set.mem_singleton_iff.1 h3).symm
  have hbot : (⊥ : Setoid T) ∉ (univ.erase i).image fun j => Setoid.block ({i, j} : Set T) := by
    intro h
    obtain ⟨j, hj, hjb⟩ := Finset.mem_image.1 h
    have hsub : ({i, j} : Set T).Subsingleton := Setoid.block_eq_bot_iff.1 hjb
    exact Finset.ne_of_mem_erase hj
      (hsub (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm
  have hsum : ∑ σ, (if detach i σ = ⊥ then μ σ else 0) =
      μ ⊥ + ∑ j ∈ univ.erase i, μ (Setoid.block {i, j}) := by
    rw [← Finset.sum_filter, hS, Finset.sum_insert hbot, Finset.sum_image hinj]
  rw [lawThin_apply, hsum]
  ring

/-- **The mass of `alone i` after thinning**: it gains the mass of the coarsest partition. -/
theorem lawThin_apply_alone_self [Nontrivial T] (i : T) (q : ℝ) (μ : Setoid T → ℝ) :
    lawThin i q μ (alone i) = μ (alone i) + (1 - q) * μ ⊤ := by
  classical
  have hne : alone i ≠ ⊤ := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro h
    have h1 : alone i j i := by
      rw [h]
      exact trivial
    exact (alone_rel.1 h1).elim hj fun h' => h'.2 rfl
  -- `alone i` is the partition of `detach i σ` exactly for `σ = alone i` and `σ = ⊤`
  have hset : ∀ σ : Setoid T, detach i σ = alone i ↔ σ = alone i ∨ σ = ⊤ := by
    intro σ
    rw [detach_eq_alone_iff]
    constructor
    · intro h
      by_cases hσ : σ = alone i
      · exact .inl hσ
      · right
        obtain ⟨z, hz, hiz⟩ : ∃ z, z ≠ i ∧ σ i z := by
          by_contra hcon
          simp only [not_exists, not_and] at hcon
          apply hσ
          refine le_antisymm (fun x y hxy => ?_) h
          by_cases hx : x = i
          · by_cases hy : y = i
            · exact alone_rel.2 (.inl (hx.trans hy.symm))
            · have h2 : σ i y := hx ▸ hxy
              exact absurd h2 (hcon y hy)
          · by_cases hy : y = i
            · have h2 : σ i x := σ.symm' (hy ▸ hxy)
              exact absurd h2 (hcon x hx)
            · exact alone_rel.2 (.inr ⟨hx, hy⟩)
        have hA : ∀ a b, a ≠ i → b ≠ i → σ a b := fun a b ha hb =>
          h (alone_rel.2 (.inr ⟨ha, hb⟩))
        have hI : ∀ b, σ i b := by
          intro b
          by_cases hb : b = i
          · exact hb ▸ σ.refl' i
          · exact σ.trans' hiz (hA z b hz hb)
        refine le_antisymm le_top fun a b _ => ?_
        by_cases ha : a = i
        · rw [ha]
          exact hI b
        · by_cases hb : b = i
          · rw [hb]
            exact σ.symm' (hI a)
          · exact hA a b ha hb
    · rintro (rfl | rfl)
      · exact le_rfl
      · exact le_top
  have hsum : ∑ σ, (if detach i σ = alone i then μ σ else 0) = μ (alone i) + μ ⊤ := by
    rw [← Finset.sum_filter]
    have hf : univ.filter (fun σ : Setoid T => detach i σ = alone i) = {alone i, ⊤} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hset]
    rw [hf, Finset.sum_pair hne]
  rw [lawThin_apply, hsum]
  ring

/-- In the coarsest partition the terminal `i` is joined to another terminal, so the new edge must
be open. -/
theorem lawThin_apply_top [Nontrivial T] (i : T) (q : ℝ) (μ : Setoid T → ℝ) :
    lawThin i q μ ⊤ = q * μ ⊤ := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact lawThin_apply_of_rel hj (trivial : (⊤ : Setoid T) i j) q μ

/-- **Isolation of the thinned terminal**: `i` is isolated when the new edge is closed or `i` was
isolated before. -/
theorem isolProb_lawThin_self (i : T) (q : ℝ) (μ : Setoid T → ℝ) :
    isolProb (lawThin i q μ) i = q * isolProb μ i + (1 - q) * ∑ π, μ π := by
  rw [isolProb, lawProb_lawThin, ← isolProb, Set.preimage_ofPred_eq,
    show {σ | ∀ j, detach i σ i j → j = i} = Set.univ from
      Set.eq_univ_of_forall fun σ j h => detach_rel_self_left h, lawProb_univ]

end LawThin

end Percolation
