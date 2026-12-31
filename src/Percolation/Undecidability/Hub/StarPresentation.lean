/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.Laws
public import Percolation.Undecidability.Hub.Stars

/-!
# The star presentation of the hub laws

Outline: `GUIDE.md` §10.4. Source: the setting of the hub undecidability theorem (catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4): a bond network without an edge
between two hidden vertices is a family of independent stars with hidden centres.

* `hubLaws_eq_starFamilyLaw`: the hub laws are exactly the laws of finite families of independent
  stars (`exists_starFamilyLaw_eq`, `starFamilyLaw_mem_hubLaws`). Parallel arms combine to one arm,
  and an edge `ij` between terminals is a star with the arms `p` and `1`. The proof is a coupling:
  readings of disjoint sets of coordinates of the cube are independent
  (`BernoulliCube.bernExp_comp_of_dependsOn`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Membership in the hub laws -/

section Membership

variable {T : Type*}

/-- **Laws of independent stars are hub laws.** -/
theorem starFamilyLaw_mem_hubLaws [Fintype T] [DecidableEq T] {H : Type*} [Fintype H]
    [DecidableEq H] (p : H → T → ℝ)
    (hp : ∀ h i, p h i ∈ Set.Icc 0 1) : starFamilyLaw p ∈ hubLaws T :=
  (Network.starFamily T H).termLaw_mem_hubLaws Network.isBond_starFamily
    Network.starFamily_filter_isRight_card fun e => hp e.1 e.2

/-- Independent leaves have a hub law. -/
theorem leafLaw_mem_hubLaws {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : Λ → ℝ}
    (hq : ∀ l, q l ∈ Set.Icc 0 1) : leafLaw q ∈ hubLaws (Option Λ) :=
  starFamilyLaw_mem_hubLaws _ fun _ c => by
    cases c with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some l => exact hq l

/-- The point mass at the finest partition is a hub law. -/
theorem single_bot_mem_hubLaws [Finite T] : (Pi.single ⊥ 1 : Setoid T → ℝ) ∈ hubLaws T := by
  classical
  have := Fintype.ofFinite T
  convert starFamilyLaw_mem_hubLaws (fun (_ : Empty) (_ : T) => (0 : ℝ))
    fun _ _ => ⟨le_rfl, zero_le_one⟩ using 1
  rw [starFamilyLaw_of_isEmpty]

/-- A hyperedge with two different hidden members has at least two hidden members. -/
private theorem two_le_card_filter_isRight {T A E : Type*}
    {G : Network (T ⊕ A) E} {e : E} {a a' : A} (hne : a ≠ a') (ha : Sum.inr a ∈ G.members e)
    (ha' : Sum.inr a' ∈ G.members e) :
    2 ≤ ((G.members e).filter fun v => v.isRight).card := by
  classical
  have hsub : ({Sum.inr a, Sum.inr a'} : Finset (T ⊕ A)) ⊆
      (G.members e).filter fun v => v.isRight := by
    simp [Finset.insert_subset_iff, ha, ha']
  exact (Finset.card_pair (fun h' => hne (Sum.inr_injective h'))).symm.trans_le
    (Finset.card_le_card hsub)

/-- The readings of the star arms: the arm of a hidden vertex `a` at a terminal `i` reads the open
edges joining `i` and `a`, and the arm of an edge `e` at its first terminal reads `e`. The sets
read are pairwise disjoint, and each reading depends only on its set. -/
private theorem exists_dependsOn_disjoint {T A E : Type*}
    (G : Network (T ⊕ A) E) (hG : G.IsBond)
    (hA : ∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) {f : E → Option T}
    {z : (E → Bool) → (A ⊕ E) × T → Bool}
    (hz1 : ∀ ω a i, z ω (Sum.inl a, i) = true ↔
      ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧ Sum.inr a ∈ G.members e)
    (hz2 : ∀ ω e i, z ω (Sum.inr e, i) = true ↔
      (∀ a, Sum.inr a ∉ G.members e) ∧ Sum.inl i ∈ G.members e ∧ (f e = some i → ω e = true)) :
    ∃ D : (A ⊕ E) × T → Set E, Pairwise (fun k l => Disjoint (D k) (D l)) ∧
      ∀ k, DependsOn (fun ω => z ω k) (D k) := by
  classical
  refine ⟨fun k => Sum.elim (fun a => {x | Sum.inl k.2 ∈ G.members x ∧ Sum.inr a ∈ G.members x})
    (fun x => {y | y = x ∧ (∀ a, Sum.inr a ∉ G.members x) ∧ f x = some k.2}) k.1, ?_, ?_⟩
  · rintro ⟨c, i⟩ ⟨c', i'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases c with a | e <;> rcases c' with a' | e' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq] at hx hx'
    · by_cases haa : a = a'
      · subst haa
        have hii : i ≠ i' := fun h' => hne (by rw [h'])
        have hm := hx.2
        rw [hG.members_eq_pair hx.1 hx'.1 (fun h' => hii (Sum.inl_injective h')),
          Finset.mem_insert, Finset.mem_singleton] at hm
        simp at hm
      · have := (two_le_card_filter_isRight haa hx.2 hx'.2).trans (hA x)
        omega
    · obtain ⟨rfl, hP', -⟩ := hx'
      exact hP' a hx.2
    · obtain ⟨rfl, hP', -⟩ := hx
      exact hP' a' hx'.2
    · obtain ⟨rfl, -, hf1⟩ := hx
      obtain ⟨rfl, -, hf2⟩ := hx'
      exact hne (by rw [Option.some.inj (hf1.symm.trans hf2)])
  · rintro ⟨c, i⟩
    rcases c with a | e
    · intro ω ω' hag
      change z ω (Sum.inl a, i) = z ω' (Sum.inl a, i)
      have hag' : ∀ x, Sum.inl i ∈ G.members x → Sum.inr a ∈ G.members x → ω x = ω' x :=
        fun x h1 h2 => hag x (show Sum.inl i ∈ G.members x ∧ Sum.inr a ∈ G.members x from ⟨h1, h2⟩)
      rw [Bool.eq_iff_iff, hz1, hz1]
      constructor
      · rintro ⟨x, hx, h1, h2⟩
        exact ⟨x, by rw [← hag' x h1 h2]; exact hx, h1, h2⟩
      · rintro ⟨x, hx, h1, h2⟩
        exact ⟨x, by rw [hag' x h1 h2]; exact hx, h1, h2⟩
    · intro ω ω' hag
      change z ω (Sum.inr e, i) = z ω' (Sum.inr e, i)
      rw [Bool.eq_iff_iff, hz2, hz2]
      by_cases hc : (∀ a, Sum.inr a ∉ G.members e) ∧ f e = some i
      · have hωe : ω e = ω' e :=
          hag e (show e = e ∧ (∀ a, Sum.inr a ∉ G.members e) ∧ f e = some i from ⟨rfl, hc⟩)
        rw [hωe]
      · constructor <;> rintro ⟨h1, h2, -⟩ <;> exact ⟨h1, h2, fun h4 => (hc ⟨h1, h4⟩).elim⟩

/-- **The terminal partition of star readings**: if the arm readings `z` of the stars of the hidden
vertices and of the open edges between terminals are given, the terminal partition of a bond
network is the join of the blocks of the arms. -/
private theorem termPartition_eq_iSup_block_reading {T A E : Type*}
    (G : Network (T ⊕ A) E) (hG : G.IsBond)
    (hA : ∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) {f : E → Option T}
    (hf : ∀ e i, f e = some i → Sum.inl i ∈ G.members e)
    (hf' : ∀ e, (∃ i, Sum.inl i ∈ G.members e) → ∃ i, f e = some i)
    {z : (E → Bool) → (A ⊕ E) × T → Bool}
    (hz1 : ∀ ω a i, z ω (Sum.inl a, i) = true ↔
      ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧ Sum.inr a ∈ G.members e)
    (hz2 : ∀ ω e i, z ω (Sum.inr e, i) = true ↔
      (∀ a, Sum.inr a ∉ G.members e) ∧ Sum.inl i ∈ G.members e ∧ (f e = some i → ω e = true))
    (ω : E → Bool) :
    G.termPartition Sum.inl ω = ⨆ c, Setoid.block {i | z ω (c, i) = true} := by
  classical
  rw [Network.termPartition_eq_sup_iSup_block G hA ω, iSup_sum]
  simp only [hz1]
  refine le_antisymm (sup_le le_sup_left (iSup₂_le fun e he => ?_))
    (sup_le le_sup_left (iSup_le fun e => ?_))
  · by_cases hPe : ∀ a, Sum.inr a ∉ G.members e
    · rw [show {i | Sum.inl i ∈ G.members e} = {i | z ω (Sum.inr e, i) = true} from
        Set.ext fun i => by simp [hz2, hPe, he]]
      exact le_sup_of_le_right (le_iSup_of_le e le_rfl)
    · obtain ⟨a, ha⟩ : ∃ a, Sum.inr a ∈ G.members e := by
        by_contra hc
        exact hPe fun a ha => hc ⟨a, ha⟩
      exact le_sup_of_le_left (le_iSup_of_le a (Setoid.block_mono fun i hi => ⟨e, he, hi, ha⟩))
  · by_cases hPe : ∀ a, Sum.inr a ∉ G.members e
    · by_cases hωe : ω e = true
      · rw [show {i | z ω (Sum.inr e, i) = true} = {i | Sum.inl i ∈ G.members e} from
          Set.ext fun i => by simp [hz2, hPe, hωe]]
        exact le_sup_of_le_right (le_iSup₂_of_le e hωe le_rfl)
      · have hbot : {i | z ω (Sum.inr e, i) = true}.Subsingleton := by
          intro i hi j hj
          by_contra hij
          have hi' := (hz2 ω e i).1 hi
          have hj' := (hz2 ω e j).1 hj
          obtain ⟨g, hg⟩ := hf' e ⟨i, hi'.2.1⟩
          have hgmem := hf e g hg
          have hpair := hG.members_eq_pair hi'.2.1 hj'.2.1 (fun h' => hij (Sum.inl_injective h'))
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hgmem
          rcases hgmem with h1 | h1
          · exact hωe (hi'.2.2 (by rw [hg, Sum.inl_injective h1]))
          · exact hωe (hj'.2.2 (by rw [hg, Sum.inl_injective h1]))
        exact (Setoid.block_eq_bot_iff.2 hbot).trans_le bot_le
    · have hset : {i | z ω (Sum.inr e, i) = true} = ∅ := by
        ext i
        simp [hz2, hPe]
      rw [hset, Setoid.block_empty]
      exact bot_le

/-- **The star presentation of a hub law**: the law of a bond network without edges between hidden
vertices is the law of finitely many independent stars. -/
theorem exists_starFamilyLaw_eq [Fintype T] [DecidableEq T] {ν : Setoid T → ℝ}
    (hν : ν ∈ hubLaws T) :
    ∃ (h : ℕ) (p : Fin h → T → ℝ), (∀ a i, p a i ∈ Set.Icc 0 1) ∧ ν = starFamilyLaw p := by
  obtain ⟨h, m, G, p, hG, hA, hp, rfl⟩ := hν
  classical
  obtain ⟨f, hf, hf'⟩ : ∃ f : Fin m → Option T,
      (∀ e i, f e = some i → Sum.inl i ∈ G.members e) ∧
        ∀ e, (∃ i, Sum.inl i ∈ G.members e) → ∃ i, f e = some i := by
    refine ⟨fun e => if hx : ∃ i, Sum.inl i ∈ G.members e then some hx.choose else none,
      ?_, ?_⟩
    · intro e i hi
      dsimp only at hi
      split_ifs at hi with hx
      obtain rfl := Option.some.inj hi
      exact hx.choose_spec
    · intro e hx
      refine ⟨hx.choose, ?_⟩
      dsimp only
      simp [hx]
  obtain ⟨z, hz1, hz2⟩ : ∃ z : (Fin m → Bool) → (Fin h ⊕ Fin m) × T → Bool,
      (∀ ω a i, z ω (Sum.inl a, i) = true ↔
        ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧ Sum.inr a ∈ G.members e) ∧
      (∀ ω e i, z ω (Sum.inr e, i) = true ↔
        (∀ a, Sum.inr a ∉ G.members e) ∧ Sum.inl i ∈ G.members e ∧
          (f e = some i → ω e = true)) := by
    refine ⟨fun ω x => match x with
      | (Sum.inl a, i) => decide (∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧
          Sum.inr a ∈ G.members e)
      | (Sum.inr e, i) => decide ((∀ a, Sum.inr a ∉ G.members e) ∧ Sum.inl i ∈ G.members e ∧
          (f e = some i → ω e = true)), fun _ _ _ => decide_eq_true_iff,
      fun _ _ _ => decide_eq_true_iff⟩
  obtain ⟨D, hD, hdep⟩ := exists_dependsOn_disjoint G hG hA hz1 hz2
  have hclaim := termPartition_eq_iSup_block_reading G hG hA hf hf' hz1 hz2
  have hlaw : G.termLaw Sum.inl p =
      starFamilyLaw fun c i => bernProb p {ω | z ω (c, i) = true} := by
    funext π
    simp only [Network.termLaw_apply, hclaim]
    rw [starFamilyLaw_apply]
    exact bernExp_comp_of_dependsOn p z hD hdep
      (Set.indicator {y | ⨆ c, Setoid.block {i | y (c, i) = true} = π} 1)
  refine ⟨h + m, fun a i => bernProb p {ω | z ω (finSumFinEquiv.symm a, i) = true}, ?_, ?_⟩
  · exact fun a i => Set.mem_Icc.2 ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩
  · rw [hlaw, ← starFamilyLaw_comp_equiv finSumFinEquiv
      (fun a i => bernProb p {ω | z ω (finSumFinEquiv.symm a, i) = true})]
    simp only [Equiv.symm_apply_apply]

/-- **Star presentation**: the laws of bond networks without edges between hidden vertices are the
laws of finite families of independent stars. -/
theorem hubLaws_eq_starFamilyLaw [Fintype T] [DecidableEq T] :
    hubLaws T = {ν | ∃ (h : ℕ) (p : Fin h → T → ℝ), (∀ a i, p a i ∈ Set.Icc 0 1) ∧
      ν = starFamilyLaw p} := by
  ext ν
  refine ⟨exists_starFamilyLaw_eq, ?_⟩
  rintro ⟨h, p, hp, rfl⟩
  exact starFamilyLaw_mem_hubLaws p hp

end Membership

end Percolation
