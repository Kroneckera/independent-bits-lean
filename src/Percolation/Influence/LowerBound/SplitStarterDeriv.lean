/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.SplitStarter
public import Percolation.Influence.LowerBound.ConeInvariance

/-!
# Influence of a fair spoke on an exterior test

An explicit event witnesses a positive response of a spoke to a test in the cone.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

/-- The linear functional on the partitions of three outlets: `⊥ ↦ 0` and
`threeStateToSetoid (u + 1) ↦ h u`. -/
private noncomputable def phiF (h : Fin 4 → ℝ) (π : Setoid (Fin 3)) : ℝ :=
  ∑ u : Fin 4, h u * (if π = threeStateToSetoid u.succ then 1 else 0)

private theorem threeStateToSetoid_injective : Function.Injective threeStateToSetoid :=
  fun _ _ h => threeStateEquiv.injective h

private theorem phiF_state (h : Fin 4 → ℝ) (u : Fin 4) :
    phiF h (threeStateToSetoid u.succ) = h u := by
  unfold phiF
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hvu
    have hne : threeStateToSetoid u.succ ≠ threeStateToSetoid v.succ := fun e =>
      hvu (Fin.succ_injective _ (threeStateToSetoid_injective e)).symm
    simp [hne]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

private theorem phiF_bot (h : Fin 4 → ℝ) : phiF h ⊥ = 0 := by
  unfold phiF
  refine Finset.sum_eq_zero fun u _ => ?_
  have hne : (⊥ : Setoid (Fin 3)) ≠ threeStateToSetoid u.succ := fun e => by
    have h0 : (0 : Fin 5) = u.succ :=
      threeStateToSetoid_injective (e : threeStateToSetoid 0 = threeStateToSetoid u.succ)
    exact Fin.succ_ne_zero u h0.symm
  simp [hne]

private theorem phiF_top (h : Fin 4 → ℝ) : phiF h ⊤ = h 3 := phiF_state h 3

private theorem phiF_alone (h : Fin 4 → ℝ) (i : Fin 3) : phiF h (alone i) = h i.castSucc := by
  rw [alone_eq_threeState, phiF_state]

/-- The values of `phiF` on partitions lie between `0` and `h 3` for `h ∈ InCone`. -/
private theorem phiF_nonneg {h : Fin 4 → ℝ} (hh : InCone h) (π : Setoid (Fin 3)) :
    0 ≤ phiF h π ∧ phiF h π ≤ h 3 := by
  have h3 : 0 ≤ h 3 := le_trans (hh.1 0).1 (hh.1 0).2
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · rw [phiF_bot]
    exact ⟨le_rfl, h3⟩
  · rw [phiF_top]
    exact ⟨h3, le_rfl⟩
  · rw [phiF_alone]
    exact ⟨(hh.1 i).1, (hh.1 i).2⟩

/-- Comparable partitions of three outlets are `⊥`, `⊤`, or equal. -/
private theorem le_cases {π σ : Setoid (Fin 3)} (hle : π ≤ σ) :
    π = ⊥ ∨ σ = ⊤ ∨ π = σ := by
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases setoid_fin_three_cases σ with rfl | rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · have h01 := Setoid.le_def.1 hle (x := 0) (y := 1) (by simp)
    simp at h01
  · exact Or.inr (Or.inl rfl)
  · have h01 := Setoid.le_def.1 hle (x := j) (y := j + 1) (by simp)
    rcases alone_rel.1 h01 with h' | ⟨h1, -⟩
    · exact absurd h' (fin3_key' j).1
    · exact absurd rfl h1
  · exact absurd (Setoid.le_def.1 hle (x := i + 1) (y := i + 2)
      (alone_rel.2 (Or.inr ⟨(fin3_key' i).1.symm, (fin3_key' i).2.1.symm⟩)))
      (fun h => (fin3_key' i).2.2 h)
  · exact Or.inr (Or.inl rfl)
  · by_cases hij : i = j
    · subst hij
      exact Or.inr (Or.inr rfl)
    · have h := Setoid.le_def.1 hle (x := i + 1) (y := i + 2)
        (alone_rel.2 (Or.inr ⟨(fin3_key' i).1.symm, (fin3_key' i).2.1.symm⟩))
      rcases alone_rel.1 h with h' | ⟨h1, h2⟩
      · exact absurd h' (fin3_key' i).2.2
      · rcases fin3_key i j hij with h3 | h3
        · exact absurd h3.symm h1
        · exact absurd h3.symm h2

/-- `phiF` is monotone on the partitions of three outlets when `h ∈ InCone`. -/
private theorem phiF_mono {h : Fin 4 → ℝ} (hh : InCone h) : Monotone (phiF h) := by
  intro π σ hle
  rcases le_cases hle with rfl | rfl | rfl
  · rw [phiF_bot]
    exact (phiF_nonneg hh _).1
  · rw [phiF_top]
    exact (phiF_nonneg hh _).2
  · exact le_rfl

/-- Marginal of the bias at `e` set to one. -/
private theorem bernExp_update_one' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f : (ι → Bool) → ℝ) (i : ι) :
    bernExp (Function.update p i 1) f = bernExp p (fun ω => f (Function.update ω i true)) := by
  rw [bernExp_update_bias_eq, one_mul, influence, ← bernExp_add]
  exact bernExp_congr p fun ω => by simp only [coordDeriv_apply]; ring

/-- Marginal of the bias at `e` set to zero. -/
private theorem bernExp_update_zero' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f : (ι → Bool) → ℝ) (i : ι) :
    bernExp (Function.update p i 0) f = bernExp p (fun ω => f (Function.update ω i false)) := by
  rw [bernExp_update_bias_eq, zero_mul, add_zero]

private theorem termLaw_update_one (p x : ℝ) (e : SplitStarterE) (π : Setoid (Fin 3)) :
    splitStarterNet.termLaw splitStarterOut (Function.update (splitStarterBias p x) e 1) π =
      bernExp (splitStarterBias p x) (fun ω => if splitStarterNet.termPartition splitStarterOut
        (Function.update ω e true) = π then 1 else 0) := by
  rw [Network.termLaw_apply, ← bernExp_ite_one, bernExp_update_one']

private theorem termLaw_update_zero (p x : ℝ) (e : SplitStarterE) (π : Setoid (Fin 3)) :
    splitStarterNet.termLaw splitStarterOut (Function.update (splitStarterBias p x) e 0) π =
      bernExp (splitStarterBias p x) (fun ω => if splitStarterNet.termPartition splitStarterOut
        (Function.update ω e false) = π then 1 else 0) := by
  rw [Network.termLaw_apply, ← bernExp_ite_one, bernExp_update_zero']

/-- The influence sum of the exterior test `h` at the fair bond `e`, as the expectation of the
difference of `phiF` at the two configurations of `e`. -/
private theorem termLaw_fair_sum (p x : ℝ) (e : SplitStarterE) (h : Fin 4 → ℝ) :
    ∑ u : Fin 4, h u * (splitStarterNet.termLaw splitStarterOut
        (Function.update (splitStarterBias p x) e 1) (threeStateToSetoid u.succ) -
      splitStarterNet.termLaw splitStarterOut (Function.update (splitStarterBias p x) e 0)
        (threeStateToSetoid u.succ)) =
      bernExp (splitStarterBias p x) (fun ω =>
        phiF h (splitStarterNet.termPartition splitStarterOut (Function.update ω e true)) -
        phiF h (splitStarterNet.termPartition splitStarterOut (Function.update ω e false))) := by
  have hfun : (fun ω => phiF h (splitStarterNet.termPartition splitStarterOut
        (Function.update ω e true)) - phiF h (splitStarterNet.termPartition splitStarterOut
        (Function.update ω e false))) = fun ω => ∑ u : Fin 4, h u *
      ((if splitStarterNet.termPartition splitStarterOut (Function.update ω e true) =
          threeStateToSetoid u.succ then 1 else 0) -
       (if splitStarterNet.termPartition splitStarterOut (Function.update ω e false) =
          threeStateToSetoid u.succ then 1 else 0)) := by
    funext ω
    unfold phiF
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hfun, bernExp_finset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [bernExp_const_mul, bernExp_sub, termLaw_update_one, termLaw_update_zero]

/-- Two outlets `i + 1` and `i + 2` joined through the midpoint `0` are joined to each other, so
`alone i` lies below the partition of the collapsed starter. -/
private theorem alone_le_of_bonds (i : Fin 3) (c : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool)
    (h1 : c (.inr (0, i + 1)) = true) (h2 : c (.inr (0, i + 2)) = true) :
    alone i ≤ starterNet.termPartition .inr c := by
  refine Setoid.le_def.2 fun {x y} hxy => ?_
  rw [Network.termPartition_apply]
  rcases alone_rel.1 hxy with rfl | ⟨hx, hy⟩
  · exact (starterNet.conn c).refl' _
  · have key : ∀ i x y : Fin 3, x ≠ i → y ≠ i →
        x = y ∨ (x = i + 1 ∧ y = i + 2) ∨ (x = i + 2 ∧ y = i + 1) := by decide
    have e1 : starterNet.conn c (.inl 0) (.inr (i + 1)) :=
      Network.conn_of_mem_members (G := starterNet) (e := .inr (0, i + 1)) h1
        ((mem_starterNet_spoke 0 (i + 1) _).2 (Or.inl rfl))
        ((mem_starterNet_spoke 0 (i + 1) _).2 (Or.inr rfl))
    have e2 : starterNet.conn c (.inl 0) (.inr (i + 2)) :=
      Network.conn_of_mem_members (G := starterNet) (e := .inr (0, i + 2)) h2
        ((mem_starterNet_spoke 0 (i + 2) _).2 (Or.inl rfl))
        ((mem_starterNet_spoke 0 (i + 2) _).2 (Or.inr rfl))
    have hc12 : starterNet.conn c (.inr (i + 1)) (.inr (i + 2)) :=
      Setoid.trans' _ (Setoid.symm' _ e1) e2
    rcases key i x y hx hy with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h]
    · rw [h3, h4]
      exact hc12
    · rw [h3, h4]
      exact Setoid.symm' _ hc12

/-- An outlet whose spokes are all closed is joined to no other vertex. -/
private theorem isolated_of_closed (c : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool) (z : Fin 3)
    (hz : ∀ v : Fin 6, c (.inr (v, z)) = false) (w : Fin 6 ⊕ Fin 3)
    (hw : starterNet.conn c (.inr z) w) : w = .inr z := by
  refine Network.mem_of_conn (W := {w : Fin 6 ⊕ Fin 3 | w = .inr z}) ?_ hw rfl
  intro e he a ha haz b _
  have haz' : a = .inr z := haz
  subst haz'
  rcases e with e0 | ⟨v, j⟩
  · simp [starterNet, completeNetwork] at ha
  · rcases (mem_starterNet_spoke v j _).1 ha with h1 | h1
    · cases h1
    · have hjz : j = z := (Sum.inr.inj h1).symm
      rw [hjz, hz v] at he
      exact absurd he (by decide)

/-- With the spokes of the outlets `i` and `i + 1` closed, no two outlets are joined. -/
private theorem termPartition_le_bot_of_closed (c : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool)
    (i : Fin 3) (hi : ∀ v : Fin 6, c (.inr (v, i)) = false)
    (hj : ∀ v : Fin 6, c (.inr (v, i + 1)) = false) :
    starterNet.termPartition .inr c ≤ ⊥ := by
  refine Setoid.le_def.2 fun {x y} hxy => ?_
  rw [Network.termPartition_apply] at hxy
  change x = y
  have key : ∀ i x y : Fin 3, x = y ∨ x = i ∨ x = i + 1 ∨ y = i ∨ y = i + 1 := by decide
  rcases key i x y with h | h | h | h | h
  · exact h
  · have hxy' : starterNet.conn c (.inr i) (.inr y) := h ▸ hxy
    have := isolated_of_closed c i hi (.inr y) hxy'
    rw [h]
    exact (Sum.inr.inj this).symm
  · have hxy' : starterNet.conn c (.inr (i + 1)) (.inr y) := h ▸ hxy
    have := isolated_of_closed c (i + 1) hj (.inr y) hxy'
    rw [h]
    exact (Sum.inr.inj this).symm
  · have hyx : starterNet.conn c (.inr i) (.inr x) := h ▸ Setoid.symm' _ hxy
    have := isolated_of_closed c i hi (.inr x) hyx
    rw [h]
    exact Sum.inr.inj this
  · have hyx : starterNet.conn c (.inr (i + 1)) (.inr x) := h ▸ Setoid.symm' _ hxy
    have := isolated_of_closed c (i + 1) hj (.inr x) hyx
    rw [h]
    exact Sum.inr.inj this

private theorem splitFairEdge_inj {a b : Fin 3} (h : splitFairEdge a = splitFairEdge b) : a = b :=
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))

private theorem splitCollapse_zero_true (ω : SplitStarterE → Bool) (j : Fin 3)
    (hf : ω (splitFairEdge j) = true) (hg : ω (splitGateEdge j) = true) :
    splitCollapse ω (.inr (0, j)) = true := by
  simp [splitCollapse, hf, hg]

private theorem splitCollapse_spoke (ω : SplitStarterE → Bool) (v : Fin 6) (hv : v ≠ 0)
    (j : Fin 3) : splitCollapse ω (.inr (v, j)) = ω (.inr (.inl ⟨(v, j), hv⟩)) := by
  simp [splitCollapse, hv]

/-- The spokes of the outlets from the hidden vertices `v ≠ 0`, as a finite set of edges. -/
private def spokeFinset : Finset SplitStarterE :=
  (Finset.univ : Finset {q : Fin 6 × Fin 3 // q.1 ≠ 0}).map
    ⟨fun q => .inr (.inl q), fun _ _ hab => Sum.inl_injective (Sum.inr_injective hab)⟩

private theorem mem_spokeFinset (v : Fin 6) (hv : v ≠ 0) (j : Fin 3) :
    (.inr (.inl ⟨(v, j), hv⟩) : SplitStarterE) ∈ spokeFinset :=
  Finset.mem_map.2 ⟨⟨(v, j), hv⟩, Finset.mem_univ _, rfl⟩

private theorem card_spokeFinset : spokeFinset.card = 15 := by
  rw [spokeFinset, Finset.card_map, Finset.card_univ]
  rfl

/-- The bonds that the witness event asks to be open: the gate of `i + 1`, and the fair and gate
bonds of `i + 2`. -/
private def witT (i : Fin 3) : Finset SplitStarterE :=
  {splitGateEdge (i + 1), splitFairEdge (i + 2), splitGateEdge (i + 2)}

/-- The series pair of the midpoint `i`, which the witness event asks not to be open. -/
private def witF0 (i : Fin 3) : Finset SplitStarterE := {splitFairEdge i, splitGateEdge i}

/-- The three conditions witnessing the effect of a fair spoke. -/
private def witEvents (i : Fin 3) : Fin 3 → Set (SplitStarterE → Bool) :=
  ![{ω | ∀ k ∈ witT i, ω k = true}, {ω | ∀ k ∈ spokeFinset, ω k = false},
    {ω | ∀ k ∈ witF0 i, ω k = true}ᶜ]

private theorem dependsOn_forall_eq {ι : Type*} (F : Finset ι) (b : Bool) :
    DependsOn (fun ω : ι → Bool => ω ∈ {ω | ∀ k ∈ F, ω k = b}) ↑F := by
  intro ω ω' hω
  apply propext
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h1 k hk
    rw [← hω k (Finset.mem_coe.2 hk)]
    exact h1 k hk
  · intro h1 k hk
    rw [hω k (Finset.mem_coe.2 hk)]
    exact h1 k hk

private theorem dependsOn_forall_eq_compl {ι : Type*} (F : Finset ι) (b : Bool) :
    DependsOn (fun ω : ι → Bool => ω ∈ {ω | ∀ k ∈ F, ω k = b}ᶜ) ↑F := by
  intro ω ω' hω
  apply propext
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · intro h1 h2
    apply h1
    intro k hk
    rw [hω k (Finset.mem_coe.2 hk)]
    exact h2 k hk
  · intro h1 h2
    apply h1
    intro k hk
    rw [← hω k (Finset.mem_coe.2 hk)]
    exact h2 k hk

private theorem witD_pairwise (i : Fin 3) :
    Pairwise (Function.onFun Disjoint
      ![(↑(witT i) : Set SplitStarterE), (↑spokeFinset : Set SplitStarterE),
        (↑(witF0 i) : Set SplitStarterE)]) := by
  have hi1 : i + 1 ≠ i := fun h' => (fin3_key' i).1 h'.symm
  have hi2 : i + 2 ≠ i := fun h' => (fin3_key' i).2.1 h'.symm
  have hi12 : i + 1 ≠ i + 2 := (fin3_key' i).2.2
  have key1 : Disjoint (↑(witT i) : Set SplitStarterE) ↑spokeFinset := by
    refine Set.disjoint_left.2 fun e he hs => ?_
    obtain ⟨⟨⟨v, j⟩, hv⟩, -, hq⟩ := Finset.mem_map.1 hs
    have hq' : e = .inr (.inl ⟨(v, j), hv⟩) := hq.symm
    rw [hq'] at he
    simp only [Finset.mem_coe, witT, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h <;> simp [splitGateEdge, splitFairEdge] at h
  have key2 : Disjoint (↑(witT i) : Set SplitStarterE) ↑(witF0 i) := by
    refine Set.disjoint_left.2 fun e he hf => ?_
    simp only [Finset.mem_coe, witT, witF0, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with h1 | h1 | h1 <;> rcases hf with h2 | h2 <;>
      have h3 := h1.symm.trans h2 <;> simp [splitGateEdge, splitFairEdge, hi1, hi2] at h3
  have key3 : Disjoint (↑spokeFinset : Set SplitStarterE) ↑(witF0 i) := by
    refine Set.disjoint_left.2 fun e hs hf => ?_
    obtain ⟨⟨⟨v, j⟩, hv⟩, -, hq⟩ := Finset.mem_map.1 hs
    have hq' : (.inr (.inl ⟨(v, j), hv⟩) : SplitStarterE) = e := hq
    simp only [Finset.mem_coe, witF0, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with h | h <;> rw [h] at hq' <;> simp [splitGateEdge, splitFairEdge] at hq'
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact key1
  · exact key2
  · exact key1.symm
  · exact absurd rfl hab
  · exact key3
  · exact key2.symm
  · exact key3.symm
  · exact absurd rfl hab

private theorem witEvents_dependsOn (i : Fin 3) (k : Fin 3) :
    DependsOn (· ∈ witEvents i k)
      (![(↑(witT i) : Set SplitStarterE), (↑spokeFinset : Set SplitStarterE),
        (↑(witF0 i) : Set SplitStarterE)] k) := by
  fin_cases k
  · exact dependsOn_forall_eq _ _
  · exact dependsOn_forall_eq _ _
  · exact dependsOn_forall_eq_compl _ _

/-- The witness event has probability `2 (1 - x)² x ^ 16`. -/
private theorem bernProb_witEvents (p x : ℝ) (i : Fin 3) :
    bernProb (splitStarterBias p x) (⋂ k, witEvents i k) = 2 * (1 - x) * (1 - x) * x ^ 16 := by
  have hT : ∏ k ∈ witT i, splitStarterBias p x k = 2 * (1 - x) * (1 / 2 * (2 * (1 - x))) := by
    unfold witT
    rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · simp [splitStarterBias, splitGateEdge, splitFairEdge]
    · simp [splitFairEdge, splitGateEdge]
    · simp [splitFairEdge, splitGateEdge, (fin3_key' i).2.2]
  have hS : ∏ k ∈ spokeFinset, (1 - splitStarterBias p x k) = x ^ 15 := by
    have hk : ∀ k ∈ spokeFinset, 1 - splitStarterBias p x k = x := by
      intro k hk
      obtain ⟨⟨⟨v, j⟩, hv⟩, -, rfl⟩ := Finset.mem_map.1 hk
      change 1 - splitStarterBias p x (.inr (.inl ⟨(v, j), hv⟩)) = x
      simp [splitStarterBias]
    rw [Finset.prod_congr rfl hk, Finset.prod_const, card_spokeFinset]
  have hF0 : ∏ k ∈ witF0 i, splitStarterBias p x k = 1 - x := by
    unfold witF0
    rw [Finset.prod_pair (by simp [splitFairEdge, splitGateEdge])]
    simp [splitStarterBias, splitFairEdge, splitGateEdge]
  rw [bernProb_iInter_of_dependsOn _ (witD_pairwise i) (witEvents_dependsOn i),
    Fin.prod_univ_three]
  change bernProb _ {ω | ∀ k ∈ witT i, ω k = true} *
    bernProb _ {ω | ∀ k ∈ spokeFinset, ω k = false} *
    bernProb _ {ω | ∀ k ∈ witF0 i, ω k = true}ᶜ = _
  rw [bernProb_forall_mem, bernProb_forall_mem_false, bernProb_compl, bernProb_forall_mem,
    hT, hS, hF0]
  ring

private theorem witness_le_spoke_difference (i : Fin 3) {h : Fin 4 → ℝ} (hh : InCone h) :
    ∀ ω, (⋂ k, witEvents i k).indicator (fun _ => h i.castSucc) ω ≤
      phiF h (splitStarterNet.termPartition splitStarterOut
          (Function.update ω (splitFairEdge (i + 1)) true)) -
        phiF h (splitStarterNet.termPartition splitStarterOut
          (Function.update ω (splitFairEdge (i + 1)) false)) := by
  have hne1 : splitGateEdge (i + 1) ≠ splitFairEdge (i + 1) := by
    simp [splitGateEdge, splitFairEdge]
  have hne2 : splitFairEdge (i + 2) ≠ splitFairEdge (i + 1) := fun h' =>
    (fin3_key' i).2.2.symm (splitFairEdge_inj h')
  have hne3 : splitGateEdge (i + 2) ≠ splitFairEdge (i + 1) := by
    simp [splitGateEdge, splitFairEdge]
  have hfi : splitFairEdge i ≠ splitFairEdge (i + 1) := fun h' =>
    (fin3_key' i).1 (splitFairEdge_inj h')
  have hgi : splitGateEdge i ≠ splitFairEdge (i + 1) := by
    simp [splitGateEdge, splitFairEdge]
  have hsp : ∀ (v : Fin 6) (hv : v ≠ 0) (j : Fin 3),
      (.inr (.inl ⟨(v, j), hv⟩) : SplitStarterE) ≠ splitFairEdge (i + 1) := by
    intro v hv j
    simp [splitFairEdge]
  intro ω
  have hmon : splitStarterNet.termPartition splitStarterOut
      (Function.update ω (splitFairEdge (i + 1)) false) ≤
      splitStarterNet.termPartition splitStarterOut
        (Function.update ω (splitFairEdge (i + 1)) true) :=
    (splitStarterNet.monotone_termPartition splitStarterOut) Network.update_false_le_update_true
  have hmon' := phiF_mono hh hmon
  by_cases hω : ω ∈ ⋂ k, witEvents i k
  · rw [Set.indicator_of_mem hω]
    have hω0 : ∀ k ∈ witT i, ω k = true := Set.mem_iInter.1 hω 0
    have hω1 : ∀ k ∈ spokeFinset, ω k = false := Set.mem_iInter.1 hω 1
    have hω2 : ¬ ∀ k ∈ witF0 i, ω k = true := Set.mem_iInter.1 hω 2
    have hnot : ¬ (ω (splitFairEdge i) = true ∧ ω (splitGateEdge i) = true) := by
      rintro ⟨hf, hg⟩
      apply hω2
      intro k hk
      simp only [witF0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hf
      · exact hg
    have hT : alone i ≤ splitStarterNet.termPartition splitStarterOut
        (Function.update ω (splitFairEdge (i + 1)) true) := by
      rw [termPartition_splitStarterNet_eq]
      refine alone_le_of_bonds i _ (splitCollapse_zero_true _ _ ?_ ?_)
        (splitCollapse_zero_true _ _ ?_ ?_)
      · simp
      · rw [Function.update_of_ne hne1]
        exact hω0 _ (by simp [witT])
      · rw [Function.update_of_ne hne2]
        exact hω0 _ (by simp [witT])
      · rw [Function.update_of_ne hne3]
        exact hω0 _ (by simp [witT])
    have hF : splitStarterNet.termPartition splitStarterOut
        (Function.update ω (splitFairEdge (i + 1)) false) ≤ ⊥ := by
      rw [termPartition_splitStarterNet_eq]
      refine termPartition_le_bot_of_closed _ i ?_ ?_
      · intro v
        by_cases hv : v = 0
        · subst hv
          simp only [splitCollapse, ↓reduceDIte]
          rw [Function.update_of_ne hfi, Function.update_of_ne hgi]
          cases hf : ω (splitFairEdge i) <;> cases hg : ω (splitGateEdge i) <;>
            simp_all
        · rw [splitCollapse_spoke _ v hv i, Function.update_of_ne (hsp v hv i)]
          exact hω1 _ (mem_spokeFinset v hv i)
      · intro v
        by_cases hv : v = 0
        · subst hv
          simp only [splitCollapse, ↓reduceDIte]
          rw [Function.update_self]
          simp
        · rw [splitCollapse_spoke _ v hv (i + 1), Function.update_of_ne (hsp v hv (i + 1))]
          exact hω1 _ (mem_spokeFinset v hv (i + 1))
    have hT' := phiF_mono hh hT
    have hF' := phiF_mono hh hF
    rw [phiF_alone] at hT'
    rw [phiF_bot] at hF'
    linarith
  · rw [Set.indicator_of_notMem hω]
    linarith

/-- For any exterior test `h ∈ InCone` and parameters `p ∈ [0, 1]`, `x ∈ (0.7, 0.95)`,
one of the three fair spoke bonds `e = splitFairEdge j` satisfies the §4 derivative lower bound
`∑ u : Fin 4, h u * (μ_{e=1}(u) - μ_{e=0}(u)) ≥ 0.1 * 0.05 * 0.7^16 * (hNorm h / 4.5)`. -/
theorem exists_fair_spoke_deriv_ge {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : (7 / 10 : ℝ) < x) (hx1 : x < (95 / 100 : ℝ))
    {h : Fin 4 → ℝ} (hh : InCone h) :
    ∃ j : Fin 3,
      let e := splitFairEdge j
      (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) * (hNorm h / (9 / 2 : ℝ)) ≤
        ∑ u : Fin 4, h u *
          (splitStarterNet.termLaw splitStarterOut (Function.update (splitStarterBias p x) e 1)
              (threeStateToSetoid u.succ) -
           splitStarterNet.termLaw splitStarterOut (Function.update (splitStarterBias p x) e 0)
              (threeStateToSetoid u.succ)) := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun l : Fin 3 => h l.castSucc
  have h0 : h 0 ≤ h i.castSucc := hi 0
  have h1 : h 1 ≤ h i.castSucc := hi 1
  have h2 : h 2 ≤ h i.castSucc := hi 2
  have hsum : h 3 ≤ 3 * h i.castSucc := by linarith [hh.2.1]
  have hbound : hNorm h / (9 / 2) ≤ h i.castSucc := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 2)]
    linarith [hNorm_le_three_halves_last hh]
  refine ⟨i + 1, ?_⟩
  dsimp only
  rw [termLaw_fair_sum]
  have hβ : IsBias (splitStarterBias p x) := isBias_splitStarterBias hp0 hp1 hx0 hx1
  have hpt := witness_le_spoke_difference i hh
  have hmono := bernExp_mono hβ hpt
  rw [bernExp_indicator_const] at hmono
  have hPW : (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) ≤
      bernProb (splitStarterBias p x) (⋂ k, witEvents i k) := by
    rw [bernProb_witEvents]
    have hx1' : (1 / 10 : ℝ) ≤ 2 * (1 - x) := by linarith
    have hx2' : (5 / 100 : ℝ) ≤ 1 - x := by linarith
    have hx3' : (7 / 10 : ℝ) ^ (16 : ℕ) ≤ x ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) hx0.le 16
    exact mul_le_mul (mul_le_mul hx1' hx2' (by norm_num) (by linarith))
      hx3' (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hN : 0 ≤ hNorm h / (9 / 2) := div_nonneg (hNorm_nonneg h) (by norm_num)
  have hP : 0 ≤ bernProb (splitStarterBias p x) (⋂ k, witEvents i k) :=
    le_trans (by positivity) hPW
  calc (1 / 10 : ℝ) * (5 / 100 : ℝ) * (7 / 10 : ℝ) ^ (16 : ℕ) * (hNorm h / (9 / 2 : ℝ))
      ≤ bernProb (splitStarterBias p x) (⋂ k, witEvents i k) * (hNorm h / (9 / 2)) :=
        mul_le_mul_of_nonneg_right hPW hN
    _ ≤ bernProb (splitStarterBias p x) (⋂ k, witEvents i k) * h i.castSucc :=
        mul_le_mul_of_nonneg_left hbound hP
    _ = h i.castSucc * bernProb (splitStarterBias p x) (⋂ k, witEvents i k) := mul_comm _ _
    _ ≤ _ := hmono

end Percolation.Influence.LowerBound
