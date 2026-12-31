/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Law.TwoValues

/-!
# Full-support loopless realizations of bond laws

The network is finite and connections are equivalence classes of vertices. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

section Contraction

universe u

variable {V E T : Type*}

/-- Data of a contracted full-support loopless bond network realizing a terminal law on `T`. -/
structure ContractedBondNet (T : Type u) where
  /-- Vertex type. -/
  V : Type u
  /-- Edge type. -/
  E : Type
  [instFinV : Fintype V]
  [instDecV : DecidableEq V]
  [instFinE : Fintype E]
  [instDecE : DecidableEq E]
  /-- Underlying network. -/
  net : Network V E
  /-- Terminal map. -/
  term : T → V
  /-- Edge biases. -/
  bias : E → ℝ
  /-- Every edge has strictly interior bias `0 < bias e < 1`. -/
  bias_mem_Ioo : ∀ e, bias e ∈ Set.Ioo (0 : ℝ) 1
  /-- Every edge has exactly `2` distinct vertices. -/
  card_members_eq_two : ∀ e, (net.members e).card = 2

attribute [instance] ContractedBondNet.instFinV ContractedBondNet.instDecV
  ContractedBondNet.instFinE ContractedBondNet.instDecE

/-- A contracted bond network is a bond network. -/
theorem ContractedBondNet.isBond (C : ContractedBondNet T) : C.net.IsBond := fun e => by
  rw [C.card_members_eq_two e]

/-- Biases of a contracted bond network satisfy `IsBias`. -/
theorem ContractedBondNet.isBias (C : ContractedBondNet T) : IsBias C.bias := fun e =>
  ⟨(C.bias_mem_Ioo e).1.le, (C.bias_mem_Ioo e).2.le⟩

/-- Every configuration in a contracted bond network has strictly positive Bernoulli weight. -/
theorem ContractedBondNet.bernWeight_pos (C : ContractedBondNet T) (ω : C.E → Bool) :
    0 < bernWeight C.bias ω := by
  rw [bernWeight]
  refine Finset.prod_pos fun e _ => ?_
  obtain ⟨h0, h1⟩ := C.bias_mem_Ioo e
  cases ω e <;> simp [h0, sub_pos.2 h1]

/-- In a contracted bond network, an event of probability `0` never occurs for any `ω`. -/
theorem ContractedBondNet.not_mem_of_lawProb_eq_zero [Finite T] (C : ContractedBondNet T)
    {A : Set (Setoid T)} (h0 : lawProb (C.net.termLaw C.term C.bias) A = 0) (ω : C.E → Bool) :
    C.net.termPartition C.term ω ∉ A := by
  classical
  intro hmem
  rw [lawProb_termLaw, bernProb_def, bernExp] at h0
  have hnn : ∀ ω' ∈ (Finset.univ : Finset (C.E → Bool)),
      0 ≤ bernWeight C.bias ω' *
        ({ω'' | C.net.termPartition C.term ω'' ∈ A} : Set (C.E → Bool)).indicator 1 ω' :=
    fun ω' _ => mul_nonneg (C.bernWeight_pos ω').le (by
      simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 ω (Finset.mem_univ ω)
  rw [Set.indicator_of_mem (show ω ∈ {ω'' | C.net.termPartition C.term ω'' ∈ A} from hmem),
    Pi.one_apply, mul_one] at hterm
  exact (C.bernWeight_pos ω).ne' hterm

/-- In a contracted bond network, if `connProb < 1` for all `x ≠ y`, then `C.term` is injective. -/
theorem ContractedBondNet.term_injective [Finite T] (C : ContractedBondNet T)
    (hlt : ∀ x y : T, x ≠ y → connProb (C.net.termLaw C.term C.bias) x y < 1) :
    Function.Injective C.term := by
  intro x y hxy
  by_contra hne
  have h1 : connProb (C.net.termLaw C.term C.bias) x y = 1 := by
    rw [connProb_def, lawProb_termLaw]
    have huniv : {ω : C.E → Bool | C.net.termPartition C.term ω ∈ {π | π x y}} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Network.termPartition_apply, hxy]
      exact (C.net.conn ω).refl' _
    rw [huniv, bernProb_univ]
  exact (hlt x y hne).ne h1

/-- **Contracting a finite bond network**: given any `μ ∈ bondLaws T`, there exists a
`ContractedBondNet T` realizing `μ`. -/
theorem exists_contractedBondNet [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondLaws T) :
    ∃ C : ContractedBondNet T, C.net.termLaw C.term C.bias = μ := by
  classical
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
  let ω₁ : Fin m → Bool := fun e => decide (p e = 1)
  let r₁ : Setoid (T ⊕ Fin h) := G.conn ω₁
  let V' := Quotient r₁
  let q : T ⊕ Fin h → V' := Quotient.mk r₁
  let E' := {e : Fin m // 0 < p e ∧ p e < 1 ∧ ((G.members e).image q).card = 2}
  let G' : Network V' E' := { members := fun e => (G.members e.val).image q }
  let t' : T → V' := q ∘ Sum.inl
  let p' : E' → ℝ := fun e => p e.val
  let C : ContractedBondNet T :=
    { V := V'
      E := E'
      net := G'
      term := t'
      bias := p'
      bias_mem_Ioo := fun e => ⟨e.property.1, e.property.2.1⟩
      card_members_eq_two := fun e => e.property.2.2 }
  refine ⟨C, ?_⟩
  -- For any configuration `ω` compatible with deterministic 0/1 edges, `G` and `G'` agree
  have hcompat (ω : Fin m → Bool)
      (h0 : ∀ e, p e = 0 → ω e = false) (h1 : ∀ e, p e = 1 → ω e = true) :
      G.termPartition Sum.inl ω = G'.termPartition t' (fun e => ω e.val) := by
    have hle1 : ω₁ ≤ ω := fun e => by
      dsimp only [ω₁]
      by_cases he : p e = 1
      · simp [he, h1 e he]
      · simp [he]
    have hr₁_le : r₁ ≤ G.conn ω := G.conn_mono hle1
    have hconn_iff (x y : T ⊕ Fin h) :
        G.conn ω x y ↔ G'.conn (fun e => ω e.val) (q x) (q y) := by
      constructor
      · intro hxy
        induction hxy with
        | rel a b hab =>
          obtain ⟨e, he_open, ha, hb⟩ := hab
          have hp0 : 0 < p e := lt_of_le_of_ne (hp e).1 fun h0e =>
            Bool.false_ne_true ((h0 e h0e.symm).symm.trans he_open)
          by_cases hp1 : p e = 1
          · have hqab : q a = q b := Quotient.sound
              (Network.conn_of_mem_members (ω := ω₁) (by simp [ω₁, hp1]) ha hb)
            exact hqab ▸ (G'.conn _).refl' _
          · have hlt1 : p e < 1 := lt_of_le_of_ne (hp e).2 hp1
            by_cases hqab : q a = q b
            · exact hqab ▸ (G'.conn _).refl' _
            · have hcard2 : ((G.members e).image q).card = 2 := by
                have hle2 : ((G.members e).image q).card ≤ 2 :=
                  Finset.card_image_le.trans (hG e)
                have hge2 : 2 ≤ ((G.members e).image q).card := by
                  have hsub : ({q a, q b} : Finset V') ⊆ (G.members e).image q := by
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact Finset.mem_image_of_mem q ha
                    · exact Finset.mem_image_of_mem q hb
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_pair hqab] at this
                omega
              exact Network.conn_of_mem_members (G := G') (e := ⟨e, hp0, hlt1, hcard2⟩)
                he_open (Finset.mem_image_of_mem q ha) (Finset.mem_image_of_mem q hb)
        | refl a => exact (G'.conn _).refl' _
        | symm _ _ _ ih => exact (G'.conn _).symm' ih
        | trans _ _ _ _ _ ih1 ih2 => exact (G'.conn _).trans' ih1 ih2
      · intro hxy
        suffices ∀ u v : V', G'.conn (fun e => ω e.val) u v →
            ∀ a b : T ⊕ Fin h, q a = u → q b = v → G.conn ω a b from
          this (q x) (q y) hxy x y rfl rfl
        intro u v huv
        induction huv with
        | rel u v huv =>
          intro a b ha hb
          obtain ⟨⟨e, _, _, _⟩, he_open, hu, hv⟩ := huv
          obtain ⟨a', ha', hqa'⟩ := Finset.mem_image.1 hu
          obtain ⟨b', hb', hqb'⟩ := Finset.mem_image.1 hv
          have haa' : G.conn ω a a' := hr₁_le (Quotient.exact (ha.trans hqa'.symm))
          have hbb' : G.conn ω b' b := hr₁_le (Quotient.exact (hqb'.trans hb.symm))
          exact (G.conn ω).trans' haa' ((G.conn ω).trans'
            (Network.conn_of_mem_members he_open ha' hb') hbb')
        | refl u =>
          intro a b ha hb
          exact hr₁_le (Quotient.exact (ha.trans hb.symm))
        | symm _ _ _ ih =>
          intro a b ha hb; exact (G.conn ω).symm' (ih b a hb ha)
        | trans _ w _ _ _ ih1 ih2 =>
          intro a b ha hb
          obtain ⟨c, rfl⟩ := Quotient.exists_rep w
          exact (G.conn ω).trans' (ih1 a c ha rfl) (ih2 c b rfl hb)
    refine Setoid.ext fun x y => hconn_iff (Sum.inl x) (Sum.inl y)
  -- Show `G'.termLaw t' p' = G.termLaw Sum.inl p` via `bernExp_sumElim` on `E' ⊕ E'ᶜ`
  let P_E : Fin m → Prop := fun e => 0 < p e ∧ p e < 1 ∧ ((G.members e).image q).card = 2
  let eSplit : (E' ⊕ {e : Fin m // ¬P_E e}) ≃ Fin m :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun e => if h : P_E e then Sum.inl ⟨e, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun x => by
        rcases x with ⟨e, h⟩ | ⟨e, h⟩
        · simp only [Sum.elim_inl]
          exact dite_eq_left (show P_E e from h)
        · simp only [Sum.elim_inr]
          exact dite_eq_right (show ¬P_E e from h)
      right_inv := fun e => by by_cases h : P_E e <;> simp [h] }
  let pRest : {e : Fin m // ¬P_E e} → ℝ := fun e => p e.val
  funext π
  change G'.termLaw t' p' π = G.termLaw Sum.inl p π
  rw [Network.termLaw_apply, Network.termLaw_apply]
  have hcomb : bernProb p {ω | G.termPartition Sum.inl ω = π} =
      bernProb (Sum.elim p' pRest) {ω | G.termPartition Sum.inl (ω ∘ eSplit.symm) = π} := by
    have hp_eq : Sum.elim p' pRest = p ∘ eSplit := by
      funext x; rcases x with ⟨e, h⟩ | ⟨e, h⟩ <;> rfl
    rw [hp_eq, ← bernProb_comp_equiv]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have hcomp : (ω ∘ eSplit) ∘ eSplit.symm = ω := by funext e; simp
    rw [hcomp]
  rw [hcomb, bernProb_def, bernProb_def, bernExp_sumElim]
  refine (bernExp_congr p' fun ω' => ?_).symm
  -- Inner expectation over `ωRest`: outside deterministic 0/1 values, `bernWeight pRest ωRest = 0`!
  rw [bernExp]
  have hinner : ∑ ωR : {e : Fin m // ¬P_E e} → Bool,
      bernWeight pRest ωR *
        ({ω | G.termPartition Sum.inl (ω ∘ eSplit.symm) = π} : Set _).indicator 1
          (Sum.elim ω' ωR) =
      ({ω | G'.termPartition t' ω = π} : Set _).indicator 1 ω' *
        ∑ ωR : {e : Fin m // ¬P_E e} → Bool, bernWeight pRest ωR := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωR _ => ?_
    by_cases hw : bernWeight pRest ωR = 0
    · simp [hw]
    · have h0 : ∀ e : Fin m, p e = 0 → (Sum.elim ω' ωR ∘ eSplit.symm) e = false := by
        intro e he0
        have hnotP : ¬P_E e := fun hP => (lt_irrefl (0 : ℝ)) (he0 ▸ hP.1)
        have hval : (Sum.elim ω' ωR ∘ eSplit.symm) e = ωR ⟨e, hnotP⟩ := by simp [eSplit, hnotP]
        rw [hval]
        by_contra htrue
        have ht : ωR ⟨e, hnotP⟩ = true := by cases h : ωR ⟨e, hnotP⟩ <;> simp_all
        apply hw
        rw [bernWeight]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨e, hnotP⟩ : {e : Fin m // ¬P_E e}))
          (by simp [ht, pRest, he0])
      have h1 : ∀ e : Fin m, p e = 1 → (Sum.elim ω' ωR ∘ eSplit.symm) e = true := by
        intro e he1
        have hnotP : ¬P_E e := fun hP => (lt_irrefl (1 : ℝ)) (he1 ▸ hP.2.1)
        have hval : (Sum.elim ω' ωR ∘ eSplit.symm) e = ωR ⟨e, hnotP⟩ := by simp [eSplit, hnotP]
        rw [hval]
        by_contra hfalse
        have hf : ωR ⟨e, hnotP⟩ = false := by cases h : ωR ⟨e, hnotP⟩ <;> simp_all
        apply hw
        rw [bernWeight]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨e, hnotP⟩ : {e : Fin m // ¬P_E e}))
          (by simp [hf, pRest, he1])
      have htp := hcompat (Sum.elim ω' ωR ∘ eSplit.symm) h0 h1
      have hrestr : (fun e : E' => (Sum.elim ω' ωR ∘ eSplit.symm) e.val) = ω' := funext fun e => by
        change Sum.elim ω' ωR (if h : P_E e.val then Sum.inl ⟨e.val, h⟩ else Sum.inr ⟨e.val, h⟩) =
          ω' e
        rw [dite_eq_left (show P_E e.val from e.property)]
        rfl
      rw [hrestr] at htp
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, Pi.one_apply, htp]
      rw [mul_comm]
  rw [hinner, sum_bernWeight, mul_one]

end Contraction

end Percolation
