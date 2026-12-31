/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Law.TwoValues
public import Percolation.Network.Operations

/-!
# Splitting networks along terminals

Disjoint families of edges interact only through the shared terminals. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {V E T : Type*}

/-- If edges in `S` and `Sᶜ` share no non-terminal vertex, then for every configuration `ω` the
terminal partition splits as the join of the two subnetwork terminal partitions. -/
theorem termPartition_split_edges (G : Network V E) (t : T → V) (S : Finset E)
    (hsep : ∀ v : V, v ∉ Set.range t →
      ∀ e₁ ∈ S, v ∈ G.members e₁ → ∀ e₂ ∉ S, v ∉ G.members e₂)
    (ω : E → Bool) :
    G.termPartition t ω =
      (G.comp (Subtype.val : {e : E // e ∈ S} → _)).termPartition t (fun e => ω e.val) ⊔
      (G.comp (Subtype.val : {e : E // e ∉ S} → _)).termPartition t (fun e => ω e.val) := by
  let G₁ := G.comp (Subtype.val : {e : E // e ∈ S} → _)
  let G₂ := G.comp (Subtype.val : {e : E // e ∉ S} → _)
  let ω₁ : {e : E // e ∈ S} → Bool := fun e => ω e.val
  let ω₂ : {e : E // e ∉ S} → Bool := fun e => ω e.val
  have hle1 : G₁.termPartition t ω₁ ≤ G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂ := le_sup_left
  have hle2 : G₂.termPartition t ω₂ ≤ G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂ := le_sup_right
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro a b hab
    change G.conn ω (t a) (t b) at hab
    rw [Network.conn_iff_reflTransGen] at hab
    suffices hwalk : ∀ v : V, Relation.ReflTransGen (G.Joins ω) (t a) v →
        ∃ c : T, (G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂) a c ∧
          (v = t c ∨ G₁.conn ω₁ (t c) v ∨ G₂.conn ω₂ (t c) v) by
      obtain ⟨c, hac, hcb⟩ := hwalk (t b) hab
      rcases hcb with heq | h1 | h2
      · have hcb' : (G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂) c b :=
          hle1 (by change G₁.conn ω₁ (t c) (t b); exact heq ▸ (G₁.conn ω₁).refl' _)
        exact Setoid.trans' _ hac hcb'
      · exact Setoid.trans' _ hac (hle1 h1)
      · exact Setoid.trans' _ hac (hle2 h2)
    intro v hpath
    induction hpath with
    | refl => exact ⟨a, Setoid.refl' _ a, .inl rfl⟩
    | @tail u w _ huw ih =>
      obtain ⟨c, hac, hcu⟩ := ih
      obtain ⟨e, he_open, hu_mem, hw_mem⟩ := huw
      by_cases hu_term : u ∈ Set.range t
      · obtain ⟨d, rfl⟩ := hu_term
        have hcd : (G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂) c d := by
          rcases hcu with heq | h1 | h2
          · exact hle1
              (by change G₁.conn ω₁ (t c) (t d); exact heq ▸ (G₁.conn ω₁).refl' _)
          · exact hle1 h1
          · exact hle2 h2
        have had : (G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂) a d := Setoid.trans' _ hac hcd
        by_cases heS : e ∈ S
        · exact ⟨d, had, .inr (.inl (Network.conn_of_mem_members (G := G₁) (e := ⟨e, heS⟩)
            he_open hu_mem hw_mem))⟩
        · exact ⟨d, had, .inr (.inr (Network.conn_of_mem_members (G := G₂) (e := ⟨e, heS⟩)
            he_open hu_mem hw_mem))⟩
      · rcases hcu with rfl | h1 | h2
        · exact absurd ⟨c, rfl⟩ hu_term
        · have heS : e ∈ S := by
            by_contra heNS
            have hne : t c ≠ u := fun h => hu_term ⟨c, h⟩
            rw [Network.conn_iff_reflTransGen] at h1
            cases h1 with
            | refl => exact hne rfl
            | @tail z _ _ hzu =>
              obtain ⟨⟨e₁, he₁S⟩, _, _, hu₁⟩ := hzu
              exact hsep u hu_term e₁ he₁S hu₁ e heNS hu_mem
          exact ⟨c, hac, .inr (.inl ((G₁.conn ω₁).trans' h1
            (Network.conn_of_mem_members (G := G₁) (e := ⟨e, heS⟩) he_open hu_mem hw_mem)))⟩
        · have heNS : e ∉ S := by
            intro heS
            have hne : t c ≠ u := fun h => hu_term ⟨c, h⟩
            rw [Network.conn_iff_reflTransGen] at h2
            cases h2 with
            | refl => exact hne rfl
            | @tail z _ _ hzu =>
              obtain ⟨⟨e₂, he₂NS⟩, _, _, hu₂⟩ := hzu
              exact hsep u hu_term e heS hu_mem e₂ he₂NS hu₂
          exact ⟨c, hac, .inr (.inr ((G₂.conn ω₂).trans' h2
            (Network.conn_of_mem_members (G := G₂) (e := ⟨e, heNS⟩) he_open hu_mem hw_mem)))⟩
  · intro x y hxy
    exact Setoid.eqvGen_mono (fun _ _ ⟨e, he, ha, hb⟩ => ⟨e.val, he, ha, hb⟩) hxy
  · intro x y hxy
    exact Setoid.eqvGen_mono (fun _ _ ⟨e, he, ha, hb⟩ => ⟨e.val, he, ha, hb⟩) hxy

/-- **Independent edge-set splitting**: if `S` and `Sᶜ` share no non-terminal vertex, then
`G.termLaw t p` equals the `lawJoin` of the two subnetworks' terminal laws. -/
theorem termLaw_split_edges [Fintype E] [DecidableEq E] [Finite T]
    (G : Network V E) (t : T → V) (p : E → ℝ) (S : Finset E)
    (hsep : ∀ v : V, v ∉ Set.range t →
      ∀ e₁ ∈ S, v ∈ G.members e₁ → ∀ e₂ ∉ S, v ∉ G.members e₂) :
    G.termLaw t p =
      lawJoin ((G.comp (Subtype.val : {e : E // e ∈ S} → _)).termLaw t fun e => p e.val)
        ((G.comp (Subtype.val : {e : E // e ∉ S} → _)).termLaw t fun e => p e.val) := by
  classical
  let eSplit : ({e : E // e ∈ S} ⊕ {e : E // e ∉ S}) ≃ E :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun e => if h : e ∈ S then Sum.inl ⟨e, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun x => by rcases x with ⟨e, h⟩ | ⟨e, h⟩ <;> simp [h]
      right_inv := fun e => by by_cases h : e ∈ S <;> simp [h] }
  let G₁ := G.comp (Subtype.val : {e : E // e ∈ S} → _)
  let G₂ := G.comp (Subtype.val : {e : E // e ∉ S} → _)
  let p₁ : {e : E // e ∈ S} → ℝ := fun e => p e.val
  let p₂ : {e : E // e ∉ S} → ℝ := fun e => p e.val
  funext π
  rw [Network.termLaw_apply, lawJoin_apply]
  have h1 : ∀ σ : Setoid T, ∑ τ : Setoid T,
      (if σ ⊔ τ = π then G₁.termLaw t p₁ σ * G₂.termLaw t p₂ τ else 0) =
      G₁.termLaw t p₁ σ * bernProb p₂ {ω₂ | σ ⊔ G₂.termPartition t ω₂ = π} := by
    intro σ
    have h := G₂.sum_termLaw_mul t p₂ fun τ => if σ ⊔ τ = π then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    calc ∑ τ, (if σ ⊔ τ = π then G₁.termLaw t p₁ σ * G₂.termLaw t p₂ τ else 0)
        = G₁.termLaw t p₁ σ * ∑ τ, if σ ⊔ τ = π then G₂.termLaw t p₂ τ else 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
      _ = G₁.termLaw t p₁ σ *
            bernExp p₂ (fun ω₂ => if σ ⊔ G₂.termPartition t ω₂ = π then 1 else 0) := by
            rw [h]
      _ = G₁.termLaw t p₁ σ * bernProb p₂ {ω₂ | σ ⊔ G₂.termPartition t ω₂ = π} := by
            rw [bernProb_def]; rfl
  change _ = ∑ σ, ∑ τ, (if σ ⊔ τ = π then G₁.termLaw t p₁ σ * G₂.termLaw t p₂ τ else 0)
  simp only [h1]
  rw [G₁.sum_termLaw_mul t p₁ fun σ => bernProb p₂ {ω₂ | σ ⊔ G₂.termPartition t ω₂ = π}]
  have hcomb : bernProb p {ω | G.termPartition t ω = π} =
      bernProb (Sum.elim p₁ p₂) {ω | G.termPartition t (ω ∘ eSplit.symm) = π} := by
    have hp : Sum.elim p₁ p₂ = p ∘ eSplit := by
      funext x; rcases x with ⟨e, h⟩ | ⟨e, h⟩ <;> rfl
    rw [hp, ← bernProb_comp_equiv]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have hcomp : (ω ∘ eSplit) ∘ eSplit.symm = ω := by
      funext e; simp
    rw [hcomp]
  rw [hcomb, bernProb_def, bernExp_sumElim]
  refine bernExp_congr p₁ fun ω₁ => ?_
  rw [bernProb_def]
  refine bernExp_congr p₂ fun ω₂ => ?_
  have hpart : G.termPartition t (Sum.elim ω₁ ω₂ ∘ eSplit.symm) =
      G₁.termPartition t ω₁ ⊔ G₂.termPartition t ω₂ := by
    rw [termPartition_split_edges G t S hsep]
    congr 1
    · congr 1; funext ⟨e, he⟩; simp [eSplit, he]
    · congr 1; funext ⟨e, he⟩; simp [eSplit, he]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hpart]

/-- If `t : T → V` is injective and a network's edges only touch `{t a, t b}` among `Set.range t`,
then its terminal law equals `hyperedgeLaw {a, b} (connProb (G.termLaw t p) a b)`. -/
theorem termLaw_eq_hyperedgeLaw_pair [Fintype E] [DecidableEq E] [Finite T] [DecidableEq T]
    (G : Network V E) {t : T → V} (ht_inj : Function.Injective t) (p : E → ℝ) (a b : T)
    (htouch : ∀ x : T, x ≠ a → x ≠ b → ∀ e : E, t x ∉ G.members e) :
    G.termLaw t p = hyperedgeLaw ({a, b} : Finset T) (connProb (G.termLaw t p) a b) := by
  classical
  have hiso (ω : E → Bool) (x : T) (hxa : x ≠ a) (hxb : x ≠ b) (y : T)
      (hxy : G.conn ω (t x) (t y)) : x = y := by
    have hmem := Network.mem_of_conn (G := G) (W := {t x})
      (fun e _ u hu huW _ _ => by
        rw [Set.mem_singleton_iff] at huW; subst huW
        exact absurd hu (htouch x hxa hxb e))
      hxy (Set.mem_singleton (t x))
    rw [Set.mem_singleton_iff] at hmem
    exact (ht_inj hmem).symm
  have hpart (ω : E → Bool) :
      G.termPartition t ω =
        if G.conn ω (t a) (t b) then Setoid.block (({a, b} : Finset T) : Set T) else ⊥ := by
    by_cases hab : G.conn ω (t a) (t b)
    · rw [ite_eq_left hab]
      refine Setoid.ext fun x y => ?_
      simp only [Network.termPartition_apply, Setoid.block_rel, Finset.coe_pair,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        by_cases hx : x = a ∨ x = b
        · by_cases hy : y = a ∨ y = b
          · exact .inr ⟨hx, hy⟩
          · push Not at hy
            exact .inl (hiso ω y hy.1 hy.2 x ((G.conn ω).symm' hxy)).symm
        · push Not at hx
          exact .inl (hiso ω x hx.1 hx.2 y hxy)
      · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
        · exact (G.conn ω).refl' _
        · exact (G.conn ω).refl' _
        · exact hab
        · exact (G.conn ω).symm' hab
        · exact (G.conn ω).refl' _
    · rw [ite_eq_right hab]
      refine Setoid.ext fun x y => ?_
      simp only [Network.termPartition_apply, Setoid.bot_def]
      constructor
      · intro hxy
        by_cases hx : x = a ∨ x = b
        · by_cases hy : y = a ∨ y = b
          · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact absurd hxy hab
            · exact absurd ((G.conn ω).symm' hxy) hab
            · rfl
          · push Not at hy
            exact (hiso ω y hy.1 hy.2 x ((G.conn ω).symm' hxy)).symm
        · push Not at hx
          exact hiso ω x hx.1 hx.2 y hxy
      · rintro rfl; exact (G.conn ω).refl' _
  have hconn : connProb (G.termLaw t p) a b = bernProb p {ω | G.conn ω (t a) (t b)} := by
    rw [connProb_def, lawProb_termLaw]; rfl
  have hnotconn : 1 - connProb (G.termLaw t p) a b = bernProb p {ω | ¬G.conn ω (t a) (t b)} := by
    rw [hconn, bernProb_def, bernProb_def]
    have h1 : (1 : ℝ) - bernExp p (({ω | G.conn ω (t a) (t b)} : Set _).indicator 1) =
        bernExp p (fun _ => 1) - bernExp p (({ω | G.conn ω (t a) (t b)} : Set _).indicator 1) := by
      rw [bernExp_const]
    rw [h1, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    by_cases h : G.conn ω (t a) (t b) <;> simp [h]
  funext π
  rw [Network.termLaw_apply, hyperedgeLaw_apply, hnotconn, hconn, bernProb_def, bernProb_def,
    bernProb_def, bernExp, bernExp, bernExp, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hpart ω]
  by_cases h : G.conn ω (t a) (t b) <;> simp [h]

/-- If `f : T' → T` and `G` touches no terminal outside `Set.range f`, then
`G.termLaw t p = lawMap f (G.termLaw (t ∘ f) p)`. -/
theorem termLaw_eq_lawMap_of_isolated {T' : Type*} [Fintype E] [DecidableEq E] [Finite T]
    [Finite T']
    (G : Network V E) {t : T → V} (ht_inj : Function.Injective t) {f : T' → T}
    (_hf_inj : Function.Injective f) (p : E → ℝ)
    (hiso : ∀ x : T, x ∉ Set.range f → ∀ e : E, t x ∉ G.members e) :
    G.termLaw t p = lawMap f (G.termLaw (t ∘ f) p) := by
  classical
  have hpart (ω : E → Bool) :
      G.termPartition t ω = (G.termPartition (t ∘ f) ω).map f := by
    have hiso_conn : ∀ x : T, x ∉ Set.range f → ∀ y : T, G.conn ω (t x) (t y) → x = y := by
      intro x hx y hxy
      have hm := Network.mem_of_conn (G := G) (W := {t x})
        (fun e _ u hu huW _ _ => by
          rw [Set.mem_singleton_iff] at huW; subst huW
          exact absurd hu (hiso x hx e))
        hxy (Set.mem_singleton (t x))
      rw [Set.mem_singleton_iff] at hm
      exact (ht_inj hm).symm
    refine le_antisymm ?_ ?_
    · intro x y hxy
      change G.conn ω (t x) (t y) at hxy
      by_cases hx : x ∈ Set.range f
      · by_cases hy : y ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          exact Setoid.le_comap_map (f := f) (show G.termPartition (t ∘ f) ω a b from hxy)
        · obtain rfl : y = x := hiso_conn y hy x ((G.conn ω).symm' hxy)
          exact Setoid.refl' _ _
      · obtain rfl : x = y := hiso_conn x hx y hxy
        exact Setoid.refl' _ _
    · exact Setoid.gc_map_comap.l_le (fun a b hab => hab)
  funext π
  have heq (φ : Setoid T → ℝ) :
      ∑ σ, G.termLaw t p σ * φ σ = ∑ σ, lawMap f (G.termLaw (t ∘ f) p) σ * φ σ := by
    rw [sum_lawMap_mul, Network.sum_termLaw_mul, Network.sum_termLaw_mul]
    exact bernExp_congr p fun ω => by rw [hpart ω]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using heq (fun σ => if σ = π then 1 else 0)

end Percolation
