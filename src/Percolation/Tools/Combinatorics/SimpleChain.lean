/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Insert

/-!
# Chains without repetitions

Mathlib-only tool. Outline: `GUIDE.md` §6.3.

Mathlib's `List.exists_isChain_cons_of_relationReflTransGen` gives a chain of a relation between two
elements that are related by its reflexive transitive closure. Here the chain has no repetitions
(`Percolation.exists_nodup_isChain_of_reflTransGen`).

Two repetition-free chains, from `a` to `b` and from `c` to `d`, through two common elements:

* `Percolation.eqvGen_of_mem_of_isChain`: two elements of a chain are joined by steps of the chain
  inside the chain; `Percolation.exists_last_mem_of_isChain`,
  `Percolation.exists_first_last_of_isChain`: the first and the last element of a chain in a set.
* `Percolation.exists_split_of_isChain`: two distinct elements of a chain lie in disjoint parts of
  it, one joined to each end.
* `Percolation.exists_disjoint_eqvGen_of_isChain`: if the chains share two distinct elements, the
  four ends split into two disjoint sets `S ∋ a`, `T ∋ b`, joined by steps inside them as `ac | bd`
  or `ad | bc`.
-/

@[expose] public section

namespace Percolation

variable {V : Type*}

/-- Two elements related by the reflexive transitive closure of `r` are the ends of a chain of `r`
without repetitions. -/
theorem exists_nodup_isChain_of_reflTransGen {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) :
    ∃ l, (a :: l).Nodup ∧ (a :: l).IsChain r ∧ b ∈ (a :: l).getLast? := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_singleton b, .singleton b, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hc, hb⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨l₁, l₂, h⟩ := List.append_of_mem ha
      rw [h] at hl hc hb
      refine ⟨l₂, hl.of_append_right, hc.right_of_append, ?_⟩
      rwa [List.getLast?_append_cons] at hb
    · exact ⟨c :: l, List.nodup_cons.2 ⟨ha, hl⟩, List.isChain_cons_cons.2 ⟨hac, hc⟩, by
        rwa [List.getLast?_cons_cons]⟩

/-! ### Two chains through two common elements -/

section Chains

variable {r : V → V → Prop}

/-- Any two elements of a chain are joined by steps of the chain inside the chain. -/
theorem eqvGen_of_mem_of_isChain {l : List V} (hl : l.IsChain r) {x y : V} (hx : x ∈ l)
    (hy : y ∈ l) : Relation.EqvGen (fun u v => r u v ∧ u ∈ l ∧ v ∈ l) x y := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons z l ih =>
    have hmono : ∀ u v, (r u v ∧ u ∈ l ∧ v ∈ l) → r u v ∧ u ∈ z :: l ∧ v ∈ z :: l :=
      fun u v ⟨h, hu, hv⟩ => ⟨h, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
    have ih' : ∀ {x y}, x ∈ l → y ∈ l →
        Relation.EqvGen (fun u v => r u v ∧ u ∈ z :: l ∧ v ∈ z :: l) x y :=
      fun hx hy => Relation.EqvGen.mono hmono _ _ (ih hl.tail hx hy)
    have hz : ∀ y ∈ l, Relation.EqvGen (fun u v => r u v ∧ u ∈ z :: l ∧ v ∈ z :: l) z y := by
      intro y hy
      cases l with
      | nil => simp at hy
      | cons z' l' =>
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
          ⟨(List.isChain_cons_cons.1 hl).1, List.mem_cons_self, List.mem_cons_of_mem _
            List.mem_cons_self⟩) (ih' List.mem_cons_self hy)
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact Relation.EqvGen.refl _
    · exact hz _ hy'
    · exact Relation.EqvGen.symm _ _ (hz _ hx')
    · exact ih' hx' hy'

/-- **The last element of a chain in a set `Q`**: if the chain from `y` to `b` meets `Q`, its
part `T` after the last element `z` in `Q` joins `b` to `z` and meets `Q` only in `z`. -/
theorem exists_last_mem_of_isChain {Q : Set V} {y b : V} {l : List V}
    (hl : (y :: l).IsChain r) (hb : b ∈ (y :: l).getLast?) (hQ : ∃ x ∈ y :: l, x ∈ Q) :
    ∃ z ∈ Q, ∃ T : Set V, T ⊆ {x | x ∈ y :: l} ∧ b ∈ T ∧ z ∈ T ∧ (∀ x ∈ T, x ∈ Q → x = z) ∧
      Relation.EqvGen (fun u v => r u v ∧ u ∈ T ∧ v ∈ T) b z := by
  induction l generalizing y with
  | nil =>
    obtain ⟨x, hx, hxQ⟩ := hQ
    have hxy : x = y := List.mem_singleton.1 hx
    have hyb : y = b := by simpa using hb
    subst hxy hyb
    exact ⟨x, hxQ, {z | z ∈ [x]}, subset_rfl, by simp, by simp, fun z hz _ => by simpa using hz,
      Relation.EqvGen.refl _⟩
  | cons y' l ih =>
    by_cases h : ∃ x ∈ y' :: l, x ∈ Q
    · obtain ⟨z, hzQ, T, hT, hbT, hzT, hTQ, hbz⟩ :=
        ih (List.isChain_cons_cons.1 hl).2 (by rwa [List.getLast?_cons_cons] at hb) h
      exact ⟨z, hzQ, T, hT.trans fun x hx => List.mem_cons_of_mem _ hx, hbT, hzT, hTQ, hbz⟩
    · simp only [not_exists, not_and] at h
      obtain ⟨x, hx, hxQ⟩ := hQ
      have hyQ : y ∈ Q := by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [hxQ, absurd hxQ (h x hx)]
      have hbl : b ∈ y :: y' :: l := List.mem_of_getLast? hb
      refine ⟨y, hyQ, {x | x ∈ y :: y' :: l}, subset_rfl, hbl, List.mem_cons_self,
        fun x hx hxQ => ?_, eqvGen_of_mem_of_isChain hl hbl List.mem_cons_self⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [rfl, absurd hxQ (h x hx)]

/-- Steps of a chain inside a larger set are steps inside the larger set. -/
private theorem eqvGen_mono_set {A B : Set V} (h : A ⊆ B) {x y : V}
    (hxy : Relation.EqvGen (fun u v => r u v ∧ u ∈ A ∧ v ∈ A) x y) :
    Relation.EqvGen (fun u v => r u v ∧ u ∈ B ∧ v ∈ B) x y :=
  hxy.mono fun _ _ huv => ⟨huv.1, h huv.2.1, h huv.2.2⟩

/-- **The first and the last element of a chain in a set `Q`**: if a repetition-free chain from
`a` to `b` contains two distinct elements of `Q`, its part `T₀` up to the first element `z₀` in `Q`
and its part `T₁` after the last element `z₁` in `Q` are disjoint, join `a` to `z₀` and `b` to `z₁`,
and meet `Q` only in `z₀` and `z₁`. -/
theorem exists_first_last_of_isChain {Q : Set V} {a b u w : V} {l : List V}
    (hn : (a :: l).Nodup) (hl : (a :: l).IsChain r) (hb : b ∈ (a :: l).getLast?) (huw : u ≠ w)
    (hu : u ∈ a :: l) (hw : w ∈ a :: l) (huQ : u ∈ Q) (hwQ : w ∈ Q) :
    ∃ z₀ ∈ Q, ∃ z₁ ∈ Q, ∃ T₀ T₁ : Set V, T₀ ⊆ {x | x ∈ a :: l} ∧ T₁ ⊆ {x | x ∈ a :: l} ∧
      Disjoint T₀ T₁ ∧ a ∈ T₀ ∧ z₀ ∈ T₀ ∧ b ∈ T₁ ∧ z₁ ∈ T₁ ∧
      (∀ x ∈ T₀, x ∈ Q → x = z₀) ∧ (∀ x ∈ T₁, x ∈ Q → x = z₁) ∧
      Relation.EqvGen (fun u v => r u v ∧ u ∈ T₀ ∧ v ∈ T₀) a z₀ ∧
      Relation.EqvGen (fun u v => r u v ∧ u ∈ T₁ ∧ v ∈ T₁) b z₁ := by
  induction l generalizing a with
  | nil =>
    rw [List.mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) huw
  | cons a' l' ih =>
    by_cases haQ : a ∈ Q
    · -- the first element lies in `Q`: take `z₀ = a` and a last-element part of the tail
      have hl' : (a' :: l').IsChain r := (List.isChain_cons_cons.1 hl).2
      have hb' : b ∈ (a' :: l').getLast? := by
        rw [List.getLast?_cons_cons] at hb
        exact hb
      have hne : ∀ x ∈ a :: a' :: l', x ≠ a → x ∈ a' :: l' := fun x hx hxa =>
        (List.mem_cons.1 hx).resolve_left hxa
      have hT : ∃ x ∈ a' :: l', x ∈ Q := by
        by_cases hua : u = a
        · exact ⟨w, hne w hw (fun h => huw (hua.trans h.symm)), hwQ⟩
        · exact ⟨u, hne u hu hua, huQ⟩
      obtain ⟨z₁, hz₁, T, hTsub, hbT, hz₁T, hTQ, hbz⟩ :=
        exists_last_mem_of_isChain hl' hb' hT
      have haT : a ∉ T := fun h => (List.nodup_cons.1 hn).1 (show a ∈ a' :: l' from hTsub h)
      have hT' : ∀ x ∈ T, x ∈ a :: a' :: l' := fun x hx =>
        List.mem_cons_of_mem _ (show x ∈ a' :: l' from hTsub hx)
      refine ⟨a, haQ, z₁, hz₁, {a}, T, Set.singleton_subset_iff.2 List.mem_cons_self, hT',
        Set.disjoint_singleton_left.2 haT, Set.mem_singleton a, Set.mem_singleton a, hbT, hz₁T,
        fun x hx _ => Set.mem_singleton_iff.1 hx, hTQ, Relation.EqvGen.refl _, hbz⟩
    · -- the first element is outside `Q`: both `u` and `w` lie in the tail
      have hu' : u ∈ a' :: l' :=
        (List.mem_cons.1 hu).resolve_left (fun h => haQ (by rw [← h]; exact huQ))
      have hw' : w ∈ a' :: l' :=
        (List.mem_cons.1 hw).resolve_left (fun h => haQ (by rw [← h]; exact hwQ))
      have hn' : (a' :: l').Nodup := (List.nodup_cons.1 hn).2
      have hl' : (a' :: l').IsChain r := (List.isChain_cons_cons.1 hl).2
      have hb' : b ∈ (a' :: l').getLast? := by
        rw [List.getLast?_cons_cons] at hb
        exact hb
      obtain ⟨z₀, hz₀, z₁, hz₁, T₀, T₁, hT₀, hT₁, hdisj, ha'T₀, hz₀T₀, hbT₁, hz₁T₁, hT₀Q, hT₁Q,
        hac, hbd⟩ := ih hn' hl' hb' hu' hw'
      have haT₁ : a ∉ T₁ := fun h => (List.nodup_cons.1 hn).1 (show a ∈ a' :: l' from hT₁ h)
      have hsub : ∀ x ∈ T₀, x ∈ a :: a' :: l' := fun x hx =>
        List.mem_cons_of_mem _ (show x ∈ a' :: l' from hT₀ hx)
      have hT₁' : ∀ x ∈ T₁, x ∈ a :: a' :: l' := fun x hx =>
        List.mem_cons_of_mem _ (show x ∈ a' :: l' from hT₁ hx)
      refine ⟨z₀, hz₀, z₁, hz₁, insert a T₀, T₁, ?_, hT₁', Set.disjoint_insert_left.2 ⟨haT₁, hdisj⟩,
        Set.mem_insert _ _, Set.mem_insert_of_mem _ hz₀T₀, hbT₁, hz₁T₁, ?_, hT₁Q, ?_, hbd⟩
      · exact Set.insert_subset_iff.2 ⟨List.mem_cons_self, hsub⟩
      · intro x hx hxQ
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact absurd hxQ haQ
        · exact hT₀Q x hx hxQ
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨(List.isChain_cons_cons.1 hl).1,
          Set.mem_insert _ _, Set.mem_insert_of_mem _ ha'T₀⟩)
          (eqvGen_mono_set (Set.subset_insert _ _) hac)

/-- A chain of steps of `r` inside `S` stays inside `S`. -/
private theorem mem_iff_of_eqvGen {S : Set V} {x y : V}
    (h : Relation.EqvGen (fun u v => r u v ∧ u ∈ S ∧ v ∈ S) x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | rel u v huv => exact iff_of_true huv.2.1 huv.2.2
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Splitting a chain at two elements**: two distinct elements `x`, `y` of a repetition-free
chain from `c` to `d` lie in disjoint parts `S ∋ x` and `T ∋ y` of the chain, one joined to `c`
and the other to `d`. -/
theorem exists_split_of_isChain {c d x y : V} {m : List V} (hn : (c :: m).Nodup)
    (hm : (c :: m).IsChain r) (hd : d ∈ (c :: m).getLast?) (hxy : x ≠ y) (hx : x ∈ c :: m)
    (hy : y ∈ c :: m) :
    ∃ S T : Set V, S ⊆ {z | z ∈ c :: m} ∧ T ⊆ {z | z ∈ c :: m} ∧ Disjoint S T ∧ x ∈ S ∧ y ∈ T ∧
      (Relation.EqvGen (fun u v => r u v ∧ u ∈ S ∧ v ∈ S) x c ∧
          Relation.EqvGen (fun u v => r u v ∧ u ∈ T ∧ v ∈ T) y d ∨
        Relation.EqvGen (fun u v => r u v ∧ u ∈ S ∧ v ∈ S) x d ∧
          Relation.EqvGen (fun u v => r u v ∧ u ∈ T ∧ v ∈ T) y c) := by
  induction m generalizing c with
  | nil =>
    simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | cons c' m ih =>
    obtain ⟨hcm, hn'⟩ := List.nodup_cons.1 hn
    have hm' := List.isChain_cons_cons.1 hm
    have hd' : d ∈ (c' :: m).getLast? := by rwa [List.getLast?_cons_cons] at hd
    have hdm : d ∈ c' :: m := List.mem_of_getLast? hd'
    have hsub : ∀ {S : Set V}, S ⊆ {z | z ∈ c' :: m} → S ⊆ {z | z ∈ c :: c' :: m} :=
      fun hS _ hz => List.mem_cons_of_mem _ (hS hz)
    by_cases hcx : c = x
    · subst hcx
      have hy' : y ∈ c' :: m := (List.mem_cons.1 hy).resolve_left (Ne.symm hxy)
      exact ⟨{c}, {z | z ∈ c' :: m}, by simp, hsub subset_rfl,
        Set.disjoint_singleton_left.2 hcm, rfl, hy',
        .inl ⟨Relation.EqvGen.refl _, eqvGen_of_mem_of_isChain hm'.2 hy' hdm⟩⟩
    by_cases hcy : c = y
    · subst hcy
      have hx' : x ∈ c' :: m := (List.mem_cons.1 hx).resolve_left (Ne.symm hcx)
      exact ⟨{z | z ∈ c' :: m}, {c}, hsub subset_rfl, by simp,
        Set.disjoint_singleton_right.2 hcm, hx', rfl,
        .inr ⟨eqvGen_of_mem_of_isChain hm'.2 hx' hdm, Relation.EqvGen.refl _⟩⟩
    have hx' : x ∈ c' :: m := (List.mem_cons.1 hx).resolve_left (Ne.symm hcx)
    have hy' : y ∈ c' :: m := (List.mem_cons.1 hy).resolve_left (Ne.symm hcy)
    obtain ⟨S, T, hS, hT, hST, hxS, hyT, h⟩ := ih hn' hm'.2 hd' hx' hy'
    have hcS : c ∉ S := fun h => hcm (hS h)
    have hcT : c ∉ T := fun h => hcm (hT h)
    have hins : ∀ {U : Set V}, U ⊆ {z | z ∈ c' :: m} → insert c U ⊆ {z | z ∈ c :: c' :: m} := by
      rintro U hU z (rfl | hz)
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hU hz)]
    have hext : ∀ {U : Set V} {u : V}, u ∈ U →
        Relation.EqvGen (fun s t => r s t ∧ s ∈ U ∧ t ∈ U) u c' →
        Relation.EqvGen (fun s t => r s t ∧ s ∈ insert c U ∧ t ∈ insert c U) u c := by
      intro U u hu huc
      have hc'U : c' ∈ U := (mem_iff_of_eqvGen huc).1 hu
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono (fun s t ⟨h, hs, ht⟩ =>
        ⟨h, Set.mem_insert_of_mem _ hs, Set.mem_insert_of_mem _ ht⟩) _ _ huc)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
          ⟨hm'.1, Set.mem_insert _ _, Set.mem_insert_of_mem _ hc'U⟩))
    rcases h with ⟨hxc, hyd⟩ | ⟨hxd, hyc⟩
    · exact ⟨insert c S, T, hins hS, hsub hT, Set.disjoint_insert_left.2 ⟨hcT, hST⟩,
        Set.mem_insert_of_mem _ hxS, hyT, .inl ⟨hext hxS hxc, hyd⟩⟩
    · exact ⟨S, insert c T, hsub hS, hins hT, Set.disjoint_insert_right.2 ⟨hcS, hST⟩, hxS,
        Set.mem_insert_of_mem _ hyT, .inr ⟨hxd, hext hyT hyc⟩⟩

/-- **Two chains through two common elements**: let `P` be a repetition-free chain of `r` from `a`
to `b` and `Q` one from `c` to `d`, and let `u ≠ w` lie on both. Then there are disjoint sets
`S ∋ a` and `T ∋ b` such that, by steps of `r` inside `S` and inside `T`, `a` is joined to `c` and
`b` to `d`, or `a` to `d` and `b` to `c`. -/
theorem exists_disjoint_eqvGen_of_isChain {a b c d u w : V} {l m : List V}
    (hPn : (a :: l).Nodup) (hP : (a :: l).IsChain r) (hb : b ∈ (a :: l).getLast?)
    (hQn : (c :: m).Nodup) (hQ : (c :: m).IsChain r) (hd : d ∈ (c :: m).getLast?) (huw : u ≠ w)
    (huP : u ∈ a :: l) (hwP : w ∈ a :: l) (huQ : u ∈ c :: m) (hwQ : w ∈ c :: m) :
    ∃ S T : Set V, Disjoint S T ∧ a ∈ S ∧ b ∈ T ∧
      (Relation.EqvGen (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) a c ∧
          Relation.EqvGen (fun x y => r x y ∧ x ∈ T ∧ y ∈ T) b d ∨
        Relation.EqvGen (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) a d ∧
          Relation.EqvGen (fun x y => r x y ∧ x ∈ T ∧ y ∈ T) b c) := by
  obtain ⟨z₀, hz₀, z₁, hz₁, T₀, T₁, hT₀, hT₁, hdisj, haT₀, hz₀T₀, hbT₁, hz₁T₁, hT₀Q, hT₁Q,
    hac, hbd⟩ := exists_first_last_of_isChain (Q := {x | x ∈ c :: m}) hPn hP hb huw huP hwP huQ hwQ
  have hne : z₀ ≠ z₁ := by
    rintro rfl
    exact Set.disjoint_left.1 hdisj hz₀T₀ hz₁T₁
  obtain ⟨S', T', hS'Q, hT'Q, hS'T', hz₀S', hz₁T', hsplit⟩ :=
    exists_split_of_isChain hQn hQ hd hne hz₀ hz₁
  have hdisj' : Disjoint (T₀ ∪ S') (T₁ ∪ T') := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hdisj, ?_⟩, ?_, hS'T'⟩
    · rw [Set.disjoint_left]
      intro x hxT₀ hxT'
      have hx := hT₀Q x hxT₀ (hT'Q hxT')
      rw [hx] at hxT'
      exact Set.disjoint_left.1 hS'T' hz₀S' hxT'
    · rw [Set.disjoint_left]
      intro x hxS' hxT₁
      have hx := hT₁Q x hxT₁ (hS'Q hxS')
      rw [hx] at hxS'
      exact Set.disjoint_left.1 hS'T' hxS' hz₁T'
  refine ⟨T₀ ∪ S', T₁ ∪ T', hdisj', Set.mem_union_left _ haT₀, Set.mem_union_left _ hbT₁, ?_⟩
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Relation.EqvGen.trans _ _ _ (eqvGen_mono_set Set.subset_union_left hac)
        (eqvGen_mono_set Set.subset_union_right h1),
      Relation.EqvGen.trans _ _ _ (eqvGen_mono_set Set.subset_union_left hbd)
        (eqvGen_mono_set Set.subset_union_right h2)⟩
  · exact Or.inr ⟨Relation.EqvGen.trans _ _ _ (eqvGen_mono_set Set.subset_union_left hac)
        (eqvGen_mono_set Set.subset_union_right h1),
      Relation.EqvGen.trans _ _ _ (eqvGen_mono_set Set.subset_union_left hbd)
        (eqvGen_mono_set Set.subset_union_right h2)⟩

end Chains

end Percolation
