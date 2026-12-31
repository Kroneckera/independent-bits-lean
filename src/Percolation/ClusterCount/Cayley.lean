/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Convexity
public import Percolation.Network.Relabel

/-!
# Comparison of two steps of a Cayley network

Outline: `GUIDE.md` §12.8.

Let `s : ι → Γ` be a finite family of steps in an additive group, and open the bonds
`{g, g + s j}` of the Cayley network independently with probability `p j`. Replace the step `s i` by
another step `y` along the path on which the rate of the bonds in the direction `s i` decreases
linearly to zero and the rate of the bonds in the direction `y` increases from zero by the same
amount. The mean number of clusters is convex along this path. If it has equal values at the two
ends, its derivative at the start is not positive, and this derivative compares the connection
probabilities of `s i` and `y`.

* `Network.cayleyOn x s`: the part of the Cayley network inside the image of an injective map
  `x : V → Γ`. A box is the case of the inclusion of a finite set.
* `Network.meanSeparated x s p z`: the mean number of the pairs `(v, w)` with `x w = x v + z` that
  are not joined.
* `Network.log_mul_meanSeparated_sub_add_le`: the comparison inside a finite part of an arbitrary
  group, with the difference of the mean numbers of clusters on the right.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

/-! ### Relabelled networks and hyperedges of bias zero -/

section General

variable {V V' E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- A relabelling of the vertices and of the hyperedges that respects membership preserves the mean
number of clusters. -/
theorem meanClusters_relabel {G : Network V E} {G' : Network V' E'} (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (p : E' → ℝ) :
    G'.meanClusters p = G.meanClusters (p ∘ g) := by
  refine Eq.trans (bernExp_congr p fun ω => ?_)
    (bernExp_comp_equiv g p fun ω => (G.numClusters ω : ℝ))
  exact congrArg Nat.cast (numClusters_congr f fun x y => (conn_relabel f g h ω x y).symm).symm

/-- A relabelling of the vertices and of the hyperedges that respects membership preserves the
connection probabilities. -/
theorem bernProb_conn_relabel {G : Network V E} {G' : Network V' E'} (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (p : E' → ℝ) (x y : V) :
    bernProb p {ω | G'.conn ω (f x) (f y)} = bernProb (p ∘ g) {ω | G.conn ω x y} := by
  simp only [conn_relabel f g h]
  exact bernProb_comp_equiv g p {ω | G.conn ω x y}

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Closed hyperedges may be dropped: if all hyperedges outside the range of `k` are closed, the
clusters are those of the hyperedges `k e`. -/
theorem conn_eq_of_forall_notMem_range {G : Network V E} {G' : Network V E'} (k : E' → E)
    (hk : ∀ e, G'.members e = G.members (k e)) {ω : E → Bool}
    (hω : ∀ e, e ∉ Set.range k → ω e = false) : G.conn ω = G'.conn (ω ∘ k) :=
  conn_congr fun x y => by
    refine ⟨fun ⟨e, he, hx, hy⟩ => ?_, fun ⟨e, he, hx, hy⟩ => ⟨k e, he, hk e ▸ hx, hk e ▸ hy⟩⟩
    obtain ⟨e, rfl⟩ : e ∈ Set.range k := by_contra fun h => by simp [hω e h] at he
    exact ⟨e, he, hk e ▸ hx, hk e ▸ hy⟩

/-- **Hyperedges of bias zero may be dropped**: a function of the clusters has the same mean in the
network of the remaining hyperedges. -/
theorem bernExp_conn_of_forall_eq_zero {G : Network V E} {G' : Network V E'} (k : E' ↪ E)
    (hk : ∀ e, G'.members e = G.members (k e)) {p : E → ℝ}
    (hp : ∀ e, e ∉ Set.range k → p e = 0) (H : Setoid V → ℝ) :
    bernExp p (fun ω => H (G.conn ω)) = bernExp (p ∘ k) fun ω => H (G'.conn ω) :=
  bernExp_of_forall_eq_zero k hp fun _ hω =>
    congrArg H (conn_eq_of_forall_notMem_range k hk hω)

end General

/-! ### A finite part of a Cayley network -/

variable {V Γ ι : Type*} [Fintype V] [DecidableEq Γ] [AddGroup Γ]

/-- The part of the Cayley network of the steps `s` inside the image of an injective map
`x : V → Γ`: the bond `(v, j)` joins `v` to the vertex at `x v + s j`, if there is one, and is a
loop at `v` otherwise. -/
def cayleyOn (x : V ↪ Γ) (s : ι → Γ) : Network V (V × ι) where
  members e := {u | x u ∈ (cayley s).members (x e.1, e.2)}

/-- The members of the bond `(v, j)` are `v` and the vertex at `x v + s j`. -/
@[simp]
theorem mem_members_cayleyOn {x : V ↪ Γ} {s : ι → Γ} {e : V × ι} {u : V} :
    u ∈ (cayleyOn x s).members e ↔ u = e.1 ∨ x u = x e.1 + s e.2 := by
  rw [cayleyOn, mem_filter_univ, members_cayley, mem_insert, mem_singleton, x.injective.eq_iff]

/-- For the identity of a finite group, `cayleyOn` is the Cayley network. -/
@[simp]
theorem cayleyOn_refl [Fintype Γ] (s : ι → Γ) : cayleyOn (.refl Γ) s = cayley s := by
  ext e u
  simp

/-- A part of a Cayley network is a bond network. -/
theorem isBond_cayleyOn (x : V ↪ Γ) (s : ι → Γ) : (cayleyOn x s).IsBond := fun e =>
  (card_le_card_of_injOn x (fun _ hu => (mem_filter.1 hu).2) x.injective.injOn).trans
    (isBond_cayley s (x e.1, e.2))

/-- The bond `(v, j)` has two members when `s j ≠ 0` and there is a vertex at `x v + s j`. -/
theorem card_members_cayleyOn_eq_two_iff {x : V ↪ Γ} {s : ι → Γ} {v : V} {j : ι} (hs : s j ≠ 0) :
    #((cayleyOn x s).members (v, j)) = 2 ↔ ∃ w, x w = x v + s j := by
  classical
  have hv : v ∈ (cayleyOn x s).members (v, j) := by simp
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨w, hw, hwv⟩ := exists_mem_ne (h ▸ one_lt_two) v
    exact ⟨w, (mem_members_cayleyOn.1 hw).resolve_left hwv⟩
  · have hne : v ≠ w := fun h => hs (by simpa [h] using hw)
    rw [(isBond_cayleyOn x s).members_eq_pair hv (mem_members_cayleyOn.2 (.inr hw)) hne,
      card_pair hne]

/-- The bond `(v, j)` is linked when `v` is joined to the vertex at `x v + s j`, if there is
one. -/
theorem linked_cayleyOn_iff {x : V ↪ Γ} {s : ι → Γ} {ω : V × ι → Bool} {v : V} {j : ι} :
    (cayleyOn x s).Linked ω (v, j) ↔ ∀ w, x w = x v + s j → (cayleyOn x s).conn ω v w := by
  set r := (cayleyOn x s).conn ω
  refine ⟨fun h w hw => h v (by simp) w (by simp [hw]), fun h a ha b hb => ?_⟩
  have key : ∀ u ∈ (cayleyOn x s).members (v, j), r v u := fun u hu =>
    (mem_members_cayleyOn.1 hu).elim (fun hu => hu ▸ r.refl' v) (h u)
  exact r.trans' (r.symm' (key a ha)) (key b hb)

variable [Fintype ι] [DecidableEq V]

/-- If the bonds of the step `s j` have the rate `ρ j`, the sum of the rates at a vertex is at most
`2 ∑ j, ρ j`. -/
theorem vertexRate_cayleyOn_le (x : V ↪ Γ) (s : ι → Γ) {ρ : ι → ℝ} (hρ : 0 ≤ ρ) (u : V) :
    (cayleyOn x s).vertexRate (fun e => ρ e.2) u ≤ 2 * ∑ j, ρ j := by
  rw [vertexRate, sum_filter, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 : #{v | u ∈ (cayleyOn x s).members (v, j)} ≤ 2 := by
    calc #{v | u ∈ (cayleyOn x s).members (v, j)}
        ≤ #({x u, x u - s j} : Finset Γ) := by
          refine card_le_card_of_injOn x (fun v hv => ?_) x.injective.injOn
          rcases mem_members_cayleyOn.1 (mem_filter.1 hv).2 with h | h
          · simp [show u = v from h]
          · simp [show x u = x v + s j from h]
      _ ≤ 2 := card_le_two
  rw [← sum_filter]
  change ∑ v with u ∈ (cayleyOn x s).members (v, j), ρ j ≤ 2 * ρ j
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (hρ j)

variable [DecidableEq ι]

/-- The mean number of the pairs `(v, w)` of vertices with the displacement `x w = x v + z` that
are not joined, when the bonds of the step `s j` are open with probability `p j`. -/
noncomputable def meanSeparated (x : V ↪ Γ) (s : ι → Γ) (p : ι → ℝ) (z : Γ) : ℝ :=
  ∑ v, ∑ w with x w = x v + z, bernProb (fun e => p e.2) {ω | ¬(cayleyOn x s).conn ω v w}

/-- Unfolding of `Network.meanSeparated`. -/
theorem meanSeparated_def (x : V ↪ Γ) (s : ι → Γ) (p : ι → ℝ) (z : Γ) : meanSeparated x s p z =
    ∑ v, ∑ w with x w = x v + z, bernProb (fun e => p e.2) {ω | ¬(cayleyOn x s).conn ω v w} :=
  rfl

/-- The probability that a bond of an interpolated network is linked, in terms of the pair at the
displacement of the bond. -/
private theorem one_sub_bernProb_linked {κ : Type*} [Fintype κ] [DecidableEq κ] (x : V ↪ Γ)
    (σ : κ → Γ) (q : V × κ → ℝ) (v : V) (j : κ) :
    bernProb q {ω | (cayleyOn x σ).Linked ω (v, j)} - 1 =
      -∑ w with x w = x v + σ j, bernProb q {ω | ¬(cayleyOn x σ).conn ω v w} := by
  simp only [linked_cayleyOn_iff]
  by_cases h : ∃ w, x w = x v + σ j
  · obtain ⟨w, hw⟩ := h
    have hu : ∀ u, x u = x v + σ j ↔ u = w := fun u => by rw [← hw, x.injective.eq_iff]
    have hc := bernProb_compl q {ω | (cayleyOn x σ).conn ω v w}
    simp only [Set.compl_ofPred] at hc
    simp only [hu, forall_eq, filter_eq', mem_univ, ite_true, sum_singleton, hc]
    ring
  · push Not at h
    simp [h, bernProb_univ]

/-! ### Interpolation between two steps -/

section Interpolation

variable (x : V ↪ Γ) {s : ι → Γ} {i : ι} {y : Γ} {ρ : ι → ℝ}

/-- The rates at the start of the interpolation: the bonds of the additional step are closed. -/
private noncomputable def rateStart (ρ : ι → ℝ) (e : V × Option ι) : ℝ :=
  e.2.elim 0 ρ

/-- The rates at the end of the interpolation: the bonds of the additional step have received the
rate of the bonds of `s i`. -/
private noncomputable def rateEnd (ρ : ι → ℝ) (i : ι) (e : V × Option ι) : ℝ :=
  e.2.elim (ρ i) (Function.update ρ i 0)

omit [DecidableEq Γ] [AddGroup Γ] [Fintype ι] [DecidableEq V] [Fintype V] in
/-- At the start of the interpolation, functions of the clusters have the means of the network with
the steps `s`. -/
private theorem bernExp_rateStart [Fintype V] [DecidableEq V] [DecidableEq Γ] [AddGroup Γ]
    [Fintype ι] (x : V ↪ Γ) (s : ι → Γ) (y : Γ) (ρ : ι → ℝ)
    (H : Setoid V → ℝ) :
    bernExp (rateBias (rateStart ρ)) (fun ω => H ((cayleyOn x fun o => o.elim y s).conn ω)) =
      bernExp (fun e : V × ι => rateBias ρ e.2) fun ω => H ((cayleyOn x s).conn ω) := by
  refine bernExp_conn_of_forall_eq_zero ((Function.Embedding.refl V).prodMap .some)
    (fun e => by ext u; simp) (fun ⟨v, o⟩ ho => ?_) H
  cases o with
  | none => exact rateBias_eq_zero rfl
  | some j => exact absurd ⟨(v, j), rfl⟩ ho

omit [DecidableEq Γ] [AddGroup Γ] [Fintype ι] [DecidableEq V] [Fintype V] in
/-- At the end of the interpolation, functions of the clusters have the means of the network in
which the step `s i` is replaced by `y`. -/
private theorem bernExp_rateEnd [Fintype V] [DecidableEq V] [DecidableEq Γ] [AddGroup Γ]
    [Fintype ι] (x : V ↪ Γ) (s : ι → Γ) (i : ι) (y : Γ) (ρ : ι → ℝ)
    (H : Setoid V → ℝ) :
    bernExp (rateBias (rateEnd ρ i)) (fun ω => H ((cayleyOn x fun o => o.elim y s).conn ω)) =
      bernExp (fun e : V × ι => rateBias ρ e.2)
        fun ω => H ((cayleyOn x (Function.update s i y)).conn ω) := by
  have hswap : ∀ j, Equiv.swap none (some i) (some j) =
      if j = i then none else some j := fun j => by
    split_ifs with h
    · rw [h, Equiv.swap_apply_right]
    · exact Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none j) (by simpa using h)
  let k : V × ι ↪ V × Option ι := (Function.Embedding.refl V).prodMap
    (Function.Embedding.some.trans (Equiv.swap none (some i)).toEmbedding)
  have hk : ∀ v j, k (v, j) = (v, if j = i then none else some j) := fun v j =>
    Prod.ext rfl (hswap j)
  have h := bernExp_conn_of_forall_eq_zero (G := cayleyOn x fun o : Option ι => o.elim y s)
    (G' := cayleyOn x (Function.update s i y)) k (p := rateBias (rateEnd ρ i))
    (fun ⟨v, j⟩ => by
      ext u
      rw [hk]
      by_cases hj : j = i <;> simp [hj]) (fun ⟨v, o⟩ ho => ?_) H
  · rw [h]
    refine congrArg (bernExp · _) (funext fun ⟨v, j⟩ => ?_)
    rw [Function.comp_apply, hk, rateBias_apply, rateBias_apply]
    by_cases hj : j = i <;> simp [rateEnd, hj]
  · cases o with
    | none => exact absurd ⟨(v, i), by simp [hk]⟩ ho
    | some j =>
      by_cases hj : j = i
      · exact rateBias_eq_zero (by simp [rateEnd, hj])
      · exact absurd ⟨(v, j), by simp [hk, hj]⟩ ho

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
/-- Two bonds with the same two members, one of the step `s i` and one of the step `y ≠ ± s i`, do
not exist. -/
private theorem members_ne_of_ne (h₁ : y ≠ s i) (h₂ : y ≠ -s i) {v w : V}
    (hc : #((cayleyOn x fun o : Option ι => o.elim y s).members (v, some i)) = 2) :
    (cayleyOn x fun o : Option ι => o.elim y s).members (v, some i) ≠
      (cayleyOn x fun o : Option ι => o.elim y s).members (w, none) := fun h => by
  obtain ⟨v', hv', hne⟩ := exists_mem_ne (hc ▸ one_lt_two) v
  have hvv : x v' = x v + s i := (mem_members_cayleyOn.1 hv').resolve_left hne
  have hv : v ∈ (cayleyOn x fun o : Option ι => o.elim y s).members (v, some i) := by simp
  rw [h, mem_members_cayleyOn] at hv hv'
  simp only [Option.elim_none] at hv hv'
  rcases hv with rfl | hv
  · rcases hv' with h' | h'
    · exact hne h'
    · exact h₁ (add_left_cancel (h'.symm.trans hvv))
  · rcases hv' with rfl | h'
    · refine h₂ (eq_neg_of_add_eq_zero_left (add_left_cancel (a := x v') ?_))
      rw [← add_assoc, ← hv, ← hvv, add_zero]
    · exact hne (x.injective (h'.trans hv.symm))

omit [DecidableEq Γ] [AddGroup Γ] [DecidableEq V] [DecidableEq ι] in
/-- A sum over the bonds of the interpolated network in which only the bonds of `y` and of `s i`
contribute. -/
private theorem sum_eq_sum_none_add_sum_some {X : V × Option ι → ℝ}
    (hX : ∀ v, ∀ j ≠ i, X (v, some j) = 0) :
    ∑ e, X e = ∑ v, X (v, none) + ∑ v, X (v, some i) := by
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_option, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => hX v j hj]

omit [Fintype V] [DecidableEq Γ] [AddGroup Γ] [DecidableEq V] [Fintype ι] in
/-- The change of the rate of a bond of `s j` for `j ≠ i`. -/
private theorem rateEnd_some_of_ne (v : V) {j : ι} (hj : j ≠ i) :
    rateEnd ρ i (v, some j) = rateStart ρ (v, some j) :=
  Function.update_of_ne hj 0 ρ

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
/-- The number of the bonds of the step `σ j ≠ 0` with two members. -/
private theorem sum_ite_card_members_eq_two {κ : Type*} (σ : κ → Γ) {j : κ} (hj : σ j ≠ 0) (c : ℝ) :
    ∑ v, (if #((cayleyOn x σ).members (v, j)) = 2 then c else 0) =
      #{v | ∃ w, x w = x v + σ j} * c := by
  simp only [card_members_cayleyOn_eq_two_iff hj]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

omit [DecidableEq Γ] [AddGroup Γ] [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The rate of a bond of the step `y` grows by `ρ i`. -/
private theorem rateEnd_sub_rateStart_none (v : V) :
    rateEnd ρ i (v, none) - rateStart ρ (v, none) = ρ i :=
  sub_zero _

omit [DecidableEq Γ] [AddGroup Γ] [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The rate of a bond of the step `s i` falls by `ρ i`. -/
private theorem rateEnd_sub_rateStart_some (v : V) :
    rateEnd ρ i (v, some i) - rateStart ρ (v, some i) = -ρ i := by
  simp [rateEnd, rateStart]

omit [DecidableEq Γ] [AddGroup Γ] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- The rates at the start of the interpolation are nonnegative. -/
private theorem rateStart_nonneg (hρ : 0 ≤ ρ) : 0 ≤ (rateStart ρ : V × Option ι → ℝ) := by
  rintro ⟨v, _ | j⟩
  exacts [le_rfl, hρ j]

omit [DecidableEq Γ] [AddGroup Γ] [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The rates at the end of the interpolation are nonnegative. -/
private theorem rateEnd_nonneg (hρ : 0 ≤ ρ) (i : ι) :
    0 ≤ (rateEnd ρ i : V × Option ι → ℝ) := by
  have h : 0 ≤ Function.update ρ i 0 := le_update_iff.2 ⟨le_rfl, fun j _ => hρ j⟩
  rintro ⟨v, _ | j⟩
  exacts [hρ i, h j]

/-- Along the interpolation the sum of the rates at every vertex is at most `2 ∑ j, ρ j`. -/
private theorem vertexRate_rateStart_rateEnd_le (σ : Option ι → Γ) (hρ : 0 ≤ ρ) (i : ι) (v : V) :
    (cayleyOn x σ).vertexRate (rateStart ρ) v ≤ 2 * ∑ j, ρ j ∧
      (cayleyOn x σ).vertexRate (rateEnd ρ i) v ≤ 2 * ∑ j, ρ j := by
  have h0 : ∀ o : Option ι, 0 ≤ o.elim 0 ρ := Option.forall.2 ⟨le_rfl, hρ⟩
  have h1 : ∀ o : Option ι, 0 ≤ o.elim (ρ i) (Function.update ρ i 0) :=
    Option.forall.2 ⟨hρ i, le_update_iff.2 ⟨le_rfl, fun j _ => hρ j⟩⟩
  have hs1 : ∑ o : Option ι, o.elim (ρ i) (Function.update ρ i 0) = ∑ j, ρ j := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [sum_update_of_mem (mem_univ i), zero_add, ← erase_eq, add_sum_erase _ _ (mem_univ i)]
  refine ⟨(vertexRate_cayleyOn_le x σ h0 v).trans_eq ?_,
    (vertexRate_cayleyOn_le x σ h1 v).trans_eq (by rw [hs1])⟩
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, zero_add]

omit [DecidableEq V] [Fintype ι] in
/-- Along the interpolation the rates of two parallel bonds do not change in opposite
directions. -/
private theorem rate_mul_rate_nonneg (h₁ : y ≠ s i) (h₂ : y ≠ -s i) (ρ : ι → ℝ)
    {e f : V × Option ι} (hc : #((cayleyOn x fun o : Option ι => o.elim y s).members e) = 2)
    (hm : (cayleyOn x fun o : Option ι => o.elim y s).members e =
      (cayleyOn x fun o : Option ι => o.elim y s).members f) :
    0 ≤ (rateEnd ρ i e - rateStart ρ e) * (rateEnd ρ i f - rateStart ρ f) := by
  have hz : ∀ (v : V) (j : ι), j ≠ i → rateEnd ρ i (v, some j) - rateStart ρ (v, some j) = 0 :=
    fun v j hj => sub_eq_zero.2 (rateEnd_some_of_ne v hj)
  obtain ⟨v, o⟩ := e
  obtain ⟨w, o'⟩ := f
  rcases o with _ | j <;> rcases o' with _ | j'
  · rw [rateEnd_sub_rateStart_none, rateEnd_sub_rateStart_none]
    exact mul_self_nonneg _
  · rcases eq_or_ne j' i with rfl | hj
    · exact absurd hm.symm (members_ne_of_ne x h₁ h₂ (hm ▸ hc))
    · rw [hz w j' hj, mul_zero]
  · rcases eq_or_ne j i with rfl | hj
    · exact absurd hm (members_ne_of_ne x h₁ h₂ hc)
    · rw [hz v j hj, zero_mul]
  · rcases eq_or_ne j i with rfl | hj
    · rcases eq_or_ne j' j with rfl | hj'
      · rw [rateEnd_sub_rateStart_some, rateEnd_sub_rateStart_some]
        exact mul_self_nonneg _
      · rw [hz w j' hj', mul_zero]
    · rw [hz v j hj, zero_mul]

/-- The first derivative of the mean number of clusters at the start of the interpolation. -/
private theorem sum_rate_mul_linked (y : Γ) (ρ : ι → ℝ) :
    ∑ e, (rateEnd ρ i e - rateStart ρ e) * (bernProb (rateBias (rateStart ρ))
      {ω | (cayleyOn x fun o : Option ι => o.elim y s).Linked ω e} - 1) =
      ρ i * (meanSeparated x s (rateBias ρ) (s i) - meanSeparated x s (rateBias ρ) y) := by
  classical
  have hP : ∀ v w, bernProb (rateBias (rateStart ρ))
      {ω | ¬(cayleyOn x fun o : Option ι => o.elim y s).conn ω v w} =
      bernProb (fun e => rateBias ρ e.2) {ω | ¬(cayleyOn x s).conn ω v w} := fun v w => by
    rw [← bernExp_ite_one, ← bernExp_ite_one]
    exact bernExp_rateStart x s y ρ fun r => if ¬r v w then 1 else 0
  have hL : ∀ o : Option ι, ∑ v, (bernProb (rateBias (rateStart ρ))
      {ω | (cayleyOn x fun o : Option ι => o.elim y s).Linked ω (v, o)} - 1) =
      -meanSeparated x s (rateBias ρ) (o.elim y s) := fun o => by
    simp only [one_sub_bernProb_linked, hP, sum_neg_distrib]
    rfl
  rw [sum_eq_sum_none_add_sum_some (i := i) fun v j hj => by
    rw [rateEnd_some_of_ne v hj, sub_self, zero_mul]]
  simp only [rateEnd_sub_rateStart_none, rateEnd_sub_rateStart_some, ← mul_sum]
  rw [hL none, hL (some i), Option.elim_none, Option.elim_some]
  ring

omit [DecidableEq V] in
/-- The second-order term of the interpolation: with `m` bonds of each of the two steps it is at
least `m ρ (exp ρ - 1)`. -/
private theorem mul_le_sum_exp_rate (hs : s i ≠ 0) (hy : y ≠ 0) (ρ : ι → ℝ) {m : ℝ}
    (hm₁ : m ≤ #{v | ∃ w, x w = x v + s i}) (hm₂ : m ≤ #{v | ∃ w, x w = x v + y}) :
    m * (ρ i * (Real.exp (ρ i) - 1)) ≤
      ∑ e with #((cayleyOn x fun o : Option ι => o.elim y s).members e) = 2,
        (Real.exp (rateEnd ρ i e) - Real.exp (rateStart ρ e) -
          (rateEnd ρ i e - rateStart ρ e) * Real.exp (rateStart ρ e)) := by
  rw [sum_filter, sum_eq_sum_none_add_sum_some (i := i) fun v j hj => by
    rw [rateEnd_some_of_ne v hj, sub_self, sub_self, zero_mul, sub_self, ite_self]]
  have hn : ∀ v : V, Real.exp (rateEnd ρ i (v, none)) - Real.exp (rateStart ρ (v, none)) -
      (rateEnd ρ i (v, none) - rateStart ρ (v, none)) * Real.exp (rateStart ρ (v, none)) =
      Real.exp (ρ i) - 1 - ρ i := fun v => by simp [rateEnd, rateStart]
  have hso : ∀ v : V, Real.exp (rateEnd ρ i (v, some i)) - Real.exp (rateStart ρ (v, some i)) -
      (rateEnd ρ i (v, some i) - rateStart ρ (v, some i)) * Real.exp (rateStart ρ (v, some i)) =
      1 - Real.exp (ρ i) + ρ i * Real.exp (ρ i) := fun v => by simp [rateEnd, rateStart]
  simp only [hn, hso]
  rw [sum_ite_card_members_eq_two x (fun o : Option ι => o.elim y s) (j := none) hy,
    sum_ite_card_members_eq_two x (fun o : Option ι => o.elim y s) (j := some i) hs]
  have hA : 0 ≤ Real.exp (ρ i) - 1 - ρ i := by linarith [Real.add_one_le_exp (ρ i)]
  have hB : 0 ≤ 1 - Real.exp (ρ i) + ρ i * Real.exp (ρ i) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-ρ i)) (Real.exp_pos (ρ i)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  calc m * (ρ i * (Real.exp (ρ i) - 1))
      = m * (Real.exp (ρ i) - 1 - ρ i) + m * (1 - Real.exp (ρ i) + ρ i * Real.exp (ρ i)) := by
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hm₂ hA) (mul_le_mul_of_nonneg_right hm₁ hB)

/-- **Comparison of two steps inside a finite part of a group.** Let every bond of the step `s j` be
open with probability `p j`, and let `y ≠ 0` be different from `± s i`. Let `m` be at most the
number of the pairs of vertices with the displacement `s i`, and at most the number of those with
the displacement `y`. When the step `s i` is replaced by `y`, the mean number of clusters grows by
at least `-log (1 - p i)` times

`E #{separated pairs at s i} - E #{separated pairs at y} + m (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`.
-/
theorem log_mul_meanSeparated_sub_add_le (hs : s i ≠ 0) (hy : y ≠ 0) (h₁ : y ≠ s i)
    (h₂ : y ≠ -s i) {p : ι → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1) {m : ℝ}
    (hm₁ : m ≤ #{v | ∃ w, x w = x v + s i}) (hm₂ : m ≤ #{v | ∃ w, x w = x v + y}) :
    -Real.log (1 - p i) * (meanSeparated x s p (s i) - meanSeparated x s p y +
      m * (p i / (1 - p i) * ∏ j, (1 - p j) ^ 4)) ≤
      (cayleyOn x (Function.update s i y)).meanClusters (fun e => p e.2) -
        (cayleyOn x s).meanClusters fun e => p e.2 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → ℝ, ρ = fun j => -Real.log (1 - p j) := ⟨_, rfl⟩
  obtain rfl : rateBias ρ = p := by rw [hρ, rateBias_neg_log hp₁]
  have hq : ∀ j, 1 - rateBias ρ j = Real.exp (-ρ j) := one_sub_rateBias ρ
  have hρ₀ : 0 ≤ ρ := fun j => by
    have h := hp₀ j
    rwa [rateBias_apply, sub_nonneg, Real.exp_le_one_iff, neg_nonpos] at h
  have hgap : rateBias ρ i / (1 - rateBias ρ i) = Real.exp (ρ i) - 1 := by
    rw [hq, rateBias_apply, sub_div, div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg,
      neg_neg]
  have hprod : ∏ j, (1 - rateBias ρ j) ^ 4 = Real.exp (-(2 * (2 * ∑ j, ρ j))) := by
    simp only [hq, ← Real.exp_natCast_mul, ← Real.exp_sum, mul_neg, sum_neg_distrib, ← mul_sum]
    congr 1
    push_cast
    ring
  have hR := vertexRate_rateStart_rateEnd_le x (fun o : Option ι => o.elim y s) hρ₀ i
  have hG := isBond_cayleyOn x fun o : Option ι => o.elim y s
  have key := hG.sum_mul_linked_add_le_meanClusters_sub (rateStart_nonneg hρ₀)
    (rateEnd_nonneg hρ₀ i) (fun v => (hR v).1) (fun v => (hR v).2)
    fun e f => rate_mul_rate_nonneg x h₁ h₂ ρ
  have hF₀ := bernExp_rateStart x s y ρ fun r => (Nat.card (Quotient r) : ℝ)
  have hF₁ := bernExp_rateEnd x s i y ρ fun r => (Nat.card (Quotient r) : ℝ)
  rw [sum_rate_mul_linked] at key
  refine le_trans ?_ (key.trans_eq (congrArg₂ (· - ·) hF₁ hF₀))
  rw [hprod, hgap, hq, Real.log_exp, neg_neg]
  refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_sum_exp_rate x hs hy ρ hm₁ hm₂) (Real.exp_pos _).le) _)
  ring

end Interpolation

end Percolation.Network
