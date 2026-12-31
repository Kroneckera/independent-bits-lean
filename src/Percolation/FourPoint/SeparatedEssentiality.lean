/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.OuterClusters
public import Percolation.Network.EdgeInduction

/-!
# Separated essentialities

Outline: `GUIDE.md` §9.5. Source: the separated-essentiality covariance lower bound.

Let `S_z` be the event that `a` and `b` are joined, but not after the deletion of `z`, and that `c`
and `d` are not joined (`Network.sourceSet a b c d z`), and `τ_z = P(S_z)`.

* Opening an edge `e` at `c`: `S_c` can only appear when `a ∼ b` appears, `S_d` can only
  disappear, and only when `c ∼ d` appears (`Network.sourceSet_left_update`,
  `Network.sourceSet_right_update_true`, `Network.sourceSet_right_update_false`). Hence
  `Δx Δy + Δτ_c Δτ_d ≥ 0` for the differences between the open and the closed edge, and
  `v - τ_c τ_d` is a mean of the same quantities with `e` closed and open plus a nonnegative term
  (`Network.sourceSet_step`).
* With `e` closed it may be erased; with `e = cw` open it may be contracted into `c`, which can only
  enlarge `S_c` and keeps `S_d` when `w ∉ {a, b, d}`; otherwise `S_d` is empty with `e` open.
* `Network.IsBond.separatedEssentiality`: in bond percolation `τ_c τ_d ≤ v`, by induction over the
  edges at `c` (`Network.IsBond.induction_at`). Applied to the terminals `c, d, a, b` it bounds the
  product of the two sources of `c ∼ d` in the same way.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] {G : Network V E}

variable (G) in
/-- The source of `a ∼ b` at `z` away from `c ∼ d`: `a` and `b` are joined, but not after the
deletion of `z`, and `c` and `d` are not joined. -/
def sourceSet (a b c d z : V) : Set (E → Bool) :=
  {ω | G.conn ω a b ∧ ¬G.conn (G.avoid {z} ω) a b ∧ ¬G.conn ω c d}

/-- Membership in `Network.sourceSet`. -/
@[simp]
theorem mem_sourceSet {a b c d z : V} {ω : E → Bool} :
    ω ∈ G.sourceSet a b c d z ↔
      G.conn ω a b ∧ ¬G.conn (G.avoid {z} ω) a b ∧ ¬G.conn ω c d :=
  Iff.rfl

/-- If every hyperedge at `c` has the single member `c`, the source at `c` is empty. -/
theorem sourceSet_eq_empty_of_forall {a b c d : V}
    (h : ∀ e, c ∈ G.members e → G.members e = {c}) : G.sourceSet a b c d c = ∅ :=
  Set.eq_empty_of_forall_notMem fun ω ⟨hab, hc, _⟩ =>
    hc ((G.conn_avoid_singleton_of_forall h ω).symm ▸ hab)

/-! ### Opening an edge at `c` -/

section Update

variable [DecidableEq E]

/-- Opening an edge at `c` creates the source at `c` only by creating `a ∼ b`. -/
theorem sourceSet_left_update {a b c d : V} {e : E} (hc : c ∈ G.members e) {ω : E → Bool}
    (h₁ : Function.update ω e true ∈ G.sourceSet a b c d c)
    (h₀ : Function.update ω e false ∉ G.sourceSet a b c d c) :
    G.conn (Function.update ω e true) a b ∧ ¬G.conn (Function.update ω e false) a b := by
  have hav : G.avoid {c} (Function.update ω e true) = G.avoid {c} (Function.update ω e false) := by
    funext f
    rcases eq_or_ne f e with rfl | hf
    · simp [avoid_apply, Finset.disjoint_singleton_right, hc]
    · simp [avoid_apply, hf]
  obtain ⟨hab, hc', hcd⟩ := h₁
  exact ⟨hab, fun hab₀ => h₀ ⟨hab₀, hav ▸ hc',
    fun hcd₀ => hcd (G.conn_mono update_false_le_update_true hcd₀)⟩⟩

/-- Opening an edge at `c` cannot create the source at `d`. -/
theorem sourceSet_right_update_true [Finite V] {a b c d : V} {e : E} (hc : c ∈ G.members e)
    {ω : E → Bool} (h₁ : Function.update ω e true ∈ G.sourceSet a b c d d) :
    Function.update ω e false ∈ G.sourceSet a b c d d := by
  obtain ⟨hab, hd, hcd⟩ := h₁
  have had : G.conn (Function.update ω e true) a d := conn_of_not_conn_avoid hab hd
  refine ⟨?_, fun h => hd (G.conn_mono (G.avoid_mono {d} update_false_le_update_true) h),
    fun h => hcd (G.conn_mono update_false_le_update_true h)⟩
  rcases G.conn_update_false_or (e := e) hab with h | ⟨u, hu, -, -, hau, -⟩
  · rwa [Function.update_idem] at h
  · refine absurd ?_ hcd
    rw [Function.update_idem] at hau
    have huc : G.conn (Function.update ω e true) u c :=
      .rel _ _ ⟨e, Function.update_self .., hu, hc⟩
    exact (G.conn _).trans'
      ((G.conn _).symm' ((G.conn _).trans' (G.conn_mono update_false_le_update_true hau) huc)) had

/-- Opening an edge at `c` destroys the source at `d` only by creating `c ∼ d`. -/
theorem sourceSet_right_update_false [Finite V] {a b c d : V} {e : E} (hc : c ∈ G.members e)
    {ω : E → Bool} (h₀ : Function.update ω e false ∈ G.sourceSet a b c d d)
    (h₁ : Function.update ω e true ∉ G.sourceSet a b c d d) :
    G.conn (Function.update ω e true) c d ∧ ¬G.conn (Function.update ω e false) c d := by
  obtain ⟨hab, hd, hcd⟩ := h₀
  have hav : Function.update (G.avoid {d} (Function.update ω e true)) e false =
      G.avoid {d} (Function.update ω e false) := by
    funext f
    by_cases hf : f = e <;> simp [avoid_apply, hf]
  refine ⟨by_contra fun hcd₁ =>
    h₁ ⟨G.conn_mono update_false_le_update_true hab, fun h => ?_, hcd₁⟩, hcd⟩
  have had : G.conn (Function.update ω e false) a d := conn_of_not_conn_avoid hab hd
  rcases G.conn_update_false_or (e := e) h with h' | ⟨u, hu, -, -, hau, -⟩
  · rw [hav] at h'
    exact hd h'
  · rw [hav] at hau
    have huc : G.conn (Function.update ω e true) u c :=
      .rel _ _ ⟨e, Function.update_self .., hu, hc⟩
    exact hcd₁ ((G.conn _).trans' ((G.conn _).symm' ((G.conn _).trans'
      (G.conn_mono ((G.avoid_le _ _).trans update_false_le_update_true) hau) huc))
      (G.conn_mono update_false_le_update_true had))

variable [Fintype E]

/-- Pointwise comparison of two indicators of `S` and `T` at `x` and `y`, when `y ∈ T` forces
`x ∈ T` and `x ∈ S` with `y ∉ S` forces `x ∈ T` and `y ∉ T`. -/
private theorem indicator_sub_le_of {α : Type*} {S T : Set α} {x y : α}
    (hT : y ∈ T → x ∈ T) (hS : x ∈ S → y ∈ S ∨ (x ∈ T ∧ y ∉ T)) :
    S.indicator (1 : α → ℝ) x - S.indicator 1 y ≤ T.indicator 1 x - T.indicator 1 y := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

/-- Pointwise comparison of two indicators of `S` and `T` at `y` and `x`, with the roles of
`S` and `T` reversed on the right. -/
private theorem indicator_sub_le_swap {α : Type*} {S T : Set α} {x y : α}
    (hT : y ∈ T → x ∈ T) (hS : y ∈ S → x ∈ S ∨ (x ∈ T ∧ y ∉ T)) :
    S.indicator (1 : α → ℝ) y - S.indicator 1 x ≤ T.indicator 1 x - T.indicator 1 y := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

/-- The indicator of `S` does not increase from `y` to `x` when `x ∈ S` forces `y ∈ S`. -/
private theorem indicator_sub_le_zero {α : Type*} {S : Set α} {x y : α} (h : x ∈ S → y ∈ S) :
    S.indicator (1 : α → ℝ) x - S.indicator 1 y ≤ (0 : ℝ) - 0 := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, sub_zero]
  split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

/-- Expectation of the difference of a function at the two states of the edge `e`, compared
with the same for another function, when this holds pointwise. -/
private theorem bernExp_update_sub_le {p : E → ℝ} (hp : IsBias p) (e : E)
    {F G : (E → Bool) → ℝ}
    (h : ∀ ω, F (Function.update ω e true) - F (Function.update ω e false) ≤
      G (Function.update ω e true) - G (Function.update ω e false)) :
    bernExp p (fun ω => F (Function.update ω e true)) -
        bernExp p (fun ω => F (Function.update ω e false)) ≤
      bernExp p (fun ω => G (Function.update ω e true)) -
        bernExp p (fun ω => G (Function.update ω e false)) := by
  rw [← bernExp_sub, ← bernExp_sub]
  exact bernExp_mono hp h

/-- The probability of an event at the state `b` of the edge `e` is the expectation of the
indicator of the event at that state. -/
private theorem bernProb_update_eq {p : E → ℝ} (e : E) (X : Set (E → Bool)) (b : Bool) :
    bernProb p {ω | Function.update ω e b ∈ X} =
      bernExp p (fun ω => X.indicator 1 (Function.update ω e b)) := by
  classical
  rw [bernProb_def]
  exact bernExp_congr p fun ω => by simp [Set.indicator_apply]

/-- Algebra of one edge: the covariance is the mean of the covariances at the two states of
the edge plus `π (1 - π)` times the product of the two differences, and the sign conditions
on the differences give the bound. -/
private theorem sourceSet_step_alg {π τc τd τc₀ τc₁ τd₀ τd₁ v v₀ v₁ x₀ x₁ y₀ y₁ : ℝ}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hτc : τc = π * τc₁ + (1 - π) * τc₀) (hτd : τd = π * τd₁ + (1 - π) * τd₀)
    (hv : v = π * v₁ + (1 - π) * v₀ + π * (1 - π) * (x₁ - x₀) * (y₁ - y₀))
    (h₀ : τc₀ * τd₀ ≤ v₀) (h₁ : τc₁ * τd₁ ≤ v₁)
    (hc : τc₁ - τc₀ ≤ x₁ - x₀) (hd : τd₁ - τd₀ ≤ 0) (he : -(y₁ - y₀) ≤ τd₁ - τd₀)
    (hx : 0 ≤ x₁ - x₀) :
    τc * τd ≤ v := by
  subst hτc hτd hv
  have key : 0 ≤ (τc₁ - τc₀) * (τd₁ - τd₀) + (x₁ - x₀) * (y₁ - y₀) := by
    linarith [mul_le_mul_of_nonpos_right hc hd, mul_le_mul_of_nonneg_left he hx]
  linarith [mul_nonneg (mul_nonneg hπ0 (sub_nonneg.2 hπ1)) key,
    mul_nonneg (sub_nonneg.2 hπ1) (sub_nonneg.2 h₀), mul_nonneg hπ0 (sub_nonneg.2 h₁)]

/-- **One edge at `c`.** If `τ_c τ_d ≤ v` holds with the edge `e` at `c` closed and with it open,
then it holds for the edge with probability `p e`. -/
theorem sourceSet_step [Finite V] {p : E → ℝ} (hp : IsBias p) {a b c d : V} {e : E}
    (hc : c ∈ G.members e)
    (h₀ : bernProb p {ω | Function.update ω e false ∈ G.sourceSet a b c d c} *
        bernProb p {ω | Function.update ω e false ∈ G.sourceSet a b c d d} ≤
      bernCov p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e false))
        (fun ω => {ω | G.conn ω c d}.indicator 1 (Function.update ω e false)))
    (h₁ : bernProb p {ω | Function.update ω e true ∈ G.sourceSet a b c d c} *
        bernProb p {ω | Function.update ω e true ∈ G.sourceSet a b c d d} ≤
      bernCov p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e true))
        (fun ω => {ω | G.conn ω c d}.indicator 1 (Function.update ω e true))) :
    bernProb p (G.sourceSet a b c d c) * bernProb p (G.sourceSet a b c d d) ≤
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) := by
  obtain ⟨hp0, hp1⟩ := hp e
  have hA : ∀ ω, G.conn (Function.update ω e false) a b → G.conn (Function.update ω e true) a b :=
    fun ω h => G.conn_mono update_false_le_update_true h
  have hB : ∀ ω, G.conn (Function.update ω e false) c d → G.conn (Function.update ω e true) c d :=
    fun ω h => G.conn_mono update_false_le_update_true h
  -- opening `e` raises the source at `c` by at most the rise of `a ∼ b`
  have hc1 : bernProb p {ω | Function.update ω e true ∈ G.sourceSet a b c d c} -
      bernProb p {ω | Function.update ω e false ∈ G.sourceSet a b c d c} ≤
      bernExp p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e true)) -
        bernExp p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e false)) := by
    simp only [bernProb_update_eq e]
    refine bernExp_update_sub_le hp e fun ω =>
      indicator_sub_le_of (S := G.sourceSet a b c d c) (T := {ω | G.conn ω a b})
        (fun h => hA ω h) fun h1 => (em _).imp_right (sourceSet_left_update hc h1)
  -- opening `e` cannot create the source at `d`
  have hd1 : bernProb p {ω | Function.update ω e true ∈ G.sourceSet a b c d d} -
      bernProb p {ω | Function.update ω e false ∈ G.sourceSet a b c d d} ≤ 0 := by
    simp only [bernProb_update_eq e]
    have h := bernExp_update_sub_le hp e (F := (G.sourceSet a b c d d).indicator 1)
      (G := fun _ => (0 : ℝ)) fun ω =>
        indicator_sub_le_zero (S := G.sourceSet a b c d d)
          (x := Function.update ω e true) (y := Function.update ω e false)
          (sourceSet_right_update_true hc)
    simpa only [sub_self] using h
  -- closing `e` destroys the source at `d` only by creating `c ∼ d`
  have he1 : -(bernExp p (fun ω => {ω | G.conn ω c d}.indicator 1 (Function.update ω e true)) -
        bernExp p (fun ω => {ω | G.conn ω c d}.indicator 1 (Function.update ω e false))) ≤
      bernProb p {ω | Function.update ω e true ∈ G.sourceSet a b c d d} -
        bernProb p {ω | Function.update ω e false ∈ G.sourceSet a b c d d} := by
    simp only [bernProb_update_eq e]
    have h := bernExp_update_sub_le hp e
      (F := fun ω => -((G.sourceSet a b c d d).indicator 1 ω))
      (G := {ω | G.conn ω c d}.indicator 1) fun ω => by
        have := indicator_sub_le_swap (S := G.sourceSet a b c d d) (T := {ω | G.conn ω c d})
          (x := Function.update ω e true) (y := Function.update ω e false) (hB ω)
          (fun h0 => (em _).imp_right (sourceSet_right_update_false hc h0))
        linarith
    simp only [bernExp_neg] at h
    linarith
  have hx : 0 ≤ bernExp p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e true)) -
      bernExp p (fun ω => {ω | G.conn ω a b}.indicator 1 (Function.update ω e false)) := by
    rw [← bernExp_sub]
    exact bernExp_nonneg hp fun ω =>
      sub_nonneg.2 ((G.isUpperSet_setOf_conn a b).monotone_indicator_one
        update_false_le_update_true)
  have hv := bernCov_split p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) e
  rw [influence_eq_sub, influence_eq_sub] at hv
  exact sourceSet_step_alg hp0 hp1 (bernProb_split p _ e) (bernProb_split p _ e) hv
    h₀ h₁ hc1 hd1 he1 hx

end Update

/-! ### Erasing and contracting the edge -/

section Contract

variable [DecidableEq E]

/-- The contracted vertex `c` comes from the pair `{c, w}`. -/
private theorem contractTo_mem_singleton_iff (c w v : V) :
    contractTo c w v ∈ ({c} : Finset V) ↔ v ∈ ({c, w} : Finset V) := by
  by_cases hv : v = w
  · rw [hv, contractTo_self]; simp
  · rw [contractTo_of_ne c hv]; simp [hv]

/-- Disjointness of an image from a set, for a map that matches the two sets. -/
private theorem disjoint_image_iff {M T S : Finset V} {f : V → V}
    (hf : ∀ v, f v ∈ T ↔ v ∈ S) : Disjoint (M.image f) T ↔ Disjoint M S := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h a ha haS
    exact h (Finset.mem_image_of_mem f ha) ((hf a).2 haS)
  · intro h b hb hbT
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact h ha ((hf a).1 hbT)

/-- With the edge `e = cw` open, a connection after the deletion of `z ∉ {c, w}` is the connection
of the images in the contracted network after the deletion of `z`. -/
theorem conn_avoid_update_true_iff {e : E} {c w z : V} (he : G.members e = {c, w}) (hzc : z ≠ c)
    (hzw : z ≠ w) (ω : E → Bool) (x y : V) :
    ((G.erase e).map (contractTo c w)).conn
        (((G.erase e).map (contractTo c w)).avoid {z} ω) (contractTo c w x) (contractTo c w y) ↔
      G.conn (G.avoid {z} (Function.update ω e true)) x y := by
  have hf : ∀ v, contractTo c w v ∈ ({z} : Finset V) ↔ v ∈ ({z} : Finset V) := fun v => by
    by_cases hv : v = w <;> simp [hv, contractTo_of_ne c, Ne.symm hzc, Ne.symm hzw]
  have hX : ((G.erase e).map (contractTo c w)).avoid {z} ω = (G.erase e).avoid {z} ω := by
    funext g
    simp only [avoid_apply, members_map, disjoint_image_iff (f := contractTo c w) hf]
  have hU : Function.update ((G.erase e).avoid {z} ω) e true =
      G.avoid {z} (Function.update ω e true) := by
    funext g
    rcases eq_or_ne g e with rfl | hg
    · simp [avoid_apply, he, hzc, hzw, Finset.disjoint_singleton_right]
    · simp only [Function.update_of_ne hg, avoid_apply, members_erase_of_ne G hg]
  rw [hX, ← hU, ← G.comap_conn_contractTo he]
  exact Iff.rfl

/-- With the edge `e = cw` open, a connection of `x, y ≠ w` after the deletion of `c` in the
contracted network is a connection after the deletion of `c` in the original network. -/
theorem conn_avoid_update_true_of_contract {e : E} {c w : V} (he : G.members e = {c, w})
    (ω : E → Bool) {x y : V} (hx : x ≠ w) (hy : y ≠ w)
    (h : ((G.erase e).map (contractTo c w)).conn
        (((G.erase e).map (contractTo c w)).avoid {c} ω) (contractTo c w x) (contractTo c w y)) :
    G.conn (G.avoid {c} (Function.update ω e true)) x y := by
  have hX : ((G.erase e).map (contractTo c w)).avoid {c} ω = (G.erase e).avoid {c, w} ω := by
    funext g
    simp only [avoid_apply, members_map,
      disjoint_image_iff (f := contractTo c w) (contractTo_mem_singleton_iff c w)]
  have hU : Function.update ((G.erase e).avoid {c, w} ω) e true =
      Function.update (G.avoid {c, w} ω) e true := by
    funext g
    rcases eq_or_ne g e with rfl | hg
    · simp
    · simp only [Function.update_of_ne hg, avoid_apply, members_erase_of_ne G hg]
  have h' : G.conn (Function.update (G.avoid {c, w} ω) e true) x y := by
    rw [← hU, ← G.comap_conn_contractTo he ((G.erase e).avoid {c, w} ω), ← hX]
    exact h
  have hY : G.avoid {c, w} ω e = false := by
    simp [avoid_apply, he]
  rw [G.conn_update_true, Function.update_eq_self_iff.2 hY.symm, he, Finset.coe_insert,
    Finset.coe_singleton, Setoid.sup_block_pair_iff'] at h'
  have hle : G.avoid {c, w} ω ≤ G.avoid {c} (Function.update ω e true) :=
    (G.avoid_anti (Finset.singleton_subset_iff.2 (Finset.mem_insert_self c {w})) ω).trans
      (G.avoid_mono {c} (le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩ :
        ω ≤ Function.update ω e true))
  have hz : w ∈ ({c, w} : Finset V) := by simp
  rcases h' with h₁ | ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
  · exact G.conn_mono hle h₁
  · exact absurd (eq_of_conn_avoid hz h₃).symm hy
  · exact absurd (eq_of_conn_avoid hz ((G.conn _).symm' h₂)).symm hx

/-- With an edge from `c` to `a`, `b` or `d` open, the source at `d` is empty. -/
theorem update_true_notMem_sourceSet [Finite V] {a b c d w : V} {e : E}
    (he : G.members e = {c, w}) (hw : w = a ∨ w = b ∨ w = d) (ω : E → Bool) :
    Function.update ω e true ∉ G.sourceSet a b c d d := by
  rintro ⟨hab, hd, hcd⟩
  have hcw : G.conn (Function.update ω e true) c w :=
    .rel _ _ ⟨e, Function.update_self .., by simp [he], by simp [he]⟩
  have had : G.conn (Function.update ω e true) a d := conn_of_not_conn_avoid hab hd
  rcases hw with rfl | rfl | rfl
  · exact hcd ((G.conn _).trans' hcw had)
  · exact hcd ((G.conn _).trans' ((G.conn _).trans' hcw ((G.conn _).symm' hab)) had)
  · exact hcd hcw

end Contract

/-! ### The induction -/

variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- Opening an edge preserves the order of configurations. -/
private theorem monotone_update_true (e : E) :
    Monotone (fun ω : E → Bool => Function.update ω e true) :=
  fun _ _ h => update_le_update_iff.2 ⟨le_rfl, fun j _ => h j⟩

omit [Fintype E] [DecidableEq E] in
/-- Equal indicators of two events at two configurations. -/
private theorem indicator_eq_of_iff {S T : Set (E → Bool)} {x y : E → Bool}
    (h : x ∈ S ↔ y ∈ T) : S.indicator (1 : (E → Bool) → ℝ) x = T.indicator 1 y := by
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx), Pi.one_apply]
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hy => hx (h.2 hy))]

/-- **Separated essentialities**, for terminals given as a map from `Fin 4`: in bond percolation
`τ_c τ_d ≤ v`. -/
theorem IsBond.separatedEssentiality_fin [Finite V] (hG : G.IsBond) (t : Fin 4 → V)
    {p : E → ℝ} (hp : IsBias p) :
    bernProb p (G.sourceSet (t 0) (t 1) (t 2) (t 3) (t 2)) *
        bernProb p (G.sourceSet (t 0) (t 1) (t 2) (t 3) (t 3)) ≤
      bernCov p ({ω | G.conn ω (t 0) (t 1)}.indicator 1)
        ({ω | G.conn ω (t 2) (t 3)}.indicator 1) := by
  refine hG.induction_at (i := (2 : Fin 4))
    (P := fun (G' : Network V E) (s : Fin 4 → V) => ∀ q : E → ℝ, IsBias q →
      bernProb q (G'.sourceSet (s 0) (s 1) (s 2) (s 3) (s 2)) *
          bernProb q (G'.sourceSet (s 0) (s 1) (s 2) (s 3) (s 3)) ≤
        bernCov q ({ω | G'.conn ω (s 0) (s 1)}.indicator 1)
          ({ω | G'.conn ω (s 2) (s 3)}.indicator 1)) ?_ ?_ t p hp
  · intro G₀ s _hG₀ hs q hq
    rw [sourceSet_eq_empty_of_forall hs, bernProb_empty, zero_mul]
    exact bernCov_nonneg hq (G₀.isUpperSet_setOf_conn _ _).monotone_indicator_one
      (G₀.isUpperSet_setOf_conn _ _).monotone_indicator_one
  · intro G₀ s e w hG₀ hw he IH0 IH1 q hq
    have hc : s 2 ∈ G₀.members e := by rw [he]; simp
    have hnn := bernCov_nonneg hq
      ((G₀.isUpperSet_setOf_conn (s 0) (s 1)).monotone_indicator_one.comp (monotone_update_true e))
      ((G₀.isUpperSet_setOf_conn (s 2) (s 3)).monotone_indicator_one.comp (monotone_update_true e))
    refine sourceSet_step hq hc ?_ ?_
    · -- closing `e` erases it, both in the sources and in the connections
      have hE : ∀ ω x y, (G₀.erase e).conn ω x y ↔ G₀.conn (Function.update ω e false) x y :=
        fun ω x y => by rw [conn_erase]
      have hcl : ∀ z, bernProb q {ω | Function.update ω e false ∈
          G₀.sourceSet (s 0) (s 1) (s 2) (s 3) z} =
          bernProb q ((G₀.erase e).sourceSet (s 0) (s 1) (s 2) (s 3) z) := fun z =>
        congrArg (bernProb q) (Set.ext fun ω => by
          simp only [Set.mem_ofPred_eq, mem_sourceSet]
          rw [conn_avoid_update_false]
          simp only [hE])
      have ec : bernCov q (fun ω => {ω | G₀.conn ω (s 0) (s 1)}.indicator 1
            (Function.update ω e false))
          (fun ω => {ω | G₀.conn ω (s 2) (s 3)}.indicator 1 (Function.update ω e false)) =
          bernCov q ({ω | (G₀.erase e).conn ω (s 0) (s 1)}.indicator 1)
            ({ω | (G₀.erase e).conn ω (s 2) (s 3)}.indicator 1) :=
        congrArg₂ (bernCov q)
          (funext fun ω => indicator_eq_of_iff (hE ω (s 0) (s 1)).symm)
          (funext fun ω => indicator_eq_of_iff (hE ω (s 2) (s 3)).symm)
      rw [hcl, hcl, ec]
      exact IH0 q hq
    · by_cases hA : s 3 = s 2
      · -- equal terminals: the source at `c` is empty
        have hS : {ω | Function.update ω e true ∈ G₀.sourceSet (s 0) (s 1) (s 2) (s 3) (s 2)} =
            ∅ := Set.eq_empty_of_forall_notMem fun ω hω => (mem_sourceSet.1 hω).2.2 (by rw [hA])
        rw [hS, bernProb_empty, zero_mul]
        exact hnn
      · by_cases hB : w = s 0 ∨ w = s 1 ∨ w = s 3
        · -- an edge from `c` to `a`, `b` or `d`: the source at `d` is empty
          have hS : {ω | Function.update ω e true ∈ G₀.sourceSet (s 0) (s 1) (s 2) (s 3) (s 3)} =
              ∅ :=
            Set.eq_empty_of_forall_notMem fun ω hω =>
              update_true_notMem_sourceSet he hB ω hω
          rw [hS, bernProb_empty, mul_zero]
          exact hnn
        · push Not at hB
          -- with `e = cw` open, the contraction keeps the connections of `x, y ≠ w`
          have hcon : ∀ (ω : E → Bool) {x y : V}, x ≠ w → y ≠ w →
              (((G₀.erase e).map (contractTo (s 2) w)).conn ω x y ↔
                G₀.conn (Function.update ω e true) x y) := by
            intro ω x y hx hy
            have h := Setoid.comap_rel (contractTo (s 2) w)
              (((G₀.erase e).map (contractTo (s 2) w)).conn ω) x y
            rw [comap_conn_contractTo G₀ he, contractTo_of_ne _ hx, contractTo_of_ne _ hy] at h
            exact h.symm
          obtain ⟨h0, h1, h3⟩ := hB
          have hne : ∀ i, s i ≠ w := by
            intro i
            fin_cases i
            exacts [h0.symm, h1.symm, hw.symm, h3.symm]
          have hT : contractTo (s 2) w ∘ s = s := funext fun i => contractTo_of_ne (s 2) (hne i)
          have hIH := IH1 q hq
          rw [hT] at hIH
          have hτc : bernProb q {ω | Function.update ω e true ∈
              G₀.sourceSet (s 0) (s 1) (s 2) (s 3) (s 2)} ≤
              bernProb q (((G₀.erase e).map (contractTo (s 2) w)).sourceSet
                (s 0) (s 1) (s 2) (s 3) (s 2)) := by
            refine bernProb_mono hq fun ω hω => ?_
            rw [Set.mem_ofPred_eq] at hω
            obtain ⟨hab, hc', hcd⟩ := mem_sourceSet.1 hω
            refine mem_sourceSet.2 ⟨(hcon ω (hne 0) (hne 1)).2 hab,
              fun h => hc' (conn_avoid_update_true_of_contract he ω (hne 0) (hne 1) ?_), ?_⟩
            · rw [contractTo_of_ne _ (hne 0), contractTo_of_ne _ (hne 1)]
              exact h
            · exact fun h => hcd ((hcon ω (hne 2) (hne 3)).1 h)
          have hτd : bernProb q {ω | Function.update ω e true ∈
              G₀.sourceSet (s 0) (s 1) (s 2) (s 3) (s 3)} =
              bernProb q (((G₀.erase e).map (contractTo (s 2) w)).sourceSet
                (s 0) (s 1) (s 2) (s 3) (s 3)) := by
            refine congrArg (bernProb q) (Set.ext fun ω => ?_)
            have hav := conn_avoid_update_true_iff he hA (hne 3) ω (s 0) (s 1)
            rw [contractTo_of_ne _ (hne 0), contractTo_of_ne _ (hne 1)] at hav
            rw [Set.mem_ofPred_eq, mem_sourceSet, mem_sourceSet]
            exact and_congr (hcon ω (hne 0) (hne 1)).symm
              (and_congr (not_congr hav.symm) (not_congr (hcon ω (hne 2) (hne 3)).symm))
          have hv : bernCov q
              ({ω | ((G₀.erase e).map (contractTo (s 2) w)).conn ω (s 0) (s 1)}.indicator 1)
              ({ω | ((G₀.erase e).map (contractTo (s 2) w)).conn ω (s 2) (s 3)}.indicator 1) =
              bernCov q (fun ω => {ω | G₀.conn ω (s 0) (s 1)}.indicator 1
                (Function.update ω e true))
                (fun ω => {ω | G₀.conn ω (s 2) (s 3)}.indicator 1 (Function.update ω e true)) :=
            congrArg₂ (bernCov q)
              (funext fun ω => indicator_eq_of_iff (hcon ω (hne 0) (hne 1)))
              (funext fun ω => indicator_eq_of_iff (hcon ω (hne 2) (hne 3)))
          rw [hτd]
          exact (mul_le_mul_of_nonneg_right hτc (bernProb_nonneg hq _)).trans (hIH.trans hv.le)

/-- **Separated essentialities**: in bond percolation `τ_c τ_d ≤ v`. -/
theorem IsBond.separatedEssentiality [Finite V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernProb p (G.sourceSet a b c d c) * bernProb p (G.sourceSet a b c d d) ≤
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) :=
  hG.separatedEssentiality_fin ![a, b, c, d] hp

end Percolation.Network
