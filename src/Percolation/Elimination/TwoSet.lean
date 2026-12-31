/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Mathlib.Tactic.LinearCombination
public import Percolation.Elimination.Defs
public import Percolation.Network.Operations

/-!
# The inequality for clusters that avoid two sets

Outline: `GUIDE.md` §5.1.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, and write
`C_U` for the open cluster of a root set `U`. For nonnegative monotone `f` and `g` and arbitrary
vertex sets `U₁`, `U₂`, `X` and `Y`,

`E[f(C_{U₁}); U₁ ≁ X] * E[g(C_{U₂}); U₂ ≁ Y]
  ≤ E[f(C_{U₁}) * g(C_{U₂}); U₁ ∪ U₂ ≁ X ∩ Y] * P(U₁ ∩ U₂ ≁ X ∪ Y)`.

For `U₁ = U₂` this is Theorem 1.1 of `BHK06` (J. van den Berg, O. Häggström, J. Kahn, *Some
conditional correlation inequalities for percolation and related processes*), for vertex clusters
and with a set of roots.

* `Network.rootedWeight_peel`: a hyperedge `e` that meets the forbidden set `W` can be peeled off.
  When it is closed it may be erased, and when it is open its members join the forbidden set.
* `four_functions_step`: the inequality for one coordinate that puts the two cases of a peeled
  hyperedge together.
* `Network.rootedWeight_mul_rootedWeight_le`: the inequality above. The proof is an induction on the
  set of hyperedges. A hyperedge that meets `X ∩ Y` is peeled off. When there is none,
  `U₁ ∪ U₂ ≁ X ∩ Y` is an impossible event, and the left side is zero, or it is a sure event, and
  Harris' inequality is applied four times.
* `Network.twoRootSet_le`, `Network.twoSet_le`: the forms with `f` and `g` of the cluster of
  `U₁ ∪ U₂`, and for one root set.
* `Network.rootedWeight_mul_avoidProb_le`: **fewer obstacles, more roots**. For `U₁ ⊆ U₂` and
  `Y ⊆ X` the conditional mean of a monotone function of the cluster of `U₁` given `U₁ ≁ X` is at
  most the conditional mean for `U₂` given `U₂ ≁ Y`. The function may have any sign.
  `Network.rootedWeight_div_avoidProb_le` is the form with the quotients.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-- **The one-coordinate step of the two-set inequality.** If the four products of the values at
`0` and `1` are bounded as stated, then the same bound holds for the averages with weights `1 - t`
and `t`. Both mixed products are compared with the same product `c₀ * d₁`. -/
theorem four_functions_step {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ t : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (h00 : a₀ * b₀ ≤ c₀ * d₀)
    (h11 : a₁ * b₁ ≤ c₁ * d₁) (h01 : a₀ * b₁ ≤ c₀ * d₁) (h10 : a₁ * b₀ ≤ c₀ * d₁) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ((1 - t) * a₀ + t * a₁) * ((1 - t) * b₀ + t * b₁) ≤
      ((1 - t) * c₀ + t * c₁) * ((1 - t) * d₀ + t * d₁) := by
  have hM : 0 ≤ c₀ * d₁ := mul_nonneg hc₀ hd₁
  have hmix : a₀ * b₁ + a₁ * b₀ ≤ c₀ * d₁ + c₁ * d₀ := by
    rcases hM.eq_or_lt with hM0 | hMpos
    · rw [← hM0] at h01 h10 ⊢
      linear_combination h01 + h10 + mul_nonneg hc₁ hd₀
    · refine le_of_mul_le_mul_left ?_ hMpos
      have hprod : 0 ≤ (c₀ * d₁ - a₀ * b₁) * (c₀ * d₁ - a₁ * b₀) :=
        mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h10)
      have hdiag : a₀ * b₀ * (a₁ * b₁) ≤ c₀ * d₀ * (c₁ * d₁) :=
        mul_le_mul h00 h11 (mul_nonneg ha₁ hb₁) (mul_nonneg hc₀ hd₀)
      linear_combination hprod + hdiag
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  linear_combination (1 - t) * (1 - t) * h00 + t * t * h11 + t * (1 - t) * hmix

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Peeling one hyperedge -/

/-- `E[h(C_{U₁}, C_{U₂}); U₁ ∪ U₂ ≁ W]`, for a function of the clusters of two root sets. -/
private noncomputable def twoRootWeight (p : E → ℝ) (U₁ U₂ W : Finset V)
    (h : Finset V → Finset V → ℝ) : ℝ :=
  bernExp p fun ω => if Disjoint (U₁ ∪ U₂) (G.cluster ω W) then
    h (G.cluster ω U₁) (G.cluster ω U₂) else 0

/-- Peeling one hyperedge, for a function of the clusters of two root sets. -/
private theorem twoRootWeight_peel (p : E → ℝ) {e : E} (U₁ U₂ : Finset V) {W : Finset V}
    (he : ¬Disjoint (G.members e) W) (h : Finset V → Finset V → ℝ) :
    G.twoRootWeight p U₁ U₂ W h = (1 - p e) * (G.erase e).twoRootWeight p U₁ U₂ W h +
      p e * (G.erase e).twoRootWeight p U₁ U₂ (W ∪ G.members e) h := by
  simp only [twoRootWeight]
  rw [bernExp_split p _ e]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (fun y => (1 - p e) * y) (bernExp_congr p fun x => ?_)
    simp only [G.cluster_eq_erase_of_closed (Function.update_self e false x),
      G.erase_cluster_update]
  · refine congrArg (fun y => p e * y) (bernExp_congr p fun x => ?_)
    rw [G.cluster_eq_erase_union (Function.update_self e true x) he, G.erase_cluster_update]
    by_cases hd : Disjoint (U₁ ∪ U₂) ((G.erase e).cluster x (W ∪ G.members e))
    · have hd' : Disjoint (U₁ ∪ U₂)
          ((G.erase e).cluster (Function.update x e true) (W ∪ G.members e)) := by
        rwa [G.erase_cluster_update]
      simp only [ite_eq_left hd, G.cluster_eq_erase_of_disjoint (hd'.mono_left subset_union_left),
        G.cluster_eq_erase_of_disjoint (hd'.mono_left subset_union_right), G.erase_cluster_update]
    · simp only [ite_eq_right hd]

/-- **Peeling one hyperedge.** Let the hyperedge `e` meet the forbidden set `W`. With probability
`1 - p e` it is closed and may be erased. With probability `p e` it is open, and it may be erased
when its members are added to `W`. -/
theorem rootedWeight_peel (p : E → ℝ) {e : E} (U : Finset V) {W : Finset V}
    (he : ¬Disjoint (G.members e) W) (h : Finset V → ℝ) :
    G.rootedWeight p U W h = (1 - p e) * (G.erase e).rootedWeight p U W h +
      p e * (G.erase e).rootedWeight p U (W ∪ G.members e) h := by
  simpa only [twoRootWeight, rootedWeight_apply, union_self] using
    G.twoRootWeight_peel p U U he fun S _ => h S

/-! ### The inequality for two root sets -/

/-- Harris' inequality for a monotone function of the cluster of `U` and the event `U ≁ W`. -/
theorem rootedWeight_le_mul_avoidProb {p : E → ℝ} (hp : IsBias p) (U W : Finset V)
    {f : Finset V → ℝ} (hf : Monotone f) :
    G.rootedWeight p U W f ≤ bernExp p (fun ω => f (G.cluster ω U)) * G.avoidProb p U W := by
  have h := bernCov_nonpos hp (G.monotone_cluster_comp hf U) (G.antitone_avoid U W)
  rw [bernCov, sub_nonpos] at h
  simpa only [rootedWeight_apply, avoidProb_apply, mul_ite, mul_one, mul_zero] using h

/-- The inequality for two root sets when no hyperedge meets `X ∩ Y`. Then `U₁ ∪ U₂ ≁ X ∩ Y` is a
sure or an impossible event. -/
private theorem twoRootWeight_le_of_forall_disjoint {p : E → ℝ} (hp : IsBias p)
    {U₁ U₂ X Y : Finset V} (hXY : ∀ e, Disjoint (G.members e) (X ∩ Y)) {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) :
    G.rootedWeight p U₁ X f * G.rootedWeight p U₂ Y g ≤
      G.twoRootWeight p U₁ U₂ (X ∩ Y) (fun S T => f S * g T) * G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) := by
  have hzero : ∀ {U Z : Finset V} (h : Finset V → ℝ), ¬Disjoint U Z →
      G.rootedWeight p U Z h = 0 := fun {U Z} h hU =>
    (bernExp_congr p fun ω => ite_eq_right fun hd =>
      hU (hd.mono_right (G.subset_cluster ω Z))).trans (bernExp_const p 0)
  have hR : 0 ≤ G.twoRootWeight p U₁ U₂ (X ∩ Y) (fun S T => f S * g T) *
      G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) :=
    mul_nonneg (bernExp_nonneg hp fun ω => by
      split_ifs
      exacts [mul_nonneg (hf0 _) (hg0 _), le_rfl]) (G.avoidProb_nonneg hp _ _)
  by_cases hU₁ : Disjoint U₁ (X ∩ Y)
  swap
  · rwa [hzero f fun h => hU₁ (h.mono_right inter_subset_left), zero_mul]
  by_cases hU₂ : Disjoint U₂ (X ∩ Y)
  swap
  · rwa [hzero g fun h => hU₂ (h.mono_right inter_subset_right), mul_zero]
  have hsure : ∀ ω : E → Bool, Disjoint (U₁ ∪ U₂) (G.cluster ω (X ∩ Y)) := fun ω =>
    (disjoint_union_left.2 ⟨hU₁, hU₂⟩).mono_right
      (G.cluster_subset subset_rfl fun e _ h => absurd (hXY e) h)
  have hfg := bernCov_nonneg hp (G.monotone_cluster_comp hf U₁) (G.monotone_cluster_comp hg U₂)
  have havoid := bernCov_nonneg_of_antitone hp (G.antitone_avoid U₁ X) (G.antitone_avoid U₂ Y)
  rw [bernCov, sub_nonneg] at hfg havoid
  have e1 : (bernExp p fun ω => f (G.cluster ω U₁) * g (G.cluster ω U₂)) =
      G.twoRootWeight p U₁ U₂ (X ∩ Y) (fun S T => f S * g T) :=
    bernExp_congr p fun ω => (ite_eq_left (hsure ω)).symm
  have e2 : (bernExp p fun ω => (if Disjoint U₁ (G.cluster ω X) then (1 : ℝ) else 0) *
      if Disjoint U₂ (G.cluster ω Y) then 1 else 0) ≤ G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) := by
    rw [avoidProb_apply]
    refine bernExp_mono hp fun ω => ?_
    by_cases h1 : Disjoint U₁ (G.cluster ω X) <;> by_cases h2 : Disjoint U₂ (G.cluster ω Y)
    · have : Disjoint (U₁ ∩ U₂) (G.cluster ω (X ∪ Y)) := G.disjoint_cluster_union.2
        ⟨h1.mono_left inter_subset_left, h2.mono_left inter_subset_right⟩
      simp [h1, h2, this]
    all_goals simp only [h1, h2, ite_true, ite_false, mul_zero, zero_mul]
    all_goals split_ifs <;> simp
  have hE0 : ∀ {h : Finset V → ℝ} {U : Finset V}, (∀ S, 0 ≤ h S) →
      0 ≤ bernExp p fun ω => h (G.cluster ω U) := fun h0 => bernExp_nonneg hp fun _ => h0 _
  have hq0 := G.avoidProb_nonneg hp
  calc G.rootedWeight p U₁ X f * G.rootedWeight p U₂ Y g
      ≤ (bernExp p (fun ω => f (G.cluster ω U₁)) * G.avoidProb p U₁ X) *
          (bernExp p (fun ω => g (G.cluster ω U₂)) * G.avoidProb p U₂ Y) :=
        mul_le_mul (G.rootedWeight_le_mul_avoidProb hp U₁ X hf)
          (G.rootedWeight_le_mul_avoidProb hp U₂ Y hg) (G.rootedWeight_nonneg hp U₂ Y hg0)
          (mul_nonneg (hE0 hf0) (hq0 _ _))
    _ = (bernExp p (fun ω => f (G.cluster ω U₁)) * bernExp p (fun ω => g (G.cluster ω U₂))) *
          (G.avoidProb p U₁ X * G.avoidProb p U₂ Y) := mul_mul_mul_comm ..
    _ ≤ _ := mul_le_mul (hfg.trans_eq e1) (havoid.trans e2) (mul_nonneg (hq0 _ _) (hq0 _ _))
        (e1 ▸ bernExp_nonneg hp fun _ => mul_nonneg (hf0 _) (hg0 _))

/-- **The inequality for two root sets, each function with its own cluster.** The product
`f(C_{U₁}) * g(C_{U₂})` gets the weaker condition, that `U₁ ∪ U₂` avoids only `X ∩ Y`, and in the
last factor `U₁ ∩ U₂` has to avoid all of `X ∪ Y`. -/
theorem rootedWeight_mul_rootedWeight_le {p : E → ℝ} (hp : IsBias p) (U₁ U₂ X Y : Finset V)
    {f g : Finset V → ℝ} (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S)
    (hg0 : ∀ S, 0 ≤ g S) :
    G.rootedWeight p U₁ X f * G.rootedWeight p U₂ Y g ≤
      (bernExp p fun ω => if Disjoint (U₁ ∪ U₂) (G.cluster ω (X ∩ Y)) then
        f (G.cluster ω U₁) * g (G.cluster ω U₂) else 0) * G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) := by
  change _ ≤ G.twoRootWeight p U₁ U₂ (X ∩ Y) (fun S T => f S * g T) * _
  -- induction on a set `s` that contains every nonempty hyperedge
  obtain ⟨s, hs⟩ : ∃ s : Finset E, ∀ e, (G.members e).Nonempty → e ∈ s :=
    ⟨univ, fun e _ => mem_univ e⟩
  induction s using Finset.strongInduction generalizing G X Y with
  | H s ih =>
  by_cases hXY : ∀ e, Disjoint (G.members e) (X ∩ Y)
  · exact G.twoRootWeight_le_of_forall_disjoint hp hXY hf hg hf0 hg0
  obtain ⟨e, he⟩ := not_forall.1 hXY
  have heX : ¬Disjoint (G.members e) X := fun h => he (h.mono_right inter_subset_left)
  have heY : ¬Disjoint (G.members e) Y := fun h => he (h.mono_right inter_subset_right)
  have heXY : ¬Disjoint (G.members e) (X ∪ Y) := fun h => heX (h.mono_right subset_union_left)
  have hes : e ∈ s :=
    let ⟨v, hv, _⟩ := Finset.not_disjoint_iff.1 he
    hs e ⟨v, hv⟩
  have IH := fun X Y => ih (s.erase e) (erase_ssubset hes) (G.erase e) X Y fun x hx => by
    have hxe : x ≠ e := by
      rintro rfl
      simp at hx
    exact mem_erase.2 ⟨hxe, hs x (by rwa [G.members_erase_of_ne hxe] at hx)⟩
  have h0 : ∀ (U W : Finset V) {h : Finset V → ℝ}, (∀ S, 0 ≤ h S) →
      0 ≤ (G.erase e).rootedWeight p U W h := fun U W _ => (G.erase e).rootedWeight_nonneg hp U W
  have hq0 : ∀ U W : Finset V, 0 ≤ (G.erase e).rootedWeight p U W fun _ => 1 :=
    (G.erase e).avoidProb_nonneg hp
  -- the weight of the product decreases as the forbidden set grows
  have hanti : ∀ {W W' : Finset V}, W ⊆ W' →
      (G.erase e).twoRootWeight p U₁ U₂ W' (fun S T => f S * g T) ≤
        (G.erase e).twoRootWeight p U₁ U₂ W fun S T => f S * g T := fun {W W'} hW =>
    bernExp_mono hp fun ω => by
      by_cases hd : Disjoint (U₁ ∪ U₂) ((G.erase e).cluster ω W')
      · rw [ite_eq_left hd, ite_eq_left (hd.mono_right ((G.erase e).cluster_mono_right ω hW))]
      · rw [ite_eq_right hd]
        split_ifs
        exacts [mul_nonneg (hf0 _) (hg0 _), le_rfl]
  have hfg0 : ∀ W, 0 ≤ (G.erase e).twoRootWeight p U₁ U₂ W fun S T => f S * g T := fun W =>
    bernExp_nonneg hp fun ω => by
      split_ifs
      exacts [mul_nonneg (hf0 _) (hg0 _), le_rfl]
  rw [avoidProb, G.rootedWeight_peel p U₁ heX, G.rootedWeight_peel p U₂ heY,
    G.twoRootWeight_peel p U₁ U₂ he, G.rootedWeight_peel p _ heXY]
  refine four_functions_step (h0 _ _ hf0) (h0 _ _ hg0) (hfg0 _) (hfg0 _) (hq0 _ _) (hq0 _ _)
    (IH X Y) ?_ ?_ ?_ (hp e).1 (hp e).2
  · rw [inter_union_distrib_right, union_union_distrib_right]
    exact IH (X ∪ G.members e) (Y ∪ G.members e)
  · rw [union_assoc]
    exact (IH X (Y ∪ G.members e)).trans <| mul_le_mul_of_nonneg_right
      (hanti (inter_subset_inter_left subset_union_left)) (hq0 _ _)
  · rw [union_right_comm]
    exact (IH (X ∪ G.members e) Y).trans <| mul_le_mul_of_nonneg_right
      (hanti (inter_subset_inter_right subset_union_left)) (hq0 _ _)

/-- **The inequality for two root sets.** The product `f * g` gets the weaker condition, to avoid
only `X ∩ Y`, and the last factor has to avoid all of `X ∪ Y`. -/
theorem twoRootSet_le {p : E → ℝ} (hp : IsBias p) (U₁ U₂ X Y : Finset V) {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) :
    G.rootedWeight p U₁ X f * G.rootedWeight p U₂ Y g ≤
      G.rootedWeight p (U₁ ∪ U₂) (X ∩ Y) (fun S => f S * g S) *
        G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) := by
  refine (G.rootedWeight_mul_rootedWeight_le hp U₁ U₂ X Y hf hg hf0 hg0).trans
    (mul_le_mul_of_nonneg_right (bernExp_mono hp fun ω => ?_) (G.avoidProb_nonneg hp _ _))
  split_ifs
  exacts [mul_le_mul (hf (G.cluster_mono_right ω subset_union_left))
    (hg (G.cluster_mono_right ω subset_union_right)) (hg0 _) (hf0 _), le_rfl]

/-- **The two-set inequality** (`BHK06`, Theorem 1.1, for the vertex cluster of a root set). -/
theorem twoSet_le {p : E → ℝ} (hp : IsBias p) (U X Y : Finset V) {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) :
    G.rootedWeight p U X f * G.rootedWeight p U Y g ≤
      G.rootedWeight p U (X ∩ Y) (fun S => f S * g S) * G.avoidProb p U (X ∪ Y) := by
  simpa only [union_self, inter_self] using G.twoRootSet_le hp U U X Y hf hg hf0 hg0

/-- **The probability of separation is log-supermodular** on the pairs of root sets, with the
order in which one set grows and the other shrinks. -/
theorem avoidProb_mul_le_inter_union {p : E → ℝ} (hp : IsBias p) (B₁ R₁ B₂ R₂ : Finset V) :
    G.avoidProb p B₁ R₁ * G.avoidProb p B₂ R₂ ≤
      G.avoidProb p (B₁ ∩ B₂) (R₁ ∪ R₂) * G.avoidProb p (B₁ ∪ B₂) (R₁ ∩ R₂) := by
  have h := G.twoRootSet_le hp B₁ B₂ R₁ R₂ (f := fun _ => 1) (g := fun _ => 1) monotone_const
    monotone_const (fun _ => zero_le_one) fun _ => zero_le_one
  simp only [mul_one] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Fewer obstacles, more roots.** Let `U₁ ⊆ U₂` and `Y ⊆ X`, and let `f` be a monotone function
of vertex sets, of any sign. Then `E[f(C_{U₁}) | U₁ ≁ X] ≤ E[f(C_{U₂}) | U₂ ≁ Y]`, in the form
without quotients. -/
theorem rootedWeight_mul_avoidProb_le {p : E → ℝ} (hp : IsBias p) {U₁ U₂ X Y : Finset V}
    (hU : U₁ ⊆ U₂) (hY : Y ⊆ X) {f : Finset V → ℝ} (hf : Monotone f) :
    G.rootedWeight p U₁ X f * G.avoidProb p U₂ Y ≤
      G.rootedWeight p U₂ Y f * G.avoidProb p U₁ X := by
  -- the function `f - f ∅` is nonnegative
  have h := G.twoRootSet_le hp U₁ U₂ X Y (f := fun S => f S - f ∅) (g := fun _ => 1)
    (fun _ _ h => sub_le_sub_right (hf h) _) monotone_const
    (fun S => sub_nonneg.2 (hf (empty_subset S))) fun _ => zero_le_one
  simp only [mul_one, union_eq_right.2 hU, inter_eq_left.2 hU, inter_eq_right.2 hY,
    union_eq_left.2 hY, rootedWeight_sub, rootedWeight_const, one_mul] at h
  linarith

/-- **Fewer obstacles, more roots**, for conditional means: if `U₁ ⊆ U₂` and `Y ⊆ X`, then
`E[f(C_{U₁}) | U₁ ≁ X] ≤ E[f(C_{U₂}) | U₂ ≁ Y]` for every monotone `f`. -/
theorem rootedWeight_div_avoidProb_le {p : E → ℝ} (hp : IsBias p) {U₁ U₂ X Y : Finset V}
    (hU : U₁ ⊆ U₂) (hY : Y ⊆ X) (h₁ : 0 < G.avoidProb p U₁ X) (h₂ : 0 < G.avoidProb p U₂ Y)
    {f : Finset V → ℝ} (hf : Monotone f) :
    G.rootedWeight p U₁ X f / G.avoidProb p U₁ X ≤
      G.rootedWeight p U₂ Y f / G.avoidProb p U₂ Y :=
  (div_le_div_iff₀ h₁ h₂).2 (G.rootedWeight_mul_avoidProb_le hp hU hY hf)

end Network

end Percolation
