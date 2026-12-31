/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.Basic
public import Percolation.Giant.CrossingRate.ClusterMerge
public import Percolation.Giant.CrossingRate.GoodPairs
public import Percolation.Giant.CrossingRate.TailDefs

/-!
# Contraction and the conditional bound for candidate rates

Exchange the candidate coordinates of two independent Poisson vectors. With the other
coordinates fixed, a full pair of rate `R` and candidate fraction `p` contributes at child
rate `t p R`. The two cutoffs on `R` and `p` therefore imply a single child cutoff.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### The tail after contracting the revealed clusters -/

open BernoulliCube Finset ProbabilityTheory

namespace Percolation

universe u v

variable {V : Type u} {E : Type v} {G : Network V E}

open Classical in
/-- Restricting the edge type restricts the sum defining each crossing rate. -/
theorem Network.crossingRate_subtype (G : Network V E) (r : E → ℝ) (C : Finset E)
    (π : Setoid V) (P : Sym2 (Quotient π)) :
    (G.comp (Subtype.val : C → E)).crossingRate (fun e => r e) π P =
      ∑ e ∈ C with G.Crosses π e P, r e := by
  simp only [crossingRate, crosses_comp, sum_filter]
  exact sum_coe_sort C (fun e => if G.Crosses π e P then r e else 0)

namespace CrossingRate

section Tail

variable [Finite V] [Fintype E]

/-- Sum of squared crossing rates above the exponential threshold on a fixed partition. -/
noncomputable def crossingTailSum (G : Network V E) (r : E → ℝ) (m : ℝ) (π : Setoid V) : ℝ :=
  ∑ P ∈ π.classPairs, if Real.exp m ≤ G.crossingRate r π P then G.crossingRate r π P ^ 2 else 0

/-- Every summand of the unnormalized tail is nonnegative. -/
theorem crossingTailSum_nonneg (G : Network V E) (r : E → ℝ) (m : ℝ) (π : Setoid V) :
    0 ≤ crossingTailSum G r m π :=
  sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

/-- Even when the partition depends on other counts, it takes only finitely many values. -/
theorem polyGrowth_crossingTailSum {F : Type*} [Fintype F] (G : Network V E) (r : E → ℝ)
    (m : ℝ) (π : (F → ℕ) → Setoid V) : PolyGrowth fun k => crossingTailSum G r m (π k) := by
  obtain ⟨c, hc⟩ := (Set.finite_range (crossingTailSum G r m)).bddAbove
  refine polyGrowth_of_bdd ((crossingTailSum_nonneg G r m ⊥).trans (hc ⟨⊥, rfl⟩)) fun k => ?_
  rw [abs_of_nonneg (crossingTailSum_nonneg ..)]
  exact hc ⟨π k, rfl⟩

private theorem crossingTailSum_map {W : Type*} [Finite W] [DecidableEq W]
    (G : Network V E) (r : E → ℝ) (m : ℝ) {q : V → W} (hq : Function.Surjective q)
    (σ : Setoid W) :
    crossingTailSum (G.map q) r m σ = crossingTailSum G r m (σ.comap q) := by
  rw [crossingTailSum, ← σ.sum_classPairs_comap q hq, crossingTailSum]
  exact sum_congr rfl fun P _ => by rw [G.crossingRate_map]

end Tail

section Contraction

open Classical in
/-- Keep exactly the unrevealed edges that are not loops after contraction. -/
private noncomputable def nonloops (G : Network V E) (π : Setoid V) (C : Finset E) : Finset E :=
  C.filter fun e => ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬π x y

open Classical in
private theorem card_members_nonloops (hG : G.IsBond) (π : Setoid V) (C : Finset E)
    (e : nonloops G π C) :
    #(((G.comp (Subtype.val : nonloops G π C → E)).map (Quotient.mk π)).members e) = 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (mem_filter.1 e.property).2
  refine le_antisymm (card_image_le.trans (hG e)) (one_lt_card.2 ?_)
  exact ⟨⟦x⟧, mem_image_of_mem _ hx, ⟦y⟧, mem_image_of_mem _ hy, mt Quotient.exact hxy⟩

private theorem crossingTailSum_nonloops [Finite V] (G : Network V E) (r : E → ℝ)
    (m : ℝ) (C : Finset E) {π σ : Setoid V} (h : π ≤ σ) :
    crossingTailSum (G.comp (Subtype.val : C → E)) (fun e => r e) m σ =
      crossingTailSum (G.comp (Subtype.val : nonloops G π C → E)) (fun e => r e) m σ := by
  classical
  refine sum_congr rfl fun P hP => ?_
  have heq : {e ∈ nonloops G π C | G.Crosses σ e P} = {e ∈ C | G.Crosses σ e P} := by
    ext e
    rw [nonloops, mem_filter, mem_filter, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨he, hc⟩ => ⟨⟨he, ?_⟩, hc⟩⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    exact ⟨x, hx, y, hy, fun hxy => Setoid.mk_mem_classPairs.1 hP (Quotient.sound (h hxy))⟩
  rw [G.crossingRate_subtype r C, G.crossingRate_subtype r (nonloops G π C), heq]

open Classical in
private theorem conn_nonloops [DecidableEq E] (G : Network V E) (C : Finset E) (b k : E → ℕ) :
    let π := G.conn (openOfCount b)
    let T := nonloops G π C
    let H := (G.comp (Subtype.val : T → E)).map (Quotient.mk π)
    (H.conn (openOfCount (fun e : T => k e))).comap (Quotient.mk π) =
      G.conn (openOfCount (b + C.piecewise k 0)) := by
  intro π T H
  let R := (G.comp (Subtype.val : T → E)).conn (openOfCount (fun e : T => k e))
  let σ := G.conn (openOfCount (b + C.piecewise k 0))
  dsimp only [H]
  rw [Network.conn_map, Setoid.comap_map_eq_sup_ker, Setoid.ker_mk_eq]
  change R ⊔ π = σ
  refine le_antisymm (sup_le ?_ (conn_openOfCount_mono G le_self_add)) ?_
  · refine Setoid.eqvGen_le ?_
    rintro x y ⟨e, he, hx, hy⟩
    refine Network.conn_of_mem_members (e := e.val) ((openOfCount_apply ..).2 ?_) hx hy
    rw [Pi.add_apply, piecewise_eq_of_mem _ _ _ (mem_filter.1 e.property).1]
    exact ((openOfCount_apply ..).1 he).trans_le (Nat.le_add_left _ _)
  · refine Setoid.eqvGen_le ?_
    rintro x y ⟨e, he, hx, hy⟩
    by_cases hxy : π x y
    · exact (le_sup_right : π ≤ R ⊔ π) hxy
    have hb : b e = 0 := Nat.eq_zero_of_not_pos fun h =>
      hxy (Network.conn_of_mem_members ((openOfCount_apply ..).2 h) hx hy)
    have hk := (openOfCount_apply ..).1 he
    rw [Pi.add_apply, hb, zero_add] at hk
    have heC : e ∈ C := by
      by_contra hn
      rw [piecewise_eq_of_notMem _ _ _ hn] at hk
      exact (lt_irrefl 0) hk
    rw [piecewise_eq_of_mem _ _ _ heC] at hk
    let i : T := ⟨e, mem_filter.2 ⟨heC, x, hx, y, hy, hxy⟩⟩
    exact (le_sup_left : R ≤ R ⊔ π) (Network.conn_of_mem_members (e := i)
      ((openOfCount_apply ..).2 hk) hx hy)

end Contraction

section Bound

variable [Finite V] [Fintype E] [DecidableEq E] {r : E → ℝ} {M B t m : ℝ}

private theorem bernExp_crossingTailSum_le (hB : IsTailBound.{u, v} M B)
    (hG : G.IsBond) (hcard : ∀ e, #(G.members e) = 2) (hr : ∀ e, 0 < r e)
    (hM : ∑ e, r e ≤ M) (hm : 0 < m) :
    bernExp (rateBias r) (fun ω => crossingTailSum G r m (G.conn ω)) ≤
      (∑ e, r e) * (B / crossingTailPsi m) := by
  let := Fintype.ofFinite V
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  have hsum := sum_nonneg (s := univ) fun e _ => hr₀ e
  rcases hsum.eq_or_lt with h | h
  · have hz (π : Setoid V) (P : Sym2 (Quotient π)) : G.crossingRate r π P = 0 :=
      le_antisymm ((G.crossingRate_le_sum hr₀ π P).trans_eq h.symm) (G.crossingRate_nonneg hr₀ π P)
    simp only [crossingTailSum, hz, zero_pow (by decide : 2 ≠ 0), ite_self, sum_const_zero,
      bernExp_const, ← h, zero_mul, le_refl]
  · have hb := (le_div_iff₀' (crossingTailPsi_pos m)).2 (hB G r hG hcard hr hM m hm.le)
    rw [normTailMoment, ite_eq_right h.ne', ite_eq_right hm.not_ge] at hb
    exact (inv_mul_le_iff₀ h).1 hb

/-- Conditional tail estimate. Given counts `b`, sample fresh counts on `C` at level `t`.
Only the rates on `C` enter the tail, but all counts enter the final partition. -/
theorem IsTailBound.poissonExp_child_le (hB : IsTailBound.{u, v} M B) (hB₀ : 0 ≤ B)
    (hG : G.IsBond) (hr : ∀ e, 0 < r e) (hM : ∑ e, r e ≤ M) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : 0 < m) (C : Finset E) (b : E → ℕ) :
    poissonExp t r (fun k => crossingTailSum (G.comp (Subtype.val : C → E))
      (fun e => t * r e) m (G.conn (openOfCount (b + C.piecewise k 0)))) ≤
      (t * ∑ e ∈ C, r e) * (B / crossingTailPsi m) := by
  classical
  let π := G.conn (openOfCount b)
  let T := nonloops G π C
  let H := (G.comp (Subtype.val : T → E)).map (Quotient.mk π)
  let ρ : T → ℝ := fun e => t * r e
  let F := fun ω => crossingTailSum H ρ m (H.conn ω)
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  have hsub : ∑ e, ρ e ≤ t * ∑ e ∈ C, r e := by
    dsimp only [ρ]
    rw [← mul_sum, sum_coe_sort T r]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun e _ _ => hr₀ e) ht.le
  have htotal : ∑ e, ρ e ≤ M := hsub.trans ((mul_le_of_le_one_left
    (sum_nonneg fun e _ => hr₀ e) ht').trans ((sum_le_univ_sum_of_nonneg hr₀).trans hM))
  have hg : PolyGrowth (fun k : T → ℕ => F (openOfCount k)) :=
    polyGrowth_crossingTailSum H ρ m _
  calc
    _ = poissonExp t r (fun k => F (openOfCount (fun e : T => k e))) := by
      refine congrArg (poissonExp t r) (funext fun k => ?_)
      have hπ : π ≤ G.conn (openOfCount (b + C.piecewise k 0)) :=
        conn_openOfCount_mono G le_self_add
      rw [crossingTailSum_nonloops G (fun e => t * r e) m C hπ, ← conn_nonloops G C b k]
      exact (crossingTailSum_map _ _ _ Quotient.mk_surjective _).symm
    _ = bernExp (rateBias ρ) F := by
      rw [poissonExp_restrict T ht.le hr₀ hg]
      exact poissonExp_comp_openOfCount ht.le (fun e : T => hr₀ e) F
    _ ≤ (∑ e, ρ e) * (B / crossingTailPsi m) :=
      bernExp_crossingTailSum_le hB (Network.isBond_map (Network.isBond_comp hG _) _)
        (card_members_nonloops hG π C) (fun e : T => mul_pos ht (hr e)) htotal hm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsub (div_nonneg hB₀ (crossingTailPsi_pos _).le)

end Bound

end CrossingRate

end Percolation

/-! ### Bounding the candidate contribution by the child tail -/

open BernoulliCube Finset ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem poissonWeight_piecewise_mul (C : Finset E) (t : ℝ) (r : E → ℝ) (a k : E → ℕ) :
    poissonWeight t r (C.piecewise k a) * poissonWeight t r (C.piecewise a k) =
      poissonWeight t r a * poissonWeight t r k := by
  unfold poissonWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ C
  · rw [piecewise_eq_of_mem _ _ _ he, piecewise_eq_of_mem _ _ _ he, mul_comm]
  · rw [piecewise_eq_of_notMem _ _ _ he, piecewise_eq_of_notMem _ _ _ he]

/-- Resampling any set of coordinates from an independent copy preserves the Poisson law. -/
theorem poissonExp_piecewise (C : Finset E) {t : ℝ} (ht : 0 ≤ t) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) :
    poissonExp t r (fun a => poissonExp t r fun k => f (C.piecewise k a)) =
      poissonExp t r f := by
  let swap := fun p : (E → ℕ) × (E → ℕ) => (C.piecewise p.2 p.1, C.piecewise p.1 p.2)
  have hinv : Function.Involutive swap := by
    rintro ⟨a, k⟩
    simp only [swap, piecewise_idem_left, piecewise_idem_right, piecewise_same]
  let σ := hinv.toPerm swap
  let w := poissonWeight t r
  let g := fun p : (E → ℕ) × (E → ℕ) => w p.1 * f p.1 * w p.2
  have hw := hasSum_poissonWeight t r
  have hg : Summable g := summable_mul_of_summable_norm
    (f := fun a => w a * f a) (g := w)
    (summable_poissonWeight_mul_of_polyGrowth ht hr hf).norm hw.summable.norm
  have hswap (a k : E → ℕ) : g (σ (a, k)) = w a * (w k * f (C.piecewise k a)) := by
    change w (C.piecewise k a) * f (C.piecewise k a) * w (C.piecewise a k) = _
    rw [mul_right_comm, poissonWeight_piecewise_mul C t r a k, mul_assoc]
  calc
    _ = ∑' p, (g ∘ σ) p := by
      rw [(hg.comp_injective σ.injective).tsum_prod]
      simp only [Function.comp_apply, hswap, poissonExp, tsum_mul_left, w]
    _ = ∑' p, g p := σ.tsum_eq g
    _ = poissonExp t r f := by
      rw [hg.tsum_prod]
      simp only [g, w, tsum_mul_left, hw.tsum_eq, mul_one, poissonExp]

end ProbabilityTheory

namespace Percolation.CrossingRate

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  {G : Network V E} {r : E → ℝ}

open Classical in
/-- The expected crossing rate between large retained clusters counts each candidate once. -/
theorem candidateRate_eq_poissonExp_sum (hG : G.IsBond) (r : E → ℝ) (v s : ℝ) :
    candidateRate G r v s = poissonExp v r fun k => ∑ e with IsCandidate G s e k, r e := by
  unfold candidateRate
  congr 1
  funext k
  let π := G.conn (openOfCount k)
  let large (P : Sym2 (Quotient π)) : Prop := P.lift
    ⟨fun A B => s ≤ (clusterAtoms G k A : ℝ) ∧ s ≤ (clusterAtoms G k B : ℝ),
      fun _ _ => propext and_comm⟩
  have hlarge {e : E} {P : Sym2 (Quotient π)} (hP : P ∈ π.classPairs) (he : G.Crosses π e P) :
      large P ↔ IsCandidate G s e k := by
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    have hxy : ¬π x y := mt Quotient.sound (Setoid.mk_mem_classPairs.1 hP)
    constructor
    · intro h
      refine ⟨⟨x, hx, y, hy, hxy⟩, ?_⟩
      intro z hz
      rcases hG.eq_or_eq_of_mem hx hy (fun h => hxy (h ▸ π.refl' _)) hz with rfl | rfl
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h.2 x hx, h.2 y hy⟩
  have hsum := hG.sum_crossingRate_mul r π fun P => if large P then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at hsum
  change (∑ P ∈ π.classPairs, if large P then G.crossingRate r π P else 0) = _
  rw [hsum, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : ∃ P ∈ π.classPairs, G.Crosses π e P
  · rw [dite_eq_left h, hlarge h.choose_spec.1 h.choose_spec.2, mul_ite, mul_one, mul_zero]
  · rw [dite_eq_right h]
    have he : ¬IsCandidate G s e k := fun he => h ((G.exists_crosses_iff π e).2 he.1)
    rw [ite_eq_right he, mul_zero]

open Classical in
private theorem pairMoment_le_crossingTailSum (hr : ∀ e, 0 ≤ r e) {t m n s : ℝ}
    (ht : 0 < t) (hexp : Real.exp m = t * Real.exp (-10) * Real.exp n) (k₁ k : E → ℕ) :
    let C := univ.filter fun e => IsCandidate G s e k₁
    t ^ 2 * pairMoment G r n s k₁ k ≤
      crossingTailSum (G.comp (Subtype.val : C → E)) (fun e => t * r e) m
        (G.conn (openOfCount k)) := by
  intro C
  let π := G.conn (openOfCount k)
  rw [pairMoment, mul_sum]
  refine sum_le_sum fun P _ => ?_
  have hrate : (G.comp (Subtype.val : C → E)).crossingRate (fun e => t * r e) π P =
      t * (candFrac G r s k₁ k P * G.crossingRate r π P) := by
    rw [G.crossingRate_subtype (fun e => t * r e) C, candFrac_mul_rate hr, mul_sum]
    unfold C
    rw [filter_filter]
    exact sum_congr (filter_congr fun _ _ => and_comm) fun _ _ => rfl
  rw [hrate]
  split
  · next h =>
      have hcut : Real.exp m ≤ t * (candFrac G r s k₁ k P * G.crossingRate r π P) := by
        rw [hexp, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h.2 h.1 (Real.exp_pos _).le
          (candFrac_nonneg hr G s k₁ k P)) ht.le
      rw [ite_eq_left hcut, ← mul_pow]
  · rw [mul_zero]
    exact ite_nonneg (sq_nonneg _) le_rfl

private theorem poissonExp_mono_of_nonneg {t : ℝ} (ht : 0 ≤ t) (hr : ∀ e, 0 ≤ r e)
    {f g : (E → ℕ) → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : PolyGrowth g) (h : ∀ k, f k ≤ g k) :
    poissonExp t r f ≤ poissonExp t r g := by
  refine poissonExp_mono ht hr ?_ hg h
  obtain ⟨c, d, hc, hb⟩ := hg
  refine ⟨c, d, hc, fun k => ?_⟩
  rw [abs_of_nonneg (hf k)]
  exact (h k).trans ((le_abs_self _).trans (hb k))

private theorem poissonExp_le_const {t A : ℝ} (ht : 0 ≤ t) (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : ∀ k, 0 ≤ f k) (h : ∀ k, f k ≤ A) : poissonExp t r f ≤ A := by
  have hg := polyGrowth_of_bdd (f := fun _ : E → ℕ => A) (abs_nonneg A) fun _ => le_rfl
  exact (poissonExp_mono_of_nonneg ht hr hf hg h).trans_eq (poissonExp_const t r A)

open Classical in
private theorem poissonExp_pairMoment_le {M B t m n s : ℝ} (hB : IsTailBound.{u, v} M B)
    (hB₀ : 0 ≤ B) (hG : G.IsBond) (hr : ∀ e, 0 < r e) (hM : ∑ e, r e ≤ M)
    (ht : 0 < t) (ht' : t ≤ 1) (hm : 0 < m) (hexp : Real.exp m = t * Real.exp (-10) * Real.exp n)
    (k₁ : E → ℕ) :
    poissonExp t r (fun k => pairMoment G r n s k₁ (k₁ + k)) ≤
      B / (t * crossingTailPsi m) * ∑ e with IsCandidate G s e k₁, r e := by
  let C := univ.filter fun e => IsCandidate G s e k₁
  let F := fun k => crossingTailSum (G.comp (Subtype.val : C → E)) (fun e => t * r e) m
    (G.conn (openOfCount (k₁ + k)))
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  have hF : PolyGrowth F := polyGrowth_crossingTailSum _ _ _ _
  apply (mul_le_mul_iff_right₀ (pow_pos ht 2)).1
  have hscale (x : ℝ) : t ^ 2 * (B / (t * crossingTailPsi m) * x) =
      (t * x) * (B / crossingTailPsi m) := by
    rw [div_mul_eq_div_div_swap, sq, mul_assoc, ← mul_assoc t (B / crossingTailPsi m / t),
      mul_div_cancel₀ _ ht.ne', mul_comm (B / crossingTailPsi m), mul_assoc]
  rw [hscale, ← poissonExp_const_mul]
  refine (poissonExp_mono_of_nonneg ht.le hr₀
    (fun k => mul_nonneg (sq_nonneg _) (pairMoment_mem hG hr₀ n s k₁ (k₁ + k)).1) hF
    (fun k => pairMoment_le_crossingTailSum hr₀ ht hexp k₁ (k₁ + k))).trans ?_
  rw [← poissonExp_piecewise C ht.le hr₀ hF]
  refine poissonExp_le_const ht.le hr₀ (fun _ => poissonExp_nonneg ht.le hr₀ fun _ =>
    crossingTailSum_nonneg ..) ?_
  intro a
  have hsplit (k : E → ℕ) : k₁ + C.piecewise k a =
      k₁ + C.piecewise (0 : E → ℕ) a + C.piecewise k 0 := by
    funext e
    by_cases he : e ∈ C <;> simp [piecewise, he]
  simpa only [F, ← hsplit] using
    hB.poissonExp_child_le hB₀ hG hr hM ht ht' hm C (k₁ + C.piecewise (0 : E → ℕ) a)

/-- The contribution of full pairs passing the rate and candidate-fraction tests is bounded
by the uniform tail bound times the expected candidate rate, at the shifted level. -/
theorem child_network_upper_bound {Mstar B : ℝ} (hB_ub : IsTailBound.{u, v} Mstar B)
    {G : Network V E} {r : E → ℝ}
    (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e)
    (hM_le : ∑ e, r e ≤ Mstar) {n L s : ℝ} (hL0 : 0 < L) (hnL : 0 < n - L - 10) :
    poissonExp (1 - Real.exp (-L)) r (fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
        pairMoment G r n s k₁ (k₁ + k₂)) ≤
      B * candidateRate G r (1 - Real.exp (-L)) s /
        (Real.exp (-L) * crossingTailPsi (n - L - 10)) := by
  classical
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  have ht := Real.exp_pos (-L)
  have ht' := Real.exp_le_one_iff.2 (neg_nonpos.2 hL0.le)
  have hexp : Real.exp (n - L - 10) = Real.exp (-L) * Real.exp (-10) * Real.exp n := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hM := sum_nonneg (s := univ) fun e _ => hr₀ e
  have hB₀ : 0 ≤ B := by
    refine le_trans ?_ (hB_ub G r hG hG2 hr hM_le 0 le_rfl)
    rw [crossingTailPsi_zero, one_mul, normTailMoment, ite_eq_left (le_refl (0 : ℝ))]
    split
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 hM) (bernExp_nonneg (isBias_rateBias hr₀) fun _ =>
        sum_nonneg fun _ _ => sq_nonneg _)
  have hpg := polyGrowth_of_bdd (f := fun k => ∑ e with IsCandidate G s e k, r e) hM
    fun k => by
      rw [abs_of_nonneg (sum_nonneg fun e _ => hr₀ e)]
      exact sum_le_univ_sum_of_nonneg hr₀
  rw [candidateRate_eq_poissonExp_sum hG, ← div_mul_eq_mul_div, ← poissonExp_const_mul]
  have hle := poissonExp_pairMoment_le (s := s) hB_ub hB₀ hG hr hM_le ht ht' hnL hexp
  have hg := hpg.const_mul (B / (Real.exp (-L) * crossingTailPsi (n - L - 10)))
  exact poissonExp_mono_of_nonneg (sub_nonneg.2 ht') hr₀ (fun k₁ =>
    poissonExp_nonneg ht.le hr₀ fun k₂ => (pairMoment_mem hG hr₀ n s k₁ (k₁ + k₂)).1) hg hle

end Percolation.CrossingRate
