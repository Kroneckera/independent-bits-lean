/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.FirstBound
public import Percolation.Network.OfSimpleGraph

/-!
# The largest cluster in expanders

* `tendsto_iSup_bernCov_nthMass_one`: let `G_n` be bond networks with vertex weights of sum `1`. If
  for every choice of common biases `p_n ∈ [0, 1]` the second largest cluster tends to `0` in
  probability, then the variance of the mass of the largest cluster tends to `0` uniformly in the
  common bias.
* `ExpanderUniqueness`: the theorem of Alon, Benjamini and Stacey (Percolation on finite graphs and
  isoperimetric inequalities, Ann. Probab. 32 (2004), Theorem 2.1) as a proposition: in expanders of
  bounded degree whose sizes tend to infinity, two clusters with a positive fraction of the vertices
  do not occur. It is quoted here and not proved.
* `ExpanderUniqueness.tendsto_iSup_bernCov`: under that proposition, `sup_p Var_p L₁ → 0` for such a
  family of expanders, where `L₁` is the fraction of the vertices in the largest cluster.

See `GUIDE.md` §8.5 and the chapter on unique giants of *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace Percolation

/-- The supremum of the variance over homogeneous biases is controlled by the
supremum of the mean second mass over the same interval. -/
theorem Network.IsBond.iSup_bernCov_nthMass_one_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Network V E} (hG : G.IsBond) {w : V → ℝ} (hw : IsProbWeight w) :
    (⨆ p : Set.Icc (0 : ℝ) 1, bernCov (fun _ => (p : ℝ))
      (fun ω => (G.conn ω).nthMass w 1) fun ω => (G.conn ω).nthMass w 1) ≤
      800 * ⨆ p : Set.Icc (0 : ℝ) 1, bernExp (fun _ => (p : ℝ))
        fun ω => (G.conn ω).nthMass w 2 := by
  have hb : BddAbove (Set.range fun p : Set.Icc (0 : ℝ) 1 =>
      bernExp (fun _ => (p : ℝ)) fun ω => (G.conn ω).nthMass w 2) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine (bernExp_mono (p := fun _ : E => (p : ℝ)) (fun _ => p.property) fun ω => ?_).trans_eq
      (bernExp_const _ 1)
    exact (sub_le_self _ (Setoid.topMass_nonneg _)).trans
      ((Setoid.topMass_le_sum hw.nonneg _).trans_eq hw.sum_eq_one)
  refine ciSup_le fun p => (hG.bernCov_nthMass_one_le (fun _ => p.property) hw).trans ?_
  exact mul_le_mul_of_nonneg_left (le_ciSup hb p) (by norm_num)

/-- **Uniqueness at every bias gives concentration, uniformly in the bias.** If for all common
biases `p_n ∈ [0, 1]` the probability that the second largest cluster has mass at least `c` tends to
`0`, for each `c > 0`, then `sup_p Var_p L₁ → 0`. -/
theorem tendsto_iSup_bernCov_nthMass_one {V E : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)] {G : ∀ n, Network (V n) (E n)}
    (hG : ∀ n, (G n).IsBond) {w : ∀ n, V n → ℝ} (hw : ∀ᶠ n in atTop, IsProbWeight (w n))
    (h2 : ∀ p : ℕ → Set.Icc (0 : ℝ) 1, ∀ c > 0, Tendsto (fun n =>
      bernProb (fun _ => (p n : ℝ)) {ω | c ≤ ((G n).conn ω).nthMass (w n) 2}) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : Set.Icc (0 : ℝ) 1, bernCov (fun _ => (p : ℝ))
      (fun ω => ((G n).conn ω).nthMass (w n) 1) fun ω => ((G n).conn ω).nthMass (w n) 1) atTop
      (𝓝 0) := by
  set v : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n p => bernCov (fun _ => (p : ℝ))
    (fun ω => ((G n).conn ω).nthMass (w n) 1) fun ω => ((G n).conn ω).nthMass (w n) 1 with hv
  have hbias (p : Set.Icc (0 : ℝ) 1) (n : ℕ) : IsBias fun _ : E n => (p : ℝ) := fun _ => p.property
  have hv0 (n : ℕ) (p : Set.Icc (0 : ℝ) 1) : 0 ≤ v n p := bernCov_self_nonneg (hbias p n) _
  -- a bias at which the variance is nearly the largest
  have hex (n : ℕ) : ∃ p, ⨆ q, v n q ≤ v n p + 1 / ((n : ℝ) + 1) := by
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup
      (sub_lt_self (⨆ q, v n q) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨p, by linarith⟩
  choose p hp using hex
  set κ : ℕ → ℝ := fun n =>
    bernExp (fun _ => (p n : ℝ)) fun ω => ((G n).conn ω).nthMass (w n) 2 with hκ
  -- the mean mass of the second cluster tends to zero
  have hκ0 : Tendsto κ atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => hw.mono fun n hn => ha.trans_le
      (bernExp_nonneg (hbias _ n) fun ω => Setoid.nthMass_nonneg hn.nonneg 2), fun ε hε => ?_⟩
    filter_upwards [hw, (h2 p (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (half_pos hε))]
      with n hn hlt
    have hle1 (ω : E n → Bool) : ((G n).conn ω).nthMass (w n) 2 ≤ 1 := by
      have h := Setoid.topMass_le_sum (r := (G n).conn ω) hn.nonneg 2
      rw [hn.sum_eq_one] at h
      rw [Setoid.nthMass]
      linarith [Setoid.topMass_nonneg (r := (G n).conn ω) (w := w n) 1]
    calc κ n ≤ bernExp (fun _ => (p n : ℝ)) (fun ω =>
          ε / 2 + {ω | ε / 2 ≤ ((G n).conn ω).nthMass (w n) 2}.indicator 1 ω) :=
          bernExp_mono (hbias _ n) fun ω => by
            by_cases h : ε / 2 ≤ ((G n).conn ω).nthMass (w n) 2
            · rw [Set.indicator_of_mem (by exact h), Pi.one_apply]
              linarith [hle1 ω]
            · rw [Set.indicator_of_notMem (by exact h), add_zero]
              exact (not_le.1 h).le
      _ = ε / 2 + bernProb (fun _ => (p n : ℝ)) {ω | ε / 2 ≤ ((G n).conn ω).nthMass (w n) 2} := by
          rw [bernExp_add, bernExp_const, bernProb]
      _ < ε := by linarith
  have hlim : Tendsto (fun n => 800 * κ n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (hκ0.const_mul 800).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun n => Real.iSup_nonneg (hv0 n)) ?_ hlim
  filter_upwards [hw] with n hn
  exact (hp n).trans (add_le_add ((hG n).bernCov_nthMass_one_le (hbias _ n) hn) le_rfl)

/-- Every set `W` of at most half of the vertices has at least `ι |W|` neighbours outside `W`. -/
def IsExpander {V : Type*} [Fintype V] (H : SimpleGraph V) (ι : ℝ) : Prop :=
  ∀ W : Finset V, 2 * #W ≤ Fintype.card V →
    ι * #W ≤ ({v | v ∉ W ∧ ∃ u ∈ W, H.Adj u v} : Set V).ncard

/-- The fraction of the vertices in the `k`-th largest open cluster of a simple graph. -/
noncomputable def clusterFraction {N : ℕ} (H : SimpleGraph (Fin N)) (k : ℕ)
    (ω : H.edgeSet → Bool) : ℝ :=
  ((edgeNetwork H).conn ω).nthMass (fun _ => (N : ℝ)⁻¹) k

open Classical in
/-- **The uniqueness theorem of Alon, Benjamini and Stacey**, as a proposition. Let `H_n` be
`ι`-expanders, `ι > 0`, with `N_n → ∞` vertices and all degrees at most `d`. Then for all
`p_n ∈ [0, 1]` and `c > 0` the probability that at least two clusters contain a fraction `c` or more
of the vertices, that is, `L₂ ≥ c`, tends to `0`. -/
def ExpanderUniqueness : Prop :=
  ∀ (d : ℕ) (ι : ℝ), 0 < ι → ∀ (N : ℕ → ℕ) (H : ∀ n, SimpleGraph (Fin (N n))),
    Tendsto N atTop atTop → (∀ n v, (H n).degree v ≤ d) → (∀ n, IsExpander (H n) ι) →
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1, ∀ c > 0, Tendsto (fun n =>
        bernProb (fun _ => (p n : ℝ)) {ω | c ≤ clusterFraction (H n) 2 ω}) atTop (𝓝 0)

open Classical in
/-- **The largest cluster in expanders is nearly the same in every experiment.** Under the
uniqueness theorem of Alon, Benjamini and Stacey: in expanders of bounded degree whose numbers of
vertices tend to infinity, `sup_p Var_p L₁ → 0`, where `L₁` is the fraction of the vertices in the
largest cluster and `p` is the common probability of the edges. -/
theorem ExpanderUniqueness.tendsto_iSup_bernCov (h : ExpanderUniqueness) {d : ℕ} {ι : ℝ}
    (hι : 0 < ι) {N : ℕ → ℕ} {H : ∀ n, SimpleGraph (Fin (N n))} (hN : Tendsto N atTop atTop)
    (hd : ∀ n v, (H n).degree v ≤ d) (hH : ∀ n, IsExpander (H n) ι) :
    Tendsto (fun n => ⨆ p : Set.Icc (0 : ℝ) 1, bernCov (fun _ => (p : ℝ))
      (clusterFraction (H n) 1) (clusterFraction (H n) 1)) atTop (𝓝 0) := by
  refine tendsto_iSup_bernCov_nthMass_one (G := fun n => edgeNetwork (H n))
    (w := fun n _ => (N n : ℝ)⁻¹) (fun n => ?_) ?_ (h d ι hι N H hN hd hH)
  · exact Network.isBond_ofBonds _
  · filter_upwards [hN.eventually_ne_atTop 0] with n hn
    refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)]

end Percolation
