/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Normed
public import Percolation.FourPoint.FairRestriction
public import Percolation.Influence.FairEdges
public import Percolation.Network.Substitution

/-!
# The norm of the influences on a connection

Source: *Monotone Functions of Independent Bits*, the chapter on the influences of a connection.

Suppose that in every bond network the influences of `m` fair edges on a connection sum to at most
`C m ^ γ`, where `0 ≤ γ < 1`. Then the constant disappears, and the bound holds for a norm: in every
bond network, if the edges of `S` are fair, the others have any probabilities, `P` is the
probability of the connection and `q = 1 / (1 - γ)`,

`(∑_{e ∈ S} Iₑ ^ q) ^ (1 / q) ≤ 2 max (P, 1 - P)` and
`∑_{e ∈ S} Iₑ ≤ 2 max (P, 1 - P) |S| ^ γ`.

Two additional edges make the connection fair and divide all influences by `2 max (P, 1 - P)`. The
balanced network is substituted into its own edges `n` times. The result has a fair edge for every
word of length `n` over `S`, with the product of the influences of the letters. The hypothesis is
applied to the words with given numbers of letters, of which there are at most `(n + 1) ^ |S|`
kinds, and `n → ∞`.

* `FairInfluenceBound.sum_influence_rpow_le`, `FairInfluenceBound.sum_influence_le_mul_rpow`: the
  two bounds.
* `Network.IsBond.sum_influence_rpow_le`, `Network.IsBond.sum_influence_le_two_mul_max_mul_rpow`:
  the unconditional bounds with `γ = 1/2 - 10 ^ (-6)`.
-/

@[expose] public section

open BernoulliCube Filter Finset Topology

namespace Percolation

/-- **Fair edges among others.** If `FairInfluenceBound M` holds, the influences of a nonempty set
`S` of fair edges of a bond network, whose other edges have any probabilities, sum to at most
`M |S|`. -/
theorem FairInfluenceBound.sum_influence_le_of_fair {M : ℕ → ℝ} (hM : FairInfluenceBound M)
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) (hne : S.Nonempty)
    (x y : V) : ∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ M #S :=
  sum_influence_le_of_forall_pinned hp hS _ fun _ hq hR =>
    hM.sum_influence_le hG hq x y hne.card_pos (card_le_card hR.le)

/-! ### Relabelling of the edges -/

namespace Network

variable {V E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Relabelling the hyperedges does not change the probability of a connection. -/
theorem bernProb_conn_comp (G : Network V E) (e : E' ≃ E) (p : E → ℝ) (a b : V) :
    bernProb (p ∘ e) {ω | (G.comp e).conn ω a b} = bernProb p {ω | G.conn ω a b} := by
  rw [← bernProb_comp_equiv]
  exact congrArg _ (Set.ext fun ω => iff_of_eq (congrArg (fun r : Setoid V => r a b)
    (G.conn_comp e ω)))

/-- Relabelling the hyperedges relabels the influences on a connection. -/
theorem influence_conn_comp (G : Network V E) (e : E' ≃ E) (p : E → ℝ) (a b : V) (i : E') :
    influence (p ∘ e) ({ω | (G.comp e).conn ω a b}.indicator 1) i =
      influence p ({ω | G.conn ω a b}.indicator 1) (e i) := by
  rw [← influence_comp_equiv e p]
  congr 1
  funext ω
  have h : (G.comp e).conn ω = G.conn fun i => ω (e.symm i) := by
    rw [← G.conn_comp e]
    congr 1
    funext i
    simp
  exact congrArg (fun r : Setoid V => ({r : Setoid V | r a b}.indicator 1 r : ℝ)) h

end Network

/-! ### Balancing -/

section Balance

/-- The network in which a pair of points is balanced: an edge between `0` and `1`, parallel to the
edge that will be replaced, and an edge between `1` and `2`. -/
private def balanceNet : Network (Fin 3) (Bool ⊕ Unit) where
  members := Sum.elim (fun b => if b then {1, 2} else {0, 1}) fun _ => {0, 1}

/-- The probabilities `c` and `s` of the two additional edges, and the probability `t` of the edge
that will be replaced. -/
private def balanceBias (c s t : ℝ) : Bool ⊕ Unit → ℝ :=
  Sum.elim (fun b => if b then s else c) fun _ => t

private theorem isBond_balanceNet : balanceNet.IsBond := by
  rintro ((_ | _) | _) <;> simp [balanceNet]

private theorem conn_balanceNet (ω : Bool ⊕ Unit → Bool) :
    balanceNet.conn ω 0 2 ↔
      (ω (.inl false) = true ∨ ω (.inr ()) = true) ∧ ω (.inl true) = true := by
  constructor
  · intro h
    by_contra hω
    rw [not_and_or, not_or] at hω
    rcases hω with ⟨h0, h1⟩ | h0
    · have hle : balanceNet.conn ω ≤ Setoid.ker fun v : Fin 3 => v = 0 := by
        refine Setoid.eqvGen_le ?_
        rintro v w ⟨(_ | _) | _, he, hv, hw⟩
        · exact absurd he h0
        · simp only [balanceNet, Sum.elim_inl, ite_true, mem_insert, mem_singleton] at hv hw
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [Setoid.ker_def]
        · exact absurd he h1
      simpa [Setoid.ker_def] using hle h
    · have hle : balanceNet.conn ω ≤ Setoid.ker fun v : Fin 3 => v = 2 := by
        refine Setoid.eqvGen_le ?_
        rintro v w ⟨(_ | _) | _, he, hv, hw⟩
        · simp only [balanceNet, Sum.elim_inl, Bool.false_eq_true, ite_false, mem_insert,
            mem_singleton] at hv hw
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [Setoid.ker_def]
        · exact absurd he h0
        · simp only [balanceNet, Sum.elim_inr, mem_insert, mem_singleton] at hv hw
          rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [Setoid.ker_def]
      simpa [Setoid.ker_def] using hle h
  · rintro ⟨h0, h1⟩
    refine (balanceNet.conn ω).trans' (y := 1) ?_
      (.rel _ _ ⟨.inl true, h1, by simp [balanceNet], by simp [balanceNet]⟩)
    rcases h0 with h0 | h0
    · exact .rel _ _ ⟨.inl false, h0, by simp [balanceNet], by simp [balanceNet]⟩
    · exact .rel _ _ ⟨.inr (), h0, by simp [balanceNet], by simp [balanceNet]⟩

/-- The two points are joined with probability `s (1 - (1 - c) (1 - t))`, if the edges of the
network have the probabilities `c`, `s` and `t`. -/
private theorem bernProb_balanceNet (c s t : ℝ) :
    bernProb (balanceBias c s t) {ω | balanceNet.conn ω 0 2} =
      s * (1 - (1 - c) * (1 - t)) := by
  let g₁ : Bool ⊕ Unit → Bool → ℝ :=
    Sum.elim (fun b z => if b then bitInd z else 1) fun _ _ => 1
  let g₂ : Bool ⊕ Unit → Bool → ℝ :=
    Sum.elim (fun b z => if b then bitInd z else 1 - bitInd z) fun _ z => 1 - bitInd z
  have h : ({ω | balanceNet.conn ω 0 2}.indicator 1 : (Bool ⊕ Unit → Bool) → ℝ) = fun ω =>
      ∏ i, g₁ i (ω i) - ∏ i, g₂ i (ω i) := by
    funext ω
    simp only [g₁, g₂, Set.indicator_apply, Set.mem_ofPred_eq, conn_balanceNet, Pi.one_apply,
      Fintype.prod_sum_type, Fintype.prod_bool, univ_unique, prod_singleton, Sum.elim_inl,
      Sum.elim_inr, PUnit.default_eq_unit]
    cases ω (.inl false) <;> cases ω (.inl true) <;> cases ω (.inr ()) <;> simp
  rw [bernProb_def, h, bernExp_sub, bernExp_prod_apply, bernExp_prod_apply]
  simp only [g₁, g₂, balanceBias, Fintype.prod_sum_type, Fintype.prod_bool, univ_unique,
    prod_singleton, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, bitInd]
  ring

private theorem influence_balanceNet (c s t : ℝ) :
    influence (balanceBias c s t)
      ({ω | balanceNet.conn ω 0 2}.indicator 1) (.inr ()) = s * (1 - c) := by
  have key (r : ℝ) := bernExp_update_bias_eq (balanceBias c s t)
    ({ω | balanceNet.conn ω 0 2}.indicator 1) (.inr ()) r
  have hu (r : ℝ) : Function.update (balanceBias c s t) (.inr ()) r = balanceBias c s r := by
    funext i
    rcases i with b | u <;> simp [balanceBias]
  simp only [hu, ← bernProb_def, bernProb_balanceNet] at key
  linear_combination key 0 - key 1

/-- For every probability `P` the two additional edges can be given probabilities that make the
connection fair and divide the influences by `2 max (P, 1 - P)`. -/
private theorem exists_balance (P : ℝ) :
    ∃ c s : ℝ, (0 ≤ c ∧ c ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧ s * (1 - (1 - c) * (1 - P)) = 1 / 2 ∧
      s * (1 - c) = (2 * max P (1 - P))⁻¹ := by
  rcases le_total (1 - P) P with h | h
  · have hP : 0 < P := by linarith
    refine ⟨0, (2 * P)⁻¹, ⟨le_rfl, zero_le_one⟩,
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_, ?_⟩
    · field_simp; ring
    · rw [max_eq_left h]; ring
  · have hP : 0 < 1 - P := by linarith
    refine ⟨1 - (2 * (1 - P))⁻¹, 1, ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith)),
      sub_le_self _ (by positivity)⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · field_simp; ring
    · rw [max_eq_right h]; ring

end Balance

/-! ### The balanced network is substituted into itself -/

section Iterate

variable {V E K : Type} [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype K]
  [DecidableEq K]

/-- **Iterated substitution.** Let the edges `K` of a bond network be fair, and let the vertices `a`
and `b` be joined with probability `1 / 2`. For every `n` some bond network has a pair of vertices
that is joined with probability `1 / 2` and a fair edge for every word of `n` letters in `K`, whose
influence on this pair is the product of the influences of the letters on `a` and `b`. -/
private theorem exists_iterate {G : Network V (E ⊕ K)} (hb : G.IsBond) {x y : K → V}
    (hG : ∀ k, G.members (.inr k) = {x k, y k}) {p : E ⊕ K → ℝ} (hp : IsBias p)
    (hK : ∀ k, p (.inr k) = 1 / 2) {a b : V} (hab : a ≠ b)
    (hP : bernProb p {ω | G.conn ω a b} = 1 / 2) (n : ℕ) :
    ∃ (W F : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype F) (_ : DecidableEq F)
      (N : Network W F) (r : F → ℝ) (u v : W) (j : (Fin n → K) ↪ F), N.IsBond ∧ u ≠ v ∧ IsBias r ∧
        bernProb r {ω | N.conn ω u v} = 1 / 2 ∧ ∀ w, r (j w) = 1 / 2 ∧
          influence r ({ω | N.conn ω u v}.indicator 1) (j w) =
            ∏ i, influence p ({ω | G.conn ω a b}.indicator 1) (.inr (w i)) := by
  have := Fintype.ofFinite V
  induction n with
  | zero =>
    -- a single fair edge
    have hconn (ω : Unit → Bool) :
        (⟨fun _ => univ⟩ : Network Bool Unit).conn ω false true ↔ ω () = true := by
      refine ⟨fun h => ?_, fun h => .rel _ _ ⟨(), h, mem_univ _, mem_univ _⟩⟩
      by_contra hω
      have hle : (⟨fun _ => univ⟩ : Network Bool Unit).conn ω ≤ ⊥ :=
        Setoid.eqvGen_le fun _ _ ⟨_, he, _⟩ => absurd he hω
      simpa [Setoid.bot_def] using hle h
    refine ⟨Bool, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨fun _ => univ⟩, fun _ => 1 / 2, false, true,
      ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩,
      fun _ => by simp, by decide, fun _ => by norm_num, ?_, fun w => ⟨rfl, ?_⟩⟩
    · simp only [hconn]
      exact (bernExp_ite_one _ fun ω : Unit → Bool => ω () = true).symm.trans (bernExp_bit _ ())
    · rw [Fin.prod_univ_zero, influence]
      refine (bernExp_congr _ fun ω => ?_).trans (bernExp_const (fun _ : Unit => (1 / 2 : ℝ)) 1)
      simp [coordDeriv_apply, hconn]
  | succ n ih =>
    obtain ⟨W, F, _, _, _, _, N, r, u, v, j, hN, huv, hr, hPr, hj⟩ := ih
    have hbias : (Sum.elim (fun e => p (.inl e)) fun _ : K =>
        bernProb r {η | N.conn η u v}) = p := by
      funext i
      rcases i with e | k
      · rfl
      · rw [Sum.elim_inr, hPr, hK]
    refine ⟨V ⊕ K × W, E ⊕ K × F, inferInstance, inferInstance, inferInstance, inferInstance,
      G.substitute x y (fun _ => N) (fun _ => u) (fun _ => v),
      Sum.elim (fun e => p (.inl e)) fun f => r f.2, .inl a, .inl b,
      ⟨fun w => .inr (w 0, j (Fin.tail w)), fun w w' h => ?_⟩,
      Network.isBond_substitute hb fun _ => hN, fun h => hab (Sum.inl_injective h),
      Sum.forall.2 ⟨fun e => hp _, fun f => hr _⟩, ?_, fun w => ⟨(hj _).1, ?_⟩⟩
    · obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w']
      exact congrArg₂ _ h0 (j.injective h1)
    · rw [Network.bernProb_conn_substitute hG fun _ => huv]
      simp only [Sum.elim_inl, Sum.elim_inr, hbias, hP]
    · refine (Network.influence_substitute hG (fun _ => huv) _ a b (w 0) _).trans ?_
      simp only [Sum.elim_inl, Sum.elim_inr, hbias, (hj _).2, Fin.prod_univ_succ]
      rfl

/-- **The balanced case**: the powers of the influences of the fair edges sum to at most `1`. -/
private theorem sum_influence_rpow_le_one {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ1 : γ < 1)
    {G : Network V (E ⊕ K)} (hb : G.IsBond) {x y : K → V}
    (hG : ∀ k, G.members (.inr k) = {x k, y k}) {p : E ⊕ K → ℝ} (hp : IsBias p)
    (hK : ∀ k, p (.inr k) = 1 / 2) {a b : V} (hab : a ≠ b)
    (hP : bernProb p {ω | G.conn ω a b} = 1 / 2) :
    ∑ k, influence p ({ω | G.conn ω a b}.indicator 1) (.inr k) ^ (1 - γ)⁻¹ ≤ 1 := by
  set I := fun k => influence p ({ω | G.conn ω a b}.indicator 1) (.inr k) with hI
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  have hI0 (k : K) : 0 ≤ I k :=
    influence_nonneg hp (G.isUpperSet_setOf_conn a b).monotone_indicator_one _
  have hC : 0 ≤ C := (sum_nonneg fun e _ => Fin.elim0 e).trans <| by
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using
      hM 1 0 ⟨Fin.elim0⟩ Fin.elim0 (fun e => e.elim0) (fun e => e.elim0) 0 0 1 le_rfl
      ((card_le_univ _).trans (by simp))
  -- the words of `n` letters, sorted by the number of times that every letter occurs
  have key (n : ℕ) : (∑ k, I k ^ (1 - γ)⁻¹) ^ n ≤
      (n + 1 : ℝ) ^ Fintype.card K * C ^ (1 - γ)⁻¹ := by
    obtain ⟨W, F, _, _, _, _, N, r, u, v, j, hN, -, hr, -, hj⟩ :=
      exists_iterate hb hG hp hK hab hP n
    let θ (w : Fin n → K) (k : K) : Fin (n + 1) :=
      ⟨#{i | w i = k}, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩
    have hprod (w : Fin n → K) : ∏ i, I (w i) = ∏ k, I k ^ (θ w k : ℕ) := by
      rw [← prod_fiberwise univ w]
      refine prod_congr rfl fun k _ => ?_
      rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
    rw [Fintype.sum_pow, ← sum_fiberwise univ θ]
    refine (sum_le_card_nsmul _ _ (C ^ (1 - γ)⁻¹) fun τ _ => ?_).trans_eq (by simp)
    set T := ({w | θ w = τ} : Finset (Fin n → K)) with hT
    rcases T.eq_empty_or_nonempty with h0 | hne
    · rw [h0, sum_empty]
      exact Real.rpow_nonneg hC _
    set β := ∏ k, I k ^ (τ k : ℕ)
    have hβ : 0 ≤ β := prod_nonneg fun k _ => pow_nonneg (hI0 k) _
    have hval : ∀ w ∈ T, ∏ i, I (w i) = β := fun w hw => by
      rw [hprod, (mem_filter.1 hw).2]
    have h := hM.sum_influence_le_of_fair hN hr (S := T.map j)
      (fun e he => by obtain ⟨w, -, rfl⟩ := mem_map.1 he; exact (hj w).1) hne.map u v
    rw [sum_map, sum_congr rfl fun w hw => ((hj w).2.trans (hval w hw)), sum_const, card_map,
      nsmul_eq_mul] at h
    have hT0 : (0 : ℝ) < #T := by exact_mod_cast hne.card_pos
    have h' : (#T : ℝ) ^ (1 - γ) * β ≤ C := by
      rw [Real.rpow_sub hT0, Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h
    calc ∑ w ∈ T, ∏ i, I (w i) ^ (1 - γ)⁻¹ = #T * β ^ (1 - γ)⁻¹ := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun w hw => by
            rw [Real.finsetProd_rpow _ _ fun i _ => hI0 _, hval w hw]
      _ = ((#T : ℝ) ^ (1 - γ) * β) ^ (1 - γ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) hβ, ← Real.rpow_mul hT0.le, mul_inv_cancel₀ hγ.ne',
            Real.rpow_one]
      _ ≤ C ^ (1 - γ)⁻¹ := Real.rpow_le_rpow (by positivity) h' (inv_nonneg.2 hγ.le)
  by_contra! h1
  set X := ∑ k, I k ^ (1 - γ)⁻¹
  have hX : 0 < X := zero_lt_one.trans h1
  have hlim := ((tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card K) h1).comp
    (tendsto_add_atTop_nat 1)).const_mul (X * C ^ (1 - γ)⁻¹)
  rw [mul_zero] at hlim
  refine absurd (ge_of_tendsto' hlim fun n => ?_) (not_le.2 zero_lt_one)
  rw [Function.comp_apply, pow_succ, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  calc X ^ n * X ≤ (n + 1 : ℝ) ^ Fintype.card K * C ^ (1 - γ)⁻¹ * X := by gcongr; exact key n
    _ = _ := by push_cast; ring

/-- **Balancing**: the powers of the influences of the fair edges `K` sum to at most the power of
`2 max (P, 1 - P)`, where `P` is the probability of the connection. -/
private theorem sum_influence_rpow_le_max {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ1 : γ < 1)
    {G : Network V (E ⊕ K)} (hb : G.IsBond) {x y : K → V}
    (hG : ∀ k, G.members (.inr k) = {x k, y k}) {p : E ⊕ K → ℝ} (hp : IsBias p)
    (hK : ∀ k, p (.inr k) = 1 / 2) (a b : V) :
    ∑ k, influence p ({ω | G.conn ω a b}.indicator 1) (.inr k) ^ (1 - γ)⁻¹ ≤
      (2 * max (bernProb p {ω | G.conn ω a b}) (1 - bernProb p {ω | G.conn ω a b})) ^
        (1 - γ)⁻¹ := by
  set P := bernProb p {ω | G.conn ω a b} with hP
  have hγ : 0 < (1 - γ)⁻¹ := inv_pos.2 (sub_pos.2 hγ1)
  have hm : 0 < 2 * max P (1 - P) := by
    have := le_max_left P (1 - P)
    have := le_max_right P (1 - P)
    linarith
  rcases eq_or_ne a b with rfl | hab
  · have h0 (k : K) : influence p ({ω | G.conn ω a a}.indicator 1) (.inr k) = 0 :=
      (bernExp_congr p fun ω => by
        simp [coordDeriv_apply]).trans (bernExp_const p 0)
    simp only [h0, Real.zero_rpow hγ.ne', sum_const_zero]
    positivity
  obtain ⟨c, s, hc, hs, hbal, hfac⟩ := exists_balance P
  -- the balanced network, with its edges relabelled
  let δ : (Bool ⊕ E) ⊕ K ≃ Bool ⊕ Unit × (E ⊕ K) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (.refl _) (Equiv.punitProd _).symm)
  let H := balanceNet.substitute (fun _ => 0) (fun _ => 1) (fun _ => G) (fun _ => a) (fun _ => b)
  let r : Bool ⊕ Unit × (E ⊕ K) → ℝ :=
    Sum.elim (fun e => balanceBias c s P (.inl e)) fun f => p f.2
  have hr : IsBias r :=
    Sum.forall.2 ⟨fun e => by cases e <;> simpa [r, balanceBias], fun f => hp _⟩
  have hbias : (Sum.elim (fun e => r (.inl e)) fun _ : Unit =>
      bernProb (fun f => p f) {η | G.conn η a b}) = balanceBias c s P := by
    funext i
    rcases i with e | u <;> simp [r, balanceBias, hP]
  have hI (k : K) : influence (r ∘ δ) ({ω | (H.comp δ).conn ω (.inl 0) (.inl 2)}.indicator 1)
      (.inr k) = (2 * max P (1 - P))⁻¹ * influence p ({ω | G.conn ω a b}.indicator 1) (.inr k) := by
    rw [Network.influence_conn_comp]
    refine (Network.influence_substitute (fun _ => rfl) (fun _ => hab) r 0 2 () (.inr k)).trans ?_
    rw [← hfac, ← influence_balanceNet c s P, ← hbias]
    rfl
  have hP' : bernProb (r ∘ δ) {ω | (H.comp δ).conn ω (.inl 0) (.inl 2)} = 1 / 2 := by
    rw [Network.bernProb_conn_comp]
    refine (Network.bernProb_conn_substitute (fun _ => rfl) (fun _ => hab) r 0 2).trans ?_
    rw [← hbal, ← bernProb_balanceNet, ← hbias]
    rfl
  let φ : V → Fin 3 ⊕ Unit × V :=
    Network.substVertex (fun _ => 0) (fun _ => 1) (fun _ => a) (fun _ => b) ()
  have h := sum_influence_rpow_le_one hM hγ1 (G := H.comp δ) (p := r ∘ δ)
    (x := fun k => φ (x k)) (y := fun k => φ (y k))
    (Network.isBond_comp (Network.isBond_substitute isBond_balanceNet fun _ => hb) δ)
    (fun k => (congrArg (image φ) (hG k)).trans (by rw [image_insert, image_singleton]))
    (fun e => hr _) hK (fun h => by simpa using Sum.inl_injective h) hP'
  have hI0 (k : K) : 0 ≤ influence p ({ω | G.conn ω a b}.indicator 1) (.inr k) :=
    influence_nonneg hp (G.isUpperSet_setOf_conn a b).monotone_indicator_one _
  simp only [hI, Real.mul_rpow (inv_nonneg.2 hm.le) (hI0 _), ← mul_sum,
    Real.inv_rpow hm.le] at h
  rwa [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hm _), mul_one] at h

end Iterate

/-! ### The two bounds -/

section Bounds

variable {V E : Type} [Finite V] [Fintype E] [DecidableEq E]

/-- **Constants disappear.** Suppose that in every bond network the influences of `m` fair edges on
a connection sum to at most `C m ^ γ`, where `γ < 1`, and let `q = 1 / (1 - γ)`. If the edges of `S`
are fair in a bond network whose other edges have any probabilities, and `P` is the probability that
`a` and `b` are joined, then `(∑_{e ∈ S} Iₑ ^ q) ^ (1 / q) ≤ 2 max (P, 1 - P)`. -/
theorem FairInfluenceBound.sum_influence_rpow_le {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ1 : γ < 1) {G : Network V E}
    (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2)
    (a b : V) :
    (∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ^ (1 / (1 - γ))) ^ (1 - γ) ≤
      2 * max (bernProb p {ω | G.conn ω a b}) (1 - bernProb p {ω | G.conn ω a b}) := by
  classical
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  set P := bernProb p {ω | G.conn ω a b} with hP
  have hm : 0 ≤ 2 * max P (1 - P) := by
    have := le_max_left P (1 - P)
    have := le_max_right P (1 - P)
    linarith
  set I := fun e => influence p ({ω | G.conn ω a b}.indicator 1) e with hI
  have hI0 (e : E) : 0 ≤ I e :=
    influence_nonneg hp (G.isUpperSet_setOf_conn a b).monotone_indicator_one e
  -- edges without ends have no influence
  set S' := {e ∈ S | (G.members e).Nonempty} with hS'
  have hzero : ∀ e ∈ S, e ∉ S' → I e ^ (1 / (1 - γ)) = 0 := fun e he he' => by
    have hem : G.members e = ∅ := by
      by_contra h
      exact he' (mem_filter.2 ⟨he, ne_empty_iff_nonempty.1 h⟩)
    have hconn (ω : E → Bool) (z : Bool) : G.conn (Function.update ω e z) = G.conn ω := by
      refine Network.conn_congr fun x y => exists_congr fun f => ?_
      rcases eq_or_ne f e with rfl | hf
      · simp [hem]
      · simp [hf]
    have h0 : I e = 0 := (bernExp_congr p fun ω => by
      change {r : Setoid V | r a b}.indicator (1 : Setoid V → ℝ) (G.conn _) -
        {r : Setoid V | r a b}.indicator 1 (G.conn _) = 0
      rw [hconn, hconn, sub_self]).trans (bernExp_const p 0)
    rw [h0, Real.zero_rpow (by positivity)]
  have hends (k : S') : ∃ x : V × V, G.members k = {x.1, x.2} := by
    obtain ⟨x, hx⟩ := (mem_filter.1 k.property).2
    by_cases h : ∃ y ∈ G.members k, x ≠ y
    · obtain ⟨y, hy, hxy⟩ := h
      exact ⟨(x, y), hG.members_eq_pair hx hy hxy⟩
    · push Not at h
      refine ⟨(x, x), ?_⟩
      rw [pair_eq_singleton]
      exact eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => (h y hy).symm⟩
  choose x hx using hends
  let δ : {e // e ∉ S'} ⊕ S' ≃ E := (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S'))
  have h := sum_influence_rpow_le_max hM hγ1 (G := G.comp δ) (p := p ∘ δ)
    (Network.isBond_comp hG δ) (x := fun k => (x k).1) (y := fun k => (x k).2) hx
    (fun e => hp _) (fun k => hS k (mem_filter.1 k.property).1) a b
  simp only [Network.influence_conn_comp, Network.bernProb_conn_comp] at h
  have hsum : ∑ e ∈ S, I e ^ (1 / (1 - γ)) = ∑ k : S', I (δ (.inr k)) ^ (1 - γ)⁻¹ := by
    rw [← sum_subset (filter_subset _ S) hzero, one_div, ← sum_coe_sort]
    rfl
  calc (∑ e ∈ S, I e ^ (1 / (1 - γ))) ^ (1 - γ)
      ≤ ((2 * max P (1 - P)) ^ (1 - γ)⁻¹) ^ (1 - γ) := by
        rw [hsum]
        exact Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (hI0 _) _) h hγ.le
    _ = 2 * max P (1 - P) := Real.rpow_inv_rpow hm hγ.ne'

/-- **Constants disappear**, for the sum: under the same assumptions, with `0 ≤ γ < 1`,
`∑_{e ∈ S} Iₑ ≤ 2 max (P, 1 - P) |S| ^ γ`. -/
theorem FairInfluenceBound.sum_influence_le_mul_rpow {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {S : Finset E}
    (hS : ∀ e ∈ S, p e = 1 / 2) (a b : V) :
    ∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
      2 * max (bernProb p {ω | G.conn ω a b}) (1 - bernProb p {ω | G.conn ω a b}) *
        (#S : ℝ) ^ γ := by
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  set I := fun e => influence p ({ω | G.conn ω a b}.indicator 1) e with hI
  have hI0 (e : E) : 0 ≤ I e :=
    influence_nonneg hp (G.isUpperSet_setOf_conn a b).monotone_indicator_one e
  have hH := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S) (f := I)
    (show 1 ≤ 1 / (1 - γ) by rw [le_div_iff₀ hγ]; linarith) fun e _ => hI0 e
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun e _ => hI0 e) _) hH hγ.le
  rw [one_div, Real.rpow_inv_rpow (sum_nonneg fun e _ => hI0 e) hγ.ne', ← one_div,
    Real.mul_rpow (by positivity) (sum_nonneg fun e _ => Real.rpow_nonneg (hI0 e) _),
    ← Real.rpow_mul (Nat.cast_nonneg _),
    show (1 / (1 - γ) - 1) * (1 - γ) = γ by field_simp; ring, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hM.sum_influence_rpow_le hγ1 hG hp hS a b)
    (by positivity))

namespace Network.IsBond

variable {G : Network V E} {p : E → ℝ} {S : Finset E}

/-- The bound for fair edges in bond networks, as a `FairInfluenceBound`. -/
theorem _root_.Percolation.fairInfluenceBound_three_halves :
    FairInfluenceBound fun m => 3 / 2 * (m : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
  intro k j G p _ hp x y m _ hcard
  have hb : IsBias p := fun e => by rcases hp e with h | h | h <;> rw [h] <;> norm_num
  refine (G.sum_influence_le_three_halves_mul_rpow hb (fun e he => ?_) x y).trans ?_
  · rw [mem_randomEdges] at he
    exact ((hp e).resolve_left he.1).resolve_right he.2
  · dsimp only
    gcongr

/-- **The norm of the influences on a connection.** Let the edges of `S` be fair in a bond network
whose other edges have any probabilities, and let `P` be the probability that `a` and `b` are
joined. With `γ = 1/2 - 10 ^ (-6)` and `q = 1 / (1 - γ) < 2`,
`(∑_{e ∈ S} Iₑ ^ q) ^ (1 / q) ≤ 2 max (P, 1 - P)`. -/
theorem sum_influence_rpow_le (hG : G.IsBond) (hp : IsBias p) (hS : ∀ e ∈ S, p e = 1 / 2)
    (a b : V) :
    (∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ^
        (1 / (1 - (1 / 2 - 1 / 10 ^ 6)) : ℝ)) ^ (1 - (1 / 2 - 1 / 10 ^ 6) : ℝ) ≤
      2 * max (bernProb p {ω | G.conn ω a b}) (1 - bernProb p {ω | G.conn ω a b}) :=
  fairInfluenceBound_three_halves.sum_influence_rpow_le (by norm_num) hG hp hS a b

/-- **The influences of the fair edges on a connection**, for bond networks: under the same
assumptions `∑_{e ∈ S} Iₑ ≤ 2 max (P, 1 - P) |S| ^ (1/2 - 10 ^ (-6))`. -/
theorem sum_influence_le_two_mul_max_mul_rpow (hG : G.IsBond) (hp : IsBias p)
    (hS : ∀ e ∈ S, p e = 1 / 2) (a b : V) :
    ∑ e ∈ S, influence p ({ω | G.conn ω a b}.indicator 1) e ≤
      2 * max (bernProb p {ω | G.conn ω a b}) (1 - bernProb p {ω | G.conn ω a b}) *
        (#S : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) :=
  fairInfluenceBound_three_halves.sum_influence_le_mul_rpow (by norm_num) (by norm_num) hG hp hS a b

end Network.IsBond

end Bounds

end Percolation
