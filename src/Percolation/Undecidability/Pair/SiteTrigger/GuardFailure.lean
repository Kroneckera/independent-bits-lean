/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.ExploreTree
public import Percolation.Undecidability.Pair.SiteTrigger.HitProbability

/-!
# Failure of a guard after a suppressed hit

Conditioning on fewer closed coordinates can only decrease a decreasing observable. We sum the
conditional failure probabilities over the suppressed list. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

/-- Replacing random bits on `S \ S_ord` by `false` can only increase the expectation of an
antitone function (here `1_{¬G_i}`). -/
private theorem condOn_le_condOn_of_subset_false {E : Type*} [Fintype E] [DecidableEq E]
  {p : E → ℝ} (hp : IsBias p)
    {S_ord S : Finset E} (hsub : S_ord ⊆ S) {v : E → Bool}
    (hfalse : ∀ e ∈ S \ S_ord, v e = false) {g : (E → Bool) → ℝ} (hanti : Antitone g) :
    condOn p S_ord g v ≤ condOn p S g v := by
  suffices ∀ (D : Finset E), Disjoint S_ord D → (∀ e ∈ D, v e = false) →
      condOn p S_ord g v ≤ condOn p (S_ord ∪ D) g v by
    have hEq : S_ord ∪ (S \ S_ord) = S := union_sdiff_of_subset hsub
    rw [← hEq]
    exact this (S \ S_ord) disjoint_sdiff_self_right hfalse
  intro D
  induction D using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a D ha ih =>
    intro hdisj hf
    have ha_not : a ∉ S_ord ∪ D := by
      simp only [mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.1 hdisj h (mem_insert_self a D), ha⟩
    have hsub_step := ih (Disjoint.mono_right (subset_insert a D) hdisj)
      (fun e he => hf e (mem_insert_of_mem he))
    have hu : S_ord ∪ insert a D = insert a (S_ord ∪ D) := by ext x; simp
    rw [hu]
    have hsp := ExpTree.condOn_split_update p ha_not g v
    have hva : v a = false := hf a (mem_insert_self a D)
    have hupd_f : Function.update v a false = v := by
      funext x; by_cases hx : x = a
      · subst hx; simp [hva]
      · simp [Function.update_of_ne hx]
    have hle_upd : Function.update v a false ≤ Function.update v a true := fun x => by
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    have hanti_step : condOn p (insert a (S_ord ∪ D)) g (Function.update v a true) ≤
        condOn p (insert a (S_ord ∪ D)) g (Function.update v a false) := by
      have hm := monotone_condOn hp (insert a (S_ord ∪ D)) (f := fun ω => -g ω)
        (fun ω₁ ω₂ h => neg_le_neg (hanti h)) hle_upd
      rw [condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias]
      simp only [condOn_eq_bernExp_condBias, bernExp_neg] at hm
      linarith
    rw [hupd_f] at hsp hanti_step
    have hmul := mul_le_mul_of_nonneg_left hanti_step (hp a).1
    have hcomb : p a * condOn p (insert a (S_ord ∪ D)) g v +
        (1 - p a) * condOn p (insert a (S_ord ∪ D)) g v =
        condOn p (insert a (S_ord ∪ D)) g v := by ring
    linarith

variable {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

open scoped Classical in
/-- Sum of conditional guard-failure probabilities `Pr(ω e = true ∧ ¬G_i | S_ord, v)` over all
suppressed large queries `(e, i) ∈ U`. -/
noncomputable def largeFailSum (S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) : ℝ :=
  (U.map fun x =>
    condOn p S_ord
      (fun ω => if ω x.1 = true ∧ ¬G.conn ω (f (pt.B x.2)) (f (pt.A x.2)) then 1 else 0) v).sum

/-- Auxiliary induction for the guard-failure bound `supExp (largeFailSum) ≤ 2 τ`. -/
theorem supExp_largeFail_le_aux {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (phase : ℕ) (largeSum : ℝ)
    (hsub : S_ord ⊆ S) (hfalse : ∀ e ∈ S \ S_ord, v e = false)
    (hls : largeSum < 1 / 4 + 1 / 3) :
    ExpTree.supExp p (fun _ S' v' U' => largeFailSum pt G f p S' v' U') S S_ord v U
      (exploreTreeAux pt G f p τ S v phase largeSum) ≤
      largeFailSum pt G f p S_ord v U + 2 * τ * (1 / 4 + 1 / 3 - largeSum) := by
  classical
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]; simp only [ExpTree.supExp]; nlinarith
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have he_ord : e ∉ S_ord := fun h => he_not (hsub h)
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]; simp only [ExpTree.supExp]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hls_lt : largeSum < 1 / 4 := not_le.1 fun h => hnab (.inr (.inr h))
        have hpe_lt := (large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge).1
        have hsub' : S_ord ⊆ insert e S := hsub.trans (subset_insert e S)
        have hfalse' : ∀ e' ∈ insert e S \ S_ord, Function.update v e false e' = false := by
          intro e' he'
          by_cases h : e' = e
          · subst h; simp
          · simp only [Function.update_of_ne h]
            exact hfalse e' (mem_sdiff.2 ⟨(mem_insert.1 (mem_sdiff.1 he').1).resolve_left h,
              (mem_sdiff.1 he').2⟩)
        have hrec := supExp_largeFail_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) S_ord (Function.update v e false) ((e, i0) :: U) phase (largeSum + p e)
          hsub' hfalse' (by linarith)
        -- Evaluate the new `(e, i0)` failure probability and show old terms are unchanged
        have hpw_eq : ∀ y : E → Bool,
            S_ord.piecewise (Function.update v e false) y = S_ord.piecewise v y := fun y =>
          funext fun u => by
            by_cases hu : u ∈ S_ord
            · have hue : u ≠ e := fun hEq => he_ord (hEq ▸ hu)
              simp [Finset.piecewise_eq_of_mem _ _ _ hu, Function.update_of_ne hue]
            · simp [Finset.piecewise_eq_of_notMem _ _ _ hu]
        have hold : largeFailSum pt G f p S_ord (Function.update v e false) U =
            largeFailSum pt G f p S_ord v U := by
          unfold largeFailSum
          congr 1
          refine List.map_congr_left fun x _ => ?_
          rw [condOn, condOn]
          exact bernExp_congr p fun y => by rw [hpw_eq y]
        have hnew : condOn p S_ord
            (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
            (Function.update v e false) ≤ 2 * τ * p e := by
          have hcongr : condOn p S_ord
              (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
              (Function.update v e false) =
              condOn p S_ord
                (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
                v := by
            rw [condOn, condOn]
            exact bernExp_congr p fun y => by rw [hpw_eq y]
          rw [hcongr, ExpTree.condOn_split_update p he_ord]
          have h0_zero : condOn p (insert e S_ord)
              (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
              (Function.update v e false) = 0 := by
            rw [condOn]
            trans bernExp p (fun _ => (0 : ℝ))
            · refine bernExp_congr p fun y => ?_
              have hpw : (insert e S_ord).piecewise (Function.update v e false) y e = false := by
                rw [Finset.piecewise_eq_of_mem _ _ _ (mem_insert_self e S_ord)]; simp
              rw [hpw]; simp
            · exact bernExp_const p 0
          have h1_eq : condOn p (insert e S_ord)
              (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
              (Function.update v e true) =
              condOn p (insert e S_ord) (fun ω => 1 - indGuard pt G f i0 ω)
                (Function.update v e true) := by
            rw [condOn, condOn]
            refine bernExp_congr p fun y => ?_
            have hpw : (insert e S_ord).piecewise (Function.update v e true) y e = true := by
              rw [Finset.piecewise_eq_of_mem _ _ _ (mem_insert_self e S_ord)]; simp
            unfold indGuard indTripleGuard
            rw [hpw]
            by_cases hc : G.conn ((insert e S_ord).piecewise (Function.update v e true) y)
                (f (pt.B i0)) (f (pt.A i0)) <;> simp [hc]
          rw [h0_zero, mul_zero, add_zero, h1_eq]
          have hanti : Antitone (fun ω => 1 - indGuard pt G f i0 ω) := fun ω₁ ω₂ h =>
            sub_le_sub_left (monotone_indGuard pt G f i0 h) 1
          have hfalse_ins : ∀ u ∈ insert e S \ insert e S_ord,
              Function.update v e true u = false := by
            intro u hu
            have hu_ne : u ≠ e := fun hEq => (mem_sdiff.1 hu).2 (hEq ▸ mem_insert_self e S_ord)
            rw [Function.update_of_ne hu_ne]
            exact hfalse u (mem_sdiff.2 ⟨(mem_insert.1 (mem_sdiff.1 hu).1).resolve_left hu_ne,
              fun h => (mem_sdiff.1 hu).2 (mem_insert_of_mem h)⟩)
          have hmono_S := condOn_le_condOn_of_subset_false hp
            (insert_subset_insert e hsub) hfalse_ins hanti
          have h1sub : condOn p (insert e S) (fun ω => 1 - indGuard pt G f i0 ω)
              (Function.update v e true) =
              1 - guardMean pt G f p (insert e S) (Function.update v e true) i0 := by
            rw [guardMean, condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias,
              bernExp_sub, bernExp_const]
          rw [h1sub] at hmono_S
          calc p e * condOn p (insert e S_ord) (fun ω => 1 - indGuard pt G f i0 ω)
                (Function.update v e true)
              ≤ p e * (1 - guardMean pt G f p (insert e S) (Function.update v e true) i0) :=
                mul_le_mul_of_nonneg_left hmono_S (hp e).1
            _ ≤ p e * (2 * τ) := mul_le_mul_of_nonneg_left (by linarith) (hp e).1
            _ = 2 * τ * p e := by ring
        have hcons : largeFailSum pt G f p S_ord (Function.update v e false) ((e, i0) :: U) =
            condOn p S_ord
              (fun ω => if ω e = true ∧ ¬G.conn ω (f (pt.B i0)) (f (pt.A i0)) then (1 : ℝ) else 0)
              (Function.update v e false) +
            largeFailSum pt G f p S_ord v U := by
          rw [← hold]; rfl
        rw [hcons] at hrec
        linarith
      · rw [ite_eq_right hlarge]; simp only [ExpTree.supExp]
        have hsub' : insert e S_ord ⊆ insert e S := insert_subset_insert e hsub
        have hfalse_b : ∀ b : Bool, ∀ u ∈ insert e S \ insert e S_ord,
            Function.update v e b u = false := fun b u hu => by
          have hu_ne : u ≠ e := fun hEq => (mem_sdiff.1 hu).2 (hEq ▸ mem_insert_self e S_ord)
          rw [Function.update_of_ne hu_ne]
          exact hfalse u (mem_sdiff.2 ⟨(mem_insert.1 (mem_sdiff.1 hu).1).resolve_left hu_ne,
            fun h => (mem_sdiff.1 hu).2 (mem_insert_of_mem h)⟩)
        have hhi := supExp_largeFail_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (insert e S_ord) (Function.update v e true) U phase largeSum
          hsub' (hfalse_b true) hls
        have hlo := supExp_largeFail_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (insert e S_ord) (Function.update v e false) U phase largeSum
          hsub' (hfalse_b false) hls
        have hsplit_sum :
            p e * largeFailSum pt G f p (insert e S_ord) (Function.update v e true) U +
            (1 - p e) * largeFailSum pt G f p (insert e S_ord) (Function.update v e false) U =
            largeFailSum pt G f p S_ord v U := by
          clear hhi hlo
          unfold largeFailSum
          induction U with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [add_add_add_comm, ih,
              ← ExpTree.condOn_split_update p he_ord
                (fun ω => if ω x.1 = true ∧ ¬G.conn ω (f (pt.B x.2)) (f (pt.A x.2))
                  then (1 : ℝ) else 0) v]
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        linarith
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supExp_largeFail_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
        S S_ord v U (phase + 1) largeSum hsub hfalse hls
termination_by (Fintype.card E - S.card, m - phase)

/-- **Guard-failure bound**: `supExp (largeFailSum) ≤ 2 τ`. -/
theorem supExp_largeFail_le {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32} :
    ExpTree.supExp p (fun _ S' v' U' => largeFailSum pt G f p S' v' U')
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤ 2 * τ := by
  have h := supExp_largeFail_le_aux pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detSet p) (detVal p) [] 0 0 Subset.rfl
    (fun e he => by simp at he) (by norm_num)
  have hnil : largeFailSum pt G f p (detSet p) (detVal p) [] = 0 := rfl
  rw [hnil] at h
  change ExpTree.supExp p (fun _ S' v' U' => largeFailSum pt G f p S' v' U')
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤
    0 + 2 * τ * (1 / 4 + 1 / 3 - 0) at h
  linarith

end Percolation.SiteTrigger
