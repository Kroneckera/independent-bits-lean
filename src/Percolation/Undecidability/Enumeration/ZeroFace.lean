/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Undecidability.Compactness.Face.Approximation
public import Percolation.Undecidability.Enumeration.Violation
public import Percolation.Undecidability.Syntax.LawProbPoly

/-!
# Strict violations on a prescribed zero face

See `GUIDE.md` §10. Rational meshes preserve the support of a finite network. An empty
face gives the empty predicate, so no nonemptiness restriction on the event is needed.
-/

@[expose] public section

open Finset PosetLaws BernoulliCube Filter Set Topology
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- Approximating a bias vector by rational grid points while preserving the exact support
(`p e = 0` and `p e = 1` coordinates stay exact, interior coordinates stay in `(0, 1)`), so every
zero-face constraint is preserved. -/
theorem Network.exists_grid_termLaw_mem_support {V E T : Type*} [Fintype E] [DecidableEq E]
    (N : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p) {U : Set (Setoid T → ℝ)}
    (hU : IsOpen U) (h : N.termLaw t p ∈ U) :
    ∃ (G : ℕ) (a : E → ℕ), (∀ e, a e ≤ G + 1) ∧
      (∀ π, N.termLaw t p π = 0 → N.termLaw t (fun e => (a e : ℝ) / (G + 1)) π = 0) ∧
      N.termLaw t (fun e => (a e : ℝ) / (G + 1)) ∈ U := by
  let a : ℕ → E → ℕ := fun G e =>
    if p e = 0 then 0
    else if p e = 1 then G + 1
    else max 1 (min G ⌊p e * (G + 1)⌋₊)
  let q : ℕ → E → ℝ := fun G e => (a G e : ℝ) / (G + 1)
  have hlim : Tendsto q atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun e => ?_
    by_cases h0 : p e = 0
    · simp [q, a, h0]
    · by_cases h1 : p e = 1
      · rw [h1]
        refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
        filter_upwards with G
        have hG : (G : ℝ) + 1 ≠ 0 := by positivity
        simp [q, a, h1, div_self hG]
      · have hp0 : 0 < p e := lt_of_le_of_ne (hp e).1 (Ne.symm h0)
        have hp1 : p e < 1 := lt_of_le_of_ne (hp e).2 h1
        have hbase : Tendsto (fun G : ℕ => (⌊p e * ((G : ℝ) + 1)⌋₊ : ℝ) / ((G : ℝ) + 1))
            atTop (𝓝 (p e)) :=
          (tendsto_nat_floor_mul_div_atTop (hp e).1).comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        refine hbase.congr' ?_
        have hlow : ∀ᶠ G : ℕ in atTop, 1 ≤ p e * ((G : ℝ) + 1) := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / p e)
          filter_upwards [eventually_ge_atTop N] with G hG
          have h1' : 1 / p e < (G : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hG)
          have hmul : 1 < ((G : ℝ) + 1) * p e := (div_lt_iff₀ hp0).1 h1'
          linarith
        have hhi : ∀ᶠ G : ℕ in atTop, p e * ((G : ℝ) + 1) < (G : ℝ) + 1 - 1 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - p e))
          filter_upwards [eventually_ge_atTop N] with G hG
          have h1' : 1 / (1 - p e) < (G : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hG)
          have hmul : 1 < ((G : ℝ) + 1) * (1 - p e) := (div_lt_iff₀ (sub_pos.2 hp1)).1 h1'
          linarith
        filter_upwards [hlow, hhi] with G hlo hhigh
        have hfl1 : 1 ≤ ⌊p e * ((G : ℝ) + 1)⌋₊ := (Nat.one_le_floor_iff _).2 hlo
        have hflG : ⌊p e * ((G : ℝ) + 1)⌋₊ ≤ G := by
          have : p e * ((G : ℝ) + 1) < (G : ℝ) := by linarith
          exact (Nat.floor_lt (by positivity)).2 this |>.le
        have haeq : a G e = ⌊p e * ((G : ℝ) + 1)⌋₊ := by
          simp only [a, h0, h1, ↓reduceIte, min_eq_right hflG, max_eq_right hfl1]
        simp only [q, haeq]
  have hev : ∀ᶠ G : ℕ in atTop, 1 ≤ G ∧ N.termLaw t (q G) ∈ U :=
    (eventually_ge_atTop 1).and
      ((((N.continuous_termLaw t).tendsto p).comp hlim).eventually (hU.mem_nhds h))
  obtain ⟨G, hG1, hGU⟩ := hev.exists
  have ha_le : ∀ e, a G e ≤ G + 1 := fun e => by
    dsimp only [a]
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
    · exact max_le (by omega) ((min_le_left _ _).trans (Nat.le_succ G))
  have hq_bias : IsBias (q G) := fun e => by
    have hpos : (0 : ℝ) < (G : ℝ) + 1 := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
      (div_le_one hpos).2 (by exact_mod_cast ha_le e)⟩
  have hzero_iff (e : E) : (q G e = 0 ↔ p e = 0) ∧ (q G e = 1 ↔ p e = 1) := by
    have hpos : (0 : ℝ) < (G : ℝ) + 1 := by positivity
    by_cases h0 : p e = 0
    · simp [q, a, h0]
    · by_cases h1 : p e = 1
      · simp [q, a, h1, div_self hpos.ne']
      · have ha1 : 1 ≤ a G e := by simp [a, h0, h1]
        have haG : a G e ≤ G := by
          simp only [a, h0, h1, ↓reduceIte]
          exact max_le hG1 (min_le_left _ _)
        have hq0 : 0 < q G e := div_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) hpos
        have hq1 : q G e < 1 := (div_lt_one hpos).2 (by exact_mod_cast Nat.lt_succ_of_le haG)
        exact ⟨⟨fun hc => absurd hc hq0.ne', fun hc => absurd hc h0⟩,
          ⟨fun hc => absurd hc hq1.ne, fun hc => absurd hc h1⟩⟩
  refine ⟨G, a G, ha_le, fun π hπ => ?_, hGU⟩
  rw [Network.termLaw_apply, bernProb_def, bernExp] at hπ ⊢
  change ∑ ω, bernWeight (q G) ω * {ω | N.termPartition t ω = π}.indicator 1 ω = 0
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hω0 : bernWeight p ω * {ω | N.termPartition t ω = π}.indicator (1 : (E → Bool) → ℝ) ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun ω' => bernWeight p ω' *
        {ω | N.termPartition t ω = π}.indicator (1 : (E → Bool) → ℝ) ω')
      fun ω' _ => mul_nonneg (bernWeight_nonneg hp ω')
        (Set.indicator_apply_nonneg fun _ => zero_le_one)).1 hπ ω (Finset.mem_univ ω)
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq] at hω0 ⊢
  split_ifs with hpart
  · rw [ite_eq_left hpart, mul_one] at hω0
    rw [mul_one]
    by_contra hne
    have hpos_q : 0 < bernWeight (q G) ω :=
      lt_of_le_of_ne (bernWeight_nonneg hq_bias ω) (Ne.symm hne)
    have hsupp := (bernWeight_pos_iff hq_bias).1 hpos_q
    have hpos_p : 0 < bernWeight p ω := (bernWeight_pos_iff hp).2 fun e =>
      ⟨fun h => (hsupp e).1 ((hzero_iff e).1.2 h), fun h => (hsupp e).2 ((hzero_iff e).2.2 h)⟩
    exact hpos_p.ne' hω0
  · rw [mul_zero]


/-- For each arity, rank bound and event, strict polynomial violations on the zero face
are computably enumerable, also for classes between the rank laws and their closure. -/
theorem rePred_exists_mem_rankLaws_zeroFace_eval_neg (n k : ℕ) (E : Set (Setoid (Fin n)))
    {V : Set (Setoid (Fin n) → ℝ)} (h₁ : rankLaws (Fin n) k ⊆ V)
    (h₂ : V ⊆ closure (rankLaws (Fin n) k)) :
    REPred fun Q : PolyList (Setoid (Fin n)) =>
      ∃ μ ∈ V, μ ∈ zeroFace E ∧ Q.eval μ < 0 := by
  have hVsub : V ∩ zeroFace E ⊆ closure (rankLaws (Fin n) k ∩ zeroFace E) := by
    rw [← closure_rankLaws_inter_zeroFace]
    exact Set.inter_subset_inter_left _ h₂
  rcases (rankLaws (Fin n) k ∩ zeroFace E).eq_empty_or_nonempty with h0 | hne
  · rw [h0, closure_empty] at hVsub
    refine (ComputablePred.to_re (p := fun _ : PolyList (Setoid (Fin n)) => False)
      ⟨inferInstance, Computable.const false⟩).of_eq fun Q => ?_
    exact ⟨False.elim, fun ⟨μ, hμ, hE, _⟩ => hVsub ⟨hμ, hE⟩⟩
  let g : (ℕ × List (List ℕ)) × List ℕ × ℕ → RatVec ℕ := fun x =>
    NetCode.gridVec n x.1.1 x.1.2.length x.2.2 x.1.2 x.2.1
  let T : (ℕ × List (List ℕ)) × List ℕ × ℕ → Prop := fun x =>
    (∀ l ∈ x.1.2, l.length ≤ k) ∧ (∀ l ∈ x.1.2, ∀ v ∈ l, v < n + x.1.1) ∧
    (∀ a ∈ x.2.1, a ≤ x.2.2 + 1) ∧
    (lawProbPoly E).eval ((g x).comap (partitionCode (n := n))).toRatFun = 0
  have hg : Primrec g := by
    have hM : Primrec fun x : (ℕ × List (List ℕ)) × List ℕ × ℕ => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact NetCode.primrec_gridVec (Primrec.const n) (Primrec.fst.comp Primrec.fst)
      (Primrec.list_length.comp hM) (Primrec.snd.comp Primrec.snd) hM
      (Primrec.fst.comp Primrec.snd)
  have hT : ComputablePred T := by
    refine PrimrecPred.computablePred ?_
    refine PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))
    · exact ((Primrec.nat_le.comp Primrec.list_length (Primrec.const k)).forall_mem_list).comp
        (Primrec.snd.comp Primrec.fst)
    · have hlt : PrimrecRel fun (l : List ℕ) (r : ℕ) => ∀ v ∈ l, v < r :=
        PrimrecRel.forall_mem_list Primrec.nat_lt
      exact (PrimrecRel.forall_mem_list hlt).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.const n) (Primrec.fst.comp Primrec.fst))
    · exact (PrimrecRel.forall_mem_list Primrec.nat_le).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
    · exact Primrec.eq.comp
        (PolyList.primrec₂_eval_toRatFun.comp (Primrec.const (lawProbPoly E))
          ((PosetLaws.Undecidability.primrec_ratVec_comap (partitionCode (n := n))).comp hg))
        (Primrec.const (0 : ℚ))
  have hmem (x) (hx : T x) : (g x).onPartitions n ∈ rankLaws (Fin n) k ∩ zeroFace E := by
    have hbond : (g x).onPartitions n ∈ rankLaws (Fin n) k := by
      rw [rankLaws_eq_classLaws]
      refine ⟨x.1.1, x.1.2, fun e => (x.2.1.getD e 0 : ℝ) / (x.2.2 + 1), hx.2.1, hx.1,
        isBias_natCast_div fun e => ?_, NetCode.onPartitions_gridVec hx.2.1 _ _⟩
      rcases lt_or_ge (e : ℕ) x.2.1.length with he | he
      · rw [List.getD_eq_getElem _ _ he]
        exact hx.2.2.1 _ (List.getElem_mem he)
      · rw [List.getD_eq_default _ _ he]
        exact Nat.zero_le _
    have hsimp : (g x).onPartitions n ∈ simplex (Setoid (Fin n)) :=
      closure_rankLaws_subset_simplex k (subset_closure hbond)
    refine ⟨hbond, (mem_zeroFace_iff_lawProb_eq_zero hsimp.1).2 ?_⟩
    rw [← eval_lawProbPoly, ← RatVec.toFun_comap_partitionCode n (g x),
      ← PolyList.cast_eval_toRatFun, hx.2.2.2, Rat.cast_zero]
  have hdense (ν) (hν : ν ∈ rankLaws (Fin n) k ∩ zeroFace E)
      (U : Set (Setoid (Fin n) → ℝ)) (hU : IsOpen U) (hνU : ν ∈ U) :
      ∃ x, T x ∧ (g x).onPartitions n ∈ U := by
    have hν' : ν ∈ classLaws n (fun x => ∀ l ∈ x.2, l.length ≤ k) := by
      rw [← rankLaws_eq_classLaws]
      exact hν.1
    obtain ⟨h, M, p, hM, hG, hp, rfl⟩ := hν'
    obtain ⟨G, a, ha, hsupp, hGU⟩ :=
      Network.exists_grid_termLaw_mem_support _ Sum.inl hp hU hνU
    let x := ((h, M), List.ofFn a, G)
    have hgx : (g x).onPartitions n =
        (NetCode.ofMemberLists n h M.length M).termLaw Sum.inl
          (fun e => (a e : ℝ) / (G + 1)) := by
      simp only [g, x]
      rw [NetCode.onPartitions_gridVec hM]
      congr 1; funext e; simp
    have hface : (g x).onPartitions n ∈ zeroFace E := fun π hπ => by
      rw [hgx]; exact hsupp π (hν.2 π hπ)
    have hrat0 : (lawProbPoly E).eval ((g x).comap (partitionCode (n := n))).toRatFun = 0 := by
      have hreal :
          (((lawProbPoly E).eval ((g x).comap (partitionCode (n := n))).toRatFun : ℚ) : ℝ) =
            0 := by
        rw [PolyList.cast_eval_toRatFun, RatVec.toFun_comap_partitionCode n (g x),
          eval_lawProbPoly]
        exact (mem_zeroFace_iff_lawProb_eq_zero (fun π => by
          rw [hgx]
          exact Network.termLaw_nonneg _ _ (isBias_natCast_div ha) π)).1 hface
      exact_mod_cast hreal
    refine ⟨x, ⟨hG, hM, fun b hb => ?_, hrat0⟩, by rwa [hgx]⟩
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hb
    exact ha e
  obtain ⟨ν₀, hν₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := hdense ν₀ hν₀ univ isOpen_univ (mem_univ _)
  obtain ⟨v, hv, hrange⟩ := hT.exists_computable_range_eq_image ⟨x₀, hx₀⟩ hg.to_comp
  have hread (i : ℕ) : ((v i).comap (partitionCode (n := n))).toFun = (v i).onPartitions n :=
    RatVec.toFun_comap_partitionCode n (v i)
  have hre_cl := rePred_exists_mem_closure_eval_neg_of_dense (α := Unit)
    (V := fun _ => rankLaws (Fin n) k ∩ zeroFace E)
    (v := fun _ i => (v i).comap (partitionCode (n := n)))
    ((PosetLaws.Undecidability.primrec_ratVec_comap (partitionCode (n := n))).to_comp.comp
      (hv.comp Computable.snd)).to₂
    (fun _ i => by
      rw [hread]
      obtain ⟨x, hx, hxi⟩ := hrange.subset (mem_range_self i)
      exact hxi ▸ hmem x hx)
    (fun _ ν hν => mem_closure_iff.2 fun U hU hνU => by
      obtain ⟨x, hx, hxU⟩ := hdense ν hν U hU hνU
      obtain ⟨i, hi⟩ := hrange.superset (mem_image_of_mem g hx)
      exact ⟨_, by simpa only [hi] using hxU, i, (hread i).trans rfl⟩)
  refine (hre_cl.preimage ((Computable.const ()).pair Computable.id)).of_eq fun Q => ?_
  have hsub1 : rankLaws (Fin n) k ∩ zeroFace E ⊆ V ∩ zeroFace E :=
    Set.inter_subset_inter_left _ h₁
  have hcl_iff := exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval hsub1 hVsub
  have hcl_iff2 := exists_mem_lt_zero_iff_of_subset_closure
    (V₀ := rankLaws (Fin n) k ∩ zeroFace E) (V := closure (rankLaws (Fin n) k ∩ zeroFace E))
    Q.continuous_eval subset_closure subset_rfl
  simpa only [Set.mem_inter_iff, and_assoc, id_eq] using hcl_iff2.trans hcl_iff.symm

end Percolation
