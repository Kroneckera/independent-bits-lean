/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.ListPieces
public import PosetLaws.Undecidability.Membership.Statements
public import PosetLaws.Undecidability.Compactness.CodedPosets
public import PosetLaws.Undecidability.Compactness.RationalTest
public import ComputableAnalysis.Computability.RE

/-!
# Membership in the finite image laws is computably enumerable

Membership of rational laws in the finite image laws `F(P)` is computably enumerable, given
that real feasibility of polynomial systems is (GUIDE.md §8).

Statement in words: a law on a coded finite poset `P = Fin m` lies in `F(P)` iff for some `N`
some table `t` of a monotone map `{0,1}^N → P` (`List.listsOver`, `TableMono`) and some biases
`p_0, …, p_{N-1} ∈ [0, 1]` give it as the reading law. For a rational law `q = num / H` the
latter is the real feasibility of the polynomial system `membershipSystem m q N t`: the
equations `H · ∑_{j : t[j] = a} ∏_b (bit b of j ? p_b : 1 - p_b) - num(a) = 0` for `a < m` and
the weak inequalities `p_b ≥ 0`, `1 - p_b ≥ 0`, for each fixed `N`
(`exists_readingLaw_iff_exists_realFeasible`, `mem_finiteImageLaws_iff_exists_realFeasible`);
the sum over the vertices with `t[j] = a` (`cubeMass`) evaluates to the Bernoulli weight of the
fibre of `a` (`eval_cubeMass`). The system is primitive recursive in its data and the tables
are enumerable, so membership is computably enumerable, uniformly in a coded poset
(`finiteMembershipREUniform_of_realFeasibilityRE`), hence for a fixed poset through its code
(`finiteMembershipRE_of_finiteMembershipREUniform`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset Mrdp BernoulliCube PosetLaws.Tools Primrec PosetLaws.Laws

/-! ### The system -/

/-- The weight of the vertex number `j` of the cube `{0,1}^N` under biases `x 0, …, x (N - 1)`,
as a polynomial expression: `∏_{b < N} (bit b of j ? x b : 1 - x b)`. -/
def cubeWeight (N j : ℕ) : PolyExpr :=
  (List.range N).foldr
    (fun b w => .mul (if j.testBit b then .var b else .add (.const 1) (.mul (.const (-1)) (.var b)))
      w)
    (.const 1)

/-- The mass of the value `a` under the map `{0,1}^N → ℕ` with table `t`, as a polynomial
expression in the biases: the sum of the weights of the vertices `j` with `t[j] = a`. -/
def cubeMass (N : ℕ) (t : List ℕ) (a : ℕ) : PolyExpr :=
  ((List.range (2 ^ N)).filter fun j => t.getI j = a).foldr
    (fun j s => .add (cubeWeight N j) s) (.const 0)

/-- The system saying that biases in `[0, 1]` give the table `t` of a map `{0,1}^N → Fin m` the
reading law `q`: `den q · mass(a) - num q a = 0` for `a < m`, and `x b ≥ 0`, `1 - x b ≥ 0` for
`b < N`. -/
def membershipSystem (m : ℕ) (q : RatVec ℕ) (N : ℕ) (t : List ℕ) : PolySystem :=
  ((List.range m).map fun a => .add (.mul (.const q.den) (cubeMass N t a)) (.const (-q.num a)),
    (List.range N).flatMap fun b => [.var b, .add (.const 1) (.mul (.const (-1)) (.var b))],
    [])

/-! ### Computability of the system -/

/-- The weight of a vertex is primitive recursive in the dimension and the vertex. -/
theorem primrec_cubeWeight : Primrec₂ cubeWeight := by
  have hfac : Primrec₂ fun (p : ℕ × ℕ) (bw : ℕ × PolyExpr) =>
      PolyExpr.mul (if p.2.testBit bw.1 then .var bw.1
        else .add (.const 1) (.mul (.const (-1)) (.var bw.1))) bw.2 :=
    PolyExpr.primrec₂_mul.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_testBit.comp (snd.comp fst) (fst.comp snd))
        (const true)) (PolyExpr.primrec_var.comp (fst.comp snd))
        (PolyExpr.primrec₂_add.comp (const _) (PolyExpr.primrec₂_mul.comp (const _)
          (PolyExpr.primrec_var.comp (fst.comp snd)))))
      (snd.comp snd)
  exact (list_foldr (list_range.comp fst) (const _) hfac).of_eq fun p => rfl

/-- The mass of a value is primitive recursive in the dimension, the table and the value. -/
theorem primrec_cubeMass :
    Primrec fun x : (ℕ × List ℕ) × ℕ => cubeMass x.1.1 x.1.2 x.2 := by
  have hR : PrimrecRel fun (j : ℕ) (x : (ℕ × List ℕ) × ℕ) => x.1.2.getI j = x.2 :=
    Primrec.eq.comp (list_getI.comp (snd.comp (fst.comp snd)) fst) (snd.comp snd)
  have hl : Primrec fun x : (ℕ × List ℕ) × ℕ =>
      (List.range (2 ^ x.1.1)).filter fun j => x.1.2.getI j = x.2 :=
    hR.listFilter.comp (list_range.comp (Primrec.nat_pow.comp (const 2) (fst.comp fst)))
      Primrec.id
  exact (list_foldr hl (const _) (PolyExpr.primrec₂_add.comp
    (primrec_cubeWeight.comp (fst.comp (fst.comp fst)) (fst.comp snd)) (snd.comp snd)).to₂).of_eq
    fun x => rfl

/-- The membership system is primitive recursive in its data. -/
theorem primrec_membershipSystem :
    Primrec fun x : (ℕ × RatVec ℕ) × ℕ × List ℕ => membershipSystem x.1.1 x.1.2 x.2.1 x.2.2 := by
  -- the data `x` and a value `a`, in the context `(x, a)`
  have hq : Primrec fun y : ((ℕ × RatVec ℕ) × ℕ × List ℕ) × ℕ => y.1.1.2 :=
    snd.comp (fst.comp fst)
  have hneg : Primrec fun y : ((ℕ × RatVec ℕ) × ℕ × List ℕ) × ℕ => -RatVec.num y.1.1.2 y.2 :=
    (Primrec.int_sub.comp (const 0) (primrec_ratVec_num.comp hq snd)).of_eq
      fun _ => zero_sub _
  have heq : Primrec₂ fun (x : (ℕ × RatVec ℕ) × ℕ × List ℕ) (a : ℕ) =>
      PolyExpr.add (.mul (.const x.1.2.den) (cubeMass x.2.1 x.2.2 a)) (.const (-x.1.2.num a)) :=
    PolyExpr.primrec₂_add.comp
      (PolyExpr.primrec₂_mul.comp (PolyExpr.primrec_const.comp
        (Primrec.int_natCast.comp (primrec_ratVec_den.comp hq)))
        (primrec_cubeMass.comp (((fst.comp (snd.comp fst)).pair (snd.comp (snd.comp fst))).pair
          snd)))
      (PolyExpr.primrec_const.comp hneg)
  have hineq : Primrec₂ fun (_ : (ℕ × RatVec ℕ) × ℕ × List ℕ) (b : ℕ) =>
      [PolyExpr.var b, .add (.const 1) (.mul (.const (-1)) (.var b))] :=
    Primrec.list_pair (PolyExpr.primrec_var.comp snd)
      (PolyExpr.primrec₂_add.comp (const _) (PolyExpr.primrec₂_mul.comp (const _)
        (PolyExpr.primrec_var.comp snd)))
  exact ((list_map (list_range.comp (fst.comp fst)) heq).pair
    ((list_flatMap (list_range.comp (fst.comp snd)) hineq).pair (const []))).of_eq fun x => rfl

/-! ### Values of the system -/

/-- Evaluating a product of polynomial expressions along a list. -/
private theorem eval_foldr_mul (x : ℕ → ℝ) (G : ℕ → PolyExpr) (l : List ℕ) :
    (l.foldr (fun b w => PolyExpr.mul (G b) w) (PolyExpr.const 1)).eval x =
      (l.map fun b => (G b).eval x).prod := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

/-- The weight of a vertex evaluates to its Bernoulli weight. -/
theorem eval_cubeWeight (N : ℕ) (x : ℕ → ℝ) (ω : Cube N) :
    (cubeWeight N (Cube.equivFin N ω)).eval x = bernWeight (fun b : Fin N => x b) ω := by
  unfold cubeWeight
  rw [eval_foldr_mul, List.prod_map_range, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Cube.testBit_equivFin]
  by_cases h : ω i
  · simp [h]
  · simp [h]
    ring

/-- Evaluating a sum of polynomial expressions along a list. -/
private theorem eval_foldr_add (x : ℕ → ℝ) (G : ℕ → PolyExpr) (l : List ℕ) :
    (l.foldr (fun j s => PolyExpr.add (G j) s) (PolyExpr.const 0)).eval x =
      (l.map fun j => (G j).eval x).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

/-- A sum of a filtered list is a sum of the list with the filtered-out terms set to zero. -/
private theorem list_sum_map_filter (g : ℕ → ℝ) (p : ℕ → Bool) (l : List ℕ) :
    ((l.filter p).map g).sum = (l.map fun j => if p j then g j else 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases hb : p b <;> simp [hb, ih]

/-- The mass of a value evaluates to the total Bernoulli weight of its fibre. -/
theorem eval_cubeMass (N : ℕ) (t : List ℕ) (a : ℕ) (x : ℕ → ℝ) :
    (cubeMass N t a).eval x =
      ∑ ω : Cube N, if tableFun N t ω = a then bernWeight (fun b : Fin N => x b) ω else 0 := by
  have key : ∀ i : Fin (2 ^ N), (cubeWeight N i).eval x =
      bernWeight (fun b : Fin N => x b) ((Cube.equivFin N).symm i) := by
    intro i
    have h := eval_cubeWeight N x ((Cube.equivFin N).symm i)
    rwa [Equiv.apply_symm_apply] at h
  unfold cubeMass
  rw [eval_foldr_add, list_sum_map_filter, List.sum_map_range,
    ← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (Cube.equivFin N) _ _ fun ω => ?_
  rw [key (Cube.equivFin N ω)]
  by_cases hh : t.getI (Cube.equivFin N ω) = a <;> simp [tableFun, hh]

/-- The membership system is feasible iff some biases in `[0, 1]` give every value `a < m` the
mass `num q a / den q`. -/
theorem realFeasible_membershipSystem_iff (m : ℕ) (q : RatVec ℕ) (N : ℕ) (t : List ℕ) :
    (membershipSystem m q N t).RealFeasible ↔
      ∃ p : Fin N → ℝ, IsBias p ∧ ∀ a < m,
        (q.den : ℝ) * (∑ ω : Cube N, if tableFun N t ω = a then bernWeight p ω else 0) =
          q.num a := by
  unfold PolySystem.RealFeasible membershipSystem
  constructor
  · rintro ⟨x, heq, hw, -⟩
    have hx : ∀ b < N, 0 ≤ x b ∧ 0 ≤ 1 + (-1) * x b := by
      intro b hb
      have h1 := hw (.var b) (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_cons_self⟩)
      have h2 := hw (.add (.const 1) (.mul (.const (-1)) (.var b)))
        (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb,
          List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
      simp only [PolyExpr.eval_var, PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const,
        Int.cast_one, Int.cast_neg] at h1 h2
      exact ⟨h1, h2⟩
    refine ⟨fun b : Fin N => x b, ?_, fun a ha => ?_⟩
    · intro i
      exact ⟨(hx i i.isLt).1, by change x i ≤ 1; linarith [(hx i i.isLt).2]⟩
    · have h := heq _ (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
      simp only [PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const, eval_cubeMass] at h
      push_cast at h
      linarith
  · rintro ⟨p, hp, heq⟩
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ b : Fin N, x b = p b :=
      ⟨fun b => if h : b < N then p ⟨b, h⟩ else 0, fun b => by simp [b.isLt]⟩
    have hxp : (fun b : Fin N => x b) = p := funext hx
    refine ⟨x, ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hP
      have h := heq a (List.mem_range.1 ha)
      simp only [PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const, eval_cubeMass]
      rw [hxp]
      push_cast
      linarith
    · intro P hP
      obtain ⟨b, hb, hP'⟩ := List.mem_flatMap.1 hP
      have hbN : b < N := List.mem_range.1 hb
      obtain ⟨h0, h1⟩ := hp ⟨b, hbN⟩
      have hxb : x b = p ⟨b, hbN⟩ := hx ⟨b, hbN⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
      rcases hP' with rfl | rfl
      · simp only [PolyExpr.eval_var]
        rw [hxb]
        exact h0
      · simp only [PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const, PolyExpr.eval_var]
        rw [hxb]
        push_cast
        linarith
    · intro P hP
      simp at hP

/-- The reading law of a map into a coded poset is the total weight of the fibres in its
table. -/
theorem readingLaw_eq_sum_tableFun {c : PosetCode} {h : c.IsPartialOrder} {N : ℕ}
    (p : Fin N → ℝ) (f : Cube N → c.Poset h) (a : c.Poset h) :
    readingLaw p f a =
      ∑ ω : Cube N,
        if tableFun N (codedTableOf f) ω = Fin.val (n := c.1) a then bernWeight p ω else 0 := by
  rw [readingLaw, bernExp_ite, Finset.sum_filter, tableFun_codedTableOf]
  exact Finset.sum_congr rfl fun ω _ => if_congr Fin.val_inj.symm rfl rfl

/-! ### Membership -/

/-- A rational law on a coded poset is the reading law of a monotone map on `N` inputs with
biases in `[0, 1]` iff, for some table of a monotone map on `N` inputs, its membership system is
feasible over the reals. -/
theorem exists_readingLaw_iff_exists_realFeasible (c : PosetCode) (h : c.IsPartialOrder)
    (q : RatVec ℕ) (N : ℕ) :
    (∃ (p : Fin N → ℝ) (f : Cube N → c.Poset h), IsBias p ∧ Monotone f ∧
        q.onPoset c h = readingLaw p f) ↔
      ∃ t ∈ (List.range c.1).listsOver (2 ^ N), TableMono (fun a b => (a, b) ∈ c.2) N t ∧
        (membershipSystem c.1 q N t).RealFeasible := by
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
  constructor
  · rintro ⟨p, f, hp, hf, hν⟩
    refine ⟨codedTableOf f, codedTableOf_mem_listsOver f, tableMono_codedTableOf hf,
      (realFeasible_membershipSystem_iff _ _ _ _).2 ⟨p, hp, fun a ha => ?_⟩⟩
    have key := (congrFun hν ⟨a, ha⟩).trans (readingLaw_eq_sum_tableFun p f _)
    change q.toFun a = _ at key
    rw [RatVec.toFun_eq_num_div_den] at key
    rw [← key]
    field_simp
  · rintro ⟨t, ht, hm, hS⟩
    obtain ⟨p, hp, heq⟩ := (realFeasible_membershipSystem_iff _ _ _ _).1 hS
    obtain ⟨f, hf, rfl⟩ := exists_codedTableOf_eq (h := h) ht hm
    refine ⟨p, f, hp, hf, funext fun a => ?_⟩
    rw [readingLaw_eq_sum_tableFun]
    change q.toFun (Fin.val (n := c.1) a) = _
    rw [RatVec.toFun_eq_num_div_den, ← heq _ (Fin.isLt (n := c.1) a)]
    field_simp

/-- A rational law on a coded poset is a finite image law iff, for some table of a monotone map
on a cube, its membership system is feasible over the reals. -/
theorem mem_finiteImageLaws_iff_exists_realFeasible (c : PosetCode) (h : c.IsPartialOrder)
    (q : RatVec ℕ) :
    q.onPoset c h ∈ finiteImageLaws (c.Poset h) ↔
      ∃ N, ∃ t ∈ (List.range c.1).listsOver (2 ^ N), TableMono (fun a b => (a, b) ∈ c.2) N t ∧
        (membershipSystem c.1 q N t).RealFeasible := by
  constructor
  · intro hq
    obtain ⟨n, p, f, hp, hf, hν⟩ := exists_fullSupport_reading hq
    exact ⟨n, (exists_readingLaw_iff_exists_realFeasible c h q n).1 ⟨p, f, hp.isBias, hf, hν⟩⟩
  · rintro ⟨N, hN⟩
    obtain ⟨p, f, hp, hf, hν⟩ := (exists_readingLaw_iff_exists_realFeasible c h q N).2 hN
    exact hν ▸ readingLaw_mem_finiteImageLaws hp hf

/-- **Membership in `F(P)` is computably enumerable, uniformly in the poset**, given that real
feasibility is. -/
theorem finiteMembershipREUniform_of_realFeasibilityRE (h : RealFeasibilityRE) :
    FiniteMembershipREUniform := by
  -- the witness is a dimension `N` and a table `t`, in the context `(x, (N, t))`
  have hF : REPred fun z : (PosetCode × RatVec ℕ) × ℕ × List ℕ =>
      (membershipSystem z.1.1.1 z.1.2 z.2.1 z.2.2).RealFeasible :=
    REPred.preimage h (primrec_membershipSystem.comp
      (((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair snd)).to_comp
  have hD : ComputablePred fun z : (PosetCode × RatVec ℕ) × ℕ × List ℕ =>
      z.1.1.IsPartialOrder ∧ z.2.2 ∈ (List.range z.1.1.1).listsOver (2 ^ z.2.1) ∧
        TableMono (fun a b => (a, b) ∈ z.1.1.2) z.2.1 z.2.2 := by
    have hle : PrimrecPred fun y : List (ℕ × ℕ) × ℕ × ℕ => (y.2.1, y.2.2) ∈ y.1 :=
      PrimrecRel.list_mem.comp snd fst
    have hmono := primrecPred_tableMono (r := fun (l : List (ℕ × ℕ)) a b => (a, b) ∈ l) hle
    exact ((primrecPred_isPartialOrder.comp (fst.comp fst)).and
      ((PrimrecRel.list_mem.comp (snd.comp snd) (list_listsOver.comp
        (list_range.comp (fst.comp (fst.comp fst)))
        (Primrec.nat_pow.comp (const 2) (fst.comp snd)))).and
      (hmono.comp (((snd.comp (fst.comp fst)).pair (fst.comp snd)).pair
        (snd.comp snd))))).computablePred
  have hQ := REPred.exists (p := fun (x : PosetCode × RatVec ℕ) (n : ℕ) =>
      let z := (x, Denumerable.ofNat (ℕ × List ℕ) n)
      (z.1.1.IsPartialOrder ∧ z.2.2 ∈ (List.range z.1.1.1).listsOver (2 ^ z.2.1) ∧
        TableMono (fun a b => (a, b) ∈ z.1.1.2) z.2.1 z.2.2) ∧
      (membershipSystem z.1.1.1 z.1.2 z.2.1 z.2.2).RealFeasible)
    ((REPred.and hD.to_re hF).preimage
      (Computable.fst.pair ((Computable.ofNat _).comp Computable.snd)))
  refine hQ.of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨n, ⟨hx, ht, hm⟩, hS⟩
    exact ⟨hx, (mem_finiteImageLaws_iff_exists_realFeasible x.1 hx x.2).2 ⟨_, _, ht, hm, hS⟩⟩
  · rintro ⟨hx, hq⟩
    obtain ⟨N, t, ht, hm, hS⟩ := (mem_finiteImageLaws_iff_exists_realFeasible x.1 hx x.2).1 hq
    refine ⟨Encodable.encode (N, t), ?_⟩
    simp only [Denumerable.ofNat_encode]
    exact ⟨⟨hx, ht, hm⟩, hS⟩

/-- **Membership in `F(P)` is computably enumerable for a fixed poset**, from the uniform
version. -/
theorem finiteMembershipRE_of_finiteMembershipREUniform (h : FiniteMembershipREUniform) :
    FiniteMembershipRE := by
  intro P _ _ _ _ _
  refine (REPred.preimage (f := fun q => (posetCodeOf P, RatVec.toNat q)) h
    ((Computable.const _).pair primrec_ratVec_toNat.to_comp)).of_eq fun q => Iff.symm ?_
  dsimp only
  refine ⟨fun hq => ⟨isPartialOrder_posetCodeOf P, ?_⟩, fun ⟨_, hq⟩ => ?_⟩
  · convert comp_orderIso_mem_finiteImageLaws (posetCodeIso P).symm hq using 1
    funext a
    simp [← onPoset_toNat_comp_posetCodeIso]
  · rw [← onPoset_toNat_comp_posetCodeIso]
    exact comp_orderIso_mem_finiteImageLaws (posetCodeIso P) hq

end PosetLaws.Undecidability
