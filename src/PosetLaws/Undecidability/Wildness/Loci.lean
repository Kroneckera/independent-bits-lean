/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Statements
public import PosetLaws.Undecidability.Wildness.ReaderBasic
public import PosetLaws.Undecidability.Wildness.TableRE
public import PosetLaws.Undecidability.Wildness.Lipschitz
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import ComputableAnalysis.Computability.Real.Certified

/-!
# The positive loci of the excess

Statement 1 of the wildness readers (`PositiveLoci`), for the cap excess `D = capExcess f` of an
objective with reader data for the fixed table (`ReaderData.positiveLoci`): the domains
`dom R_e = {y ∈ [0, 1] : D(q_e(y)) > 0}` are exactly the effectively open subsets of `[0, 1]`, a
name of `dom R_e` is computable from `e`, and an address `e` with `dom R_e = O` is computable from
a name of `O`.

The record `ρ = (a, b, p)` has the window `(a/b, (a+2)/b)` (`Record.window`), where its ramp is
positive (`Record.ramp_pos_iff`), and the closed window `[a/b, (a+2)/b] ∩ [0, 1]`
(`Record.unitWindow`). By the lower and upper bounds of the reader data, `D(2^l q_e(y)) > 0`
exactly when some record of the table at `e` is active at `y`
(`ReaderData.capExcess_pos_iff_active`), and then `D(2^l q_e(y))` is at most the upper bound of
an active record, since the cap maximum is attained (`ReaderData.exists_active_capExcess_le`). So
`dom R_e` is the trace on `[0, 1]` of the windows of the records at `e`
(`ReaderData.capRatioDom_eq`); the fixed table is computably enumerable, so these windows give a
name computable from `e`. Conversely, the records with `p = 1` whose closed window has a
certificate for a name of `O` (`nameRecords`) form a computably enumerable set whose windows cover
exactly `O` (`IsUnitOpenName.union_nameRecords`), and they are the records `Rec_i` of an index `i`
computable from the name; the address is `2i + 1`.

Outline: GUIDE.md §11.10.
-/

@[expose] public section

open Set MvPolynomial Nat.Partrec
open PosetLaws.Undecidability.FourPortPrice

namespace PosetLaws.Undecidability.Wildness

/-! ### Windows of records -/

namespace Record

/-- The window `(a/b, (a+2)/b)` of a record, as a rational interval. -/
def window (ρ : Record) : ℚ × ℚ :=
  ((ρ.a : ℚ) / ρ.b, ((ρ.a : ℚ) + 2) / ρ.b)

/-- The closed window `[a/b, (a+2)/b] ∩ [0, 1]` of a record, as a rational interval. -/
def unitWindow (ρ : Record) : ℚ × ℚ :=
  (max 0 ((ρ.a : ℚ) / ρ.b), min 1 (((ρ.a : ℚ) + 2) / ρ.b))

/-- The ramp of a record is positive exactly on its window. -/
theorem ramp_pos_iff (ρ : Record) (y : ℝ) : 0 < ρ.ramp y ↔ y ∈ ratIoo ρ.window := by
  have hb : (0 : ℝ) < ρ.b := Nat.cast_pos.2 (by have := ρ.eight_le_b; omega)
  rw [ramp, tent_pos_iff]
  simp only [ratIoo, window, Set.mem_Ioo]
  push_cast
  rw [div_lt_iff₀ hb, lt_div_iff₀ hb]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The closed window is a nonempty interval in `[0, 1]`. -/
theorem unitWindow_bounds (ρ : Record) :
    0 ≤ ρ.unitWindow.1 ∧ ρ.unitWindow.1 ≤ ρ.unitWindow.2 ∧ ρ.unitWindow.2 ≤ 1 := by
  have hb : (0 : ℚ) < ρ.b := Nat.cast_pos.2 (by have := ρ.eight_le_b; omega)
  have ha : (ρ.a : ℚ) < ρ.b := by exact_mod_cast ρ.a_lt_b
  have ha' : (-1 : ℚ) ≤ ρ.a := by exact_mod_cast ρ.neg_one_le_a
  have h1 : (ρ.a : ℚ) / ρ.b < 1 := (div_lt_one hb).2 ha
  have h2 : 0 < ((ρ.a : ℚ) + 2) / ρ.b := div_pos (by linarith) hb
  have h3 : (ρ.a : ℚ) / ρ.b ≤ ((ρ.a : ℚ) + 2) / ρ.b := by
    gcongr
    linarith
  simp only [unitWindow]
  exact ⟨le_max_left _ _, le_min (max_le zero_le_one h1.le) (max_le h2.le h3), min_le_left _ _⟩

/-- The trace of the window on `[0, 1]` lies in the closed window. -/
theorem Icc_inter_ratIoo_window_subset (ρ : Record) :
    Icc 0 1 ∩ ratIoo ρ.window ⊆ Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 := by
  rintro y ⟨⟨h0, h1⟩, hy⟩
  have hy2 : (((ρ.a : ℚ) / ρ.b : ℚ) : ℝ) < y ∧
      y < ((((ρ.a : ℚ) + 2) / ρ.b : ℚ) : ℝ) := hy
  simp only [unitWindow, Set.mem_Icc, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
  exact ⟨max_le h0 hy2.1.le, le_min h1 hy2.2.le⟩

/-- The window of a record is primitive recursive. -/
theorem primrec_window : Primrec window := by
  have haq : Primrec fun ρ : Record => ((ρ.a : ℤ) : ℚ) := Primrec.rat_intCast.comp primrec_a
  have hbq : Primrec fun ρ : Record => ((ρ.b : ℕ) : ℚ) := Primrec.rat_natCast.comp primrec_b
  have h2 : Primrec fun _ : Record => (2 : ℚ) := Primrec.const 2
  have hw1 : Primrec fun ρ : Record => (ρ.a : ℚ) / ρ.b :=
    Primrec₂.comp Primrec.rat_div haq hbq
  have hw2 : Primrec fun ρ : Record => ((ρ.a : ℚ) + 2) / ρ.b :=
    Primrec₂.comp Primrec.rat_div (Primrec₂.comp Primrec.rat_add haq h2) hbq
  exact Primrec.pair hw1 hw2

/-- The closed window of a record is primitive recursive. -/
theorem primrec_unitWindow : Primrec unitWindow := by
  have hA : Primrec fun ρ : Record => ρ.window.1 := Primrec.fst.comp primrec_window
  have hB : Primrec fun ρ : Record => ρ.window.2 := Primrec.snd.comp primrec_window
  have h0 : Primrec fun _ : Record => (0 : ℚ) := Primrec.const 0
  have h1 : Primrec fun _ : Record => (1 : ℚ) := Primrec.const 1
  exact Primrec.pair (Primrec₂.comp Primrec.rat_max h0 hA) (Primrec₂.comp Primrec.rat_min h1 hB)

/-- At every scale `b ≥ 8` and numerator `p ≥ 1` there is a record whose window contains a given
point of `[0, 1]` (offset `a = ⌈b y⌉ - 1`) and whose closed window is within `2/b` of it. -/
theorem exists_record_of_scale {y : ℝ} (hy : y ∈ Icc 0 1) {b p : ℕ} (hb : 8 ≤ b) (hp : 1 ≤ p) :
    ∃ ρ : Record, ρ.b = b ∧ ρ.p = p ∧ y ∈ ratIoo ρ.window ∧
      Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 ⊆ Icc (y - 2 / b) (y + 2 / b) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hbne : (b : ℝ) ≠ 0 := hbR.ne'
  have hbY : (b : ℝ) * y ≤ b := mul_le_of_le_one_right (Nat.cast_nonneg _) hy1
  have he : (2 / (b : ℝ)) * b = 2 := by field_simp
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = ⌈(b : ℝ) * y⌉ := ⟨_, rfl⟩
  have h1 : (b : ℝ) * y ≤ c := by rw [hc]; exact Int.le_ceil _
  have h2 : (c : ℝ) < (b : ℝ) * y + 1 := by rw [hc]; exact Int.ceil_lt_add_one _
  have h0 : (0 : ℝ) ≤ c := le_trans (mul_nonneg (Nat.cast_nonneg _) hy0) h1
  have h0' : 0 ≤ c := by exact_mod_cast h0
  have hcb : (c : ℝ) < ((b : ℤ) : ℝ) + 1 := by push_cast; linarith
  have hcb' : c < (b : ℤ) + 1 := by exact_mod_cast hcb
  refine ⟨⟨c - 1, b, p, hb, hp, by omega, by omega⟩, rfl, rfl, ?_, ?_⟩
  · simp only [ratIoo, window, Set.mem_Ioo]
    push_cast
    rw [div_lt_iff₀ hbR, lt_div_iff₀ hbR]
    constructor <;> linarith
  · rintro t ⟨ht1, ht2⟩
    refine Set.mem_Icc.2 ⟨?_, ?_⟩
    · refine le_trans ?_ ht1
      simp only [unitWindow]
      rw [Rat.cast_max]
      refine le_trans ?_ (le_max_right _ _)
      push_cast
      rw [le_div_iff₀ hbR]
      nlinarith
    · refine le_trans ht2 ?_
      simp only [unitWindow]
      rw [Rat.cast_min]
      refine le_trans (min_le_right _ _) ?_
      push_cast
      rw [div_le_iff₀ hbR]
      nlinarith

end Record

/-! ### The positive loci of the excess -/

variable {T : Set (ℕ × Record)} {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ} {c ξ : ℚ} {C K : ℝ}
  {S : ℕ → Record → ℕ}

/-- **Upper bound by an active record**: a positive `D(2^l q_e(y))` is at most
`c (1 + C / R_{e,ρ}) (N_e Λ_l)² (γ_ρ(y) / R_{e,ρ})^M` for some record `ρ` active at `y`. -/
theorem ReaderData.exists_active_capExcess_le (hR : ReaderData T d f c ξ C K S) {e : ℕ} {y : ℝ}
    (hy : y ∈ Icc 0 1) (l : Fin 2)
    (hpos : 0 < capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y)) :
    ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y ∧
      capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) ≤
        c * (1 + C / readerHeight S e ρ) * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
          (ρ.ramp y / readerHeight S e ρ) ^ priceExp := by
  have hτ : (0 : ℝ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hδ := (two_pow_mul_sampleCap_mem_Ioc hτ e hy l).1.le
  obtain ⟨μ, ⟨hμ, hμtop⟩, hval⟩ :=
    (isGreatest_capMax (continuous_aeval f).continuousOn (by omega) hδ).1
  rw [hR.capExcess_eq, ← hval] at hpos ⊢
  rcases hR.upper e y hy l μ hμ hμtop with h | ⟨ρ, hρT, hρpos, hbound⟩
  · exact absurd hpos h.not_gt
  · exact ⟨ρ, hρT, hρpos, hbound⟩

/-- The domain of `R_e` is the trace on `[0, 1]` of the windows of the records at `e`. -/
theorem ReaderData.capRatioDom_eq (hR : ReaderData T d f c ξ C K S) (e : ℕ) :
    capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ))) e =
      Icc 0 1 ∩ ⋃ I ∈ {I | ∃ ρ, (e, ρ) ∈ T ∧ I = ρ.window}, ratIoo I := by
  ext y
  simp only [capRatioDom, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
  refine and_congr_right fun hy => ?_
  have h := hR.capExcess_pos_iff_active e hy 0
  rw [Fin.val_zero, pow_zero, one_mul] at h
  rw [h]
  constructor
  · rintro ⟨ρ, hρ, hρy⟩
    exact ⟨ρ.window, ⟨ρ, hρ, rfl⟩, (ρ.ramp_pos_iff y).1 hρy⟩
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, hyρ⟩
    exact ⟨ρ, hρ, (ρ.ramp_pos_iff y).2 hyρ⟩

/-! ### Names from addresses and addresses from names -/

/-- The records listed for a code `c`: those with `p = 1` whose closed window is certified by
`c`. -/
def nameRecords (c : Code) : Set Record :=
  {ρ | ρ.p = 1 ∧ ∃ F, IsCertifiedInterval c ρ.unitWindow F}

/-- The records listed for a code form a computably enumerable relation. -/
theorem rePred_mem_nameRecords : REPred fun x : Code × Record => x.2 ∈ nameRecords x.1 := by
  have hp : Primrec fun x : Code × Record => x.2.p := Record.primrec_p.comp Primrec.snd
  change REPred fun x : Code × Record => x.2.p = 1 ∧ ∃ F, IsCertifiedInterval x.1 x.2.unitWindow F
  refine REPred.and ?_ ?_
  · refine ComputablePred.to_re (Computable.computablePred ?_)
    exact (Primrec.eq.comp hp (Primrec.const 1)).decide.to_comp
  · exact rePred_exists_isCertifiedInterval.preimage
      (f := fun x : Code × Record => (x.1, x.2.unitWindow))
      (Primrec.pair Primrec.fst (Record.primrec_unitWindow.comp Primrec.snd)).to_comp

/-- **The windows of the records listed for a name of `O` cover exactly `O`.** -/
theorem IsUnitOpenName.union_nameRecords {c : Code} {O : Set ℝ} (hc : IsUnitOpenName c O) :
    Icc 0 1 ∩ ⋃ I ∈ {I | ∃ ρ ∈ nameRecords c, I = ρ.window}, ratIoo I = O := by
  ext y
  constructor
  · rintro ⟨hy01, hyU⟩
    obtain ⟨I, hI, hyI⟩ := Set.mem_iUnion₂.1 hyU
    obtain ⟨ρ, hρ, hIρ⟩ := hI
    subst hIρ
    have hρ' : ρ.p = 1 ∧ ∃ F, IsCertifiedInterval c ρ.unitWindow F := hρ
    obtain ⟨F, hF⟩ := hρ'.2
    exact IsCertifiedInterval.subset hc hF (Record.Icc_inter_ratIoo_window_subset ρ ⟨hy01, hyI⟩)
  · intro hy
    obtain ⟨hy01, n0, I0, hI0, hyI0⟩ := hc.mem_iff.1 hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_ratIoo I0) y hyI0
    obtain ⟨b, hb8, hbε⟩ : ∃ b : ℕ, 8 ≤ b ∧ 2 / (b : ℝ) < ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N + 8, Nat.le_add_left 8 N, ?_⟩
      have hpos : (0 : ℝ) < ((N + 8 : ℕ) : ℝ) := by positivity
      have h2 : 2 / ε < ((N + 8 : ℕ) : ℝ) := lt_of_lt_of_le hN (by push_cast; linarith)
      have h3 := (div_lt_iff₀ hε).1 h2
      rw [div_lt_iff₀ hpos]
      linarith [mul_comm ε ((N + 8 : ℕ) : ℝ)]
    obtain ⟨ρ, -, hpρ, hyρ, hsub⟩ := Record.exists_record_of_scale hy01 hb8 (le_refl 1)
    have hU := ρ.unitWindow_bounds
    have hsubO : Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 ⊆ O := by
      rintro t ⟨ht1, ht2⟩
      obtain ⟨hs1, hs2⟩ := hsub (Set.mem_Icc.2 ⟨ht1, ht2⟩)
      have h0 : (0 : ℝ) ≤ t := le_trans (Rat.cast_nonneg.2 hU.1) ht1
      have h1 : t ≤ 1 := le_trans ht2 (by exact_mod_cast hU.2.2)
      refine hc.mem_iff.2 ⟨⟨h0, h1⟩, n0, I0, hI0, ?_⟩
      exact hball (Metric.mem_ball.2 (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith))
    obtain ⟨F, hF⟩ := (hc.exists_isCertifiedInterval_iff hU.1 hU.2.1 hU.2.2).2 hsubO
    have hmem : ρ ∈ nameRecords c := ⟨hpρ, F, hF⟩
    exact ⟨hy01, Set.mem_iUnion₂.2 ⟨ρ.window, ⟨ρ, hmem, rfl⟩, hyρ⟩⟩

/-- The pairs `((e, I), ρ)` with `(e, ρ)` in the fixed table and `I` the window of `ρ` form a
computably enumerable relation. -/
theorem rePred_mem_fixedTable_window :
    REPred fun x : (ℕ × (ℚ × ℚ)) × Record => (x.1.1, x.2) ∈ fixedTable ∧ x.1.2 = x.2.window := by
  refine REPred.and ?_ ?_
  · exact rePred_mem_fixedTable.preimage (f := fun x : (ℕ × (ℚ × ℚ)) × Record => (x.1.1, x.2))
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
  · refine ComputablePred.to_re (Computable.computablePred ?_)
    exact (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Record.primrec_window.comp Primrec.snd)).decide.to_comp

/-- **Statement 1 (positive loci)**, for an objective with reader data for the fixed table: the
domains of the ratios are exactly the effectively open subsets of `[0, 1]`, a name of `dom R_e` is
computable from `e`, and an address `e` with `dom R_e = O` is computable from a name of `O`. -/
theorem ReaderData.positiveLoci (hR : ReaderData fixedTable d f c ξ C K S) :
    PositiveLoci (capExcess f) (2 ^ (-(d + 2 : ℤ))) := by
  -- names from addresses
  obtain ⟨g, hg, hge⟩ := exists_computable_isUnitOpenName
    (p := fun e I => ∃ ρ, (e, ρ) ∈ fixedTable ∧ I = ρ.window)
    (REPred.exists (p := fun (x : ℕ × (ℚ × ℚ)) (ρ : Record) => (x.1, ρ) ∈ fixedTable ∧
      x.2 = ρ.window) rePred_mem_fixedTable_window)
  have hname : ∀ e, IsUnitOpenName (g e) (capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ))) e) :=
    fun e => hR.capRatioDom_eq e ▸ hge e
  -- addresses from names
  obtain ⟨k, hk, hke⟩ := Code.exists_computable_eval_dom_iff
    (p := fun c ρ => ρ ∈ nameRecords c) rePred_mem_nameRecords
  have haddr : ∀ c O, IsUnitOpenName c O →
      capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ))) (2 * Encodable.encode (k c) + 1) = O := by
    intro c O hc
    rw [hR.capRatioDom_eq, ← IsUnitOpenName.union_nameRecords hc]
    congr! 4 with I
    simp only [mem_ofPred_eq, mem_fixedTable_odd, mem_recordsOf, phi, Denumerable.ofNat_encode,
      hke]
  refine ⟨fun O => ⟨fun ⟨c, hc⟩ => ⟨_, haddr c O hc⟩, fun ⟨e, he⟩ => ⟨g e, he ▸ hname e⟩⟩,
    ⟨g, hg, hname⟩, fun c => 2 * Encodable.encode (k c) + 1, ?_, haddr⟩
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
    (Primrec.const 1)).to_comp.comp hk

end PosetLaws.Undecidability.Wildness
