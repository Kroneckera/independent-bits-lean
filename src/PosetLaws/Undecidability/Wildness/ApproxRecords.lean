/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.PolygonCompare
public import PosetLaws.Undecidability.Wildness.Loci
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Records that approximate a ratio

Let `cO` be a name of a set `O`, and let the codes `cr`, `cε` show that `r, ε : O → (0, ∞)` are
computable continuous for it. A record `ρ = (a, b, p)` approximates the ratio (`IsApproxRecord`) if
`b ≥ b₀`, its closed window `J` is certified for `cO`, and at some precision `k` the polygons
computed by `cr` and `cε` on `J` show `(p/b)² (1 + 1/b) < r + ε` and `r - ε < (p/b)² / (1 + 1/b)` on
`J` (`IsApproxRecord.bounds`).

These records form a computably enumerable relation (`rePred_isApproxRecord`), and their windows
cover exactly `O` (`union_isApproxRecord_eq`), since near every point of `O` there are records of
every large scale with `(p/b)²` close to `r` (`exists_isApproxRecord`). Outline: GUIDE.md §11.11.
-/

@[expose] public section

open Filter Set Nat.Partrec Topology

namespace PosetLaws.Undecidability.Wildness

/-! ### Records that approximate a ratio -/

/-- The upper test threshold `(p/b)² (1 + 1/b) + 2^(1-k)` of a record at the precision `k`. -/
def Record.upperThreshold (ρ : Record) (k : ℕ) : ℚ :=
  ((ρ.p : ℚ) / ρ.b) ^ 2 * (1 + 1 / ρ.b) + 2 * ((2 : ℚ) ^ k)⁻¹

/-- The lower test threshold `2^(1-k) - (p/b)² / (1 + 1/b)` of a record at the precision `k`. -/
def Record.lowerThreshold (ρ : Record) (k : ℕ) : ℚ :=
  2 * ((2 : ℚ) ^ k)⁻¹ - ((ρ.p : ℚ) / ρ.b) ^ 2 / (1 + 1 / ρ.b)

/-- A record approximates the ratio for the codes `x = (cO, cr, cε)`: `b ≥ b₀`, its closed window
`J` is certified for `cO` by some `F`, and at some precision `k` the polygons `P`, `Q` output by
`cr` and `cε` on `(J, F, k)` satisfy `(p/b)² (1 + 1/b) + 2^(1-k) ≤ P + Q/2` and
`P - Q/2 ≤ (p/b)² / (1 + 1/b) - 2^(1-k)` on `J`. -/
def IsApproxRecord (b₀ : ℕ) (x : Code × Code × Code) (ρ : Record) : Prop :=
  b₀ ≤ ρ.b ∧ ∃ (F : List ℕ) (k : ℕ) (P Q : RatPolygon), IsCertifiedInterval x.1 ρ.unitWindow F ∧
    P ∈ x.2.1.evalDecode (ρ.unitWindow, F, k) ∧ Q ∈ x.2.2.evalDecode (ρ.unitWindow, F, k) ∧
    P.IsValid ∧ Q.IsValid ∧
    (∀ y ∈ Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2,
      ((ρ.upperThreshold k : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * P.eval y + ((1 / 2 : ℚ) : ℝ) * Q.eval y) ∧
    ∀ y ∈ Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2,
      ((ρ.lowerThreshold k : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) * P.eval y + ((1 / 2 : ℚ) : ℝ) * Q.eval y

/-- The upper test threshold is primitive recursive in the record and the precision. -/
theorem Record.primrec_upperThreshold : Primrec fun q : Record × ℕ => q.1.upperThreshold q.2 := by
  have hp := Primrec.rat_natCast.comp (Record.primrec_p.comp (Primrec.fst (α := Record) (β := ℕ)))
  have hb := Primrec.rat_natCast.comp (Record.primrec_b.comp (Primrec.fst (α := Record) (β := ℕ)))
  have hk := Primrec.rat_inv_two_pow.comp (Primrec.snd (α := Record) (β := ℕ))
  have hdiv := Primrec.rat_div.comp hp hb
  have hsq := Primrec.rat_pow.comp hdiv (Primrec.const 2)
  have hone := Primrec.rat_add.comp (Primrec.const (1 : ℚ))
    (Primrec.rat_div.comp (Primrec.const (1 : ℚ)) hb)
  have h1 := Primrec.rat_mul.comp hsq hone
  have h2 := Primrec.rat_mul.comp (Primrec.const (2 : ℚ)) hk
  exact (Primrec.rat_add.comp h1 h2).of_eq fun q => rfl

/-- The lower test threshold is primitive recursive in the record and the precision. -/
theorem Record.primrec_lowerThreshold : Primrec fun q : Record × ℕ => q.1.lowerThreshold q.2 := by
  have hp := Primrec.rat_natCast.comp (Record.primrec_p.comp (Primrec.fst (α := Record) (β := ℕ)))
  have hb := Primrec.rat_natCast.comp (Record.primrec_b.comp (Primrec.fst (α := Record) (β := ℕ)))
  have hk := Primrec.rat_inv_two_pow.comp (Primrec.snd (α := Record) (β := ℕ))
  have hdiv := Primrec.rat_div.comp hp hb
  have hsq := Primrec.rat_pow.comp hdiv (Primrec.const 2)
  have hone := Primrec.rat_add.comp (Primrec.const (1 : ℚ))
    (Primrec.rat_div.comp (Primrec.const (1 : ℚ)) hb)
  have h1 := Primrec.rat_mul.comp (Primrec.const (2 : ℚ)) hk
  have h2 := Primrec.rat_div.comp hsq hone
  exact (Primrec.rat_sub.comp h1 h2).of_eq fun q => rfl

/-- Approximating records form a computably enumerable relation. -/
theorem rePred_isApproxRecord (b₀ : ℕ) :
    REPred fun x : (Code × Code × Code) × Record => IsApproxRecord b₀ x.1 x.2 := by
  -- coordinates of `z = (x, w)`, with `w = (F, k, P, Q)`
  have hR := Primrec.snd.comp (Primrec.fst (α := (Code × Code × Code) × Record)
    (β := List ℕ × ℕ × RatPolygon × RatPolygon))
  have hcO := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (Code × Code × Code) × Record)
    (β := List ℕ × ℕ × RatPolygon × RatPolygon)))
  have hcr := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.fst (α := (Code × Code × Code) × Record) (β := List ℕ × ℕ × RatPolygon × RatPolygon))))
  have hcε := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.fst (α := (Code × Code × Code) × Record) (β := List ℕ × ℕ × RatPolygon × RatPolygon))))
  have hF := Primrec.fst.comp (Primrec.snd (α := (Code × Code × Code) × Record)
    (β := List ℕ × ℕ × RatPolygon × RatPolygon))
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := (Code × Code × Code) × Record)
    (β := List ℕ × ℕ × RatPolygon × RatPolygon)))
  have hP := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd
    (α := (Code × Code × Code) × Record) (β := List ℕ × ℕ × RatPolygon × RatPolygon))))
  have hQ := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd
    (α := (Code × Code × Code) × Record) (β := List ℕ × ℕ × RatPolygon × RatPolygon))))
  have hJ := Record.primrec_unitWindow.comp hR
  have hJFk := Primrec.pair hJ (Primrec.pair hF hk)
  -- the certified interval
  have hB := rePred_isCertifiedInterval.preimage (Primrec.pair hcO (Primrec.pair hJ hF)).to_comp
  -- the outputs of the polygon codes
  have hC := (Nat.Partrec.Code.rePred_mem_evalDecode (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).preimage (Primrec.pair hcr (Primrec.pair hJFk hP)).to_comp
  have hD := (Nat.Partrec.Code.rePred_mem_evalDecode (α := (ℚ × ℚ) × List ℕ × ℕ)
    (β := RatPolygon)).preimage (Primrec.pair hcε (Primrec.pair hJFk hQ)).to_comp
  -- the scale bound and the two polygon inequalities
  have hA := PrimrecRel.comp Primrec.nat_le (Primrec.const b₀) (Record.primrec_b.comp hR)
  have hf1 := Primrec.pair (Primrec.pair hP hQ) (Primrec.pair hJ (Primrec.pair
    (Primrec.const (1 : ℚ)) (Primrec.pair (Primrec.const (1 / 2 : ℚ))
      (Record.primrec_upperThreshold.comp (Primrec.pair hR hk)))))
  have hf2 := Primrec.pair (Primrec.pair hP hQ) (Primrec.pair hJ (Primrec.pair
    (Primrec.const (-1 : ℚ)) (Primrec.pair (Primrec.const (1 / 2 : ℚ))
      (Record.primrec_lowerThreshold.comp (Primrec.pair hR hk)))))
  have hE1 := RatPolygon.primrecPred_forall_le_add.comp hf1
  have hE2 := RatPolygon.primrecPred_forall_le_add.comp hf2
  have hPrim := PrimrecPred.and hA (PrimrecPred.and hE1 hE2)
  have hAll := REPred.and hB (REPred.and hC (REPred.and hD
    (ComputablePred.to_re (PrimrecPred.computablePred hPrim))))
  refine (REPred.exists (p := fun (x : (Code × Code × Code) × Record)
      (w : List ℕ × ℕ × RatPolygon × RatPolygon) =>
      IsCertifiedInterval x.1.1 x.2.unitWindow w.1 ∧
      w.2.2.1 ∈ x.1.2.1.evalDecode (x.2.unitWindow, w.1, w.2.1) ∧
      w.2.2.2 ∈ x.1.2.2.evalDecode (x.2.unitWindow, w.1, w.2.1) ∧
      b₀ ≤ x.2.b ∧
      ((w.2.2.1.IsValid ∧ w.2.2.2.IsValid ∧
        ∀ y ∈ Icc (x.2.unitWindow.1 : ℝ) x.2.unitWindow.2,
          ((x.2.upperThreshold w.2.1 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * w.2.2.1.eval y +
            ((1 / 2 : ℚ) : ℝ) * w.2.2.2.eval y) ∧
       (w.2.2.1.IsValid ∧ w.2.2.2.IsValid ∧
        ∀ y ∈ Icc (x.2.unitWindow.1 : ℝ) x.2.unitWindow.2,
          ((x.2.lowerThreshold w.2.1 : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) * w.2.2.1.eval y +
            ((1 / 2 : ℚ) : ℝ) * w.2.2.2.eval y))) hAll).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨F, k, P, Q⟩, hc, hP', hQ', hb, ⟨hPv, hQv, hu⟩, ⟨-, -, hl⟩⟩
    exact ⟨hb, F, k, P, Q, hc, hP', hQ', hPv, hQv, hu, hl⟩
  · rintro ⟨hb, F, k, P, Q, hc, hP', hQ', hPv, hQv, hu, hl⟩
    exact ⟨(F, k, P, Q), hc, hP', hQ', hb, ⟨hPv, hQv, hu⟩, ⟨hPv, hQv, hl⟩⟩

section Approx

variable {cO cr cε : Code} {O : Set ℝ} {r ε : ℝ → ℝ}

/-- **Soundness**: on the closed window of an approximating record, `y ∈ O` and
`r - ε < (p/b)² / (1 + 1/b) ≤ (p/b)² (1 + 1/b) < r + ε`. -/
theorem IsApproxRecord.bounds (hO : IsUnitOpenName cO O) (hr : IsComputableContinuousFor cO cr r)
    (hε : IsComputableContinuousFor cO cε ε) (hεpos : ∀ y ∈ O, 0 < ε y) {b₀ : ℕ} {ρ : Record}
    (h : IsApproxRecord b₀ (cO, cr, cε) ρ) {y : ℝ}
    (hy : y ∈ Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2) :
    y ∈ O ∧ ((ρ.p : ℝ) / ρ.b) ^ 2 * (1 + 1 / (ρ.b : ℝ)) < r y + ε y ∧
      r y - ε y < ((ρ.p : ℝ) / ρ.b) ^ 2 / (1 + 1 / (ρ.b : ℝ)) := by
  obtain ⟨-, F, k, P, Q, hF, hP, hQ, -, -, hup, hlo⟩ := h
  have hyO : y ∈ O := IsCertifiedInterval.subset hO hF hy
  obtain ⟨P', hP', -, hPe⟩ := hr ρ.unitWindow F k hF
  obtain ⟨Q', hQ', -, hQe⟩ := hε ρ.unitWindow F k hF
  obtain rfl := Part.mem_unique hP hP'
  obtain rfl := Part.mem_unique hQ hQ'
  have hεy : 0 < ε y := hεpos y hyO
  have ht : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hPy := abs_le.1 (hPe y hy)
  have hQy := abs_le.1 (hQe y hy)
  have hu := hup y hy
  have hl := hlo y hy
  simp only [Record.upperThreshold, Record.lowerThreshold] at hu hl
  push_cast at hu hl
  refine ⟨hyO, ?_, ?_⟩
  · linarith [hPy.1, hPy.2, hQy.1, hQy.2]
  · linarith [hPy.1, hPy.2, hQy.1, hQy.2]

/-- Near a point of `[0, 1]` there are records of every large scale whose window contains the
point, whose closed window is within `η`, and whose `(p/b)²` is within `θ` of a given `s > 0`
with `(p/b)² / b ≤ θ`. -/
theorem exists_record_near {y : ℝ} (hy : y ∈ Icc 0 1) {s : ℝ} (hs : 0 < s) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (b₀ : ℕ) :
    ∃ ρ : Record, b₀ ≤ ρ.b ∧ y ∈ ratIoo ρ.window ∧
      Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 ⊆ Icc (y - η) (y + η) ∧
      |((ρ.p : ℝ) / ρ.b) ^ 2 - s| ≤ θ ∧ ((ρ.p : ℝ) / ρ.b) ^ 2 / ρ.b ≤ θ := by
  -- `p = ⌈√s b⌉` for a large `b`
  have hT : Tendsto (fun b : ℕ => (⌈√s * b⌉₊ : ℝ) / b) atTop (𝓝 √s) :=
    (tendsto_nat_ceil_mul_div_atTop s.sqrt_nonneg).comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun b : ℕ => ((⌈√s * b⌉₊ : ℝ) / b) ^ 2) atTop (𝓝 s) := by
    simpa only [Real.sq_sqrt hs.le] using hT.pow 2
  obtain ⟨b, h1, h2, h3, hb⟩ := ((Metric.tendsto_nhds.1 hsq θ hθ).and
    (((hsq.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hθ).and
      (((tendsto_const_div_atTop_nhds_zero_nat 2).eventually_lt_const hη).and
        (eventually_ge_atTop (max b₀ 8))))).exists
  have hb8 : 8 ≤ b := (le_max_right _ _).trans hb
  have hp : 1 ≤ ⌈√s * b⌉₊ :=
    Nat.ceil_pos.2 (mul_pos (Real.sqrt_pos.2 hs) (Nat.cast_pos.2 (by omega)))
  obtain ⟨ρ, hρb, hρp, hyw, hsub⟩ := Record.exists_record_of_scale hy hb8 hp
  rw [← hρp, ← hρb] at h1 h2
  exact ⟨ρ, hρb ▸ (le_max_left _ _).trans hb, hyw,
    hsub.trans (Icc_subset_Icc (by linarith) (by linarith)), h1.le, h2.le⟩

/-- Near a point of `O`, relative to `[0, 1]`, the points are in `O` and `r`, `ε` vary by at most
`θ`. -/
theorem exists_near_bounds (hO : IsUnitOpenName cO O) (hr : IsComputableContinuousFor cO cr r)
    (hε : IsComputableContinuousFor cO cε ε) {y : ℝ} (hy : y ∈ O) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η > 0, ∀ z ∈ Icc (0 : ℝ) 1, |z - y| ≤ η → z ∈ O ∧ |r z - r y| ≤ θ ∧ |ε z - ε y| ≤ θ := by
  obtain ⟨-, n, I, hnI, hyI⟩ := hO.mem_iff.1 hy
  have hI := mem_ratIoo.1 hyI
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, η₀ = min (y - (I.1 : ℝ)) ((I.2 : ℝ) - y) / 2 := ⟨_, rfl⟩
  have hη₀pos : 0 < η₀ := by
    rw [hη₀]
    exact half_pos (lt_min (sub_pos.2 hI.1) (sub_pos.2 hI.2))
  have hη₀lo : η₀ < y - (I.1 : ℝ) := by
    have := min_le_left (y - (I.1 : ℝ)) ((I.2 : ℝ) - y)
    have := sub_pos.2 hI.1
    rw [hη₀]
    linarith
  have hη₀hi : η₀ < (I.2 : ℝ) - y := by
    have := min_le_right (y - (I.1 : ℝ)) ((I.2 : ℝ) - y)
    have := sub_pos.2 hI.2
    rw [hη₀]
    linarith
  have hloc : ∀ z ∈ Icc (0 : ℝ) 1, |z - y| ≤ η₀ → z ∈ O := by
    intro z hz hzη
    obtain ⟨h1, h2⟩ := abs_le.1 hzη
    exact hO.mem_iff.2 ⟨hz, n, I, hnI, mem_ratIoo.2 ⟨by linarith, by linarith⟩⟩
  have hrc : ContinuousOn r O := IsComputableContinuousFor.continuousOn hO hr
  have hεc : ContinuousOn ε O := IsComputableContinuousFor.continuousOn hO hε
  obtain ⟨δr, hδr, hδr'⟩ := Metric.continuousWithinAt_iff.1 (hrc y hy) θ hθ
  obtain ⟨δε, hδε, hδε'⟩ := Metric.continuousWithinAt_iff.1 (hεc y hy) θ hθ
  refine ⟨min η₀ (min (δr / 2) (δε / 2)), lt_min hη₀pos (lt_min (half_pos hδr) (half_pos hδε)),
    fun z hz hzy => ?_⟩
  have hzη₀ : |z - y| ≤ η₀ := hzy.trans (min_le_left _ _)
  have hzr : |z - y| ≤ δr / 2 := hzy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzε : |z - y| ≤ δε / 2 := hzy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hzO : z ∈ O := hloc z hz hzη₀
  have hdr : dist z y < δr := by rw [Real.dist_eq]; linarith
  have hde : dist z y < δε := by rw [Real.dist_eq]; linarith
  refine ⟨hzO, ?_, ?_⟩
  · have h := hδr' hzO hdr
    rw [Real.dist_eq] at h
    exact h.le
  · have h := hδε' hzO hde
    rw [Real.dist_eq] at h
    exact h.le

/-- **Coverage**: every point of `O` lies in the window of an approximating record. -/
theorem exists_isApproxRecord (hO : IsUnitOpenName cO O) (hr : IsComputableContinuousFor cO cr r)
    (hε : IsComputableContinuousFor cO cε ε) (hrpos : ∀ y ∈ O, 0 < r y)
    (hεpos : ∀ y ∈ O, 0 < ε y) (b₀ : ℕ) {y : ℝ} (hy : y ∈ O) :
    ∃ ρ, IsApproxRecord b₀ (cO, cr, cε) ρ ∧ y ∈ ratIoo ρ.window := by
  have hy01 : y ∈ Icc (0 : ℝ) 1 := hO.subset_Icc hy
  have hs : 0 < r y := hrpos y hy
  have he : 0 < ε y := hεpos y hy
  have hθ : 0 < ε y / 16 := div_pos he (by norm_num)
  obtain ⟨η, hη, hnear⟩ := exists_near_bounds hO hr hε hy hθ
  obtain ⟨ρ, hb, hyw, hJη, hu, hur⟩ := exists_record_near hy01 hs hθ hη b₀
  obtain ⟨h0, h12, h1⟩ := Record.unitWindow_bounds ρ
  have hJ01 : Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 ⊆ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨le_trans (by exact_mod_cast h0) hz.1, le_trans hz.2 (by exact_mod_cast h1)⟩
  have hJnear : ∀ z ∈ Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2,
      z ∈ O ∧ |r z - r y| ≤ ε y / 16 ∧ |ε z - ε y| ≤ ε y / 16 := by
    intro z hz
    have hzη := hJη hz
    rw [mem_Icc] at hzη
    exact hnear z (hJ01 hz) (abs_le.2 ⟨by linarith [hzη.1], by linarith [hzη.2]⟩)
  have hJO : Icc (ρ.unitWindow.1 : ℝ) ρ.unitWindow.2 ⊆ O := fun z hz => (hJnear z hz).1
  obtain ⟨F, hF⟩ := (hO.exists_isCertifiedInterval_iff h0 h12 h1).2 hJO
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hθ (show (1 / 2 : ℝ) < 1 by norm_num)
  have ht : ((2 : ℝ) ^ k)⁻¹ ≤ ε y / 16 := by
    calc ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow, one_div]
      _ ≤ ε y / 16 := hk.le
  obtain ⟨P, hP, hPv, hPa⟩ := hr _ F k hF
  obtain ⟨Q, hQ, hQv, hQa⟩ := hε _ F k hF
  have hb8 := ρ.eight_le_b
  have hbpos : (0 : ℝ) < ρ.b := by
    have : 0 < ρ.b := by omega
    exact_mod_cast this
  have hw : ((ρ.p : ℝ) / ρ.b) ^ 2 - ((ρ.p : ℝ) / ρ.b) ^ 2 / ρ.b ≤
      ((ρ.p : ℝ) / ρ.b) ^ 2 / (1 + 1 / (ρ.b : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hid : (((ρ.p : ℝ) / ρ.b) ^ 2 - ((ρ.p : ℝ) / ρ.b) ^ 2 / ρ.b) * (1 + 1 / (ρ.b : ℝ)) =
        ((ρ.p : ℝ) / ρ.b) ^ 2 - ((ρ.p : ℝ) / ρ.b) ^ 2 / (ρ.b : ℝ) ^ 2 := by
      field_simp
      ring
    rw [hid]
    have : 0 ≤ ((ρ.p : ℝ) / ρ.b) ^ 2 / (ρ.b : ℝ) ^ 2 := by positivity
    linarith
  have hexp : ((ρ.p : ℝ) / ρ.b) ^ 2 * (1 + 1 / (ρ.b : ℝ)) =
      ((ρ.p : ℝ) / ρ.b) ^ 2 + ((ρ.p : ℝ) / ρ.b) ^ 2 / ρ.b := by ring
  have hUp : ((ρ.upperThreshold k : ℚ) : ℝ) =
      ((ρ.p : ℝ) / ρ.b) ^ 2 * (1 + 1 / (ρ.b : ℝ)) + 2 * ((2 : ℝ) ^ k)⁻¹ := by
    unfold Record.upperThreshold
    push_cast
    ring
  have hLo : ((ρ.lowerThreshold k : ℚ) : ℝ) =
      2 * ((2 : ℝ) ^ k)⁻¹ - ((ρ.p : ℝ) / ρ.b) ^ 2 / (1 + 1 / (ρ.b : ℝ)) := by
    unfold Record.lowerThreshold
    push_cast
    ring
  have h1' : ((1 : ℚ) : ℝ) = 1 := by norm_num
  have h2' : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hm1' : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  refine ⟨ρ, ?_, hyw⟩
  unfold IsApproxRecord
  refine ⟨hb, F, k, P, Q, hF, hP, hQ, hPv, hQv, ?_, ?_⟩
  · intro z hz
    obtain ⟨-, hrz, hεz⟩ := hJnear z hz
    obtain ⟨hPz1, hPz2⟩ := abs_le.1 (hPa z hz)
    obtain ⟨hQz1, hQz2⟩ := abs_le.1 (hQa z hz)
    obtain ⟨hrz1, hrz2⟩ := abs_le.1 hrz
    obtain ⟨hεz1, hεz2⟩ := abs_le.1 hεz
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    rw [hUp, h1', h2', hexp]
    linarith
  · intro z hz
    obtain ⟨-, hrz, hεz⟩ := hJnear z hz
    obtain ⟨hPz1, hPz2⟩ := abs_le.1 (hPa z hz)
    obtain ⟨hQz1, hQz2⟩ := abs_le.1 (hQa z hz)
    obtain ⟨hrz1, hrz2⟩ := abs_le.1 hrz
    obtain ⟨hεz1, hεz2⟩ := abs_le.1 hεz
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    rw [hLo, hm1', h2']
    linarith

/-- **The windows of the approximating records cover exactly `O`.** -/
theorem union_isApproxRecord_eq (hO : IsUnitOpenName cO O)
    (hr : IsComputableContinuousFor cO cr r) (hε : IsComputableContinuousFor cO cε ε)
    (hrpos : ∀ y ∈ O, 0 < r y) (hεpos : ∀ y ∈ O, 0 < ε y) (b₀ : ℕ) :
    Icc 0 1 ∩ ⋃ I ∈ {I | ∃ ρ, IsApproxRecord b₀ (cO, cr, cε) ρ ∧ I = ρ.window}, ratIoo I = O := by
  ext y
  constructor
  · rintro ⟨hy01, hy⟩
    obtain ⟨I, hI, hyI⟩ := mem_iUnion₂.1 hy
    obtain ⟨ρ, hρ, rfl⟩ := hI
    have hsub := Record.Icc_inter_ratIoo_window_subset ρ ⟨hy01, hyI⟩
    exact (IsApproxRecord.bounds hO hr hε hεpos hρ hsub).1
  · intro hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 := hO.subset_Icc hy
    obtain ⟨ρ, hρ, hyw⟩ := exists_isApproxRecord hO hr hε hrpos hεpos b₀ hy
    exact ⟨hy01, mem_iUnion₂.2 ⟨ρ.window, ⟨ρ, hρ, rfl⟩, hyw⟩⟩

end Approx

end PosetLaws.Undecidability.Wildness
