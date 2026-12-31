/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Transfer
public import Percolation.Law.TwoPiece

/-!
# The reference square

Four independent bonds give explicit adjacent, diagonal, and corner probabilities.
See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Reference 4-cycle bond square -/

/-- The 4-cycle bond network on `Fin 4` with edge `i` joining `i` and `i + 1`. -/
def squareNet : Network (Fin 4) (Fin 4) :=
  Network.ofBonds fun i => s(i, i + 1)

/-- `squareNet` is a bond network. -/
theorem isBond_squareNet : squareNet.IsBond :=
  Network.isBond_ofBonds _

/-- The 4-terminal partition law of the independent 4-cycle with cyclic edge biases `r`. -/
noncomputable def bondSquareLaw (r : Fin 4 → ℝ) : Setoid (Fin 4) → ℝ :=
  squareNet.termLaw id r

/-- Unfolding of `bondSquareLaw`. -/
theorem bondSquareLaw_def (r : Fin 4 → ℝ) :
    bondSquareLaw r = squareNet.termLaw id r := rfl

/-- For `IsBias r`, `bondSquareLaw r` belongs to `bondLaws (Fin 4)`. -/
theorem bondSquareLaw_mem_bondLaws {r : Fin 4 → ℝ} (hr : IsBias r) :
    bondSquareLaw r ∈ bondLaws (Fin 4) :=
  squareNet.termLaw_mem_bondLaws isBond_squareNet id hr

/-- The probabilities of `bondSquareLaw r` sum to one. -/
theorem sum_bondSquareLaw (r : Fin 4 → ℝ) : ∑ π, bondSquareLaw r π = 1 :=
  squareNet.sum_termLaw_eq_one id r

/-- Cyclic shift symmetry of `bondSquareLaw`: shifting terminals by `+ 1` shifts biases by `+ 1`. -/
theorem lawComap_add_one_bondSquareLaw (r : Fin 4 → ℝ) :
    lawComap (fun i : Fin 4 => i + 1) (bondSquareLaw r) =
      bondSquareLaw (fun i : Fin 4 => r (i + 1)) := by
  rw [bondSquareLaw_def, bondSquareLaw_def, Network.lawComap_termLaw]
  funext π
  rw [Network.termLaw_apply, Network.termLaw_apply]
  let eShift : Fin 4 ≃ Fin 4 := Equiv.addRight (1 : Fin 4)
  have hpush := bernProb_comp_equiv (e := eShift) (p := r)
    {ω : Fin 4 → Bool | squareNet.termPartition id ω = π}
  have hcomp : r ∘ eShift = fun i => r (i + 1) := rfl
  rw [← hcomp, ← hpush]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  refine iff_of_eq (congrArg (· = π) ?_)
  refine Setoid.ext fun x y => ?_
  simp only [Network.termPartition_apply, Function.comp_apply, id_eq]
  have hmem : ∀ (e z : Fin 4), z ∈ squareNet.members e ↔
      eShift z ∈ squareNet.members (eShift e) := by
    intro e z
    simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff, eShift]
    fin_cases e <;> fin_cases z <;> decide
  constructor
  · intro h
    have hle : squareNet.conn ω ≤ (squareNet.conn (ω ∘ eShift)).comap eShift.symm := by
      refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
      change squareNet.conn (ω ∘ eShift) (eShift.symm a) (eShift.symm b)
      have he' : (ω ∘ eShift) (eShift.symm e) = true := by simpa using he
      have ha' : eShift.symm a ∈ squareNet.members (eShift.symm e) :=
        (hmem (eShift.symm e) (eShift.symm a)).2 (by simpa using ha)
      have hb' : eShift.symm b ∈ squareNet.members (eShift.symm e) :=
        (hmem (eShift.symm e) (eShift.symm b)).2 (by simpa using hb)
      exact Network.conn_of_mem_members he' ha' hb'
    have hxy := hle h
    simpa [eShift] using hxy
  · intro h
    have hle : squareNet.conn (ω ∘ eShift) ≤ (squareNet.conn ω).comap eShift :=
      Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ =>
        Network.conn_of_mem_members (e := eShift e) he ((hmem e a).1 ha) ((hmem e b).1 hb)
    exact hle h

/-- The corner triple probability `h_i = P(i ∼ i - 1 ∧ i ∼ i + 1)` on `Fin 4`. -/
noncomputable def cornerTriple (μ : Setoid (Fin 4) → ℝ) (i : Fin 4) : ℝ :=
  lawProb μ {π | π i (i - 1) ∧ π i (i + 1)}

/-- Unfolding of `cornerTriple`. -/
theorem cornerTriple_def (μ : Setoid (Fin 4) → ℝ) (i : Fin 4) :
    cornerTriple μ i = lawProb μ {π | π i (i - 1) ∧ π i (i + 1)} := rfl

/-- `cornerTriple μ i` is continuous in `μ`. -/
theorem continuous_cornerTriple (i : Fin 4) :
    Continuous fun μ : Setoid (Fin 4) → ℝ => cornerTriple μ i :=
  continuous_lawProb _

/-- Cyclic shift transforms `cornerTriple` by shifting the index. -/
theorem cornerTriple_lawComap_add_one (μ : Setoid (Fin 4) → ℝ) (i : Fin 4) :
    cornerTriple (lawComap (fun j : Fin 4 => j + 1) μ) i = cornerTriple μ (i + 1) := by
  rw [cornerTriple_def, cornerTriple_def, lawProb_lawComap]
  congr 1; ext π
  simp only [Set.mem_ofPred_eq, Setoid.comap_rel, add_sub_right_comm]

/-- Cyclic shift transforms `twoAnchorDiagBlock` by shifting all four labels. -/
theorem twoAnchorDiagBlock_lawComap_add_one (μ : Setoid (Fin 4) → ℝ) (b c i j : Fin 4) :
    twoAnchorDiagBlock (lawComap (fun k : Fin 4 => k + 1) μ) b c i j =
      twoAnchorDiagBlock μ (b + 1) (c + 1) (i + 1) (j + 1) := by
  rw [twoAnchorDiagBlock_def, twoAnchorDiagBlock_def, lawProb_lawComap]; rfl

/-! ### Exact Boolean evaluations on the 4-cycle -/

/-- Exact Boolean characterization of `0 ∼ 1` in `squareNet`. -/
private theorem squareNet_conn_01 (ω : Fin 4 → Bool) :
    squareNet.conn ω 0 1 ↔ ω 0 = true ∨ (ω 1 = true ∧ ω 2 = true ∧ ω 3 = true) := by
  constructor
  · intro h
    by_cases h0 : ω 0 = true
    · exact .inl h0
    · right
      have h0f : ω 0 = false := Bool.eq_false_iff.2 h0
      have hsep (W : Finset (Fin 4)) (h0W : (0 : Fin 4) ∈ W) (h1W : (1 : Fin 4) ∉ W)
          (hcl : ∀ f : Fin 4, ω f = true →
            ∀ a ∈ squareNet.members f, a ∈ W → ∀ b ∈ squareNet.members f, b ∈ W) : False :=
        h1W (Network.mem_of_conn (G := squareNet) (W := (W : Set (Fin 4))) hcl h h0W)
      have h1 : ω 1 = true := by
        by_contra h1f; have h1f' : ω 1 = false := Bool.eq_false_iff.2 h1f
        refine hsep {0, 3, 2} (by decide) (by decide) fun f hf a ha haW b hb => ?_
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · exact absurd hf (by simp [h0f])
        · exact absurd hf (by simp [h1f'])
        · rcases hb with rfl | rfl <;> decide
        · rcases hb with rfl | rfl <;> decide
      have h2 : ω 2 = true := by
        by_contra h2f; have h2f' : ω 2 = false := Bool.eq_false_iff.2 h2f
        refine hsep {0, 3} (by decide) (by decide) fun f hf a ha haW b hb => ?_
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · exact absurd hf (by simp [h0f])
        · rcases ha with rfl | rfl <;> exact absurd haW (by decide)
        · exact absurd hf (by simp [h2f'])
        · rcases hb with rfl | rfl <;> decide
      have h3 : ω 3 = true := by
        by_contra h3f; have h3f' : ω 3 = false := Bool.eq_false_iff.2 h3f
        refine hsep {0} (by decide) (by decide) fun f hf a ha haW b hb => ?_
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · exact absurd hf (by simp [h0f])
        · rcases ha with rfl | rfl <;> exact absurd haW (by decide)
        · rcases ha with rfl | rfl <;> exact absurd haW (by decide)
        · exact absurd hf (by simp [h3f'])
      exact ⟨h1, h2, h3⟩
  · rintro (h0 | ⟨h1, h2, h3⟩)
    · exact Network.conn_of_mem_members (G := squareNet) (e := 0) h0 (by decide) (by decide)
    · have h03 : squareNet.conn ω 0 3 :=
        Network.conn_of_mem_members (G := squareNet) (e := 3) h3 (by decide) (by decide)
      have h32 : squareNet.conn ω 3 2 :=
        Network.conn_of_mem_members (G := squareNet) (e := 2) h2 (by decide) (by decide)
      have h21 : squareNet.conn ω 2 1 :=
        Network.conn_of_mem_members (G := squareNet) (e := 1) h1 (by decide) (by decide)
      exact (squareNet.conn ω).trans' h03 ((squareNet.conn ω).trans' h32 h21)

/-- Exact Boolean characterization of `0 ∼ 2` in `squareNet`. -/
private theorem squareNet_conn_02 (ω : Fin 4 → Bool) :
    squareNet.conn ω 0 2 ↔ (ω 0 = true ∧ ω 1 = true) ∨ (ω 2 = true ∧ ω 3 = true) := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨h01, h23⟩ := hnot
    have hcases : (ω 0 = false ∨ ω 1 = false) ∧ (ω 2 = false ∨ ω 3 = false) := by
      constructor
      · by_cases h0 : ω 0 = true
        · exact .inr (Bool.eq_false_iff.2 (h01 h0))
        · exact .inl (Bool.eq_false_iff.2 h0)
      · by_cases h2 : ω 2 = true
        · exact .inr (Bool.eq_false_iff.2 (h23 h2))
        · exact .inl (Bool.eq_false_iff.2 h2)
    have hsep : ∃ W : Set (Fin 4), (0 : Fin 4) ∈ W ∧ (2 : Fin 4) ∉ W ∧
        ∀ f, ω f = true → ∀ a ∈ squareNet.members f, a ∈ W →
          ∀ b ∈ squareNet.members f, b ∈ W := by
      rcases hcases with ⟨h0 | h1, h2 | h3⟩
      · refine ⟨{0, 3}, by simp, by simp, fun f hf a ha haW b hb => ?_⟩
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · exact absurd hf (by simp [h0])
        · rcases ha with rfl | rfl <;> simp at haW
        · exact absurd hf (by simp [h2])
        · rcases hb with rfl | rfl <;> simp
      · refine ⟨{0}, by simp, by simp, fun f hf a ha haW b hb => ?_⟩
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · exact absurd hf (by simp [h0])
        · rcases ha with rfl | rfl <;> simp at haW
        · rcases ha with rfl | rfl <;> simp at haW
        · exact absurd hf (by simp [h3])
      · refine ⟨{0, 1, 3}, by simp, by simp, fun f hf a ha haW b hb => ?_⟩
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · rcases hb with rfl | rfl <;> simp
        · exact absurd hf (by simp [h1])
        · exact absurd hf (by simp [h2])
        · rcases hb with rfl | rfl <;> simp
      · refine ⟨{0, 1}, by simp, by simp, fun f hf a ha haW b hb => ?_⟩
        fin_cases f <;> simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
        · rcases hb with rfl | rfl <;> simp
        · exact absurd hf (by simp [h1])
        · rcases ha with rfl | rfl <;> simp at haW
        · exact absurd hf (by simp [h3])
    obtain ⟨W, h0W, h2W, hcl⟩ := hsep
    exact h2W (Network.mem_of_conn hcl h h0W)
  · rintro (⟨h0, h1⟩ | ⟨h2, h3⟩)
    · exact (squareNet.conn ω).trans' (y := 1)
        (Network.conn_of_mem_members (G := squareNet) (e := 0) h0 (by decide) (by decide))
        (Network.conn_of_mem_members (G := squareNet) (e := 1) h1 (by decide) (by decide))
    · exact (squareNet.conn ω).trans' (y := 3)
        (Network.conn_of_mem_members (G := squareNet) (e := 3) h3 (by decide) (by decide))
        (Network.conn_of_mem_members (G := squareNet) (e := 2) h2 (by decide) (by decide))

/-- Exact Boolean characterization of the corner triple `0 ∼ 3 ∧ 0 ∼ 1` in `squareNet`. -/
private theorem squareNet_triple_0 (ω : Fin 4 → Bool) :
    (squareNet.conn ω 0 3 ∧ squareNet.conn ω 0 1) ↔
      (ω 3 = true ∧ ω 0 = true) ∨
      (ω 3 = false ∧ ω 0 = true ∧ ω 1 = true ∧ ω 2 = true) ∨
      (ω 3 = true ∧ ω 0 = false ∧ ω 1 = true ∧ ω 2 = true) := by
  have h01 := squareNet_conn_01 ω
  have h03 : squareNet.conn ω 0 3 ↔ ω 3 = true ∨ (ω 0 = true ∧ ω 1 = true ∧ ω 2 = true) := by
    let e : Fin 4 ≃ Fin 4 := Equiv.addRight (3 : Fin 4)
    have hshift := squareNet_conn_01 (fun i => ω (i + 3))
    have hsame : squareNet.conn (fun i => ω (i + 3)) 0 1 ↔ squareNet.conn ω 3 0 := by
      constructor
      · intro h
        have h' : squareNet.conn (fun i => ω (i + 3)) ≤ (squareNet.conn ω).comap e :=
          Setoid.eqvGen_le fun a b ⟨f, hf, ha, hb⟩ => by
            simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
            have hm : ∀ z, (z = f ∨ z = f + 1) → e z ∈ squareNet.members (f + 3) := by
              intro z hz
              simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff, e]
              fin_cases f <;> fin_cases z <;> simp_all
            exact Network.conn_of_mem_members (G := squareNet) (e := f + 3) hf (hm a ha) (hm b hb)
        exact h' h
      · intro h
        have h' : squareNet.conn ω ≤ (squareNet.conn (fun i => ω (i + 3))).comap e.symm :=
          Setoid.eqvGen_le fun a b ⟨f, hf, ha, hb⟩ => by
            simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff] at ha hb
            have hm : ∀ z, (z = f ∨ z = f + 1) →
                e.symm z ∈ squareNet.members (e.symm f) := by
              intro z hz
              simp only [squareNet, Network.mem_ofBonds, Sym2.mem_iff, e,
                Equiv.addRight_symm_apply]
              fin_cases f <;> rcases hz with rfl | rfl <;> decide
            have hf' : ω (e.symm f + 3) = true := by
              have : e.symm f + 3 = f := by simp [e]
              rwa [this]
            exact Network.conn_of_mem_members (G := squareNet) (e := e.symm f) hf'
              (hm a ha) (hm b hb)
        have h30 : squareNet.conn (fun i => ω (i + 3)) (e.symm 3) (e.symm 0) := h' h
        have he3 : e.symm 3 = 0 := by decide
        have he0 : e.symm 0 = 1 := by decide
        rwa [he3, he0] at h30
    rw [(squareNet.conn ω).comm', ← hsame, hshift]
    have h0 : (0 : Fin 4) + 3 = 3 := by decide
    have h1 : (1 : Fin 4) + 3 = 0 := by decide
    have h2 : (2 : Fin 4) + 3 = 1 := by decide
    have h3 : (3 : Fin 4) + 3 = 2 := by decide
    rw [h0, h1, h2, h3]
  rw [h03, h01]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> simp

/-- Helper evaluating `bernProb r E` on `Fin 4` by summing over `ω 0, ω 1, ω 2, ω 3 : Bool`. -/
private theorem bernProb_fin4_eq (r : Fin 4 → ℝ) (A : Set (Fin 4 → Bool))
    [DecidablePred (· ∈ A)] :
    bernProb r A =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b0 then r 0 else 1 - r 0) * (if b1 then r 1 else 1 - r 1) *
        (if b2 then r 2 else 1 - r 2) * (if b3 then r 3 else 1 - r 3) *
        if ![b0, b1, b2, b3] ∈ A then 1 else 0 := by
  rw [bernProb_def, bernExp]
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun ω => (ω 0, ω 1, ω 2, ω 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ω => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ => ?_
  rw [bernWeight, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Set.indicator_apply, Pi.one_apply]
  by_cases hA : ![b0, b1, b2, b3] ∈ A <;> simp only [hA, ↓reduceIte, mul_one, mul_zero]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [↓reduceIte, Bool.false_eq_true]

/-- Adjacent pair probability on `bondSquareLaw r`:
`P^0(i, i + 1) = r i + (1 - r i) * r (i + 1) * r (i + 2) * r (i + 3)`. -/
theorem connProb_bondSquareLaw_adj (r : Fin 4 → ℝ) (i : Fin 4) :
    connProb (bondSquareLaw r) i (i + 1) =
      r i + (1 - r i) * r (i + 1) * r (i + 2) * r (i + 3) := by
  have h0 (q : Fin 4 → ℝ) :
      connProb (bondSquareLaw q) 0 1 = q 0 + (1 - q 0) * q 1 * q 2 * q 3 := by
    classical
    rw [connProb_def, bondSquareLaw_def, lawProb_termLaw]
    have hset : {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 1} =
        {ω | ω 0 = true ∨ (ω 1 = true ∧ ω 2 = true ∧ ω 3 = true)} := by
      ext ω; exact squareNet_conn_01 ω
    change bernProb q {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 1} = _
    rw [hset, bernProb_fin4_eq]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, Bool.false_eq_true, true_and, false_and, true_or, false_or, or_self]
    ring
  fin_cases i
  · exact h0 r
  · have h := h0 (fun j => r (j + 1))
    rw [← lawComap_add_one_bondSquareLaw, connProb_lawComap] at h
    simpa using h
  · have h := h0 (fun j => r (j + 2))
    have hs : bondSquareLaw (fun j => r (j + 2)) =
        lawComap (fun j : Fin 4 => j + 1)
          (lawComap (fun j : Fin 4 => j + 1) (bondSquareLaw r)) := by
      rw [lawComap_add_one_bondSquareLaw, lawComap_add_one_bondSquareLaw]
      congr 1; funext j; congr 1; fin_cases j <;> decide
    rw [hs, connProb_lawComap, connProb_lawComap] at h
    simpa using h
  · have h := h0 (fun j => r (j + 3))
    have hs : bondSquareLaw (fun j => r (j + 3)) =
        lawComap (fun j : Fin 4 => j + 1)
          (lawComap (fun j : Fin 4 => j + 1)
            (lawComap (fun j : Fin 4 => j + 1) (bondSquareLaw r))) := by
      rw [lawComap_add_one_bondSquareLaw, lawComap_add_one_bondSquareLaw,
        lawComap_add_one_bondSquareLaw]
      congr 1; funext j; congr 1; fin_cases j <;> decide
    rw [hs, connProb_lawComap, connProb_lawComap, connProb_lawComap] at h
    simpa using h

/-- Diagonal pair probability on `bondSquareLaw r`:
`P^0(i, i + 2) = r i * r (i + 1) + r (i + 2) * r (i + 3) - r 0 * r 1 * r 2 * r 3`. -/
theorem connProb_bondSquareLaw_diag (r : Fin 4 → ℝ) (i : Fin 4) :
    connProb (bondSquareLaw r) i (i + 2) =
      r i * r (i + 1) + r (i + 2) * r (i + 3) - r i * r (i + 1) * r (i + 2) * r (i + 3) := by
  have h0 (q : Fin 4 → ℝ) :
      connProb (bondSquareLaw q) 0 2 = q 0 * q 1 + q 2 * q 3 - q 0 * q 1 * q 2 * q 3 := by
    classical
    rw [connProb_def, bondSquareLaw_def, lawProb_termLaw]
    have hset : {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 2} =
        {ω | (ω 0 = true ∧ ω 1 = true) ∨ (ω 2 = true ∧ ω 3 = true)} := by
      ext ω; exact squareNet_conn_02 ω
    change bernProb q {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 2} = _
    rw [hset, bernProb_fin4_eq]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, Bool.false_eq_true, true_and, false_and, true_or, false_or, or_self]
    ring
  fin_cases i
  · exact h0 r
  · have h := h0 (fun j => r (j + 1))
    rw [← lawComap_add_one_bondSquareLaw, connProb_lawComap] at h
    simpa using h
  · change connProb (bondSquareLaw r) 2 0 =
      r 2 * r 3 + r 0 * r 1 - r 2 * r 3 * r 0 * r 1
    rw [connProb_comm, h0 r]; ring
  · change connProb (bondSquareLaw r) 3 1 =
      r 3 * r 0 + r 1 * r 2 - r 3 * r 0 * r 1 * r 2
    rw [connProb_comm]
    have h := h0 (fun j => r (j + 1))
    rw [← lawComap_add_one_bondSquareLaw, connProb_lawComap] at h
    have h' : connProb (bondSquareLaw r) 1 3 =
        r 1 * r 2 + r 3 * r 0 - r 1 * r 2 * r 3 * r 0 := by simpa using h
    rw [h']; ring

/-- Corner triple probability on `bondSquareLaw r`. -/
theorem cornerTriple_bondSquareLaw (r : Fin 4 → ℝ) (i : Fin 4) :
    cornerTriple (bondSquareLaw r) i =
      r (i - 1) * r i + (1 - r (i - 1)) * r i * r (i + 1) * r (i + 2) +
        r (i - 1) * (1 - r i) * r (i + 1) * r (i + 2) := by
  have h0 (q : Fin 4 → ℝ) :
      cornerTriple (bondSquareLaw q) 0 =
        q 3 * q 0 + (1 - q 3) * q 0 * q 1 * q 2 + q 3 * (1 - q 0) * q 1 * q 2 := by
    classical
    rw [cornerTriple_def, bondSquareLaw_def, lawProb_termLaw]
    have hset : {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 (0 - 1) ∧
          squareNet.termPartition id ω 0 (0 + 1)} =
        {ω | (ω 3 = true ∧ ω 0 = true) ∨
          (ω 3 = false ∧ ω 0 = true ∧ ω 1 = true ∧ ω 2 = true) ∨
          (ω 3 = true ∧ ω 0 = false ∧ ω 1 = true ∧ ω 2 = true)} := by
      ext ω; exact squareNet_triple_0 ω
    change bernProb q {ω : Fin 4 → Bool | squareNet.termPartition id ω 0 (0 - 1) ∧
      squareNet.termPartition id ω 0 (0 + 1)} = _
    rw [hset, bernProb_fin4_eq]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, true_or, false_or,
      or_self]
    ring
  fin_cases i
  · exact h0 r
  · have h := h0 (fun j => r (j + 1))
    rw [← lawComap_add_one_bondSquareLaw, cornerTriple_lawComap_add_one] at h
    simpa using h
  · have h := h0 (fun j => r (j + 2))
    have hs : bondSquareLaw (fun j => r (j + 2)) =
        lawComap (fun j : Fin 4 => j + 1)
          (lawComap (fun j : Fin 4 => j + 1) (bondSquareLaw r)) := by
      rw [lawComap_add_one_bondSquareLaw, lawComap_add_one_bondSquareLaw]
      congr 1; funext j; congr 1; fin_cases j <;> decide
    rw [hs, cornerTriple_lawComap_add_one, cornerTriple_lawComap_add_one] at h
    simpa using h
  · have h := h0 (fun j => r (j + 3))
    have hs : bondSquareLaw (fun j => r (j + 3)) =
        lawComap (fun j : Fin 4 => j + 1)
          (lawComap (fun j : Fin 4 => j + 1)
            (lawComap (fun j : Fin 4 => j + 1) (bondSquareLaw r))) := by
      rw [lawComap_add_one_bondSquareLaw, lawComap_add_one_bondSquareLaw,
        lawComap_add_one_bondSquareLaw]
      congr 1; funext j; congr 1; fin_cases j <;> decide
    rw [hs, cornerTriple_lawComap_add_one, cornerTriple_lawComap_add_one,
      cornerTriple_lawComap_add_one] at h
    simpa using h

/-- `bondSquareLaw r` attains equality in the same-side corner comparison at every corner `i`. -/
theorem sameSide_corner_eq_bondSquareLaw (r : Fin 4 → ℝ) (i : Fin 4) :
    (connProb (bondSquareLaw r) (i - 1) (i + 2) - cornerTriple (bondSquareLaw r) (i - 1)) *
      (connProb (bondSquareLaw r) (i + 1) (i + 2) - cornerTriple (bondSquareLaw r) (i + 1)) =
      (1 - connProb (bondSquareLaw r) i (i + 2)) *
        (connProb (bondSquareLaw r) (i - 1) (i + 1) - cornerTriple (bondSquareLaw r) i) := by
  have h1 : connProb (bondSquareLaw r) (i - 1) (i + 2) =
      connProb (bondSquareLaw r) (i + 2) ((i + 2) + 1) := by
    rw [connProb_comm]; congr 1; fin_cases i <;> decide
  have h2 : connProb (bondSquareLaw r) (i + 1) (i + 2) =
      connProb (bondSquareLaw r) (i + 1) ((i + 1) + 1) := by congr 1; fin_cases i <;> decide
  have h3 : connProb (bondSquareLaw r) (i - 1) (i + 1) =
      connProb (bondSquareLaw r) (i - 1) ((i - 1) + 2) := by congr 1; fin_cases i <;> decide
  rw [h1, h2, h3, connProb_bondSquareLaw_adj, connProb_bondSquareLaw_adj,
    connProb_bondSquareLaw_diag, connProb_bondSquareLaw_diag,
    cornerTriple_bondSquareLaw, cornerTriple_bondSquareLaw, cornerTriple_bondSquareLaw]
  fin_cases i
  · change (r 2 + (1 - r 2) * r 3 * r 0 * r 1 -
      (r 2 * r 3 + (1 - r 2) * r 3 * r 0 * r 1 + r 2 * (1 - r 3) * r 0 * r 1)) *
      (r 1 + (1 - r 1) * r 2 * r 3 * r 0 -
      (r 0 * r 1 + (1 - r 0) * r 1 * r 2 * r 3 + r 0 * (1 - r 1) * r 2 * r 3)) =
      (1 - (r 0 * r 1 + r 2 * r 3 - r 0 * r 1 * r 2 * r 3)) *
      (r 3 * r 0 + r 1 * r 2 - r 3 * r 0 * r 1 * r 2 -
      (r 3 * r 0 + (1 - r 3) * r 0 * r 1 * r 2 + r 3 * (1 - r 0) * r 1 * r 2))
    ring
  · change (r 3 + (1 - r 3) * r 0 * r 1 * r 2 -
      (r 3 * r 0 + (1 - r 3) * r 0 * r 1 * r 2 + r 3 * (1 - r 0) * r 1 * r 2)) *
      (r 2 + (1 - r 2) * r 3 * r 0 * r 1 -
      (r 1 * r 2 + (1 - r 1) * r 2 * r 3 * r 0 + r 1 * (1 - r 2) * r 3 * r 0)) =
      (1 - (r 1 * r 2 + r 3 * r 0 - r 1 * r 2 * r 3 * r 0)) *
      (r 0 * r 1 + r 2 * r 3 - r 0 * r 1 * r 2 * r 3 -
      (r 0 * r 1 + (1 - r 0) * r 1 * r 2 * r 3 + r 0 * (1 - r 1) * r 2 * r 3))
    ring
  · change (r 0 + (1 - r 0) * r 1 * r 2 * r 3 -
      (r 0 * r 1 + (1 - r 0) * r 1 * r 2 * r 3 + r 0 * (1 - r 1) * r 2 * r 3)) *
      (r 3 + (1 - r 3) * r 0 * r 1 * r 2 -
      (r 2 * r 3 + (1 - r 2) * r 3 * r 0 * r 1 + r 2 * (1 - r 3) * r 0 * r 1)) =
      (1 - (r 2 * r 3 + r 0 * r 1 - r 2 * r 3 * r 0 * r 1)) *
      (r 1 * r 2 + r 3 * r 0 - r 1 * r 2 * r 3 * r 0 -
      (r 1 * r 2 + (1 - r 1) * r 2 * r 3 * r 0 + r 1 * (1 - r 2) * r 3 * r 0))
    ring
  · change (r 1 + (1 - r 1) * r 2 * r 3 * r 0 -
      (r 1 * r 2 + (1 - r 1) * r 2 * r 3 * r 0 + r 1 * (1 - r 2) * r 3 * r 0)) *
      (r 0 + (1 - r 0) * r 1 * r 2 * r 3 -
      (r 3 * r 0 + (1 - r 3) * r 0 * r 1 * r 2 + r 3 * (1 - r 0) * r 1 * r 2)) =
      (1 - (r 3 * r 0 + r 1 * r 2 - r 3 * r 0 * r 1 * r 2)) *
      (r 2 * r 3 + r 0 * r 1 - r 2 * r 3 * r 0 * r 1 -
      (r 2 * r 3 + (1 - r 2) * r 3 * r 0 * r 1 + r 2 * (1 - r 3) * r 0 * r 1))
    ring

/-- `bondSquareLaw r` equals the join of its four independent bond hyperedge laws. -/
theorem bondSquareLaw_eq_fourEdgeJoin (r : Fin 4 → ℝ) :
    bondSquareLaw r =
      lawJoin (lawJoin (hyperedgeLaw ({0, 1} : Finset (Fin 4)) (r 0))
        (hyperedgeLaw ({3, 0} : Finset (Fin 4)) (r 3)))
        (lawJoin (hyperedgeLaw ({1, 2} : Finset (Fin 4)) (r 1))
          (hyperedgeLaw ({2, 3} : Finset (Fin 4)) (r 2))) := by
  have hhe (φ : Setoid (Fin 4) → ℝ) :
      ∑ π, bondSquareLaw r π * φ π =
      ∑ π, lawJoin (lawJoin (hyperedgeLaw ({0, 1} : Finset (Fin 4)) (r 0))
        (hyperedgeLaw ({3, 0} : Finset (Fin 4)) (r 3)))
        (lawJoin (hyperedgeLaw ({1, 2} : Finset (Fin 4)) (r 1))
          (hyperedgeLaw ({2, 3} : Finset (Fin 4)) (r 2))) π * φ π := by
    rw [bondSquareLaw_def, Network.sum_termLaw_mul, sum_lawJoin_mul]
    simp only [← Finset.mul_sum, mul_assoc, sum_lawJoin_mul]
    simp only [sum_hyperedgeLaw_mul]
    rw [bernExp]
    let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
        invFun := fun ω => (ω 0, ω 1, ω 2, ω 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ω => by funext i; fin_cases i <;> rfl }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk, bernWeight,
      Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true]
    have htp (b0 b1 b2 b3 : Bool) :
        squareNet.termPartition id ![b0, b1, b2, b3] =
          ((if b0 then Setoid.block (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) else ⊥) ⊔
           (if b3 then Setoid.block (({3, 0} : Finset (Fin 4)) : Set (Fin 4)) else ⊥)) ⊔
          ((if b1 then Setoid.block (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) else ⊥) ⊔
           (if b2 then Setoid.block (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) else ⊥)) := by
      have hci : squareNet.termPartition id ![b0, b1, b2, b3] =
          ⨆ (e : Fin 4) (_ : ![b0, b1, b2, b3] e = true),
            Setoid.block (squareNet.members e : Set (Fin 4)) := by
        rw [Network.termPartition, Setoid.comap_id, Network.conn_eq_iSup]
      rw [hci]
      have hmem0 : squareNet.members 0 = ({0, 1} : Finset (Fin 4)) := by decide
      have hmem1 : squareNet.members 1 = ({1, 2} : Finset (Fin 4)) := by decide
      have hmem2 : squareNet.members 2 = ({2, 3} : Finset (Fin 4)) := by decide
      have hmem3 : squareNet.members 3 = ({3, 0} : Finset (Fin 4)) := by decide
      rw [show (⨆ (e : Fin 4) (_ : ![b0, b1, b2, b3] e = true),
          Setoid.block (squareNet.members e : Set (Fin 4))) =
        (if b0 then Setoid.block (squareNet.members 0 : Set (Fin 4)) else ⊥) ⊔
        (if b1 then Setoid.block (squareNet.members 1 : Set (Fin 4)) else ⊥) ⊔
        (if b2 then Setoid.block (squareNet.members 2 : Set (Fin 4)) else ⊥) ⊔
        (if b3 then Setoid.block (squareNet.members 3 : Set (Fin 4)) else ⊥) from by
          refine le_antisymm (iSup_le fun e => iSup_le fun he => ?_) ?_
          · fin_cases e
            · change b0 = true at he
              change Setoid.block (squareNet.members 0 : Set (Fin 4)) ≤ _
              simp only [he, ↓reduceIte]
              exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
            · change b1 = true at he
              change Setoid.block (squareNet.members 1 : Set (Fin 4)) ≤ _
              simp only [he, ↓reduceIte]
              exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
            · change b2 = true at he
              change Setoid.block (squareNet.members 2 : Set (Fin 4)) ≤ _
              simp only [he, ↓reduceIte]
              exact le_sup_of_le_left le_sup_right
            · change b3 = true at he
              change Setoid.block (squareNet.members 3 : Set (Fin 4)) ≤ _
              simp only [he, ↓reduceIte]
              exact le_sup_right
          · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
            · split_ifs with h
              · exact le_iSup₂_of_le 0 h le_rfl
              · exact bot_le
            · split_ifs with h
              · exact le_iSup₂_of_le 1 h le_rfl
              · exact bot_le
            · split_ifs with h
              · exact le_iSup₂_of_le 2 h le_rfl
              · exact bot_le
            · split_ifs with h
              · exact le_iSup₂_of_le 3 h le_rfl
              · exact bot_le]
      rw [hmem0, hmem1, hmem2, hmem3]
      ac_rfl
    simp only [htp, ↓reduceIte, Bool.false_eq_true, sup_bot_eq, bot_sup_eq]
    ring
  funext π
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using hhe (fun σ => if σ = π then 1 else 0)

/-- `bondSquareLaw r` splits as two independent pieces meeting only at `{1, 3}`, so its diagonal
exact block `F_{02}` vanishes and equality holds in the two-anchor exact-block inequality. -/
theorem bondSquareLaw_twoPiece_eq (r : Fin 4 → ℝ) :
    twoAnchorDiagBlock (bondSquareLaw r) 1 3 0 2 = 0 ∧
    (1 - connProb (bondSquareLaw r) 1 3 ^ 2) * twoAnchorY (bondSquareLaw r) 3 0 2 -
      twoAnchorX (bondSquareLaw r) 1 3 0 * twoAnchorX (bondSquareLaw r) 1 3 2 +
      twoAnchorU (bondSquareLaw r) 1 3 0 * twoAnchorU (bondSquareLaw r) 1 3 2 = 0 := by
  let perm : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 1, 3, 0]
      invFun := ![3, 1, 0, 2]
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  let μ₁ : Setoid (Fin 3) → ℝ :=
    lawJoin (hyperedgeLaw ({1, 2} : Finset (Fin 3)) (r 0))
      (hyperedgeLaw ({0, 2} : Finset (Fin 3)) (r 3))
  let μ₂ : Setoid (Fin 3) → ℝ :=
    lawJoin (hyperedgeLaw ({1, 2} : Finset (Fin 3)) (r 1))
      (hyperedgeLaw ({0, 2} : Finset (Fin 3)) (r 2))
  have h1 : ∑ π, μ₁ π = 1 := by rw [sum_lawJoin, sum_hyperedgeLaw, sum_hyperedgeLaw, mul_one]
  have h2 : ∑ π, μ₂ π = 1 := by rw [sum_lawJoin, sum_hyperedgeLaw, sum_hyperedgeLaw, mul_one]
  let ν : Setoid (Fin 4) → ℝ :=
    lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ₁) (lawMap (![0, 1, 3] : Fin 3 → Fin 4) μ₂)
  have hcomap_eq : lawComap perm.symm (bondSquareLaw r) = ν := by
    have hmap_join (f : Fin 3 → Fin 4) (a b : Setoid (Fin 3) → ℝ) :
        lawMap f (lawJoin a b) = lawJoin (lawMap f a) (lawMap f b) := by
      funext π
      have heq (φ : Setoid (Fin 4) → ℝ) :
          ∑ σ, lawMap f (lawJoin a b) σ * φ σ =
          ∑ σ, lawJoin (lawMap f a) (lawMap f b) σ * φ σ := by
        rw [sum_lawMap_mul, sum_lawJoin_mul, sum_lawJoin_mul]
        simp only [← Finset.mul_sum, mul_assoc, sum_lawMap_mul, Setoid.map_sup]
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        using heq (fun σ => if σ = π then 1 else 0)
    have hν_hyp : ν =
        lawJoin (lawJoin (hyperedgeLaw ({1, 2} : Finset (Fin 4)) (r 0))
          (hyperedgeLaw ({0, 2} : Finset (Fin 4)) (r 3)))
          (lawJoin (hyperedgeLaw ({1, 3} : Finset (Fin 4)) (r 1))
            (hyperedgeLaw ({0, 3} : Finset (Fin 4)) (r 2))) := by
      dsimp only [ν, μ₁, μ₂]
      rw [hmap_join, hmap_join, lawMap_hyperedgeLaw, lawMap_hyperedgeLaw, lawMap_hyperedgeLaw,
        lawMap_hyperedgeLaw]
      congr 2
    have hcomap_join (a b : Setoid (Fin 4) → ℝ) :
        lawComap perm.symm (lawJoin a b) =
          lawJoin (lawComap perm.symm a) (lawComap perm.symm b) := by
      funext π
      have heq (φ : Setoid (Fin 4) → ℝ) :
          ∑ σ, lawComap perm.symm (lawJoin a b) σ * φ σ =
          ∑ σ, lawJoin (lawComap perm.symm a) (lawComap perm.symm b) σ * φ σ := by
        rw [sum_lawComap_mul, sum_lawJoin_mul, sum_lawJoin_mul]
        simp only [← Finset.mul_sum, mul_assoc, sum_lawComap_mul,
          Setoid.comap_equiv_eq_map_symm, Setoid.map_sup]
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        using heq (fun σ => if σ = π then 1 else 0)
    have hcomap_hyp (S : Finset (Fin 4)) (q : ℝ) :
        lawComap perm.symm (hyperedgeLaw S q) = hyperedgeLaw (S.image perm) q := by
      have hcm : lawComap perm.symm (hyperedgeLaw S q) = lawMap perm (hyperedgeLaw S q) := by
        funext π; rw [lawComap_apply, lawMap_apply]
        exact Finset.sum_congr rfl fun σ _ => by rw [Setoid.comap_equiv_eq_map_symm]; rfl
      rw [hcm, lawMap_hyperedgeLaw]
    rw [bondSquareLaw_eq_fourEdgeJoin, hν_hyp, hcomap_join, hcomap_join, hcomap_join,
      hcomap_hyp, hcomap_hyp, hcomap_hyp, hcomap_hyp]
    have hi0 : ({0, 1} : Finset (Fin 4)).image perm = {1, 2} := by decide
    have hi3 : ({3, 0} : Finset (Fin 4)).image perm = {0, 2} := by decide
    have hi1 : ({1, 2} : Finset (Fin 4)).image perm = {1, 3} := by decide
    have hi2 : ({2, 3} : Finset (Fin 4)).image perm = {0, 3} := by decide
    rw [hi0, hi3, hi1, hi2]
  obtain ⟨hF, -, hE⟩ := twoAnchor_twoPiece_eq h1 h2
  change twoAnchorDiagBlock ν 1 0 2 3 = 0 at hF
  change (1 - connProb ν 1 0 ^ 2) * twoAnchorY ν 0 2 3 -
      twoAnchorX ν 1 0 2 * twoAnchorX ν 1 0 3 +
      twoAnchorU ν 1 0 2 * twoAnchorU ν 1 0 3 = 0 at hE
  rw [← hcomap_eq] at hF hE
  have hcp (a b : Fin 4) :
      connProb (lawComap perm.symm (bondSquareLaw r)) a b =
        connProb (bondSquareLaw r) (perm.symm a) (perm.symm b) := by
    rw [connProb_def, connProb_def, lawProb_lawComap]; rfl
  have hdel (a b c : Fin 4) :
      twoAnchorDelta (lawComap perm.symm (bondSquareLaw r)) a b c =
        twoAnchorDelta (bondSquareLaw r) (perm.symm a) (perm.symm b) (perm.symm c) := by
    rw [twoAnchorDelta_def, twoAnchorDelta_def, lawProb_lawComap]; rfl
  have hdiag : twoAnchorDiagBlock (lawComap perm.symm (bondSquareLaw r)) 1 0 2 3 =
      twoAnchorDiagBlock (bondSquareLaw r) 1 3 0 2 := by
    rw [twoAnchorDiagBlock_def, twoAnchorDiagBlock_def, lawProb_lawComap]; rfl
  rw [hdiag] at hF
  simp only [twoAnchorY_def, twoAnchorX_def, twoAnchorU_def, hcp, hdel] at hE
  exact ⟨hF, hE⟩
/-- Reference square pair probabilities are at most `1 / 15` when `r i ∈ [0, 1 / 16]`. -/
theorem connProb_bondSquareLaw_le {r : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) {i j : Fin 4} (hij : i ≠ j) :
    connProb (bondSquareLaw r) i j ≤ 1 / 15 := by
  have hbound (k : Fin 4) : 0 ≤ r k ∧ r k ≤ 1 / 16 := hr k
  have hadj (k : Fin 4) : connProb (bondSquareLaw r) k (k + 1) ≤ 1 / 15 := by
    rw [connProb_bondSquareLaw_adj]
    obtain ⟨h0l, h0u⟩ := hbound k
    obtain ⟨h1l, h1u⟩ := hbound (k + 1)
    obtain ⟨h2l, h2u⟩ := hbound (k + 2)
    obtain ⟨h3l, h3u⟩ := hbound (k + 3)
    have hprod : (1 - r k) * r (k + 1) * r (k + 2) * r (k + 3) ≤
        1 * (1 / 16) * (1 / 16) * (1 / 16) := by
      have h1 : 0 ≤ 1 - r k := by linarith
      have h2 : (1 - r k) * r (k + 1) ≤ 1 * (1 / 16) :=
        mul_le_mul (by linarith) h1u h1l zero_le_one
      have h3 : (1 - r k) * r (k + 1) * r (k + 2) ≤ 1 * (1 / 16) * (1 / 16) :=
        mul_le_mul h2 h2u h2l (by norm_num)
      exact mul_le_mul h3 h3u h3l (by norm_num)
    linarith
  have hdiag (k : Fin 4) : connProb (bondSquareLaw r) k (k + 2) ≤ 1 / 15 := by
    rw [connProb_bondSquareLaw_diag]
    obtain ⟨h0l, h0u⟩ := hbound k
    obtain ⟨h1l, h1u⟩ := hbound (k + 1)
    obtain ⟨h2l, h2u⟩ := hbound (k + 2)
    obtain ⟨h3l, h3u⟩ := hbound (k + 3)
    have hp1 : r k * r (k + 1) ≤ (1 / 16) * (1 / 16) := mul_le_mul h0u h1u h1l (by norm_num)
    have hp2 : r (k + 2) * r (k + 3) ≤ (1 / 16) * (1 / 16) := mul_le_mul h2u h3u h3l (by norm_num)
    have hp4 : 0 ≤ r k * r (k + 1) * r (k + 2) * r (k + 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg h0l h1l) h2l) h3l
    linarith
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact hadj 0
    | exact hadj 1
    | exact hadj 2
    | exact hadj 3
    | exact (connProb_comm _ _ _).trans_le (hadj 0)
    | exact (connProb_comm _ _ _).trans_le (hadj 1)
    | exact (connProb_comm _ _ _).trans_le (hadj 2)
    | exact (connProb_comm _ _ _).trans_le (hadj 3)
    | exact hdiag 0
    | exact hdiag 1
    | exact hdiag 2
    | exact hdiag 3


end Percolation
