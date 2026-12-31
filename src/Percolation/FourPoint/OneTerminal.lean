/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import Percolation.FourPoint.Defs
public import Percolation.Law.Classes
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.Tools.Analysis.NegMulLog

/-!
# One terminal controls the four-point covariance

Outline: `GUIDE.md` §9.6. Source: the bound by one terminal in the catalog, chapter 4, which
reduces the four-point covariance to the entropy bound for three terminals.

Let `A = {a ∼ b}`, `B = {c ∼ d}` and `v = Cov(1_A, 1_B)` in a bond network, with arbitrary
vertices `a, b, c, d`. For every partition of `{a, c, d}`,
`1[c ∼ d] = 1[c ∼ a or c ∼ d] + 1[a ∼ d] - 1[a ∼ c or a ∼ d]`. Harris' inequality removes the
last term. The entropy bound for the terminals `a, b, d` bounds the covariance with the second term
by `4 δ₂ log (1 / δ₂)`, where `δ₂ = P(b ∼ d, b ≁ a)`. In the network with `a` and `d` identified,
the entropy bound for `a, b, c` bounds `Cov(1[b ∼ a or b ∼ d], 1[c ∼ a or c ∼ d])` by
`4 δ₁ log (1 / δ₁)`, where `δ₁ = P(b ∼ c, b ≁ a, b ≁ d)`, and
`1_A = 1[b ∼ a or b ∼ d] - 1[b ∼ d, b ≁ a]` costs at most `δ₂`.

* `monotoneOn_entropyCap`, `four_negMulLog_le_entropyCap`: the entropy cap is nondecreasing on
  `[0, ∞)` and majorizes `4 t log (1 / t)`.
* `Network.bernCov_conn_le_one_terminal`: `v ≤ 4 δ₁ log (1 / δ₁) + 4 δ₂ log (1 / δ₂) + δ₂`, from the
  entropy bound for three vertices (`Network.bernCov_conn_le_four_negMulLog`).
* `Network.bernCov_conn_le_entropyCap`: `v ≤ 2 h(λ_b) + λ_b` with `h = entropyCap` and
  `λ_b = P(b ≁ a, b ∼ c or b ∼ d)`, and `Network.bernCov_conn_le_entropyCap_min`: the same with the
  smallest `Λ` of the four `λ_x`.

The bound is in terms of `λ_x ≥ ε`, not of `ε` itself.
-/

@[expose] public section

open BernoulliCube Real

namespace Percolation

/-! ### The entropy cap -/

/-- The entropy cap majorizes `4 t log (1 / t)`. -/
theorem four_negMulLog_le_entropyCap (t : ℝ) : 4 * negMulLog t ≤ entropyCap t := by
  rcases le_total t (exp (-1)) with h | h
  · rw [entropyCap_def, min_eq_left h]
  · rw [entropyCap_def, min_eq_right h, negMulLog_exp_neg_one]
    linarith [negMulLog_le_exp_neg_one ((exp_pos (-1)).le.trans h)]

/-- The entropy cap is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_entropyCap : MonotoneOn entropyCap (Set.Ici 0) := fun a ha b hb hab => by
  have ha' : min a (exp (-1)) ∈ Set.Icc 0 (exp (-1)) := ⟨le_min ha (exp_pos _).le, min_le_right _ _⟩
  have hb' : min b (exp (-1)) ∈ Set.Icc 0 (exp (-1)) := ⟨le_min hb (exp_pos _).le, min_le_right _ _⟩
  exact mul_le_mul_of_nonneg_left (monotoneOn_negMulLog ha' hb' (min_le_min_right _ hab))
    (by norm_num)

namespace Network

section Identities

variable {V E : Type*} (G : Network V E)

/-- For every partition of `{a, c, d}`:
`1[c ∼ d] = 1[c ∼ a or c ∼ d] + 1[a ∼ d] - 1[a ∼ c or a ∼ d]`. -/
theorem indicator_conn_eq (a c d : V) :
    ({ω | G.conn ω c d}.indicator 1 : (E → Bool) → ℝ) = fun ω =>
      {ω | G.conn ω c a ∨ G.conn ω c d}.indicator 1 ω + {ω | G.conn ω a d}.indicator 1 ω -
        {ω | G.conn ω a c ∨ G.conn ω a d}.indicator 1 ω := by
  classical
  funext ω
  have hac : G.conn ω a c ↔ G.conn ω c a := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
  have h₁ : G.conn ω c a → G.conn ω c d → G.conn ω a d := fun h h' =>
    (G.conn ω).trans' ((G.conn ω).symm' h) h'
  have h₂ : G.conn ω c a → G.conn ω a d → G.conn ω c d := fun h h' => (G.conn ω).trans' h h'
  have h₃ : G.conn ω c d → G.conn ω a d → G.conn ω c a := fun h h' =>
    (G.conn ω).trans' h ((G.conn ω).symm' h')
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- `1[a ∼ b] = 1[b ∼ a or b ∼ d] - 1[b ∼ d, b ≁ a]`. -/
theorem indicator_conn_eq_sub (a b d : V) :
    ({ω | G.conn ω a b}.indicator 1 : (E → Bool) → ℝ) = fun ω =>
      {ω | G.conn ω b a ∨ G.conn ω b d}.indicator 1 ω -
        {ω | G.conn ω b d ∧ ¬G.conn ω b a}.indicator 1 ω := by
  classical
  funext ω
  have hab : G.conn ω a b ↔ G.conn ω b a := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hab]
  by_cases hba : G.conn ω b a <;> by_cases hbd : G.conn ω b d <;> simp [hba, hbd]

end Identities

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E) {p : E → ℝ}

/-- The first term after `a` and `d` are identified:
`Cov(1[b ∼ a or b ∼ d], 1[c ∼ a or c ∼ d]) ≤ 4 δ₁ log (1 / δ₁)`. -/
theorem bernCov_conn_pair_le (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    bernCov p ({ω | G.conn ω b a ∨ G.conn ω b d}.indicator 1)
        ({ω | G.conn ω c a ∨ G.conn ω c d}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d}) := by
  classical
  have e₁ : ∀ u : V, {ω | (G.map (contractTo a d)).conn ω (contractTo a d a) (contractTo a d u)} =
      {ω | G.conn ω u a ∨ G.conn ω u d} := fun u => by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, conn_map_contractTo_iff]
    have hu : G.conn ω a u ↔ G.conn ω u a := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
    have hd : G.conn ω d u ↔ G.conn ω u d := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
    have ha := (G.conn ω).refl' a
    tauto
  have e₂ : {ω | (G.map (contractTo a d)).conn ω (contractTo a d b) (contractTo a d c) ∧
      ¬(G.map (contractTo a d)).conn ω (contractTo a d a) (contractTo a d b)} =
      {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, conn_map_contractTo_iff, conn_map_contractTo_iff]
    have hb : G.conn ω a b ↔ G.conn ω b a := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
    have hd : G.conn ω b d ↔ G.conn ω d b := ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
    have ha := (G.conn ω).refl' a
    tauto
  have key := (G.map (contractTo a d)).bernCov_conn_le_four_negMulLog hp (isBond_map hG _)
    (contractTo a d a) (contractTo a d b) (contractTo a d c)
  rwa [e₁, e₁, e₂] at key

/-- **One terminal controls the covariance**:
`v ≤ 4 δ₁ log (1 / δ₁) + 4 δ₂ log (1 / δ₂) + δ₂`. -/
theorem bernCov_conn_le_one_terminal (hG : G.IsBond) (hp : IsBias p)
    (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d}) +
        4 * negMulLog (bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a}) +
          bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a} := by
  have hHarris : 0 ≤ bernCov p ({ω | G.conn ω a b}.indicator 1)
      ({ω | G.conn ω a c ∨ G.conn ω a d}.indicator 1) :=
    bernCov_nonneg hp (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
      (IsUpperSet.monotone_indicator_one fun _ _ hle h =>
        h.imp (G.conn_mono hle ·) (G.conn_mono hle ·))
  have h₂ : bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a d}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a}) := by
    have hset : {ω | G.conn ω b d ∧ ¬G.conn ω b a} = {ω | G.conn ω b d ∧ ¬G.conn ω a b} :=
      Set.ext fun ω => and_congr_right' (not_congr ⟨(G.conn ω).symm', (G.conn ω).symm'⟩)
    rw [hset]
    exact G.bernCov_conn_le_four_negMulLog hp hG a b d
  have h₁ : bernCov p ({ω | G.conn ω a b}.indicator 1)
      ({ω | G.conn ω c a ∨ G.conn ω c d}.indicator 1) ≤
      4 * negMulLog (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d}) +
        bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a} := by
    rw [G.indicator_conn_eq_sub a b d, bernCov_sub_left]
    linarith [G.bernCov_conn_pair_le hG hp a b c d,
      neg_bernCov_indicator_le hp {ω | G.conn ω b d ∧ ¬G.conn ω b a}
        {ω | G.conn ω c a ∨ G.conn ω c d}]
  rw [G.indicator_conn_eq a c d, bernCov_sub_right, bernCov_add_right]
  linarith

omit [Finite V] in
/-- The events of `δ₁` and `δ₂` split `{b ≁ a, b ∼ c or b ∼ d}`. -/
theorem bernProb_add_bernProb_eq (a b c d : V) :
    bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d} +
        bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a} =
      bernProb p {ω | ¬G.conn ω b a ∧ (G.conn ω b c ∨ G.conn ω b d)} := by
  rw [← bernProb_union_disjoint]
  · congr 1
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · exact Set.disjoint_left.2 fun ω h h' => h.2.2 h'.1

/-- The bound by the terminal `b` and the entropy cap:
`v ≤ 2 h(λ_b) + λ_b` with `λ_b = P(b ≁ a, b ∼ c or b ∼ d)`. -/
theorem bernCov_conn_le_entropyCap (hG : G.IsBond) (hp : IsBias p)
    (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      2 * entropyCap (bernProb p {ω | ¬G.conn ω b a ∧ (G.conn ω b c ∨ G.conn ω b d)}) +
        bernProb p {ω | ¬G.conn ω b a ∧ (G.conn ω b c ∨ G.conn ω b d)} := by
  have hsum := G.bernProb_add_bernProb_eq (p := p) a b c d
  have h₀₁ := bernProb_nonneg hp {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d}
  have h₀₂ := bernProb_nonneg hp {ω | G.conn ω b d ∧ ¬G.conn ω b a}
  have hkey := G.bernCov_conn_le_one_terminal hG hp a b c d
  have hcap₁ := four_negMulLog_le_entropyCap
    (bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω b a ∧ ¬G.conn ω b d})
  have hcap₂ := four_negMulLog_le_entropyCap (bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω b a})
  have hmono₁ := monotoneOn_entropyCap h₀₁ (Set.mem_Ici.2 (by linarith))
    (show _ ≤ bernProb p {ω | ¬G.conn ω b a ∧ (G.conn ω b c ∨ G.conn ω b d)} by linarith)
  have hmono₂ := monotoneOn_entropyCap h₀₂ (Set.mem_Ici.2 (by linarith))
    (show _ ≤ bernProb p {ω | ¬G.conn ω b a ∧ (G.conn ω b c ∨ G.conn ω b d)} by linarith)
  linarith

/-- **One terminal controls the covariance**, from the entropy bound for three terminals: in bond
percolation `v ≤ 2 h(Λ) + Λ`, where `h = entropyCap` and `Λ` is the smallest, over the four
terminals, of the probability that the terminal is not joined to its partner but is joined to the
other pair. -/
theorem bernCov_conn_le_entropyCap_min (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    let ℓ : V → V → V → V → ℝ := fun r r' s s' =>
      bernProb p {ω | ¬G.conn ω r r' ∧ (G.conn ω r s ∨ G.conn ω r s')}
    let Λ := min (min (ℓ a b c d) (ℓ b a c d)) (min (ℓ c d a b) (ℓ d c a b))
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      2 * entropyCap Λ + Λ := by
  dsimp only
  have hsymm : ∀ x y : V, {ω | G.conn ω x y} = {ω | G.conn ω y x} := fun x y =>
    Set.ext fun ω => ⟨(G.conn ω).symm', (G.conn ω).symm'⟩
  have h₁ := G.bernCov_conn_le_entropyCap hG hp a b c d
  have h₂ := G.bernCov_conn_le_entropyCap hG hp b a c d
  have h₃ := G.bernCov_conn_le_entropyCap hG hp c d a b
  have h₄ := G.bernCov_conn_le_entropyCap hG hp d c a b
  rw [hsymm b a] at h₂
  rw [bernCov_comm] at h₃
  rw [hsymm d c, bernCov_comm] at h₄
  simp only [min_def]
  split_ifs <;> assumption

end Network

end Percolation
