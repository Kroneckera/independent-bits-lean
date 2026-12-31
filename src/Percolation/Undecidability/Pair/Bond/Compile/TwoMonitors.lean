/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Compile.Recursion
public import Percolation.Undecidability.Reduction.Monitor.Penalty

/-!
# Compiling a zero face on eight terminals to pair probabilities

The penalty with two monitors reads an eight-terminal law and two three-terminal laws.
These marginals meet only at the root. Adding their extensions by isolated terminals and
subtracting twice the total mass at the discrete partition gives a signed vector with the
same three traces. This linear substitution lets us use the monitor polynomial unchanged.
Eliminating the three marginals takes the number of labels from twelve to 6451.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open BernoulliCube PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair

section Traces

variable {k l m n : ℕ} {ms : MargSpec n}

/-- The projection of a signed extension onto a different block puts all mass at `⊥`
when the two blocks have at most one common label. -/
private theorem trace_other {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
    (h : (Set.range f ∩ Set.range g).Subsingleton) (ρ : Setoid (Fin n) → ℝ) :
    lawComap f (lawMap g (lawComap g ρ)) = Pi.single ⊥ (∑ π, ρ π) := by
  have hbot (σ : Setoid (Fin l)) : (σ.map g).comap f = ⊥ := by
    refine eq_bot_iff.mpr fun i j hij => f.injective ?_
    rcases Setoid.block_rel.mp (Setoid.map_le_block_range σ g hij) with he | ⟨hi, hj⟩
    · exact he
    · exact h ⟨Set.mem_range_self i, hi⟩ ⟨Set.mem_range_self j, hj⟩
  rw [lawComap_eq_pushMass, lawMap_eq_pushMass, pushMass_pushMass]
  simp only [Function.comp_def, hbot, pushMass_const, sum_lawComap]

private theorem trace_discrete (f : Fin k ↪ Fin n) (μ : Setoid (Fin l) → ℝ) :
    lawComap f (pushMass (fun _ => (⊥ : Setoid (Fin n))) μ) = Pi.single ⊥ (∑ σ, μ σ) := by
  rw [lawComap_eq_pushMass, pushMass_pushMass, Function.comp_def, Setoid.comap_bot,
    Setoid.ker_eq_bot_iff.mpr f.injective, pushMass_const]

/-- Each coordinate of a push-forward of a prescribed reading is linear. -/
private noncomputable def imageAtom (v : Setoid (Fin k) → MargVar ms)
    (g : Setoid (Fin k) → Setoid (Fin n)) (π : Setoid (Fin n)) : PolyList (MargVar ms) :=
  ((PolyList.var π).pullback g).relabel v

private theorem degree_imageAtom (v : Setoid (Fin k) → MargVar ms)
    (g : Setoid (Fin k) → Setoid (Fin n)) (π : Setoid (Fin n)) :
    (imageAtom v g π).degree ≤ 1 := by
  rw [imageAtom, PolyList.degree_relabel]
  exact (PolyList.degree_pullback_le _ _).trans (PolyList.degree_var π).le

private theorem eval_imageAtom (v : Setoid (Fin k) → MargVar ms)
    (g : Setoid (Fin k) → Setoid (Fin n)) (π : Setoid (Fin n)) (ρ : Setoid (Fin n) → ℝ) :
    (imageAtom v g π).eval (evalMarg ms ρ) = pushMass g (evalMarg ms ρ ∘ v) π := by
  rw [imageAtom, PolyList.eval_relabel, PolyList.eval_pullback, PolyList.eval_var]

/-- A linear section of three marginal readings. The section need not preserve positivity. -/
private theorem exists_trace_section (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin n) (i : Fin m ↪ Fin n)
    (hfg : (Set.range f ∩ Set.range g).Subsingleton)
    (hfi : (Set.range f ∩ Set.range i).Subsingleton)
    (hgi : (Set.range g ∩ Set.range i).Subsingleton) :
    let ms : MargSpec n := [⟨k, f⟩, ⟨l, g⟩, ⟨m, i⟩]
    ∃ τ : Setoid (Fin n) → PolyList (MargVar ms), (∀ π, (τ π).degree ≤ 1) ∧
      ∀ ρ : Setoid (Fin n) → ℝ, let ν := fun π => (τ π).eval (evalMarg ms ρ)
        lawComap f ν = lawComap f ρ ∧ lawComap g ν = lawComap g ρ ∧
          lawComap i ν = lawComap i ρ := by
  intro ms
  let a : Setoid (Fin k) → MargVar ms := headVar f _
  let b : Setoid (Fin l) → MargVar ms := fun π => tailVar f (headVar g _ π)
  let c : Setoid (Fin m) → MargVar ms := fun π => tailVar f (tailVar g (headVar i [] π))
  let τ (π : Setoid (Fin n)) := imageAtom a (fun σ => σ.map f) π ++
    imageAtom b (fun σ => σ.map g) π ++ imageAtom c (fun σ => σ.map i) π ++
    (imageAtom a (fun _ => ⊥) π).smul (-2)
  refine ⟨τ, fun π => ?_, fun ρ => ?_⟩
  · simp only [τ, PolyList.degree_append, PolyList.degree_smul, max_le_iff]
    exact ⟨⟨⟨degree_imageAtom .., degree_imageAtom ..⟩, degree_imageAtom ..⟩, degree_imageAtom ..⟩
  · have ha : evalMarg ms ρ ∘ a = lawComap f ρ := funext (evalMarg_head f _ ρ)
    have hb : evalMarg ms ρ ∘ b = lawComap g ρ := funext (evalMarg_head g [⟨m, i⟩] ρ)
    have hc : evalMarg ms ρ ∘ c = lawComap i ρ := funext (evalMarg_head i [] ρ)
    have he : (fun π => (τ π).eval (evalMarg ms ρ)) = lawMap f (lawComap f ρ) +
        lawMap g (lawComap g ρ) + lawMap i (lawComap i ρ) +
        (-2 : ℝ) • pushMass (fun _ => (⊥ : Setoid (Fin n))) (lawComap f ρ) := by
      funext π
      simp only [τ, PolyList.eval_append, PolyList.eval_smul, eval_imageAtom, ha, hb, hc,
        Int.cast_neg, Int.cast_ofNat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lawMap_eq_pushMass]
    have hgf := Set.inter_comm (Set.range f) (Set.range g) ▸ hfg
    have hif := Set.inter_comm (Set.range f) (Set.range i) ▸ hfi
    have hig := Set.inter_comm (Set.range g) (Set.range i) ▸ hgi
    dsimp only
    rw [he]
    simp only [lawComap_add, lawComap_smul, trace_discrete, sum_lawComap,
      lawComap_lawMap f.injective, lawComap_lawMap g.injective, lawComap_lawMap i.injective,
      trace_other hfg, trace_other hfi, trace_other hgi, trace_other hgf, trace_other hif,
      trace_other hig]
    exact ⟨by module, by module, by module⟩

end Traces

private def monitor₁ : Fin 3 ↪ Fin 12 := ⟨![0, 8, 9], by decide⟩

private def monitor₂ : Fin 3 ↪ Fin 12 := ⟨![0, 10, 11], by decide⟩

private def core : Fin 8 ↪ Fin 12 := Fin.castAddEmb 4

/-- The eight original labels and the two triples carrying the entropy monitors. -/
private abbrev ms12 : MargSpec 12 := [⟨8, core⟩, ⟨3, monitor₁⟩, ⟨3, monitor₂⟩]

/-- Exact terminal count for the arities `[8, 3, 3]`, independent of the placements. -/
theorem eight_three_three_total_labels (f : Fin 8 ↪ Fin 12) (g i : Fin 3 ↪ Fin 12) :
    12 + specElimCost [⟨8, f⟩, ⟨3, g⟩, ⟨3, i⟩] = 6451 := by
  obtain ⟨e₃, -, -, -, -, e₈⟩ := elimCost_values
  simp only [specElimCost_cons, specElimCost_nil, e₈, e₃]

private theorem common_root {k l : ℕ} {f : Fin k ↪ Fin 12} {g : Fin l ↪ Fin 12}
    (h : ∀ a b, f a = g b → f a = 0) : (Set.range f ∩ Set.range g).Subsingleton := by
  rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ _ ⟨⟨a', rfl⟩, ⟨b', hb'⟩⟩
  exact (h a b hb.symm).trans (h a' b' hb'.symm).symm

private theorem penalty_eval_congr (H : ℕ) (E : Set (Setoid (Fin 8)))
    (P : PolyList (Setoid (Fin 8))) {ν ρ : Setoid (Fin 12) → ℝ}
    (h : lawComap core ν = lawComap core ρ)
    (h₁ : lawComap monitor₁ ν = lawComap monitor₁ ρ)
    (h₂ : lawComap monitor₂ ν = lawComap monitor₂ ρ) :
    (penaltyTwoMonitorPoly 8 H E P).eval ν = (penaltyTwoMonitorPoly 8 H E P).eval ρ := by
  let M := monitorPoly H E core (Setoid.comap monitor₁) (Setoid.comap monitor₂) P
  change M.eval ν = M.eval ρ
  simp only [M, eval_monitorPoly, ← lawComap_eq_pushMass, h, h₁, h₂]

private theorem exists_monitored_compiler (E : Set (Setoid (Fin 8))) :
    ∃ F : PolyList (Setoid (Fin 8)) → PolyList (MargVar ms12), Primrec F ∧
      ∀ P, (F P).degree ≤ max P.degree 1 + 4 ∧ (IsPosSomewhere ms12 (F P) ↔
        ∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace E ∧ 0 < P.eval μ) := by
  obtain ⟨H, -, hH⟩ := exists_penalty_monitors 8 (by decide)
  obtain ⟨τ, hd, hτ⟩ := exists_trace_section core monitor₁ monitor₂
    (common_root (by decide)) (common_root (by decide)) (common_root (by decide))
  have hM : Primrec (penaltyTwoMonitorPoly 8 H E) := primrec_monitorPoly H E _ _ _
  have hs : Primrec (PolyList.subst τ) := PolyList.primrec_subst (τ := fun _ => τ)
    ((Primrec.dom_finite τ).comp Primrec.snd) Primrec.id
  refine ⟨PolyList.subst τ ∘ penaltyTwoMonitorPoly 8 H E, hs.comp hM, fun P => ⟨?_, ?_⟩⟩
  · refine ((PolyList.degree_subst_le hd _).trans_eq (Nat.mul_one _)).trans ?_
    exact degree_monitorPoly_le H E _ _ _ P
  · rw [hH E P, isPosSomewhere_iff]
    refine exists_congr fun ρ => and_congr_right fun _ => ?_
    obtain ⟨h, h₁, h₂⟩ := hτ ρ
    rw [Function.comp_apply, PolyList.eval_subst, penalty_eval_congr H E P h h₁ h₂]

/-- Compile strict violation on any eight-terminal coordinate zero face to strict violation
on the pair matrices of finite bond networks on 6451 labels. At fixed input degree the map
is primitive recursive and the degree bound is uniform over all input polynomials. -/
theorem exists_eight_face_compiler (E : Set (Setoid (Fin 8))) (D : ℕ) :
    ∃ (D' : ℕ) (F : PolyList (Setoid (Fin 8)) → PolyList (Fin 6451 × Fin 6451)),
      Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧
        ((∃ x ∈ bondPairLaws (Fin 6451), (F P).eval x < 0) ↔
          ∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace E ∧ P.eval μ < 0) := by
  have hms : ∀ s ∈ ms12, s.1 ≤ 8 := by simp [ms12]
  obtain ⟨M, hM, hm⟩ := exists_monitored_compiler E
  obtain ⟨D', F, hF, hf⟩ := exists_bondPair_elimSpec ms12 hms (max D 1 + 4)
    (eight_three_three_total_labels core monitor₁ monitor₂)
  refine ⟨D', fun P => (F (M (P.smul (-1)))).smul (-1), PolyList.primrec_smul (Primrec.const _)
    (hF.comp (hM.comp (PolyList.primrec_smul (Primrec.const _) Primrec.id))), fun P hd => ?_⟩
  obtain ⟨hdm, hm'⟩ := hm (P.smul (-1))
  rw [PolyList.degree_smul] at hdm
  obtain ⟨hdf, hf'⟩ := hf _ (hdm.trans (Nat.add_le_add_right (max_le_max hd le_rfl) _))
  rw [PolyList.degree_smul]
  refine ⟨hdf, ?_⟩
  simpa only [PolyList.eval_smul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_zero,
    neg_pos] using hf'.trans hm'

end Percolation.BondPair
