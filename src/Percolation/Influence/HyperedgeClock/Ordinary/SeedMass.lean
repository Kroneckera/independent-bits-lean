/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentScan

/-!
# The mass and likelihood of a scan from a fixed hyperedge

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

variable (G : Network V E) (eqv : Setoid V) (e : E) {m : ℕ}

/-- Number of atoms found from the ports of `e`, not counting any initial seed. -/
noncomputable def seedMass (π : Fin m → E) : ℕ :=
  #{j | π j ∈ edgeCompInc G eqv (occupied π) e}

/-- The scan likelihood before including the factor for a possible Palm atom. -/
noncomputable def seedLikelihood (r : E → ℝ) (t : ℝ) (π : Fin m → E) : ℝ :=
  Real.exp (t * ∑ f ∈ edgeCompInc G eqv (occupied π) e, r f) * (1 - t) ^ seedMass G eqv e π

/-- The seed mass counts occurrences of incident labels, with multiplicity. -/
theorem seedMass_eq_sum (π : Fin m → E) :
    seedMass G eqv e π = ∑ j, if π j ∈ edgeCompInc G eqv (occupied π) e then 1 else 0 :=
  card_filter _ _

/-- Factorisation of the seed likelihood into the waiting and atom factors. -/
theorem seedLikelihood_def (r : E → ℝ) (t : ℝ) (π : Fin m → E) :
    seedLikelihood G eqv e r t π =
      Real.exp (t * ∑ f ∈ edgeCompInc G eqv (occupied π) e, r f) * (1 - t) ^ seedMass G eqv e π :=
  rfl

omit [Fintype E] in
/-- An atom permutation preserves the occupied labels. -/
theorem occupied_perm (π : Fin m → E) (σ : Equiv.Perm (Fin m)) : occupied (π ∘ σ) = occupied π := by
  funext f
  simp only [occupied_apply, Function.comp_apply, ← σ.surjective.exists (p := fun j => π j = f)]

/-- Reordering the atoms does not change their total mass in a scan. -/
theorem seedMass_perm (π : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    seedMass G eqv e (π ∘ σ) = seedMass G eqv e π := by
  rw [seedMass_eq_sum, seedMass_eq_sum, occupied_perm]
  exact Equiv.sum_comp σ (fun j => if π j ∈ edgeCompInc G eqv (occupied π) e then 1 else 0)

/-- Partition obtained by disclosing one activation of label `f`. -/
noncomputable def eqvAdd (G : Network V E) (eqv : Setoid V) (f : E) : Setoid V :=
  eqv ⊔ G.conn (fun x => decide (f = x))

omit [Fintype E] in
/-- Inserting an atom is equivalent to contracting its ports before opening the other labels. -/
theorem eqvAdd_sup_conn (f : E) (π : Fin m → E) :
    eqvAdd G eqv f ⊔ G.conn (occupied π) =
      eqv ⊔ G.conn (occupied (Fin.cons f π : Fin (m + 1) → E)) := by
  rw [eqvAdd, sup_assoc, ← Network.conn_sup]
  congr 2
  funext x
  simp [occupied_apply, Fin.exists_fin_succ]

/-- The scan sees the same labels after transferring the inserted atom to the partition. -/
theorem edgeCompInc_cons (f : E) (π : Fin m → E) :
    edgeCompInc G eqv (occupied (Fin.cons f π : Fin (m + 1) → E)) e =
      edgeCompInc G (eqvAdd G eqv f) (occupied π) e := by
  ext x
  rw [mem_edgeCompInc, mem_edgeCompInc, eqvAdd_sup_conn]

variable {f : E}

/-- An initially incident label remains incident when any further labels open. -/
theorem mem_edgeCompInc_cons (hf : f ∈ edgeCompInc G eqv (fun _ => false) e) (π : Fin m → E) :
    f ∈ edgeCompInc G (eqvAdd G eqv f) (occupied π) e := by
  rw [← edgeCompInc_cons]
  exact edgeCompInc_mono G eqv (fun _ => Bool.false_le _) e hf

/-- Each disclosed incident atom uses one unit of the arrival budget. -/
theorem seedMass_cons (hf : f ∈ edgeCompInc G eqv (fun _ => false) e) (π : Fin m → E) :
    seedMass G eqv e (Fin.cons f π) = seedMass G (eqvAdd G eqv f) e π + 1 := by
  rw [seedMass_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, edgeCompInc_cons,
    ite_eq_left (mem_edgeCompInc_cons G eqv e hf π), add_comm, seedMass_eq_sum]
  simp only [Fin.cons_succ]

/-- Factoring out the already scanned part of one incident interval. -/
theorem seedLikelihood_cons (hf : f ∈ edgeCompInc G eqv (fun _ => false) e)
    (π : Fin m → E) (r : E → ℝ) (t x : ℝ) :
    seedLikelihood G eqv e r t (Fin.cons f π) =
      (Real.exp (t * (x * r f)) * (1 - t)) * seedLikelihood G (eqvAdd G eqv f) e
        (Function.update r f ((1 - x) * r f)) t π := by
  have h := mem_edgeCompInc_cons G eqv e hf π
  have hs : (∑ g ∈ edgeCompInc G (eqvAdd G eqv f) (occupied π) e, r g) =
      x * r f + ∑ g ∈ edgeCompInc G (eqvAdd G eqv f) (occupied π) e,
        Function.update r f ((1 - x) * r f) g := by
    rw [sum_update_of_mem h, sdiff_singleton_eq_erase, ← add_sum_erase _ r h]
    ring
  rw [seedLikelihood, seedLikelihood, edgeCompInc_cons, seedMass_cons G eqv e hf,
    hs, mul_add, Real.exp_add, pow_succ]
  ac_rfl

/-- If no initially incident edge has positive rate, every supported placement exhausts
immediately and the likelihood is one. -/
theorem seedLikelihood_of_exhausted {r : E → ℝ} (hr : ∀ f, 0 ≤ r f)
    (h : ¬∃ f ∈ edgeCompInc G eqv (fun _ => false) e, 0 < r f)
    (π : Fin m → E) (hπ : ∀ j, 0 < r (π j)) (t : ℝ) : seedLikelihood G eqv e r t π = 1 := by
  have hn (j : Fin m) : π j ∉ edgeCompInc G eqv (fun _ => false) e :=
    fun hj => h ⟨_, hj, hπ j⟩
  have hi : edgeCompInc G eqv (occupied π) e = edgeCompInc G eqv (fun _ => false) e := by
    refine edgeCompInc_congr G eqv (fun _ => Bool.false_le _) fun f hf => ?_
    rw [occupied_apply, decide_eq_false_iff_not]
    rintro ⟨j, rfl⟩
    exact hn j hf
  have hz : ∑ f ∈ edgeCompInc G eqv (fun _ => false) e, r f = 0 :=
    sum_eq_zero fun f hf => le_antisymm (not_lt.mp fun hp => h ⟨f, hf, hp⟩) (hr f)
  simp only [seedLikelihood, seedMass_eq_sum, hi, hn, ite_false, sum_const_zero, hz,
    mul_zero, Real.exp_zero, pow_zero, mul_one]

/-- The root of a Palm placement uses the seed likelihood with one additional atom factor. -/
theorem edgeCompLikelihood_cons (he : (G.members e).Nonempty) (r : E → ℝ) (t : ℝ)
    (π : Fin m → E) :
    edgeCompLikelihood G eqv r (Fin.cons e π) 0 t =
      seedLikelihood G (eqvAdd G eqv e) e r t π * (1 - t) := by
  obtain ⟨v, hv⟩ := he
  have h := (mem_edgeCompInc G eqv (fun _ => false) e e).mpr ⟨v, hv, v, hv, Setoid.refl' _ _⟩
  rw [edgeCompLikelihood, edgeCompRate, Fin.cons_zero, edgeCompInc_cons, edgeCompMass_eq_card,
    Fin.cons_zero]
  change _ * (1 - t) ^ seedMass G eqv e (Fin.cons e π) = _
  rw [seedMass_cons G eqv e h, pow_succ, seedLikelihood, mul_assoc]

end Percolation.Influence.HyperedgeClock
