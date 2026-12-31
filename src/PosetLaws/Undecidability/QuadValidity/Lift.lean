/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.PushForward
public import PosetLaws.Syntax.LinForm
public import PosetLaws.Undecidability.CubeLaws
public import PosetLaws.Undecidability.CubeNumbering

/-!
# Instances of quadratic validity on a larger cube

Outline: GUIDE.md §6.4.

* For `k ≤ m` an instance `(L, Z)` of quadratic validity on `B k` becomes one on `B m` with the same
  answer (`liftInstance`, `quadValid_liftInstance_iff`): its forms are composed with the
  push-forward along the projection to the first `k` coordinates (`LinForm.lift`: each term `(v, c)`
  becomes the terms `(w, c)`, `w` over `v`), and the push-forward maps `U(B m)` onto `U(B k)`.
* The quadratic of an instance is continuous in the law, so the instance has the same answer on the
  finite image laws and on their closure (`quadraticValidityFinite`).
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws

namespace PosetLaws.Undecidability

/-! ### Lifting forms and instances -/

/-- The points of `Cube m` over a point `v` of `Cube k`, as a list. -/
def Cube.fibre {k m : ℕ} (hkm : k ≤ m) (v : Cube k) : List (Cube m) :=
  (cubeList m).filter fun w => Cube.proj hkm w = v

/-- A linear form on `Cube k` composed with the push-forward along `Cube.proj`: each term `(v, c)`
becomes the terms `(w, c)` for the points `w` over `v`. -/
def _root_.PosetLaws.LinForm.lift {k m : ℕ} (hkm : k ≤ m)
    (L : LinForm (Cube k)) : LinForm (Cube m) :=
  L.flatMap fun t => (Cube.fibre hkm t.1).map fun w => (w, t.2)

theorem _root_.PosetLaws.LinForm.eval_lift {k m : ℕ} (hkm : k ≤ m)
    (L : LinForm (Cube k)) (μ : Cube m → ℝ) :
    (LinForm.lift hkm L).eval μ = L.eval (pushMass (Cube.proj hkm) μ) := by
  unfold LinForm.eval LinForm.lift
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [Cube.fibre, List.map_map, Function.comp_def, pushMass]
    rw [sum_cubeList_filter, Finset.mul_sum]

theorem _root_.PosetLaws.LinForm.forall_lift_nonneg_iff {k m : ℕ} (hkm : k ≤ m)
    (L : LinForm (Cube k)) :
    (∀ t ∈ LinForm.lift hkm L, 0 ≤ t.2) ↔ ∀ t ∈ L, 0 ≤ t.2 := by
  simp only [LinForm.lift, List.mem_flatMap, List.mem_map]
  refine ⟨fun h t ht => h (Cube.pad t.1, t.2) ⟨t, ht, _, ?_, rfl⟩, ?_⟩
  · simpa [Cube.fibre] using congrFun (Cube.proj_comp_pad hkm) t.1
  · rintro h _ ⟨s, hs, w, -, rfl⟩
    exact h s hs

theorem _root_.PosetLaws.LinForm.primrec_lift {k m : ℕ} (hkm : k ≤ m) :
    Primrec (LinForm.lift hkm) := by
  have h₁ : Primrec₂ (fun (x : LinForm (Cube k)) (t : Cube k × ℤ) =>
      (Cube.fibre hkm t.1).map fun w => (w, t.2)) :=
    Primrec.list_map ((Primrec.dom_finite (Cube.fibre hkm)).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  exact Primrec.list_flatMap Primrec.id h₁

/-- The lift of an instance on `Cube k` to `Cube m`. -/
def liftInstance {k m : ℕ} (hkm : k ≤ m) (e : List (LinForm (Cube k)) × LinForm (Cube k)) :
    List (LinForm (Cube m)) × LinForm (Cube m) :=
  (e.1.map (LinForm.lift hkm), LinForm.lift hkm e.2)

theorem primrec_liftInstance {k m : ℕ} (hkm : k ≤ m) : Primrec (liftInstance hkm) :=
  Primrec.pair (Primrec.list_map Primrec.fst ((LinForm.primrec_lift hkm).comp Primrec.snd).to₂)
    ((LinForm.primrec_lift hkm).comp Primrec.snd)

theorem oneNegSquare_liftInstance {k m : ℕ} (hkm : k ≤ m) (e : List (LinForm (Cube k)) × LinForm (Cube k))
    (μ : Cube m → ℝ) :
    oneNegSquare (liftInstance hkm e) μ = oneNegSquare e (pushMass (Cube.proj hkm) μ) := by
  unfold oneNegSquare liftInstance
  simp only [List.map_map, Function.comp_def, LinForm.eval_lift]

/-- The lifted instance is valid on `U(B m)` iff the instance is valid on `U(B k)`. -/
theorem quadValid_liftInstance_iff {k m : ℕ} (hkm : k ≤ m) (e : List (LinForm (Cube k)) × LinForm (Cube k)) :
    QuadValid m (liftInstance hkm e) ↔ QuadValid k e := by
  constructor
  · intro h ν hν
    have h' := h _ (pushMass_mem_closure Cube.monotone_pad hν)
    rwa [oneNegSquare_liftInstance, pushMass_pushMass, Cube.proj_comp_pad, pushMass_id] at h'
  · intro h μ hμ
    rw [oneNegSquare_liftInstance]
    exact h _ (pushMass_mem_closure (Cube.monotone_proj hkm) hμ)

/-- **The answers on the finite image laws and on their closure agree.** -/
theorem quadraticValidityFinite : QuadraticValidityFinite := by
  intro m e
  refine ⟨fun h μ hμ => h μ (subset_closure hμ), fun h μ hμ => ?_⟩
  have hc : IsClosed {μ : Cube m → ℝ | 0 ≤ oneNegSquare e μ} :=
    isClosed_le continuous_const (continuous_oneNegSquare e)
  exact hc.closure_subset_iff.2 h hμ

end PosetLaws.Undecidability
