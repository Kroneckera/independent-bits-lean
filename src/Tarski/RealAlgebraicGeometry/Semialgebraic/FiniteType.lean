/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Tarski.RealAlgebraicGeometry.Semialgebraic.Formula
public import Tarski.RealAlgebraicGeometry.Semialgebraic.Frontier
public import Tarski.RealAlgebraicGeometry.Semialgebraic.TarskiSeidenberg

/-!
# Semialgebraic sets of vectors on a finite type

`IsSemialgebraicSet R s` (a set of vectors on a finite type that is an `R`-semialgebraic subset of
`ℝⁿ` for some numbering of the coordinates) does not depend on the numbering
(`isSemialgebraicSet_iff_of_equiv`). These sets are closed under finite Boolean operations and
under preimages and images by polynomial maps (Tarski–Seidenberg), and contain the sets cut out
by a polynomial equation or inequality and the sets defined by a quantifier-free formula in the
coordinates (`isSemialgebraicSet_of_holds_iff`).

They are also stable under `∃ y` (`IsSemialgebraicSet.setOf_exists_sumElim`) and under "for
arbitrarily small `t > 0`" (`IsSemialgebraicSet.setOf_frequently_nhdsGT_zero`). An infinite
semialgebraic set of real numbers has nonempty interior
(`IsSemialgebraicSet.nonempty_interior_of_infinite`), so a countable one is finite
(`IsSemialgebraicSet.finite_of_countable`), and the set of the reciprocals of the positive integers
is not semialgebraic (`not_isSemialgebraicSet_inv_natCast`).
-/

@[expose] public section

open Filter MvPolynomial Set Topology

variable {R : Type*} [CommRing R] [Algebra R ℝ] {n m : ℕ}

/-! ### Semialgebraic sets of vectors on a finite type -/

variable {ι κ : Type*}

/-- **Any numbering works**: a set of vectors on `ι` is `R`-semialgebraic exactly when it is so
after a given numbering `e : ι ≃ Fin n` of the coordinates. -/
theorem isSemialgebraicSet_iff_of_equiv (e : ι ≃ Fin n) {s : Set (ι → ℝ)} :
    IsSemialgebraicSet R s ↔ IsSemialgebraic R {x : Fin n → ℝ | x ∘ e ∈ s} := by
  refine ⟨fun ⟨n₀, e₀, h₀⟩ => ?_, fun h => ⟨n, e, h⟩⟩
  convert h₀.preimage_comp (e ∘ e₀.symm) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [show (x ∘ (e ∘ e₀.symm)) ∘ e₀ = x ∘ e from funext fun i => by simp]

/-- A set of vectors on `Fin n` is `R`-semialgebraic as a set of vectors exactly when it is an
`R`-semialgebraic subset of `ℝⁿ`. -/
@[simp]
theorem isSemialgebraicSet_fin_iff {s : Set (Fin n → ℝ)} :
    IsSemialgebraicSet R s ↔ IsSemialgebraic R s :=
  isSemialgebraicSet_iff_of_equiv (Equiv.refl _)

/-- **Definable sets are semialgebraic**: a set of vectors defined by a quantifier-free formula of
ordered rings in the coordinates (numbered by `e`, the parameters ignored) is semialgebraic. -/
theorem isSemialgebraicSet_of_holds_iff (e : ι ≃ Fin n) {φ : Tarski.Formula} (hQF : φ.IsQF)
    {s : Set (ι → ℝ)}
    (hφ : ∀ (x : Fin n → ℝ) (c : ℕ → ℝ), φ.Holds (Tarski.joinEnv x c) ↔ x ∘ e ∈ s) :
    IsSemialgebraicSet R s := by
  rw [isSemialgebraicSet_iff_of_equiv e]
  convert IsSemialgebraicIn.setOf_holds (K := ℝ) hQF (0 : ℕ → R) using 1
  ext x
  exact (hφ x _).symm

/-- The whole space of vectors on a finite type is semialgebraic. -/
theorem isSemialgebraicSet_univ [Finite ι] : IsSemialgebraicSet R (Set.univ : Set (ι → ℝ)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simpa [isSemialgebraicSet_iff_of_equiv e] using IsSemialgebraicIn.univ (K := ℝ) (R := R)

/-- The set where one polynomial is at most another is semialgebraic. -/
theorem isSemialgebraicSet_setOf_aeval_le [Finite ι] (p q : MvPolynomial ι R) :
    IsSemialgebraicSet R {x : ι → ℝ | aeval x p ≤ aeval x q} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simpa [isSemialgebraicSet_iff_of_equiv e, aeval_rename] using
    IsSemialgebraicIn.setOf_aeval_le (K := ℝ) (rename e p) (rename e q)

/-- The set where one polynomial is less than another is semialgebraic. -/
theorem isSemialgebraicSet_setOf_aeval_lt [Finite ι] (p q : MvPolynomial ι R) :
    IsSemialgebraicSet R {x : ι → ℝ | aeval x p < aeval x q} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simpa [isSemialgebraicSet_iff_of_equiv e, aeval_rename] using
    IsSemialgebraicIn.setOf_aeval_lt (K := ℝ) (rename e p) (rename e q)

/-- The set where two polynomials agree is semialgebraic. -/
theorem isSemialgebraicSet_setOf_aeval_eq [Finite ι] (p q : MvPolynomial ι R) :
    IsSemialgebraicSet R {x : ι → ℝ | aeval x p = aeval x q} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simpa [isSemialgebraicSet_iff_of_equiv e, aeval_rename] using
    IsSemialgebraicIn.setOf_aeval_eq (K := ℝ) (rename e p) (rename e q)

namespace IsSemialgebraicSet

variable {s t : Set (ι → ℝ)}

/-- The coordinates of a semialgebraic set of vectors form a finite type. -/
theorem finite (hs : IsSemialgebraicSet R s) : Finite ι :=
  let ⟨_, e, _⟩ := hs
  Finite.of_equiv _ e.symm

/-- Complements of semialgebraic sets are semialgebraic. -/
theorem compl (hs : IsSemialgebraicSet R s) : IsSemialgebraicSet R sᶜ :=
  let ⟨n, e, h⟩ := hs
  ⟨n, e, h.compl⟩

/-- Intersections of two semialgebraic sets are semialgebraic. -/
theorem inter (hs : IsSemialgebraicSet R s) (ht : IsSemialgebraicSet R t) :
    IsSemialgebraicSet R (s ∩ t) :=
  let ⟨n, e, h⟩ := hs
  ⟨n, e, h.inter ((isSemialgebraicSet_iff_of_equiv e).1 ht)⟩

/-- Unions of two semialgebraic sets are semialgebraic. -/
theorem union (hs : IsSemialgebraicSet R s) (ht : IsSemialgebraicSet R t) :
    IsSemialgebraicSet R (s ∪ t) := by
  simpa only [Set.compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

/-- Intersections of finitely many semialgebraic sets are semialgebraic. -/
theorem iInter [Finite ι] {J : Type*} [Finite J] {s : J → Set (ι → ℝ)}
    (h : ∀ j, IsSemialgebraicSet R (s j)) : IsSemialgebraicSet R (⋂ j, s j) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rw [isSemialgebraicSet_iff_of_equiv e]
  convert IsSemialgebraicIn.iInter fun j => (isSemialgebraicSet_iff_of_equiv e).1 (h j) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]

/-- Unions of finitely many semialgebraic sets are semialgebraic. -/
theorem iUnion [Finite ι] {J : Type*} [Finite J] {s : J → Set (ι → ℝ)}
    (h : ∀ j, IsSemialgebraicSet R (s j)) : IsSemialgebraicSet R (⋃ j, s j) := by
  simpa only [Set.compl_iInter, compl_compl] using (iInter fun j => (h j).compl).compl

/-- Preimages of semialgebraic sets under polynomial maps between spaces of vectors on finite
types are semialgebraic. -/
theorem preimage_aeval [Finite ι] {s : Set (κ → ℝ)} (hs : IsSemialgebraicSet R s)
    (f : κ → MvPolynomial ι R) :
    IsSemialgebraicSet R ((fun x : ι → ℝ => fun j => aeval x (f j)) ⁻¹' s) := by
  obtain ⟨m, eκ, hκ⟩ := hs
  obtain ⟨n, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  rw [isSemialgebraicSet_iff_of_equiv eι]
  have hset : {x : Fin n → ℝ | x ∘ eι ∈ (fun x : ι → ℝ => fun j => aeval x (f j)) ⁻¹' s} =
      (fun x : Fin n → ℝ => fun j => aeval x (rename eι (f (eκ.symm j)))) ⁻¹'
        {y : Fin m → ℝ | y ∘ eκ ∈ s} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_def, Equiv.symm_apply_apply,
      aeval_rename]
  rw [hset]
  exact hκ.preimage_aeval _

/-- **Images under polynomial maps** between spaces of vectors on finite types of semialgebraic
sets are semialgebraic (Tarski–Seidenberg). -/
theorem image_aeval [Finite κ] {s : Set (ι → ℝ)} (hs : IsSemialgebraicSet R s)
    (f : κ → MvPolynomial ι R) :
    IsSemialgebraicSet R ((fun x : ι → ℝ => fun j => aeval x (f j)) '' s) := by
  obtain ⟨n, eι, hι⟩ := hs
  obtain ⟨m, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  rw [isSemialgebraicSet_iff_of_equiv eκ]
  have hset : {y : Fin m → ℝ | y ∘ eκ ∈ (fun x : ι → ℝ => fun j => aeval x (f j)) '' s} =
      (fun x : Fin n → ℝ => fun j => aeval x (rename eι (f (eκ.symm j)))) ''
        {x : Fin n → ℝ | x ∘ eι ∈ s} := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      refine ⟨z ∘ eι.symm, ?_, ?_⟩
      · simpa only [mem_ofPred_eq, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
          using hz
      · funext j
        have h := congrFun hzy (eκ.symm j)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        simp only [aeval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        exact h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x ∘ eι, hx, ?_⟩
      funext k
      simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_rename]
  rw [hset]
  exact hι.image_aeval _

end IsSemialgebraicSet

/-! ### Quantifiers over real numbers -/

namespace IsSemialgebraicSet

variable [Finite ι]

/-- **Projections**: the vectors `x` for which some `y` has `(x, y)` in a semialgebraic set form a
semialgebraic set. -/
theorem setOf_exists_sumElim {A : Set (ι ⊕ κ → ℝ)} (hA : IsSemialgebraicSet R A) :
    IsSemialgebraicSet R {x : ι → ℝ | ∃ y : κ → ℝ, Sum.elim x y ∈ A} := by
  convert hA.image_aeval fun i => (X (.inl i) : MvPolynomial (ι ⊕ κ) R) using 1
  ext x
  simp only [aeval_X]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ .inr, by rwa [← Sum.elim_comp_inl_inr w] at hw⟩

/-- **Arbitrarily small parameters**: the vectors `x` for which `(x, t)` lies in a semialgebraic set
for arbitrarily small `t > 0` form a semialgebraic set. -/
theorem setOf_frequently_nhdsGT_zero {A : Set (ι ⊕ Unit → ℝ)} (hA : IsSemialgebraicSet R A) :
    IsSemialgebraicSet R
      {x : ι → ℝ | ∃ᶠ t in 𝓝[>] (0 : ℝ), Sum.elim x (fun _ => t) ∈ A} := by
  -- for every `ε > 0` there is `t` with `0 < t < ε` and `(x, t) ∈ A`; the variables are `(x, ε), t`
  have h₁ : IsSemialgebraicSet R {v : ι ⊕ Unit → ℝ | 0 < v (.inr ())} := by
    simpa using isSemialgebraicSet_setOf_aeval_lt (0 : MvPolynomial (ι ⊕ Unit) R) (X (.inr ()))
  have h₂ : IsSemialgebraicSet R {w : (ι ⊕ Unit) ⊕ Unit → ℝ | 0 < w (.inr ())} := by
    simpa using
      isSemialgebraicSet_setOf_aeval_lt (0 : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) R) (X (.inr ()))
  have h₃ : IsSemialgebraicSet R
      {w : (ι ⊕ Unit) ⊕ Unit → ℝ | w (.inr ()) < w (.inl (.inr ()))} := by
    simpa using isSemialgebraicSet_setOf_aeval_lt
      (X (.inr ()) : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) R) (X (.inl (.inr ())))
  have h₄ : IsSemialgebraicSet R {w : (ι ⊕ Unit) ⊕ Unit → ℝ |
      Sum.elim (fun i => w (.inl (.inl i))) (fun _ => w (.inr ())) ∈ A} := by
    convert hA.preimage_aeval (ι := (ι ⊕ Unit) ⊕ Unit)
      (Sum.elim (fun i => X (.inl (.inl i))) fun _ => X (.inr ())) using 1
    ext w
    refine iff_of_eq (congrArg (· ∈ A) (funext ?_))
    rintro (i | _) <;> simp
  convert (h₁.inter
    (h₂.inter (h₃.inter h₄)).setOf_exists_sumElim.compl).setOf_exists_sumElim.compl using 1
  ext x
  simp only [(nhdsGT_basis (0 : ℝ)).frequently_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, not_exists, not_and, not_forall, not_not]
  constructor
  · intro h ε hε
    obtain ⟨t, ⟨ht, htε⟩, htA⟩ := h (ε ()) hε
    exact ⟨fun _ => t, ht, htε, htA⟩
  · intro h ε hε
    obtain ⟨t, ht, htε, htA⟩ := h (fun _ => ε) hε
    exact ⟨t (), ⟨ht, htε⟩, htA⟩

/-- The vectors that lie in all sets of a finite list of semialgebraic sets form a semialgebraic
set. -/
theorem setOf_forall_mem_list {α : Type*} {l : List α} {s : α → Set (ι → ℝ)}
    (h : ∀ a ∈ l, IsSemialgebraicSet R (s a)) : IsSemialgebraicSet R {x | ∀ a ∈ l, x ∈ s a} := by
  induction l with
  | nil => simpa using isSemialgebraicSet_univ
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact h.1.inter (ih h.2)

omit [Finite ι] in
/-- An infinite semialgebraic set of real numbers has nonempty interior. -/
theorem nonempty_interior_of_infinite {S : Set (Fin 1 → ℝ)} (hS : IsSemialgebraicSet R S)
    (hinf : S.Infinite) : (interior S).Nonempty := by
  by_contra! hint
  -- otherwise `S` lies in its frontier, so a nonzero polynomial vanishes on it
  obtain ⟨P, hP, hPS⟩ := (isSemialgebraicSet_fin_iff.1 hS).exists_frontier_subset
  have hsub : S ⊆ frontier S := by
    rw [frontier, hint, sdiff_empty]
    exact subset_closure
  have hext {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y := funext (Fin.forall_fin_one.2 h)
  have hinj : InjOn (fun x : Fin 1 → ℝ => x 0) S := fun x _ y _ h => hext h
  refine hP (funext_set (fun _ => (fun x => x 0) '' S) (fun _ => hinf.image hinj) fun x hx => ?_)
  obtain ⟨y, hy, hyx⟩ := hx 0 (Set.mem_univ _)
  rw [map_zero, ← hext hyx]
  exact hPS (hsub hy)

/-- A countable semialgebraic set of real numbers is finite. -/
theorem finite_of_countable {S : Set (Fin 1 → ℝ)} (hS : IsSemialgebraicSet R S)
    (hc : S.Countable) : S.Finite := by
  by_contra hinf
  have h := hS.nonempty_interior_of_infinite hinf
  rw [interior_eq_empty_iff_dense_compl.2 (hc.dense_compl ℝ)] at h
  exact Set.not_nonempty_empty h

end IsSemialgebraicSet

/-- The set of the reciprocals of the positive integers is not semialgebraic. -/
theorem not_isSemialgebraicSet_inv_natCast :
    ¬IsSemialgebraicSet ℝ {x : Fin 1 → ℝ | ∃ k : ℕ, 0 < k ∧ x 0 = (k : ℝ)⁻¹} := by
  intro hS
  -- it is infinite and countable
  have hinf : {x : Fin 1 → ℝ | ∃ k : ℕ, 0 < k ∧ x 0 = (k : ℝ)⁻¹}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun (n : ℕ) (_ : Fin 1) => ((n + 1 : ℕ) : ℝ)⁻¹)
      (fun m n h => by simpa using congrFun h 0) fun n => ⟨n + 1, n.succ_pos, rfl⟩
  refine hinf (hS.finite_of_countable ?_)
  refine (Set.countable_range fun (k : ℕ) (_ : Fin 1) => (k : ℝ)⁻¹).mono ?_
  rintro x ⟨k, -, hk⟩
  exact ⟨k, funext (Fin.forall_fin_one.2 hk.symm)⟩
