/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Stage
public import Percolation.Network.Cluster

/-!
# Gluing two stages

Identify the first right end with the second left end and retain all the common probes.
The trace of the resulting join is the series composition of the two partitions.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.SerialChain

/-- Embed the first pair of ends and all shared probes. -/
def leftMap {I : Type*} : Bool ⊕ I → Fin 3 ⊕ I
  | .inl false => .inl 0
  | .inl true => .inl 1
  | .inr i => .inr i

/-- Embed the second pair of ends and all shared probes. -/
def rightMap {I : Type*} : Bool ⊕ I → Fin 3 ⊕ I
  | .inl false => .inl 1
  | .inl true => .inl 2
  | .inr i => .inr i

/-- Select the two outer ends and all shared probes. -/
def outerMap {I : Type*} : Bool ⊕ I → Fin 3 ⊕ I
  | .inl false => .inl 0
  | .inl true => .inl 2
  | .inr i => .inr i

/-- Series composition of two terminal partitions on `Bool ⊕ I`: glue `π₁`'s right end to `π₂`'s
left end and identify all probes, then trace onto the outer ends and probes. -/
def seriesPart {I : Type*} (π₁ π₂ : Setoid (Bool ⊕ I)) : Setoid (Bool ⊕ I) :=
  (π₁.map leftMap ⊔ π₂.map rightMap).comap outerMap

/-- Series composition of two terminal-partition laws on `Bool ⊕ I`. -/
noncomputable def seriesLaw {I : Type*} [Finite I]
    (μ₁ μ₂ : Setoid (Bool ⊕ I) → ℝ) (π : Setoid (Bool ⊕ I)) : ℝ :=
  ∑ π₁ : Setoid (Bool ⊕ I), ∑ π₂ : Setoid (Bool ⊕ I),
    if seriesPart π₁ π₂ = π then μ₁ π₁ * μ₂ π₂ else 0

/-- A partition factorization on disjoint edge blocks induces the series law. -/
theorem termLaw_eq_seriesLaw {I V V₁ V₂ E E₁ E₂ : Type*} [Finite I]
    [Fintype E] [DecidableEq E] [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (G : Network V E) (t : Bool ⊕ I → V) (p : E → ℝ)
    (G₁ : Network V₁ E₁) (t₁ : Bool ⊕ I → V₁) (p₁ : E₁ → ℝ)
    (G₂ : Network V₂ E₂) (t₂ : Bool ⊕ I → V₂) (p₂ : E₂ → ℝ)
    (eE : E₁ ⊕ E₂ ≃ E) (hp : p ∘ eE = Sum.elim p₁ p₂)
    (hpart : ∀ ω₁ ω₂, (G.comp eE).termPartition t (Sum.elim ω₁ ω₂) =
      seriesPart (G₁.termPartition t₁ ω₁) (G₂.termPartition t₂ ω₂)) :
    G.termLaw t p = seriesLaw (G₁.termLaw t₁ p₁) (G₂.termLaw t₂ p₂) := by
  funext π
  rw [← G.termLaw_comp eE t p, hp]
  have h (σ : Setoid (Bool ⊕ I)) :=
    G₂.sum_termLaw_mul t₂ p₂ fun τ => if seriesPart σ τ = π then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  simp only [seriesLaw, ← mul_ite_zero, ← mul_sum, h, Network.sum_termLaw_mul]
  rw [Network.termLaw_apply, bernProb_def, bernExp_sumElim]
  exact bernExp_congr p₁ fun ω₁ => bernExp_congr p₂ fun ω₂ => by
    simp [Set.indicator_apply, hpart]

/-- Disjoint hidden vertices allow the two stage partitions to be joined before projection. -/
theorem termPartition_series_of_inj.{uI, uX, uA, uE₁, uE₂}
    {I : Type uI} {X : Type uX} {A₁ A₂ : Type uA} {E₁ : Type uE₁} {E₂ : Type uE₂} [DecidableEq X]
    (G₁ : Network ((Bool ⊕ I) ⊕ A₁) E₁) (G₂ : Network ((Bool ⊕ I) ⊕ A₂) E₂)
    (g₁ : (Bool ⊕ I) ⊕ A₁ → X) (g₂ : (Bool ⊕ I) ⊕ A₂ → X) (ι : Fin 3 ⊕ I → X)
    (hg₁ : ∀ s, g₁ (.inl s) = ι (leftMap s))
    (hg₂ : ∀ s, g₂ (.inl s) = ι (rightMap s))
    (hinj : Function.Injective
      (Sum.elim ι (Sum.elim (fun a => g₁ (.inr a)) (fun a => g₂ (.inr a)))))
    (ω₁ : E₁ → Bool) (ω₂ : E₂ → Bool) :
    ((G₁.map g₁).union (G₂.map g₂)).termPartition (ι ∘ outerMap) (Sum.elim ω₁ ω₂) =
      seriesPart (G₁.termPartition Sum.inl ω₁) (G₂.termPartition Sum.inl ω₂) := by
  let A : Bool → Type uA := fun b => match b with | false => A₁ | true => A₂
  let S : ∀ b : Bool, Setoid ((Bool ⊕ I) ⊕ A b) := fun b =>
    match b with | false => G₁.conn ω₁ | true => G₂.conn ω₂
  let f : ∀ b : Bool, Bool ⊕ I → Fin 3 ⊕ I := fun b =>
    match b with | false => leftMap | true => rightMap
  let g : ∀ b : Bool, (Bool ⊕ I) ⊕ A b → X := fun b =>
    match b with | false => g₁ | true => g₂
  have hι : Function.Injective (Sum.elim ι fun x : Σ b : Bool, A b => g x.1 (.inr x.2)) := by
    intro x y hxy
    let e : (Fin 3 ⊕ I) ⊕ (Σ b : Bool, A b) → (Fin 3 ⊕ I) ⊕ (A₁ ⊕ A₂)
      | .inl z => .inl z
      | .inr ⟨false, a⟩ => .inr (.inl a)
      | .inr ⟨true, a⟩ => .inr (.inr a)
    have hcomp : ∀ z, Sum.elim ι (fun x : Σ b : Bool, A b => g x.1 (.inr x.2)) z =
        Sum.elim ι (Sum.elim (fun a => g₁ (.inr a)) (fun a => g₂ (.inr a))) (e z) := by
      rintro (z | ⟨false | true, a⟩) <;> rfl
    rw [hcomp, hcomp] at hxy
    have he := hinj hxy
    rcases x with x | ⟨false | true, a⟩ <;> rcases y with y | ⟨false | true, b⟩ <;>
      cases he <;> rfl
  have hg : ∀ (b : Bool) (t : Bool ⊕ I), g b (.inl t) = ι (f b t) := by
    rintro (false | true) t
    · exact hg₁ t
    · exact hg₂ t
  have hsup := Setoid.comap_iSup_map S f g ι hι hg
  have hL : (⨆ b : Bool, (S b).map (g b)) =
      ((G₁.map g₁).union (G₂.map g₂)).conn (Sum.elim ω₁ ω₂) := by
    rw [iSup_bool_eq, Network.conn_union, Network.conn_map, Network.conn_map, sup_comm]
    rfl
  have hR : (⨆ b : Bool, ((S b).comap Sum.inl).map (f b)) =
      (G₁.termPartition Sum.inl ω₁).map leftMap ⊔ (G₂.termPartition Sum.inl ω₂).map rightMap := by
    rw [iSup_bool_eq, sup_comm]
    rfl
  rw [Network.termPartition, ← hL, Setoid.comap_comp, hsup, hR]
  rfl

/-- Wiring the left factor identifies its two ends before the final projection. -/
theorem seriesPart_sup_block_left {I : Type*} {π₁ π₂ : Setoid (Bool ⊕ I)}
    (h_isol : ∀ x, π₁ (.inl true) x → x = .inl true) :
    seriesPart (π₁ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))) π₂ = π₁ ⊔ π₂ := by
  let q : Fin 3 ⊕ I → Bool ⊕ I
    | .inl 0 => .inl false
    | .inl 1 => .inl false
    | .inl 2 => .inl true
    | .inr i => .inr i
  have hker : Setoid.ker q = Setoid.block ({.inl 0, .inl 1} : Set (Fin 3 ⊕ I)) := by
    ext x y
    rw [Setoid.ker_def, Setoid.block_rel]
    rcases x with x | i <;> rcases y with y | j
    · fin_cases x <;> fin_cases y <;> simp [q]
    · fin_cases x <;> simp [q]
    · fin_cases y <;> simp [q]
    · simp [q]
  have hq_ends : q ∘ outerMap = id := by
    funext x; rcases x with (false | true) | i <;> rfl
  have hq_right : q ∘ rightMap = id := by
    funext x; rcases x with (false | true) | i <;> rfl
  have hmap_left : π₁.map (q ∘ leftMap) = π₁ := by
    refine le_antisymm (Setoid.gc_map_comap.l_le fun x y hxy => ?_) fun x y hxy => ?_
    · rcases x with (false | true) | i <;> rcases y with (false | true) | j
      · exact π₁.refl' _
      · exact absurd (h_isol (.inl false) (π₁.symm' hxy)) (by simp)
      · exact hxy
      · exact absurd (h_isol (.inl false) hxy) (by simp)
      · exact π₁.refl' _
      · exact absurd (h_isol (.inr j) hxy) (by simp)
      · exact hxy
      · exact absurd (h_isol (.inr i) (π₁.symm' hxy)) (by simp)
      · exact hxy
    · rcases x with (false | true) | i <;> rcases y with (false | true) | j
      · exact (π₁.map _).refl' _
      · exact absurd (h_isol (.inl false) (π₁.symm' hxy)) (by simp)
      · exact Setoid.le_comap_map (f := q ∘ leftMap) hxy
      · exact absurd (h_isol (.inl false) hxy) (by simp)
      · exact (π₁.map _).refl' _
      · exact absurd (h_isol (.inr j) hxy) (by simp)
      · exact Setoid.le_comap_map (f := q ∘ leftMap) hxy
      · exact absurd (h_isol (.inr i) (π₁.symm' hxy)) (by simp)
      · exact Setoid.le_comap_map (f := q ∘ leftMap) hxy
  have hblk_img : (Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))).map leftMap =
      Setoid.block ({.inl 0, .inl 1} : Set (Fin 3 ⊕ I)) := by
    rw [Setoid.map_block]
    congr 1
    ext x
    simp [leftMap]
  have hblk_q : (Setoid.block ({.inl 0, .inl 1} : Set (Fin 3 ⊕ I))).map q = ⊥ := by
    rw [Setoid.map_block, Setoid.block_eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
  set R := (π₁ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))).map leftMap ⊔
    π₂.map rightMap
  have hker_le : Setoid.ker q ≤ R := by
    rw [hker]
    refine le_trans ?_ le_sup_left
    rw [Setoid.map_sup, hblk_img]
    exact le_sup_right
  have hRmap : R.map q = π₁ ⊔ π₂ := by
    simp only [R, Setoid.map_sup, Setoid.map_map, hblk_img, hblk_q, hmap_left, hq_right,
      Setoid.map_id, sup_bot_eq]
  change R.comap outerMap = π₁ ⊔ π₂
  rw [← Setoid.comap_map_of_ker_le q R hker_le, hRmap, ← Setoid.comap_comp, hq_ends,
    Setoid.comap_id]

/-- Wiring the right factor identifies its two ends before the final projection. -/
theorem seriesPart_sup_block_right {I : Type*} {π₁ π₂ : Setoid (Bool ⊕ I)}
    (h_isol : ∀ x, π₂ (.inl false) x → x = .inl false) :
    seriesPart π₁ (π₂ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))) = π₁ ⊔ π₂ := by
  let q : Fin 3 ⊕ I → Bool ⊕ I
    | .inl 0 => .inl false
    | .inl 1 => .inl true
    | .inl 2 => .inl true
    | .inr i => .inr i
  have hker : Setoid.ker q = Setoid.block ({.inl 1, .inl 2} : Set (Fin 3 ⊕ I)) := by
    ext x y
    rw [Setoid.ker_def, Setoid.block_rel]
    rcases x with x | i <;> rcases y with y | j
    · fin_cases x <;> fin_cases y <;> simp [q]
    · fin_cases x <;> simp [q]
    · fin_cases y <;> simp [q]
    · simp [q]
  have hq_ends : q ∘ outerMap = id := by
    funext x; rcases x with (false | true) | i <;> rfl
  have hq_left : q ∘ leftMap = id := by
    funext x; rcases x with (false | true) | i <;> rfl
  have hmap_right : π₂.map (q ∘ rightMap) = π₂ := by
    refine le_antisymm (Setoid.gc_map_comap.l_le fun x y hxy => ?_) fun x y hxy => ?_
    · rcases x with (false | true) | i <;> rcases y with (false | true) | j
      · exact π₂.refl' _
      · exact absurd (h_isol (.inl true) hxy) (by simp)
      · exact absurd (h_isol (.inr j) hxy) (by simp)
      · exact absurd (h_isol (.inl true) (π₂.symm' hxy)) (by simp)
      · exact π₂.refl' _
      · exact hxy
      · exact absurd (h_isol (.inr i) (π₂.symm' hxy)) (by simp)
      · exact hxy
      · exact hxy
    · rcases x with (false | true) | i <;> rcases y with (false | true) | j
      · exact (π₂.map _).refl' _
      · exact absurd (h_isol (.inl true) hxy) (by simp)
      · exact absurd (h_isol (.inr j) hxy) (by simp)
      · exact absurd (h_isol (.inl true) (π₂.symm' hxy)) (by simp)
      · exact (π₂.map _).refl' _
      · exact Setoid.le_comap_map (f := q ∘ rightMap) hxy
      · exact absurd (h_isol (.inr i) (π₂.symm' hxy)) (by simp)
      · exact Setoid.le_comap_map (f := q ∘ rightMap) hxy
      · exact Setoid.le_comap_map (f := q ∘ rightMap) hxy
  have hblk_img : (Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))).map rightMap =
      Setoid.block ({.inl 1, .inl 2} : Set (Fin 3 ⊕ I)) := by
    rw [Setoid.map_block]
    congr 1
    ext x
    simp [rightMap]
  have hblk_q : (Setoid.block ({.inl 1, .inl 2} : Set (Fin 3 ⊕ I))).map q = ⊥ := by
    rw [Setoid.map_block, Setoid.block_eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
  set R := π₁.map leftMap ⊔
    (π₂ ⊔ Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))).map rightMap
  have hker_le : Setoid.ker q ≤ R := by
    rw [hker]
    refine le_trans ?_ le_sup_right
    rw [Setoid.map_sup, hblk_img]
    exact le_sup_right
  have hRmap : R.map q = π₁ ⊔ π₂ := by
    simp only [R, Setoid.map_sup, Setoid.map_map, hblk_img, hblk_q, hmap_right, hq_left,
      Setoid.map_id, sup_bot_eq]
  change R.comap outerMap = π₁ ⊔ π₂
  rw [← Setoid.comap_map_of_ker_le q R hker_le, hRmap, ← Setoid.comap_comp, hq_ends,
    Setoid.comap_id]

/-- The one-stage chain of an admissible stage. -/
def single {I : Type*} [Fintype I] [DecidableEq I] (S : SerialStage I)
    (hkind : S.IsParallel ∨ S.IsExceptional)
    (hnfp : ∀ ω i j, ω ∉ S.breakEvent → ¬S.isFreePair i j ω)
    (hintact : 0 < bernProb S.bias {ω | S.intactNoHits ω})
    (hbrk : 0 < S.breakProb → 0 < S.breakNoHitsProb) : SerialChain I where
  len := 1
  len_pos := Nat.one_pos
  stages _ := S
  stage_kind _ := hkind
  no_freePair_of_intact _ := hnfp
  intactNoHits_pos _ := hintact
  breakNoHits_pos _ := hbrk

/-- The one-stage construction preserves the terminal law. -/
theorem single_chainLaw {I : Type*} [Fintype I] [DecidableEq I] (S : SerialStage I)
    (hkind : S.IsParallel ∨ S.IsExceptional)
    (hnfp : ∀ ω i j, ω ∉ S.breakEvent → ¬S.isFreePair i j ω)
    (hintact : 0 < bernProb S.bias {ω | S.intactNoHits ω})
    (hbrk : 0 < S.breakProb → 0 < S.breakNoHitsProb) :
    (single S hkind hnfp hintact hbrk).chainLaw =
      S.net.termLaw (Sum.map id Sum.inl) S.bias := by
  let C := single S hkind hnfp hintact hbrk
  let z₀ : Fin C.len := ⟨0, C.len_pos⟩
  let f : Bool ⊕ I ⊕ Fin S.numHidden → C.Vert := C.embedVert z₀
  let eE : Fin S.numEdges ≃ C.Edge :=
    { toFun := fun e => ⟨z₀, e⟩
      invFun := fun e => e.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨z, e⟩ => by
        have hz : z = z₀ := Fin.ext (Nat.lt_one_iff.1 z.isLt)
        subst hz; rfl }
  have hnet : C.toNetwork.comp eE = S.net.map f := by
    ext e v; rfl
  have hbias : C.toBias ∘ eE = S.bias := rfl
  have hinj : f.Injective := by
    rintro (a | i | v) (b | j | w) h
    · cases a <;> cases b <;> simp [f, SerialChain.embedVert, z₀] at h ⊢
    · cases a <;> simp [f, SerialChain.embedVert] at h
    · cases a <;> simp [f, SerialChain.embedVert] at h
    · cases b <;> simp [f, SerialChain.embedVert] at h
    · simp only [f, SerialChain.embedVert, Sum.inr.injEq, Sum.inl.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inl) h
    · simp [f, SerialChain.embedVert] at h
    · cases b <;> simp [f, SerialChain.embedVert] at h
    · simp [f, SerialChain.embedVert] at h
    · simp only [f, SerialChain.embedVert, Sum.inr.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inr) (eq_of_heq (Sigma.mk.inj h).2)
  have hterm : C.termMap = f ∘ Sum.map id Sum.inl := by
    funext x; rcases x with (false | true) | i <;> rfl
  change C.toNetwork.termLaw C.termMap C.toBias = _
  rw [← C.toNetwork.termLaw_comp eE C.termMap C.toBias, hnet, hbias, hterm]
  exact S.net.termLaw_map hinj (Sum.map id Sum.inl) S.bias

end Percolation.SerialChain
