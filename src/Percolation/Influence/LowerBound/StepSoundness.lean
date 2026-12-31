/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.Center
public import Percolation.Tools.Combinatorics.MaskPartitionMerge
public import Percolation.Tools.Combinatorics.MaskPartitionTrace

/-!
# One step of partition elimination

Merging equal keys sums their weights. The five branches represent the possible
partitions of one triple, followed by a trace on the retained vertices.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open MaskPartition

/-- Setoid of copy `c : Fin 10` in state `s : Fin 5`, supported on the triple `tenTriple c`. -/
def copyStateSetoid (c : Fin 10) (s : Fin 5) : Setoid (Fin 12) :=
  (threeStateToSetoid s).map (tenTriple c)

/-- Evaluating an empty row gives zero. -/
theorem evalList_nil_eq (f : Setoid (Fin 12) → ℝ) : evalList [] f = 0 := by
  simp [evalList]

/-- Evaluation splits into the contribution of the first entry and the remaining row. -/
theorem evalList_cons_eq (p : ℕ × ℕ) (st : List (ℕ × ℕ)) (f : Setoid (Fin 12) → ℝ) :
    evalList (p :: st) f = (p.2 : ℝ) * f (codeToSetoid p.1) + evalList st f := by
  simp [evalList]

/-- Keys produced by `ins1` satisfy any predicate holding for the new key and the old keys. -/
private theorem ins1_mem_of (k v : ℕ) (P : ℕ → Prop) (hk : P k) :
    ∀ (l : List (ℕ × ℕ)), (∀ q ∈ l, P q.1) → ∀ p ∈ ins1 k v l, P p.1
  | [], _, p, hp => by
    simp only [ins1, List.mem_singleton] at hp
    subst hp
    exact hk
  | (k', v') :: xs, hl, p, hp => by
    have hk' : P k' := hl (k', v') (by simp)
    have hxs : ∀ q ∈ xs, P q.1 := fun q hq => hl q (by simp [hq])
    simp only [ins1] at hp
    split_ifs at hp with h1 h2
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hk'
      · exact hxs p hp'
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hk
      · rcases List.mem_cons.1 hp' with rfl | hp''
        · exact hk'
        · exact hxs p hp''
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hk'
      · exact ins1_mem_of k v P hk xs hxs p hp'

/-- `ins1` keeps a strictly key-sorted list strictly key-sorted. -/
private theorem ins1_pairwise (k v : ℕ) :
    ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun p q => p.1 < q.1) →
      (ins1 k v l).Pairwise (fun p q => p.1 < q.1)
  | [], _ => by simp [ins1]
  | (k', v') :: xs, h => by
    have hlt : ∀ q ∈ xs, k' < q.1 := (List.pairwise_cons.1 h).1
    have hxs : xs.Pairwise (fun p q => p.1 < q.1) := (List.pairwise_cons.1 h).2
    simp only [ins1]
    split_ifs with h1 h2
    · have hkk : k = k' := by simpa using h1
      subst hkk
      exact List.pairwise_cons.2 ⟨hlt, hxs⟩
    · refine List.pairwise_cons.2 ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨hlt, hxs⟩⟩
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact h2
      · exact lt_trans h2 (hlt q hq')
    · have hne : k ≠ k' := fun e => h1 (by simp [e])
      have hlt' : k' < k := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hne)
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, ins1_pairwise k v xs hxs⟩
      exact ins1_mem_of k v (fun x => k' < x) hlt' xs hlt q hq

/-- `ins1` on a valid state gives a valid state, provided the new key is valid. -/
private theorem ins1_valid (K k v : ℕ) (l : List (ℕ × ℕ)) (hl : ValidState K l)
    (hk : ValidMasks (unpack k) ∧ ∀ m ∈ unpack k, (m &&& K) = m) :
    ValidState K (ins1 k v l) :=
  ⟨ins1_pairwise k v l hl.1,
    ins1_mem_of k v (fun x => ValidMasks (unpack x) ∧ ∀ m ∈ unpack x, (m &&& K) = m) hk l
      (fun q hq => hl.2 q hq)⟩

/-- `ins1` adds the new value at its key to the evaluation, with no sortedness needed. -/
private theorem evalList_ins1 (k v : ℕ) (g : Setoid (Fin 12) → ℝ) :
    ∀ l : List (ℕ × ℕ),
      evalList (ins1 k v l) g = (v : ℝ) * g (codeToSetoid k) + evalList l g
  | [] => by simp [ins1, evalList_cons_eq, evalList_nil_eq]
  | (k', v') :: xs => by
    simp only [ins1]
    split_ifs with h1 h2
    · have hkk : k = k' := by simpa using h1
      subst hkk
      rw [evalList_cons_eq, evalList_cons_eq]
      push_cast
      ring
    · rw [evalList_cons_eq, evalList_cons_eq]
    · rw [evalList_cons_eq, evalList_ins1 k v g xs, evalList_cons_eq]
      ring

/-- Keys produced by `mergeAux` satisfy any predicate holding for all input keys. -/
private theorem mergeAux_mem_of (P : ℕ → Prop) : ∀ (f : ℕ) (xs ys : List (ℕ × ℕ)),
    (∀ q ∈ xs, P q.1) → (∀ q ∈ ys, P q.1) → ∀ p ∈ mergeAux f xs ys, P p.1
  | 0, xs, ys, _, _, p, hp => by simp [mergeAux] at hp
  | _ + 1, [], _, _, hys, p, hp => by
    simp only [mergeAux] at hp
    exact hys p hp
  | _ + 1, x :: xs, [], hxs, _, p, hp => by
    simp only [mergeAux] at hp
    exact hxs p hp
  | f + 1, (k1, v1) :: xs, (k2, v2) :: ys, hxs, hys, p, hp => by
    have hx1 : P k1 := hxs (k1, v1) (by simp)
    have hxs' : ∀ q ∈ xs, P q.1 := fun q hq => hxs q (by simp [hq])
    have hys' : ∀ q ∈ ys, P q.1 := fun q hq => hys q (by simp [hq])
    simp only [mergeAux] at hp
    split_ifs at hp with h1 h2
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hx1
      · exact mergeAux_mem_of P f xs ys hxs' hys' p hp'
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hx1
      · exact mergeAux_mem_of P f xs ((k2, v2) :: ys) hxs' hys p hp'
    · rcases List.mem_cons.1 hp with rfl | hp'
      · exact hys (k2, v2) (by simp)
      · exact mergeAux_mem_of P f ((k1, v1) :: xs) ys hxs hys' p hp'

/-- `mergeAux` keeps two strictly key-sorted lists strictly key-sorted. -/
private theorem mergeAux_pairwise : ∀ (f : ℕ) (xs ys : List (ℕ × ℕ)),
    xs.Pairwise (fun p q => p.1 < q.1) → ys.Pairwise (fun p q => p.1 < q.1) →
    (mergeAux f xs ys).Pairwise (fun p q => p.1 < q.1)
  | 0, xs, ys, _, _ => by simp [mergeAux]
  | _ + 1, [], ys, _, hys => by simpa [mergeAux] using hys
  | _ + 1, x :: xs, [], hxs, _ => by simpa [mergeAux] using hxs
  | f + 1, (k1, v1) :: xs, (k2, v2) :: ys, hxs, hys => by
    have hx : ∀ q ∈ xs, k1 < q.1 := (List.pairwise_cons.1 hxs).1
    have hxs' : xs.Pairwise (fun p q => p.1 < q.1) := (List.pairwise_cons.1 hxs).2
    have hy : ∀ q ∈ ys, k2 < q.1 := (List.pairwise_cons.1 hys).1
    have hys' : ys.Pairwise (fun p q => p.1 < q.1) := (List.pairwise_cons.1 hys).2
    simp only [mergeAux]
    split_ifs with h1 h2
    · have hk : k1 = k2 := by simpa using h1
      subst hk
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, mergeAux_pairwise f xs ys hxs' hys'⟩
      exact mergeAux_mem_of (fun x => k1 < x) f xs ys hx (fun q hq' => hy q hq') q hq
    · refine List.pairwise_cons.2
        ⟨fun q hq => ?_, mergeAux_pairwise f xs ((k2, v2) :: ys) hxs' hys⟩
      refine mergeAux_mem_of (fun x => k1 < x) f xs ((k2, v2) :: ys) hx ?_ q hq
      intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq''
      · exact h2
      · exact lt_trans h2 (hy q' hq'')
    · refine List.pairwise_cons.2
        ⟨fun q hq => ?_, mergeAux_pairwise f ((k1, v1) :: xs) ys hxs hys'⟩
      refine mergeAux_mem_of (fun x => k2 < x) f ((k1, v1) :: xs) ys ?_ hy q hq
      intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq''
      · exact lt_of_le_of_ne (not_lt.1 h2) (fun e => h1 (by simp [e]))
      · exact lt_trans (lt_of_le_of_ne (not_lt.1 h2) (fun e => h1 (by simp [e]))) (hx q' hq'')

/-- `mergeAux` with enough fuel is valid on valid inputs. -/
private theorem mergeAux_valid (K f : ℕ) (xs ys : List (ℕ × ℕ)) (hxs : ValidState K xs)
    (hys : ValidState K ys) : ValidState K (mergeAux f xs ys) :=
  ⟨mergeAux_pairwise f xs ys hxs.1 hys.1,
    mergeAux_mem_of (fun x => ValidMasks (unpack x) ∧ ∀ m ∈ unpack x, (m &&& K) = m) f xs ys
      (fun q hq => hxs.2 q hq) (fun q hq => hys.2 q hq)⟩

/-- With enough fuel, `mergeAux` adds evaluations. -/
private theorem evalList_mergeAux (g : Setoid (Fin 12) → ℝ) : ∀ (f : ℕ) (xs ys : List (ℕ × ℕ)),
    xs.length + ys.length ≤ f → evalList (mergeAux f xs ys) g = evalList xs g + evalList ys g
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    subst hy
    simp [mergeAux, evalList_nil_eq]
  | _ + 1, [], ys, _ => by simp [mergeAux, evalList_nil_eq]
  | _ + 1, x :: xs, [], _ => by simp [mergeAux, evalList_nil_eq]
  | f + 1, (k1, v1) :: xs, (k2, v2) :: ys, h => by
    simp only [List.length_cons] at h
    simp only [mergeAux]
    split_ifs with h1 h2
    · have hk : k1 = k2 := by simpa using h1
      subst hk
      rw [evalList_cons_eq, evalList_mergeAux g f xs ys (by omega), evalList_cons_eq,
        evalList_cons_eq]
      push_cast
      ring
    · rw [evalList_cons_eq, evalList_mergeAux g f xs ((k2, v2) :: ys) (by simp; omega),
        evalList_cons_eq, evalList_cons_eq]
      ring
    · rw [evalList_cons_eq, evalList_mergeAux g f ((k1, v1) :: xs) ys (by simp; omega),
        evalList_cons_eq, evalList_cons_eq]
      ring

/-- `mergePairs` keeps validity. -/
private theorem mergePairs_valid (K : ℕ) : ∀ ls : List (List (ℕ × ℕ)),
    (∀ l ∈ ls, ValidState K l) → ∀ l ∈ mergePairs ls, ValidState K l
  | [], _ => by simp [mergePairs]
  | [x], h => by simpa [mergePairs] using h x (by simp)
  | x :: y :: rest, h => by
    intro l hl
    simp only [mergePairs, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact mergeAux_valid K _ x y (h x (by simp)) (h y (by simp))
    · exact mergePairs_valid K rest (fun l' hl' => h l' (by simp [hl'])) l hl

/-- `mergePairs` preserves the total evaluation. -/
private theorem mergePairs_sum (g : Setoid (Fin 12) → ℝ) : ∀ ls : List (List (ℕ × ℕ)),
    ((mergePairs ls).map fun l => evalList l g).sum = (ls.map fun l => evalList l g).sum
  | [] => by simp [mergePairs]
  | [x] => by simp [mergePairs]
  | x :: y :: rest => by
    simp only [mergePairs, List.map_cons, List.sum_cons]
    rw [evalList_mergeAux g _ x y le_rfl, mergePairs_sum g rest]
    ring

/-- `mergePairs` roughly halves the number of lists. -/
private theorem mergePairs_length : ∀ ls : List (List (ℕ × ℕ)),
    (mergePairs ls).length ≤ (ls.length + 1) / 2
  | [] => by simp [mergePairs]
  | [x] => by simp [mergePairs]
  | x :: y :: rest => by
    have ih := mergePairs_length rest
    simp only [mergePairs, List.length_cons]
    omega

/-- `mergePairs` strictly shortens a list of at least two lists. -/
private theorem mergePairs_length_lt (ls : List (List (ℕ × ℕ))) (h : 2 ≤ ls.length) :
    (mergePairs ls).length < ls.length := by
  have := mergePairs_length ls
  omega

/-- Fuelled repeated pairwise merge: valid and additive when the fuel covers the list length. -/
private theorem mergeAll_valid_eval (K : ℕ) (g : Setoid (Fin 12) → ℝ) :
    ∀ (fuel : ℕ) (ls : List (List (ℕ × ℕ))), ls.length ≤ fuel →
      (∀ l ∈ ls, ValidState K l) →
      ValidState K (mergeAll fuel ls) ∧
        evalList (mergeAll fuel ls) g = (ls.map fun l => evalList l g).sum
  | 0, ls, hlen, _ => by
    have hnil : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [mergeAll, evalList, ValidState]
  | _ + 1, [], _, _ => by simp [mergeAll, evalList, ValidState]
  | _ + 1, [x], _, h => ⟨by simpa [mergeAll] using h x (by simp), by simp [mergeAll]⟩
  | f + 1, x :: y :: rest, hlen, h => by
    have hlt : (mergePairs (x :: y :: rest)).length < (x :: y :: rest).length :=
      mergePairs_length_lt _ (by simp)
    have hfuel : (mergePairs (x :: y :: rest)).length ≤ f := by
      simp only [List.length_cons] at hlt hlen
      omega
    obtain ⟨hv, he⟩ := mergeAll_valid_eval K g f _ hfuel (mergePairs_valid K _ h)
    have heq : mergeAll (f + 1) (x :: y :: rest) = mergeAll f (mergePairs (x :: y :: rest)) := rfl
    rw [heq]
    exact ⟨hv, he.trans (mergePairs_sum g _)⟩

/-- Merging the rows preserves their validity and adds their evaluations. -/
private theorem validState_evalList_mergeAll (keep : ℕ) (ls : List (List (ℕ × ℕ)))
    (hls : ∀ l ∈ ls, ValidState keep l) (f : Setoid (Fin 12) → ℝ) :
    ValidState keep (mergeAll ls.length ls) ∧
      evalList (mergeAll ls.length ls) f = (ls.map fun l => evalList l f).sum :=
  mergeAll_valid_eval keep f ls.length ls le_rfl hls

/-- The discrete state of one copy joins no vertices. -/
theorem copyStateSetoid_zero (c : Fin 10) : copyStateSetoid c 0 = ⊥ := by
  change (⊥ : Setoid (Fin 3)).map (tenTriple c) = ⊥
  rw [Setoid.map_bot]

private theorem image_compl_zero (c : Fin 10) :
    tenTriple c '' ({0}ᶜ : Set (Fin 3)) = {tenTriple c 1, tenTriple c 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    fin_cases y
    · exact absurd (Set.mem_singleton _) hy
    · simp
    · simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩

private theorem image_compl_one (c : Fin 10) :
    tenTriple c '' ({1}ᶜ : Set (Fin 3)) = {tenTriple c 0, tenTriple c 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    fin_cases y
    · simp
    · exact absurd (Set.mem_singleton _) hy
    · simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩

private theorem image_compl_two (c : Fin 10) :
    tenTriple c '' ({2}ᶜ : Set (Fin 3)) = {tenTriple c 0, tenTriple c 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    fin_cases y
    · simp
    · simp
    · exact absurd (Set.mem_singleton _) hy
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩

private theorem image_univ_three (c : Fin 10) :
    tenTriple c '' (Set.univ : Set (Fin 3)) = {tenTriple c 0, tenTriple c 1, tenTriple c 2} := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    fin_cases y <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩

private theorem copyStateSetoid_one (c : Fin 10) :
    copyStateSetoid c 1 = Setoid.block {tenTriple c 1, tenTriple c 2} := by
  change (Setoid.block ({0}ᶜ : Set (Fin 3))).map (tenTriple c) = _
  rw [Setoid.map_block, image_compl_zero]

private theorem copyStateSetoid_two (c : Fin 10) :
    copyStateSetoid c 2 = Setoid.block {tenTriple c 0, tenTriple c 2} := by
  change (Setoid.block ({1}ᶜ : Set (Fin 3))).map (tenTriple c) = _
  rw [Setoid.map_block, image_compl_one]

private theorem copyStateSetoid_three (c : Fin 10) :
    copyStateSetoid c 3 = Setoid.block {tenTriple c 0, tenTriple c 1} := by
  change (Setoid.block ({2}ᶜ : Set (Fin 3))).map (tenTriple c) = _
  rw [Setoid.map_block, image_compl_two]

private theorem copyStateSetoid_four (c : Fin 10) :
    copyStateSetoid c 4 = Setoid.block {tenTriple c 0, tenTriple c 1, tenTriple c 2} := by
  change (⊤ : Setoid (Fin 3)).map (tenTriple c) = _
  rw [← Setoid.block_univ, Setoid.map_block, image_univ_three]

private theorem block_pair_sup (t0 t1 t2 : Fin 12) :
    Setoid.block ({t0, t1} : Set (Fin 12)) ⊔ Setoid.block ({t1, t2} : Set (Fin 12)) =
      Setoid.block ({t0, t1, t2} : Set (Fin 12)) := by
  rw [Setoid.block_sup_block_of_nonempty_inter ⟨t1, by simp, by simp⟩]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The join of the five states of copy `c` on a valid list of masks. -/
private theorem joinState_listToSetoid (c : Fin 10) (b0 b1 b2 : ℕ)
    (hb0 : b0 = 1 <<< (tenTriple c 0).val) (hb1 : b1 = 1 <<< (tenTriple c 1).val)
    (hb2 : b2 = 1 <<< (tenTriple c 2).val) (s : Fin 5) {l : List ℕ} (hl : ValidMasks l) :
    listToSetoid (joinState b0 b1 b2 s.val l) = listToSetoid l ⊔ copyStateSetoid c s ∧
      ValidMasks (joinState b0 b1 b2 s.val l) := by
  subst hb0 hb1 hb2
  have h01 : tenTriple c 0 ≠ tenTriple c 1 :=
    fun h => absurd (tenTriple_injective c h) (by decide)
  have h02 : tenTriple c 0 ≠ tenTriple c 2 :=
    fun h => absurd (tenTriple_injective c h) (by decide)
  have h12 : tenTriple c 1 ≠ tenTriple c 2 :=
    fun h => absurd (tenTriple_injective c h) (by decide)
  fin_cases s
  · refine ⟨?_, hl⟩
    change listToSetoid l = listToSetoid l ⊔ copyStateSetoid c 0
    rw [copyStateSetoid_zero, sup_bot_eq]
  · have h := listToSetoid_mergePair hl h12
    change listToSetoid (mergePair (1 <<< (tenTriple c 1).val) (1 <<< (tenTriple c 2).val) l) =
        listToSetoid l ⊔ copyStateSetoid c 1 ∧
      ValidMasks (mergePair (1 <<< (tenTriple c 1).val) (1 <<< (tenTriple c 2).val) l)
    rw [copyStateSetoid_one]
    exact h
  · have h := listToSetoid_mergePair hl h02
    change listToSetoid (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 2).val) l) =
        listToSetoid l ⊔ copyStateSetoid c 2 ∧
      ValidMasks (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 2).val) l)
    rw [copyStateSetoid_two]
    exact h
  · have h := listToSetoid_mergePair hl h01
    change listToSetoid (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 1).val) l) =
        listToSetoid l ⊔ copyStateSetoid c 3 ∧
      ValidMasks (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 1).val) l)
    rw [copyStateSetoid_three]
    exact h
  · have h1 := listToSetoid_mergePair hl h01
    have h2 := listToSetoid_mergePair h1.2 h12
    change listToSetoid (mergePair (1 <<< (tenTriple c 1).val) (1 <<< (tenTriple c 2).val)
        (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 1).val) l)) =
        listToSetoid l ⊔ copyStateSetoid c 4 ∧
      ValidMasks (mergePair (1 <<< (tenTriple c 1).val) (1 <<< (tenTriple c 2).val)
        (mergePair (1 <<< (tenTriple c 0).val) (1 <<< (tenTriple c 1).val) l))
    refine ⟨?_, h2.2⟩
    rw [h2.1, h1.1, copyStateSetoid_four, sup_assoc, block_pair_sup]

/-- Restricting a valid mask list to `keep` does not change the `f`-value of its partition, as
soon as `f` only sees the `keep`-trace. -/
private theorem f_restrict_eq (keep : ℕ) (f : Setoid (Fin 12) → ℝ)
    (hf : ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12) =
        s₂.comap Subtype.val → f s₁ = f s₂)
    {l : List ℕ} (hl : ValidMasks l) :
    f (codeToSetoid (restrictCode keep l)) = f (listToSetoid l) :=
  hf _ _ (comap_codeToSetoid_restrictCode hl keep).1

/-- One expanded entry: `expandAll` evaluates to the five joins weighted by the center weights. -/
private theorem expandAll_evalList (b0 b1 b2 keep code val : ℕ) (g : Setoid (Fin 12) → ℝ) :
    evalList (expandAll b0 b1 b2 keep code val) g =
      ∑ s : Fin 5, (centerWeightNat s : ℝ) * (val : ℝ) *
        g (codeToSetoid (restrictCode keep (joinState b0 b1 b2 s.val (unpack code)))) := by
  have h0 : ((0 : Fin 5) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [expandAll, evalList_ins1, evalList_cons_eq, evalList_nil_eq, Fin.sum_univ_five,
    h0, h1, h2, h3, h4]
  simp only [joinState, centerWeightNat, Nat.cast_mul, add_zero]
  ring

/-- `expandAll` produces a valid state. -/
private theorem expandAll_valid (c : Fin 10) (b0 b1 b2 keep code val : ℕ)
    (hb0 : b0 = 1 <<< (tenTriple c 0).val) (hb1 : b1 = 1 <<< (tenTriple c 1).val)
    (hb2 : b2 = 1 <<< (tenTriple c 2).val) (hl : ValidMasks (unpack code)) :
    ValidState keep (expandAll b0 b1 b2 keep code val) := by
  have hQ : ∀ s : Fin 5,
      ValidMasks (unpack (restrictCode keep (joinState b0 b1 b2 s.val (unpack code)))) ∧
        ∀ m ∈ unpack (restrictCode keep (joinState b0 b1 b2 s.val (unpack code))),
          (m &&& keep) = m := fun s =>
    (comap_codeToSetoid_restrictCode (joinState_listToSetoid c b0 b1 b2 hb0 hb1 hb2 s hl).2
      keep).2
  have base : ValidState keep [(restrictCode keep (unpack code), val * b0Nat)] := by
    refine ⟨List.pairwise_singleton _ _, fun q hq => ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact hQ 0
  simp only [expandAll]
  exact ins1_valid keep _ _ _
    (ins1_valid keep _ _ _ (ins1_valid keep _ _ _ (ins1_valid keep _ _ _ base (hQ 1)) (hQ 2))
      (hQ 3)) (hQ 4)

/-- Sub-lemma 2 with the masks of copy `c` given by equations (used to avoid `let`). -/
theorem runStep_generic (c : Fin 10) (b0 b1 b2 keep prevKeep : ℕ)
    (hb0 : b0 = 1 <<< (tenTriple c 0).val) (hb1 : b1 = 1 <<< (tenTriple c 1).val)
    (hb2 : b2 = 1 <<< (tenTriple c 2).val) (st : List (ℕ × ℕ)) (hst : ValidState prevKeep st)
    (f : Setoid (Fin 12) → ℝ)
    (hf : ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12) =
        s₂.comap Subtype.val → f s₁ = f s₂) :
    (∀ s : Fin 5, ValidState keep (runStepFixed b0 b1 b2 keep s.val st) ∧
      evalList (runStepFixed b0 b1 b2 keep s.val st) f =
        evalList st fun r => f (r ⊔ copyStateSetoid c s)) ∧
    (ValidState keep (runStepAll b0 b1 b2 keep st) ∧
      evalList (runStepAll b0 b1 b2 keep st) f =
        evalList st fun r =>
          ∑ s : Fin 5, (centerWeightNat s : ℝ) * f (r ⊔ copyStateSetoid c s)) := by
  have hV : ∀ p ∈ st, ValidMasks (unpack p.1) := fun p hp => (hst.2 p hp).1
  have hkey : ∀ (s : Fin 5) (p : ℕ × ℕ), p ∈ st →
      f (codeToSetoid (restrictCode keep (joinState b0 b1 b2 s.val (unpack p.1)))) =
        f (codeToSetoid p.1 ⊔ copyStateSetoid c s) := by
    intro s p hp
    rw [f_restrict_eq keep f hf (joinState_listToSetoid c b0 b1 b2 hb0 hb1 hb2 s (hV p hp)).2,
      (joinState_listToSetoid c b0 b1 b2 hb0 hb1 hb2 s (hV p hp)).1]
    rfl
  have hfixed : ∀ s : Fin 5, ValidState keep (runStepFixed b0 b1 b2 keep s.val st) ∧
      evalList (runStepFixed b0 b1 b2 keep s.val st) f =
        evalList st fun r => f (r ⊔ copyStateSetoid c s) := by
    intro s
    have hls : ∀ l ∈ st.map (fun x : ℕ × ℕ =>
        [(restrictCode keep (joinState b0 b1 b2 s.val (unpack x.1)), x.2)]),
        ValidState keep l := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      refine ⟨List.pairwise_singleton _ _, fun q hq => ?_⟩
      rw [List.mem_singleton] at hq
      subst hq
      exact (comap_codeToSetoid_restrictCode
        (joinState_listToSetoid c b0 b1 b2 hb0 hb1 hb2 s (hV x hx)).2 keep).2
    have hm := mergeAll_valid_eval keep f _ _ le_rfl hls
    dsimp only [runStepFixed]
    refine ⟨hm.1, hm.2.trans ?_⟩
    change _ = (st.map fun p => (p.2 : ℝ) * f (codeToSetoid p.1 ⊔ copyStateSetoid c s)).sum
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply, evalList_cons_eq, evalList_nil_eq, add_zero]
    rw [hkey s p hp]
  have hall : ValidState keep (runStepAll b0 b1 b2 keep st) ∧
      evalList (runStepAll b0 b1 b2 keep st) f =
        evalList st fun r =>
          ∑ s : Fin 5, (centerWeightNat s : ℝ) * f (r ⊔ copyStateSetoid c s) := by
    have hls : ∀ l ∈ st.map (fun x : ℕ × ℕ => expandAll b0 b1 b2 keep x.1 x.2),
        ValidState keep l := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      exact expandAll_valid c b0 b1 b2 keep x.1 x.2 hb0 hb1 hb2 (hV x hx)
    have hm := mergeAll_valid_eval keep f _ _ le_rfl hls
    dsimp only [runStepAll]
    refine ⟨hm.1, hm.2.trans ?_⟩
    change _ = (st.map fun p => (p.2 : ℝ) *
      ∑ s : Fin 5, (centerWeightNat s : ℝ) * f (codeToSetoid p.1 ⊔ copyStateSetoid c s)).sum
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [Function.comp_apply, expandAll_evalList, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hkey s p hp]
    ring
  exact ⟨hfixed, hall⟩

/-- Each elimination step evaluates the weighted join and restriction of one triple. -/
private theorem validState_evalList_step (c : Fin 10) (keep prevKeep : ℕ) (st : List (ℕ × ℕ))
    (hst : ValidState prevKeep st) (f : Setoid (Fin 12) → ℝ)
    (hf : ∀ s₁ s₂ : Setoid (Fin 12),
      s₁.comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} → Fin 12) =
        s₂.comap Subtype.val → f s₁ = f s₂) :
    let b0 := 1 <<< (tenTriple c 0).val
    let b1 := 1 <<< (tenTriple c 1).val
    let b2 := 1 <<< (tenTriple c 2).val
    (∀ s : Fin 5,
      ValidState keep (runStepFixed b0 b1 b2 keep s.val st) ∧
      evalList (runStepFixed b0 b1 b2 keep s.val st) f =
        evalList st fun r => f (r ⊔ copyStateSetoid c s)) ∧
    (ValidState keep (runStepAll b0 b1 b2 keep st) ∧
      evalList (runStepAll b0 b1 b2 keep st) f =
        evalList st fun r =>
          ∑ s : Fin 5, (centerWeightNat s : ℝ) * f (r ⊔ copyStateSetoid c s)) := by
  intro b0 b1 b2
  exact runStep_generic c b0 b1 b2 keep prevKeep rfl rfl rfl st hst f hf

end Percolation.Influence.LowerBound
