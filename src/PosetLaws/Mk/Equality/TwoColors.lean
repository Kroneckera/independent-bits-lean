/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.DisjointJoin

/-!
# Two colors: disjoint joins are disjoint meets

If a disjoint join takes exactly two colors `c` and `d`, then only the events of `c` and `d` occur
(`mem_presentColors_of_mem_trigger`), and the map is also a disjoint meet
(`isDisjointMeet_iff_isDisjointJoin_of_card_eq_two`): with both orders turned round, the color `c`
occurs where the event of `d` fails, and the color `d` where the event of `c` fails.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ} {ι : Type*} {f : (ι → Bool) → Mk k}

/-- If no event of a disjoint join occurs at the word `⊥`, then an event that occurs somewhere has a
present color: keep the coordinates of its block and switch off the others. -/
theorem mem_presentColors_of_mem_trigger {B : Fin k → Finset ι} {A : Fin k → Set (ι → Bool)}
    (hB : Pairwise (Function.onFun Disjoint B))
    (hA : ∀ i, IsUpperSet (A i) ∧ DependsOn (· ∈ A i) (B i : Set ι))
    (hf : ∀ x, (f x = .bot ↔ ∀ i, x ∉ A i) ∧ ∀ i, f x = .atom i ↔ x ∈ A i ∧ ∀ j ≠ i, x ∉ A j)
    (h0 : ∀ i, (⊥ : ι → Bool) ∉ A i) {x : ι → Bool} {i : Fin k} (hx : x ∈ A i) :
    i ∈ presentColors f := by
  classical
  refine mem_presentColors.2 ⟨(B i).piecewise x ⊥, ((hf _).2 i).2 ⟨?_, fun j hj hxj => h0 j ?_⟩⟩
  · exact ((hA i).2 fun a ha => piecewise_eq_of_mem (B i) x ⊥ (mem_coe.1 ha)).mpr hx
  · exact ((hA j).2 fun a ha => piecewise_eq_of_notMem (B i) x ⊥
      (disjoint_left.1 (hB hj) (mem_coe.1 ha))).mp hxj

/-- Two events with the colors `c ≠ d`, and none for the other colors: where none occurs, and where
only the event of the color `i` occurs. -/
private theorem forall_not_and_only_iff {c d : Fin k} (hcd : c ≠ d) {P Q : Prop} {T : Fin k → Prop}
    (hT : ∀ j, T j ↔ j = c ∧ P ∨ j = d ∧ Q) :
    ((∀ j, ¬T j) ↔ ¬P ∧ ¬Q) ∧
      ∀ i, (T i ∧ ∀ j ≠ i, ¬T j) ↔ i = c ∧ P ∧ ¬Q ∨ i = d ∧ Q ∧ ¬P := by
  have hc : T c ↔ P := by simp [hT, hcd]
  have hd : T d ↔ Q := by simp [hT, hcd.symm]
  refine ⟨⟨fun h => ⟨hc.not.1 (h c), hd.not.1 (h d)⟩, fun h j hj => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact ((hT j).1 hj).elim (fun hj => h.1 hj.2) fun hj => h.2 hj.2
  · rintro ⟨hi, hj⟩
    rcases (hT i).1 hi with ⟨rfl, hP⟩ | ⟨rfl, hQ⟩
    · exact .inl ⟨rfl, hP, hd.not.1 (hj d hcd.symm)⟩
    · exact .inr ⟨rfl, hQ, hc.not.1 (hj c hcd)⟩
  · rintro (⟨rfl, hP, hQ⟩ | ⟨rfl, hQ, hP⟩)
    · exact ⟨hc.2 hP, fun j hj hTj => ((hT j).1 hTj).elim (fun h => hj h.1) fun h => hQ h.2⟩
    · exact ⟨hd.2 hQ, fun j hj hTj => ((hT j).1 hTj).elim (fun h => hP h.2) fun h => hj h.1⟩

/-- **A disjoint join of two colors is a disjoint meet**: the event of one color is the
complement, with heads and tails exchanged, of the event of the other color. -/
theorem IsDisjointJoin.isDisjointMeet_of_card_eq_two (hf : IsDisjointJoin f)
    (h2 : #(presentColors f) = 2) : IsDisjointMeet f := by
  classical
  obtain ⟨B, A, hB, hA, hfA⟩ := hf
  obtain ⟨c, d, hcd, hpres⟩ := card_eq_two.1 h2
  obtain ⟨y, hy⟩ := mem_presentColors.1 (hpres ▸ mem_insert_self c {d})
  obtain ⟨z, hz⟩ := mem_presentColors.1 (hpres ▸ mem_insert_of_mem (mem_singleton_self d))
  -- no event occurs at `⊥`, since it would then occur at the words of both colors
  have h0 (i : Fin k) (hi : (⊥ : ι → Bool) ∈ A i) : False := by
    by_cases hic : i = c
    · exact (((hfA z).2 d).1 hz).2 i (hic ▸ hcd) ((hA i).1 bot_le hi)
    · exact (((hfA y).2 c).1 hy).2 i hic ((hA i).1 bot_le hi)
  have hA' (w : ι → Bool) (j : Fin k) : w ∈ A j ↔ j = c ∧ w ∈ A c ∨ j = d ∧ w ∈ A d := by
    refine ⟨fun hw => ?_, by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h⟩
    have hj := mem_presentColors_of_mem_trigger hB hA hfA h0 hw
    rw [hpres, mem_insert, mem_singleton] at hj
    exact hj.imp (fun h => ⟨h, h ▸ hw⟩) fun h => ⟨h, h ▸ hw⟩
  -- the events of the dual map
  let E (j : Fin k) : Set (ι → Bool) :=
    {x | j = c ∧ (fun a => !x a) ∉ A d ∨ j = d ∧ (fun a => !x a) ∉ A c}
  have hnot : ∀ (x y : ι → Bool), x ≤ y → (fun a => !y a) ≤ fun a => !x a :=
    fun x y hxy a => compl_le_compl (hxy a)
  refine ⟨fun j => B (Equiv.swap c d j), E, fun i j hij => hB ((Equiv.swap c d).injective.ne hij),
    fun j => ⟨fun x y hxy hx => hx.imp (fun h => ⟨h.1, fun hy => h.2 ((hA d).1 (hnot x y hxy) hy)⟩)
      fun h => ⟨h.1, fun hy => h.2 ((hA c).1 (hnot x y hxy) hy)⟩, fun x y hxy => propext ?_⟩,
    fun x => ?_⟩
  · refine or_congr (and_congr_right ?_) (and_congr_right ?_) <;> rintro rfl
    · exact ((hA d).2 fun a ha => congrArg (!·) (hxy a (by simpa using ha))).to_iff.not
    · exact ((hA c).2 fun a ha => congrArg (!·) (hxy a (by simpa using ha))).to_iff.not
  · have h1 := forall_not_and_only_iff hcd (hA' fun a => !x a)
    have h2 := forall_not_and_only_iff (T := (x ∈ E ·)) hcd fun j => Iff.rfl
    refine ⟨?_, fun i => ?_⟩
    · rw [dualCubeMap_eq_bot_iff, h2.1, not_not, not_not]
      have hbot := ((hfA fun a => !x a).1.trans h1.1)
      have hatom := fun i => ((hfA fun a => !x a).2 i).trans (h1.2 i)
      cases hfx : f fun a => !x a with
      | bot => simpa [hfx, not_and_or] using fun h => ((hbot.1 hfx).2 h).elim
      | atom i =>
        have := (hatom i).1 hfx
        simp only [reduceCtorEq, false_iff]
        tauto
      | top =>
        have hc := hatom c
        have hd := hatom d
        simp only [hfx, reduceCtorEq, false_iff, true_and, hcd, hcd.symm, false_and, or_false,
          false_or] at hbot hc hd
        tauto
    · rw [dualCubeMap_eq_atom_iff, (hfA _).2 i, h1.2 i, h2.2 i]
      tauto

/-- **For two colors disjoint joins and disjoint meets are the same.** -/
theorem isDisjointMeet_iff_isDisjointJoin_of_card_eq_two (h2 : #(presentColors f) = 2) :
    IsDisjointMeet f ↔ IsDisjointJoin f := by
  refine ⟨fun h => ?_, fun h => h.isDisjointMeet_of_card_eq_two h2⟩
  rw [← isDisjointMeet_dualCubeMap_iff]
  exact IsDisjointJoin.isDisjointMeet_of_card_eq_two h (by simpa using h2)

end PosetLaws.Mk
