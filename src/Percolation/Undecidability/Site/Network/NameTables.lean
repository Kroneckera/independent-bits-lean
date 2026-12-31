/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Network.HitSets

/-!
# The number of families with one name in every group

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

By `abs_hitProb_sub_le` a set of families of open names has to first order the probability
`(t / k) ^ M` times the number of its families with the least number `M` of names in total. This
file determines `M` and this number for the events of the tables of `IsRegisterLaw`, in which the
groups `g i` are synchronized:

* `card_synchronized`: the names of the groups satisfy a condition, and all other ports are empty;
  there are `39 m` names in total, and one family for every family of names of the groups;
* `card_synchronized_port`: the same with one further port, whose names form a set `A`; there are
  `39 m + #A` names in total;
* `card_two`: one of two full groups is synchronized; the least total number is `78`, and it is
  attained by `k ^ 40` families.
-/

@[expose] public section

open Finset

namespace Percolation

namespace SiteRegister

variable {k m : ℕ} {g : Fin m → Fin 4}

/-! ### Synchronized groups -/

/-- The family in which all ports of the group `g i` carry the one name `n i`, and the ports of the
other groups carry none. -/
noncomputable def nameFamily (g : Fin m → Fin 4) (n : Fin m → Fin k) (x : Port) : Finset (Fin k) :=
  Function.extend g (fun i => {n i}) (fun _ => ∅) x.1

/-- The names of `nameFamily g n` in the group `g i`. -/
theorem nameFamily_of_eq (hg : g.Injective) (n : Fin m → Fin k) {x : Port} {i : Fin m}
    (hx : x.1 = g i) : nameFamily g n x = {n i} := by
  rw [nameFamily, hx, hg.extend_apply]

/-- The family `nameFamily g n` has no names outside the groups `g i`. -/
theorem nameFamily_of_ne (n : Fin m → Fin k) {x : Port} (hx : ∀ i, x.1 ≠ g i) :
    nameFamily g n x = ∅ :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hx i hi.symm

/-- Synchronized groups `g i` with the names `n i`, and no names at the ports of the other groups
outside `B`: the family agrees with `nameFamily g n` off `B`. -/
theorem forall_eq_nameFamily_iff (hg : g.Injective) (n : Fin m → Fin k) (N : Port → Finset (Fin k))
    {B : Set Port} (hB : ∀ x ∈ B, ∀ i, x.1 ≠ g i) :
    (∀ x ∉ B, N x = nameFamily g n x) ↔
      (∀ x ∉ B, (∀ i, x.1 ≠ g i) → N x = ∅) ∧ ∀ i, Synchronized N (g i) (n i) := by
  refine ⟨fun h => ⟨fun x hx hxg => (h x hx).trans (nameFamily_of_ne n hxg), fun i x hx =>
    (h x fun hxB => hB x hxB i hx).trans (nameFamily_of_eq hg n hx)⟩, fun ⟨h₁, h₂⟩ x hx => ?_⟩
  by_cases hxg : ∃ i, x.1 = g i
  · obtain ⟨i, hi⟩ := hxg
    rw [nameFamily_of_eq hg n hi, h₂ i x hi]
  · rw [not_exists] at hxg
    rw [nameFamily_of_ne n hxg, h₁ x hx hxg]

/-- A family of names is determined by its values at the ports `(g i, 0, 0)`. -/
theorem nameFamily_injective (hg : g.Injective) :
    (nameFamily g : (Fin m → Fin k) → _).Injective := fun n n' h => funext fun i => by
  have := congrFun h (g i, 0, 0)
  rwa [nameFamily_of_eq hg n rfl, nameFamily_of_eq hg n' rfl, singleton_inj] at this

/-- The family `nameFamily g n` has `39 m` names in total. -/
theorem sum_card_nameFamily (hg : g.Injective) (n : Fin m → Fin k) :
    ∑ x, #(nameFamily g n x) = 39 * m := by
  rw [Fintype.sum_prod_type, ← Fintype.sum_of_injective g hg (fun _ => 39) _ (fun h hh => ?_)
    fun i => ?_]
  · simp [mul_comm]
  · simp [nameFamily_of_ne n (x := (h, _)) fun i hi => hh ⟨i, hi.symm⟩]
  · simp [nameFamily_of_eq hg n (x := (g i, _)) rfl, ZMod.card]

/-- The number of the elements with a given property, by a listing without repetitions. -/
private theorem card_subtype_eq {α β : Type*} {q : β → Prop} (F : α → β) (h : ∀ a, q (F a))
    (hF : F.Injective) (hq : ∀ b, q b → ∃ a, F a = b) : Nat.card {b // q b} = Nat.card α :=
  (Nat.card_eq_of_bijective (fun a => (⟨F a, h a⟩ : {b // q b})) ⟨fun _ _ e =>
    hF (congrArg Subtype.val e), fun ⟨b, hb⟩ => (hq b hb).imp fun _ e => Subtype.ext e⟩).symm

section Synchronized

variable {E : Set (Port → Finset (Fin k))}

/-- **Groups with one name each**, for families of names `n` with `P n`, all other ports being
empty: the total number of names, and the number of the families. -/
theorem card_synchronized (hg : g.Injective) (P : (Fin m → Fin k) → Prop) [DecidablePred P]
    (hE : ∀ N, N ∈ E ↔ (∀ x : Port, (∀ i, x.1 ≠ g i) → N x = ∅) ∧
      ∃ n, P n ∧ ∀ i, Synchronized N (g i) (n i)) :
    (∀ N ∈ E, ∑ x, #(N x) = 39 * m) ∧
      Nat.card {N // N ∈ E ∧ ∑ x, #(N x) = 39 * m} = #{n | P n} := by
  have hN {N} (hN : N ∈ E) : ∃ n, P n ∧ nameFamily g n = N := by
    obtain ⟨h₀, n, hn, h₁⟩ := (hE N).1 hN
    exact ⟨n, hn, funext fun x => ((forall_eq_nameFamily_iff hg n N (B := ∅) (by simp)).2
      ⟨fun x _ => h₀ x, h₁⟩ x (Set.notMem_empty x)).symm⟩
  refine ⟨fun N h => ?_, Eq.trans ?_ (Nat.card_eq_fintype_card.trans (Fintype.card_subtype P))⟩
  · obtain ⟨n, -, rfl⟩ := hN h
    exact sum_card_nameFamily hg n
  · refine card_subtype_eq (fun n : {n // P n} => nameFamily g n.val) (fun n => ⟨(hE _).2
      ⟨fun x hx => nameFamily_of_ne n.val hx, n, n.prop, fun i x => nameFamily_of_eq hg n.val⟩,
        sum_card_nameFamily hg n.val⟩) ((nameFamily_injective hg).comp Subtype.val_injective) ?_
    rintro N ⟨h, -⟩
    obtain ⟨n, hn, e⟩ := hN h
    exact ⟨⟨n, hn⟩, e⟩

variable {x : Port} (hg : g.Injective) (hx : ∀ i, x.1 ≠ g i)
include hg hx

/-- Synchronized groups `g i`, a further port `x`, and empty ports otherwise. -/
theorem eq_update_nameFamily_iff {n : Fin m → Fin k} {N : Port → Finset (Fin k)} :
    N = Function.update (nameFamily g n) x (N x) ↔
      (∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅) ∧ ∀ i, Synchronized N (g i) (n i) := by
  rw [Function.eq_update_iff, and_iff_right rfl]
  exact forall_eq_nameFamily_iff hg n N (B := {x}) (by rintro _ rfl; exact hx)

/-- The total number of names of synchronized groups `g i` and a further port. -/
theorem sum_card_update_nameFamily (n : Fin m → Fin k) (A : Finset (Fin k)) :
    ∑ y, #(Function.update (nameFamily g n) x A y) = 39 * m + #A := by
  rw [← sum_card_nameFamily hg n, ← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ (fun y => #(nameFamily g n y)) (mem_univ x), Function.update_self,
    nameFamily_of_ne n hx, card_empty, zero_add, add_comm]
  exact congrArg (· + _) (sum_congr rfl fun y hy => by
    rw [Function.update_of_ne (ne_of_mem_erase hy)])

/-- **Groups with one name each and one further port** `x`, whose open names form a set `A` with
`P n A`: the total number of names, and the number of the families with `j` names at `x`. -/
theorem card_synchronized_port (P : (Fin m → Fin k) → Finset (Fin k) → Prop)
    [∀ n, DecidablePred (P n)]
    (hE : ∀ N, N ∈ E ↔ (∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅) ∧
      ∃ n, P n (N x) ∧ ∀ i, Synchronized N (g i) (n i)) (j : ℕ) :
    (∀ N ∈ E, ∑ y, #(N y) = 39 * m + #(N x)) ∧
      Nat.card {N // N ∈ E ∧ ∑ y, #(N y) = 39 * m + j} =
        #{p : (Fin m → Fin k) × Finset (Fin k) | #p.2 = j ∧ P p.1 p.2} := by
  have hN {N} (hN : N ∈ E) : ∃ n, P n (N x) ∧ N = Function.update (nameFamily g n) x (N x) :=
    let ⟨h₀, n, hn, h₁⟩ := (hE N).1 hN
    ⟨n, hn, (eq_update_nameFamily_iff hg hx).2 ⟨h₀, h₁⟩⟩
  have hsum {N} (h : N ∈ E) : ∑ y, #(N y) = 39 * m + #(N x) := by
    obtain ⟨n, -, hn⟩ := hN h
    conv_lhs => rw [hn]
    exact sum_card_update_nameFamily hg hx n _
  refine ⟨fun N => hsum, ?_⟩
  refine Eq.trans ?_ (Nat.card_eq_fintype_card.trans (Fintype.card_subtype fun p :
    (Fin m → Fin k) × Finset (Fin k) => #p.2 = j ∧ P p.1 p.2))
  refine card_subtype_eq (fun p : {p : (Fin m → Fin k) × Finset (Fin k) // #p.2 = j ∧ P p.1 p.2} =>
    Function.update (nameFamily g p.val.1) x p.val.2) (fun p => ⟨?_, ?_⟩) (fun p p' e => ?_)
      fun N hN' => ?_
  · have h := (eq_update_nameFamily_iff hg hx (n := p.val.1)
      (N := Function.update (nameFamily g p.val.1) x p.val.2)).1 (by rw [Function.update_self])
    exact (hE _).2 ⟨h.1, p.val.1, by rw [Function.update_self]; exact p.prop.2, h.2⟩
  · rw [sum_card_update_nameFamily hg hx, p.prop.1]
  · have hA : p.val.2 = p'.val.2 := by simpa using congrFun e x
    have hn := congrArg (Function.update · x ∅) e
    simp only [Function.update_idem] at hn
    rw [Function.update_eq_self_iff.2 (nameFamily_of_ne p.val.1 hx).symm,
      Function.update_eq_self_iff.2 (nameFamily_of_ne p'.val.1 hx).symm] at hn
    exact Subtype.ext (Prod.ext (nameFamily_injective hg hn) hA)
  · obtain ⟨n, hn, e⟩ := hN hN'.1
    exact ⟨⟨(n, N x), Nat.add_left_cancel ((hsum hN'.1).symm.trans hN'.2), hn⟩, e.symm⟩

end Synchronized

/-! ### Two full groups -/

/-- Two full groups of which `g` is synchronized: the total number of names. -/
private theorem sum_card_of_two {g g' : Fin 4} (hgg' : g ≠ g') {N : Port → Finset (Fin k)}
    (hN : ∀ x : Port, x.1 ≠ g → x.1 ≠ g' → N x = ∅) {c : Fin k} (hc : Synchronized N g c) :
    ∑ x, #(N x) = 39 + ∑ r, #(N (g', r)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_add g g' hgg' fun h hh => sum_eq_zero fun r _ => by
    rw [hN (h, r) hh.1 hh.2, card_empty]]
  simp [hc (g, _) rfl, ZMod.card]

/-- **Two full groups of which one is synchronized**, all other ports being empty: there are at
least `78` names in total, and `k ^ 40` families with exactly `78` names. -/
theorem card_two {g g' : Fin 4} (hgg' : g ≠ g') {E : Set (Port → Finset (Fin k))}
    (hE : ∀ N, N ∈ E ↔ (∀ x : Port, x.1 = g' → (N x).Nonempty) ∧
      (∀ x : Port, x.1 ≠ g → x.1 ≠ g' → N x = ∅) ∧ ∃ c, Synchronized N g c) :
    (∀ N ∈ E, 78 ≤ ∑ x, #(N x)) ∧ Nat.card {N // N ∈ E ∧ ∑ x, #(N x) = 78} = k ^ 40 := by
  have h39 : ∑ _r : Fin 3 × ZMod 13, 1 = 39 := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, smul_eq_mul]
  have hle {N : Port → Finset (Fin k)} (h : ∀ x : Port, x.1 = g' → (N x).Nonempty)
      (r : Fin 3 × ZMod 13) : 1 ≤ #(N (g', r)) := card_pos.2 (h _ rfl)
  refine ⟨fun N hN => ?_, ?_⟩
  · obtain ⟨h', h₀, c, hc⟩ := (hE N).1 hN
    have := sum_le_sum fun r (_ : r ∈ univ) => hle h' r
    rw [sum_card_of_two hgg' h₀ hc]
    omega
  · let F (p : Fin k × (Fin 3 × ZMod 13 → Fin k)) (x : Port) : Finset (Fin k) :=
      if x.1 = g then {p.1} else if x.1 = g' then {p.2 x.2} else ∅
    have hF₁ (p) {x : Port} (hx : x.1 = g) : F p x = {p.1} := ite_eq_left hx
    have hF₂ (p) {x : Port} (hx : x.1 = g') : F p x = {p.2 x.2} := by
      simp [F, hx, hgg'.symm]
    have hF₃ (p) {x : Port} (hx : x.1 ≠ g) (hx' : x.1 ≠ g') : F p x = ∅ := by simp [F, hx, hx']
    have hk : Nat.card (Fin k × (Fin 3 × ZMod 13 → Fin k)) = k ^ 40 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_succ']
    rw [← hk]
    refine card_subtype_eq F (fun p => ⟨?_, ?_⟩) (fun p p' e => ?_) ?_
    · exact (hE _).2 ⟨fun x hx => by simp [hF₂ p hx], fun x => hF₃ p, p.1, fun x => hF₁ p⟩
    · rw [sum_card_of_two hgg' (fun x => hF₃ p) fun x => hF₁ p]
      simp only [hF₂ p (x := (g', _)) rfl, card_singleton, h39]
    · refine Prod.ext ?_ (funext fun r => ?_)
      · simpa [hF₁ _ (x := (g, _)) rfl] using congrFun e (g, 0, 0)
      · simpa [hF₂ _ (x := (g', _)) rfl] using congrFun e (g', r)
    · rintro N ⟨hN, h78⟩
      obtain ⟨h', h₀, c, hc⟩ := (hE N).1 hN
      rw [sum_card_of_two hgg' h₀ hc] at h78
      have h₁ := (sum_eq_sum_iff_of_le fun r (_ : r ∈ univ) => hle h' r).1 (by omega)
      choose f hf using fun r => card_eq_one.1 (h₁ r (mem_univ r)).symm
      refine ⟨(c, f), funext fun x => ?_⟩
      by_cases hx : x.1 = g
      · exact (hF₁ _ hx).trans (hc x hx).symm
      · by_cases hx' : x.1 = g'
        · exact (hF₂ _ hx').trans (by rw [← hf, ← hx'])
        · exact (hF₃ _ hx hx').trans (h₀ x hx hx').symm

end SiteRegister

end Percolation
