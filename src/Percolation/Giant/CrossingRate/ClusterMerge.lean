/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms

/-!
# First and mixed differences of cluster sums under atom insertion

For a decreasing nonnegative function with increasing increments, a second insertion
can only increase the gain from the first. If both bonds cross the same pair, the
mixed difference pays for either endpoint. Summing over bonds gives the squared
crossing rates in the moderate range of `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Inserting one atom on a bond -/

open Finset ProbabilityTheory

namespace Percolation.Network.IsBond

variable {V E : Type*} {G : Network V E} {π : Setoid V}

/-- Orient a crossing bond according to the given order of the two distinct classes. -/
theorem exists_pair_of_crosses [DecidableEq V] (hG : G.IsBond) {e : E} {A B : Quotient π}
    (hne : A ≠ B) (he : G.Crosses π e s(A, B)) :
    ∃ x y, G.members e = {x, y} ∧ ⟦x⟧ = A ∧ ⟦y⟧ = B := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := (G.crosses_mk π e A B).1 he
  exact ⟨x, y, hG.members_eq_pair hx hy (fun h => hne (congrArg _ h)), rfl, rfl⟩

/-- Charge a cost on each pair to its crossing bonds. Internal bonds need only have
nonnegative cost. -/
theorem sum_crossingRate_mul_le [Finite V] [Fintype E] (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (g : Sym2 (Quotient π) → ℝ) {cost : E → ℝ}
    (hcost : ∀ e, 0 ≤ cost e)
    (hcross : ∀ P ∈ π.classPairs, ∀ e, G.Crosses π e P → g P ≤ cost e) :
    ∑ P ∈ π.classPairs, G.crossingRate r π P * g P ≤ ∑ e, r e * cost e := by
  rw [hG.sum_crossingRate_mul]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hr e)
  split_ifs with h
  · exact hcross _ h.choose_spec.1 e h.choose_spec.2
  · exact hcost e

end Percolation.Network.IsBond

namespace Percolation.CrossingRate

variable {V E : Type*} {G : Network V E}

/-- Increasing any of the counts can only coarsen the connectivity partition. -/
theorem conn_openOfCount_mono (G : Network V E) {k l : E → ℕ} (h : k ≤ l) :
    G.conn (openOfCount k) ≤ G.conn (openOfCount l) := by
  apply G.conn_mono
  intro e
  exact Bool.le_iff_imp.2 fun he => (openOfCount_apply _ _).2
    (((openOfCount_apply _ _).1 he).trans_le (h e))

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The cluster seen from a fixed vertex can only gain atoms when the counts increase. -/
theorem clusterAtoms_mono (G : Network V E) (x : V) {k l : E → ℕ} (h : k ≤ l) :
    clusterAtoms G k ⟦x⟧ ≤ clusterAtoms G l ⟦x⟧ := by
  unfold clusterAtoms
  refine (sum_le_sum fun f _ => h f).trans (sum_le_sum_of_subset ?_)
  intro f hf
  obtain ⟨u, hu, hx⟩ := not_disjoint_iff.1 (mem_incEdges.1 hf)
  exact mem_incEdges.2 (not_disjoint_iff.2 ⟨u, hu, (mem_clusterSet_iff ..).2
    (conn_openOfCount_mono G h ((mem_clusterSet_iff ..).1 hx))⟩)

variable [DecidableEq E] {k : E → ℕ} {e : E} {x y : V}

omit [Fintype V] [Fintype E] in
private theorem conn_insert_atom_iff (he : G.members e = {x, y}) (k : E → ℕ) (u v : V) :
    G.conn (openOfCount (Function.update k e (k e + 1))) u v ↔
      G.conn (openOfCount k) u v ∨
        (G.conn (openOfCount k) u x ∨ G.conn (openOfCount k) u y) ∧
        (G.conn (openOfCount k) v x ∨ G.conn (openOfCount k) v y) := by
  have hop : openOfCount (Function.update k e (k e + 1)) =
      Function.update (openOfCount k) e true := by
    funext f
    by_cases hf : f = e
    · subst f; simp [openOfCount]
    · simp only [openOfCount, Function.update_of_ne hf]
  rw [hop, G.conn_update_true_eq_sup, he, coe_pair, Setoid.sup_block_pair_iff]

omit [DecidableEq E] in
/-- The incidence sets of distinct clusters can intersect only on vacant edges. -/
private theorem sum_incEdges_union_clusters {A B : Quotient (G.conn (openOfCount k))}
    (hne : A ≠ B) :
    ∑ f ∈ incEdges G (clusterSet G k A ∪ clusterSet G k B), k f =
      clusterAtoms G k A + clusterAtoms G k B := by
  classical
  have hu : incEdges G (clusterSet G k A ∪ clusterSet G k B) =
      incEdges G (clusterSet G k A) ∪ incEdges G (clusterSet G k B) := by
    ext f
    simp only [mem_incEdges, mem_union, disjoint_union_right, not_and_or]
  rw [hu, clusterAtoms, clusterAtoms, ← sum_union_inter]
  rw [eq_comm, add_eq_left]
  refine sum_eq_zero fun f hf => Nat.eq_zero_of_not_pos fun hpos => ?_
  obtain ⟨ha, hb⟩ := mem_inter.1 hf
  obtain ⟨u, hu, huA⟩ := not_disjoint_iff.1 (mem_incEdges.1 ha)
  obtain ⟨v, hv, hvB⟩ := not_disjoint_iff.1 (mem_incEdges.1 hb)
  exact Network.not_crosses_of_open (G := G) ((openOfCount_apply k f).2 hpos)
    (mt Sym2.mk_isDiag_iff.1 hne) ((G.crosses_mk _ f A B).2
      ⟨⟨u, hu, (mem_filter.1 huA).2⟩, ⟨v, hv, (mem_filter.1 hvB).2⟩⟩)

open Classical in
private theorem clusterAtoms_insert_atom (he : G.members e = {x, y}) (k : E → ℕ) :
    clusterAtoms G (Function.update k e (k e + 1)) ⟦x⟧ =
      (∑ q ∈ ({⟦x⟧, ⟦y⟧} : Finset (Quotient (G.conn (openOfCount k)))),
        clusterAtoms G k q) + 1 := by
  have hcl : clusterSet G (Function.update k e (k e + 1)) ⟦x⟧ =
      clusterSet G k ⟦x⟧ ∪ clusterSet G k ⟦y⟧ := by
    ext u
    rw [mem_clusterSet_iff, conn_insert_atom_iff he, mem_union, mem_clusterSet_iff,
      mem_clusterSet_iff]
    let π := G.conn (openOfCount k)
    exact ⟨fun h => h.elim Or.inl fun h => h.2.imp π.symm' π.symm',
      fun h => .inr ⟨.inl (π.refl' _), h.imp π.symm' π.symm'⟩⟩
  have hi : e ∈ incEdges G (clusterSet G k ⟦x⟧ ∪ clusterSet G k ⟦y⟧) :=
    mem_incEdges.2 (not_disjoint_iff.2 ⟨x, he ▸ mem_insert_self _ _,
      mem_union_left _ ((mem_clusterSet_iff ..).2 ((G.conn _).refl' _))⟩)
  rw [clusterAtoms, hcl, sum_update_of_mem hi, add_right_comm,
    ← sum_eq_add_sum_sdiff_singleton_of_mem hi]
  congr 1
  by_cases h : (⟦x⟧ : Quotient (G.conn (openOfCount k))) = ⟦y⟧
  · rw [h, union_self, insert_eq_of_mem (mem_singleton_self _), sum_singleton]
    rfl
  · rw [sum_pair h, sum_incEdges_union_clusters h]

open Classical in
/-- Inserting an atom on a bond increases the count of its cluster by one if its endpoints
are already connected. Otherwise the two old clusters are replaced by one with both counts
and the new atom. No monotonicity or convexity of the summand is needed. -/
theorem sum_clusterAtoms_update_succ {M : Type*} [AddCommGroup M] (g : ℕ → M) (k : E → ℕ)
    (he : G.members e = {x, y}) :
    (∑ q : Quotient (G.conn (openOfCount (Function.update k e (k e + 1)))),
      g (clusterAtoms G (Function.update k e (k e + 1)) q)) -
      (∑ q : Quotient (G.conn (openOfCount k)), g (clusterAtoms G k q)) =
    if G.conn (openOfCount k) x y then
      g (clusterAtoms G k ⟦x⟧ + 1) - g (clusterAtoms G k ⟦x⟧)
    else g (clusterAtoms G k ⟦x⟧ + clusterAtoms G k ⟦y⟧ + 1) -
      g (clusterAtoms G k ⟦x⟧) - g (clusterAtoms G k ⟦y⟧) := by
  let l := Function.update k e (k e + 1)
  let π := G.conn (openOfCount k)
  let ρ := G.conn (openOfCount l)
  have hle : π ≤ ρ := conn_openOfCount_mono G (le_update_self_iff.2 (Nat.le_succ _))
  let φ : Quotient π → Quotient ρ := Quotient.lift (Quotient.mk ρ)
    fun _ _ h => Quotient.sound (hle h)
  -- Subtract the old contributions fibre by fibre, retaining only the fibre of `x`.
  rw [← sum_fiberwise univ φ (fun q => g (clusterAtoms G k q)), ← sum_sub_distrib,
    sum_eq_single_of_mem (Quotient.mk ρ x) (mem_univ _)]
  · have hfib : univ.filter (fun q => φ q = ⟦x⟧) = ({⟦x⟧, ⟦y⟧} : Finset (Quotient π)) := by
      ext q
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      change Quotient.mk ρ u = ⟦x⟧ ↔ _
      rw [Quotient.eq, Quotient.eq, Quotient.eq, conn_insert_atom_iff he]
      exact ⟨fun h => h.elim .inl And.left, fun h => .inr ⟨h, .inl (π.refl' _)⟩⟩
    rw [hfib, clusterAtoms_insert_atom he]
    split_ifs with h
    · have hq : (⟦y⟧ : Quotient π) = ⟦x⟧ := (Quotient.sound h).symm
      rw [hq, insert_eq_of_mem (mem_singleton_self _), sum_singleton, sum_singleton]
    · have hq : (⟦x⟧ : Quotient π) ≠ ⟦y⟧ := mt Quotient.exact h
      rw [sum_pair hq, sum_pair hq, sub_add_eq_sub_sub]
  · intro q _ hq
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    have hv : ¬(π v x ∨ π v y) := fun h => hq (Quotient.sound
      ((conn_insert_atom_iff he k v x).2 (.inr ⟨h, .inl (π.refl' _)⟩)))
    have hrel (u : V) : ρ u v ↔ π u v := (conn_insert_atom_iff he k u v).trans
      ⟨fun h => h.elim id fun h => (hv h.2).elim, .inl⟩
    have hfib : univ.filter (fun p => φ p = ⟦v⟧) = ({⟦v⟧} : Finset (Quotient π)) := by
      ext p
      obtain ⟨u, rfl⟩ := Quotient.exists_rep p
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact Quotient.eq.trans ((hrel u).trans Quotient.eq.symm)
    have hcl : clusterSet G l ⟦v⟧ = clusterSet G k ⟦v⟧ := by
      ext u
      simp only [clusterSet, mem_filter, mem_univ, true_and, Quotient.eq]
      exact hrel u
    have hnot : e ∉ incEdges G (clusterSet G k ⟦v⟧) := by
      simpa only [mem_incEdges, he, not_disjoint_iff, mem_insert, mem_singleton,
        or_and_right, exists_or, exists_eq_left, mem_clusterSet_iff] using hv
    rw [hfib, sum_singleton, clusterAtoms, hcl, sum_update_of_notMem hnot, ← clusterAtoms,
      sub_self]

end Percolation.CrossingRate

/-! ### Mixed differences of cluster sums -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {g : ℕ → ℝ}

/-- Increasing either old count increases the gain from joining two distinct clusters. -/
private theorem merge_gain_mono (hconv : Monotone fun n => g (n + 1) - g n)
    {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    g (a + b + 1) - g a - g b ≤ g (c + d + 1) - g c - g d := by
  have hleft (q : ℕ) : Monotone fun p => g (p + q + 1) - g p - g q := by
    refine monotone_nat_of_le_succ fun p => ?_
    have h := hconv ((Nat.le_add_right p q).trans (Nat.le_succ _))
    simp only [Nat.succ_add]
    linarith only [h]
  refine (hleft b hac).trans ?_
  dsimp only
  rw [Nat.add_comm c b, Nat.add_comm c d, sub_right_comm, sub_right_comm _ (g c)]
  exact hleft c hbd

/-- If the bond becomes internal, the difference between its two gains pays for either
endpoint. Only the lower bounds `a, b ≤ c` on the new count are needed. -/
private theorem endpoint_le_gain_change (hconv : Monotone fun n => g (n + 1) - g n)
    (hanti : Antitone g) {a b c : ℕ} (hac : a ≤ c) (hbc : b ≤ c) :
    max (g a) (g b) ≤ g (c + 1) - g c - (g (a + b + 1) - g a - g b) := by
  have ha := hanti (Nat.succ_le_succ (Nat.le_add_right a b))
  have hb := hanti (Nat.succ_le_succ (Nat.le_add_left b a))
  exact max_le (by linarith only [hb, hconv hbc]) (by linarith only [ha, hconv hac])

variable {V E : Type*}

/-- A bond meeting both classes joins them when it receives an atom. -/
private theorem conn_insert_of_crosses [DecidableEq E] {G : Network V E}
    {k : E → ℕ} {e : E} {x y : V}
    (he : G.Crosses (G.conn (openOfCount k)) e s(⟦x⟧, ⟦y⟧)) :
    G.conn (openOfCount (Function.update k e (k e + 1))) x y := by
  obtain ⟨⟨u, hu, hx⟩, ⟨v, hv, hy⟩⟩ := (G.crosses_mk ..).1 he
  let l := Function.update k e (k e + 1)
  let ρ := G.conn (openOfCount l)
  have hle : G.conn (openOfCount k) ≤ ρ :=
    conn_openOfCount_mono G (le_update_self_iff.2 (Nat.le_succ _))
  have hopen : openOfCount l e = true := by simp [l]
  exact ρ.trans' (hle (Quotient.exact hx.symm)) (ρ.trans'
    (Network.conn_of_mem_members hopen hu hv) (hle (Quotient.exact hy)))

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {G : Network V E}

open Classical in
/-- Compare the gain from inserting at `f` in two ordered count configurations.
There are only three cases, according to the connectivity of the ends of `f`. -/
private theorem insertion_gain_mono (hconv : Monotone fun n => g (n + 1) - g n)
    (hanti : Antitone g) (h0 : ∀ n, 0 ≤ g n) {k l : E → ℕ} (h : k ≤ l)
    {f : E} {x y : V} (hf : G.members f = {x, y}) :
    let H := fun m => ∑ q : Quotient (G.conn (openOfCount m)), g (clusterAtoms G m q)
    let D := (H (Function.update l f (l f + 1)) - H l) - (H (Function.update k f (k f + 1)) - H k)
    0 ≤ D ∧ (¬G.conn (openOfCount k) x y → G.conn (openOfCount l) x y →
      max (g (clusterAtoms G k ⟦x⟧)) (g (clusterAtoms G k ⟦y⟧)) ≤ D) := by
  dsimp only
  rw [sum_clusterAtoms_update_succ g l hf, sum_clusterAtoms_update_succ g k hf]
  have hx := clusterAtoms_mono G x h
  have hy := clusterAtoms_mono G y h
  by_cases hk : G.conn (openOfCount k) x y
  · rw [ite_eq_left hk, ite_eq_left (conn_openOfCount_mono G h hk)]
    exact ⟨sub_nonneg.2 (hconv hx), fun hnk => (hnk hk).elim⟩
  rw [ite_eq_right hk]
  by_cases hl : G.conn (openOfCount l) x y
  · rw [ite_eq_left hl]
    rw [← Quotient.sound hl] at hy
    have hpay := endpoint_le_gain_change hconv hanti hx hy
    exact ⟨(le_max_of_le_left (h0 _)).trans hpay, fun _ _ => hpay⟩
  rw [ite_eq_right hl]
  exact ⟨sub_nonneg.2 (merge_gain_mono hconv hx hy), fun _ hxy => (hl hxy).elim⟩

open Classical in
/-- For a nonnegative decreasing discretely convex function, the sum of mixed differences
controls the squared crossing rates. Each pair may be weighted by up to the larger value
of the function at its two endpoints. The two inserted atoms may be on the same bond. -/
theorem sum_sq_crossingRate_mul_le_second_diff (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (hconv : Monotone fun n => g (n + 1) - g n) (hanti : Antitone g) (h0 : ∀ n, 0 ≤ g n)
    (k : E → ℕ) (w : Sym2 (Quotient (G.conn (openOfCount k))) → ℝ)
    (hw : ∀ A B, A ≠ B → w s(A, B) ≤ max (g (clusterAtoms G k A)) (g (clusterAtoms G k B))) :
    let H := fun m => ∑ q : Quotient (G.conn (openOfCount m)), g (clusterAtoms G m q)
    ∑ P ∈ (G.conn (openOfCount k)).classPairs,
        G.crossingRate r (G.conn (openOfCount k)) P ^ 2 * w P ≤
      ∑ e, ∑ f, r e * r f * (H (Function.update (Function.update k e (k e + 1)) f
          (Function.update k e (k e + 1) f + 1)) -
        H (Function.update k e (k e + 1)) - H (Function.update k f (k f + 1)) + H k) := by
  intro H
  let π := G.conn (openOfCount k)
  let l (e : E) := Function.update k e (k e + 1)
  let D (e f : E) := (H (Function.update (l e) f (l e f + 1)) - H (l e)) - (H (l f) - H k)
  have hle (e : E) : k ≤ l e := le_update_self_iff.2 (Nat.le_succ _)
  have hD (e f : E) : 0 ≤ D e f := by
    obtain ⟨x, y, -, hf⟩ := card_eq_two.1 (hG2 f)
    exact (insertion_gain_mono hconv hanti h0 (hle e) hf).1
  have hpay (P) (hP : P ∈ π.classPairs) (e f : E) (he : G.Crosses π e P)
      (hf : G.Crosses π f P) : w P ≤ D e f := by
    induction P using Sym2.ind with
    | _ A B =>
      have hne := Setoid.mk_mem_classPairs.1 hP
      obtain ⟨x, y, hxy, rfl, rfl⟩ := hG.exists_pair_of_crosses hne hf
      exact (hw _ _ hne).trans ((insertion_gain_mono hconv hanti h0 (hle e) hxy).2
        (mt Quotient.sound hne) (conn_insert_of_crosses he))
  calc
    _ = ∑ P ∈ π.classPairs, G.crossingRate r π P * (G.crossingRate r π P * w P) :=
      sum_congr rfl fun _ _ => by rw [sq, mul_assoc]
    _ ≤ ∑ e, r e * ∑ f, r f * D e f := by
      refine hG.sum_crossingRate_mul_le hr _
        (fun e => sum_nonneg fun f _ => mul_nonneg (hr f) (hD e f)) ?_
      intro P hP e he
      rw [Network.crossingRate_def, sum_mul]
      refine (sum_le_sum fun f hf => mul_le_mul_of_nonneg_left
        (hpay P hP e f he (mem_filter.1 hf).2) (hr f)).trans ?_
      exact sum_le_univ_sum_of_nonneg fun f => mul_nonneg (hr f) (hD e f)
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [← mul_assoc]
      unfold D l
      rw [sub_sub_eq_add_sub, add_sub_right_comm]

private theorem monotone_trunc_increments (s : ℝ) :
    let g : ℕ → ℝ := fun n => max (1 - (n : ℝ) / s) 0
    Monotone fun n => g (n + 1) - g n := by
  intro g
  refine monotone_nat_of_le_succ fun n => ?_
  have hmid : 2 * g (n + 1) ≤ g n + g (n + 1 + 1) := by
    rcases le_total (1 - ((n + 1 : ℕ) : ℝ) / s) 0 with h | h
    · rw [show g (n + 1) = 0 from max_eq_right h, mul_zero]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    calc
      _ = (1 - (n : ℝ) / s) + (1 - ((n + 1 + 1 : ℕ) : ℝ) / s) := by
        rw [show g (n + 1) = _ from max_eq_left h]
        push_cast
        ring
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  linarith only [hmid]

private theorem trunc_ge_of_le {s : ℝ} (hs : 0 < s) {y : ℕ} (hy : (y : ℝ) ≤ s / 1000) :
    (0.999 : ℝ) ≤ max (1 - (y : ℝ) / s) 0 := by
  have h : (y : ℝ) / s ≤ 1 / 1000 := (div_le_iff₀ hs).2 (by linarith only [hy])
  exact le_max_of_le_left (by linarith only [h])

/-- The truncated linear function at `exp 60030` pays at least `0.999` times the squared
crossing rate of every pair with a count at most one thousandth of the cutoff. -/
theorem sum_second_diff_trunc_ge (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (k : E → ℕ) :
    open Classical in
    let s := Real.exp 60030
    let g : ℕ → ℝ := fun y => max (1 - (y : ℝ) / s) 0
    let H : (E → ℕ) → ℝ := fun m => ∑ q : Quotient (G.conn (openOfCount m)), g (clusterAtoms G m q)
    0.999 * (∑ pair ∈ (G.conn (openOfCount k)).classPairs,
        if pair.lift ⟨fun A B => min (clusterAtoms G k A : ℝ) (clusterAtoms G k B) ≤ s / 1000,
            fun _ _ => by simp only [min_comm]⟩ then
          G.crossingRate r (G.conn (openOfCount k)) pair ^ 2
        else 0) ≤
      ∑ e, ∑ f, r e * r f * (H (Function.update (Function.update k e (k e + 1)) f
          (Function.update k e (k e + 1) f + 1)) -
        H (Function.update k e (k e + 1)) - H (Function.update k f (k f + 1)) + H k) := by
  classical
  intro s g H
  have hs : 0 < s := Real.exp_pos _
  have hanti : Antitone g := fun _ _ h => max_le_max
    (sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.2 h) hs.le) _) le_rfl
  let Q : Sym2 (Quotient (G.conn (openOfCount k))) → Prop := fun P => P.lift
    ⟨fun A B => min (clusterAtoms G k A : ℝ) (clusterAtoms G k B) ≤ s / 1000,
      fun _ _ => by simp only [min_comm]⟩
  refine le_trans ?_ (sum_sq_crossingRate_mul_le_second_diff hG hG2 (fun e => (hr e).le)
    (monotone_trunc_increments s) hanti (fun _ => le_max_right _ _) k
    (fun P => if Q P then 0.999 else 0) ?_)
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun P _ => ?_)
    rw [mul_comm, ite_mul, mul_ite]
    simp only [Q, zero_mul, mul_zero]
  · intro A B _
    split_ifs with h
    · change min (clusterAtoms G k A : ℝ) (clusterAtoms G k B) ≤ s / 1000 at h
      rcases min_le_iff.1 h with ha | hb
      · exact le_max_of_le_left (trunc_ge_of_le hs ha)
      · exact le_max_of_le_right (trunc_ge_of_le hs hb)
    · exact le_max_of_le_left (le_max_right _ _)

end Percolation.CrossingRate
