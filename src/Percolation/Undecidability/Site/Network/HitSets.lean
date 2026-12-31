/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import Percolation.Law.Classes
public import Percolation.Undecidability.Site.Network.Basic
public import Percolation.Undecidability.Site.Ports

/-!
# Independent sets of open names at the ports

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

In the site network with `k` names all sites are open independently with the probability
`siteProb k t = 1 - (1 - t) ^ (1 / k)`, so that a port carries no open name with probability
exactly `1 - t`. The sets `N x` of open names at the ports are independent, and `N x = A` has the
probability `hitWeight k t A`. `hitProb k t E` is the probability of a set `E` of families `N`, a
finite sum; `lawProb_networkLaw` expresses the network law `networkLaw k t` by it.

* `hitProb_forall_nonempty`: the guards are independent of probability `t`.
* `hitProb_insert`: an event that ignores the names of one further active port has on the patterns
  with and without this port probabilities that are as `t` to `1 - t`.
* `abs_hitProb_sub_le` (**first order**): if all families of `E` have at least `M` names in total,
  then `E` has the probability `(t / k) ^ M` times the number of its families with exactly `M`
  names, up to `O(t ^ (M + 1))`.

For the last estimate let `nameWeight k t` be the probability of one given name and no other one. It
lies between `(1 - t) t / k` and `t / k` (`le_nameWeight`, `nameWeight_le`), and a family with `M`
names has the probability `(1 - t) ^ (156 - M) * nameWeight k t ^ M` (`prod_hitWeight`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace SiteRegister

variable {k : ℕ} {t : ℝ}

/-! ### The probability of a site -/

/-- The probability of a site: all `k` sites of a port are closed with probability `1 - t`. -/
noncomputable def siteProb (k : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - t) ^ (k : ℝ)⁻¹

/-- All `k` sites of a port are closed with probability `1 - t`. -/
theorem one_sub_siteProb_pow (hk : 0 < k) (ht : t ≤ 1) : (1 - siteProb k t) ^ k = 1 - t := by
  unfold siteProb
  rw [sub_sub_cancel]
  exact Real.rpow_inv_natCast_pow (sub_nonneg.2 ht) hk.ne'

/-- The probability of a site is nonnegative. -/
theorem siteProb_nonneg (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ siteProb k t := by
  unfold siteProb
  have h := Real.rpow_le_one (sub_nonneg.2 h₁) (by linarith) (inv_nonneg.2 (Nat.cast_nonneg k))
  linarith

/-- The probability of a site is at most one. -/
theorem siteProb_le_one (h₁ : t ≤ 1) : siteProb k t ≤ 1 := by
  unfold siteProb
  have h := Real.rpow_nonneg (sub_nonneg.2 h₁) (k : ℝ)⁻¹
  linarith

/-- The probability of a site is at most the probability of a guard. -/
theorem siteProb_le (hk : 0 < k) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : siteProb k t ≤ t := by
  have h := one_sub_siteProb_pow hk h₁
  have hu0 : 0 ≤ 1 - siteProb k t := sub_nonneg.2 (siteProb_le_one h₁)
  have hu1 : 1 - siteProb k t ≤ 1 := by linarith [siteProb_nonneg (k := k) h₀ h₁]
  have h' := pow_le_of_le_one hu0 hu1 hk.ne'
  linarith

/-! ### The open names at one port -/

/-- The probability that the open names at a port are exactly those in `A`. -/
noncomputable def hitWeight (k : ℕ) (t : ℝ) (A : Finset (Fin k)) : ℝ :=
  siteProb k t ^ #A * (1 - siteProb k t) ^ (k - #A)

/-- The probabilities of the sets of open names are nonnegative. -/
theorem hitWeight_nonneg (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (A : Finset (Fin k)) : 0 ≤ hitWeight k t A :=
  mul_nonneg (pow_nonneg (siteProb_nonneg (k := k) h₀ h₁) _)
    (pow_nonneg (sub_nonneg.2 (siteProb_le_one h₁)) _)

/-- A port carries no open name with probability `1 - t`. -/
theorem hitWeight_empty (hk : 0 < k) (h₁ : t ≤ 1) : hitWeight k t ∅ = 1 - t := by
  unfold hitWeight
  rw [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, one_sub_siteProb_pow hk h₁]

/-- The probabilities of the sets of open names add up to one. -/
theorem sum_hitWeight (k : ℕ) (t : ℝ) : ∑ A : Finset (Fin k), hitWeight k t A = 1 := by
  simpa [hitWeight] using Fin.sum_pow_mul_eq_add_pow (n := k) (siteProb k t) (1 - siteProb k t)

/-- A port is active with probability `t`. -/
theorem sum_hitWeight_nonempty (hk : 0 < k) (h₁ : t ≤ 1) :
    ∑ A : Finset (Fin k) with A.Nonempty, hitWeight k t A = t := by
  have h := sum_filter_add_sum_filter_not univ Finset.Nonempty (hitWeight k t)
  simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton,
    sum_hitWeight, hitWeight_empty hk h₁] at h
  linarith

/-- A given set of `j` names has probability at most `t ^ j`. -/
theorem hitWeight_le (hk : 0 < k) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (A : Finset (Fin k)) :
    hitWeight k t A ≤ t ^ #A := by
  unfold hitWeight
  have h1 : siteProb k t ^ #A ≤ t ^ #A :=
    pow_le_pow_left₀ (siteProb_nonneg (k := k) h₀ h₁) (siteProb_le hk h₀ h₁) _
  have h2 : (1 - siteProb k t) ^ (k - #A) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 (siteProb_le_one h₁))
      (by linarith [siteProb_nonneg (k := k) h₀ h₁])
  have h3 : 0 ≤ (1 - siteProb k t) ^ (k - #A) :=
    pow_nonneg (sub_nonneg.2 (siteProb_le_one h₁)) _
  calc siteProb k t ^ #A * (1 - siteProb k t) ^ (k - #A) ≤ t ^ #A * 1 :=
        mul_le_mul h1 h2 h3 (pow_nonneg h₀ _)
    _ = t ^ #A := mul_one _

/-- The probability that a port carries one given open name and no other one. -/
noncomputable def nameWeight (k : ℕ) (t : ℝ) : ℝ :=
  siteProb k t * (1 - siteProb k t) ^ (k - 1)

/-- The probability of a set of one name. -/
theorem hitWeight_singleton (a : Fin k) : hitWeight k t {a} = nameWeight k t := by
  simp [hitWeight, nameWeight]

/-- The probability of a set of names through the probability of one name. -/
theorem hitWeight_mul_pow (hk : 0 < k) (h₁ : t ≤ 1) (A : Finset (Fin k)) :
    hitWeight k t A * (1 - t) ^ #A = nameWeight k t ^ #A * (1 - t) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show #A ≤ k by simpa using A.card_le_univ)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hitWeight, nameWeight, ← one_sub_siteProb_pow hk h₁, Nat.add_sub_cancel,
    show l + 1 - #A = r by omega, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc, ← pow_add,
    ← pow_add]
  congr 2
  linear_combination hr.symm

/-- The probability of one given name is nonnegative. -/
theorem nameWeight_nonneg (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ nameWeight k t :=
  mul_nonneg (siteProb_nonneg h₀ h₁) (pow_nonneg (sub_nonneg.2 (siteProb_le_one h₁)) _)

/-- The probability of one given name is at most `t / k`: the probabilities of the `k` sets of one
name add up to at most the probability `t` that some name is open. -/
theorem nameWeight_le (hk : 0 < k) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    nameWeight k t ≤ t * (k : ℝ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.2 hk)]
  calc nameWeight k t * k = ∑ a : Fin k, hitWeight k t {a} := by
        simp [hitWeight_singleton, mul_comm]
    _ = ∑ A ∈ univ.map ⟨singleton, singleton_injective⟩, hitWeight k t A := by rw [sum_map]; rfl
    _ ≤ ∑ A : Finset (Fin k) with A.Nonempty, hitWeight k t A :=
        sum_le_sum_of_subset_of_nonneg (fun A hA => by
          obtain ⟨a, -, rfl⟩ := mem_map.1 hA
          simp) fun A _ _ => hitWeight_nonneg h₀ h₁ A
    _ = t := sum_hitWeight_nonempty hk h₁

/-- The probability of one given name is at least `(1 - t) t / k`: by Bernoulli's inequality
`t ≤ k siteProb`, and `(1 - siteProb) ^ (k - 1) ≥ (1 - siteProb) ^ k = 1 - t`. -/
theorem le_nameWeight (hk : 0 < k) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (1 - t) * (t * (k : ℝ)⁻¹) ≤ nameWeight k t := by
  have hq0 := siteProb_nonneg (k := k) h₀ h₁
  have hu0 : 0 ≤ 1 - siteProb k t := sub_nonneg.2 (siteProb_le_one h₁)
  have hu1 : 1 - siteProb k t ≤ 1 := by linarith
  have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - siteProb k t by linarith) k
  rw [one_sub_siteProb_pow hk h₁] at hbern
  have htq : t * (k : ℝ)⁻¹ ≤ siteProb k t :=
    (mul_inv_le_iff₀ (Nat.cast_pos.2 hk)).2 (by linarith)
  have hpow : 1 - t ≤ (1 - siteProb k t) ^ (k - 1) := by
    rw [← one_sub_siteProb_pow hk h₁]
    exact pow_le_pow_of_le_one hu0 hu1 (Nat.sub_le k 1)
  unfold nameWeight
  rw [mul_comm (1 - t)]
  exact mul_le_mul htq hpow (sub_nonneg.2 h₁) hq0

/-- The probability of `M` ports with one given name each and `a` empty ports, to first order. -/
theorem abs_pow_mul_nameWeight_pow_sub_le (hk : 0 < k) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) {a M n : ℕ}
    (h : a + M ≤ n) :
    |(1 - t) ^ a * nameWeight k t ^ M - (t * (k : ℝ)⁻¹) ^ M| ≤ n * t * (t * (k : ℝ)⁻¹) ^ M := by
  have hσ := nameWeight_nonneg (k := k) h₀ h₁
  have ht : 0 ≤ 1 - t := sub_nonneg.2 h₁
  have hup : (1 - t) ^ a * nameWeight k t ^ M ≤ 1 * (t * (k : ℝ)⁻¹) ^ M := by
    gcongr
    · exact pow_le_one₀ ht (sub_le_self _ h₀)
    · exact nameWeight_le hk h₀ h₁
  have hlo : (1 - n * t) * (t * (k : ℝ)⁻¹) ^ M ≤ (1 - t) ^ a * nameWeight k t ^ M := by
    have hB : 1 - n * t ≤ (1 - t) ^ (a + M) := by
      have h₂ := one_add_mul_le_pow (show -2 ≤ -t by linarith) n
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h₂
      exact h₂.trans (pow_le_pow_of_le_one ht (sub_le_self _ h₀) h)
    calc _ ≤ (1 - t) ^ (a + M) * (t * (k : ℝ)⁻¹) ^ M := by gcongr
      _ = (1 - t) ^ a * ((1 - t) * (t * (k : ℝ)⁻¹)) ^ M := by
          rw [mul_pow (1 - t), pow_add, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact le_nameWeight hk h₀ h₁
  have h₃ : 0 ≤ n * t * (t * (k : ℝ)⁻¹) ^ M := by positivity
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-! ### Independent ports -/

/-- The probability of a set `E` of families of open names, when the ports are independent. -/
noncomputable def hitProb (k : ℕ) (t : ℝ) (E : Set (Port → Finset (Fin k))) : ℝ :=
  ∑ N, E.indicator (fun N => ∏ x, hitWeight k t (N x)) N

/-- The probability of a product of sets of names. -/
theorem hitProb_forall (R : Port → Finset (Finset (Fin k))) :
    hitProb k t {N | ∀ x, N x ∈ R x} = ∏ x, ∑ A ∈ R x, hitWeight k t A := by
  rw [prod_univ_sum, hitProb]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← sum_filter]
  exact sum_congr (by ext N; simp) fun _ _ => rfl

/-- The ports of a set are all active with probability a power of `t`. -/
theorem hitProb_forall_nonempty (hk : 0 < k) (h₁ : t ≤ 1) (S : Finset Port) :
    hitProb k t {N | ∀ x ∈ S, (N x).Nonempty} = t ^ #S := by
  have h := hitProb_forall (k := k) (t := t) fun x =>
    if x ∈ S then univ.filter Finset.Nonempty else univ
  have hset : {N : Port → Finset (Fin k) | ∀ x, N x ∈
      if x ∈ S then univ.filter Finset.Nonempty else univ} = {N | ∀ x ∈ S, (N x).Nonempty} := by
    ext N
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hsum (x : Port) : ∑ A ∈ (if x ∈ S then univ.filter Finset.Nonempty else univ),
      hitWeight k t A = if x ∈ S then t else 1 := by
    split_ifs
    · exact sum_hitWeight_nonempty hk h₁
    · exact sum_hitWeight k t
  rw [← hset, h, prod_congr rfl fun x _ => hsum x, prod_ite_mem, univ_inter, prod_const]

/-- **Resampling of one port**: the names of the port `y` may be replaced by an independent set. -/
private theorem sum_prod_hitWeight_mul (y : Port) (f : (Port → Finset (Fin k)) → ℝ) :
    ∑ N, (∏ x, hitWeight k t (N x)) * f N = ∑ N : Port → Finset (Fin k),
      (∏ x, hitWeight k t (N x)) * ∑ B, hitWeight k t B * f (Function.update N y B) := by
  -- the map `(N, B) ↦ (update N y B, N y)` is an involution that preserves the weights
  have hw (N : Port → Finset (Fin k)) (B : Finset (Fin k)) :
      (∏ x, hitWeight k t (N x)) * hitWeight k t B =
        (∏ x, hitWeight k t (Function.update N y B x)) * hitWeight k t (N y) := by
    rw [← mul_prod_erase univ _ (mem_univ y), ← mul_prod_erase univ _ (mem_univ y),
      Function.update_self, prod_congr rfl fun x hx => by
        rw [← Function.update_of_ne (ne_of_mem_erase hx) B N]]
    ring
  let σ : Function.Involutive fun p : (Port → Finset (Fin k)) × Finset (Fin k) =>
    (Function.update p.1 y p.2, p.1 y) := fun p => by simp
  calc ∑ N, (∏ x, hitWeight k t (N x)) * f N
      = ∑ p : (Port → Finset (Fin k)) × Finset (Fin k),
          (∏ x, hitWeight k t (p.1 x)) * hitWeight k t p.2 * f p.1 := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun N _ => by simp only [← sum_mul, ← mul_sum, sum_hitWeight, mul_one]
    _ = ∑ p : (Port → Finset (Fin k)) × Finset (Fin k),
          (∏ x, hitWeight k t (p.1 x)) * hitWeight k t p.2 * f (Function.update p.1 y p.2) := by
        rw [← Equiv.sum_comp σ.toPerm]
        exact sum_congr rfl fun p _ => congrArg (· * _) (hw p.1 p.2).symm
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- **One further active port.** Let `y ∉ A`, and let `E` be a set of families that ignores the
names of `y`, if exactly the ports of `A` are active otherwise. Then the probabilities of `E` on the
patterns `insert y A` and `A` are as `t` to `1 - t`. -/
theorem hitProb_insert (hk : 0 < k) (h₁ : t ≤ 1) {A : Finset Port} {y : Port} (hy : y ∉ A)
    {E : Set (Port → Finset (Fin k))}
    (hE : ∀ N, (∀ x, (N x).Nonempty ↔ x ∈ A) → ∀ B : Finset (Fin k), B.Nonempty →
      (Function.update N y B ∈ E ↔ N ∈ E)) :
    t * hitProb k t {N | (∀ x, (N x).Nonempty ↔ x ∈ A) ∧ N ∈ E} =
      (1 - t) * hitProb k t {N | (∀ x, (N x).Nonempty ↔ x ∈ insert y A) ∧ N ∈ E} := by
  classical
  -- the pattern after `y` has been emptied
  let G (N : Port → Finset (Fin k)) : Prop :=
    (∀ x, (Function.update N y ∅ x).Nonempty ↔ x ∈ A) ∧ Function.update N y ∅ ∈ E
  have hpat (N : Port → Finset (Fin k)) (B : Finset (Fin k)) (A' : Finset Port)
      (hA' : ∀ x ≠ y, x ∈ A' ↔ x ∈ A) : (∀ x, (Function.update N y B x).Nonempty ↔ x ∈ A') ↔
        (B.Nonempty ↔ y ∈ A') ∧ ∀ x, (Function.update N y ∅ x).Nonempty ↔ x ∈ A := by
    refine ⟨fun h => ⟨by simpa using h y, fun x => ?_⟩, fun h x => ?_⟩ <;>
      rcases eq_or_ne x y with rfl | hx
    · simp [hy]
    · simpa [hx, hA' x hx] using h x
    · simpa using h.1
    · simpa [hx, hA' x hx] using h.2 x
  have h₂ (N : Port → Finset (Fin k)) (B : Finset (Fin k)) :
      (∀ x, (Function.update N y B x).Nonempty ↔ x ∈ A) ∧ Function.update N y B ∈ E ↔
        B = ∅ ∧ G N := by
    rw [hpat N B A fun _ _ => Iff.rfl, iff_false_right hy, not_nonempty_iff_eq_empty, and_assoc]
    exact and_congr_right fun hB => by rw [hB]
  have h₃ (N : Port → Finset (Fin k)) (B : Finset (Fin k)) :
      (∀ x, (Function.update N y B x).Nonempty ↔ x ∈ insert y A) ∧ Function.update N y B ∈ E ↔
        B.Nonempty ∧ G N := by
    rw [hpat N B _ fun x hx => by simp [hx], iff_true_right (mem_insert_self y A), and_assoc]
    refine and_congr_right fun hB => and_congr_right fun h => ?_
    rw [← hE _ h B hB, Function.update_idem]
  have key (E : Set (Port → Finset (Fin k))) : hitProb k t E =
      ∑ N : Port → Finset (Fin k), (∏ x, hitWeight k t (N x)) *
        ∑ B, hitWeight k t B * if Function.update N y B ∈ E then 1 else 0 := by
    rw [← sum_prod_hitWeight_mul y fun N => if N ∈ E then 1 else 0]
    simp [hitProb, Set.indicator_apply]
  have h₄ (c : ℝ) : ∑ B : Finset (Fin k), hitWeight k t B * (if B = ∅ then c else 0) =
      (1 - t) * c := by simp [hitWeight_empty hk h₁]
  have h₅ (c : ℝ) : ∑ B : Finset (Fin k), hitWeight k t B * (if B.Nonempty then c else 0) =
      t * c := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, sum_hitWeight_nonempty hk h₁]
  simp only [key, Set.mem_ofPred_eq, h₂, h₃, ite_and, h₄, h₅, mul_sum]
  exact sum_congr rfl fun N _ => by ring

/-! ### First order -/

/-- **The probability of a family** with `M ≤ 156` names in total. -/
theorem prod_hitWeight (hk : 0 < k) (h₁ : t < 1) {N : Port → Finset (Fin k)} {M : ℕ}
    (hN : ∑ x, #(N x) = M) (hM : M ≤ 156) :
    ∏ x, hitWeight k t (N x) = (1 - t) ^ (156 - M) * nameWeight k t ^ M := by
  have h : (∏ x, hitWeight k t (N x)) * (1 - t) ^ M = nameWeight k t ^ M * (1 - t) ^ 156 := by
    rw [← hN, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      prod_congr rfl fun x _ => hitWeight_mul_pow hk h₁.le (N x), prod_mul_distrib, prod_const,
      card_univ, card_port]
  refine mul_right_cancel₀ (pow_ne_zero M (sub_pos.2 h₁).ne') (h.trans ?_)
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hM, mul_comm]

/-- **Probabilities to first order.** Let all families of `E` have at least `M` names in total. Then
the probability of `E` is `(t / k) ^ M` times the number of the families of `E` with exactly `M`
names, up to `O(t ^ (M + 1))`. -/
theorem abs_hitProb_sub_le (hk : 0 < k) (h₀ : 0 < t) (h₁ : t < 1) {E : Set (Port → Finset (Fin k))}
    {M : ℕ} (hM : M ≤ 156) (hE : ∀ N ∈ E, M ≤ ∑ x, #(N x)) {c : ℕ}
    (hc : Nat.card {N // N ∈ E ∧ ∑ x, #(N x) = M} = c) :
    |hitProb k t E - c * (t * (k : ℝ)⁻¹) ^ M| ≤ 156 * 2 ^ (156 * k) * t * t ^ M := by
  classical
  have hv : (t * (k : ℝ)⁻¹) ^ M ≤ t ^ M := by
    gcongr
    exact mul_le_of_le_one_right h₀.le (Nat.cast_inv_le_one k)
  -- one family
  have key (N : Port → Finset (Fin k)) :
      |E.indicator (fun N => ∏ x, hitWeight k t (N x)) N -
        if N ∈ E ∧ ∑ x, #(N x) = M then (t * (k : ℝ)⁻¹) ^ M else 0| ≤ 156 * t * t ^ M := by
    by_cases hN : N ∈ E
    · rcases (hE N hN).eq_or_lt with h | h
      · rw [Set.indicator_of_mem hN, ite_eq_left ⟨hN, h.symm⟩, prod_hitWeight hk h₁ h.symm hM]
        refine (abs_pow_mul_nameWeight_pow_sub_le hk h₀.le h₁.le (n := 156) (by omega)).trans ?_
        rw [Nat.cast_ofNat]
        gcongr
      · rw [Set.indicator_of_mem hN, ite_eq_right fun h' => h.ne' h'.2, sub_zero,
          abs_of_nonneg (prod_nonneg fun x _ => hitWeight_nonneg h₀.le h₁.le _)]
        calc ∏ x, hitWeight k t (N x) ≤ ∏ x, t ^ #(N x) :=
              prod_le_prod₀ (fun x _ => hitWeight_nonneg h₀.le h₁.le _)
                fun x _ => hitWeight_le hk h₀.le h₁.le _
          _ = t ^ ∑ x, #(N x) := prod_pow_eq_pow_sum _ _ _
          _ ≤ t ^ (M + 1) := pow_le_pow_of_le_one h₀.le h₁.le h
          _ = 1 * t * t ^ M := by ring
          _ ≤ 156 * t * t ^ M := by
              gcongr
              norm_num
    · rw [Set.indicator_of_notMem hN, ite_eq_right fun h => hN h.1, sub_zero, abs_zero]
      positivity
  rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype, hitProb, ← nsmul_eq_mul, ← sum_const,
    sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun N _ => key N).trans_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, card_port,
    ← pow_mul, nsmul_eq_mul, mul_comm k]
  push_cast
  ring

/-! ### The network law -/

/-- The law of the site network with `k` names at the guard probability `t`. -/
noncomputable def networkLaw (k : ℕ) (t : ℝ) : Setoid RegTerminal → ℝ :=
  siteLaw (netGraph k) fun _ => siteProb k t

/-- The network law is the law of a site percolation. -/
theorem networkLaw_mem_siteLaws (k : ℕ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    networkLaw k t ∈ siteLaws RegTerminal :=
  siteLaw_mem_siteLaws _ fun _ => ⟨siteProb_nonneg h₀ h₁, siteProb_le_one h₁⟩

/-- The configurations of the sites as families of sets of open names. -/
private def familyEquiv : (Port × Fin k → Bool) ≃ (Port → Finset (Fin k)) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => openSetEquiv (Fin k))

private theorem mem_familyEquiv {ω : Port × Fin k → Bool} {x : Port} {a : Fin k} :
    a ∈ familyEquiv ω x ↔ ω (x, a) = true := by
  change a ∈ univ.filter (fun a => ω (x, a) = true) ↔ _
  rw [mem_filter, and_iff_right (mem_univ a)]

/-- An event of the partition under the network law is an event of the independent sets of open
names. -/
theorem lawProb_networkLaw (k : ℕ) (t : ℝ) (E : Set (Setoid RegTerminal)) :
    lawProb (networkLaw k t) E = hitProb k t {N | hitPartition N ∈ E} := by
  have hpart (ω : Port × Fin k → Bool) : hitPartition (familyEquiv ω) =
      (siteConn (netGraph k) (Sum.elim (fun _ => true) ω)).comap Sum.inl := by
    simp only [hitPartition, mem_familyEquiv, Prod.mk.eta, Bool.decide_eq_true]
  have hweight (ω : Port × Fin k → Bool) : ∏ x, hitWeight k t (familyEquiv ω x) =
      bernWeight (fun _ => siteProb k t) ω := by
    have h (x : Port) := bernWeight_eq_prod_filter (fun _ => siteProb k t) fun a => ω (x, a)
    simp only [prod_const, card_compl, Fintype.card_fin] at h
    exact ((Fintype.prod_prod_type fun u : Port × Fin k => if ω u then siteProb k t else
      1 - siteProb k t).trans (prod_congr rfl fun x _ => h x)).symm
  rw [networkLaw, lawProb_siteLaw, bernProb, bernExp, hitProb]
  refine Fintype.sum_equiv familyEquiv _ _ fun ω => ?_
  classical
  simp [Set.indicator_apply, hpart, hweight]

end SiteRegister

end Percolation
