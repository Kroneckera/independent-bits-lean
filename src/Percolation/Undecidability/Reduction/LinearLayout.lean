/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Tactic
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Reduction.Calibration
public import Percolation.Undecidability.Reduction.Layout

/-!
# Powers of the parameters read by several leaves

A linear form in the masses reads a product of probabilities as the probability of a joint event of
several leaves. For the scale `x` and for each of the parameters `s₀, …, s_{b - 1}` there is a
*squaring chain* of positions `0, …, L`: the position `p` stands for the power `2 ^ p`. It has two
leaves for `p < L` and `B` leaves for `p = L` (`ChainSizes.budget`), all of the same probability,
and one companion leaf of the complementary probability. The first `chainDigit L p e` leaves of the
positions `p` of a chain read the power with the exponent `e`, for `e < (B + 1) 2 ^ L`.

A leaf is a triple `(c, p, a)`: the chain `c` is `0` for `x` and `i + 1` for `sᵢ`, `p` is the
position, `a = 0` is the companion, and `a ≥ 1` is one of the leaves of the position. The triples
`(b + 1, 0, 0)` and `(b + 1, 0, 1)` are two further leaves, for the slack numbers `u`, `v`.

* `ChainSizes.index`: the number of a leaf; different leaves have different numbers
  (`ChainSizes.index_injOn`), less than `ChainSizes.leafCount b`.
* `ChainSizes.bits`, `ChainSizes.monoBits`: the list of all leaves with `a ≥ 1` of the chains, and
  the leaves that read the monomial `x ^ k ∏ sᵢ ^ m i`.
* `ChainSizes.prod_monoBits`: the product of the powers `z ^ 2 ^ p` over these leaves is the
  monomial.
-/

@[expose] public section

open Finset

namespace Percolation

/-- The sizes of the squaring chains: `Lx`, `Bx` for the scale and `Ls`, `Bs` for the parameters. A
chain has the positions `0, …, L`, with two leaves at the positions before the last one and `B`
leaves at the last one. -/
structure ChainSizes where
  /-- The last position of the chain of the scale. -/
  Lx : ℕ
  /-- The number of leaves at the last position of the chain of the scale. -/
  Bx : ℕ
  /-- The last position of the chain of a parameter. -/
  Ls : ℕ
  /-- The number of leaves at the last position of the chain of a parameter. -/
  Bs : ℕ

/-! ### Digits -/

/-- The number of leaves at the position `p` that read the exponent `e`: the binary digit for
`p < L`, and the rest at the last position. -/
def chainDigit (L p e : ℕ) : ℕ :=
  if p < L then e / 2 ^ p % 2 else e / 2 ^ p

/-- The digits add up to the exponent. -/
theorem sum_chainDigit (L e : ℕ) : ∑ p ∈ range (L + 1), chainDigit L p e * 2 ^ p = e := by
  have h : ∀ L, ∑ p ∈ range L, e / 2 ^ p % 2 * 2 ^ p + e / 2 ^ L * 2 ^ L = e := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, add_assoc]
      conv_rhs => rw [← ih]
      congr 1
      have h₁ : e / 2 ^ (L + 1) = e / 2 ^ L / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      have h₂ := Nat.div_add_mod (e / 2 ^ L) 2
      rw [h₁, pow_succ]
      calc _ = (2 * (e / 2 ^ L / 2) + e / 2 ^ L % 2) * 2 ^ L := by ring
        _ = _ := by rw [h₂]
  rw [sum_range_succ, chainDigit, ite_eq_right (lt_irrefl L)]
  conv_rhs => rw [← h L]
  congr 1
  exact sum_congr rfl fun p hp => by rw [chainDigit, ite_eq_left (mem_range.1 hp)]

namespace ChainSizes

variable (S : ChainSizes)

/-! ### Leaves -/

/-- The last position of the chain `c`. -/
def last (c : ℕ) : ℕ :=
  if c = 0 then S.Lx else S.Ls

/-- The number of leaves at the position `p` of the chain `c`, without the companion. -/
def budget (c p : ℕ) : ℕ :=
  if p < S.last c then 2 else if c = 0 then S.Bx else S.Bs

/-- The number of leaves of the chain of the scale. -/
def sizeX : ℕ :=
  3 * S.Lx + S.Bx + 1

/-- The number of leaves of the chain of a parameter. -/
def sizeS : ℕ :=
  3 * S.Ls + S.Bs + 1

/-- The number of all leaves, for `b` parameters. -/
def leafCount (b : ℕ) : ℕ :=
  S.sizeX + b * S.sizeS + 2

/-- The number of the leaf `(c, p, a)`. -/
def index (q : ℕ × ℕ × ℕ) : ℕ :=
  (if q.1 = 0 then 0 else S.sizeX + (q.1 - 1) * S.sizeS) + 3 * q.2.1 + q.2.2

/-- The leaves with their companions and the two slack leaves. -/
def IsLeaf (b : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  (q.1 ≤ b ∧ q.2.1 ≤ S.last q.1 ∧ q.2.2 ≤ S.budget q.1 q.2.1) ∨
    q.1 = b + 1 ∧ q.2.1 = 0 ∧ q.2.2 ≤ 1

variable {S} {b : ℕ}

/-- The place of a leaf within its chain. -/
private theorem place_lt {c p a : ℕ} (hp : p ≤ S.last c) (ha : a ≤ S.budget c p) :
    3 * p + a < if c = 0 then S.sizeX else S.sizeS := by
  unfold budget last at *
  unfold sizeX sizeS
  split_ifs at * <;> omega

/-- The numbers of the leaves are less than `leafCount b`. -/
theorem index_lt {q : ℕ × ℕ × ℕ} (hq : S.IsLeaf b q) : S.index q < S.leafCount b := by
  obtain ⟨c, p, a⟩ := q
  rcases hq with ⟨hc, hp, ha⟩ | ⟨hc, hp, ha⟩
  · have h := place_lt hp ha
    simp only [index, leafCount] at *
    split_ifs at * with h₀
    · omega
    · have h₁ : (c - 1 + 1) * S.sizeS ≤ b * S.sizeS := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h₁
      omega
  · simp only at hc hp ha
    subst hc hp
    simp only [index, leafCount, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    omega

/-- **Different leaves have different numbers.** -/
theorem index_injOn (S : ChainSizes) (b : ℕ) : Set.InjOn S.index {q | S.IsLeaf b q} := by
  -- the number of the chain can be read off
  have key {c p a c' p' a' : ℕ} (hq : S.IsLeaf b (c, p, a)) (hq' : S.IsLeaf b (c', p', a'))
      (hlt : c < c') : S.index (c, p, a) < S.index (c', p', a') := by
    have hc : c ≤ b := by
      rcases hq' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only at h <;> omega
    rcases hq with ⟨-, hp, ha⟩ | ⟨h, -⟩
    · have h := place_lt hp ha
      have hc' : c' ≠ 0 := by omega
      simp only [index, hc', ite_false] at *
      split_ifs at * with h₀
      · omega
      · have h₁ : (c - 1 + 1) * S.sizeS ≤ (c' - 1) * S.sizeS := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h₁
        omega
    · simp only at h
      omega
  rintro ⟨c, p, a⟩ hq ⟨c', p', a'⟩ hq' h
  obtain rfl : c = c' := by
    rcases lt_trichotomy c c' with hc | hc | hc
    · exact absurd h (key hq hq' hc).ne
    · exact hc
    · exact absurd h (key hq' hq hc).ne'
  have h₁ : 3 * p + a = 3 * p' + a' := by
    simp only [index] at h
    omega
  have h₂ : p = p' ∧ a = a' := by
    rcases hq with ⟨hc, hp, ha⟩ | ⟨hc, hp, ha⟩ <;>
      rcases hq' with ⟨hc', hp', ha'⟩ | ⟨hc', hp', ha'⟩ <;>
      simp only [budget] at * <;> [skip; omega; omega; omega]
    split_ifs at ha ha' <;> omega
  rw [h₂.1, h₂.2]

/-! ### Lists of leaves -/

variable (S)

/-- The leaves of the chains without the companions. -/
def bits (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (b + 1)).flatMap fun c => (List.range (S.last c + 1)).flatMap fun p =>
    (List.range (S.budget c p)).map fun a => (c, p, a + 1)

/-- The exponent of the chain `c` in the monomial `x ^ k ∏ sᵢ ^ m i`. -/
def exponent (k : ℕ) (m : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c = 0 then k else m (c - 1)

/-- The leaves that read the monomial `x ^ k ∏ sᵢ ^ m i`. -/
def monoBits (b k : ℕ) (m : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (b + 1)).flatMap fun c => (List.range (S.last c + 1)).flatMap fun p =>
    (List.range (chainDigit (S.last c) p (exponent k m c))).map fun a => (c, p, a + 1)

/-- The exponents that can be read by the chain `c`. -/
def capacity (c : ℕ) : ℕ :=
  ((if c = 0 then S.Bx else S.Bs) + 1) * 2 ^ S.last c

variable {S} {k : ℕ} {m : ℕ → ℕ}

/-- Membership in the list of leaves. -/
theorem mem_bits {q : ℕ × ℕ × ℕ} : q ∈ S.bits b ↔
    q.1 ≤ b ∧ q.2.1 ≤ S.last q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ S.budget q.1 q.2.1 := by
  obtain ⟨c, p, a⟩ := q
  simp only [bits, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, p, hp, a, ha, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hc, hp, ha, ha'⟩
    exact ⟨c, by omega, p, by omega, a - 1, by omega, rfl, rfl, by omega⟩

/-- The leaves of the list are leaves. -/
theorem isLeaf_of_mem_bits {q : ℕ × ℕ × ℕ} (hq : q ∈ S.bits b) : S.IsLeaf b q :=
  let ⟨h₁, h₂, _, h₄⟩ := mem_bits.1 hq
  .inl ⟨h₁, h₂, h₄⟩

/-- The leaves that read a monomial, for exponents below the capacity of the chains. -/
theorem monoBits_subset (h : ∀ c ≤ b, exponent k m c < S.capacity c) :
    ∀ q ∈ S.monoBits b k m, q ∈ S.bits b := by
  rintro ⟨c, p, a⟩ hq
  simp only [monoBits, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hq
  obtain ⟨c, hc, p, hp, a, ha, rfl, rfl, rfl⟩ := hq
  refine mem_bits.2 ⟨Nat.le_of_lt_succ hc, Nat.le_of_lt_succ hp, Nat.succ_pos a, ?_⟩
  have h₁ := h c (Nat.le_of_lt_succ hc)
  change a + 1 ≤ S.budget c p
  rw [chainDigit] at ha
  rw [budget]
  split_ifs at ha ⊢ with h₂
  · have := Nat.mod_lt (exponent k m c / 2 ^ p) two_pos
    omega
  all_goals
    obtain rfl : p = S.last c := by omega
    rw [capacity, mul_comm] at h₁
    have h₃ := Nat.div_lt_of_lt_mul h₁
    split_ifs at h₃
    omega

/-- A list of leaves over all chains and positions has no repetitions. -/
private theorem nodup_flatMap (N : ℕ → ℕ → ℕ) : ((List.range (b + 1)).flatMap fun c =>
    (List.range (S.last c + 1)).flatMap fun p => (List.range (N c p)).map fun a =>
      (c, p, a + 1)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => List.nodup_flatMap.2 ⟨fun p _ => ?_, ?_⟩, ?_⟩
  · refine List.nodup_range.map fun a a' h => ?_
    simp only [Prod.mk.injEq] at h
    omega
  · refine List.nodup_range.imp fun {p p'} hp => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ a' - h
    simp only [Prod.mk.injEq] at h
    exact hp h.2.1.symm
  · refine List.nodup_range.imp fun {c c'} hc => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, not_exists,
      not_and]
    rintro _ ⟨p, -, a, -, rfl⟩ p' - a' - h
    simp only [Prod.mk.injEq] at h
    exact hc h.1.symm

/-- The list of leaves has no repetitions. -/
theorem nodup_bits (S : ChainSizes) (b : ℕ) : (S.bits b).Nodup :=
  nodup_flatMap _

/-- The leaves of a monomial are different. -/
theorem nodup_monoBits (S : ChainSizes) (b k : ℕ) (m : ℕ → ℕ) : (S.monoBits b k m).Nodup :=
  nodup_flatMap _

/-- **The leaves of a monomial read the monomial**: the product of the powers `z c ^ 2 ^ p` over the
leaves `(c, p, a)` of the monomial is `z 0 ^ k ∏ z (i + 1) ^ m i`. -/
theorem prod_monoBits (S : ChainSizes) (b k : ℕ) (m : ℕ → ℕ) (z : ℕ → ℝ) :
    ((S.monoBits b k m).map fun q => z q.1 ^ 2 ^ q.2.1).prod =
      z 0 ^ k * ∏ i ∈ range b, z (i + 1) ^ m i := by
  have h (c : ℕ) : (((List.range (S.last c + 1)).flatMap fun p =>
      (List.range (chainDigit (S.last c) p (exponent k m c))).map fun a => (c, p, a + 1)).map
        fun q => z q.1 ^ 2 ^ q.2.1).prod = z c ^ exponent k m c := by
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, List.prod_map_range]
    simp only [Function.comp_def, List.map_map, List.map_const', List.prod_replicate,
      List.length_range, ← pow_mul]
    rw [prod_pow_eq_pow_sum]
    congr 1
    conv_rhs => rw [← sum_chainDigit (S.last c) (exponent k m c)]
    exact sum_congr rfl fun p _ => mul_comm _ _
  rw [monoBits, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    List.prod_map_range]
  simp only [Function.comp_def, h]
  rw [prod_range_succ', mul_comm]
  simp only [exponent, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]

/-! ### Computability -/

section Primrec

variable {α : Type*} [Primcodable α]

/-- The digits are primitive recursive. -/
@[fun_prop]
theorem primrec_chainDigit {L p e : α → ℕ} (hL : Primrec L) (hp : Primrec p) (he : Primrec e) :
    Primrec fun x => chainDigit (L x) (p x) (e x) := by
  unfold chainDigit
  exact Primrec.ite (Primrec.nat_lt.comp hp hL) (by primrec) (by primrec)

/-- The sizes of the chains as four numbers. -/
def equivProd : ChainSizes ≃ ℕ × ℕ × ℕ × ℕ where
  toFun S := (S.Lx, S.Bx, S.Ls, S.Bs)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ChainSizes :=
  Primcodable.ofEquiv _ equivProd

variable {S : α → ChainSizes}

/-- `mk` is primitive recursive. -/
@[fun_prop]
theorem primrec_mk {Lx Bx Ls Bs : α → ℕ} (h₁ : Primrec Lx) (h₂ : Primrec Bx) (h₃ : Primrec Ls)
    (h₄ : Primrec Bs) : Primrec fun x => ChainSizes.mk (Lx x) (Bx x) (Ls x) (Bs x) :=
  Primrec.of_equiv_symm.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

/-- `Lx` is primitive recursive. -/
@[fun_prop]
theorem primrec_Lx (hS : Primrec S) : Primrec fun x => (S x).Lx :=
  Primrec.fst.comp (Primrec.of_equiv.comp hS)

/-- `Bx` is primitive recursive. -/
@[fun_prop]
theorem primrec_Bx (hS : Primrec S) : Primrec fun x => (S x).Bx :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv.comp hS))

/-- `Ls` is primitive recursive. -/
@[fun_prop]
theorem primrec_Ls (hS : Primrec S) : Primrec fun x => (S x).Ls :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv.comp hS)))

/-- `Bs` is primitive recursive. -/
@[fun_prop]
theorem primrec_Bs (hS : Primrec S) : Primrec fun x => (S x).Bs :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv.comp hS)))

/-- The last position of a chain is primitive recursive. -/
@[fun_prop]
theorem primrec_last {c : α → ℕ} (hS : Primrec S) (hc : Primrec c) :
    Primrec fun x => (S x).last (c x) := by
  unfold last
  primrec

/-- The number of leaves of a position is primitive recursive. -/
@[fun_prop]
theorem primrec_budget {c p : α → ℕ} (hS : Primrec S) (hc : Primrec c) (hp : Primrec p) :
    Primrec fun x => (S x).budget (c x) (p x) := by
  unfold budget
  exact Primrec.ite (Primrec.nat_lt.comp hp (by primrec)) (by primrec) (by primrec)

/-- The number of a leaf is primitive recursive. -/
@[fun_prop]
theorem primrec_index {q : α → ℕ × ℕ × ℕ} (hS : Primrec S) (hq : Primrec q) :
    Primrec fun x => (S x).index (q x) := by
  unfold index sizeX sizeS
  primrec

/-- The list of the leaves is primitive recursive. -/
@[fun_prop]
theorem primrec_bits {b : α → ℕ} (hS : Primrec S) (hb : Primrec b) :
    Primrec fun x => (S x).bits (b x) := by
  unfold bits
  primrec

/-- The leaves of a monomial are primitive recursive in the exponents. -/
@[fun_prop]
theorem primrec_monoBits {b k : α → ℕ} {m : α → ℕ → ℕ} (hS : Primrec S) (hb : Primrec b)
    (hk : Primrec k) (hm : Primrec fun y : α × ℕ => m y.1 y.2) :
    Primrec fun x => (S x).monoBits (b x) (k x) (m x) := by
  unfold monoBits exponent
  primrec

end Primrec

end ChainSizes

end Percolation
