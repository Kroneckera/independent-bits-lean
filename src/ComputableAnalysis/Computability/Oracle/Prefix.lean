/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Partrec
public import ComputableAnalysis.Computability.Partrec

/-!
# Prefix machines: type-2 computation with finite use

A type-2 functional reads an infinite input sequence `φ : ℕ → σ` (for instance a Cauchy name of
a real number) and, when it halts, has read only a finite prefix of it. We model such a functional
by a *prefix machine* `M : α → List σ → Option β`: on the discrete input `a` and the prefix
`seqPrefix φ n = [φ 0, …, φ (n - 1)]` it either answers `some b` or asks for more. The run of `M`
against `φ` (`evalPrefix`) is the answer on the shortest answering prefix, found by
`Nat.rfindOpt`; it is undefined when no prefix gets an answer.

The machine is uniform: one `M`, required to be `Computable₂`, serves every input sequence. This
is type-2 computability in the finite-use form; it needs no oracle syntax. Mathlib's
`RecursiveIn` is not a substitute, because `∀ φ, RecursiveIn {φ} (F φ)` lets the program depend
on `φ`.

## Main definitions

* `seqPrefix φ n`: the prefix of length `n` of the sequence `φ`.
* `evalPrefix M φ a`: the run of the prefix machine `M` on `a` against the sequence `φ`.

## Main statements

* `mem_evalPrefix_iff`, `evalPrefix_dom_iff`: the run answers `b` iff `M` answers `b` on some
  prefix and on no shorter one; it halts iff `M` answers on some prefix.
* `Primrec.seqPrefix`, `Computable.seqPrefix`: prefixes of computable families of sequences.
* `Partrec.evalPrefix`: **a computable prefix machine run against a computable family of
  sequences is partial computable.**

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (type-2 machines and the finiteness
  property of their computations).
* V. Brattka, P. Hertling, K. Weihrauch, *A tutorial on computable analysis*, in *New
  Computational Paradigms*, Springer, 2008, pp. 425–491.
-/

@[expose] public section

variable {α σ β : Type*}

/-- The prefix of length `n` of the sequence `φ`: the list `[φ 0, …, φ (n - 1)]`. -/
def seqPrefix (φ : ℕ → σ) (n : ℕ) : List σ :=
  (List.range n).map φ

/-- The run of the prefix machine `M` on the input `a` against the sequence `φ`: the answer of
`M` on the shortest prefix of `φ` on which it answers, and undefined if it answers on none. -/
def evalPrefix (M : α → List σ → Option β) (φ : ℕ → σ) (a : α) : Part β :=
  Nat.rfindOpt fun n => M a (seqPrefix φ n)

section Prefix

variable {γ : Type*}

/-- The prefix of length `n` has length `n`. -/
@[simp]
theorem length_seqPrefix (φ : ℕ → σ) (n : ℕ) : (seqPrefix φ n).length = n := by
  simp [seqPrefix]

/-- The prefix of length `0` is empty. -/
@[simp]
theorem seqPrefix_zero (φ : ℕ → σ) : seqPrefix φ 0 = [] :=
  rfl

/-- The prefix of length `n + 1` appends `φ n` to the prefix of length `n`. -/
theorem seqPrefix_succ (φ : ℕ → σ) (n : ℕ) : seqPrefix φ (n + 1) = seqPrefix φ n ++ [φ n] := by
  simp [seqPrefix, List.range_succ]

/-- The `i`-th entry of a prefix of `φ` is `φ i`. -/
@[simp]
theorem getElem_seqPrefix (φ : ℕ → σ) (n i : ℕ) (h : i < (seqPrefix φ n).length) :
    (seqPrefix φ n)[i] = φ i := by
  simp [seqPrefix]

/-- Shorter prefixes are prefixes of longer ones. -/
theorem seqPrefix_prefix (φ : ℕ → σ) {m n : ℕ} (h : m ≤ n) :
    seqPrefix φ m <+: seqPrefix φ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold seqPrefix
  rw [List.range_add, List.map_append]
  exact List.prefix_append _ _

/-- `b` is the run of `M` on `a` against `φ` iff `M` answers `b` on some prefix and gives no
answer on every shorter prefix. -/
theorem mem_evalPrefix_iff {M : α → List σ → Option β} {φ : ℕ → σ} {a : α} {b : β} :
    b ∈ evalPrefix M φ a ↔
      ∃ n, M a (seqPrefix φ n) = some b ∧ ∀ m < n, M a (seqPrefix φ m) = none := by
  unfold evalPrefix Nat.rfindOpt
  constructor
  · intro h
    obtain ⟨k, hk, hb⟩ := Part.mem_bind_iff.1 h
    obtain ⟨-, hmin⟩ := Nat.mem_rfind.1 hk
    refine ⟨k, Option.mem_def.1 (Part.mem_coe.1 hb), fun m hm => ?_⟩
    simpa using hmin hm
  · rintro ⟨n, hn, hmin⟩
    refine Part.mem_bind_iff.2 ⟨n, Nat.mem_rfind.2 ⟨by simp [hn], fun {m} hm => ?_⟩,
      Part.mem_coe.2 (Option.mem_def.2 hn)⟩
    simp [hmin m hm]

/-- The run of `M` on `a` against `φ` halts iff `M` answers on some prefix of `φ`. -/
theorem evalPrefix_dom_iff {M : α → List σ → Option β} {φ : ℕ → σ} {a : α} :
    (evalPrefix M φ a).Dom ↔ ∃ n, (M a (seqPrefix φ n)).isSome := by
  unfold evalPrefix
  rw [Nat.rfindOpt_dom]
  simp only [Option.mem_def, Option.isSome_iff_exists]

/-- An output of the run of `M` against `φ` is an answer of `M` on some prefix of `φ`. -/
theorem exists_of_mem_evalPrefix {M : α → List σ → Option β} {φ : ℕ → σ} {a : α} {b : β}
    (h : b ∈ evalPrefix M φ a) : ∃ n, M a (seqPrefix φ n) = some b :=
  let ⟨n, hn, _⟩ := mem_evalPrefix_iff.1 h
  ⟨n, hn⟩

variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-- The prefixes of a primitive recursive family of sequences are primitive recursive. -/
theorem Primrec.seqPrefix {φ : α → ℕ → σ} (hφ : Primrec₂ φ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => _root_.seqPrefix (φ a) (f a) :=
  (Primrec.list_map (Primrec.list_range.comp hf) hφ).of_eq fun _ => rfl

/-- The prefixes of a computable family of sequences are computable. -/
theorem Computable.seqPrefix {φ : α → ℕ → σ} (hφ : Computable₂ φ) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => _root_.seqPrefix (φ a) (f a) :=
  (Computable.list_map (Primrec.list_range.to_comp.comp hf)
    (hφ.comp Computable.fst Computable.snd)).of_eq fun _ => rfl

/-- **A prefix machine run against computable sequences is partial computable**, uniformly in a
computable family of sequences. -/
theorem Partrec.evalPrefix {M : α → List σ → Option β} (hM : Computable₂ M) {φ : γ → ℕ → σ}
    (hφ : Computable₂ φ) {f : γ → α} (hf : Computable f) :
    Partrec fun c => _root_.evalPrefix M (φ c) (f c) := by
  have hpre : Computable₂ fun (p : γ) (n : ℕ) => _root_.seqPrefix (φ p) n :=
    Computable.seqPrefix (α := γ × ℕ) (φ := fun p => φ p.1)
      (Computable₂.comp hφ (Computable.fst.comp Computable.fst) Computable.snd) Computable.snd
  have hg : Computable₂ fun (c : γ) (n : ℕ) => M (f c) (_root_.seqPrefix (φ c) n) :=
    Computable₂.comp₂ hM (Computable.to₂ (hf.comp Computable.fst)) hpre
  exact (Partrec.rfindOpt hg).of_eq fun _ => rfl

end Prefix
