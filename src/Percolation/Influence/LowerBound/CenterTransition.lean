/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.Center
public meta import Lean
meta import Percolation.Influence.LowerBound.Center

/-!
# Prefix certificates for partition elimination

A transition replaces one row of exact integer weights by the next. The proof builder splits
expansion, length counting and sorted merging into bounded chunks so every equality check stays
shallow for the kernel and all independent replay checkers.

See `GUIDE.md` §6.
-/

@[expose] public section

open MaskPartition

namespace Percolation.Influence.LowerBound.Certificate

/-- Sorted pairs of a packed partition and its multiplicity. -/
abbrev Row := List (ℕ × ℕ)

/-- Output head and unconsumed tails of two nonempty sorted rows. -/
def mergeHead (x y : ℕ × ℕ) (xs ys : Row) : (ℕ × ℕ) × Row × Row :=
  if x.1 == y.1 then ((x.1, x.2 + y.2), xs, ys)
  else if x.1 < y.1 then (x, xs, y :: ys)
  else (y, x :: xs, ys)

/-- Consume both heads at once when their codes agree. -/
theorem mergeAux_cons_cons (f : ℕ) (x y : ℕ × ℕ) (xs ys : Row) :
    mergeAux (f + 1) (x :: xs) (y :: ys) =
      (mergeHead x y xs ys).1 ::
        mergeAux f (mergeHead x y xs ys).2.1 (mergeHead x y xs ys).2.2 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rw [mergeAux]
  unfold mergeHead
  dsimp only
  split_ifs <;> rfl

/-- One transition at a fixed conditioning. -/
def advance (j v : ℕ) (st : Row) (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Row :=
  let (c, a, b, d, k) := x
  if c == j then runStepFixed a b d k v st else runStepAll a b d k st

/-- The distribution after the first `n` entries of the schedule. -/
def certPrefix (j v n : ℕ) : Row :=
  (dpSchedule.take n).foldl (advance j v) [(0, 1)]

/-- Append one entry to a certified prefix. -/
theorem certPrefix_step (j v n : ℕ) {s : Row} (hs : certPrefix j v n = s)
    {e : ℕ × ℕ × ℕ × ℕ × ℕ} (he : dpSchedule[n]? = some e) :
    certPrefix j v (n + 1) = advance j v s e := by
  rw [certPrefix, List.take_add_one, he, List.foldl_append]
  rw [← hs, certPrefix]
  rfl

/-- A prefix of length ten is the entire schedule. -/
theorem certPrefix_all (j v : ℕ) : runCond j v = certPrefix j v 10 := by
  rw [certPrefix, List.take_of_length_le (by decide : dpSchedule.length ≤ 10)]
  rfl

/-- The empty schedule starts with a single discrete partition of weight one. -/
theorem certPrefix_zero (j v : ℕ) : certPrefix j v 0 = [(0, 1)] := by
  simp [certPrefix]

/-- Expand a row before merging keys that encode equal partitions. -/
def expanded (a b c k : ℕ) (l : Row) : List Row :=
  l.map fun (x, v) => expandAll a b c k x v

/-- Expand a row for a conditioned copy before merging keys that encode equal partitions. -/
def fixedExpanded (a b c k v : ℕ) (l : Row) : List Row :=
  l.map fun (x, w) => [(restrictCode k (joinState a b c v (unpack x)), w)]

/-- Run at most `s` comparisons of `mergeAux`, returning the emitted prefix and residual state. -/
def mergeChunk : ℕ → ℕ → Row → Row → Row × ℕ × Row × Row
  | 0, f, xs, ys => ([], f, xs, ys)
  | _ + 1, 0, xs, ys => ([], 0, xs, ys)
  | _ + 1, _ + 1, [], ys => (ys, 0, [], [])
  | _ + 1, _ + 1, xs, [] => (xs, 0, [], [])
  | s + 1, f + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    if k1 == k2 then
      let c := mergeChunk s f xs ys
      ((k1, v1 + v2) :: c.1, c.2)
    else if k1 < k2 then
      let c := mergeChunk s f xs ((k2, v2) :: ys)
      ((k1, v1) :: c.1, c.2)
    else
      let c := mergeChunk s f ((k1, v1) :: xs) ys
      ((k2, v2) :: c.1, c.2)

/-- Split `mergeAux` into a bounded prefix computed by `mergeChunk` and the remaining tail. -/
theorem mergeAux_eq_of_mergeChunk {s f f' : ℕ} {xs ys out rx ry rest res : Row}
    (hc : mergeChunk s f xs ys = (out, f', rx, ry))
    (hr : mergeAux f' rx ry = rest) (hres : out ++ rest = res) :
    mergeAux f xs ys = res := by
  have key : ∀ s f xs ys,
      mergeAux f xs ys =
        (mergeChunk s f xs ys).1 ++
          mergeAux (mergeChunk s f xs ys).2.1
            (mergeChunk s f xs ys).2.2.1 (mergeChunk s f xs ys).2.2.2 := by
    intro s; induction s with
    | zero => intro f xs ys; rfl
    | succ s ih =>
      intro f xs ys; cases f with
      | zero => rfl
      | succ f =>
        cases xs with
        | nil => simp [mergeChunk, mergeAux]
        | cons x xs =>
          cases ys with
          | nil => rcases x with ⟨k1, v1⟩; simp [mergeChunk, mergeAux]
          | cons y ys =>
            rcases x with ⟨k1, v1⟩; rcases y with ⟨k2, v2⟩
            simp only [mergeAux, mergeChunk]
            split_ifs
            · rw [ih f xs ys]; rfl
            · rw [ih f xs ((k2, v2) :: ys)]; rfl
            · rw [ih f ((k1, v1) :: xs) ys]; rfl
  rw [key s f xs ys, hc, hr, hres]

/-- Combine two verified chunks of `expanded`. -/
theorem expanded_append_eq (a b c k : ℕ) {l l₁ l₂ : Row} {v₁ v₂ res : List Row}
    (hl : l = l₁ ++ l₂) (h₁ : expanded a b c k l₁ = v₁) (h₂ : expanded a b c k l₂ = v₂)
    (hres : v₁ ++ v₂ = res) :
    expanded a b c k l = res := by
  unfold expanded at h₁ h₂ ⊢
  rw [hl, List.map_append, h₁, h₂, hres]

/-- Combine two verified chunks of `fixedExpanded`. -/
theorem fixedExpanded_append_eq (a b c k v : ℕ) {l l₁ l₂ : Row} {v₁ v₂ res : List Row}
    (hl : l = l₁ ++ l₂) (h₁ : fixedExpanded a b c k v l₁ = v₁)
    (h₂ : fixedExpanded a b c k v l₂ = v₂) (hres : v₁ ++ v₂ = res) :
    fixedExpanded a b c k v l = res := by
  unfold fixedExpanded at h₁ h₂ ⊢
  rw [hl, List.map_append, h₁, h₂, hres]

/-- Combine two verified list lengths across concatenation. -/
theorem length_append_eq {α : Type} {l l₁ l₂ : List α} {n₁ n₂ n : ℕ}
    (hl : l = l₁ ++ l₂) (h₁ : l₁.length = n₁) (h₂ : l₂.length = n₂) (hn : n₁ + n₂ = n) :
    l.length = n := by
  rw [hl, List.length_append, h₁, h₂, hn]

/-- Evaluate one pair step of `mergePairs` from verified subresults. -/
theorem mergePairs_cons_cons_eq {n₁ n₂ f : ℕ} {x y : Row} {rest : List Row}
    {m : Row} {ms : List Row}
    (hx : x.length = n₁) (hy : y.length = n₂) (hf : n₁ + n₂ = f)
    (hm : mergeAux f x y = m) (hms : mergePairs rest = ms) :
    mergePairs (x :: y :: rest) = m :: ms := by
  simp only [mergePairs, hx, hy, hf, hm, hms]

/-- Evaluate one round of `mergeAll` from a verified `mergePairs` step. -/
theorem mergeAll_cons_cons_eq {f : ℕ} {x₁ x₂ : Row} {rest ys : List Row} {res : Row}
    (hp : mergePairs (x₁ :: x₂ :: rest) = ys) (hm : mergeAll f ys = res) :
    mergeAll (f + 1) (x₁ :: x₂ :: rest) = res := by
  change mergeAll f (mergePairs (x₁ :: x₂ :: rest)) = res
  rw [hp, hm]

/-- Evaluate an unconditioned transition from verified expansion, length and merge steps. -/
theorem advance_ne_eq {j v i a b c k n : ℕ} {r res : Row} {ls : List Row}
    (hne : (i == j) = false) (hexp : expanded a b c k r = ls)
    (hn : ls.length = n) (hm : mergeAll n ls = res) :
    advance j v r (i, a, b, c, k) = res := by
  simp only [advance, hne, Bool.false_eq_true, ↓reduceIte]
  change mergeAll (expanded a b c k r).length (expanded a b c k r) = res
  rw [hexp, hn, hm]

/-- Evaluate a conditioned transition from verified expansion, length and merge steps. -/
theorem advance_eq_eq {j v i a b c k n : ℕ} {r res : Row} {ls : List Row}
    (heq : (i == j) = true) (hexp : fixedExpanded a b c k v r = ls)
    (hn : ls.length = n) (hm : mergeAll n ls = res) :
    advance j v r (i, a, b, c, k) = res := by
  simp only [advance, heq, ↓reduceIte]
  change mergeAll (fixedExpanded a b c k v r).length (fixedExpanded a b c k v r) = res
  rw [hexp, hn, hm]

/-- Advance a certified prefix by one entry of `dpSchedule`. -/
theorem certPrefix_step_eq (j v n : ℕ) {s res : Row} {e : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hs : certPrefix j v n = s) (he : dpSchedule[n]? = some e)
    (hadv : advance j v s e = res) :
    certPrefix j v (n + 1) = res := by
  rw [certPrefix_step j v n hs he, hadv]

public meta section

open Lean Meta Elab Tactic

/-- Meta mirror of `mergeChunk` for constructing bounded-depth equality proofs. -/
def mergeChunkMeta : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) →
    List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, f, xs, ys => ([], f, xs, ys)
  | _ + 1, 0, xs, ys => ([], 0, xs, ys)
  | _ + 1, _ + 1, [], ys => (ys, 0, [], [])
  | _ + 1, _ + 1, xs, [] => (xs, 0, [], [])
  | s + 1, f + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    if k1 == k2 then
      let c := mergeChunkMeta s f xs ys
      ((k1, v1 + v2) :: c.1, c.2)
    else if k1 < k2 then
      let c := mergeChunkMeta s f xs ((k2, v2) :: ys)
      ((k1, v1) :: c.1, c.2)
    else
      let c := mergeChunkMeta s f ((k1, v1) :: xs) ys
      ((k2, v2) :: c.1, c.2)

/-- Meta mirror of `expanded`. -/
def expandedMeta (a b c k : ℕ) (l : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  l.map fun (x, v) => expandAll a b c k x v

/-- Meta mirror of `fixedExpanded`. -/
def fixedExpandedMeta (a b c k v : ℕ) (l : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  l.map fun (x, w) => [(restrictCode k (joinState a b c v (unpack x)), w)]

/-- Meta mirror of `advance`. -/
def advanceMeta (j v : ℕ) (st : List (ℕ × ℕ)) (e : ℕ × ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  let (c, a, b, d, k) := e
  let ls := if c == j then fixedExpandedMeta a b d k v st else expandedMeta a b d k st
  mergeAll ls.length ls

/-- Meta mirror of `certPrefix`. -/
def certPrefixMeta (j v n : ℕ) : List (ℕ × ℕ) :=
  (dpSchedule.take n).foldl (advanceMeta j v) [(0, 1)]

/-- Build a shallow proof of `l.length = n` using binary splitting. -/
partial def proveLength {α : Type} [ToExpr α] (tyE : Expr) (l : List α) :
    MetaM (ℕ × Expr) := do
  let n := l.length
  if n ≤ 40 then
    return (n, ← mkEqRefl (toExpr n))
  else
    let m := n / 2
    let l₁ := l.take m
    let l₂ := l.drop m
    let hl ← mkEqRefl (toExpr l)
    let (n₁, h₁) ← proveLength tyE l₁
    let (n₂, h₂) ← proveLength tyE l₂
    let hn ← mkEqRefl (toExpr n)
    let pf ← mkAppOptM ``length_append_eq
      #[tyE, toExpr l, toExpr l₁, toExpr l₂, toExpr n₁, toExpr n₂, toExpr n, hl, h₁, h₂, hn]
    return (n, pf)

/-- Build a shallow proof of `mergeAux f xs ys = res` in chunks of at most 25 steps. -/
partial def proveMergeAux (f : ℕ) (xs ys : List (ℕ × ℕ)) : MetaM (List (ℕ × ℕ) × Expr) := do
  let res := mergeAux f xs ys
  if f ≤ 30 then
    return (res, ← mkEqRefl (toExpr res))
  else
    let s : ℕ := 25
    let (out, f', rx, ry) := mergeChunkMeta s f xs ys
    let hc ← mkEqRefl (toExpr (out, f', rx, ry))
    let (rest, hr) ← proveMergeAux f' rx ry
    let hres ← mkEqRefl (toExpr res)
    let pf ← mkAppOptM ``mergeAux_eq_of_mergeChunk
      #[toExpr s, toExpr f, toExpr f', toExpr xs, toExpr ys,
        toExpr out, toExpr rx, toExpr ry, toExpr rest, toExpr res, hc, hr, hres]
    return (res, pf)

/-- Build a shallow proof of `mergePairs xs = res`. -/
partial def proveMergePairs (xs : List (List (ℕ × ℕ))) :
    MetaM (List (List (ℕ × ℕ)) × Expr) := do
  let res := mergePairs xs
  match xs with
  | [] | [_] => return (res, ← mkEqRefl (toExpr res))
  | x :: y :: rest =>
    if xs.length ≤ 24 && xs.all (fun r => r.length ≤ 10) then
      return (res, ← mkEqRefl (toExpr res))
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkConst ``Nat) (mkConst ``Nat)
    let (n₁, hx) ← proveLength pairTy x
    let (n₂, hy) ← proveLength pairTy y
    let f := n₁ + n₂
    let hf ← mkEqRefl (toExpr f)
    let (m, hm) ← proveMergeAux f x y
    let (ms, hms) ← proveMergePairs rest
    let pf ← mkAppOptM ``mergePairs_cons_cons_eq
      #[toExpr n₁, toExpr n₂, toExpr f, toExpr x, toExpr y, toExpr rest,
        toExpr m, toExpr ms, hx, hy, hf, hm, hms]
    return (res, pf)

/-- Build a shallow proof of `mergeAll f xs = res`. -/
partial def proveMergeAll (f : ℕ) (xs : List (List (ℕ × ℕ))) :
    MetaM (List (ℕ × ℕ) × Expr) := do
  let res := mergeAll f xs
  match f, xs with
  | 0, _ | _, [] | _, [_] => return (res, ← mkEqRefl (toExpr res))
  | f' + 1, x₁ :: x₂ :: rest =>
    let (ys, hp) ← proveMergePairs (x₁ :: x₂ :: rest)
    let (res', hm) ← proveMergeAll f' ys
    let pf ← mkAppOptM ``mergeAll_cons_cons_eq
      #[toExpr f', toExpr x₁, toExpr x₂, toExpr rest, toExpr ys, toExpr res', hp, hm]
    return (res', pf)

/-- Build a shallow proof of `expanded a b c k r = res` by binary splitting. -/
partial def proveExpanded (a b c k : ℕ) (r : List (ℕ × ℕ)) :
    MetaM (List (List (ℕ × ℕ)) × Expr) := do
  let res := expandedMeta a b c k r
  if r.length ≤ 35 then
    return (res, ← mkEqRefl (toExpr res))
  else
    let m := r.length / 2
    let l₁ := r.take m
    let l₂ := r.drop m
    let hl ← mkEqRefl (toExpr r)
    let (v₁, h₁) ← proveExpanded a b c k l₁
    let (v₂, h₂) ← proveExpanded a b c k l₂
    let hres ← mkEqRefl (toExpr res)
    let pf ← mkAppOptM ``expanded_append_eq
      #[toExpr a, toExpr b, toExpr c, toExpr k, toExpr r, toExpr l₁, toExpr l₂,
        toExpr v₁, toExpr v₂, toExpr res, hl, h₁, h₂, hres]
    return (res, pf)

/-- Build a shallow proof of `fixedExpanded a b c k v r = res` by binary splitting. -/
partial def proveFixedExpanded (a b c k v : ℕ) (r : List (ℕ × ℕ)) :
    MetaM (List (List (ℕ × ℕ)) × Expr) := do
  let res := fixedExpandedMeta a b c k v r
  if r.length ≤ 35 then
    return (res, ← mkEqRefl (toExpr res))
  else
    let m := r.length / 2
    let l₁ := r.take m
    let l₂ := r.drop m
    let hl ← mkEqRefl (toExpr r)
    let (v₁, h₁) ← proveFixedExpanded a b c k v l₁
    let (v₂, h₂) ← proveFixedExpanded a b c k v l₂
    let hres ← mkEqRefl (toExpr res)
    let pf ← mkAppOptM ``fixedExpanded_append_eq
      #[toExpr a, toExpr b, toExpr c, toExpr k, toExpr v, toExpr r, toExpr l₁, toExpr l₂,
        toExpr v₁, toExpr v₂, toExpr res, hl, h₁, h₂, hres]
    return (res, pf)

/-- Build a shallow proof of `advance j v r e = res`. -/
def proveAdvance (j v : ℕ) (r : List (ℕ × ℕ)) (e : ℕ × ℕ × ℕ × ℕ × ℕ) :
    MetaM (List (ℕ × ℕ) × Expr) := do
  let (i, a, b, c, k) := e
  let rowTy := mkApp (mkConst ``List [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat))
  if i == j then
    let heq ← mkEqRefl (toExpr true)
    let (ls, hexp) ← proveFixedExpanded a b c k v r
    let (n, hn) ← proveLength rowTy ls
    let (res, hm) ← proveMergeAll n ls
    let pf ← mkAppOptM ``advance_eq_eq
      #[toExpr j, toExpr v, toExpr i, toExpr a, toExpr b, toExpr c, toExpr k, toExpr n,
        toExpr r, toExpr res, toExpr ls, heq, hexp, hn, hm]
    return (res, pf)
  else
    let hne ← mkEqRefl (toExpr false)
    let (ls, hexp) ← proveExpanded a b c k r
    let (n, hn) ← proveLength rowTy ls
    let (res, hm) ← proveMergeAll n ls
    let pf ← mkAppOptM ``advance_ne_eq
      #[toExpr j, toExpr v, toExpr i, toExpr a, toExpr b, toExpr c, toExpr k, toExpr n,
        toExpr r, toExpr res, toExpr ls, hne, hexp, hn, hm]
    return (res, pf)

/-- Build a shallow proof of `certPrefix j v k₂ = res` starting from `h : certPrefix j v k₁ = r`. -/
def buildCertPrefixRange (j v k₁ k₂ : ℕ) (r0 : List (ℕ × ℕ)) (h0 : Expr) :
    MetaM (List (ℕ × ℕ) × Expr) := do
  let mut cur := r0
  let mut pf := h0
  for n in [k₁:k₂] do
    let some e := dpSchedule[n]? | throwError "bad schedule index {n}"
    let he ← mkEqRefl (toExpr (some e))
    let (nxt, hadv) ← proveAdvance j v cur e
    pf ← mkAppOptM ``certPrefix_step_eq
      #[toExpr j, toExpr v, toExpr n, toExpr cur, toExpr nxt, toExpr e, pf, he, hadv]
    cur := nxt
  return (cur, pf)

/-- Prove `certPrefix j v k = target` using bounded-depth prefix steps from `0` to `k`. -/
elab "prove_certPrefix" jStx:num vStx:num kStx:num : tactic => do
  let j := jStx.getNat
  let v := vStx.getNat
  let k := kStx.getNat
  let pf0 ← mkAppM ``certPrefix_zero #[toExpr j, toExpr v]
  let (_, pf) ← buildCertPrefixRange j v 0 k [(0, 1)] pf0
  closeMainGoal `prove_certPrefix pf

/-- Advance a certified prefix `h : certPrefix j v k₁ = mid` through step `k₂`. -/
elab "prove_certPrefix_from" jStx:num vStx:num k1Stx:num k2Stx:num
    midId:ident hmidId:ident : tactic => do
  let j := jStx.getNat
  let v := vStx.getNat
  let k1 := k1Stx.getNat
  let k2 := k2Stx.getNat
  let cur := certPrefixMeta j v k1
  let midE ← Elab.Term.elabTerm midId none
  let hmidTy ← mkEq (← mkAppM ``certPrefix #[toExpr j, toExpr v, toExpr k1]) midE
  let hmid ← Elab.Term.elabTermEnsuringType hmidId (some hmidTy)
  let hmidEq ← mkEqRefl (toExpr cur)
  let h0 ← mkEqTrans hmid hmidEq
  let (_, pf) ← buildCertPrefixRange j v k1 k2 cur h0
  closeMainGoal `prove_certPrefix_from pf

/-- Prove `runCond j v = target` from a certified prefix `h : certPrefix j v k = mid`. -/
elab "prove_runCond_from" jStx:num vStx:num kStx:num midId:ident hmidId:ident : tactic => do
  let j := jStx.getNat
  let v := vStx.getNat
  let k := kStx.getNat
  let cur := certPrefixMeta j v k
  let midE ← Elab.Term.elabTerm midId none
  let hmidTy ← mkEq (← mkAppM ``certPrefix #[toExpr j, toExpr v, toExpr k]) midE
  let hmid ← Elab.Term.elabTermEnsuringType hmidId (some hmidTy)
  let hmidEq ← mkEqRefl (toExpr cur)
  let h0 ← mkEqTrans hmid hmidEq
  let (_, pf) ← buildCertPrefixRange j v k 10 cur h0
  let hall ← mkAppM ``certPrefix_all #[toExpr j, toExpr v]
  let finalPf ← mkEqTrans hall pf
  closeMainGoal `prove_runCond_from finalPf

end

end Percolation.Influence.LowerBound.Certificate
