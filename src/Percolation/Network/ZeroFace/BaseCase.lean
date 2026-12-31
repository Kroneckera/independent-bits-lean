/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.ZeroFace.PeelSide
public import Percolation.Tools.Combinatorics.TwoPaths

/-!
# The irreducible stage

An adjacency or multiple interior components give parallel pieces. Otherwise two
internally disjoint paths show that there are at most two incident probes.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.ZeroFace

open SerialChain

private def InternallyDisjoint {V : Type*} (u v : V) (l₁ l₂ : List V) : Prop :=
  ∀ x, x ∈ u :: l₁ → x ∈ u :: l₂ → x = u ∨ x = v

private theorem path_support {V : Type*} {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) : ∃ l, p.support = x :: l ∧ (x :: l).Nodup ∧ (x :: l).IsChain G.Adj ∧
      y ∈ (x :: l).getLast? := by
  have he : p.support = x :: p.support.tail := by
    simpa only [p.head_support] using (List.cons_head_tail p.support_ne_nil).symm
  refine ⟨_, he, he ▸ hp.support_nodup, he ▸ p.isChain_adj_support, ?_⟩
  rw [← he, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  exact rfl

private theorem ReducedNet.base_case_parallel {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (hforb : N.NoForb)
    (hbridge : ∀ x : Fin N.numV, x ≠ N.left → x ≠ N.right →
      (∃ y, Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y ∧ N.graph.Adj N.left y) ∧
      (∃ y, Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y ∧ N.graph.Adj N.right y))
    (hpar_case : N.graph.Adj N.left N.right ∨
      ∃ x y : Fin N.numV, x ≠ N.left ∧ x ≠ N.right ∧ y ≠ N.left ∧ y ≠ N.right ∧
        ¬Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y) :
    N.toStage.IsParallel := by
  classical
  let IntAdj : Fin N.numV → Fin N.numV → Prop :=
    fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧ b ≠ N.left ∧ b ≠ N.right
  have hIntSymm : Std.Symm IntAdj := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
  let IntReach : Fin N.numV → Fin N.numV → Prop := Relation.ReflTransGen IntAdj
  have hIntReach_symm : ∀ {a b}, IntReach a b → IntReach b a := fun h =>
    Relation.ReflTransGen.stdSymm.symm _ _ h
  have hIntReach_ne : ∀ {a b}, a ≠ N.left → a ≠ N.right → IntReach a b →
      b ≠ N.left ∧ b ≠ N.right := by
    intro a b haL haR h
    cases h with
    | refl => exact ⟨haL, haR⟩
    | tail _ hs => exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  let eH := Fintype.equivFin {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}
  have hcomp_col_uniq : ∀ x y : Fin N.numV, x ≠ N.left → x ≠ N.right →
      IntReach x y → ∀ i j : I, N.HasColour x i → N.HasColour y j → i = j := by
    intro x y hxL hxR hxy i j hxi hyj
    have hex_path : ∃ l : List (Fin N.numV), (N.left :: l).IsChain N.graph.Adj ∧
        N.right ∈ (N.left :: l).getLast? ∧ ∀ z ∈ N.left :: l, ¬IntReach x z := by
      rcases hpar_case with hadj | ⟨a, b, haL, haR, hbL, hbR, hab⟩
      · refine ⟨[N.right], List.isChain_cons_cons.2 ⟨hadj, .singleton _⟩, by simp,
          fun z hz hxz => ?_⟩
        have hzLR : z = N.left ∨ z = N.right := by simpa using hz
        cases hxz with
        | refl => rcases hzLR with rfl | rfl <;> contradiction
        | tail _ hstep =>
          rcases hzLR with rfl | rfl
          · exact hstep.2.2.2.1 rfl
          · exact hstep.2.2.2.2 rfl
      · have hc : ∃ c : Fin N.numV, c ≠ N.left ∧ c ≠ N.right ∧ ¬IntReach x c := by
          by_cases hxa : IntReach x a
          · exact ⟨b, hbL, hbR, fun hxb => hab ((hIntReach_symm hxa).trans hxb)⟩
          · exact ⟨a, haL, haR, hxa⟩
        obtain ⟨c, hcL, hcR, hxc⟩ := hc
        obtain ⟨⟨y₁, hcy₁, hLy₁⟩, ⟨y₂, hcy₂, hRy₂⟩⟩ := hbridge c hcL hcR
        obtain ⟨m, _, hmch, hmlast⟩ :=
          exists_nodup_isChain_of_reflTransGen ((hIntReach_symm hcy₁).trans hcy₂)
        refine ⟨y₁ :: (m ++ [N.right]), ?_, ?_, ?_⟩
        · rw [List.isChain_cons_cons]
          refine ⟨hLy₁, ?_⟩
          rw [← List.cons_append, List.isChain_append]
          refine ⟨hmch.imp fun _ _ h => h.1, .singleton _, fun u hu v hv => ?_⟩
          have hu2 : u = y₂ :=
            Option.some.inj ((Option.mem_def.1 hu).symm.trans (Option.mem_def.1 hmlast))
          have hvR : v = N.right := (by simpa using hv : N.right = v).symm
          rw [hu2, hvR]; exact hRy₂.symm
        · rw [← List.cons_append, ← List.cons_append,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        · intro z hz hxz
          rcases List.mem_cons.1 hz with rfl | hz'
          · cases hxz with
            | refl => exact hxL rfl
            | tail _ hs => exact hs.2.2.2.1 rfl
          · rw [← List.cons_append, List.mem_append, List.mem_singleton] at hz'
            rcases hz' with hz_m | rfl
            · have hy₁z : IntReach y₁ z := reflTransGen_of_mem_isChain hmch hz_m
              exact hxc (hxz.trans ((hIntReach_symm hy₁z).trans (hIntReach_symm hcy₁)))
            · cases hxz with
              | refl => exact hxR rfl
              | tail _ hs => exact hs.2.2.2.2 rfl
    obtain ⟨l, hPch, hPlast, hPavoid⟩ := hex_path
    have hrt_avoid : Relation.ReflTransGen
        (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: l ∧ b ∉ N.left :: l) x y := by
      clear hyj
      induction hxy with
      | refl => exact .refl
      | @tail c d hxc hcd ih =>
        exact ih.tail ⟨hcd.1, fun h => hPavoid c h hxc, fun h => hPavoid d h (hxc.tail hcd)⟩
    exact N.colour_unique_off_path hforb hPch hPlast
      (fun h => hPavoid x h .refl) (fun h => hPavoid y h hxy) hrt_avoid hxi hyj
  let compCol : Fin N.numV → Option I := fun x =>
    if h : ∃ y, IntReach x y ∧ ∃ i, N.HasColour y i then some h.choose_spec.2.choose else none
  have hcompCol_eq : ∀ {x y : Fin N.numV}, x ≠ N.left → x ≠ N.right → IntReach x y →
      compCol x = compCol y := by
    intro x y hxL hxR hxy
    have hex_iff : (∃ z, IntReach x z ∧ ∃ i, N.HasColour z i) ↔
        (∃ z, IntReach y z ∧ ∃ i, N.HasColour z i) :=
      ⟨fun ⟨z, hz, hi⟩ => ⟨z, (hIntReach_symm hxy).trans hz, hi⟩,
       fun ⟨z, hz, hi⟩ => ⟨z, hxy.trans hz, hi⟩⟩
    simp only [compCol]
    by_cases hx : ∃ z, IntReach x z ∧ ∃ i, N.HasColour z i
    · have hy : ∃ z, IntReach y z ∧ ∃ i, N.HasColour z i := hex_iff.1 hx
      simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
      have hx1 := hIntReach_ne hxL hxR hx.choose_spec.1
      exact hcomp_col_uniq hx.choose hy.choose hx1.1 hx1.2
        ((hIntReach_symm hx.choose_spec.1).trans (hxy.trans hy.choose_spec.1)) _ _
        hx.choose_spec.2.choose_spec hy.choose_spec.2.choose_spec
    · have hy : ¬∃ z, IntReach y z ∧ ∃ i, N.HasColour z i := mt hex_iff.2 hx
      simp [hx, hy]
  have hcompCol_has : ∀ {x : Fin N.numV} {i : I}, x ≠ N.left → x ≠ N.right →
      N.HasColour x i → compCol x = some i := by
    intro x i hxL hxR hxi
    have hx : ∃ z, IntReach x z ∧ ∃ j, N.HasColour z j := ⟨x, .refl, i, hxi⟩
    simp only [compCol, hx, ↓reduceDIte, Option.some.injEq]
    have hx1 := hIntReach_ne hxL hxR hx.choose_spec.1
    exact hcomp_col_uniq hx.choose x hx1.1 hx1.2 (hIntReach_symm hx.choose_spec.1) _ _
      hx.choose_spec.2.choose_spec hxi
  let eOwner : Fin N.numE → Option I := fun e =>
    if h : ∃ i, Sum.inr i ∈ N.net.members e then some h.choose
    else if hv : ∃ v, v ≠ N.left ∧ v ≠ N.right ∧ Sum.inl v ∈ N.net.members e then
      compCol hv.choose
    else none
  let vOwner : Fin N.toStage.numHidden → Option I := fun u => compCol (eH.symm u).val
  refine ⟨eOwner, vOwner, ?_, ?_⟩
  · intro e i hi
    have hiN : Sum.inr i ∈ N.net.members e := (N.toStage_mem_probe_iff e i).1 hi
    have hex : ∃ j, Sum.inr j ∈ N.net.members e := ⟨i, hiN⟩
    simp only [eOwner, hex, ↓reduceDIte, Option.some.injEq]
    exact N.no_probe_probe e hex.choose i hex.choose_spec hiN
  · intro e u hu
    have huN : Sum.inl (eH.symm u).val ∈ N.net.members e := (N.toStage_mem_hidden_iff e u).1 hu
    set x := (eH.symm u).val
    have hxL : x ≠ N.left := (eH.symm u).property.1
    have hxR : x ≠ N.right := (eH.symm u).property.2
    change compCol x = eOwner e
    simp only [eOwner]
    by_cases hp : ∃ i, Sum.inr i ∈ N.net.members e
    · simp only [hp, ↓reduceDIte]
      exact hcompCol_has hxL hxR ⟨e, huN, hp.choose_spec⟩
    · have hv : ∃ v, v ≠ N.left ∧ v ≠ N.right ∧ Sum.inl v ∈ N.net.members e := ⟨x, hxL, hxR, huN⟩
      simp only [hp, hv, ↓reduceDIte]
      by_cases heq : x = hv.choose
      · rw [heq]
      · exact hcompCol_eq hxL hxR (Relation.ReflTransGen.single
          ⟨⟨heq, e, huN, hv.choose_spec.2.2⟩, hxL, hxR, hv.choose_spec.1, hv.choose_spec.2.1⟩)

private theorem ReducedNet.menger_cover_two_paths {I : Type*} (N : ReducedNet I)
    (hnadj : ¬N.graph.Adj N.left N.right)
    (hsingle : ∀ x y : Fin N.numV, x ≠ N.left → x ≠ N.right → y ≠ N.left → y ≠ N.right →
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
        b ≠ N.left ∧ b ≠ N.right) x y)
    {l₁ l₂ : List (Fin N.numV)}
    (hnd₁ : (N.left :: l₁).Nodup) (hch₁ : (N.left :: l₁).IsChain N.graph.Adj)
    (hlast₁ : N.right ∈ (N.left :: l₁).getLast?)
    (hnd₂ : (N.left :: l₂).Nodup) (hch₂ : (N.left :: l₂).IsChain N.graph.Adj)
    (hlast₂ : N.right ∈ (N.left :: l₂).getLast?)
    (hdisj : InternallyDisjoint N.left N.right l₁ l₂) :
    ∃ p₀ q₀ : Fin N.numV, ∀ x : Fin N.numV, x ≠ N.left → x ≠ N.right →
      (x ∉ N.left :: l₂ ∧ Relation.ReflTransGen
        (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: l₂ ∧ b ∉ N.left :: l₂) x p₀) ∨
      (x ∉ N.left :: l₁ ∧ Relation.ReflTransGen
        (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: l₁ ∧ b ∉ N.left :: l₁) x q₀) := by
  classical
  set P := N.left :: l₁
  set Q := N.left :: l₂
  have hlen_ge3 : ∀ (l : List (Fin N.numV)), (N.left :: l).IsChain N.graph.Adj →
      N.right ∈ (N.left :: l).getLast? → 3 ≤ (N.left :: l).length := by
    intro l hc hlast
    cases l with
    | nil => exact absurd (Option.some.inj hlast) N.ne_ends
    | cons a t =>
      cases t with
      | nil =>
        have haR : a = N.right := by simpa using hlast
        exact absurd (haR ▸ (List.isChain_cons_cons.1 hc).1) hnadj
      | cons b t' => simp
  have hPlen : 3 ≤ P.length := hlen_ge3 l₁ hch₁ hlast₁
  have hQlen : 3 ≤ Q.length := hlen_ge3 l₂ hch₂ hlast₂
  let p₀ : Fin N.numV := P[1]'(by omega)
  let q₀ : Fin N.numV := Q[1]'(by omega)
  have hpath_int_props : ∀ (l : List (Fin N.numV)) (hnd : (N.left :: l).Nodup)
      (hlast : N.right ∈ (N.left :: l).getLast?) {k : ℕ} (hk : k < (N.left :: l).length),
      0 < k → k + 1 < (N.left :: l).length →
      (N.left :: l)[k] ≠ N.left ∧ (N.left :: l)[k] ≠ N.right := by
    intro l hnd hlast k hk hk0 hk1
    have hlast_eq : (N.left :: l)[(N.left :: l).length - 1]'(by omega) = N.right := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    refine ⟨fun h => Nat.ne_of_gt hk0 (congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, by omega⟩) h)), fun h => ?_⟩
    have heq : k = (N.left :: l).length - 1 :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k, hk⟩) (a₂ := ⟨(N.left :: l).length - 1, by omega⟩) (h.trans hlast_eq.symm))
    omega
  have hPlen' : 3 ≤ (N.left :: l₁).length := hPlen
  have hp₀_int : p₀ ≠ N.left ∧ p₀ ≠ N.right :=
    hpath_int_props l₁ hnd₁ hlast₁ (by omega) (by omega) (by omega)
  have hp₀_mem : p₀ ∈ P := List.getElem_mem _
  let Avoid (L : List (Fin N.numV)) : Fin N.numV → Fin N.numV → Prop :=
    fun a b => N.graph.Adj a b ∧ a ∉ L ∧ b ∉ L
  have hAvoid_symm : ∀ L, Std.Symm (Avoid L) := fun _ =>
    ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  have hpath_reach_int : ∀ (l₁' l₂' : List (Fin N.numV))
      (hnd₁' : (N.left :: l₁').Nodup) (hch₁' : (N.left :: l₁').IsChain N.graph.Adj)
      (hlast₁' : N.right ∈ (N.left :: l₁').getLast?)
      (hdisj' : InternallyDisjoint N.left N.right l₁' l₂')
      (hlen' : 3 ≤ (N.left :: l₁').length)
      (z : Fin N.numV), z ∈ N.left :: l₁' → z ≠ N.left → z ≠ N.right →
      Relation.ReflTransGen (Avoid (N.left :: l₂')) z ((N.left :: l₁')[1]'(by omega)) := by
    intro l₁' l₂' hnd₁' hch₁' hlast₁' hdisj' hlen' z hz hzL hzR
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have hk0 : 0 < k := by
      cases k with
      | zero => exact absurd rfl hzL
      | succ _ => exact Nat.succ_pos _
    have hk1 : k + 1 < (N.left :: l₁').length := by
      by_contra hge
      have hkeq : k = (N.left :: l₁').length - 1 := by omega
      have hlast_eq : (N.left :: l₁')[(N.left :: l₁').length - 1]'(by omega) = N.right := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast₁'
        exact Option.some.inj hlast₁'
      exact hzR (by simpa [hkeq] using hlast_eq)
    have hup : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < (N.left :: l₁').length),
        Relation.ReflTransGen (Avoid (N.left :: l₂'))
          ((N.left :: l₁')[1]'(by omega)) ((N.left :: l₁')[m]'(by omega)) := by
      intro m hm1
      induction m with
      | zero => omega
      | succ m ih =>
        intro hm2
        by_cases hm0 : m = 0
        · subst hm0; exact .refl
        · have hm_pos : 1 ≤ m := by omega
          have hprev := ih hm_pos (by omega)
          have hadj := List.isChain_iff_getElem.1 hch₁' m (by omega)
          have hint1 := hpath_int_props l₁' hnd₁' hlast₁' (by omega) hm_pos (by omega)
          have hint2 := hpath_int_props l₁' hnd₁' hlast₁' (by omega) (by omega) hm2
          have hn1 : (N.left :: l₁')[m]'(by omega) ∉ N.left :: l₂' := fun h =>
            (hdisj' _ (List.getElem_mem _) h).elim hint1.1 hint1.2
          have hn2 : (N.left :: l₁')[m + 1]'(by omega) ∉ N.left :: l₂' := fun h =>
            (hdisj' _ (List.getElem_mem _) h).elim hint2.1 hint2.2
          exact hprev.tail ⟨hadj, hn1, hn2⟩
    have := hAvoid_symm (N.left :: l₂')
    exact Relation.ReflTransGen.stdSymm.symm _ _ (hup k hk0 hk1)
  refine ⟨p₀, q₀, fun x hxL hxR => ?_⟩
  obtain ⟨m, _, hmch, hmlast⟩ :=
    exists_nodup_isChain_of_reflTransGen (hsingle x p₀ hxL hxR hp₀_int.1 hp₀_int.2)
  set R := x :: m
  have hIntReach_ne : ∀ {a b : Fin N.numV}, a ≠ N.left → a ≠ N.right →
      Relation.ReflTransGen (fun u v => N.graph.Adj u v ∧ u ≠ N.left ∧ u ≠ N.right ∧
        v ≠ N.left ∧ v ≠ N.right) a b → b ≠ N.left ∧ b ≠ N.right := by
    intro a b haL haR h
    cases h with
    | refl => exact ⟨haL, haR⟩
    | tail _ hs => exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  have hR_int : ∀ (j : ℕ) (hj : j < R.length), R[j] ≠ N.left ∧ R[j] ≠ N.right := fun j hj =>
    hIntReach_ne hxL hxR (reflTransGen_of_mem_isChain hmch (List.getElem_mem hj))
  have hex_hit : ∃ k : ℕ, ∃ hk : k < R.length, R[k] ∈ P ∨ R[k] ∈ Q := by
    obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem (List.mem_of_getLast? hmlast)
    exact ⟨k, hk, .inl (hkp ▸ hp₀_mem)⟩
  let k := Nat.find hex_hit
  obtain ⟨hk_lt, hhit⟩ := Nat.find_spec hex_hit
  have hmin : ∀ (j : ℕ) (hj : j < k), R[j]'(by omega) ∉ P ∧ R[j]'(by omega) ∉ Q := by
    intro j hj
    have h := Nat.find_min hex_hit hj
    push Not at h
    exact h (by omega)
  have hprefix : ∀ (L : List (Fin N.numV)), (∀ (j : ℕ) (hj : j ≤ k), R[j]'(by omega) ∉ L) →
      Relation.ReflTransGen (Avoid L) x (R[k]'hk_lt) := by
    intro L hL
    have haux : ∀ (j : ℕ) (hj : j ≤ k), Relation.ReflTransGen (Avoid L) x (R[j]'(by omega)) := by
      intro j
      induction j with
      | zero => intro _; exact .refl
      | succ j ih =>
        intro hj
        have hstep := List.isChain_iff_getElem.1 hmch j (by omega)
        exact (ih (by omega)).tail ⟨hstep.1, hL j (by omega), hL (j + 1) hj⟩
    exact haux k le_rfl
  have hzk_int := hR_int k hk_lt
  rcases hhit with hzP | hzQ
  · left
    have hz_notQ : R[k] ∉ Q := fun h => (hdisj _ hzP h).elim hzk_int.1 hzk_int.2
    have hnotQ : ∀ (j : ℕ) (hj : j ≤ k), R[j]'(by omega) ∉ Q := fun j hj => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact (hmin j hlt).2
      · exact hz_notQ
    exact ⟨hnotQ 0 (Nat.zero_le _),
      (hprefix Q hnotQ).trans (hpath_reach_int l₁ l₂ hnd₁ hch₁ hlast₁ hdisj hPlen _ hzP
        hzk_int.1 hzk_int.2)⟩
  · right
    have hz_notP : R[k] ∉ P := fun h => (hdisj _ h hzQ).elim hzk_int.1 hzk_int.2
    have hnotP : ∀ (j : ℕ) (hj : j ≤ k), R[j]'(by omega) ∉ P := fun j hj => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact (hmin j hlt).1
      · exact hz_notP
    have hdisj_symm : InternallyDisjoint N.left N.right l₂ l₁ := fun a ha hb => hdisj a hb ha
    exact ⟨hnotP 0 (Nat.zero_le _),
      (hprefix P hnotP).trans (hpath_reach_int l₂ l₁ hnd₂ hch₂ hlast₂ hdisj_symm hQlen _ hzQ
        hzk_int.1 hzk_int.2)⟩

private theorem ReducedNet.base_case_menger {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (hconn : N.graph.Connected) (hforb : N.NoForb)
    (hnoEndP : ∀ e i, Sum.inr i ∈ N.net.members e →
      Sum.inl N.left ∉ N.net.members e ∧ Sum.inl N.right ∉ N.net.members e)
    (hnocut : ¬∃ w, w ≠ N.left ∧ w ≠ N.right ∧
      ∀ p : N.graph.Walk N.left N.right, w ∈ p.support)
    (hnadj : ¬N.graph.Adj N.left N.right)
    (hsingle : ∀ x y : Fin N.numV, x ≠ N.left → x ≠ N.right → y ≠ N.left → y ≠ N.right →
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
        b ≠ N.left ∧ b ≠ N.right) x y) :
    N.toStage.IsParallel ∨ N.toStage.IsExceptional := by
  classical
  let S := N.toStage
  have hprobe_edge : ∀ e i, Sum.inr i ∈ N.net.members e →
      ∃ x : Fin N.numV, x ≠ N.left ∧ x ≠ N.right ∧ N.net.members e = {.inl x, .inr i} := by
    intro e i hi
    rcases N.edge_cases e with ⟨x, y, _, heq⟩ | ⟨x, j, heq⟩
    · rw [heq, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h <;> simp at h
    · have hij : i = j := N.no_probe_probe e i j hi
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      subst hij
      have hne := hnoEndP e i hi
      refine ⟨x, fun h => hne.1 (h ▸ heq ▸ Finset.mem_insert_self _ _),
        fun h => hne.2 (h ▸ heq ▸ Finset.mem_insert_self _ _), heq⟩
  rcases N.graph.exists_two_disjoint_paths_or_separating_vertex N.ne_ends hnadj
      (hconn.preconnected N.left N.right) with hcut | ⟨p, q, hp, hq, hdisj⟩
  · exact absurd hcut hnocut
  obtain ⟨l₁, he₁, hnd₁, hch₁, hlast₁⟩ := path_support hp
  obtain ⟨l₂, he₂, hnd₂, hch₂, hlast₂⟩ := path_support hq
  rw [he₁, he₂] at hdisj
  obtain ⟨p₀, q₀, hcover⟩ :=
    N.menger_cover_two_paths hnadj hsingle hnd₁ hch₁ hlast₁ hnd₂ hch₂ hlast₂ hdisj
  set P := N.left :: l₁
  set Q := N.left :: l₂
  let Avoid (L : List (Fin N.numV)) : Fin N.numV → Fin N.numV → Prop :=
    fun a b => N.graph.Adj a b ∧ a ∉ L ∧ b ∉ L
  have hAvoid_symm : ∀ L, Std.Symm (Avoid L) := fun _ =>
    ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  have huniq_P : ∀ x y : Fin N.numV, x ∉ Q → Relation.ReflTransGen (Avoid Q) x p₀ →
      y ∉ Q → Relation.ReflTransGen (Avoid Q) y p₀ →
      ∀ i j : I, N.HasColour x i → N.HasColour y j → i = j := by
    intro x y hxQ hxp hyQ hyp i j hxi hyj
    have := hAvoid_symm Q
    exact N.colour_unique_off_path hforb hch₂ hlast₂ hxQ hyQ
      (hxp.trans (Relation.ReflTransGen.stdSymm.symm _ _ hyp)) hxi hyj
  have huniq_Q : ∀ x y : Fin N.numV, x ∉ P → Relation.ReflTransGen (Avoid P) x q₀ →
      y ∉ P → Relation.ReflTransGen (Avoid P) y q₀ →
      ∀ i j : I, N.HasColour x i → N.HasColour y j → i = j := by
    intro x y hxP hxq hyP hyq i j hxi hyj
    have := hAvoid_symm P
    exact N.colour_unique_off_path hforb hch₁ hlast₁ hxP hyP
      (hxq.trans (Relation.ReflTransGen.stdSymm.symm _ _ hyq)) hxi hyj
  let cP : Option I :=
    if h : ∃ x, x ∉ Q ∧ Relation.ReflTransGen (Avoid Q) x p₀ ∧ ∃ i, N.HasColour x i then
      some h.choose_spec.2.2.choose else none
  let cQ : Option I :=
    if h : ∃ x, x ∉ P ∧ Relation.ReflTransGen (Avoid P) x q₀ ∧ ∃ i, N.HasColour x i then
      some h.choose_spec.2.2.choose else none
  have hprobe_in_cPQ : ∀ e k, Sum.inr (Sum.inl k) ∈ S.net.members e →
      some k = cP ∨ some k = cQ := by
    intro e k hk
    have hkN : Sum.inr k ∈ N.net.members e := (N.toStage_mem_probe_iff e k).1 hk
    obtain ⟨x, hxL, hxR, heq⟩ := hprobe_edge e k hkN
    have hcol : N.HasColour x k :=
      ⟨e, heq ▸ Finset.mem_insert_self _ _,
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    rcases hcover x hxL hxR with ⟨hxQ, hxp⟩ | ⟨hxP, hxq⟩
    · left
      have hex : ∃ y, y ∉ Q ∧ Relation.ReflTransGen (Avoid Q) y p₀ ∧ ∃ i, N.HasColour y i :=
        ⟨x, hxQ, hxp, k, hcol⟩
      simp only [cP, hex, ↓reduceDIte, Option.some.injEq]
      exact huniq_P x hex.choose hxQ hxp hex.choose_spec.1 hex.choose_spec.2.1 k _
        hcol hex.choose_spec.2.2.choose_spec
    · right
      have hex : ∃ y, y ∉ P ∧ Relation.ReflTransGen (Avoid P) y q₀ ∧ ∃ i, N.HasColour y i :=
        ⟨x, hxP, hxq, k, hcol⟩
      simp only [cQ, hex, ↓reduceDIte, Option.some.injEq]
      exact huniq_Q x hex.choose hxP hxq hex.choose_spec.1 hex.choose_spec.2.1 k _
        hcol hex.choose_spec.2.2.choose_spec
  cases hcP : cP with
  | none =>
    refine .inl (isParallel_of_at_most_one_probe S ⟨cQ, fun e k hk => ?_⟩)
    rcases hprobe_in_cPQ e k hk with h | h
    · rw [hcP] at h; simp at h
    · exact h
  | some i₀ =>
    cases hcQ : cQ with
    | none =>
      refine .inl (isParallel_of_at_most_one_probe S ⟨some i₀, fun e k hk => ?_⟩)
      rcases hprobe_in_cPQ e k hk with h | h
      · rwa [hcP] at h
      · rw [hcQ] at h; simp at h
    | some j₀ =>
      by_cases hij₀ : i₀ = j₀
      · subst hij₀
        refine .inl (isParallel_of_at_most_one_probe S ⟨some i₀, fun e k hk => ?_⟩)
        rcases hprobe_in_cPQ e k hk with h | h
        · rwa [hcP] at h
        · rwa [hcQ] at h
      · refine .inr ⟨i₀, j₀, hij₀, fun k hki hkj e hk => ?_⟩
        rcases hprobe_in_cPQ e k hk with h | h
        · rw [hcP] at h; exact hki (Option.some.inj h)
        · rw [hcQ] at h; exact hkj (Option.some.inj h)

/-- (base case): a connected `ReducedNet` with no probe edges at the ends, no internal cut
vertex, and every internal component touching both ends is realized by a single parallel or
exceptional stage. -/
theorem ReducedNet.base_case_toChain {I : Type*} [Fintype I] [DecidableEq I] (N : ReducedNet I)
    (hconn : N.graph.Connected) (hforb : N.NoForb)
    (hnoEndP : ∀ e i, Sum.inr i ∈ N.net.members e →
      Sum.inl N.left ∉ N.net.members e ∧ Sum.inl N.right ∉ N.net.members e)
    (hnocut : ¬∃ w, w ≠ N.left ∧ w ≠ N.right ∧
      ∀ p : N.graph.Walk N.left N.right, w ∈ p.support)
    (hbridge : ∀ x : Fin N.numV, x ≠ N.left → x ≠ N.right →
      (∃ y, Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y ∧ N.graph.Adj N.left y) ∧
      (∃ y, Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y ∧ N.graph.Adj N.right y)) :
    ∃ C : SerialChain I, C.chainLaw = N.law := by
  refine N.toSingleChain (hconn.preconnected N.left N.right) hforb ?_
  by_cases hpar_case : N.graph.Adj N.left N.right ∨
      ∃ x y : Fin N.numV, x ≠ N.left ∧ x ≠ N.right ∧ y ≠ N.left ∧ y ≠ N.right ∧
        ¬Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
          b ≠ N.left ∧ b ≠ N.right) x y
  · exact .inl (N.base_case_parallel hforb hbridge hpar_case)
  · push Not at hpar_case
    exact N.base_case_menger hconn hforb hnoEndP hnocut hpar_case.1 hpar_case.2

end Percolation.ZeroFace
