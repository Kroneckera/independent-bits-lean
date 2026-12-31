/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.ZeroFace.BaseCase
public import Percolation.Network.ZeroFace.CutVertex

/-!
# The serial representation theorem

Induct on the number of bonds. Remove an end piece or split at a separator; when neither
is possible the reduced network already has the required stage structure.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace ZeroFace

open SerialChain

private theorem exists_chain_exit {α : Type*} {r : α → α → Prop} {C : α → Prop}
    {u v : α} {m : List α} (hc : (u :: m).IsChain r) (hv : v ∈ (u :: m).getLast?)
    (hu : C u) (hvC : ¬C v) : ∃ a b, b ∈ u :: m ∧ r a b ∧ C a ∧ ¬C b := by
  induction m generalizing u with
  | nil =>
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hv
    exact (hvC (hv ▸ hu)).elim
  | cons x m ih =>
    rw [List.getLast?_cons_cons] at hv
    by_cases hx : C x
    · obtain ⟨a, b, hb, hab, ha, hbc⟩ := ih hc.of_cons hv hx
      exact ⟨a, b, List.mem_cons_of_mem _ hb, hab, ha, hbc⟩
    · exact ⟨u, x, by simp, hc.rel, hu, hx⟩

private theorem ReducedNet.peel_end_probe {I : Type*} [Fintype I] [DecidableEq I] (N : ReducedNet I)
    (hconn : N.graph.Connected) (hforb : N.NoForb) (side : Bool)
    (hP : ∃ e : Fin N.numE, ∃ i : I,
      Sum.inl (if side then N.right else N.left) ∈ N.net.members e ∧ Sum.inr i ∈ N.net.members e) :
    ∃ (C_peel : SerialChain I) (N_rem : ReducedNet I),
      N_rem.numE < N.numE ∧ N_rem.graph.Connected ∧ N_rem.NoForb ∧
      (if side then seriesLaw N_rem.law C_peel.chainLaw
       else seriesLaw C_peel.chainLaw N_rem.law) = N.law := by
  classical
  set anc := if side then N.right else N.left
  let PE : Fin N.numE → Prop := fun e =>
    ∃ i : I, Sum.inl anc ∈ N.net.members e ∧ Sum.inr i ∈ N.net.members e
  have hpeel_cl : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e → v = anc ∨ False := by
    rintro e ⟨i, hA, hi⟩ v hv
    left
    rcases N.isBond.eq_or_eq_of_mem hA hi (by simp) hv with h | h
    · exact Sum.inl.inj h
    · simp at h
  have hpar : ∃ (eO : {e // PE e} → Option I) (vO : {v : Fin N.numV // False} → Option I),
      (∀ e i, Sum.inr i ∈ N.net.members e.val → eO e = some i) ∧
      ∀ e v, Sum.inl v.val ∈ N.net.members e.val → vO v = eO e :=
    ⟨fun e => some e.property.choose, fun v => False.elim v.property,
      fun e i hi => congrArg some (N.no_probe_probe e.val _ i e.property.choose_spec.2 hi),
      fun _ v _ => False.elim v.property⟩
  have hconn_rem : ∀ x : Fin N.numV, ¬False →
      Relation.ReflTransGen (fun a b => ¬False ∧ ¬False ∧ a ≠ b ∧
        ∃ e, ¬PE e ∧ Sum.inl a ∈ N.net.members e ∧ Sum.inl b ∈ N.net.members e) N.left x := by
    intro x _
    have hrt := (N.graph.reachable_iff_reflTransGen N.left x).1 (hconn.preconnected N.left x)
    induction hrt with
    | refl => exact .refl
    | @tail c d _ hcd ih' =>
      obtain ⟨e, heq⟩ := N.exists_edge_of_adj hcd
      have hnPE : ¬PE e := by
        rintro ⟨i, _, hi⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h <;> simp at h
      exact ih'.tail ⟨not_false, not_false, hcd.ne, e, hnPE,
        heq ▸ Finset.mem_insert_self _ _,
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  exact N.peel_side hforb side (fun _ => False) not_false not_false PE hP hpeel_cl
    (fun _ _ _ _ => not_false) hpar hconn_rem

private theorem ReducedNet.path_avoids_one_sided_comp {I : Type*} (N : ReducedNet I)
    {C : Fin N.numV → Prop} {anc : Fin N.numV}
    (hpeel_cl : ∀ e, (∃ y, C y ∧ Sum.inl y ∈ N.net.members e) →
      ∀ v, Sum.inl v ∈ N.net.members e → v = anc ∨ C v)
    {x : Fin N.numV} (hxC : ¬C x) {m : List (Fin N.numV)}
    (hmnd : (x :: m).Nodup) (hmch : (x :: m).IsChain N.graph.Adj)
    (hmlast : anc ∈ (x :: m).getLast?) :
    ∀ z ∈ x :: m, ¬C z := by
  classical
  intro z hz hzC
  have hex : ∃ j : ℕ, ∃ hj : j < (x :: m).length, C ((x :: m)[j]) := by
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz
    exact ⟨k, hk, hkz ▸ hzC⟩
  let j := Nat.find hex
  obtain ⟨hj_lt, hjC⟩ := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    change C ((x :: m)[j]'hj_lt) at hjC
    have h0eq : (x :: m)[j]'hj_lt = x := by
      change (x :: m)[j]'hj_lt = (x :: m)[0]; congr 1
    exact hxC (h0eq ▸ hjC)
  have hprev_notC : ¬C ((x :: m)[j - 1]'(by omega)) := by
    have h := Nat.find_min hex (m := j - 1) (by omega)
    push Not at h; exact h (by omega)
  have hadj := List.isChain_iff_getElem.1 hmch (j - 1) (by omega)
  have hidx : j - 1 + 1 = j := by omega
  have hadj' : N.graph.Adj ((x :: m)[j - 1]'(by omega)) ((x :: m)[j]'hj_lt) := by
    simpa [hidx] using hadj
  obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj'
  have hprev_anc : (x :: m)[j - 1]'(by omega) = anc :=
    (hpeel_cl e ⟨_, hjC, heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ _
      (heq ▸ Finset.mem_insert_self _ _)).resolve_right hprev_notC
  have hlast_eq : (x :: m)[(x :: m).length - 1]'(by omega) = anc := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hmlast
    exact Option.some.inj hmlast
  have heq_idx : j - 1 = (x :: m).length - 1 :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hmnd)
      (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨(x :: m).length - 1, by omega⟩)
      (hprev_anc.trans hlast_eq.symm))
  omega

private theorem ReducedNet.peel_one_sided_comp {I : Type*} [Fintype I] [DecidableEq I]
    (N : ReducedNet I)
    (hconn : N.graph.Connected) (hforb : N.NoForb) (side : Bool)
    (x₀ : Fin N.numV) (hx₀L : x₀ ≠ N.left) (hx₀R : x₀ ≠ N.right)
    (hno_other : ∀ y,
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
        b ≠ N.left ∧ b ≠ N.right) x₀ y → ¬N.graph.Adj (if side then N.left else N.right) y) :
    ∃ (C_peel : SerialChain I) (N_rem : ReducedNet I),
      N_rem.numE < N.numE ∧ N_rem.graph.Connected ∧ N_rem.NoForb ∧
      (if side then seriesLaw N_rem.law C_peel.chainLaw
       else seriesLaw C_peel.chainLaw N_rem.law) = N.law := by
  classical
  let IntAdj : Fin N.numV → Fin N.numV → Prop :=
    fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧ b ≠ N.left ∧ b ≠ N.right
  have hIntSymm : Std.Symm IntAdj :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
  let IntReach : Fin N.numV → Fin N.numV → Prop := Relation.ReflTransGen IntAdj
  have hIntReach_symm : ∀ {a b}, IntReach a b → IntReach b a := fun h =>
    Relation.ReflTransGen.stdSymm.symm _ _ h
  let C : Fin N.numV → Prop := fun y => IntReach x₀ y
  have hCL : ¬C N.left := fun h => by
    cases h with
    | refl => exact hx₀L rfl
    | tail _ hs => exact hs.2.2.2.1 rfl
  have hCR : ¬C N.right := fun h => by
    cases h with
    | refl => exact hx₀R rfl
    | tail _ hs => exact hs.2.2.2.2 rfl
  have hC_ne : ∀ y, C y → y ≠ N.left ∧ y ≠ N.right := fun y hy =>
    ⟨fun h => hCL (h ▸ hy), fun h => hCR (h ▸ hy)⟩
  let PE : Fin N.numE → Prop := fun e => ∃ y, C y ∧ Sum.inl y ∈ N.net.members e
  have hpeel_cl : ∀ e, PE e → ∀ v, Sum.inl v ∈ N.net.members e →
      v = (if side then N.right else N.left) ∨ C v := by
    rintro e ⟨y, hyC, hye⟩ v hve
    by_cases hvy : v = y
    · exact .inr (hvy ▸ hyC)
    · have hadj : N.graph.Adj y v := ⟨Ne.symm hvy, e, hye, hve⟩
      by_cases hvL : v = N.left
      · cases side
        · exact .inl hvL
        · exact absurd (hvL ▸ hadj.symm) (hno_other y hyC)
      · by_cases hvR : v = N.right
        · cases side
          · exact absurd (hvR ▸ hadj.symm) (hno_other y hyC)
          · exact .inl hvR
        · exact .inr (hyC.tail ⟨hadj, (hC_ne y hyC).1, (hC_ne y hyC).2, hvL, hvR⟩)
  have hrem_cl : ∀ e, ¬PE e → ∀ v, Sum.inl v ∈ N.net.members e → ¬C v :=
    fun e hne v hv hCv => hne ⟨v, hCv, hv⟩
  have hPE_ne : ∃ e, PE e := by
    obtain ⟨m, _, hmch, hmlast⟩ := exists_nodup_isChain_of_reflTransGen
      ((N.graph.reachable_iff_reflTransGen x₀ N.left).1 (hconn.preconnected x₀ N.left))
    obtain ⟨a, b, _, hadj, haC, _⟩ :=
      exists_chain_exit (C := C) hmch hmlast Relation.ReflTransGen.refl hCL
    obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
    exact ⟨e, a, haC, heq ▸ Finset.mem_insert_self _ _⟩
  obtain ⟨lP, hPnd, hPch, hPlast⟩ := exists_nodup_isChain_of_reflTransGen
    ((N.graph.reachable_iff_reflTransGen N.left N.right).1 (hconn.preconnected N.left N.right))
  have hP_miss_C : ∀ z ∈ N.left :: lP, ¬C z := by
    cases side
    · intro z hz hzC
      obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz
      let suff := (N.left :: lP).drop k
      have hsuff_eq : suff = z :: (N.left :: lP).drop (k + 1) := by
        dsimp only [suff]; rw [← hkz, List.drop_eq_getElem_cons hk]
      have hsuff_ch : (z :: (N.left :: lP).drop (k + 1)).IsChain N.graph.Adj := by
        rw [← hsuff_eq]; exact hPch.drop k
      have hsuff_last : N.right ∈ (z :: (N.left :: lP).drop (k + 1)).getLast? := by
        rw [← hsuff_eq, List.getLast?_drop]
        split_ifs <;> first | exact hPlast | omega
      obtain ⟨a, b, hb, hadj, haC, hbC⟩ :=
        exists_chain_exit (C := C) hsuff_ch hsuff_last hzC hCR
      obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
      have hb_left : b = N.left :=
        (hpeel_cl e ⟨a, haC, heq ▸ Finset.mem_insert_self _ _⟩ b
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).resolve_right hbC
      subst hb_left
      have hb_drop : N.left ∈ (N.left :: lP).drop (k + 1) :=
        (List.mem_cons.1 hb).resolve_left (fun h => hCL (h ▸ hzC))
      have hsub : (N.left :: lP).drop (k + 1) = lP.drop k := rfl
      exact (List.nodup_cons.1 hPnd).1 (List.mem_of_mem_drop (hsub ▸ hb_drop))
    · exact N.path_avoids_one_sided_comp hpeel_cl hCL hPnd hPch hPlast
  have hC_uniq : ∀ y₁ y₂, C y₁ → C y₂ →
      ∀ i j : I, N.HasColour y₁ i → N.HasColour y₂ j → i = j := by
    intro y₁ y₂ hy₁ hy₂ i j hi hj
    have h12 : IntReach y₁ y₂ := (hIntReach_symm hy₁).trans hy₂
    have havoid : Relation.ReflTransGen
        (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: lP ∧ b ∉ N.left :: lP) y₁ y₂ := by
      have haux : ∀ {a b}, C a → IntReach a b →
          Relation.ReflTransGen
            (fun u v => N.graph.Adj u v ∧ u ∉ N.left :: lP ∧ v ∉ N.left :: lP) a b := by
        intro a b ha h
        induction h with
        | refl => exact .refl
        | @tail c d hac hcd ih' =>
          have hc : C c := ha.trans hac
          have hd : C d := hc.tail hcd
          exact ih'.tail ⟨hcd.1, fun h => hP_miss_C c h hc, fun h => hP_miss_C d h hd⟩
      exact haux hy₁ h12
    exact N.colour_unique_off_path hforb hPch hPlast
      (fun h => hP_miss_C y₁ h hy₁) (fun h => hP_miss_C y₂ h hy₂) havoid hi hj
  let optCol : Option I :=
    if h : ∃ y, C y ∧ ∃ i, N.HasColour y i then some h.choose_spec.2.choose else none
  have hpar : ∃ (eO : {e // PE e} → Option I) (vO : {v // C v} → Option I),
      (∀ e i, Sum.inr i ∈ N.net.members e.val → eO e = some i) ∧
      ∀ e v, Sum.inl v.val ∈ N.net.members e.val → vO v = eO e := by
    refine ⟨fun _ => optCol, fun _ => optCol, ?_, fun _ _ _ => rfl⟩
    intro ⟨e, ⟨y, hyC, hye⟩⟩ i hi
    have hcol : N.HasColour y i := ⟨e, hye, hi⟩
    have hex : ∃ z, C z ∧ ∃ j, N.HasColour z j := ⟨y, hyC, i, hcol⟩
    simp only [optCol, hex, ↓reduceDIte, Option.some.injEq]
    exact hC_uniq hex.choose y hex.choose_spec.1 hyC _ i hex.choose_spec.2.choose_spec hcol
  have hconn_rem : ∀ x : Fin N.numV, ¬C x →
      Relation.ReflTransGen (fun a b => ¬C a ∧ ¬C b ∧ a ≠ b ∧
        ∃ e, ¬PE e ∧ Sum.inl a ∈ N.net.members e ∧ Sum.inl b ∈ N.net.members e) N.left x := by
    intro x hxC
    let GoodStep : Fin N.numV → Fin N.numV → Prop := fun a b =>
      ¬C a ∧ ¬C b ∧ a ≠ b ∧
        ∃ e, ¬PE e ∧ Sum.inl a ∈ N.net.members e ∧ Sum.inl b ∈ N.net.members e
    have hGoodSymm : Std.Symm GoodStep := ⟨fun _ _ ⟨ha, hb, hne, e, he, h1, h2⟩ =>
      ⟨hb, ha, hne.symm, e, he, h2, h1⟩⟩
    have hGood_of_path : ∀ (a b : Fin N.numV) (l : List (Fin N.numV)),
        (a :: l).IsChain N.graph.Adj → b ∈ (a :: l).getLast? →
        (∀ z ∈ a :: l, ¬C z) → Relation.ReflTransGen GoodStep a b := by
      intro a b l hc hlast hnoC
      induction l generalizing a with
      | nil =>
        have : a = b := (List.mem_singleton.1 (List.mem_of_getLast? hlast)).symm
        subst this; exact .refl
      | cons a' t ih' =>
        obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
        rw [List.getLast?_cons_cons] at hlast
        have ha : ¬C a := hnoC a List.mem_cons_self
        have ha' : ¬C a' := hnoC a' (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
        have hnPE : ¬PE e := by
          rintro ⟨y, hyC, hye⟩
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with h | h
          · exact ha ((Sum.inl.inj h) ▸ hyC)
          · exact ha' ((Sum.inl.inj h) ▸ hyC)
        exact Relation.ReflTransGen.head
          ⟨ha, ha', hadj.ne, e, hnPE, heq ▸ Finset.mem_insert_self _ _,
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          (ih' a' hc' hlast fun z hz => hnoC z (List.mem_cons_of_mem _ hz))
    have hLR : Relation.ReflTransGen GoodStep N.left N.right :=
      hGood_of_path N.left N.right lP hPch hPlast hP_miss_C
    set anc := if side then N.right else N.left
    obtain ⟨m, hmnd, hmch, hmlast⟩ := exists_nodup_isChain_of_reflTransGen
      ((N.graph.reachable_iff_reflTransGen x anc).1 (hconn.preconnected x anc))
    have hx_anc : Relation.ReflTransGen GoodStep x anc :=
      hGood_of_path x anc m hmch hmlast
        (N.path_avoids_one_sided_comp hpeel_cl hxC hmnd hmch hmlast)
    cases side
    · exact Relation.ReflTransGen.stdSymm.symm _ _ hx_anc
    · exact hLR.trans (Relation.ReflTransGen.stdSymm.symm _ _ hx_anc)
  exact N.peel_side hforb side C hCL hCR PE hPE_ne hpeel_cl hrem_cl hpar hconn_rem

/-- Realize a connected reduced network by induction on the number of bonds. -/
theorem decompose_connected {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ (n : ℕ) (N : ReducedNet I), N.numE ≤ n → N.graph.Connected → N.NoForb →
      ∃ C : SerialChain I, C.chainLaw = N.law := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hle hconn hforb
    classical
    -- probe edges directly incident to `N.left`
    by_cases hPL : ∃ e : Fin N.numE, ∃ i : I,
        Sum.inl N.left ∈ N.net.members e ∧ Sum.inr i ∈ N.net.members e
    · obtain ⟨C_peel, N_rem, hlt, hconn_r, hforb_r, hlaw_r⟩ :=
        N.peel_end_probe hconn hforb false hPL
      obtain ⟨C_rem, hC_rem⟩ := ih N_rem.numE (lt_of_lt_of_le hlt hle) N_rem le_rfl hconn_r hforb_r
      exact ⟨append C_peel C_rem, by rw [append_chainLaw, hC_rem]; exact hlaw_r⟩
    -- probe edges directly incident to `N.right`
    by_cases hPR : ∃ e : Fin N.numE, ∃ i : I,
        Sum.inl N.right ∈ N.net.members e ∧ Sum.inr i ∈ N.net.members e
    · obtain ⟨C_peel, N_rem, hlt, hconn_r, hforb_r, hlaw_r⟩ :=
        N.peel_end_probe hconn hforb true hPR
      obtain ⟨C_rem, hC_rem⟩ := ih N_rem.numE (lt_of_lt_of_le hlt hle) N_rem le_rfl hconn_r hforb_r
      exact ⟨append C_rem C_peel, by rw [append_chainLaw, hC_rem]; exact hlaw_r⟩
    have hnoEndP : ∀ e i, Sum.inr i ∈ N.net.members e →
        Sum.inl N.left ∉ N.net.members e ∧ Sum.inl N.right ∉ N.net.members e := fun e i hi =>
      ⟨fun hL => hPL ⟨e, i, hL, hi⟩, fun hR => hPR ⟨e, i, hR, hi⟩⟩
    -- internal cut vertex `w` separating `N.left` and `N.right`
    by_cases hcut : ∃ w, w ≠ N.left ∧ w ≠ N.right ∧
      ∀ p : N.graph.Walk N.left N.right, w ∈ p.support
    · obtain ⟨w, hw⟩ := hcut
      obtain ⟨N₁, N₂, hlt₁, hlt₂, hc₁, hc₂, hf₁, hf₂, hlaw⟩ := N.split_cut_vertex hconn hforb hw
      obtain ⟨C₁, hC₁⟩ := ih N₁.numE (lt_of_lt_of_le hlt₁ hle) N₁ le_rfl hc₁ hf₁
      obtain ⟨C₂, hC₂⟩ := ih N₂.numE (lt_of_lt_of_le hlt₂ hle) N₂ le_rfl hc₂ hf₂
      exact ⟨append C₁ C₂, by rw [append_chainLaw, hC₁, hC₂, hlaw]⟩
    -- internal components touching only `N.left` or only `N.right`
    let IntReach : Fin N.numV → Fin N.numV → Prop :=
      Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.left ∧ a ≠ N.right ∧
        b ≠ N.left ∧ b ≠ N.right)
    by_cases hnot_bridge : ∃ x : Fin N.numV, x ≠ N.left ∧ x ≠ N.right ∧
        ((∀ y, IntReach x y → ¬N.graph.Adj N.right y) ∨
         (∀ y, IntReach x y → ¬N.graph.Adj N.left y))
    · obtain ⟨x₀, hx₀L, hx₀R, hnoR | hnoL⟩ := hnot_bridge
      · obtain ⟨C_peel, N_rem, hlt, hconn_r, hforb_r, hlaw_r⟩ :=
          N.peel_one_sided_comp hconn hforb false x₀ hx₀L hx₀R hnoR
        obtain ⟨C_rem, hC_rem⟩ :=
          ih N_rem.numE (lt_of_lt_of_le hlt hle) N_rem le_rfl hconn_r hforb_r
        exact ⟨append C_peel C_rem, by rw [append_chainLaw, hC_rem]; exact hlaw_r⟩
      · obtain ⟨C_peel, N_rem, hlt, hconn_r, hforb_r, hlaw_r⟩ :=
          N.peel_one_sided_comp hconn hforb true x₀ hx₀L hx₀R hnoL
        obtain ⟨C_rem, hC_rem⟩ :=
          ih N_rem.numE (lt_of_lt_of_le hlt hle) N_rem le_rfl hconn_r hforb_r
        exact ⟨append C_rem C_peel, by rw [append_chainLaw, hC_rem]; exact hlaw_r⟩
    push Not at hnot_bridge
    exact N.base_case_toChain hconn hforb hnoEndP hcut fun x hxL hxR => (hnot_bridge x hxL hxR).symm

end ZeroFace

open ZeroFace

/-- **Serial representation on the zero face.** A finite bond law with positive masses at the
singleton partition and the anchor block, and zero forbidden mass, is a serial-chain law. -/
theorem exists_serialChain_of_zeroFace {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Setoid (Bool ⊕ I) → ℝ} (hμ : μ ∈ bondLaws (Bool ⊕ I))
    (hO : 0 < μ ⊥) (hA : 0 < μ (serialAnchorBlock I))
    (hZ : lawProb μ (anchorForbiddenEvent (.inl false) (.inl true)) = 0) :
    ∃ C : SerialChain I, C.chainLaw = μ := by
  obtain ⟨N₀, hlaw₀, hreach₀, hforb₀⟩ := exists_reducedNet hμ hO hA hZ
  obtain ⟨N₁, hlaw₁, hconn₁, hforb₁⟩ := N₀.drop_disconnected hreach₀ hforb₀
  obtain ⟨C, hC⟩ := decompose_connected N₁.numE N₁ le_rfl hconn₁ hforb₁
  exact ⟨C, hC.trans (hlaw₁.trans hlaw₀)⟩

/-- Version without chosen enumeration or decidable equality for the finite probe type. -/
theorem exists_serialChain_of_zeroFace_of_finite {I : Type*} [Finite I]
    {μ : Setoid (Bool ⊕ I) → ℝ} (hμ : μ ∈ bondLaws (Bool ⊕ I))
    (hO : 0 < μ ⊥) (hA : 0 < μ (serialAnchorBlock I))
    (hZ : lawProb μ (anchorForbiddenEvent (.inl false) (.inl true)) = 0) :
    letI := Fintype.ofFinite I
    letI := Classical.typeDecidableEq I
    ∃ C : SerialChain I, C.chainLaw = μ := by
  classical
  let _ := Fintype.ofFinite I
  exact exists_serialChain_of_zeroFace hμ hO hA hZ

end Percolation
