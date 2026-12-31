/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ArmEvent
public import Percolation.Undecidability.Enumeration.NetCode
public import Percolation.Undecidability.Syntax.Digits

/-!
# One-arm probabilities are computable

Source: *Monotone Functions of Independent Bits*, the chapter on the continuity of the transition.

At a rational bias `q` the one-arm probability `π_q(n)` of bond percolation on `ℤ^d` is a finite sum
over the configurations of the bonds in the box of radius `n`, and it can be computed from `d`, `n`
and `q`. The sites of the box are numbered by `j < (2 n + 1) ^ d`: the digits of `j` in the base
`2 n + 1` are the coordinates, shifted by `n`. The bond in the direction `i` at the site `j` leads
to the site `j + (2 n + 1) ^ i`, if the digit `i` of `j` is less than `2 n`. The connections are
found by the exploration `NetCode.reach`.

* `Lattice.BoxCode.site d n j`: the site with the number `j`.
* `Lattice.BoxCode.edges d n`: the member lists of the bonds in the box.
* `Lattice.BoxCode.numer d n G a`: the sum of the integer weights of the configurations with an arm;
  `Lattice.BoxCode.armProb_eq`: at the bias `a / (G + 1)` the one-arm probability is this number
  divided by `(G + 1) ^ m`, where `m` is the number of the bonds.
* `Lattice.BoxCode.primrec_numer`: this number is a primitive recursive function of `d`, `n`, `G`
  and `a`.
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Undecidability (Cube)
open Percolation.NetCode

namespace Percolation.Lattice.BoxCode

/-! ### Numbers of sites -/

/-- The site with the number `j` in the box of radius `n`: its coordinates are the digits of `j` in
the base `2 n + 1`, minus `n`. -/
def site (d n j : ℕ) : Site d := fun i => (digit (2 * n + 1) j i : ℤ) - n

variable {d n j j' : ℕ}

/-- Different numbers belong to different sites. -/
theorem eq_of_site_eq (hj : j < (2 * n + 1) ^ d) (hj' : j' < (2 * n + 1) ^ d)
    (h : site d n j = site d n j') : j = j' := by
  refine digit_ext hj hj' fun i hi => ?_
  simpa only [site, sub_left_inj, Nat.cast_inj] using congrFun h ⟨i, hi⟩

/-- The numbered sites lie in the box. -/
theorem supNorm_site_le (d n j : ℕ) : supNorm (site d n j) ≤ n := by
  refine supNorm_le_iff.2 fun i => ?_
  have := digit_le (2 * n) j i
  simp only [site]
  omega

/-- Every site of the box has a number. -/
theorem exists_site_eq {x : Site d} (hx : supNorm x ≤ n) :
    ∃ j < (2 * n + 1) ^ d, site d n j = x := by
  have hx' := supNorm_le_iff.1 hx
  obtain ⟨h1, h2⟩ := sum_mul_pow_lt_and_digit_eq (n := 2 * n + 1)
    (z := fun i => (x i + n).toNat) fun i => by
    have := hx' i
    omega
  refine ⟨_, h1, funext fun i => ?_⟩
  have := hx' i
  rw [site, h2]
  omega

/-- The step in the direction `i` adds the power `i` of the base, if it stays in the box. -/
theorem site_add_pow (hj : j < (2 * n + 1) ^ d) {i : Fin d} (hi : digit (2 * n + 1) j i < 2 * n) :
    j + (2 * n + 1) ^ (i : ℕ) < (2 * n + 1) ^ d ∧
      site d n (j + (2 * n + 1) ^ (i : ℕ)) = site d n j + step i := by
  have hi' : digit (2 * n + 1) j i + 1 < 2 * n + 1 := by omega
  refine ⟨add_pow_lt hj i.isLt hi', funext fun k => ?_⟩
  rw [site, digit_add_pow hi', Pi.add_apply, site, step_apply]
  simp only [Fin.val_inj]
  push_cast
  ring

/-- The number of the site `0`. -/
def origin (d n : ℕ) : ℕ := ((2 * n + 1) ^ d - 1) / 2

/-- The number `origin d n` belongs to the site `0`. -/
theorem site_origin (d n : ℕ) : origin d n < (2 * n + 1) ^ d ∧ site d n (origin d n) = 0 := by
  obtain ⟨h1, h2⟩ := sum_mul_pow_lt_and_digit_eq (n := 2 * n + 1) (z := fun _ : Fin d => n)
    fun _ => by omega
  have hsum : ∑ i : Fin d, n * (2 * n + 1) ^ (i : ℕ) = origin d n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => n * (2 * n + 1) ^ i) d, ← mul_sum, origin]
    have h := geom_sum_mul_add (2 * n) d
    rw [show (∑ i ∈ range d, (2 * n + 1) ^ i) * (2 * n) =
      2 * (n * ∑ i ∈ range d, (2 * n + 1) ^ i) by ring] at h
    omega
  rw [hsum] at h1 h2
  exact ⟨h1, funext fun i => by simp [site, h2]⟩

/-- The number `j` belongs to a site on the surface of the box. -/
def onSphere (d n j : ℕ) : Bool :=
  (List.range d).any fun i =>
    decide (digit (2 * n + 1) j i = 0) || decide (digit (2 * n + 1) j i = 2 * n)

/-- The test for the surface of the box. -/
theorem onSphere_iff (hd : 0 < d) : onSphere d n j = true ↔ supNorm (site d n j) = n := by
  have h (i : ℕ) : digit (2 * n + 1) j i = 0 ∨ digit (2 * n + 1) j i = 2 * n ↔
      ((digit (2 * n + 1) j i : ℤ) - n).natAbs = n := by
    omega
  simp only [onSphere, List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨i, hi, h⟩
    refine (supNorm_site_le d n j).antisymm ?_
    exact h.ge.trans (natAbs_le_supNorm (site d n j) ⟨i, hi⟩)
  · intro h
    obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm hd (site d n j)
    exact ⟨i, i.isLt, hi.trans h⟩

/-! ### The network of the box -/

/-- The member lists of the bonds of the box: the bond with the number `e` leads from the site
`e / d` one step in the direction `e % d`, and it has no members if this step leaves the box. -/
def edges (d n : ℕ) : List (List ℕ) :=
  (List.range ((2 * n + 1) ^ d * d)).map fun e =>
    if digit (2 * n + 1) (e / d) (e % d) < 2 * n then [e / d, e / d + (2 * n + 1) ^ (e % d)] else []

/-- The member list of the bond with the number `e`. -/
theorem edges_getD {e : ℕ} (he : e < (2 * n + 1) ^ d * d) : (edges d n).getD e [] =
    if digit (2 * n + 1) (e / d) (e % d) < 2 * n then [e / d, e / d + (2 * n + 1) ^ (e % d)]
    else [] := by
  rw [List.getD_eq_getElem _ _ (by simpa [edges] using he)]
  simp [edges]

/-- The members of the bonds are numbers of sites. -/
theorem lt_of_mem_edges : ∀ l ∈ edges d n, ∀ v ∈ l, v < (2 * n + 1) ^ d + 0 := by
  intro l hl v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range] at he
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at he
  have hj : e / d < (2 * n + 1) ^ d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  split_ifs at hv with h
  · have h1 := (site_add_pow hj (i := ⟨e % d, Nat.mod_lt _ hd⟩) h).1
    rcases List.mem_pair.1 hv with rfl | rfl
    exacts [hj, h1]
  · simp at hv

/-- The network of the box, on the numbers of its sites and bonds. -/
def net (d n : ℕ) :
    Network (Fin ((2 * n + 1) ^ d) ⊕ Fin 0) (Fin ((2 * n + 1) ^ d * d)) :=
  ofMemberLists _ 0 _ (edges d n)

/-- The bond of the lattice with the number `e`. -/
def bond (d n : ℕ) : Fin ((2 * n + 1) ^ d * d) ↪ Bond d where
  toFun e := (site d n e.divNat, e.modNat)
  inj' e e' h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine finProdFinEquiv.symm.injective (Prod.ext ?_ h2)
    exact Fin.ext (eq_of_site_eq e.divNat.isLt e'.divNat.isLt h1)

/-- The members of a bond of the network of the box. -/
private theorem mem_members_net {e : Fin ((2 * n + 1) ^ d * d)} {j : Fin ((2 * n + 1) ^ d)} :
    (.inl j) ∈ (net d n).members e ↔ digit (2 * n + 1) e.divNat e.modNat < 2 * n ∧
      ((j : ℕ) = e.divNat ∨ (j : ℕ) = e.divNat + (2 * n + 1) ^ (e.modNat : ℕ)) := by
  rw [net, ofMemberLists_members, mem_decode, edges_getD e.isLt]
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.coe_divNat, Fin.coe_modNat]
  split_ifs with h <;> simp [h]

/-- **Connections in the box**: the sites with the numbers `j` and `j'` are joined in the network of
the box exactly when they are joined in the lattice inside the box. -/
theorem conn_net_iff (ω : Bond d → Bool) (j j' : Fin ((2 * n + 1) ^ d)) :
    (net d n).conn (ω ∘ bond d n) (.inl j) (.inl j') ↔
      (network d).conn ((network d).inside (box d n) ω) (site d n j) (site d n j') := by
  let φ : Fin ((2 * n + 1) ^ d) ⊕ Fin 0 → Site d := Sum.elim (fun j => site d n j) Fin.elim0
  have hbox (j : ℕ) : site d n j ∈ box d n := mem_box.2 (supNorm_site_le d n j)
  constructor
  · intro h
    have hle : (net d n).conn (ω ∘ bond d n) ≤
        ((network d).conn ((network d).inside (box d n) ω)).comap φ := by
      refine Setoid.eqvGen_le ?_
      rintro (a | a) (b | b) ⟨e, he, ha, hb⟩
      · obtain ⟨hlt, ha⟩ := mem_members_net.1 ha
        obtain ⟨-, hb⟩ := mem_members_net.1 hb
        obtain ⟨-, hs⟩ := site_add_pow e.divNat.isLt (i := e.modNat) hlt
        have key {c : Fin ((2 * n + 1) ^ d)} (hc : (c : ℕ) = e.divNat ∨
            (c : ℕ) = e.divNat + (2 * n + 1) ^ (e.modNat : ℕ)) :
            site d n c ∈ (network d).members (bond d n e) := by
          rw [members_network, mem_insert, mem_singleton]
          rcases hc with hc | hc
          · exact .inl (by rw [hc]; rfl)
          · exact .inr (by rw [hc, hs]; rfl)
        refine .rel _ _ ⟨bond d n e, Network.inside_eq_true.2 ⟨he, fun x hx => ?_⟩, key ha, key hb⟩
        rw [mem_coe, members_network, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hbox _
        · exact mem_coe.2 (show site d n e.divNat + step e.modNat ∈ box d n from hs ▸ hbox _)
      · exact b.elim0
      · exact a.elim0
      · exact a.elim0
    exact hle h
  · intro h
    -- the number of a site of the box
    have hnum : ∀ x : Site d, ∃ j : Fin ((2 * n + 1) ^ d), x ∈ box d n → site d n j = x := by
      intro x
      by_cases hx : x ∈ box d n
      · obtain ⟨j, hj, hjx⟩ := exists_site_eq (mem_box.1 hx)
        exact ⟨⟨j, hj⟩, fun _ => hjx⟩
      · exact ⟨j, fun h => absurd h hx⟩
    choose ψ hψ using hnum
    have hψs (j : Fin ((2 * n + 1) ^ d)) : ψ (site d n j) = j :=
      Fin.ext (eq_of_site_eq (ψ _).isLt j.isLt (hψ _ (hbox j)))
    have hle : (network d).conn ((network d).inside (box d n) ω) ≤
        ((net d n).conn (ω ∘ bond d n)).comap fun x => .inl (ψ x) := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨⟨z, i⟩, he, hx, hy⟩
      obtain ⟨he, hin⟩ := Network.inside_eq_true.1 he
      have hz : z ∈ box d n := mem_coe.1 (hin (by simp [members_network]))
      have hz' : z + step i ∈ box d n := mem_coe.1 (hin (by simp [members_network]))
      have h1 := hψ z hz
      have h2 := hψ _ hz'
      let e : Fin ((2 * n + 1) ^ d * d) := finProdFinEquiv (ψ z, i)
      have hdiv : e.divNat = ψ z := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (ψ z, i))
      have hmod : e.modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (ψ z, i))
      have hbond : bond d n e = (z, i) := by
        change (site d n e.divNat, e.modNat) = (z, i)
        rw [hdiv, hmod, h1]
      have hlt : digit (2 * n + 1) (ψ z) i < 2 * n := by
        have h3 := supNorm_le_iff.1 (mem_box.1 hz') i
        have h4 := congrFun h1 i
        rw [Pi.add_apply, step_self] at h3
        rw [site] at h4
        omega
      have hnext : ((ψ (z + step i) : Fin _) : ℕ) = ψ z + (2 * n + 1) ^ (i : ℕ) := by
        obtain ⟨h3, h4⟩ := site_add_pow (ψ z).isLt hlt
        exact eq_of_site_eq (ψ _).isLt h3 (by rw [h2, h4, h1])
      have key {w : Site d} (hw : w ∈ (network d).members (z, i)) :
          .inl (ψ w) ∈ (net d n).members e := by
        rw [mem_members_net, hdiv, hmod]
        rw [members_network, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        exacts [⟨hlt, .inl rfl⟩, ⟨hlt, .inr hnext⟩]
      exact .rel _ _ ⟨e, by rw [Function.comp_apply, hbond]; exact he, key hx, key hy⟩
    have := hle h
    rwa [Setoid.comap_rel, hψs, hψs] at this

/-! ### The one-arm probability -/

/-- An event of the bonds of the box has its probability on the finite cube. -/
theorem law_real_preimage_bond (p : unitInterval)
    (A : Set (Fin ((2 * n + 1) ^ d * d) → Bool)) :
    (law d p).real {ω | ω ∘ bond d n ∈ A} = bernProb (fun _ => (p : ℝ)) A := by
  let F : Finset (Bond d) := univ.map (bond d n)
  let β : Fin ((2 * n + 1) ^ d * d) ↪ F :=
    ⟨fun e => ⟨bond d n e, mem_map_of_mem _ (mem_univ e)⟩, fun e e' h =>
      (bond d n).injective (congrArg Subtype.val h)⟩
  exact (bernMeasure_real_restrict_preimage (fun _ => p) F {η | η ∘ β ∈ A}).trans
    (bernProb_comp_embedding β (fun _ => (p : ℝ)) A)

/-- The one-arm probability is a probability on the finite cube of the bonds of the box. -/
theorem armProb_eq_bernProb (d n : ℕ) (p : unitInterval) :
    armProb d p n = bernProb (fun _ => (p : ℝ)) {η : Fin ((2 * n + 1) ^ d * d) → Bool |
      ∃ j : Fin ((2 * n + 1) ^ d), supNorm (site d n j) = n ∧
        (net d n).conn η (.inl ⟨origin d n, (site_origin d n).1⟩) (.inl j)} := by
  rw [← law_real_preimage_bond, armProb]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, conn_net_iff, (site_origin d n).2]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, h'⟩ := exists_mem_sphere_conn_inside h (mem_sphere.1 hx).ge
    obtain ⟨j, hj, rfl⟩ := exists_site_eq (mem_sphere.1 hy).le
    exact ⟨⟨j, hj⟩, mem_sphere.1 hy, h'⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, mem_sphere.2 hj, Network.conn_of_conn_inside _ h⟩

/-- The test for an arm in the configuration with the number `x`. -/
def hasArm (d n x : ℕ) : Bool :=
  (List.range ((2 * n + 1) ^ d)).any fun j => onSphere d n j &&
    decide (j ∈ reach ((2 * n + 1) ^ d + 0) ((2 * n + 1) ^ d * d) (edges d n) x (origin d n))

/-- The test for an arm finds the arms. -/
theorem hasArm_iff (hd : 0 < d) (x : ℕ) : hasArm d n x = true ↔
    ∃ j : Fin ((2 * n + 1) ^ d), supNorm (site d n j) = n ∧
      (net d n).conn (config _ x) (.inl ⟨origin d n, (site_origin d n).1⟩) (.inl j) := by
  simp only [hasArm, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    onSphere_iff hd]
  have key (j : Fin ((2 * n + 1) ^ d)) := mem_reach_iff (m := (2 * n + 1) ^ d * d)
    (lt_of_mem_edges (d := d) (n := n)) x ⟨origin d n, (site_origin d n).1⟩ j
  exact ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, (key ⟨j, hj⟩).1 h2⟩,
    fun ⟨j, h1, h2⟩ => ⟨j, j.isLt, h1, (key j).2 h2⟩⟩

/-- The sum of the integer weights of the configurations with an arm, at the bias `a / (G + 1)`. -/
def numer (d n G a : ℕ) : ℤ :=
  ((List.range (2 ^ ((2 * n + 1) ^ d * d))).map fun x => if hasArm d n x then
    configWeight ((2 * n + 1) ^ d * d) G (List.replicate ((2 * n + 1) ^ d * d) a) x else 0).sum

/-- **The one-arm probability at a rational bias** `a / (G + 1)` is the number `numer d n G a`
divided by `(G + 1) ^ m`, where `m = (2 n + 1) ^ d d`. -/
theorem armProb_eq (hd : 0 < d) (n : ℕ) {p : unitInterval} {G a : ℕ} (hp : (p : ℝ) = a / (G + 1)) :
    armProb d p n = numer d n G a / ((G : ℝ) + 1) ^ ((2 * n + 1) ^ d * d) := by
  classical
  set m := (2 * n + 1) ^ d * d with hm
  have hbias : (fun _ : Fin m => (p : ℝ)) =
      fun e : Fin m => ((List.replicate m a).getD e 0 : ℝ) / (G + 1) := by
    funext e
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate, hp]
  rw [armProb_eq_bernProb, hbias, ← bernExp_ite_one, bernExp, numer, List.sum_map_range,
    ← Fin.sum_univ_eq_sum_range (fun x => if hasArm d n x then
      configWeight m G (List.replicate m a) x else 0), ← Equiv.sum_comp (Cube.equivFin m)]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [← configWeight_div]
  have h := hasArm_iff (n := n) hd (Cube.equivFin m ω)
  rw [config_equivFin] at h
  by_cases hω : hasArm d n (Cube.equivFin m ω) = true
  · rw [ite_eq_left (h.1 hω), ite_eq_left hω, mul_one]
  · rw [ite_eq_right fun h' => hω (h.2 h'), ite_eq_right hω, mul_zero, zero_div]

/-! ### Primitive recursion -/

section Primrec

variable {β : Type*} [Primcodable β] {D N J I X G A : β → ℕ}

/-- The base `2 n + 1`. -/
private theorem primrec_base (hN : Primrec N) : Primrec fun b => 2 * N b + 1 :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)

/-- The number `(2 n + 1) ^ d` of the sites of the box. -/
private theorem primrec_card (hD : Primrec D) (hN : Primrec N) :
    Primrec fun b => (2 * N b + 1) ^ D b :=
  Primrec.nat_pow.comp (primrec_base hN) hD

/-- The member lists of the bonds are primitive recursive. -/
theorem primrec_edges (hD : Primrec D) (hN : Primrec N) : Primrec fun b => edges (D b) (N b) := by
  have hN' : Primrec fun q : β × ℕ => N q.1 := hN.comp Primrec.fst
  have hdiv : Primrec fun q : β × ℕ => q.2 / D q.1 :=
    Primrec.nat_div.comp Primrec.snd (hD.comp Primrec.fst)
  have hmod : Primrec fun q : β × ℕ => q.2 % D q.1 :=
    Primrec.nat_mod.comp Primrec.snd (hD.comp Primrec.fst)
  have hnext : Primrec fun q : β × ℕ => q.2 / D q.1 + (2 * N q.1 + 1) ^ (q.2 % D q.1) :=
    Primrec.nat_add.comp hdiv (Primrec.nat_pow.comp (primrec_base hN') hmod)
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (primrec_card hD hN) hD))
    (Primrec.ite (Primrec.nat_lt.comp (primrec_digit (primrec_base hN') hdiv hmod)
      (Primrec.nat_mul.comp (Primrec.const 2) hN'))
      (Primrec.list_cons.comp hdiv (Primrec.list_cons.comp hnext (Primrec.const [])))
      (Primrec.const [])).to₂

/-- The number of the site `0` is primitive recursive. -/
theorem primrec_origin (hD : Primrec D) (hN : Primrec N) :
    Primrec fun b => origin (D b) (N b) :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp (primrec_card hD hN) (Primrec.const 1))
    (Primrec.const 2)

/-- The test for the surface of the box is primitive recursive. -/
theorem primrec_onSphere (hD : Primrec D) (hN : Primrec N) (hJ : Primrec J) :
    Primrec fun b => onSphere (D b) (N b) (J b) := by
  have hN' : Primrec fun q : β × ℕ => N q.1 := hN.comp Primrec.fst
  have hdig := primrec_digit (primrec_base hN') (hJ.comp Primrec.fst) Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp hD) (Primrec.or.comp
    (Primrec.eq.comp hdig (Primrec.const 0)).decide
    (Primrec.eq.comp hdig (Primrec.nat_mul.comp (Primrec.const 2) hN')).decide).to₂

/-- The test for an arm is primitive recursive. -/
theorem primrec_hasArm (hD : Primrec D) (hN : Primrec N) (hX : Primrec X) :
    Primrec fun b => hasArm (D b) (N b) (X b) := by
  have hcard := primrec_card hD hN
  have hreach := primrec_reach (Primrec.nat_add.comp hcard (Primrec.const 0))
    (Primrec.nat_mul.comp hcard hD) (primrec_edges hD hN) hX (primrec_origin hD hN)
  exact Primrec.list_any (Primrec.list_range.comp hcard) (Primrec.and.comp
    (primrec_onSphere (hD.comp Primrec.fst) (hN.comp Primrec.fst) Primrec.snd)
    (PrimrecRel.list_mem.comp Primrec.snd (hreach.comp Primrec.fst)).decide).to₂

/-- **The number `numer d n G a` is a primitive recursive function** of `d`, `n`, `G` and `a`. So
the one-arm probability at a rational bias can be computed. -/
theorem primrec_numer (hD : Primrec D) (hN : Primrec N) (hG : Primrec G) (hA : Primrec A) :
    Primrec fun b => numer (D b) (N b) (G b) (A b) := by
  have hm : Primrec fun b => (2 * N b + 1) ^ D b * D b :=
    Primrec.nat_mul.comp (primrec_card hD hN) hD
  have hrep : Primrec fun b => List.replicate ((2 * N b + 1) ^ D b * D b) (A b) :=
    (Primrec.list_map (Primrec.list_range.comp hm) (hA.comp Primrec.fst).to₂).of_eq fun b => by
      simp [List.map_const']
  have harm : PrimrecPred fun q : β × ℕ => hasArm (D q.1) (N q.1) q.2 = true :=
    Primrec.eq.comp (primrec_hasArm (hD.comp Primrec.fst) (hN.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)
  have hW := primrec_configWeight (hm.comp Primrec.fst) (hG.comp Primrec.fst)
    (hrep.comp Primrec.fst) (Primrec.snd (α := β) (β := ℕ))
  exact Primrec.int_list_sum.comp (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_pow.comp (Primrec.const 2) hm)) (Primrec.ite harm hW (Primrec.const 0)).to₂)

end Primrec

end Percolation.Lattice.BoxCode
