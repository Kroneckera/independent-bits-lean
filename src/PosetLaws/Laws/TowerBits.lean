/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import PosetLaws.Laws.Association
public import PosetLaws.Laws.BitCount
public import PosetLaws.Laws.Interpolation
public import PosetLaws.Laws.TowerMap

/-!
# Towers need many bits

Let `Tower k` be the tower of `k ≥ 1` diamonds, and let `A i e` be the up-set above the point
`side i e`.

* If a law of an increasing map of independent bits into the tower makes the two events `A i 0`
  and `A i 1` of every level independent, with probabilities strictly between `0` and `1`, then at
  least `2 ^ k` of the bits have biases strictly between `0` and `1`
  (`two_pow_le_card_of_independent_levels`).
* There is such a law, with positive mass at every point of the tower, that comes from `2 ^ k` fair
  bits (`exists_law_tower`).
* The failure is robust: there is a law on `Tower k` with positive mass at every point, under which
  any two up-sets other than `∅` and the whole tower have positive covariance, that comes from
  `2 ^ k + 2` independent bits and not from fewer than `2 ^ k` (`exists_robust_law_tower`).

The lower bound is a game with switches. Two independent increasing events look at disjoint sets
of bits. For every choice of one event on each level some bit matters for all the chosen events,
and different choices lead to different bits.

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

variable {k : ℕ}

/-- The up-set of the tower above the point `side i e`. -/
def sideSet (i : Fin k) (e : Bool) : Finset (Tower k) := univ.filter (.side i e ≤ ·)

/-- Membership in `sideSet`. -/
@[simp]
theorem mem_sideSet {i : Fin k} {e : Bool} {v : Tower k} :
    v ∈ sideSet i e ↔ .side i e ≤ v := by simp [sideSet]

/-- `sideSet i e` is an up-set. -/
theorem isUpperSet_sideSet (i : Fin k) (e : Bool) : IsUpperSet (sideSet i e : Set (Tower k)) :=
  fun v w hvw hv => by
    simp only [mem_coe, mem_sideSet] at hv ⊢
    exact hv.trans hvw

/-! ### The lower bound -/

section Lower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The game with the switches: for every choice `c` of one event on each level, some bit matters
for all the chosen events, if no event is impossible or certain. -/
private theorem exists_common_pivotal {p : ι → ℝ}
    {f : (ι → Bool) → Tower k} (hf : Monotone f) (hk : 0 < k)
    (h0 : ∀ (i : Fin k) (e : Bool), 0 < bernProb p (f ⁻¹' (sideSet i e : Set (Tower k))))
    (h1 : ∀ (i : Fin k) (e : Bool), bernProb p (f ⁻¹' (sideSet i e : Set (Tower k))) < 1)
    (c : Fin k → Bool) :
    ∃ j, ∀ i, ∃ x, IsPivotal (f ⁻¹' (sideSet i (c i) : Set (Tower k))) j x := by
  classical
  by_contra! hno
  have hE : ∀ i e, IsUpperSet (f ⁻¹' (sideSet i e : Set (Tower k))) := fun i e =>
    (isUpperSet_sideSet i e).preimage hf
  -- the bits that matter for the chosen events of the levels `≥ m`
  let x : ℕ → ι → Bool := fun m j =>
    decide (∀ i : Fin k, m ≤ i → ∃ y, IsPivotal (f ⁻¹' (sideSet i (c i) : Set (Tower k))) j y)
  -- the chosen event of the level `i` occurs if only the bits for the levels `≥ i` are on
  have key : ∀ d : ℕ, ∀ i : Fin k, k - 1 - (i : ℕ) = d →
      x i ∈ f ⁻¹' (sideSet i (c i) : Set (Tower k)) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have htop : (fun _ => true : ι → Bool) ∈ f ⁻¹' (sideSet i (c i) : Set (Tower k)) := by
        by_contra h
        refine (h0 i (c i)).ne' ?_
        rw [show f ⁻¹' (sideSet i (c i) : Set (Tower k)) = ∅ from
          Set.eq_empty_of_forall_notMem fun y hy => h (hE i _ (fun _ => Bool.le_true _) hy),
          bernProb_empty]
      have hdep := dependsOn_indicator_setOf_isPivotal (f ⁻¹' (sideSet i (c i) : Set (Tower k)))
        (x := fun _ => true) (y := x i) fun j hj => by
          simp only [x]
          refine (decide_eq_true fun i' hi' => ?_).symm
          obtain rfl : i' = i := Fin.ext (by omega)
          exact hj
      by_contra h
      simp [htop, h] at hdep
    | succ d ih =>
      intro i hi
      have hi' : (i : ℕ) + 1 < k := by omega
      have h2 := ih ⟨i + 1, hi'⟩ (by simp only; omega)
      -- the event of the higher level implies the event of this level
      have h3 : x (i + 1) ∈ f ⁻¹' (sideSet i (c i) : Set (Tower k)) := by
        simp only [Set.mem_preimage, mem_coe, mem_sideSet] at h2 ⊢
        exact (Tower.side_le_side_iff.2 (Or.inl (Fin.lt_def.2 (Nat.lt_succ_self _)))).trans h2
      have hdep := dependsOn_indicator_setOf_isPivotal (f ⁻¹' (sideSet i (c i) : Set (Tower k)))
        (x := x (i + 1)) (y := x i) fun j hj => by
          simp only [x]
          refine decide_eq_decide.2 ⟨fun h i' hi' => ?_, fun h i' hi' => h i' (by omega)⟩
          rcases Nat.eq_or_lt_of_le hi' with he | hlt
          · obtain rfl : i = i' := Fin.ext he
            exact hj
          · exact h i' hlt
      by_contra h
      simp [h3, h] at hdep
  -- in the end all bits are off, and the event of the lowest level still occurs
  have h2 := key _ ⟨0, hk⟩ rfl
  have hx : x (0 : ℕ) = fun _ => false := funext fun j => by
    obtain ⟨i, hi⟩ := hno j
    exact decide_eq_false fun h => (h i (Nat.zero_le _)).elim fun y hy => hi y hy
  refine (h1 ⟨0, hk⟩ (c ⟨0, hk⟩)).ne ?_
  rw [show f ⁻¹' (sideSet ⟨0, hk⟩ (c ⟨0, hk⟩) : Set (Tower k)) = Set.univ from
    Set.eq_univ_of_forall fun y => hE _ _ (fun _ => Bool.false_le _) (hx ▸ h2), bernProb_univ]

/-- **Towers need many bits.** Let `k ≥ 1`, and let `ν` be the law of an increasing map of
independent bits into the tower of `k` diamonds. If on every level the two up-sets above the points
of this level are independent, with probabilities strictly between `0` and `1`, then at least
`2 ^ k` of the bits have biases strictly between `0` and `1`. -/
theorem two_pow_le_card_of_independent_levels (hk : 0 < k) {p : ι → ℝ} (hp : IsBias p)
    {f : (ι → Bool) → Tower k} (hf : Monotone f)
    (hind : ∀ i, setCov (readingLaw p f) (sideSet i false) (sideSet i true) = 0)
    (h0 : ∀ i e, 0 < ∑ v ∈ sideSet i e, readingLaw p f v)
    (h1 : ∀ i e, ∑ v ∈ sideSet i e, readingLaw p f v < 1) :
    2 ^ k ≤ #{j | 0 < p j ∧ p j < 1} := by
  classical
  obtain ⟨g, hg, hlaw⟩ := exists_monotone_random_bits hp hf
  have hfull : FullSupport fun j : {j // 0 < p j ∧ p j < 1} => p j := fun j => j.2
  simp only [← hlaw, sum_readingLaw_mem, setCov_readingLaw] at hind h0 h1
  choose J hJ using exists_common_pivotal hg hk h0 h1
  -- different choices lead to different bits
  have hinj : Injective J := fun c c' hcc => by
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨x, hx⟩ := hJ c i
    obtain ⟨y, hy⟩ := hJ c' i
    rw [← hcc] at hy
    have hz := (bernCov_indicator_eq_zero_iff hfull ((isUpperSet_sideSet i false).preimage hg)
      ((isUpperSet_sideSet i true).preimage hg)).1 (hind i) (J c)
    cases hc : c i <;> cases hc' : c' i <;> rw [hc] at hx hi <;> rw [hc'] at hy hi
    · exact hi rfl
    · exact hz.elim (fun h => h x hx) fun h => h y hy
    · exact hz.elim (fun h => h y hy) fun h => h x hx
    · exact hi rfl
  have := Fintype.card_le_of_injective J hinj
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_subtype] at this

end Lower

/-! ### The law from `2 ^ k` fair bits -/

/-- The event of the level `i` and the direction `e` in the binary tree of depth `k`: for every
beginning of length `i` there is a leaf below the vertex reached by one step in the direction
`e` whose bit is `1`. -/
def treeEvent (i : Fin k) (e : Bool) : Set ((Fin k → Bool) → Bool) :=
  {X | ∀ c : Fin k → Bool, ∃ c', (∀ j < i, c' j = c j) ∧ c' i = e ∧ X c' = true}

/-- The tree events are increasing. -/
theorem isUpperSet_treeEvent (i : Fin k) (e : Bool) : IsUpperSet (treeEvent i e) :=
  fun X Y hXY hX c => by
    obtain ⟨c', h1, h2, h3⟩ := hX c
    exact ⟨c', h1, h2, Bool.le_iff_imp.1 (hXY c') h3⟩

/-- Each tree event implies both events of every lower level. -/
theorem treeEvent_subset {i j : Fin k} (hij : i < j) (e e' : Bool) :
    treeEvent j e ⊆ treeEvent i e' := fun X hX c => by
  obtain ⟨c', h1, -, h3⟩ := hX (update c i e')
  refine ⟨c', fun l hl => ?_, ?_, h3⟩
  · rw [h1 l (hl.trans hij), update_of_ne hl.ne]
  · rw [h1 i hij, update_self]

/-- The tree event of the direction `e` looks only at the bits of the strings with `c i = e`. -/
theorem dependsOn_treeEvent (i : Fin k) (e : Bool) :
    DependsOn ((treeEvent i e).indicator (1 : ((Fin k → Bool) → Bool) → ℝ)) {c | c i = e} := by
  intro X Y hXY
  have : X ∈ treeEvent i e ↔ Y ∈ treeEvent i e :=
    forall_congr' fun c => exists_congr fun c' => and_congr_right fun _ =>
      and_congr_right fun h => by rw [hXY c' h]
  by_cases hX : X ∈ treeEvent i e
  · simp [hX, this.1 hX]
  · have hY : Y ∉ treeEvent i e := fun h => hX (this.2 h)
    simp [hX, hY]

/-- **A law on the tower from `2 ^ k` fair bits**: every point of the tower has positive mass, and
on every level the two up-sets above the points of this level are independent, with
probabilities strictly between `0` and `1`. -/
theorem exists_law_tower (k : ℕ) : ∃ f : ((Fin k → Bool) → Bool) → Tower k, Monotone f ∧
    (∀ v, 0 < readingLaw (fun _ => 1 / 2) f v) ∧
    (∀ i, setCov (readingLaw (fun _ => 1 / 2) f) (sideSet i false) (sideSet i true) = 0) ∧
    ∀ i e, ∑ v ∈ sideSet i e, readingLaw (fun _ => 1 / 2) f v ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  obtain ⟨F, hF, hFs⟩ := Tower.exists_monotone_side_le_iff (isUpperSet_treeEvent (k := k))
    fun i j hij e e' => treeEvent_subset hij e e'
  have hp : FullSupport fun _ : Fin k → Bool => (1 / 2 : ℝ) := fun _ => by norm_num
  have hpre : ∀ i e, F ⁻¹' (sideSet i e : Set (Tower k)) = treeEvent i e := fun i e => by
    ext X
    simp [hFs]
  -- every point of the tower is taken
  have hval : ∀ v, ∃ X, F X = v := fun v => by
    -- it is enough to find a word that lies in the right events
    suffices h : ∃ X : (Fin k → Bool) → Bool, ∀ i e, Tower.side i e ≤ v ↔ X ∈ treeEvent i e by
      obtain ⟨X, hX⟩ := h
      exact ⟨X, le_antisymm (Tower.le_iff_forall_side.2 fun i e h => (hX i e).2 ((hFs X i e).1 h))
        (Tower.le_iff_forall_side.2 fun i e h => (hFs X i e).2 ((hX i e).1 h))⟩
    rcases v with ⟨m, hm⟩ | ⟨i, e⟩
    · -- both events of the level below `node m` occur, and none of the next level
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · refine ⟨fun _ => false, fun i e => iff_of_false (fun h => ?_) fun h => ?_⟩
        · exact absurd (Tower.side_le_node_iff.1 h) (Nat.not_lt_zero _)
        · obtain ⟨c', -, -, h⟩ := h fun _ => false
          exact Bool.false_ne_true h
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hm) with rfl | hmk
      · refine ⟨fun _ => true, fun i e => iff_of_true (Tower.side_le_node_iff.2 i.isLt)
          fun c => ⟨update c i e, fun j hj => update_of_ne hj.ne _ _, update_self _ _ _, rfl⟩⟩
      · have hk0 : 0 < k := hm0.trans hmk
        refine ⟨fun c => c ⟨m, hmk⟩ == c ⟨0, hk0⟩, fun i e => ?_⟩
        rw [Tower.side_le_node_iff]
        constructor
        · intro him c
          -- a string with the direction `e` at the level `i` and equal bits `0` and `m`
          let c₁ := update c i e
          refine ⟨update c₁ ⟨m, hmk⟩ (c₁ ⟨0, hk0⟩), fun j hj => ?_, ?_, ?_⟩
          · rw [update_of_ne (Fin.ne_of_lt (hj.trans (Fin.lt_def.2 him)))]
            exact update_of_ne hj.ne _ _
          · rw [update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 him))]
            exact update_self _ _ _
          · have : (⟨0, hk0⟩ : Fin k) ≠ ⟨m, hmk⟩ := fun h => hm0.ne (Fin.ext_iff.1 h)
            simp [update_of_ne this]
        · intro h
          by_contra! him
          have h' : (fun c : Fin k → Bool => c ⟨m, hmk⟩ == c ⟨0, hk0⟩) ∈
              treeEvent (⟨m, hmk⟩ : Fin k) e := by
            rcases Nat.eq_or_lt_of_le him with he | hlt
            · obtain rfl : (⟨m, hmk⟩ : Fin k) = i := Fin.ext he
              exact h
            · exact treeEvent_subset (Fin.lt_def.2 hlt) e e h
          obtain ⟨c', h1, h2, h3⟩ := h' fun _ => !e
          have h4 := h1 ⟨0, hk0⟩ (Fin.lt_def.2 hm0)
          rw [beq_iff_eq, h2, h4] at h3
          cases e <;> simp at h3
    · -- the bits of the strings with the direction `e` at the level `i`
      refine ⟨fun c => c i == e, fun j e' => ?_⟩
      rw [Tower.side_le_side_iff]
      constructor
      · rintro (h | ⟨rfl, rfl⟩) c
        · refine ⟨update (update c j e') i e, fun l hl => ?_, ?_, by simp⟩
          · rw [update_of_ne (hl.trans h).ne, update_of_ne hl.ne]
          · rw [update_of_ne h.ne, update_self]
        · exact ⟨update c j e', fun l hl => update_of_ne hl.ne _ _, update_self _ _ _, by simp⟩
      · intro h
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact Or.inl hji
        · obtain ⟨c', -, h2, h3⟩ := h fun _ => false
          rw [beq_iff_eq, h2] at h3
          exact Or.inr ⟨rfl, h3⟩
        · obtain ⟨c', -, h2, h3⟩ := treeEvent_subset hij e' (!e) h fun _ => false
          rw [beq_iff_eq, h2] at h3
          cases e <;> simp at h3
  have hmass : ∀ v, 0 < readingLaw (fun _ : Fin k → Bool => (1 / 2 : ℝ)) F v := fun v => by
    obtain ⟨X, hX⟩ := hval v
    exact bernExp_pos hp (fun x => by split_ifs <;> norm_num) (x₀ := X) (by simp [hX])
  refine ⟨F, hF, hmass, fun i => ?_, fun i e => ?_⟩
  · rw [setCov_readingLaw, hpre, hpre]
    exact bernCov_eq_zero_of_dependsOn _ (Set.disjoint_left.2 fun c h h' => by
      rw [Set.mem_ofPred_eq] at h h'
      exact Bool.false_ne_true (h.symm.trans h')) (dependsOn_treeEvent i false)
      (dependsOn_treeEvent i true)
  · have hs : ∑ v, readingLaw (fun _ : Fin k → Bool => (1 / 2 : ℝ)) F v = 1 := by
      have h := sum_readingLaw_mul (fun _ : Fin k → Bool => (1 / 2 : ℝ)) F fun _ => 1
      simpa [bernExp_const] using h
    refine ⟨sum_pos (fun v _ => hmass v) ⟨.side i e, by simp⟩, ?_⟩
    refine lt_of_lt_of_eq ?_ hs
    rw [← sum_add_sum_compl (sideSet i e)]
    exact lt_add_of_pos_right _ (sum_pos (fun v _ => hmass v) ⟨.side i (!e),
      mem_compl.2 fun h => by
        rcases Tower.side_le_side_iff.1 (mem_sideSet.1 h) with h | ⟨-, h⟩
        · exact lt_irrefl i h
        · cases e <;> simp at h⟩)

/-! ### A robust law -/

/-- The covariance of two up-sets under a mixture with the least and the greatest point: algebra. -/
private theorem cov_mixture_pos {ε a b c : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : a * b ≤ c) :
    0 < ε / 2 + (1 - ε) * c - (ε / 2 + (1 - ε) * a) * (ε / 2 + (1 - ε) * b) := by
  have h2 : a + b - 2 * (a * b) ≤ 1 := by
    linarith [mul_nonneg ha.1 hb.1, mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h0.le (sub_pos.2 h1).le)
  have h4 := mul_le_mul_of_nonneg_left hc (sub_pos.2 h1).le
  have h5 := mul_pos h0 h0
  linarith

/-- **Towers need many bits, robustly.** For every `k ≥ 1` there is a law on the tower of `k`
diamonds with positive mass at every point, under which any two up-sets other than `∅` and the whole
tower have positive covariance, that comes from `2 ^ k + 2` independent bits and not from fewer than
`2 ^ k`. -/
theorem exists_robust_law_tower (hk : 0 < k) :
    ∃ ν ∈ finiteImageLawsDim (Tower k) (2 ^ k + 2), (∀ v, 0 < ν v) ∧
      (∀ U V : Finset (Tower k), IsUpperSet (U : Set (Tower k)) → IsUpperSet (V : Set (Tower k)) →
        U ≠ ∅ → U ≠ univ → V ≠ ∅ → V ≠ univ → 0 < setCov ν U V) ∧
      ∀ m < 2 ^ k, ν ∉ finiteImageLawsDim (Tower k) m := by
  classical
  obtain ⟨f, hf, hpos, hind, hprob⟩ := exists_law_tower k
  set p : (Fin k → Bool) → ℝ := fun _ => 1 / 2
  have hp : IsBias p := fun _ => by norm_num
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  set ν₀ := readingLaw p f with hν₀
  have hν₀mem : ν₀ ∈ finiteImageLawsDim (Tower k) (2 ^ k) :=
    readingLaw_mem_finiteImageLawsDim hp hf hcard.le
  have hν₀s := finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hp hf)
  have hν₀a := isAssociated_of_mem_closure (subset_closure (readingLaw_mem_finiteImageLaws hp hf))
  -- fewer bits do not give `ν₀`
  have hnot : ν₀ ∉ finiteImageLawsDim (Tower k) (2 ^ k - 1) := fun h => by
    obtain ⟨q, g, hq, hg, he⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 h
    have := two_pow_le_card_of_independent_levels hk hq hg (by rw [← he]; exact hind)
      (by rw [← he]; exact fun i e => (hprob i e).1) (by rw [← he]; exact fun i e => (hprob i e).2)
    have h2 := this.trans (card_filter_le _ _)
    rw [card_univ, Fintype.card_fin] at h2
    have := Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero)
    omega
  -- the least and the greatest point
  let b : Tower k := .node 0
  let w : Tower k := .node (Fin.last k)
  have hb : ∀ v, b ≤ v := fun v => Tower.le_iff_forall_side.2 fun i e h =>
    absurd (Tower.side_le_node_iff.1 h) (Nat.not_lt_zero _)
  have hw : ∀ v, v ≤ w := fun v => Tower.le_iff_forall_side.2 fun i e _ =>
    Tower.side_le_node_iff.2 i.isLt
  have hbw : b ≠ w := fun h => by
    have := Fin.ext_iff.1 (Tower.node.inj h)
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  let μ : ℝ → Tower k → ℝ := fun ε v =>
    ε / 2 * (if w = v then 1 else 0) + ε / 2 * (if b = v then 1 else 0) + (1 - ε) * ν₀ v
  have hμc : Continuous μ := continuous_pi fun v => by
    dsimp only [μ]
    fun_prop
  -- a small amount of the two extreme points keeps the law away from the laws of few bits
  obtain ⟨ε, h0, h1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      μ ε ∉ finiteImageLawsDim (Tower k) (2 ^ k - 1) := by
    have hopen : IsOpen {ε | μ ε ∉ finiteImageLawsDim (Tower k) (2 ^ k - 1)} :=
      (isCompact_finiteImageLawsDim _ _).isClosed.isOpen_compl.preimage hμc
    have hmem : (0 : ℝ) ∈ {ε | μ ε ∉ finiteImageLawsDim (Tower k) (2 ^ k - 1)} := by
      have : μ 0 = ν₀ := funext fun v => by simp [μ]
      rwa [Set.mem_ofPred_eq, this]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
    refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨μ ε, ?_, fun v => ?_, fun U V hU hV hU0 hU1 hV0 hV1 => ?_, fun m hm h =>
    hε (finiteImageLawsDim_mono _ (by omega) h)⟩
  · -- two more bits: a main switch and an override
    have hq : 0 < 1 - ε / 2 := by linarith
    have h2 := mixture_mem_finiteImageLawsDim hp (f := fun _ => b) (g := f) monotone_const hf
      (fun x => hb _) (q := (1 - ε) / (1 - ε / 2))
      ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).2 (by linarith)⟩ hcard.le
    obtain ⟨q, g, hq', hg, he⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 h2
    have h3 := mixture_mem_finiteImageLawsDim hq' (f := g) (g := fun _ => w) hg monotone_const
      (fun x => hw _) (q := ε / 2) ⟨by linarith, by linarith⟩ (Fintype.card_fin _).le
    convert h3 using 1
    funext v
    have h5 : (1 - ε / 2) * ((1 - ε) / (1 - ε / 2)) = 1 - ε := mul_div_cancel₀ _ hq.ne'
    rw [← he, readingLaw_const, readingLaw_const]
    simp only [μ]
    linear_combination ((if b = v then 1 else 0) - ν₀ v) * h5
  · have h2 : ∀ u : Tower k, 0 ≤ ε / 2 * (if u = v then 1 else 0) := fun u =>
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    exact add_pos_of_nonneg_of_pos (add_nonneg (h2 w) (h2 b)) (mul_pos (sub_pos.2 h1) (hpos v))
  · -- a nontrivial up-set contains the greatest point and not the least one
    have hmass : ∀ C : Finset (Tower k), IsUpperSet (C : Set (Tower k)) → C ≠ ∅ → C ≠ univ →
        w ∈ C ∧ b ∉ C := fun C hC h0 h1 => by
      obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.1 h0
      exact ⟨hC (hw v) hv, fun h => h1 (eq_univ_of_forall fun v => hC (hb v) h)⟩
    have hsum : ∀ C : Finset (Tower k), w ∈ C → b ∉ C →
        ∑ v ∈ C, μ ε v = ε / 2 + (1 - ε) * ∑ v ∈ C, ν₀ v := fun C hwC hbC => by
      simp only [μ, sum_add_distrib, ← mul_sum, sum_ite_eq, hwC, hbC, ite_true, ite_false]
      ring
    obtain ⟨hwU, hbU⟩ := hmass U hU hU0 hU1
    obtain ⟨hwV, hbV⟩ := hmass V hV hV0 hV1
    have hm : ∀ C : Finset (Tower k), 0 ≤ ∑ v ∈ C, ν₀ v ∧ ∑ v ∈ C, ν₀ v ≤ 1 := fun C =>
      ⟨sum_nonneg fun v _ => hν₀s.1 v,
        hν₀s.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ C) fun v _ _ => hν₀s.1 v⟩
    rw [setCov, hsum U hwU hbU, hsum V hwV hbV, hsum _ (mem_inter.2 ⟨hwU, hwV⟩)
      fun h => hbU (mem_inter.1 h).1]
    exact cov_mixture_pos h0 h1 (hm U) (hm V) (sub_nonneg.1 (hν₀a hU hV))

end PosetLaws.Laws
