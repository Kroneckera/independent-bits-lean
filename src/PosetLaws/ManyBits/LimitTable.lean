/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.OpenBits
public import PosetLaws.ManyBits.Production

/-!
# The comparison table in the limit

Let `X` be a production of the laws of `n` names for arbitrarily small `p`. A *symbol* of type `i`
is a configuration of the block of `i` with positive mass (`Production.Symbol`). If the bits of two
blocks show two symbols `a` and `b`, and all other bits are off, then the map shows a sign between
the two types (`Production.exists_shows`), and only one, because two signs need three names. This is
the comparison of `a` and `b` (`Production.sign`). With the masses, divided by `n`, as probabilities
we obtain a comparison table (`Production.table`).

* Its pattern has the same law as in the standard table of size `n`
  (`Production.patternProb_table`): a pattern of three symbols shows up in the report, and for the
  names this has a known probability.
* No leap is more probable than in the standard table (`Production.twoChoiceProb_table_le`). By
  Harris' inequality in the block of type `i` a single choice shows the signs of two independent
  choices with at least the product of the two probabilities, and a report that shows a leap needs
  two names of type `i`.

So the table is the standard table, up to equivalent symbols (`card_quotient`).

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open BernoulliCube Filter Finset Function PosetLaws.Undecidability Topology

namespace PosetLaws.ManyBits

/-- Turning the sign around exchanges the two types. -/
theorem shows_swap {y : Cube 12} {i j : Fin 3} {σ : Ordering} :
    Shows y j i σ.swap ↔ Shows y i j σ := by
  unfold Shows
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · cases σ <;> simp
  · simp [h, h.not_gt]

namespace Production

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Production n ι)

/-! ### Symbols and signs -/

/-- **A symbol of type `i`** is a configuration of the block of type `i` with positive mass. -/
abbrev Symbol (i : Fin 3) : Type _ := {z : ι → Bool // 0 < X.mass i z}

/-- There are finitely many symbols. -/
noncomputable instance (i : Fin 3) : Fintype (X.Symbol i) := Fintype.ofFinite _

variable {X}

/-- The atom of a symbol is not empty. -/
theorem Symbol.exists_mem_atom {i : Fin 3} (a : X.Symbol i) : ∃ y, y ∈ X.atom i a := by
  obtain ⟨p, hp⟩ := ((X.tendsto_mass i a).eventually_const_lt a.property).exists
  by_contra! h
  rw [Set.eq_empty_iff_forall_notMem.2 h, bernProb_empty, zero_div] at hp
  exact hp.false

/-- A symbol of type `i` has ones only in the block of type `i`. -/
theorem Symbol.part_eq {i : Fin 3} (a : X.Symbol i) : X.part i a = a := by
  obtain ⟨y, hy, -⟩ := a.exists_mem_atom
  rw [← hy]
  funext e
  unfold part
  split_ifs <;> rfl

/-- Type `i` is present when its block shows a symbol. -/
theorem Symbol.mem_presentSet {i : Fin 3} (a : X.Symbol i) : (a : ι → Bool) ∈ X.presentSet i := by
  obtain ⟨y, hy, hy'⟩ := a.exists_mem_atom
  rw [← hy, part_mem_presentSet]
  exact hy'

variable (X)

/-- The probability of an atom is at most the probability that all ones of the configuration are
present. -/
theorem atom_subset_Ici (i : Fin 3) (z : ι → Bool) : X.atom i z ⊆ Set.Ici z := fun y hy =>
  hy.1 ▸ X.part_le i y

/-- A sign between two types shows that they are present. -/
theorem present_of_shows {y : ι → Bool} {i j : Fin 3} {σ : Ordering}
    (h : Shows (X.map y) i j σ) : Present (X.map y) i := by
  obtain ⟨x, hx⟩ := X.exists_nameReport_eq y
  rw [← hx, shows_nameReport] at h
  obtain ⟨a, -, ha, -⟩ := h
  exact hx ▸ present_nameReport.2 ⟨a, ha⟩

/-- **At least one sign.** Between two symbols the map shows a sign. -/
theorem exists_shows {i j : Fin 3} (a : X.Symbol i) (b : X.Symbol j) :
    ∃ σ, Shows (X.map (a ⊔ b)) i j σ := by
  have ha : Present (X.map (a ⊔ b)) i := X.isUpperSet_presentSet i le_sup_left a.mem_presentSet
  have hb : Present (X.map (a ⊔ b)) j := X.isUpperSet_presentSet j le_sup_right b.mem_presentSet
  obtain ⟨x, hx⟩ := X.exists_nameReport_eq (a ⊔ b)
  rw [← hx, present_nameReport] at ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  simp only [← hx, shows_nameReport]
  by_cases hij : i = j
  · exact ⟨.eq, u, u, hu, hij ▸ hu, cmp_self_eq_eq u, fun _ => rfl⟩
  · exact ⟨cmp u v, u, v, hu, hv, rfl, fun h => absurd h hij⟩

/-- Two different signs between two types have a probability of order `p ^ 3`. -/
theorem eventually_bernProb_shows_le {i j : Fin 3} {σ σ' : Ordering} (hσ : σ ≠ σ') :
    ∀ᶠ p in X.small, bernProb (X.bias p) {y | Shows (X.map y) i j σ ∧ Shows (X.map y) i j σ'} ≤
      (3 * n).choose 3 * p ^ 3 := by
  filter_upwards [X.eventually_bernProb_eq, X.eventually_mem_Ioo] with p hp h0
  have h0' : 0 ≤ p ∧ p ≤ 1 := ⟨h0.1.le, h0.2.le⟩
  rw [hp fun v => Shows v i j σ ∧ Shows v i j σ']
  refine (bernProb_mono (fun _ => h0') fun x hx => ?_).trans
    ((bernProb_le_card_le h0' 3).trans_eq (by simp))
  exact three_le_card_of_shows hσ hx.1 hx.2

/-- **The sign between two symbols**: the one that the map shows when the two blocks show the
symbols and all other bits are off. -/
noncomputable def sign (i j : Fin 3) (a : X.Symbol i) (b : X.Symbol j) : Ordering :=
  (X.exists_shows a b).choose

/-- The map shows the sign between two symbols. -/
theorem shows_sign {i j : Fin 3} (a : X.Symbol i) (b : X.Symbol j) :
    Shows (X.map (a ⊔ b)) i j (X.sign i j a b) :=
  (X.exists_shows a b).choose_spec

/-- The map shows the sign between two symbols also when more bits are on. -/
theorem shows_sign_of_le {i j : Fin 3} {a : X.Symbol i} {b : X.Symbol j} {y : ι → Bool}
    (ha : (a : ι → Bool) ≤ y) (hb : (b : ι → Bool) ≤ y) : Shows (X.map y) i j (X.sign i j a b) :=
  (X.shows_sign a b).mono (X.monotone_map (sup_le ha hb))

/-- The masses of the symbols of a type add up to `n`. -/
theorem sum_symbol_mass (i : Fin 3) : ∑ a : X.Symbol i, X.mass i a = n := by
  classical
  rw [← X.sum_mass i, ← sum_filter_of_ne (s := univ) (p := fun z => 0 < X.mass i z)
    fun z _ hz => (X.mass_nonneg i z).lt_of_ne' hz]
  exact (sum_subtype _ (fun z => by simp) fun z => X.mass i z).symm

/-! ### The pattern -/

/-- The signs between three symbols. -/
noncomputable def signs (x : ∀ i, X.Symbol i) : Pattern := fun i j => X.sign i j (x i) (x j)

variable [NeZero n]

/-- **The pattern is at most as frequent as for the names.** -/
theorem sum_prod_mass_le (s : Pattern) :
    (∑ x : ∀ i, X.Symbol i, if X.signs x = s then ∏ l, X.mass l (x l) else 0) ≤
      n ^ 3 * (standardTable n).patternProb s := by
  have hlim : Tendsto (fun p => (∑ x : ∀ i, X.Symbol i, if X.signs x = s then
      ∏ l, bernProb (X.bias p) (X.atom l (x l)) else 0) / p ^ 3) X.small
      (𝓝 (∑ x : ∀ i, X.Symbol i, if X.signs x = s then ∏ l, X.mass l (x l) else 0)) := by
    have h (x : ∀ i, X.Symbol i) : Tendsto (fun p => if X.signs x = s then
        ∏ l, bernProb (X.bias p) (X.atom l (x l)) / p else 0) X.small
        (𝓝 (if X.signs x = s then ∏ l, X.mass l (x l) else 0)) := by
      split_ifs
      exacts [tendsto_finsetProd _ fun l _ => X.tendsto_mass l (x l), tendsto_const_nhds]
    refine (tendsto_finsetSum univ fun x _ => h x).congr fun p => ?_
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    · rw [zero_div]
  refine X.le_of_tendsto_div_pow hlim (C := (3 * n).choose 4) ?_
  filter_upwards [X.eventually_bernProb_eq, X.eventually_mem_Ioo, X.fullSupport] with p hp h0 hq
  refine le_trans ?_ (bernProb_shows_le ⟨h0.1.le, h0.2.le⟩ s)
  rw [← hp fun v => ∀ i j, Shows v i j (s i j), ← sum_filter]
  -- three symbols with the pattern `s` show this pattern in the report
  rw [sum_congr rfl fun x _ => (X.bernProb_iInter (X.bias p) fun l =>
    X.dependsOn_atom l (x l)).symm]
  refine sum_bernProb_le_of_pairwiseDisjoint hq.isBias (fun x _ x' _ hx => ?_) fun x hx y hy => ?_
  · refine Set.disjoint_left.2 fun y hy hy' => hx (funext fun l => Subtype.ext ?_)
    exact (Set.mem_iInter.1 hy l).1.symm.trans (Set.mem_iInter.1 hy' l).1
  · intro i j
    rw [← (mem_filter.1 hx).2]
    exact X.shows_sign_of_le (X.atom_subset_Ici i _ (Set.mem_iInter.1 hy i))
      (X.atom_subset_Ici j _ (Set.mem_iInter.1 hy j))

/-- **The pattern is as frequent as for the names**, because the probabilities of all patterns add
up to one on both sides. -/
theorem sum_prod_mass_eq (s : Pattern) :
    (∑ x : ∀ i, X.Symbol i, if X.signs x = s then ∏ l, X.mass l (x l) else 0) =
      n ^ 3 * (standardTable n).patternProb s := by
  refine (sum_eq_sum_iff_of_le fun s _ => X.sum_prod_mass_le s).1 ?_ s (mem_univ s)
  have h : ∑ s, (standardTable n).patternProb s = 1 := by
    simpa [ComparisonTable.exp_const] using
      ((standardTable n).exp_comp_pattern fun _ => 1).symm
  rw [sum_comm, ← mul_sum, h, mul_one]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum fun l (a : X.Symbol l) => X.mass l a]
  simp [X.sum_symbol_mass]

/-- **The comparison table in the limit**: the symbols of the three types, with their masses divided
by `n` as probabilities, and with the signs that the map shows. -/
noncomputable def table : ComparisonTable X.Symbol where
  weight i a := X.mass i a / n
  weight_pos i a := div_pos a.property (Nat.cast_pos.2 (NeZero.pos n))
  sum_weight i := by rw [← sum_div, X.sum_symbol_mass, div_self (NeZero.ne _)]
  sign := X.sign
  consistent x := by
    -- the pattern has positive probability, so it occurs in the standard table
    have h : 0 < ∑ x' : ∀ i, X.Symbol i, if X.signs x' = X.signs x then
        ∏ l, X.mass l (x' l) else 0 := by
      refine sum_pos' (fun x' _ => ?_) ⟨x, mem_univ x, ?_⟩
      · split_ifs
        exacts [(prod_pos fun l _ => (x' l).property).le, le_rfl]
      · rw [ite_eq_left rfl]
        exact prod_pos fun l _ => (x l).property
    rw [X.sum_prod_mass_eq] at h
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h.ne')
    obtain ⟨r, hr⟩ := (standardTable n).consistent a
    have ha : (standardTable n).pattern a = X.signs x := by
      by_contra h
      exact ha (ite_eq_right h)
    exact ⟨r, fun i j => (congrFun₂ ha i j).symm.trans (hr i j)⟩

/-- **Same patterns.** The pattern of the table has the same law as in the standard table. -/
theorem patternProb_table (s : Pattern) :
    X.table.patternProb s = (standardTable n).patternProb s := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have h : X.table.patternProb s = (∑ x : ∀ i, X.Symbol i, if X.signs x = s then
      ∏ l, X.mass l (x l) else 0) / n ^ 3 := by
    rw [ComparisonTable.patternProb, sum_div]
    refine sum_congr rfl fun x _ => ?_
    have : X.table.pattern x = X.signs x := rfl
    rw [this, ite_div, zero_div, ComparisonTable.prob]
    simp only [table, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [h, X.sum_prod_mass_eq, mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]

/-! ### Leaps -/

/-- A sum over all choices of three symbols, sorted by the symbols of the other two types: the
symbol of type `i` is first set to `d` and then summed over. -/
private theorem sum_eq_sum_filter_update {𝒳 : Fin 3 → Type*} [∀ i, Fintype (𝒳 i)]
    [∀ i, DecidableEq (𝒳 i)] (i : Fin 3) (d : 𝒳 i) (G : (∀ i, 𝒳 i) → ℝ) :
    ∑ x, G x = ∑ x ∈ {x : ∀ i, 𝒳 i | x i = d}, ∑ b, G (update x i b) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (update x i d, x i)) (fun z _ => update z.1 i z.2) (by simp) (by simp)
    (by simp) (fun z hz => ?_) (by simp)
  have : z.1 i = d := by simpa using hz
  simp [← this]

/-- If the map shows the signs of a pattern `s` between type `i` and the other two types, and the
other two types show symbols with the pattern `s`, then the map shows all signs of `s`. -/
theorem shows_of_forall_ne {i : Fin 3} {x : ∀ l, X.Symbol l} {s : Pattern} (hs : X.signs x = s)
    {y : ι → Bool} (hy : ∀ l ≠ i, (x l : ι → Bool) ≤ y)
    (h : ∀ l ≠ i, Shows (X.map y) i l (s i l)) : ∀ j l, Shows (X.map y) j l (s j l) := by
  have hsw (j l : Fin 3) : s l j = (s j l).swap := by
    rw [← hs]
    exact X.table.pattern_swap x j l
  intro j l
  by_cases hj : j = i <;> by_cases hl : l = i
  · subst hj hl
    obtain ⟨m, hm⟩ := exists_ne l
    have h₁ : s l l = .eq := by
      have := hsw l l
      revert this
      cases s l l <;> simp
    rw [h₁]
    simpa [Shows] using X.present_of_shows (h m hm)
  · exact hj ▸ h l hl
  · subst hl
    rw [hsw l j]
    exact shows_swap.2 (h j hj)
  · rw [← hs]
    exact X.shows_sign_of_le (hy j hj) (hy l hl)

/-- The event that the configuration of the block of type `i` shows the signs of `s` against the
symbols of the other two types. -/
def signSet (i : Fin 3) (x : ∀ l, X.Symbol l) (s : Pattern) : Set (ι → Bool) :=
  {y | ∀ l ≠ i, Shows (X.map (X.part i y ⊔ x l)) i l (s i l)}

omit [NeZero n] in
/-- Showing signs is an increasing event. -/
theorem isUpperSet_signSet (i : Fin 3) (x : ∀ l, X.Symbol l) (s : Pattern) :
    IsUpperSet (X.signSet i x s) := fun _ _ h hy l hl =>
  (hy l hl).mono (X.monotone_map (sup_le_sup_right (X.monotone_part i h) _))

omit [NeZero n] in
/-- The event depends on the block of type `i`. -/
theorem dependsOn_signSet (i : Fin 3) (x : ∀ l, X.Symbol l) (s : Pattern) :
    DependsOn (· ∈ X.signSet i x s) (X.block i) := fun y z h => by
  simp only [signSet, Set.mem_ofPred_eq, X.dependsOn_part i h]

omit [NeZero n] in
/-- The atoms of the symbols of type `i` that have the pattern `s` with the other two symbols show
the signs of `s`. -/
theorem sum_bernProb_atom_le {q : ι → ℝ} (hq : IsBias q) (i : Fin 3) (x : ∀ l, X.Symbol l)
    (s : Pattern) :
    (∑ b, if X.signs (update x i b) = s then bernProb q (X.atom i b) else 0) ≤
      bernProb q (X.signSet i x s) := by
  rw [← sum_filter]
  refine sum_bernProb_le_of_pairwiseDisjoint hq (fun b _ b' _ hb => ?_) fun b hb y hy l hl => ?_
  · exact Set.disjoint_left.2 fun y hy hy' => hb (Subtype.ext (hy.1.symm.trans hy'.1))
  · rw [hy.1, ← (mem_filter.1 hb).2]
    have h := X.shows_sign b (x l)
    simpa [signs, update_of_ne hl] using h

omit [NeZero n] in
/-- **Harris' inequality in a block.** Fix the symbols of the other two types. For two independent
choices of a symbol of type `i` the probability of the patterns `s` and `s'`, times the probability
of the other two symbols, is at most the probability that one choice shows the signs of both
patterns. -/
theorem sum_sum_le_bernProb {q : ι → ℝ} (hq : IsBias q) (i : Fin 3) (x : ∀ l, X.Symbol l)
    (s s' : Pattern) :
    (∑ b, ∑ a, if X.signs (update x i b) = s ∧ X.signs (update x i a) = s' then
        (∏ l, bernProb q (X.atom l (update x i b l))) * bernProb q (X.atom i a) else 0) ≤
      bernProb q (X.signSet i x s ∩ X.signSet i x s' ∩ {y | ∀ l ≠ i, y ∈ X.atom l (x l)}) := by
  -- the three independent events
  let E : Fin 3 → Set (ι → Bool) :=
    update (fun l => X.atom l (x l)) i (X.signSet i x s ∩ X.signSet i x s')
  have hE (l : Fin 3) : DependsOn (· ∈ E l) (X.block l) := by
    rcases eq_or_ne l i with rfl | hl
    · simp only [E, update_self]
      exact fun y z h => congrArg₂ And (X.dependsOn_signSet l x s h) (X.dependsOn_signSet l x s' h)
    · simp only [E, update_of_ne hl]
      exact X.dependsOn_atom l (x l)
  have hEi : (⋂ l, E l) =
      X.signSet i x s ∩ X.signSet i x s' ∩ {y | ∀ l ≠ i, y ∈ X.atom l (x l)} := by
    ext y
    simp only [Set.mem_iInter, E]
    rw [forall_update_iff _ fun l (F : Set (ι → Bool)) => y ∈ F]
    rfl
  have hrest : ∏ l ∈ univ.erase i, bernProb q (E l) =
      ∏ l ∈ univ.erase i, bernProb q (X.atom l (x l)) :=
    prod_congr rfl fun l hl => by simp only [E, update_of_ne (ne_of_mem_erase hl)]
  have hprod (b : X.Symbol i) : ∏ l, bernProb q (X.atom l (update x i b l)) =
      bernProb q (X.atom i b) * ∏ l ∈ univ.erase i, bernProb q (X.atom l (x l)) := by
    rw [← mul_prod_erase univ _ (mem_univ i), update_self]
    exact congrArg _ (prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])
  rw [← hEi, X.bernProb_iInter q hE, ← mul_prod_erase univ _ (mem_univ i), hrest]
  simp only [E, update_self]
  calc (∑ b, ∑ a, if X.signs (update x i b) = s ∧ X.signs (update x i a) = s' then
        (∏ l, bernProb q (X.atom l (update x i b l))) * bernProb q (X.atom i a) else 0)
      = ((∑ b, if X.signs (update x i b) = s then bernProb q (X.atom i b) else 0) *
          ∑ a, if X.signs (update x i a) = s' then bernProb q (X.atom i a) else 0) *
            ∏ l ∈ univ.erase i, bernProb q (X.atom l (x l)) := by
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [hprod]
        by_cases h₁ : X.signs (update x i b) = s <;> by_cases h₂ : X.signs (update x i a) = s'
        · simp only [h₁, h₂, and_self, ite_true]
          ring
        all_goals simp [h₁, h₂]
    _ ≤ (bernProb q (X.signSet i x s) * bernProb q (X.signSet i x s')) *
          ∏ l ∈ univ.erase i, bernProb q (X.atom l (x l)) := by
        gcongr
        · exact prod_nonneg fun l _ => bernProb_nonneg hq _
        · exact sum_nonneg fun a _ => by split_ifs; exacts [bernProb_nonneg hq _, le_rfl]
        · exact bernProb_nonneg hq _
        · exact X.sum_bernProb_atom_le hq i x s
        · exact X.sum_bernProb_atom_le hq i x s'
    _ ≤ _ := mul_le_mul_of_nonneg_right (bernProb_mul_le_bernProb_inter hq
        (X.isUpperSet_signSet i x s) (X.isUpperSet_signSet i x s'))
        (prod_nonneg fun l _ => bernProb_nonneg hq _)

/-- Before the limit: the probability of two patterns with two independent choices of type `i` is at
most the probability that the map shows both patterns. -/
theorem sum_prod_atom_le {q : ι → ℝ} (hq : IsBias q) (i : Fin 3) (s s' : Pattern) :
    (∑ x : ∀ l, X.Symbol l, ∑ a, if X.signs x = s ∧ X.signs (update x i a) = s' then
        (∏ l, bernProb q (X.atom l (x l))) * bernProb q (X.atom i a) else 0) ≤
      bernProb q {y | (∀ j l, Shows (X.map y) j l (s j l)) ∧
        ∀ j l, Shows (X.map y) j l (s' j l)} := by
  classical
  rcases isEmpty_or_nonempty (X.Symbol i) with h | ⟨⟨d⟩⟩
  · simpa using bernProb_nonneg hq _
  rw [sum_eq_sum_filter_update i d]
  -- for fixed symbols of the other two types
  let F (x : ∀ l, X.Symbol l) : Set (ι → Bool) := {y | ((∀ j l, Shows (X.map y) j l (s j l)) ∧
    ∀ j l, Shows (X.map y) j l (s' j l)) ∧ ∀ l ≠ i, y ∈ X.atom l (x l)}
  refine le_trans (sum_le_sum fun x _ => ?_)
    (sum_bernProb_le_of_pairwiseDisjoint (F := F) hq (fun x hx x' hx' hne => ?_)
      fun x _ y hy => hy.1)
  · by_cases hb : ∃ b, X.signs (update x i b) = s
    · by_cases ha : ∃ a, X.signs (update x i a) = s'
      · obtain ⟨b, hb⟩ := hb
        obtain ⟨a, ha⟩ := ha
        simp only [update_idem]
        refine (X.sum_sum_le_bernProb hq i x s s').trans (bernProb_mono hq ?_)
        rintro y ⟨⟨hy, hy'⟩, hyx⟩
        have hle (l : Fin 3) (hl : l ≠ i) : (x l : ι → Bool) ≤ y :=
          X.atom_subset_Ici l _ (hyx l hl)
        have key {s : Pattern} {b : X.Symbol i} (hb : X.signs (update x i b) = s)
            (hy : y ∈ X.signSet i x s) : ∀ j l, Shows (X.map y) j l (s j l) :=
          X.shows_of_forall_ne hb (fun l hl => by rw [update_of_ne hl]; exact hle l hl)
            fun l hl => (hy l hl).mono (X.monotone_map (sup_le (X.part_le i y) (hle l hl)))
        exact ⟨⟨key hb hy, key ha hy'⟩, hyx⟩
      · push Not at ha
        simpa [ha] using bernProb_nonneg hq _
    · push Not at hb
      simpa [hb] using bernProb_nonneg hq _
  · refine Set.disjoint_left.2 fun y hy hy' => hne (funext fun l => ?_)
    rcases eq_or_ne l i with rfl | hl
    · rw [(mem_filter.1 hx).2, (mem_filter.1 hx').2]
    · exact Subtype.ext ((hy.2 l hl).1.symm.trans (hy'.2 l hl).1)

/-- **Leaps are not too frequent.** No leap is more probable in the table than in the standard
table. -/
theorem twoChoiceProb_table_le {i : Fin 3} {s s' : Pattern} (hleap : IsLeap i s s') :
    X.table.twoChoiceProb i s s' ≤ (standardTable n).twoChoiceProb i s s' := by
  by_cases h : ∃ x a, X.signs x = s ∧ X.signs (update x i a) = s'
  swap
  · push Not at h
    have h₀ : X.table.twoChoiceProb i s s' = 0 :=
      sum_eq_zero fun x _ => sum_eq_zero fun a _ => ite_eq_right fun hx => h x a hx.1 hx.2
    rw [h₀]
    refine sum_nonneg fun x _ => sum_nonneg fun a _ => ?_
    split_ifs
    exacts [mul_nonneg ((standardTable n).prob_pos x).le ((standardTable n).weight_pos i a).le,
      le_rfl]
  obtain ⟨x₀, a₀, hx₀, ha₀⟩ := h
  -- the probability before the limit, divided by `p ^ 4`
  have hlim : Tendsto (fun p => (∑ x : ∀ l, X.Symbol l, ∑ a, if X.signs x = s ∧
      X.signs (update x i a) = s' then (∏ l, bernProb (X.bias p) (X.atom l (x l))) *
        bernProb (X.bias p) (X.atom i a) else 0) / p ^ 4) X.small
      (𝓝 (∑ x : ∀ l, X.Symbol l, ∑ a, if X.signs x = s ∧ X.signs (update x i a) = s' then
        (∏ l, X.mass l (x l)) * X.mass i a else 0)) := by
    have h (x : ∀ l, X.Symbol l) (a : X.Symbol i) : Tendsto (fun p => if X.signs x = s ∧
        X.signs (update x i a) = s' then (∏ l, bernProb (X.bias p) (X.atom l (x l)) / p) *
          (bernProb (X.bias p) (X.atom i a) / p) else 0) X.small
        (𝓝 (if X.signs x = s ∧ X.signs (update x i a) = s' then
          (∏ l, X.mass l (x l)) * X.mass i a else 0)) := by
      split_ifs
      exacts [(tendsto_finsetProd _ fun l _ => X.tendsto_mass l (x l)).mul (X.tendsto_mass i a),
        tendsto_const_nhds]
    refine (tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun a _ => h x a).congr
      fun p => ?_
    simp only [sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_div_comm, ← pow_succ]
    · rw [zero_div]
  have hle := X.le_of_tendsto_div_pow hlim (c := n ^ 4 * (standardTable n).twoChoiceProb i s s')
    (C := (3 * n).choose 5) (by
      filter_upwards [X.eventually_bernProb_eq, X.eventually_mem_Ioo, X.fullSupport] with p hp h0 hq
      refine le_trans (X.sum_prod_atom_le hq.isBias i s s') ?_
      rw [hp fun v => (∀ j l, Shows v j l (s j l)) ∧ ∀ j l, Shows v j l (s' j l)]
      exact bernProb_shows_leap_le ⟨h0.1.le, h0.2.le⟩ hleap (hx₀ ▸ X.table.pattern_swap x₀)
        (ha₀ ▸ X.table.pattern_swap _))
  have hn : (0 : ℝ) < n ^ 4 := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) 4
  have h : X.table.twoChoiceProb i s s' = (∑ x : ∀ l, X.Symbol l, ∑ a, if X.signs x = s ∧
      X.signs (update x i a) = s' then (∏ l, X.mass l (x l)) * X.mass i a else 0) / n ^ 4 := by
    simp only [ComparisonTable.twoChoiceProb, sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    have hs (x : ∀ l, X.Symbol l) : X.table.pattern x = X.signs x := rfl
    rw [hs, hs, ite_div, zero_div, ComparisonTable.prob]
    simp only [table, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_div_comm,
      ← pow_succ]
  rw [h, div_le_iff₀' hn]
  exact hle

end Production

end PosetLaws.ManyBits
