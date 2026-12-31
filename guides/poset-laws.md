# Reading Guide: PosetLaws

Let $`X_1,\dots,X_m`$ be independent Bernoulli variables with any parameters, and let $`f`$ be an increasing map of $`(X_1,\dots,X_m)`$ into a finite poset $`P`$. This library proves theorems about the laws of $`f(X_1,\dots,X_m)`$: which laws on $`P`$ are of this form, how many inputs they need, which inequalities they satisfy, and which questions about them an algorithm can decide.

**Status.** The proofs are machine-checked, without `sorry`. For background see the book *Monotone Functions of Independent Bits* ([REFERENCES.md](poset-laws-references.md)).

## 1. Where to start

| § | subject | main theorems |
|---|---|---|
| 2, 3 | the star $`M_k`$: a bottom, $`k`$ incomparable points, a top. For $`k=3`$ the laws are exactly a region $`I_3`$; inequalities for every $`k`$ | `M3.finiteImageLaws_three`, `M3.finiteImageLawsDim_three_four`, `Mk.H_nonneg_of_mem_closure`, `Mk.e_three_le_max_mul_H_of_mem_closure`, `Mk.e_three_eq_max_mul_H_iff` |
| 4 | all finite posets: when Harris' inequality is the only condition, towers, laws that need many inputs | `Laws.tfae_associated_isImageLaw`, `Laws.exists_robust_law_tower`, `ManyBits.exists_generic_cube` |
| 5 | conventions and glossary | |
| 6 | quadratic inequalities for the laws on a cube of $`34`$ bits are undecidable; an algorithm turns every equation into such an inequality | `Undecidability.cubeEquationReduction`, `Undecidability.quadraticValidityNotRE` |
| 7 | the closure of the set of laws is a computable compact set | `Undecidability.fairBudget`, `Undecidability.closureComputablyCompact` |
| 8, 9 | membership of a rational law: computably enumerable, and decidable for a given number of inputs | `Undecidability.finiteMembershipRE`, `Undecidability.finiteMembershipDimDecidable` |
| 10 | inequalities between moments of increasing functions, partition polynomials | `Undecidability.partitionEquationReduction`, `Undecidability.partitionValidityUndecidable` |
| 11 | one quadratic that reads all partial computable functions | `Undecidability.fixedQuadraticReaderFiftyFive` |
| 12 | Sahi's inequality for three functions, with a quarter of the Harris slack, and many cases of the inequality itself | `Sahi.neg_third_mul_cov_le_sahiThree`, `Sahi.sahiThree_indicator_nonneg_of_pattern` |
| 13 | Sahi's functionals for any number of functions | `Sahi.sahiPower_nonneg`, `Sahi.sahiPower_four_nonneg`, `Sahi.sahi_indicator_anti`, `Sahi.sahiSum_nonneg_of_closed` |

Names are in the namespace `PosetLaws`. The sections do not have to be read in order: §3 uses only §2; §4 uses §2.3 and §3.15; §§6–11 are one block; §12 and §13 stand alone.

To trust a result, read three things.

1. **The statement.** `Challenge.lean` (`PosetLawsChallenge.lean` in the unified `independent-bits-lean` package) states the main theorems with `sorry` in place of the proofs and imports only modules without these proofs. Its docstring lists the modules that hold the definitions, the trust base. The first of them is `src/PosetLaws/ImageLaws.lean`, which imports only Mathlib: the posets `Mk k`, the set `finiteImageLaws P` of the laws, the set `finiteImageLawsDim P m` of the laws of $`m`$ inputs, the simplex, the quantities `e`, `H`, `u`, `Q`, and the region `regionI k`.
2. **The axioms.** `lake env lean scripts/PrintAxioms.lean` runs `#print axioms` on the challenge theorems and on `Mk.regionI_two` and `Mk.regionI_three`. Each line shows only `propext`, `Classical.choice` and `Quot.sound`.
3. **The comparison.** `comparator.json` (`comparator-poset-laws.json` in the unified package) sets up the tool Comparator to check that the theorems of the library have the statements of `Challenge.lean`, use only these three axioms, and are accepted by independent checkers (`README.md`, Checks).

Points worth checking in `ImageLaws.lean`:

- `finiteImageLawsDim P m` asks for biases `p : Fin m → unitInterval`, a map `f : (Fin m → Bool) → P` that is `Monotone` for the coordinatewise order with `false < true`, a probability space `Ω : Type`, random variables `X i` that are independent (`iIndepFun`) with laws `Ber(true, false, p i)`, and $`\nu(v)=\mu\lbrace f(X)=v\rbrace`$ for every $`v`$. `finiteImageLaws P` asks for the same with some $`m\ge0`$, so it is the union of the sets `finiteImageLawsDim P m` (`finiteImageLaws_eq_iUnion`). The case $`m=0`$ (constant maps) is included.
- `regionI k` is stated in product form, $`\prod_i(M+a_i)\le M^{k-1}`$. For $`k=3`$ the lemma `regionI_three` rewrites it as $`a_0a_1a_2\le\max(s,w)\,H`$.
- `Q n` is defined by the explicit sum of §2.2, for every $`n\ge2`$ and every $`k`$.

## 2. The question and the answer

### 2.1 The question

Let $`P`$ be a finite poset. A law $`\nu`$ on $`P`$ is a *finite image law* if there are $`m\ge0`$, biases $`p_1,\dots,p_m\in[0,1]`$, independent $`X_i\sim\mathrm{Ber}(p_i)`$ and a monotone $`f:\lbrace0,1\rbrace^m\to P`$ with $`\nu(v)=\Pr(f(X)=v)`$ for every $`v\in P`$. Write $`\mathcal F(P)`$ for the set of these laws. Which laws are finite image laws, and which are limits of finite image laws?

Here $`P`$ is the star poset $`M_k`$, $`k\ge2`$: a bottom $`\bot`$, a top $`\top`$, and $`k`$ pairwise incomparable middle elements $`\mathsf a_0,\dots,\mathsf a_{k-1}`$ (`atom 0`, …, `atom (k-1)`) with $`\bot<\mathsf a_i<\top`$. For a law $`\nu`$ write

```math
s=\nu(\bot),\qquad w=\nu(\top),\qquad a_i=\nu(\mathsf a_i),\qquad M=\max(s,w),
```

$`e_j`$ for the $`j`$-th elementary symmetric polynomial of $`a_0,\dots,a_{k-1}`$ (`Mk.e j ν`), and $`H`$ (`Mk.H`) for

```math
H=sw-e_2.
```

On every finite image law $`H\ge0`$, for every $`k`$: this is Gladkov's inequality applied to the fibres of $`f`$ ([poset-laws-references.md](poset-laws-references.md)), proved here with its remainder in §3.15.

### 2.2 The answer for $`k=3`$

```math
\mathcal F(M_3)=\overline{\mathcal F(M_3)}=I_3=\lbrace\nu\in\Delta:\ H\ge0,\ a_0a_1a_2\le\max(s,w)\,H\rbrace,
```

where $`\Delta`$ is the probability simplex on $`M_3`$. Every law in $`I_3`$ is the law of a monotone map of four inputs (§3.2), so four inputs are always enough (`finiteImageLawsDim_three_four`). No finite image law lies outside $`I_3`$ (§3.3). Since $`I_3`$ is closed (`Mk.isClosed_regionI`), the closure is $`I_3`$ as well.

A *ladder* of inequalities gives an equivalent test for the region. Put $`u_j(s,w)=\sum_{i=0}^{j}s^iw^{j-i}`$ (`Mk.u`) and, for $`n\ge2`$, define the rung $`Q_n`$ (`Mk.Q`) by

```math
Q_n=u_{n-2}\,H-\sum_{j=3}^{\min(k,n)}u_{n-j}\,e_j,
```

the coefficient of $`t^n`$ in

```math
\frac{Ht^2-\sum_{j=3}^{k}e_jt^j}{(1-st)(1-wt)}.
```

For $`k=3`$ and $`n\ge3`$ this is $`Q_n=u_{n-2}H-u_{n-3}\,a_0a_1a_2`$; so $`Q_2=H`$, $`Q_3=(s+w)H-a_0a_1a_2`$ and $`Q_4=(s^2+sw+w^2)H-(s+w)a_0a_1a_2`$ (`Mk.Q_four_three`). The theorem `Q_nonneg_three` says that every rung is nonnegative on every finite image law of $`M_3`$. On the simplex, all rungs nonnegative implies $`\nu\in I_3`$ (§3.14).

### 2.3 Every number of colors

The middle points of $`M_k`$ are also called *colors*, and $`\bot`$, $`\top`$ the *poles*. For every $`k\ge2`$ the region `Mk.regionI k` is

```math
I_k=\Big\lbrace\nu\in\Delta:\ H\ge0,\ \prod_{i=0}^{k-1}(M+a_i)\le M^{k-1}\Big\rbrace.
```

If $`M>0`$, then $`M^{k-1}-\prod_i(M+a_i)=M^{k-2}\big(H-\sum_{j=3}^{k}e_j/M^{j-2}\big)`$ on the simplex (`Mk.pow_sub_prod_add_atom`), so the second condition says $`H\ge\sum_{j\ge3}e_j/M^{j-2}`$. It may be tested at either pole of positive mass, and it contains $`H\ge0`$ (`Mk.mem_regionI_of_prod_add_atom_le`).

**What is proved for every $`k`$** (§3.2, §3.14, §3.15):

- $`I_k\subseteq\mathcal F(M_k)`$, and $`k+1`$ inputs are enough (`Mk.regionI_subset_finiteImageLawsDim`);
- $`H\ge0`$ on the closure of $`\mathcal F(M_k)`$ (`Mk.H_nonneg_of_mem_closure`), and $`e_3\le\max(s,w)H`$ (`Mk.e_three_le_max_mul_H_of_mem_closure`);
- on the simplex, $`\nu\in I_k`$ if and only if $`Q_n(\nu)\ge0`$ for all $`n\ge2`$ (`Mk.mem_regionI_iff_forall_Q_nonneg`).

For $`k=2`$ this is the whole answer: $`I_2`$ is $`\lbrace a_0a_1\le sw\rbrace`$ (`Mk.regionI_two`), that is, $`H\ge0`$.

**What is open.** `ImageLaws.lean` states three propositions, for every $`k\ge2`$:

- `Mk.FiniteImageLawsConjecture`: $`\mathcal F(M_k)=I_k`$;
- `Mk.ClosureFiniteImageLawsConjecture`: $`\overline{\mathcal F(M_k)}=I_k`$;
- `Mk.LadderConjecture`: $`Q_n\ge0`$ on $`\mathcal F(M_k)`$ for every $`n\ge2`$.

They are equivalent (`Mk.ladderConjecture_iff_finiteImageLawsConjecture`, `Mk.closureFiniteImageLawsConjecture_iff_finiteImageLawsConjecture`). The library proves the case $`k=3`$ of all three; for $`k\ge4`$ they are open. They are definitions of type `Prop`, not theorems, so that the library holds no `sorry`.

## 3. The proof

In the counting arguments of §3, $`C`$ is a finite set and $`F:2^C\to M_k`$ is monotone for inclusion (`F : Finset C → Mk k` with `Monotone F`). A *support* is a subset $`U\subseteq C`$. A subset $`X`$ is a *bottom* if $`F(X)=\bot`$ and a *top* if $`F(X)=\top`$. Brackets $`[\,\cdot\,]`$ denote the indicator of a condition, and $`\lvert X\rvert`$ the size of a set.

### 3.1 Plan of the proof

`M3/Main` combines two arguments. First, every law in $`I_k`$ has an explicit realization
(§3.2). Conversely, for three colors the deficits of two distinct colors imply both defining
inequalities of $`I_3`$ (§3.3). The set is closed, so this also describes all limits. Finally
`Q_nonneg_three` follows from membership by the ladder criterion (§3.14). The proof for three
colors does not need the counting argument for arbitrary stars.

### 3.2 The inner inclusion

**Statement**, for every $`k`$ (`regionI_subset_finiteImageLawsDim`). Every $`\nu\in I_k`$ is the law of a monotone map of $`k+1`$ independent Bernoulli inputs.

**Proof.** Two maps are enough.

- *The bottom is the heavier pole*, $`s\ge w`$ and $`s>0`$ (`exists_readingLaw_triggerMap_eq`). The map `triggerMap` has a trigger for each color and an override: all bits off give $`\bot`$, trigger $`i`$ alone gives $`\mathsf a_i`$, everything else gives $`\top`$. Trigger $`i`$ is on with probability $`a_i/(s+a_i)`$, and the override is off with probability $`\prod_i(s+a_i)/s^{k-1}`$, which is at most $`1`$ by the definition of the region.
- *The top is the heavier pole* (`exists_readingLaw_dualTriggerMap_eq`). The map `dualTriggerMap` is the first one with heads and tails exchanged and the order of the star turned round (`Mk/Dual`): all bits on give $`\top`$, all bits except trigger $`i`$ give $`\mathsf a_i`$, everything else gives $`\bot`$.
- *Both poles are empty*: $`H\ge0`$ forces $`e_2=0`$, so $`\nu`$ is a point mass on one color (`exists_eq_single_of_poles_eq_zero`), and its trigger is always on (`exists_readingLaw_triggerMap_eq_single`).

For $`k=3`$ this gives $`F_4(M_3)=I_3`$ (`finiteImageLawsDim_three_four`), and a law lies in $`I_3`$ exactly if one of the two maps produces it (`mem_regionI_three_iff_exists_lawOf`).

**Files:** `Mk/Inner`, `Mk/Dual`, `Mk/Region`, `M3/FourBits`. **Uses:** §4.1.

### 3.3 The outer inclusion by isotonic projection

Pin deterministic inputs and write the law as $`\nu`$ of a monotone map on a full-support cube
(`Laws.exists_fullSupport_reading`). For each color $`i`$ project its indicator onto the
increasing and decreasing functions. The gaps from their caps, integrated over color $`i`$,
are nonnegative numbers $`u_i,d_i`$ (`upDeficit_nonneg`, `downDeficit_nonneg`). For three colors
`mul_add_le_upDeficit_add_downDeficit` and `upDeficit_add_downDeficit_le` give

```math
a_i H+e_3\le(w+a_i)u_i+(s+a_i)d_i,\qquad u_i+d_j\le H\quad(i\ne j).
```

Indeed, the two colors other than $`i`$ contribute their product to the first estimate
(`atom_mul_pairSum_compl_three`), and after removing two distinct colors no pair remains.
Of two colors choose $`i`$ with the smaller $`u_i`$. Then $`0\le u_i+d_i\le H`$, and the
right side of the first inequality is at most $`(\max(s,w)+a_i)H`$. Cancel $`a_i H`$.
This proves `H_nonneg_and_e_three_le_max_mul_H_three` in `Mk/Deficits` and hence
`M3.finiteImageLaws_three_subset`.

### 3.4 Laws and word counts

**Laws.** For independent bits with biases $`p`$ and $`f:\lbrace0,1\rbrace^m\to P`$ the law of $`f(X)`$ is `Laws.readingLaw p f` (§4.1),

```math
\mathrm{law}(p,f)(v)=\sum_{x:\,f(x)=v}\ \prod_{i}\big(x_ip_i+(1-x_i)(1-p_i)\big).
```

A law is a finite image law if and only if it is $`\mathrm{law}(p,f)`$ for some $`m`$, some biases in $`[0,1]`$ and some monotone $`f`$ (`Laws.mem_finiteImageLawsDim_iff_readingLaw`), and biases strictly between $`0`$ and $`1`$ are enough (`Laws.exists_fullSupport_reading`).

**Word counts.** For a word $`w=\ell_1\cdots\ell_r`$ over $`P`$ and a support $`U`$, the word count $`c_U(w)`$ (`wordCount F w U`) is the number of ordered partitions $`(X_1,\dots,X_r)`$ of $`U`$, empty parts allowed, with $`F(X_j)=\ell_j`$ for every $`j`$. It is the coefficient of $`x^U`$ in $`\prod_jP_{\ell_j}`$, where $`P_\ell=\sum_{F(X)=\ell}x^X`$ is the fibre polynomial of $`\ell`$ and $`x_e^2=0`$. Concatenation of words is subset convolution (`wordCount_append`), and $`c_U(w)`$ does not change when the letters of $`w`$ are permuted (`wordCount_perm`).

The *pair coefficient* `pairCoeff F U` is
$`h_U=c_U(\bot\top)-\sum_{i<j}c_U(\mathsf a_i\mathsf a_j)`$.
It is the dimension of a real vector space (§3.7). `Mk/Basic` equips the star with a bounded
lattice order and identifies $`e_j`$ with Mathlib's elementary symmetric polynomial of the
multiset of atom masses (`e_eq_esymm`).

**Files:** `Mk/Words`, `Mk/Basic` (order facts of $`M_k`$ and `sum_univ_mk`), `Laws/Reading` (§4.1).

### 3.5 Half-dimensional subspaces

**Half-space systems.** Let $`B`$ be a nondegenerate symmetric bilinear form on a space $`L`$ of
dimension $`4d`$. A *half-space system* is a family of $`2d`$-dimensional subspaces $`F_i`$ with
$`F_i \cap F_i^{\perp} = 0`$, and with $`F_i \cap F_j = 0`$ and $`\dim (F_i \cap F_j^{\perp}) = d`$
for $`i \ne j`$ (`IsHalfSpaceSystem`). The complements $`F_i^{\perp}`$ form such a system too
(`IsHalfSpaceSystem.orthogonal`). For every finite number of subspaces there is one with
$`d > 0`$, over every field (`exists_isHalfSpaceSystem_of_field`).

*Construction.* The off-diagonal entries of any symmetric matrix $`\varepsilon`$ can be realized by anticommutators of
operators with square zero: $`A_p^2 = 0`$ and $`A_p A_q + A_q A_p = \varepsilon_{pq}`$ for
$`p \ne q`$ (`exists_sq_eq_zero_anticommutator_eq`). A new symbol doubles the space: it acts by
$`(v, w) \mapsto (0, v)`$, and $`A_p`$ becomes
$`(v, w) \mapsto (A_p v + \varepsilon_{0p} w, -A_p w)`$. For the symbols $`a_i`$, $`b_i`$ take
$`\varepsilon = 0`$ on the pairs $`a_i, b_j`$ with $`i \ne j`$, and $`\varepsilon = 1`$ on all other
pairs. As $`(A_p - A_q)^2 = -\varepsilon_{pq}`$, the difference is invertible if
$`\varepsilon_{pq} = 1`$. One more symbol $`c`$, with anticommutator $`1`$ with each $`a_i`$ and
$`0`$ with each $`b_j`$, shows that the kernel of $`A_{a_i} - A_{b_j}`$ is half of the space for
$`i \ne j`$. Let $`P_i`$ and $`Q_i`$ be the graphs of $`A_{a_i}`$ and $`A_{b_i}`$ in
$`H = V \times V`$. In $`H^{\ast} \times H`$ with the pairing
$`\langle (f, x), (g, y) \rangle = f(y) + g(x)`$ the subspaces $`F_i = Q_i^{0} \times P_i`$ form a
half-space system with $`F_i^{\perp} = P_i^{0} \times Q_i`$ (`isHalfSpaceSystem_dualProd`), where
$`U^{0}`$ is the annihilator of $`U`$.

### 3.6 A single rank split for every bias

Fix a monotone map. The profile of two configurations counts, at each input, how many of the
two bits are one. Write $`h(\mu)`$ for the number of pole pairs of profile $`\mu`$ minus the
number of pairs of distinct colors in increasing order (`pairH`). There is a function $`r`$
on profiles with $`0\le r\le h`$ such that, under **every** bias vector $`p`$,

```math
e_3\le w\rho_p+s(H-\rho_p),\qquad \rho_p=\sum_{\mu\in\{0,1,2\}^C}r(\mu)
\prod_{i\in C}p_i^{\mu_i}(1-p_i)^{2-\mu_i}.
```

Here $`\rho_p`$ is `evalPair p r`. The order of the quantifiers in `exists_rankSplit_cubic`
matters: only this evaluation, not the choice of the coefficients, depends on the biases.
The construction uses the subspaces of §3.5 and counts dimensions separately at each profile.
`exists_rankSplit_e3Count` proves the stronger coefficient inequality before evaluation. A
nonnegative coefficient with a positive weight cannot be hidden at equality. Thus equality at
one full-support vector implies $`\min(s,w)H\le e_3\le\max(s,w)H`$ at every bias vector
(`cubicBounds_of_e_three_eq`), including those that fix an interval of the cube.

### 3.7 The real pair code

Fix a support $`U`$, valid for every $`k`$. Let $`D_0=\lbrace a\subseteq U:\ F(a)=\bot\rbrace`$ (`bots F U`). A coefficient vector $`\alpha:D_0\to\mathbb R`$ defines a function on the subsets $`Y\subseteq U`$ (`pairEval F U Y α`),

```math
p_\alpha(Y)=\sum_{a\in D_0,\ a\subseteq Y}\alpha_a.
```

A *vanishing row* is a $`Y\subseteq U`$ with $`(F(Y),F(U\setminus Y))`$ equal to $`(\bot,\bot)`$, to $`(\mathsf a_i,\bot)`$, or to $`(\mathsf a_i,\mathsf a_j)`$ with $`i<j`$ (`vanishType`, `vrows`). The *pair code* $`\mathcal P_U`$ (`pairSpace F U`) is the space of $`\alpha`$ with $`p_\alpha(Y)=0`$ at every vanishing row.

**Statement** (`finrank_pairSpace`). $`\dim\mathcal P_U=h_U`$. In particular $`h_U\ge0`$.

**Proof.** The evaluations at the vanishing rows are linearly independent (`linearIndependent_pairEval`). Test them against the companion vectors $`\gamma_{Y'}(a)=(-1)^{\lvert a\rvert}[a\subseteq U\setminus Y']`$ (`companion`); by `pairEval_companion`,

```math
p_{\gamma_{Y'}}(Y)=[Y\subseteq Y']-\sum_{a\subseteq Y\setminus Y',\ F(a)\ne\bot}(-1)^{\lvert a\rvert}.
```

The diagonal entries are $`1`$. A nonzero off-diagonal entry goes strictly up in the order (group of $`F(Y)`$, $`\lvert Y\rvert`$), where the group of $`\bot`$ is $`0`$ and that of $`\mathsf a_i`$ is $`k-i`$ (`rowGroup`, `pairEval_companion_triangular`): a removed nonbottom $`a`$ forces $`F(Y)`$ and $`F(U\setminus Y')`$ to be the same atom $`\mathsf a_i`$, and then $`Y'`$ starts with an atom of smaller index. The triangular test `Tools.linearIndependent_of_triangular` gives independence. So $`\dim\mathcal P_U=\lvert D_0\rvert-\#\text{rows}`$, and this difference is $`h_U`$ (`card_bots_sub_card_vrows`): the counts of $`(\mathsf a_i,\bot)`$ and $`(\bot,\mathsf a_i)`$ agree by complement, which leaves the $`(\bot,\top)`$ count minus the ordered distinct-atom counts.

**Files:** `Mk/PairCode`, `Tools/LinearAlgebra/TriangularIndependent`, `Tools/Order/BooleanZeta`.

### 3.8 The sharp cubic and its remainder

For every number of colors, including zero, `e_three_le_max_mul_H_of_mem_closure` gives
$`e_3\le\max(s,w)H`$ for every limit of image laws. The two portions of the pair surplus
in §3.6 are nonnegative. Replacing both pole masses by the larger one proves the inequality
for finite laws; continuity passes it to the closure. In terms of the complete homogeneous
polynomials of §2.2, `cubicLadder_remainder_of_mem_closure` gives, for all $`n\ge0`$,

```math
\min(s,w)^{n+1}H+u_n(s,w)e_3\le u_{n+1}(s,w)H.
```

This retains the cubic term. For four or more colors it does not give all the higher terms in
the product condition.

### 3.9 Equality for a finite cube

Assume full support of the input bits. A *disjoint join* consists of increasing events, one
per color, depending on pairwise disjoint blocks of bits. With no event present the output is
the bottom; with a unique event present it is its color; otherwise it is the top. A *disjoint
meet* is the order dual. See `IsDisjointJoin`, `IsDisjointMeet`.

`e_three_eq_max_mul_H_iff` characterizes equality: at most three colors occur, and either
the map is a disjoint join with $`w\le s`$, or it is a disjoint meet with $`s\le w`$.
For finite image laws, equality forces at most three positive
color masses (`card_support_le_three_of_e_three_eq`). Four positive color masses give strict
inequality (`e_three_lt_max_mul_H_of_four_le_card_support`).

### 3.10 Two colors and duality

Interchanging the two poles and complementing the bits sends a monotone map to another
monotone map (`dualCubeMap`). For exactly two colors a disjoint join is also a disjoint meet
(`IsDisjointJoin.isDisjointMeet_of_card_eq_two`). Thus either choice of the heavier pole is
allowed in this case.

### 3.11 Reading the cubic on a disjoint join

The identity of §3.9 is stronger than an equality for one product measure. Fix the disjoint
blocks and the increasing events. With at most three colors in the image,
$`e_3=sH`$ is an identity in the biases, with no positivity or normalization assumption on
the input vector (`IsDisjointJoin.e_three_eq`). The identities `e_succ_eq_add` and
`bot_mul_H_eq_e_three_iff` in `Mk/Equality/Balance` express the cubic through the atom masses.

### 3.12 Minimal configurations

A minterm is a minimal set of ones whose image is not the bottom. The sufficient condition
`isDisjointJoin_of_disjoint_minterms` in `Mk/Equality/DisjointJoin` has two parts: minterms
of different colors are disjoint, and every top configuration contains configurations of two
different colors. The color events in the resulting representation are upper sets; `DependsOn`
records the block of coordinates that each one reads.

One obstruction to a common coordinate is visible in one variable alone. Vary the bias of
that coordinate while fixing the others at small positive values. If it belongs to minterms of
two different colors, every factor in $`s\prod_i(s+a_i)`$ is nonconstant and affine. Its
degree is therefore $`k+1`$, whereas $`s^k`$ has degree $`k`$. Equality on an open interval
would make the polynomials equal (`disjoint_minterms_of_prod_eq`). The four-coordinate
comparison in `CellAlgebra` uses the limit from the right at zero
(`eq_and_eq_of_faceMass_bounds`).

### 3.13 The Poisson bridge

**Statement** (`wordSum_nonneg_of_mem_finiteImageLaws`, for every poset $`P`$). Let $`L`$ be a finite list of pairs $`(c,w)`$, $`c\in\mathbb R`$, with words $`w`$ of one length $`k`$. Suppose that for every finite type $`C`$ and every monotone $`F:2^C\to P`$,

```math
\sum_{(c,w)\in L}c\;c_C(w)\ \ge0\qquad\text{(full support } U=C\text{)}.
```

Then for every $`\nu\in\mathcal F(P)`$,

```math
\sum_{(c,w)\in L}c\prod_{j}\nu(w_j)\ \ge0.
```

**Proof.** Let $`\nu=\mathrm{law}(p,f)`$ with all $`p_e\in(0,1)`$ (§3.4), and put $`\lambda_e=-\log(1-p_e)`$. Use one Poisson pool on the cells $`(j,e)`$, slot $`j<k`$ and input $`e`$, with rate $`\mu(j,e)=\lambda_e`$. Poissonized occupancy (`BernoulliCube.hasSum_poissonOccupancy`): for every function $`G`$ of the occupancy pattern,

```math
\sum_{n\ge0}\frac{e^{-\Lambda}}{n!}\sum_{\pi:[n]\to E}\Big(\prod_{i}\mu(\pi_i)\Big)G(\mathop{\mathrm{occ}}\pi)=\sum_{X\in\lbrace0,1\rbrace^E}G(X)\prod_{a\in E}\big(X_a(1-e^{-\mu_a})+(1-X_a)e^{-\mu_a}\big),
```

with $`\Lambda=\sum_a\mu_a`$. So the cells are occupied independently, cell $`(j,e)`$ with probability $`p_e`$, and slot $`j`$ reads an independent sample of the Bernoulli product. With $`G(X)=\prod_j[f(X_{j,\cdot})=w_j]`$ the right side is $`\prod_j\mathrm{law}(p,f)(w_j)`$. On the left, split a placement $`\pi`$ into input labels $`\ell:[n]\to[m]`$ and slots $`\sigma:[n]\to[k]`$. The sum over $`\sigma`$ is the full-support word count $`c^{\ell}_{[n]}(w)`$ for the *clone map* $`\mathrm{clone}(f,\ell)(Y)=f\big(e\mapsto[\exists i\in Y,\ \ell_i=e]\big)`$ on subsets $`Y`$ of $`[n]`$ (`cloneMap`, `wordCount_univ_eq_sum`), which is monotone (`cloneMap_monotone`). This gives `hasSum_wordCount_cloneMap`:

```math
\prod_j\mathrm{law}(p,f)(w_j)=\sum_{n\ge0}\frac{e^{-k\sum_e\lambda_e}}{n!}\sum_{\ell:[n]\to[m]}\Big(\prod_i\lambda_{\ell_i}\Big)\,c^{\ell}_{[n]}(w).
```

Summed over $`L`$, every term is nonnegative by the hypothesis applied to the clone maps.

**Files:** `Mk/PoissonBridge`, `BernoulliCube.PoissonOccupancy` (BernoulliCube). **Uses:** §3.4.

### 3.14 The ladder describes the region

**Statement**, for every $`k\ge2`$ (`mem_regionI_iff_forall_Q_nonneg`). A law $`\nu`$ in the simplex lies in $`I_k`$ if and only if $`Q_n(\nu)\ge0`$ for every $`n\ge2`$.

**Proof.** $`Q_2=H`$ (`Q_two`). Let $`M=\max(s,w)>0`$. The rung $`Q_n`$ divided by $`u_{n-2}`$ is $`H-\sum_{j\ge3}e_j\,u_{n-j}/u_{n-2}`$. The quotients satisfy $`M^iu_j\le u_{j+i}`$ (`max_pow_mul_u_le`), so in $`I_k`$ every rung is nonnegative; and $`u_j/u_{j+i}\to M^{-i}`$ (`tendsto_u_div_u`), so nonnegative rungs give $`H\ge\sum_{j\ge3}e_j/M^{j-2}`$ in the limit. If both poles are empty, then $`H\ge0`$ means $`e_2=0`$, and all $`e_j`$ with $`j\ge2`$ vanish (`e_eq_zero_of_e_two_eq_zero`).

With §3.2 the ladder conjecture is equivalent to the main conjecture, and so is its form for the closure (`ladderConjecture_iff_finiteImageLawsConjecture`, `closureFiniteImageLawsConjecture_iff_finiteImageLawsConjecture`).

**Files:** `Mk/Ladder`, `Mk/Region`.

### 3.15 Inequalities for every number of colors

**Gladkov's inequality with its remainder** (`Mk/UpwardMoves`, `Mk/Gladkov`). Let $`X\le X'`$ be two random points of $`M_k`$, defined together, with the laws $`\nu,\nu'`$. The mass moves only upward: $`b_i`$ from $`\bot`$ to the color $`i`$, $`t_i`$ from the color $`i`$ to $`\top`$, $`d`$ from $`\bot`$ to $`\top`$. Then (`H_mixture_eq_add_moveGain`)

```math
H\big((1-p)\nu+p\nu'\big)=(1-p)H(\nu)+pH(\nu')+p(1-p)\Gamma,\qquad \Gamma=d^2+d\sum_i(b_i+t_i)+\sum_ib_it_i+\sum_{i<h}(b_ib_h+t_it_h).
```

All terms of the *gain* $`\Gamma`$ (`moveGain`) are nonnegative. Revealing one input $`j`$ of a monotone $`f`$ is such a mixture, with a gain $`\Gamma_j(f)`$ (`bitGain`, `H_readingLaw_eq_add_bitGain`). Revealing all inputs, one after the other, writes $`H(f)`$ as a sum of nonnegative terms (`H_readingLaw_eq_sum`); so $`H\ge0`$ on the closure (`H_nonneg_of_mem_closure`), and $`p_j(1-p_j)\Gamma_j(f)\le H(f)`$ (`bitGain_le_H_readingLaw`). For biases in $`(0,1)`$, $`H(f)=0`$ exactly if no input has a gain (`H_readingLaw_eq_zero_iff`): no input moves $`\bot`$ directly to $`\top`$, each one reaches at most one color from $`\bot`$ and moves at most one color to $`\top`$, and these two colors are different (`bitGain_eq_zero_iff`).

*What one input at a time can prove.* A set of laws is *mixture-closed* if it contains the point masses and all mixtures $`(1-p)\nu+p\nu'`$ of its members with $`\nu`$ below $`\nu'`$ (`Laws.IsMixtureClosed`; `Laws.StochLE` is the order of laws by coupling). A mixture-closed set contains all finite image laws (`Laws.IsMixtureClosed.finiteImageLaws_subset`). On $`M_k`$ the laws with $`H\ge0`$ form the least mixture-closed set (`Laws.isLeast_setOf_H_nonneg`), so such an argument proves nothing beyond Gladkov's inequality (`Laws/OrderedMixtures`, `Mk/Mixtures`). A law with $`H\ge0`$ and at most two colors is a finite image law (`Laws.mem_finiteImageLaws_of_card_le_two`).

*The count on faces* (`Mk/FacePairs`, `card_filter_color_pair_le`). Among the pairs of sets with a given intersection and a given union there are at most as many pairs with two colors in increasing order as pairs with values $`(\top,\bot)`$. The surplus is the dimension of the pair code of §3.7 (`pairCoeff_nonneg`).

**A cubic inequality** (`Mk/StrictTriples`, `Mk/Arrows`, `Mk/Cubic`). Put the values in the row $`\top,\mathsf a_0,\dots,\mathsf a_{k-1},\bot`$ (`rowIndex`). A triple of sets $`(X,Y,Z)`$ is *strict* if the values of $`Z`$, $`X`$, $`Y`$ stand in this order in the row, and a *receiver* if $`F(X)=\bot`$ and $`F(Z)=\top`$. An *arrow* (`IsArrow`) passes some elements from the first set to the second one, and then some from the second to the third; it keeps for every element the number of sets that contain it (`IsArrow.multiplicity_eq`).

- *Statement* (`exists_injective_isArrow`): the strict triples can be sent one to one, along arrows, into the receivers.
- *Proof.* Fix how many of the three sets contain each element, and work modulo $`2`$. The matrix of the arrows is a tensor product of matrices for one element (`arrowSite`). The rows of the strict states, restricted to the receivers, are linearly independent (`linearIndependent_arrow`): the test vector of a strict state is its column of the *companion* matrix (`companionSite`), and the readings form a triangular matrix (`Tools.linearIndependent_of_parity_tests`). Hall's theorem then gives the injection.
- *For laws.* The sharp cubic of §3.8 implies $`e_3\le(s+w)H`$
  (`e_three_le_add_mul_H_of_mem_closure`), hence $`e_2+e_3\le sw`$
  (`e_two_add_e_three_le_of_mem_closure`). If $`H=0`$, at most two colors have positive mass
  (`card_support_le_two_of_H_eq_zero`).

**Associated laws on the star** (`Mk/Association`). A law on $`M_k`$ is associated (§4.2) if and only if for every set of colors the mass of the set times the mass of the other colors is at most $`sw`$ (`isAssociated_iff_cuts`). This is weaker than Gladkov's inequality. The *permutation law* $`(1/3;1/6,1/6,1/6;1/6)`$ on $`M_3`$, the law of the set of fixed points of a random permutation of three letters (`Laws.permutationLaw_eq_card`), is associated (`Laws.isAssociated_permutationLaw`), but not a limit of finite image laws (`Laws.permutationLaw_notMem_closure`).

### 3.16 Marked pairs

This is a second proof of the sharp bound on $`M_3`$, with a remainder. Let $`f`$ be monotone from the subsets of a finite set to $`M_3`$. On every *face* (pairs of sets with given intersection and union) the pairs with values $`(\top,\bot)`$ are marked *red*, *green* or *spent* by linear algebra modulo $`2`$ (`M3/MarkedPairs/Marks`: `IsRed`, `IsGreen`, `IsSpent`). The marks depend on an order of the pairs (an injective `key`), but not on biases.

1. *How many are marked* (`card_topBot_le`). On every face the pairs with values $`(\top,\bot)`$ are at most as many as the red pairs, the green pairs and the pairs with two colors in increasing order together.
2. *Sources and receivers* (`exists_injective_isArrow_sources`). A red pair is completed to a triple by any bottom set in the middle, a green pair by any top set at the end. These triples and the strict triples together can be sent one to one, along arrows, into the receivers. Every source gets a test modulo $`2`$ (`exists_red_test`, `exists_green_test`); the passes between the three sets are matrices that act on every element separately (`Mk/Passes`: `pass`, `bitwise_mul`, `pass_mul_pass_mul_pass`).
3. *For laws* (`M3/MarkedPairs/Laws`). Let $`r`$ and $`g`$ be the probabilities that two independent copies of the inputs form a red or a green pair (`pairProb`). Then $`H\le r+g`$ (`H_le_pairProb_add`) and $`s\,r+w\,g\le(s+w)H-e_3`$ (`add_pairProb_le`). So

```math
e_3\le wH-(w-s)\,g,\qquad e_3\le sH-(s-w)\,r
```

(`e_three_le_top_mul_H_sub`, `e_three_le_bot_mul_H_sub`), which contains $`e_3\le\max(s,w)H`$.

**One equality speaks about all biases.** If $`e_3=sH`$ and $`s>w`$ for some biases in $`(0,1)`$, then no pair is red (`not_isRed_of_e_three_eq`), and $`e_3\le sH`$ for all biases (`e_three_le_bot_mul_H_of_eq`). The same holds with the poles exchanged (`not_isGreen_of_e_three_eq`, `e_three_le_top_mul_H_of_eq`).

**Files:** `M3/MarkedPairs/Marks`, `Tests`, `Sources`, `Laws`; `Mk/Passes`, `Tools/LinearAlgebra/BlockIndependent`.

### 3.17 Three events

**Statement** (`bernProb_inter_mul_le_sq`). Let $`A_1,A_2,A_3`$ be increasing events of independent bits. If it is at least as likely that all three occur as that at most one occurs, then

```math
\Pr(A_1\cap A_2)\,\Pr(A_1\cap A_3)\,\Pr(A_2\cap A_3)\le\Pr(A_1\cap A_2\cap A_3)^2 .
```

The same holds for three decreasing events (`bernProb_inter_mul_le_sq_of_isLowerSet`). Proof: map to $`M_3`$ by the pair of events that occurs (`pairMap`): $`\bot`$ if at most one event occurs, $`\top`$ if all three do, and the color of the missing event if exactly two do. The hypothesis says $`w\ge s`$, and the claim is the product condition of $`I_3`$.

**File:** `M3/ThreeEvents`.

## 4. Laws on finite posets

$`P`$ is a finite poset, $`F_m(P)`$ is the set of the laws of increasing maps of $`m`$ independent bits into $`P`$ (`finiteImageLawsDim P m`), $`\mathcal F(P)=\bigcup_mF_m(P)`$ (`finiteImageLaws P`), and $`U(P)`$ is the closure of $`\mathcal F(P)`$. Names without a prefix are in `PosetLaws.Laws`; §4.9 is in `PosetLaws.ManyBits`.

### 4.1 Laws of increasing maps

- *Readings* (`Laws/Reading`). `readingLaw p f` is the law of $`f(X)`$ for independent bits $`X`$ with the biases $`p`$; it is continuous in $`p`$ (`continuous_readingLaw`). $`F_m(P)`$ consists of these laws for monotone $`f`$ (`mem_finiteImageLawsDim_iff_readingLaw`), and biases strictly between $`0`$ and $`1`$ are enough, with the same number of bits (`exists_fullSupport_of_mem_finiteImageLawsDim`, `exists_fullSupport_reading`). $`U(P)`$ lies in the simplex and is compact (`closure_finiteImageLaws_subset_simplex`, `isCompact_closure_finiteImageLaws`), and its laws are approximated by such readings (`exists_reading_near`).
- *The number of bits* (`Laws/BitCount`). $`F_m(P)\subseteq F_n(P)`$ for $`m\le n`$ (`finiteImageLawsDim_mono`), and $`F_m(P)`$ is compact (`isCompact_finiteImageLawsDim`). Bits of bias $`0`$ or $`1`$ can be forgotten (`exists_monotone_random_bits`). One more bit mixes the laws of two maps $`f\le g`$ of the same bits (`mixture_mem_finiteImageLawsDim`); so it moves a part of the mass of a value to a lower or to a higher value (`mixture_pushMass_mem_finiteImageLawsDim_of_le`, `mixture_pushMass_mem_finiteImageLawsDim_of_ge`).
- *Maps and products* (`Laws/PushForward`, `Laws/Product`). An increasing map $`P\to Q`$ carries $`F_m(P)`$ into $`F_m(Q)`$ and $`U(P)`$ into $`U(Q)`$ (`pushMass_mem_finiteImageLawsDim`, `pushMass_mem_closure`); order isomorphisms identify these sets (`comp_orderIso_mem_finiteImageLawsDim_iff`, `comp_orderIso_mem_closure_iff`). The product of a law of $`m`$ bits and a law of $`n`$ bits is a law of $`m+n`$ bits (`prodLaw_mem_finiteImageLawsDim`, `prodLaw_mem_closure`).
- *Total variation* (`Laws/TotalVariation`): `tvDist`, with the coupling inequality `tvDist_bernProb_le`.

### 4.2 Associated laws

A law $`\nu`$ is *associated* if $`\nu(U\cap V)\ge\nu(U)\nu(V)`$ for all up-sets $`U,V`$ (`IsAssociated`), equivalently if any two increasing functions have a nonnegative covariance (`isAssociated_iff_forall_monotone`). By Harris' inequality every law in $`U(P)`$ is associated (`isAssociated_of_mem_closure`). Increasing maps keep association, and along an order embedding nothing is lost (`IsAssociated.pushMass`, `isAssociated_pushMass_iff`). The support of an associated law has a least and a greatest point (`IsAssociated.exists_isLeast_support`, `IsAssociated.exists_isGreatest_support`). The same module has the estimates that §6 and §11 use for gates: `IsAssociated.setCov_inf_le`, `IsAssociated.setCov_le_of_compl`, `IsAssociated.abs_sum_inter_sub_mul_le`, `IsAssociated.abs_sum_inf_sub_prod_le`.

**Files:** `Laws/Covariance` (`setCov`, the covariance of two sets), `Laws/Association`, `Laws/Mean` (`mean`, `cov`).

### 4.3 Other inputs give nothing new

- *Dependent bits with the lattice condition* (`pushMass_mem_finiteImageLawsDim_of_lattice`). If a law $`\mu`$ on $`n`$ bits satisfies $`\mu(x)\mu(y)\le\mu(x\wedge y)\mu(x\vee y)`$, then the law of an increasing $`f`$ under $`\mu`$ comes from $`2^n-1`$ independent bits.
- *Independent variables on chains* (`pushMass_prod_mem_finiteImageLawsDim`, `Laws/ChainVariables`). An increasing map of $`d`$ independent variables with values in finite chains has a law in $`F_{d(\lvert P\rvert-1)}(P)`$, whatever the lengths of the chains are. The law depends linearly on the law of one variable, so by Carathéodory's theorem each variable may be replaced by one that takes at most $`\lvert P\rvert`$ values.
- *Uniform variables* (`uniformLaw_mem_finiteImageLawsDim`, `Laws/UniformVariables`). The same holds for increasing maps of $`d`$ independent variables that are uniform on $`(0,1)`$. Such a map is measurable up to null sets (`nullMeasurableSet_uniform_fiber`).

### 4.4 When association is enough

The *double diamond* has a bottom, two incomparable lower points, above them two incomparable upper points, and a top (`DoubleDiamond`). The *tower* `Tower k` consists of $`k`$ diamonds, one on top of the other. A poset *contains* a pattern $`Q`$ if there is an order embedding `Q ↪o P`. A poset *has two rows* (`HasTwoRows`) if it is the union of two chains, an up-set and its complement.

**Theorem** (`tfae_associated_isImageLaw`). For a finite poset $`P`$ the following are equivalent:

1. every associated law on $`P`$ is the law of an increasing map of independent bits;
2. every associated law on $`P`$ is a limit of such laws;
3. $`P`$ contains neither the star $`M_3`$ nor the double diamond;
4. every interval of $`P`$ has two rows.

In this case an associated law whose support has $`r`$ points comes from $`r-1`$ bits (`mem_finiteImageLawsDim_of_isEmpty_orderEmbedding`), and $`\mathcal F(P)`$ and $`U(P)`$ both consist of the associated laws (`finiteImageLaws_eq_setOf_isAssociated`, `closure_finiteImageLaws_eq_setOf_isAssociated`). For a lattice the double diamond may be replaced by the tower of two diamonds (`forall_isAssociated_mem_iff_of_lattice`).

**Proof.**

- *3 implies 4* (`Laws/TwoRows`, `hasTwoRows_of_isEmpty_orderEmbedding`): in a bounded poset without the two patterns the points above a suitable point and the other points are both chains.
- *4 implies 1* (`Laws/CommonVariable`, `mem_finiteImageLawsDim_of_hasTwoRows`). The support of the law lies in an interval. One bit chooses the row. In both rows the point is chosen by the quantile function of the row, with *the same* nested increasing events (`exists_quantileMap`). Association says that the point of the upper row lies above that of the lower row (`IsAssociated.sum_mul_sum_le`).
- *2 implies 3.* Two laws are associated but not limits, and they stay so along an embedding: the permutation law on $`M_3`$ (§3.15; `pushMass_permutationLaw_notMem_closure`), and the law $`(1;4,4;6,6;4)/25`$ on the double diamond (`diamondLaw`, `isAssociated_diamondLaw`, `pushMass_diamondLaw_notMem_closure`), by the inequality of §4.6.

**Two chains** (`Laws/TwoChains`, `tfae_twoChains`). Let $`P`$ consist of a bottom, a top and two chains with $`r`$ and $`q`$ points between them that are not comparable with each other. A law with the masses $`o,w`$ of the bottom and the top and $`\alpha,\beta`$ of the chains is an image law if and only if $`\alpha\beta\le ow`$, and $`r+q+1`$ bits are enough.

**Files:** `Laws/Patterns`, `TwoRows`, `CommonVariable`, `TwoChains`, `DoubleDiamondLaw`, `Dichotomy`.

### 4.5 A new event between two events

**Statement** (`exists_interpolation`). Let $`\nu\in U(P)`$, let $`F,L`$ be up-sets with $`\nu(F\setminus L)=0`$, and let each of the up-sets $`W_i`$ be independent of $`F`$ or of $`L`$ under $`\nu`$. Then there is a law in $`U(P\times\lbrace0,1\rbrace)`$ with the marginal $`\nu`$ whose last coordinate $`Z`$ satisfies $`1_F\le Z\le1_L`$ almost surely and is independent of every $`W_i`$.

**Proof.** For events of independent bits there is an increasing event $`Z`$ with $`F\subseteq Z\subseteq L`$ that is uncorrelated with every increasing event that is uncorrelated with $`F`$ or with $`L`$ (`Tools.exists_isUpperSet_between`). For a limit the independences hold only approximately. The separating event (`Tools.exists_separatingEvent`) has explicit errors; it is a level set of a nearest increasing function (§6.5). Compactness gives the limit.

**Files:** `Laws/Interpolation`, `Tools/Probability/EventBetween`, `Tools/Probability/SeparatingEvent`.

### 4.6 Two independent pairs

Let $`\nu\in U(P)`$, and let $`A_0,A_1,B_0,B_1`$ be up-sets with $`B_j\subseteq A_i`$ up to mass zero, such that $`A_0,A_1`$ are independent and $`B_0,B_1`$ are independent.

- *Four pieces* (`exists_four_pieces`, `exists_piece_probabilities`). By §4.5 there are four events $`Z_{ij}`$ between $`B_j`$ and $`A_i`$, such that the two events of each row and of each column are independent. Their probabilities $`t_{ij}`$ satisfy $`1-\nu(A_i)\le(1-t_{i0})(1-t_{i1})`$ and $`\nu(B_j)\le t_{0j}t_{1j}`$.
- *The double diamond* (`rpow_add_rpow_le_one_of_independent_pairs`):

```math
\nu\big((A_0\cup A_1)^c\big)^{1/4}+\nu(B_0\cap B_1)^{1/4}\le1 .
```

- *The tower of two diamonds* (`tfae_two_independent_pairs`). If the up-sets above the two side points of each level are independent, then $`\nu`$ is an image law, or a limit, exactly if numbers $`t_{ij}`$ as above exist. Then eight bits are enough (`exists_eight_bits`). The point between the diamonds has at least the mass $`2\sqrt{\nu(z_0)\nu(z_2)}`$, where $`z_0`$ is the bottom and $`z_2`$ the top (`two_mul_sqrt_le_middle`).
- *Three levels* (`Laws/ThreeLevels`). `threeLaw` on the tower of three diamonds is associated (`isAssociated_threeLaw`) and not a limit of image laws (`threeLaw_notMem_closure`), but it becomes an image law if any one of its levels is forgotten (`pushMass_forget_threeLaw_mem`).

**Files:** `Laws/FourPieces`, `TwoLevels`, `ThreeLevels`.

### 4.7 The double diamond with one independent pair, and with none

Let $`o`$ and $`w`$ be the masses of the bottom and the top, $`x`$ the larger mass of a lower point and $`y`$ the larger mass of an upper point. The *cubic condition* is

```math
xy\le(o+x)(w+y)(x+y).
```

- *One independent pair* (`tfae_one_independent_pair`). If the two up-sets above the lower points are independent, or the two up-sets above the upper points are, then the following are equivalent: the law comes from five bits; it is a limit of image laws; it is associated and satisfies the cubic condition.
- *Necessity* (`cubic_of_independent_pair`, `Laws/OnePair`) rests on an angle inequality for two increasing functions on an increasing event (`Tools.conditional_angle`) and on a quadratic inequality for two increasing events with the union $`P\cap Q`$ (`Tools.exists_overlap_quadratic`).
- *Sufficiency* holds for every associated law with the cubic condition (`mem_finiteImageLawsDim_five_of_cubic`, `Laws/FiveBits`). With equality an explicit table of four bits is enough (`mem_finiteImageLawsDim_of_cubic_eq`).
- *Two dependent pairs.* Let $`l`$ and $`g`$ be the masses of the lower and upper halves,
  each consisting of a pole and its two neighbors. Write $`h`$ and $`k`$ for the covariances
  of the two principal up-sets at the lower and upper pairs respectively. Every limit of
  image laws satisfies $`ow\le gh+lk`$, strictly if all six masses are positive
  (`DoubleDiamond.bot_mul_top_le`). The definitions are `lowerMass`, `upperMass`, `lowerCov`
  and `upperCov` in `DoubleDiamond`. The law $`(1;2,2;2,2;1)/10`$ gives equality, so the strict
  part excludes it (`Laws.dependentDiamondLaw_notMem_closure`). Whether the cubic condition
  holds for all limits with two dependent pairs remains open.
- *Proof.* The levels in the two bands give two positive functionals (`IsBandPair`, from
  `Laws/BandLevels`). For each cutoff, comparison with a tent function bounds the defect
  (`tentGap_nonneg`). Combining this with Harris' inequality gives the non-strict bound
  (`IsBandPair.slack_nonneg`). To exclude equality, use two steps on opposite sides of the
  critical level. A bound on the other band's defects at those two points controls its
  covariance (`IsBandPair.sq_mul_bandCov_le`).

### 4.8 Towers need many bits

On the tower of $`k\ge1`$ diamonds let $`A_{ie}`$ be the up-set above the side point $`e`$ of level $`i`$ (`sideSet`).

- *Lower bound* (`two_pow_le_card_of_independent_levels`). If an image law makes the two events of every level independent, with probabilities strictly between $`0`$ and $`1`$, then the map has at least $`2^k`$ bits with a bias strictly between $`0`$ and $`1`$. Independent increasing events look at disjoint sets of bits. For every choice of one event per level some bit matters for all chosen events, and different choices need different bits.
- *Realization* (`exists_law_tower`). Such a law, with positive mass at every point, comes from $`2^k`$ fair bits: the leaves of a binary tree of depth $`k`$.
- *Without independence* (`exists_robust_law_tower`). There is a law with positive mass at every point, under which any two up-sets other than $`\varnothing`$ and the whole tower have a positive covariance, that comes from $`2^k+2`$ bits and not from fewer than $`2^k`$.

**Files:** `Laws/TowerMap` (increasing maps into a tower are families of increasing events, `Tower.exists_monotone_side_le_iff`), `Laws/TowerBits`.

### 4.9 No bound for the number of bits

For the cube $`B_{12}=\lbrace0,1\rbrace^{12}`$ no number of bits is enough: $`F_N(B_{12})\ne\mathcal F(B_{12})`$ for every $`N`$ (`finiteImageLawsDim_cube_ne`).

**The experiment with names** (`ManyBits/NameReport`). There are three types and $`n`$ names. Each of the $`3n`$ pairs (type, name) is present with the same probability $`p`$, independently. The report consists of twelve bits: which types are present, and which of the signs $`<,=,>`$ occur between present names of two types (`nameReport`, an increasing map). Its law is `nameLaw n p`.

**Theorem** (`exists_forall_nameLaw_mem_iff`). For every $`n`$ there is $`p_0>0`$ such that for $`0<p\le p_0`$ and every $`N`$: the law of the names lies in $`F_N(B_{12})`$ if and only if $`N\ge3n`$.

**Proof.**

1. *Ties are rigid* (`ManyBits/ComparisonTable`, `Ties`). A comparison table consists of three independent random symbols and a consistent comparison of symbols of different types. Suppose that the signs between the three symbols have the law of three random numbers among $`1,\dots,n`$, and that no symbol *leaps* over the other two, when it is chosen again, more often than a random number does. Then every type has exactly $`n`$ symbols, up to symbols that compare in the same way (`ComparisonTable.card_quotient`).
2. *A production in the limit* (`ManyBits/RareNames`, `Production`, `LimitTable`). Suppose that one map of $`N`$ bits produces the law for arbitrarily small $`p`$. The bits that matter for the presence of the three types form three disjoint blocks (`Production.disjoint_block`). In the limit $`p\to0`$ the configurations of the blocks form a table as in step 1 (`Production.table`): a report shows a pattern with the smallest number of names that can produce it.
3. *Rare bits* (`ManyBits/Unbounded`). Each symbol has a one at a bit whose bias tends to $`0`$ (`Production.exists_rare_bit`), and two symbols that share such a bit compare in the same way (`Production.equiv_of_rare_bit`). So every block has at least $`n`$ bits.

**The special form of these laws is not the reason** (`ManyBits/Generic`). For $`m\ge12`$ and every $`N`$ some law in $`\mathcal F(B_m)`$ does not lie in $`F_N(B_m)`$, although every point has positive mass and any two up-sets other than $`\varnothing`$ and the whole cube have a positive covariance (`exists_generic_cube`). The same step works on every finite poset with a least and a greatest point (`exists_generic_of_notMem_dim`).

**Faces** (`ManyBits/Faces`). A law that vanishes outside of $`S\subseteq P`$ lies in $`F_m(P)`$ if and only if its restriction lies in $`F_m(S)`$ (`mem_finiteImageLawsDim_iff_restrict`). For the closure this is §7.7.

## 5. Conventions and glossary

### 5.1 Conventions

- **Indexing.** The atoms are `atom 0`, …, `atom (k-1)` (`Fin k`), written $`\mathsf a_0,\dots,\mathsf a_{k-1}`$ here, with masses $`a_i`$. Some names and comments number the labels of $`M_3`$ as $`0=\bot`$, $`1,2,3=`$ `atom 0`, `atom 1`, `atom 2`, $`4=\top`$: the `(0,3)` rows `rows03` are the rows with labels $`(\bot,\mathsf a_2)`$. The book numbers the colors and the places of a triple $`1,2,3`$; in Lean they are $`0,1,2`$. The book and many docstrings write $`o`$ for the mass $`s`$ of the bottom and $`x_i`$ for $`a_i`$.
- **Two orders on labels.** Monotonicity and all comparisons of labels use the native order of $`M_k`$. Strict triples use the row of the values $`\top,\mathsf a_0,\dots,\mathsf a_{k-1},\bot`$ (`Mk.rowIndex`).
- **Maps.** A map on the cube is `f : (Fin m → Bool) → P`, monotone for the coordinatewise order with `false < true`. A map on subsets is `F : Finset C → P`, monotone for inclusion. In the definition of `finiteImageLaws` biases have type `unitInterval`; elsewhere they are real numbers with a hypothesis `IsBias p` (all in $`[0,1]`$) or `FullSupport p` (all in $`(0,1)`$).
- **Namespaces.** `ImageLaws.lean` puts `finiteImageLaws`, `finiteImageLawsDim`, `simplex` and `prob_eq_sum` in `PosetLaws`, and the type `Mk` with its statements in `PosetLaws.Mk`. The other namespaces follow the folders: `PosetLaws.Mk` (every $`k`$), `PosetLaws.M3`, `PosetLaws.Laws` (also for `Mk/Mixtures` and a part of `Mk/Association`), `PosetLaws.ManyBits`, `PosetLaws.Sahi`, `PosetLaws.Undecidability` and `PosetLaws.Tools`. The syntax of polynomials and linear forms is in `PosetLaws.PolyList` and `PosetLaws.LinForm`. In `PosetLaws.Undecidability` there are sub-namespaces: `Packing` (§6.3), `Equation` (§6.3), `Witness` (§6.9), `Rounding` (§6.7), `IntegerTest` with `Ref`, `Proj`, `Fact`, `Tie` and `Round` (§6.7), `Displays` (§6.8, §11.3), `GateMachine`, `FourPortPrice` and `Wildness` (§11). A few general lemmas stand in Mathlib's namespaces (`MvPolynomial`, `MvPowerSeries`, `Finpartition`, `Submodule`, `Nat`, `Fin`, `Finset`).
- **Layers.** Imports have no cycles. `ImageLaws` imports only Mathlib. `Tools` holds general facts and imports Mathlib and the four sibling libraries. `Laws/Reading`, `PushForward`, `Covariance`, `Association` stand on these; then come `Mk` and `M3`, and the modules of `Laws` that use the star (`Dichotomy`, `OnePair`). `Undecidability` with `Syntax` needs nothing from `Mk` or `M3`. `ManyBits` stands on `Laws` and on the comparison law and the faces of `Undecidability` (§6.7, §7.7). `Sahi` stands on `Laws`, and for three colors and the permutation law on `M3` and `Mk`. `src/PosetLaws.lean` imports every file. `lakefile.toml` turns off automatic implicit variables, and no file sets options.
- **Comments.** The head of a file names the section of this guide that it formalizes, or the chapter of the book *Monotone Functions of Independent Bits*. In the files of §6.7 the numbers (3) and (6)–(11) are those of the estimates listed there; in the files of §12 bound (1) and estimates (2), (3) are those of §12.5.

### 5.2 Glossary

| Word | Lean | Meaning |
|---|---|---|
| star poset $`M_k`$ | `Mk k` (`bot`, `atom i`, `top`) | bottom, $`k`$ pairwise incomparable atoms, top; $`x\le y`$ iff $`x=\bot`$, $`y=\top`$ or $`x=y`$ |
| finite image law, $`\mathcal F(P)`$; $`F_m(P)`$; $`U(P)`$ | `finiteImageLaws P`; `finiteImageLawsDim P m` | law of $`f(X)`$ for finitely many independent Bernoulli inputs and a monotone $`f`$; the laws of $`m`$ inputs; the closure of $`\mathcal F(P)`$ |
| color, pole | `atom i`; `bot`, `top` | a middle point of a star; its bottom and its top |
| associated law | `Laws.IsAssociated` | up-sets are nonnegatively correlated: $`\nu(U\cap V)\ge\nu(U)\nu(V)`$ |
| double diamond, tower | `DoubleDiamond`, `Tower k` | six points in four levels $`1,2,2,1`$; $`k`$ diamonds, one on top of the other |
| two rows | `Laws.HasTwoRows` | the poset is the union of two chains, an up-set and its complement |
| simplex, $`\Delta`$ | `simplex P` | nonnegative vectors on $`P`$ with sum $`1`$ |
| masses $`s,w,a_i`$ | `ν bot`, `ν top`, `ν (atom i)` | the masses of bottom, top and atom $`i`$ |
| $`e_j`$, $`H`$ | `Mk.e j`, `Mk.H` | elementary symmetric polynomial of the atom masses; $`H=sw-e_2`$ |
| $`u_j`$ | `Mk.u j` | $`\sum_{i=0}^{j}s^iw^{j-i}`$ |
| rung $`Q_n`$, ladder | `Mk.Q n` | coefficient of $`t^n`$ in $`(Ht^2-\sum_{j\ge3}e_jt^j)/((1-st)(1-wt))`$; the ladder is all rungs $`n\ge2`$ |
| region $`I_k`$ | `Mk.regionI k` | $`H\ge0`$ and $`\prod_i(M+a_i)\le M^{k-1}`$ on the simplex, $`M=\max(s,w)`$ |
| support | `U : Finset C` | a finite set of sites; every site is used once (squarefree) |
| bottom, top | `F X = .bot`, `F X = .top` | a subset whose label is $`\bot`$, or $`\top`$ |
| word count $`c_U(w)`$ | `wordCount F w U` | ordered partitions of $`U`$, empty parts allowed, with prescribed labels |
| pair profile | `pairProfile` | the multiplicity of each bit across the two sets |
| rank split | `exists_rankSplit_cubic` | a single allocation of the pair surplus for all biases |

| pair coefficient $`h_U`$ | `pairCoeff F U` | $`c_U(\bot\top)-\sum_{i<j}c_U(\mathsf a_i\mathsf a_j)`$ |
| vanishing row | `vanishType`, `vrows F U` | $`Y\subseteq U`$ with labels $`(\bot,\bot)`$, $`(\mathsf a_i,\bot)`$, or $`(\mathsf a_i,\mathsf a_j)`$ with $`i<j`$ |
| pair code $`\mathcal P_U`$ | `pairSpace F U` | bottom coefficient vectors whose function vanishes at every vanishing row; dimension $`h_U`$ |
| companion | `companion F U Y'` | test vector $`(-1)^{\lvert a\rvert}[a\subseteq U\setminus Y']`$ of the triangular argument |
| row of the values | `Mk.rowIndex` | the values in the order $`\top,\mathsf a_0,\dots,\mathsf a_{k-1},\bot`$ |
| state; arrow, receiver | `G → Fin 3`; `Mk.IsArrow`, `Mk.IsReceiver` | the place of every element among three sets; passing elements from the first set to the second and from the second to the third; a triple with a bottom at the first and a top at the third place |
| clone map | `cloneMap f ℓ` | the map on balls labelled by inputs: a set of balls goes to $`f`$ of the inputs it meets |
| occupancy | `BernoulliCube.occupied π` | the set of cells hit by a placement $`\pi`$ of balls |
| cube $`B_m`$ | `Cube m` | `Fin m → Bool`, ordered coordinatewise; its finite image laws and their closure $`U(B_m)`$ are those of `finiteImageLaws (Cube m)` |
| linear form, instance, valid | `LinForm (Cube m)`, `List (LinForm (Cube m)) × LinForm (Cube m)`, `QuadValid m` | an integer form in the atom masses, as a list of terms $`(v,c)`$; forms $`L_1,\dots,L_b,Z`$; $`\sum_jL_j^2-Z^2\ge0`$ on $`U(B_m)`$ |
| quadratic system, small | `QuadSystem`, `QuadSystem.Soluble`, `QuadSystem.Small` | a list of integer quadratic equations in natural unknowns; a natural solution; unknowns below $`475`$ and at most $`455`$ products |
| packed quartic question | `QuarticQuestion`, `quartMono` | digits $`n_0=1,\dots,n_{K-1}`$ with $`\sum_aw_a\,n_in_jn_rn_q=M(\sum n_i)^4`$ |
| equation, solvable | `PolyList` over $`\mathbb N`$, `PolyList.HasPosRoot` | an integer polynomial in $`z_0,z_1,\dots`$, as a list of monomials; it has a zero in positive integers |
| gadget | `QuadSystem.HoldsAt`, `QuadSystem.assemble` | a system on its own local unknowns, its first unknowns being inputs; placed after a main system |
| bitwise inclusion | `BitIncl u m` | every binary one of $`u`$ is a one of $`m`$; equivalent to $`\binom mu`$ odd |
| push-forward | `pushMass g μ` | the mass of $`b`$ is the total mass of the fibre $`g^{-1}(b)`$ |
| Bernoulli product on a cube | `bernWeight p`, `bernExp p`, `bernProb p`, `bernCov p` | independent bits of success probabilities $`p`$: the mass of a word, the expectation, the probability of an event and the covariance |
| reading law | `Laws.readingLaw p f` | the law of $`f(X)`$ for independent bits $`X`$ with success probabilities $`p`$ and a monotone $`f`$; a finite image law |
| isotonic projection | `isoProj p y` | the least-squares projection of $`y`$ onto the increasing functions, for the Bernoulli inner product |
| dual test | `dualTest p U H` | the probability that a word is kept by a rank scan of a random interval; the tool behind `contraction` |
| tag, payload, nominal mean | `join`, `tagMass μ b`, `payloadMean μ b j` | the $`22`$ tag bits and $`12`$ payload bits of $`B_{34}`$; the mass of a tag pattern; $`2^{22}\mu(\text{tag}=b,\ \text{bit }j\text{ set})`$ |
| center, display | `center k`, `Displays.NearCenter c b` | one of $`1260`$ eleven-element tag sets, any two of which differ by at least three deletions; the patterns within one deletion and one addition of a center |
| reset | `resetField`, `ResetInv` | the new success probability of a payload bit after a projection in one tag direction; the invariant carried through the tag directions |
| comparison law | `w12 s t` | the law on $`B_{12}`$ of three type counts and the signs between their slots; a finite image law at $`s=1/n`$ |
| report, guard, flag | `IntegerTest.guard i`, `cmpBit i j a`, `flag i j a` | a point of $`B_{12}`$; the presence bit of type $`i`$; the sign bit $`a\in\lbrace<,=,>\rbrace`$ of $`i`$ against $`j`$; the sign bit times both guards |
| three singletons | `singleExp s φ`, `IsSingle` | the law of the report of one weak order of three singletons, of weight $`s^{3-k}\prod_{l<k}(1-ls)/k!`$ for $`k`$ ranks |
| setup, small $`t`$ | `IntegerTest.Setup`, `smallT` | a full-support monotone reading of twelve bits within $`2t^{100}`$ of $`w_{12}(s,t)`$; the setups with $`t\le1/1000`$, written as a filter |
| projected chance | `Setup.U i j a` | $`p_i^{-1}P_K(B^a_{ij}-L(G_i-p_i))`$, $`L=t^{-30}`$: the chance of sign $`a`$ of $`i`$ against $`j`$ with the type $`i`$ averaged out |
| conditional expectation | `Setup.EH` | $`E[H\varphi]/E[H]`$, conditional on all three types being present |
| test | `Round.IsTest` | an increasing $`[0,1]`$-valued field with covariance at most $`t^{20}`$ with the own guard; the test estimate (8) holds against it |
| soft bin | `SoftBins.bump w δ θ m` | the difference of two ramps of width $`\delta`$ at consecutive walls of spacing $`w=s/3`$ |
| genuine payload laws, approximate solution | `LawSol`, `ApproxSol` | laws in $`U(B_{12})`$ on every display with every display residual at most $`\eta`$; readings that satisfy the relations of the construction up to $`\eta`$ |
| term, residual, forcing residual | `Term`, `resForm`, `residuals S`, `zForm` | $`c`$ times the mass of a payload event under the payload law of a display (`evMass`, `lawVal`); a list of terms that the intended law makes $`0`$; the output $`xz`$ of the gate multiplying $`x`$ and $`z`$ |
| glued law | `exists_glued_law` | one finite image law of $`B_{34}`$ with fair tags and a prescribed law on each display |
| moment vector, moment sets | `momentVec p f`, `momentSet`, `boundedMomentSet`, `indicatorMomentSet`, `meanOneMomentSet` | $`S\mapsto\mathbb E\prod_{i\in S}f_i`$ for increasing $`f_i`$ on one Bernoulli cube; $`M_n`$ (values $`\ge0`$), $`C_n`$ (values in $`[0,1]`$), the increasing indicators, the mean-one points of $`M_n`$ (§10) |
| moment polynomial, valid | `MomentPoly n`, `PolyList.eval`, `PolyList.Valid` | integer syntax $`\sum c\,k_{S_1}\cdots k_{S_r}`$; nonnegative on a set of moment vectors |
| homogeneous, incidence degree, partition polynomial | `PolyList.IsHomogeneous`, `PolyList.HasIncidenceDegree`, `PolyList.IsPartition` | every monomial has $`d`$ factors; every index lies in exactly $`r`$ factors of every monomial; the factors of every monomial are the blocks of a set partition |
| upper mass | `Cube.upperMass`, `Cube.mobius` | $`(J\nu)_S=\nu\lbrace v\ge S\rbrace`$, and its inverse Möbius transform |
| Sahi's functional, scale | `Sahi.sahiThree`; `Sahi.sahi`, `Sahi.sahiPower` | $`E_3`$ (§12.8); $`E_n`$ and $`E_n^{(q)}`$ (§13) |
| capped maximum, excess | `capMax`, `capSup`, `Wildness.capExcess` | $`A_F(\delta)`$, the maximum over the laws of $`U(B_m)`$ with $`\mu_\top\le\delta`$; the supremum over $`\mathcal F(B_m)`$; $`D(\delta)=A_f(\delta)-A_f(0)-\delta`$ (§11) |
| sample, ratio | `Wildness.sampleCap`, `Wildness.capRatio`, `Wildness.capRatioDom` | $`q_e(y)=\tau(4+y)2^{-3e-5}`$; $`R_e(y)=D(2q_e(y))/D(q_e(y))`$ on $`\lbrace y\in[0,1]:D(q_e(y))>0\rbrace`$ |
| display system | `Displays.IsDisplaySystem` | centers of $`B_d`$ whose near sets are pairwise cross-incomparable and avoid the top word |
| gate program, residual form | `GateMachine.GateProgram`, `GateMachine.ResForm`, `GateMachine.resMax` | slots, products and affine constraints; a rational linear form in the atom masses plus a slope times $`t`$; the largest absolute residual $`\eta`$ |
| representation, certificate, least height | `FourPortPrice.Representation`, `Representation.IsCertificate`, `Representation.leastHeight` | homogeneous integer quadratic forms in $`n_0,\dots,n_k`$; a natural zero with $`n_0=1`$ and ports $`j`$; $`R_j`$ |
| ramp, price | `FourPortPrice.ramp`, `FourPortPrice.pricePi` | $`\gamma_{jl}(t)`$; $`\pi_{jl}(t)=P_{jl}^2(\gamma_{jl}(t)/R_j)^M`$ with $`M=131076`$ |
| record, fixed table | `Wildness.Record`, `Wildness.fixedTable` | $`(a,b,p)`$ with the window $`(a/b,(a+2)/b)`$; the records of $`\varphi_i`$ at the odd addresses and the reading records at the even ones |
| reader data | `Wildness.ReaderData` | the sampler's bounds for one objective and the table, the only hypothesis of the readers |

## 6. Quadratic inequalities for image laws are undecidable

Which questions about the image laws of a Boolean cube $`B_m=\lbrace0,1\rbrace^m`$ can an algorithm answer? For $`m\ge34`$ it cannot decide whether an inequality $`\sum_jL_j(\mu)^2\ge Z(\mu)^2`$, with integer linear forms $`L_j,Z`$ in the masses, holds for all image laws $`\mu`$. The reason is explicit: one algorithm turns every integer polynomial $`P`$ into such an inequality, and the inequality fails for some image law exactly if $`P`$ has a zero in positive integers.

The statements are in `Undecidability/Statements` and `Undecidability/Explicit/Statements`; names without a prefix in §§6–11 are in `PosetLaws.Undecidability`.

### 6.1 The statements

**Setting.** $`B_m`$ is `Cube m := Fin m → Bool`, ordered coordinatewise with `false < true`, and $`U(B_m)`$ is the closure of $`\mathcal F(B_m)=`$ `finiteImageLaws (Cube m)` in $`\mathbb R^{B_m}`$ (the product topology). A law is a vector $`\mu`$ of *atom masses* $`\mu(v)`$, $`v\in B_m`$.

*Syntax* (`Syntax/Defs`, for any type of unknowns, with values in any commutative ring). An integer polynomial is a list of monomials, each an integer coefficient and the list of its factors (`PolyList σ`, with value `PolyList.eval`). An integer linear form is a list of terms $`(v,c)`$ (`LinForm σ`, `LinForm.eval`). Lists, integers and points of $`B_m`$ have Mathlib's `Primcodable` structure, so that "computable" makes sense. The equation $`P=0`$ in the unknowns $`z_0,z_1,\dots`$ is *solvable* if $`P`$ has a zero in positive integers (`PolyList.HasPosRoot`).

`PolyList.sub` concatenates the left terms with the negated right terms and `PolyList.sum`
flattens a list. These operations do not cancel monomials. `PolyList.IsReducedQuadratic` asks
that every term have degree one or two and that every degree-one coefficient be nonnegative.
Renaming preserves the condition even when variables are identified, and the test is primitive
recursive (`IsReducedQuadratic.relabel`, `primrecPred_isReducedQuadratic`).

`PolyList.rePred_hasPosRoot` enumerates the solvable equations. A finite list of natural numbers
encodes their positive values by adding one to each entry, with default value one. Composing
the reduction to halting with `exists_primrec_haltSet_iff_hasPosRoot` gives one computable
transformation to equations in variables $`0,\dots,8`$ of uniformly bounded degree, preserving
solvability (`PolyList.exists_computable_nine_unknowns`).

An *instance* is a list of linear forms $`L_1,\dots,L_b`$ in the atom masses and one more form $`Z`$. It is *valid* (`QuadValid m`) if

```math
\sum_{j=1}^bL_j(\mu)^2-Z(\mu)^2\ \ge\ 0\qquad\text{for every }\mu\in U(B_m)
```

(`oneNegSquare` is the left side). A constant is a multiple of the total mass.

**Equations become inequalities**, for every $`m\ge34`$ (`Undecidability/Explicit/Cube`):

- `cubeEquationReduction : CubeEquationReduction`. One computable map turns an integer polynomial $`P`$, with any number of unknowns and of any degree, into an instance whose form $`Z`$ has nonnegative coefficients, such that three things are equivalent: $`P`$ has a zero in positive integers; the quadratic is negative at some law of $`\mathcal F(B_m)`$; it is negative at some law of $`U(B_m)`$. The map is `cubeInequality`, a program without choice and primitive recursive (`primrec_cubeInequality`).
- `cubeViolationComplete : CubeViolationComplete`. The violated instances with nonnegative $`Z`$ form a computably enumerable set, and every computably enumerable predicate reduces to it.
- `cubeInequalityOfProgram : CubeInequalityOfProgram`. One computable map turns a program into an instance that is valid exactly if the program does not halt on the input $`0`$.

Only the coefficients of the forms $`L_j`$ depend on $`P`$. The number of squares is $`6\,510\,389`$ for every $`P`$ (`length_cubeInequality`), and $`Z`$ is always the same form (`cubeInequality_snd`; `Undecidability/Explicit/Size`).

**Undecidability** (`Undecidability/Explicit/NotRE`), for every $`m\ge34`$:

- `quadraticValidityNotRE : QuadraticValidityNotRE`. The valid instances whose form $`Z`$ has nonnegative coefficients are not computably enumerable (`REPred`).
- `quadraticValidityUndecidable : QuadraticValidityUndecidable`. Validity is not decidable (`ComputablePred`), the valid instances are not computably enumerable, and validity is not decidable either among the instances whose form $`Z`$ has nonnegative coefficients.

**Two facts for every $`m`$:**

- `quadraticValidityFinite : QuadraticValidityFinite`. An instance is valid on $`U(B_m)`$ exactly if the quadratic is nonnegative on $`\mathcal F(B_m)`$: the quadratic is continuous in $`\mu`$ (`continuous_oneNegSquare`; `Undecidability/QuadValidity/Lift`).
- `quadraticViolationRE : QuadraticViolationRE`. The invalid instances form a computably enumerable set (§6.10).

Points worth checking in `Undecidability/Statements`: it imports only `ImageLaws`, `Syntax/Defs` and Mathlib's `Mathlib.Computability.RE` (for `REPred` and `ComputablePred`); the order on `Cube m` is the pointwise order; `QuadValid` quantifies over the closure; the nonnegativity of $`Z`$ is $`\forall t\in e.2,\;0\le t.2`$.

### 6.2 The plan of the proof

```math
P\ \xrightarrow{\ \text{registers}\ }\ S\ \xrightarrow{\ \text{display}\ }\ (L,Z)\ \text{on }B_{34}\ \xrightarrow{\ \text{lift}\ }\ (L',Z')\ \text{on }B_m .
```

1. **A quadratic system of bounded size** (§6.3; `equationSystem`). The equation $`P=0`$ becomes a system $`S`$ of quadratic equations over $`\mathbb N`$ with unknowns below $`475`$ and at most $`455`$ products (`QuadSystem.Small`). It is soluble exactly if $`P`$ has a zero in positive integers (`soluble_equationSystem_iff`).
2. **The display construction** (§6.5–§6.9; `instanceOf`). A small system $`S`$ and a *penalty* $`h\in\mathbb N`$ give an instance on $`B_{34}`$ with the quadratic $`h^2\sum r^2-z^2`$. The cube is $`22`$ tag bits and $`12`$ payload bits: the tag bits display $`1260`$ separate laws on the payload; linear residuals $`r`$ implement the products and powers of the system and test that certain numbers are integers; $`z`$ is a high power of a free scalar. If $`S`$ is soluble, the instance is violated for every penalty (`not_quadValid_instanceOf`). If $`h\ge`$ `penalty S` $`=(2^{98}(K+1))^3`$, with $`K`$ the sum of the absolute values of the coefficients of $`S`$, then a violation gives a solution (`soluble_of_not_quadValid`). So for this $`h`$ the instance is valid exactly if $`S`$ is not soluble (`quadValid_instanceOf_iff_not_soluble`).
3. **Larger cubes** (§6.4; `liftInstance`): a law on $`B_m`$ is read through its first $`34`$ bits.

The composition is `cubeInequality hm P = liftInstance hm (systemInequality (equationSystem P))`, where `systemInequality S` is the instance with the penalty `penalty S`. This proves `tfae_cubeInequality` and `cubeEquationReduction`.

**From equations to undecidability** (`Syntax/Equation`). Jones's theorem on nine unknowns (Mrdp's `Mrdp.Jones.jonesNineUnknowns`) gives a primitive recursive family of equations in nine unknowns and of bounded degree, one for each program, such that the equation is solvable exactly if the program halts on the input $`0`$ (`exists_primrec_haltSet_iff_hasPosRoot`). So every computably enumerable predicate reduces to solvability (`REPred.manyOneReducible_hasPosRoot`), and a predicate $`q`$ is not computably enumerable if some algorithm $`F`$ satisfies "$`q(F(P))`$ if and only if $`P=0`$ is not solvable" (`not_rePred_of_iff_not_hasPosRoot`). With $`F=`$ `cubeInequality` this is `quadraticValidityNotRE`.

`Undecidability/HilbertTenth` states Hilbert's tenth problem itself: one integer polynomial $`M(w,z_1,\dots,z_9)`$ for which no algorithm decides, given a positive integer $`w`$, whether there is a zero in positive integers (`exists_mvPolynomial_nine_not_computablePred`), and the undecidability for all polynomials (`Mrdp.PolyExpr.not_computablePred_exists_pos_root`).

**Files:** `Syntax/Defs`, `Syntax/PolyList`, `Syntax/LinForm`, `Syntax/Equation`, `Undecidability/HilbertTenth`, `Undecidability/Explicit/Statements`, `Cube`, `Size`, `NotRE`.

### 6.3 From an equation to a small quadratic system

A *quadratic system* (`Undecidability/QuadSystem`) is a list of equations $`\sum c\,n_in_j+\sum c\,n_i+c_0=0`$ in unknowns $`n_0,n_1,\dots`$, with integer coefficients, given by the lists of its terms (`QuadEq`, `QuadSystem`, `QuadEq.eval`). It is `Soluble` if it holds at some $`n:\mathbb N\to\mathbb N`$, and `Small` if its unknowns have indices below $`475`$ and there are at most $`455`$ quadratic terms in all.

**Statement** (`Undecidability/Explicit/Equation`). `equationSystem P` is small for every $`P`$ (`small_equationSystem`), it is soluble exactly if $`P`$ has a zero in positive integers (`soluble_equationSystem_iff`), and it is primitive recursive in $`P`$ (`primrec_equationSystem`).

**Plan.** An equation in any number of unknowns becomes a system of quadratic equations with natural coefficients in many *digits*; such a system is one quartic equation; and the quartic equation is packed into a bounded number of registers.

**Digits** (`Equation.equations`). Write a positive unknown as $`z_i=y_i+1`$. The digits are $`n_0=1`$, the numbers $`y_i`$, and one digit for the product of the first $`j`$ factors of the $`m`$-th monomial, $`j\ge1`$ (`Equation.prodDigit`). A partial product is the previous one times $`y_i+1`$ (`Equation.factorEq`), and one more equation says that the monomials with a positive coefficient have the same sum as the others (`Equation.sumEq`). These are equations $`L=R`$ between quadratic forms with natural coefficients (`NatQuadEq`), and they have a solution exactly if $`P`$ has a zero in positive integers (`Equation.exists_eval_equations_iff`).

**One quartic equation** (`Registers/QuarticForm`, `Registers/Quartic`). Equations $`L=R`$ hold together iff $`\sum(L^2+R^2)=\sum2LR`$ (`sum_sq_add_sq_eq_iff`). Both sides are quartic forms with natural coefficients $`\mathrm{pos}_a`$, $`\mathrm{neg}_a`$ at the multi-indices $`a=i+Kj+K^2r+K^3q`$ (`quartIndex`, `quartEval`). With $`M=\sum_a\mathrm{neg}_a`$ and $`w_a=M+\mathrm{pos}_a-\mathrm{neg}_a\ge0`$ the system has a solution with $`n_0=1`$ iff there are natural digits $`n_0=1,n_1,\dots,n_{K-1}`$ with

```math
\sum_{a<K^4}w_a\,n_in_jn_rn_q=M\Big(\sum_{i<K}n_i\Big)^4,\qquad a=i+Kj+K^2r+K^3q
```

(`quarticQuestion_quarticDatum_iff`): the monomials $`n_in_jn_rn_q`$ (`quartMono`) add up to $`(\sum_in_i)^4`$ (`sum_quartMono`). This is the *quartic question* on the datum $`(K,M,w)`$ (`QuarticQuestion`).

**Binary digits** (`Tools/NumberTheory/BinaryDigits`). The packing reads numbers as words of digits in a large radix and tests digits by bitwise inclusion: `BitIncl u m` says every binary one of $`u`$ is a one of $`m`$. Four facts carry it.

- *Lucas modulo* $`2`$ (`odd_choose_iff_bitIncl`): $`\binom mu`$ is odd iff `BitIncl u m`. Strong induction on $`m`$, splitting off the lowest bit (`bitIncl_iff_div_two`) and using Mathlib's one-step Lucas congruence at $`p=2`$.
- *Digits.* A word $`\sum_{i<N}c_iT^i`$ with all $`c_i<T`$ is below $`T^N`$ and has the $`c_i`$ as its base-$`T`$ digits (Mrdp's `Nat.sum_range_mul_pow_lt`, `Nat.sum_range_mul_pow_div_pow_mod`). So $`(1+T)^m`$ has the digit $`\binom mu`$ at $`u`$ when $`2^m<T`$ (Mrdp's `Nat.choose_eq_add_one_pow_div_pow_mod`), and the product of two words with $`N`$ digits $`c_a\le C`$, $`v_i\le V`$ has the convolution $`\sum_ac_av_{N-1-a}`$ as its digit at $`N-1`$ as soon as $`NCV<B`$: every digit of the product is a sum of at most $`N`$ products, so there are no carries (`mul_sum_div_pow_mod`).
- *Masks.* Inclusion of words concatenated in the radix $`2^G`$ is inclusion field by field (`bitIncl_add_two_pow_mul`), and the numbers included in $`2^h-1`$ are those below $`2^h`$ (`bitIncl_two_pow_sub_one`). By induction on $`K`$, the numbers included in the mask $`(2^h-1)\sum_{i<K}(2^E)^i`$, $`h\le E`$, are exactly the words with $`K`$ radix-$`2^E`$ digits below $`2^h`$ (`bitIncl_mask_iff`).
- *Change of radix.* $`D\equiv b\pmod{D-b}`$, so a word in the radix $`D`$ and the word with the same digits in the radix $`b\le D`$ agree modulo $`D-b`$ (Mrdp's `Nat.sum_mul_pow_modEq`). With $`(D-1)\sum_{i<K}D^i=D^K-1`$ (`sub_one_mul_sum_pow`) this identifies masks given by their equation.

**Systems with gadgets** (`Undecidability/QuadSystem`). A system *holds* at $`n:\mathbb N\to\mathbb N`$ when every equation vanishes there (`QuadSystem.Holds`); at real unknowns an equation has the real value `QuadEq.evalR`, its integer value at natural unknowns (`QuadEq.evalR_natCast`). A *gadget* is a system on its own local unknowns, the first few of which are its inputs (`HoldsAt`). `assemble` places gadgets after the $`N`$ unknowns of a main system, each renamed (`QuadSystem.rename`) so that its inputs become given main unknowns and its other unknowns fresh ones. `soluble_append_assemble`: for gadgets well placed after the main unknowns (`QuadSystem.WellPlaced`), the main system with the placed gadgets is soluble exactly when the main system holds at some $`r`$ at which every gadget holds at its inputs. Unknowns and products add up (`varsLT_append_assemble`, `products_append_assemble`), which is how the size of `Small` is counted.

**Powers** (`Registers/Power`). `powSys` is a gadget of $`42`$ unknowns and $`29`$ quadratic term occurrences with inputs $`(a,k,m)`$ that holds exactly when $`a,k\ge1`$ and $`a^k=m`$ (`powSys_holdsAt`). The certificate is Matiyasevich's, as in Mathlib's `Pell.eq_pow_of_pell`: $`a^k=m`$ iff a Pell solution $`(x,y)`$ of index $`k`$ at a suitable base $`A>a`$ satisfies a congruence modulo a large $`t`$, and $`(x,y)`$ has index $`k`$ iff a system of Pell equations, congruences and divisibilities in further unknowns has a solution (`Pell.matiyasevic`). Each congruence becomes one linear equation in two quotients, each Pell equation $`x^2-(A^2-1)y^2=1`$ the quadratic equation $`x\,x+Y=A_2Y+1`$ with $`Y=y\,y`$ and $`A_2=A\,A`$ as unknowns, and each strict or weak inequality a slack.

**The packing** (`Undecidability/Registers`, `Registers/Packing`, `Words`, `Sound`, `Complete`). The map `Packing.pack` sends a datum $`(K,M,w)`$ to a small system with $`435`$ unknowns and $`308`$ quadratic terms (`Packing.small_regSystem`, `Packing.small_pack`). For $`K\ge1`$ and $`\lvert w\rvert=K^4`$ it is soluble exactly when the quartic question has a positive answer (`Packing.soluble_pack_iff`). The system is a constant template (`regSystem`: the main equations `mainSys`, the parameter equations `pins`, and nine `powSys` gadgets placed by `assemble`), into which the datum enters only through nine parameter registers fixed by linear equations (`packParams`). So `Packing.primrec_pack` is about a constant list plus computable parameters, and the size is checked by `decide` and `rfl`. The main equations hold at a point exactly when the structure `MainSpec` of the same equations in natural numbers holds (`holds_mainSys_pins_iff`: each integer equation is turned into a natural one by `eq_zero_iff_of_eq_natCast_sub`). The idea of a bounded number of registers is that of Hatami and Norine.

*Registers.* Radices $`b=2^h`$ and $`B=2^H`$ with $`H\ge Kh+1`$, $`H\ge K^4l+1`$, $`H\ge4h+K^4+l`$, where $`l-1`$ is the number of binary digits of $`\sum w`$ and $`b_0=2^l`$, and $`D_j=2^{K^jH}`$ for $`j\le4`$, so that $`D_0=B`$, $`D_j=B^{K^j}`$ and $`L=D_4`$. Four words $`U_j`$ in the radix $`D_j`$, with masks $`M_j`$ (`mask_eq`: $`(D_j-1)M_j=(b-1)(D_{j+1}-1)`$, so $`M_j`$ has $`K`$ digits $`b-1`$) and $`U_j\equiv z\pmod{D_j-b}`$, $`z=1+bq_z<B-b`$. A fifth word $`U_4`$ in the radix $`B`$ with the mask of $`K^4`$ digits $`b_0-1`$ and $`U_4\equiv z_0\pmod{B-b_0}`$, where $`z_0`$ is the number with the base-$`b_0`$ digits $`w`$, most significant first (`horner`). The words and masks, all below $`L`$, are concatenated in the radix $`L`$ to $`u`$ and $`m`$. One inclusion test checks all five inclusions: the oddness of the digit at $`u`$ of $`(T+1)^m`$ in the radix $`T=2^{m+1}`$ (Lucas modulo $`2`$). Nine powers are `powSys` gadgets: $`b`$, $`B`$, $`D_1,\dots,D_4`$, $`T`$, $`(T+1)^m`$ and $`T^u`$.

*Soundness* (`Packing.quarticQuestion_of_mainSpec`; `soluble_regSystem_iff` reduces a solution to the main equations `MainSpec` with the nine power facts `PowFacts`). The odd digit gives the inclusion of $`u`$ in $`m`$ (`bitIncl_of_odd_digit`), which splits into the five inclusions of the words in their masks (`bitIncl_concat_iff`). Each word of the first four then carries the base-$`b`$ digits $`n_i`$ of $`z`$ (`word_sound`, `Registers/Words`), the fifth the weights in reverse; $`n_0=1`$ because $`z=1+bq_z`$. The remainder $`S=U_0\bmod(B-1)`$ is $`\sum n_i`$ (`sum_digits_eq_mod`). The digit of $`U_0U_1U_2U_3U_4`$ at $`K^4-1`$ in the radix $`B`$, read by the divisions by $`N=B^{K^4-1}`$ and by $`B`$, is $`\sum_aw_a\,n_in_jn_rn_q`$ (`prod_strideWord`: the product of the four stride words `strideWord`, with the digits in the radices $`B^{K^j}`$, has the quartic monomials as digits; `readout_digit`, which needs $`K^4b^4b_0\le B`$ and uses `mul_sum_div_pow_mod` with $`C=(b-1)^4`$, $`V=b_0-1`$), and the main equations make it equal to $`M\,S^4`$. The three lower bounds on $`H`$ give the three radix bounds of both directions (`radix_bounds`).

*Completeness* (`Packing.exists_mainSpec_of_quarticQuestion`). Given digits $`n`$ answering the question, take $`h=\sum n_i+1`$, so that every digit is below $`b`$, and $`H`$ the sum of the three lower bounds. The words are the digit words $`\sum_in_iD_j^i`$ (the weights in reverse for the fifth), the masks the all-$`(b-1)`$ words (`word_complete`, `Registers/Words`), $`z`$ the base-$`b`$ word of the digits, and every other register is a quotient, remainder or slack of these.

**Files** (paths under `Undecidability/`, except the last): `QuadSystem`, `Explicit/Equation`, `Registers`, `Registers/QuarticForm`, `Registers/Quartic`, `Registers/Packing`, `Registers/Words`, `Registers/Sound`, `Registers/Complete`, `Registers/Power`; `Tools/NumberTheory/BinaryDigits`. **Uses:** Mrdp (`Nat.choose_eq_add_one_pow_div_pow_mod`), Mathlib's `Pell.matiyasevic`.

### 6.4 Larger cubes, and computability

**Larger cubes** (`Undecidability/QuadValidity/Lift`). For $`k\le m`$ an instance on $`B_k`$ is *lifted* to an instance on $`B_m`$ (`liftInstance`), which is valid on $`U(B_m)`$ iff the instance is valid on $`U(B_k)`$ (`quadValid_liftInstance_iff`).

- *The push-forward* of a mass vector along a map $`g`$ gives $`b`$ the total mass of the fibre $`g^{-1}(b)`$ (`pushMass g μ`, in BernoulliCube). A monotone $`g`$ carries $`U(P)`$ into $`U(Q)`$ (`Laws.pushMass_mem_closure`, §4.1).
- *Projection and padding* (`Undecidability/CubeLaws`). `Cube.proj` forgets all coordinates after the first $`k`$; `Cube.pad` fills them with `false`. Both are monotone, and `proj ∘ pad = id` (`Cube.monotone_proj`, `Cube.monotone_pad`, `Cube.proj_comp_pad`).
- *The lift of a form* (`LinForm.lift`). Each term $`(v,c)`$ of a form on $`B_k`$ becomes the terms $`(w,c)`$ for all $`w`$ above $`v`$ (the list `Cube.fibre`). So its value at $`\mu`$ is the value of the original form at the push-forward along `Cube.proj` (`LinForm.eval_lift`, `oneNegSquare_liftInstance`), and the coefficients, with their signs, are those of the original form (`LinForm.forall_lift_nonneg_iff`). The projection maps $`U(B_m)`$ into $`U(B_k)`$, and every law of $`U(B_k)`$ is the projection of its padding.

**The arithmetic of the syntax** (`Syntax/PolyList`, `Syntax/LinForm`). Sums are concatenations of lists; there is no cancellation. For constants, multiples, products, powers and substitution there are the values (`PolyList.eval_append`, `PolyList.eval_mul`, `PolyList.eval_subst`, …), bounds for the degree (`PolyList.degree_mul_le`, …), and primitive recursiveness (`PolyList.primrec_mul`, …). The quadratic of an instance is continuous and homogeneous of degree two (`continuous_oneNegSquare`, `oneNegSquare_smul`), has integer values at integers (`oneNegSquare_intCast`), and is the value of a polynomial as syntax (`oneNegSquarePoly`, `eval_oneNegSquarePoly`).

**Computability** comes from ComputableAnalysis: computably enumerable predicates are closed under $`\exists`$, conjunction and computable preimages (`REPred.exists`, `REPred.and`, `REPred.preimage`); integers, their sums, products and order are primitive recursive (`Primrec.int_add`, `Primrec.int_mul`, `Primrec.int_le`). In particular "every coefficient of $`Z`$ is nonnegative" is decidable (`computablePred_snd_nonneg`). The lists of points of a cube that the constructions use are computed without choice, in the order of the binary numbering (`cubeList`, `Undecidability/CubeNumbering`).

### 6.5 The Bernoulli cube, readings, and the isotonic projection

The display construction (§6.8) works with finite image laws of cubes written as laws of readings of independent bits. Its main tool is the projection onto the increasing functions, which lowers covariances with increasing functions by a controlled amount.

**The Bernoulli cube** (BernoulliCube: `BernoulliCube.Basic`, `BernoulliCube.Covariance`, `BernoulliCube.Extension`). On the cube `ι → Bool` with independent coordinates of success probabilities $`p`$ (`IsBias`: all $`p_i\in[0,1]`$; `FullSupport`: all $`p_i\in(0,1)`$), write `bernWeight p x` for the mass of a word $`x`$, `bernExp p f` for the expectation of a function $`f`$ (`BernoulliCube.Basic`) and `bernCov p f g` for the covariance (`BernoulliCube.Covariance`). Expectation is linear and monotone, the weights sum to one, and the expectation of the indicator of an event is the mass of the event (`bernExp_ite`). *Harris' inequality* (`bernCov_nonneg`): increasing functions are positively correlated; it is Mathlib's four functions theorem `fkg`. An expectation over a disjoint union of index sets integrates in two steps (`bernExp_sumElim`), and a function of the coordinates in the image of an embedding has the expectation of the marginal product (`bernExp_comp_embedding`). *Sampling* (`exists_sample`, in `BernoulliCube.Extension`): an increasing $`[0,1]`$-valued function $`h`$ is the success probability of an increasing bit on a larger cube, that is, there are fresh coordinates $`z`$ and a bit $`B(x,z)`$, increasing in both, with $`\mathbb E_z B(x,z)=h(x)`$ for every $`x`$. The bit is a threshold of the length of an initial run of successes of the fresh coordinates, whose biases are the successive ratios of the values of $`h`$.

**Readings.** The laws of monotone readings of independent bits, of full support, their closure and association are §4.1 and §4.2.

**The isotonic projection** (`Tools/Probability/IsotonicProjection`). For a full-support $`p`$, every function $`y`$ has a unique least-squares projection `isoProj p y` onto the closed convex cone of increasing functions, for the inner product $`\mathbb E[uv]`$. It is characterized variationally (`isoProj_eq_of_variational`): the residual $`y-Py`$ has inner product $`0`$ with $`Py`$ and nonpositive inner product with every increasing function, and also with every function that is increasing on each level set of $`Py`$ (`bernExp_sub_isoProj_mul_le_of_levels`). So the projection keeps the mean (`bernExp_isoProj`). It is increasing in the data (`isoProj_mono`), commutes with adding constants and with nonnegative scaling (`isoProj_add_const`, `isoProj_const_mul`), fixes increasing data and sends decreasing data to their mean (`isoProj_of_monotone`, `isoProj_of_antitone`). Data at most $`M`$ that equal $`M`$ on an upper set project to $`M`$ there, and dually on lower sets (`isoProj_eq_of_le_of_eq`, `isoProj_eq_of_ge_of_eq`).

**Statement** (`contraction`). For increasing $`f,g,V`$ and $`q=P(f-g)`$,

```math
\mathbb Eq=\mathbb Ef-\mathbb Eg,\qquad 0\ \le\ \mathbb E[(f-q)V]-\mathbb Eg\,\mathbb EV\ \le\ \mathop{\mathrm{cov}}(g,V).
```

Since $`\mathbb E[(f-q)V]-\mathbb Eg\,\mathbb EV=\mathop{\mathrm{cov}}(f,V)-\mathop{\mathrm{cov}}(q,V)`$, this says $`\mathop{\mathrm{cov}}(f-g,V)\le\mathop{\mathrm{cov}}(q,V)\le\mathop{\mathrm{cov}}(f,V)`$; also $`\mathop{\mathrm{cov}}(q,V)\ge0`$, since $`q`$ is increasing (`bernCov_isoProj_nonneg`). The projection lowers the covariance of $`f`$ with an increasing function by at most the covariance of $`g`$, the part subtracted before projecting.

**Proof.** The lower comparison $`\mathop{\mathrm{cov}}(f-g,V)\le\mathop{\mathrm{cov}}(q,V)`$ is the variational inequality (`bernCov_sub_le_bernCov_isoProj`). The upper comparison $`\mathop{\mathrm{cov}}(q,V)\le\mathop{\mathrm{cov}}(f,V)`$ is $`\mathbb E[(f-q)V]\ge\mathbb Eg\,\mathbb EV`$. It is first proved for $`V=1_U`$, $`U`$ an up-set (`bernExp_sub_isoProj_mul_indicator_nonneg`), with a *dual test* $`w`$ on the tied levels of $`H=q`$ (`Tools/Probability/IsotonicDual`). Its value $`w(x)`$ is the probability, over an independent word $`Y`$, that $`x`$ is kept by a *rank scan* of the interval $`[x\wedge Y,x\vee Y]`$ (`dualTest`): the rows $`x'`$ of the comparability matrix with columns $`y\in U\cap[x\wedge Y,x\vee Y]`$ and entries $`1_{x'\le y}`$ are scanned in the order of decreasing $`H`$, ties broken lexicographically, and a row is kept when it is outside the span of the earlier ones (`Tools/Probability/IsotonicScan`, on the general greedy scan of `Tools/LinearAlgebra/GreedyScan`). Counting the kept rows in each interval, and averaging over the pair $`(x,Y)`$ through its meet and join, $`\mu(x)\mu(y)=\mu(x\wedge y)\mu(x\vee y)`$, gives:

- $`w`$ is decreasing on each level of $`H`$ (`dualTest_antitone_of_eq`) and $`\mathbb Ew=P(U)`$ (`bernExp_dualTest`);
- $`\mathbb E[fw]\le\mathbb E[f1_U]`$ for increasing $`f`$ (`bernExp_mul_dualTest_le`);
- $`\mathbb E[Hw]=\mathbb E[H1_U]`$ (`bernExp_mul_dualTest_eq`);
- $`\mathbb E[gw]\ge\mathbb Eg\,P(U)`$ for increasing $`g`$ (`le_bernExp_mul_dualTest`).

A threshold (layer-cake) argument passes from up-sets to increasing $`V`$ (`sum_mul_nonneg_of_threshold`, `bernCov_isoProj_sub_le`).

The dual test is a *mediator* for $`U`$ along $`H`$ (`IsMediator`, `isMediator_dualTest`), and any mediator is enough for the contraction (`bernCov_isoProj_sub_indicator_le_of_isMediator`, `Tools/Probability/Mediator`).

**The case of equality** (`Tools/Probability/IsotonicForget`). A bit that never raises $`y`$ is forgotten by $`Py`$ (`isoProj_update_of_coordDeriv_nonpos`). So if $`\mathop{\mathrm{cov}}(f,V)=0`$, then $`P(f-g)`$ and $`V`$ are independent (`bernCov_comp_isoProj_sub_eq_zero`). The *nearest decreasing function* is `antiProj`, with the contraction in the other direction (`neg_bernCov_le_bernCov_antiProj_sub`, `Tools/Probability/NearestDecreasing`).

**Projections with a penalty** (`Tools/Probability/PenaltyProjection`). Let $`G`$ be increasing with mean $`g`$ and $`\Lambda\ge0`$. For increasing $`u`$ the projection $`S=P(u-\Lambda(G-g))`$ (`penaltyProj`) keeps the mean, $`0\le\mathbb E[(u-S)V]\le\Lambda\mathop{\mathrm{cov}}(G,V)`$ for increasing $`V`$ by the contraction (`bernExp_sub_penaltyProj_mul_mem`), and $`\mathbb E[(u-S)S]=\Lambda\mathop{\mathrm{cov}}(G,S)`$ by orthogonality (`bernExp_sub_penaltyProj_mul_comp`), so $`\mathop{\mathrm{cov}}(G,S)`$ has the order $`1/\Lambda`$. For $`0\le u\le G`$ the quotient $`S/g`$ is the *average* of $`u`$ over $`G`$ (`guardAverage`); the projected chances of §6.7 are of this form. For $`u=f(1-G)+G`$, $`0\le f\le1`$, the function $`(S-g)/(1-g)`$ is the *reset* of $`f`$ at $`G`$ (`guardReset`): it agrees with $`f`$ where $`G=0`$ up to $`\Lambda\mathop{\mathrm{cov}}(G,\cdot)`$ (`abs_guardReset_mul_sub_le`), has covariance at most $`1/(4\Lambda(1-g))`$ with $`G`$ (`bernCov_guardReset_self_le`), and is close to $`f`$ in mean square if $`f`$ has a small covariance with $`G`$ (`bernExp_guardReset_sub_sq_le`). For a family of $`0`$-$`1`$ functions with small pair covariances (`IsGuardFamily`, `Tools/Probability/GuardFamily`), resets at one function after the other with decreasing penalties replace an increasing function that is known on one pattern of the family by one that hardly feels the functions outside the pattern (`localize`, `Tools/Probability/Localization`). The reset and the localization are used in Percolation, not here.

**Files:** `Tools/LinearAlgebra/GreedyScan`, `Tools/Probability/IsotonicScan`, `IsotonicDual`, `IsotonicProjection`, `Mediator`, `IsotonicForget`, `NearestDecreasing`, `PenaltyProjection`, `GuardFamily`, `Localization`; `Tools/LinearAlgebra/LeadingPoints`, `ComparabilitySpace` (the points that the scan keeps, as the leading points of a space of functions). **Uses:** `BernoulliCube.Basic`, `BernoulliCube.Covariance`, `BernoulliCube.Increments`, `BernoulliCube.Extension` (BernoulliCube), Mathlib's `fkg`.

### 6.6 The display lemma

**Setting.** A word of $`B_{34}`$ is $`22`$ *tag* bits followed by $`12`$ *payload* bits (`Undecidability/QuadValidity/Layout`, §6.8): `join b y`. For a law $`\mu`$, `tagMass μ b` is the mass of the tag pattern $`b`$, and the *nominal mean* of the payload bit $`j`$ at $`b`$ (`payloadMean μ b j`) is $`2^{22}\mu(\text{tag}=b,\ \text{bit }j\text{ set})`$. A *tag neighbour* of $`b`$ (`flipTag b i`) differs from it in one tag bit.

**Statement** (`display_lemma`, in `Undecidability/QuadValidity/Converse`). Let $`\mu\in U(B_{34})`$, $`0\le\delta\le1/8`$ and let $`b`$ be a tag pattern. Suppose that every tag pattern $`b'`$ has $`\lvert2^{22}\,\mathrm{tagMass}(\mu,b')-1\rvert\le\delta`$, and that the nominal mean of each payload bit at $`b`$ differs by at most $`\delta`$ from its nominal mean at each tag neighbour of $`b`$. Then there is $`\nu\in U(B_{12})`$ with $`\lvert2^{22}\mu(b,y)-\nu(y)\rvert\le2^{80}\delta`$ for every $`y\in B_{12}`$. Nothing is assumed on second or higher payload moments at the neighbours.

**Proof.** The lemma holds for any $`d`$ tags and $`l`$ payload bits, with the constant `displayConst d l` $`=44\cdot8^d\,l(d+1)+1`$ (`exists_display_closure_explicit`, `Undecidability/Display/Closure`); `display_lemma` is the case $`d=22`$, $`l=12`$. The work is done on a finite full-support reading (`exists_display_finite`): there are a finite image law $`\nu`$ and a constant depending only on $`d`$ and $`l`$.

1. *Resetting one bit* (`Undecidability/Display/ResetStep`; tag patterns and the near-fair tag law in `Undecidability/Display/TagPatterns`). Each payload bit $`H`$ is reset in the tag directions $`r=0,\dots,d-1`$ in turn. With $`m=\mathbb ET_r`$ and $`P_K`$ the isotonic projection (§6.5), the new success probability is $`R^1h=m^{-1}P_K(T_rh-(T_r-m))`$ when $`b_r=1`$ and $`R^0h=(P_K(T_r\vee h-(T_r-m))-m)/(1-m)`$ when $`b_r=0`$ (`resetField`). It is an increasing $`[0,1]`$-valued field, sampled as a fresh increasing bit on an extended cube (`exists_sampleExt`; `IsCubeExt` tracks the extensions, which keep the law of every old function). Pinning the projection on an upper or a lower set (`isoProj_eq_of_le_of_eq`, `isoProj_eq_of_ge_of_eq`, §6.5) makes $`R^1h=1`$ on $`\lbrace h=1\rbrace`$ and $`R^0h=0`$ on $`\lbrace h=0\rbrace`$ (`resetField_true_eq_one`, `resetField_false_eq_zero`): a reset moves the bit in one direction only.
2. *One step* (`exists_reset_step`). The covariance contraction, applied to the two increasing halves $`D^+,D^-`$ of a tag pattern $`D=D^+-D^-`$, gives $`\mathbb E[D\,h']=2\,\mathbb E[D\,1_{T_r=b_r}\,h]+O(\delta)`$ for every pattern $`D`$ that avoids $`r`$.
3. *The invariant* `ResetInv` (`Undecidability/Display/Reset`): means against patterns of the tags not yet reset, cross means for the tags already reset, and agreement with the payload on the centre $`\lbrace T=b\rbrace`$. It passes from stage $`r`$ to $`r+1`$ (`resetInv_succ`): the one-directional change and the neighbour condition (`NbrClose`) turn the change of the mean on the centre into an $`L^1`$ bound. At stage $`d`$ every reset bit has covariance $`O(\delta)`$ with every tag and agrees with $`H`$ on the centre up to $`O(\delta)`$ (`exists_resetBit`; all payload bits at once, `exists_resetAll`).
4. *A Newman-type bound* (`abs_bernCov_ite_eq_le`, `BernoulliCube.Increments`): for monotone bit readings $`G`$ and $`T`$ of one Bernoulli cube, the covariance of the events $`\lbrace G=y\rbrace`$ and $`\lbrace T=c\rbrace`$ is at most the sum of the covariances of the pairs of single bits $`G_j,T_i`$, because $`\sum_jG_j\pm1_{G=y}`$ and $`\sum_iT_i\pm1_{T=c}`$ are increasing, so Harris' inequality applies to the four sign combinations. So the reset bits, nearly independent of the tags, have an unconditional law, a finite image law, within $`O(\delta)`$ of the nominal payload law at $`b`$ (`abs_display_estimate`).
5. *Closure laws.* A reading $`\eta`$-close to $`\mu`$ (`exists_reading_near`) gives a law within $`C\delta+\varepsilon`$ for every $`\varepsilon>0`$, and a limit point in the compact set $`U(B_{12})`$ (`isCompact_closure_finiteImageLaws`) gives the law within $`C\delta`$ (`exists_forall_abs_sub_le_of_isCompact`); the tag mass and payload means of a reading of $`d+l`$ bits are sums of its law (`sum_readingLaw_append`, `sum_filter_readingLaw_append`).

**Files:** `Undecidability/Display/TagPatterns`, `ResetStep`, `Reset`, `Closure`. **Uses:** §6.5, `Tools/Probability/IsotonicBounds` (§12.5), `Undecidability/QuadValidity/Layout` (§6.8).

### 6.7 The comparison laws and the integer test

The construction (§6.8) must force a real number $`1/s`$ to be an integer by linear conditions on laws of $`B_{12}`$, the payload. For this there is a family of laws $`w_{12}(s,t)`$ on $`B_{12}`$, given by explicit polynomials in $`s,t`$ and a finite image law at $`s=1/n`$; and a *robust integer test*: a closure law near $`w_{12}(s,t)`$ makes $`1/s`$ nearly an integer.

**The comparison law** (`Undecidability/CombLaw`, with `CombLaw/Defs`, `Names`, `Law`, `Coefficients`, `Realization`). Three *types* $`i=0,1,2`$ get independent counts $`c_i\in\lbrace0,1,2,3\rbrace`$ with weights $`1,\ t,\ b\,t^2,\ t^3`$, $`b=(1-s)/2`$ (`countWeight`), normalized by $`D_0=1+t+bt^2+t^3`$ (`countNorm`). A type with count one or two has that many *slots* (the two slots of a type in strictly increasing order). A weak order of the present slots with $`k`$ distinct ranks has weight $`s^{d-k}\prod_{l<k}(1-ls)/(b^ek!)`$, with $`d`$ the number of slots and $`e`$ the number of types with two slots (`orderWeight`). The law $`w_{12}(s,t)`$ (`w12`) reports $`12`$ bits: the three presence bits $`c_i\ge1`$ and, for each of the three pairs of types and each sign $`<,=,>`$, whether the sign occurs between a slot of one and a slot of the other (empty if a count is zero, full if a count is three).

**Statements.**

- For $`0<s<1/6`$ and $`t>0`$, $`w_{12}(s,t)`$ is a probability law (`w12_nonneg`, `sum_w12`).
- For $`n\ge7`$ and $`0<t\le1`$, $`w_{12}(1/n,t)`$ is a finite image law (`w12_mem_finiteImageLaws`). It is the law of an explicit monotone reading (`realMap`, `readingLaw_realMap`): per type, $`n`$ *hit* bits, one for each name in $`\lbrace1,\dots,n\rbrace`$, of probability $`t/(n+t)`$ (odds $`t/n`$), and one independent *override* bit (`typeBias`); the count is three on an override and otherwise the number of hits capped at three, and a type with count one or two names its hits. The order weights at $`s=1/n`$ count assignments of uniform names: a weak order with $`k`$ ranks is produced by $`\binom nk`$ name sets (`card_filter_cfgRank`), by a bijection with $`k`$-subsets through dense ranks (`Tools/Combinatorics/RankIn`: `rankIn`, `image_rankIn`, with `sum_pi_prod_fiber` of `BernoulliCube.Product` for regrouping product weights along fibres). So $`\sum\text{orderWeight}=1`$ at $`s=1/n`$ (`sum_orderWeight_inv_nat`), and it extends to every $`s\ne1`$ as a polynomial identity (`sum_orderWeight`). In general, for given counts $`c`$ let `countExp s c φ` be the mean of a function $`\varphi`$ of the report; $`b^{e(c)}\,\mathtt{countExp}`$ is a polynomial in $`s`$ (`numPoly`, `eval_numPoly`), so an identity between two such means that holds at $`s=1/n`$ for all $`n\ge2`$ holds for every $`s\ne1`$ (`countExp_eq_of_inv_nat`).
- $`720\,D_0^3\,w_{12}(s,t)(y)=\sum_{a<6,\,j<10}c(y,a,j)\,s^at^j`$ with integer coefficients $`c(y,a,j)`$ (`w12_eq_combCoeff`, `combCoeff`): a polynomial of degree at most five in $`s`$ and nine in $`t`$, because the factors $`b`$ cancel. The linear residuals of §6.8 compare a display with this polynomial.
- The mass of the payloads with no presence bit set is $`1/D_0^3`$ (`sum_w12_noGuard`). It pins the free parameter $`q`$ of the construction.

**The robust integer test** (`Undecidability/IntegerTest`, `Undecidability/IntegerTest/*`). **Statement** (`integer_test_explicit`): let $`0<s<1/6`$ and $`0<t\le1/1000`$. If some $`\nu\in U(B_{12})`$ has $`\sum_y\lvert w_{12}(s,t)(y)-\nu(y)\rvert\le t^{100}`$, then $`1/s`$ is within $`2^{51}\,t^{1/16}s^{-7}`$ of an integer. This is the longest proof of §6; it is described below in the order of its files, and `IntegerTest/X` stands for `Undecidability/IntegerTest/X`. The estimates have numbers, in this guide and in the Lean files: (3) the residual of the projection (the contraction of §6.5), (6) leakage and covariances, (7) square bounds, (8) the test estimate, (9) the conditional factorization, (10) the tie variance, (11) the pair-tie bound. All constants are explicit in Lean; here they are written as $`O(\cdot)`$.

**Reduction to the bin masses** (`Undecidability/IntegerTest`, `Tools/Analysis/NearInteger`). A closure law $`\nu`$ within $`t^{100}`$ of $`w_{12}(s,t)`$ is replaced by a full-support reading within $`2t^{100}`$ (`exists_reading_near`, §6.5, with an error of $`t^{100}/4096`$ at each of the $`2^{12}`$ atoms). The core is `integer_test_bins`: for $`0<s<1/6`$, $`0<t\le1/1000`$ and every monotone reading of a full-support Bernoulli product within $`2t^{100}`$ of $`w_{12}(s,t)`$ there are $`M\le4/s`$ *bins* and numbers $`a_k,b_k\in[0,1]`$ with

```math
\sum_ka_k=1,\qquad a_k\lvert b_k-s\rvert+b_k\lvert a_k-s\rvert\ \le\ C\,t^{1/16}s^{-3}\quad\text{for every }k,\qquad C=2^{48}.
```

The numbers are the chances, conditional on all three types being present, that the projected ranks of two types lie in the $`k`$-th bin of width $`s/3`$ (below). The scalar steps are in `Tools/Analysis/NearInteger`: $`s\,a\lvert a-s\rvert\le a\lvert b-s\rvert+b\lvert a-s\rvert`$ for $`a,b\in[0,1]`$ (`mul_mul_abs_sub_le`), so $`a_k\lvert a_k-s\rvert\le Ct^{1/16}s^{-4}`$ and each $`a_k`$ is within $`\eta=2Ct^{1/16}s^{-5}`$ of $`0`$ or $`s`$ (`le_or_abs_sub_le_of_mul_abs_sub_le`); and $`M`$ numbers that sum to one and are each within $`\eta`$ of $`0`$ or $`s`$ put $`1/s`$ within $`M\eta/s`$ of an integer (`exists_int_abs_inv_sub_le`), which is at most $`8C\,t^{1/16}s^{-7}`$ for $`M\le4/s`$. `integer_test_bins` is `exists_bins` (below), which is stated for setups: a reading as in the statement is one.

**The idea.** The presence bits are *guards* $`G_i`$ of the three types, of probability $`p_i\approx t`$. Each sign bit, with its two guards, is a function $`B^a_{ij}`$ of the report; the projection onto the increasing functions of $`B^a_{ij}-L(G_i-p_i)`$ with the huge penalty $`L=t^{-30}`$ has the mean of $`B^a_{ij}`$ and almost no covariance with $`G_i`$: it *averages the type $`i`$ out*, and every increasing test with small covariance with $`G_i`$ cannot tell it from $`B^a_{ij}`$ (the contraction of §6.5). On the event $`H`$ that all three types are present, which has probability $`\asymp t^3`$, the report is that of three singletons up to $`O(t)`$, so these projected chances behave like conditional probabilities of one weak order of three singletons, and can be rounded.

**The setting** (`IntegerTest/Setup`). *Reports.* A report is a point $`y`$ of $`B_{12}`$. The guard $`G_i`$ (`guard i`) is the presence bit of type $`i`$. The sign bit `cmpBit i j a`, $`a\in\lbrace<,=,>\rbrace`$ (numbered $`0,1,2`$), says that the sign occurs between a slot of $`i`$ and a slot of $`j`$; reversing the pair reverses the sign (`sgnPos`, `revSign`). The *flag* (`flag i j a`) is the sign bit times both guards, `allGuard` is $`G_0G_1G_2`$, and `uniq j k a` is the flag of $`j`$ against $`k`$ times the absence of the other two signs. All guards, sign bits and flags are increasing in the report. The *price function* `priceFn i j k` sums, over the ten triples $`(a,u,v)`$ of `doubleReports`, the reports of two draws that one draw cannot give, the product of `uniq j k a` and the flags of $`i`$ against $`j`$ with sign $`u`$ and against $`k`$ with sign $`v`$. `Setup.lean` is also the basic API of the setting: the ranges (`guard_mem_Icc`, `flag_mem_Icc`, `uniq_mem_Icc`, `Setup.U_mem_Icc`, … as conjunctions $`0\le\cdot\le1`$), monotonicity and pair dependence of the report functions and the fields, and the algebra of `EH`. Expectations and covariances on a setup are `bernExp σ.p` and `bernCov σ.p` of `Tools/Probability` directly.

*Three singletons* (`Tools/Combinatorics/WeakOrders`, `IntegerTest/Setup`). A weak order of three names is a map $`x:\lbrace0,1,2\rbrace\to\lbrace0,1,2\rbrace`$ whose ranks form an initial segment (`IsRanking`; there are $`13`$, `card_isRanking`); with $`k`$ distinct ranks its weight is $`s^{3-k}\prod_{l<k}(1-ls)/k!`$ (`orderWeight₃`), and its report (`singleReport`) has all guards on and the sign bits of the comparisons of ranks. `singleExp s φ` is the expectation of $`\varphi`$ under these weights, the *law of three singletons*; `IsSingle` and `notSingle` tell whether a report is such a report. `refExp s t φ` is the expectation under $`w_{12}(s,t)`$, `refGuard s t` is $`(t+bt^2+t^3)/D_0`$, and `PairDep i j φ` says that $`\varphi`$ depends only on the two guards and three sign bits of the pair $`\lbrace i,j\rbrace`$. Two constants: `doubleWeight s` $`=(1-s)(1+3s)(1-2s)/6`$ and `nameBelow s` $`=(1-s)(1-2s)/3+s(1-s)/2`$.

*Setups.* A `Setup` is a full-support monotone reading `f` of twelve bits, with $`0<s<1/6`$, $`t>0`$ and law within $`2t^{100}`$ of $`w_{12}(s,t)`$ (`Setup.near`). On a setup, `bernExp` and `bernCov` are the expectation and covariance of the input product (§6.5), `rd φ` is a function of the report read on the inputs, and: the guard field $`G_i`$ (`Setup.G`), the flag field $`B^a_{ij}`$ (`Setup.B`), $`H=G_0G_1G_2`$ (`Setup.H`), $`p_i=EG_i`$ (`Setup.pr`), $`L=t^{-30}`$ (`Setup.L`), the isotonic projection $`P^a_{ij}=P_K(B^a_{ij}-L(G_i-p_i))`$ (`Setup.P`), the *projected chance* $`U^a_{ij}=P^a_{ij}/p_i`$ (`Setup.U`), and the expectation conditional on all three types, $`E_H\varphi=E[H\varphi]/E[H]`$ (`Setup.EH`).

*Uniform estimates.* Every estimate holds for all setups with $`t\le1/1000`$ (`tMax`), with an explicit constant, uniformly in $`s`$ and in the reading. It is written as $`\dots\le c\,(\sigma.t)^e`$ eventually along the filter `smallT` of these setups, so that estimates combine with `filter_upwards`; the lower-level statements are exact inequalities on one setup, and the powers of $`t`$ are collected at the end.

**The reference facts** (`IntegerTest/ReferenceCounts`, `ReferenceReports`, `Reference`; namespace `IntegerTest.Ref`). They concern $`w_{12}(s,t)`$ alone. The law is a mixture, over the count patterns $`c\in\lbrace0,\dots,3\rbrace^3`$ with probabilities $`t^{\sum c_i}b^{e(c)}/D_0^3`$ (`countProb`, `countProb_eq`), of the laws of the reports of the valid rankings of $`c`$ weighted by `orderWeight` (`countExp`; `refExp_eq_sum_countExp`). Each pattern has probability at most $`t^{\sum c_i}`$, so a function bounded by $`M`$ receives at most $`64Mt^m`$ from the patterns with at least $`m`$ names (`abs_refExp_sub_sum_le`, $`0<t\le1`$): these are the *count tails*, which say that each count differs from one with probability $`O(t)`$. At $`s=1/n`$, `countExp` is the average over the configurations of uniform names (`countExp_inv_nat_mul`). With `countExp_eq_of_inv_nat` this gives the *marginalization*: a function of the report of the pair $`\lbrace i,j\rbrace`$ and its two guards (`PairDep`) has the same `countExp` whatever the count of the third type (`countExp_update_of_pairDep`), and that count factors out of the sum over patterns (`sum_prod_mul_of_update`); this is proved per count pattern. The small patterns are enumerated (`decide +kernel`): the valid rankings of three singletons (`c111`) are the $`13`$ weak orders, so `countExp s c111 = singleExp s` (`countExp_c111`); the $`31`$ valid rankings of one doubleton of type $`d`$ and two singletons (`cPat d`) are enumerated by four ranks below four (`embQ`). The redraw prices vanish on three singletons and when an opponent is doubled; with the averaged type doubled the rankings with three and with four ranks carry total price six and four, so $`b\cdot\mathtt{countExp}=6g_3+4g_4=\mathtt{doubleWeight}(s)`$ with $`g_k=s^{4-k}\prod_{l<k}(1-ls)/k!`$ (`countExp_cPat_priceFn`): one kernel `decide` over the $`256`$ rank quadruples gives the price (`sum_quadPrice`), and when the averaged type is a singleton a priced triple contradicts transitivity. The five facts of `IntegerTest/Reference` follow, uniform in $`0<s<1/6`$, with explicit constants:

- `refExp_guard`: a guard has probability `refGuard s t`;
- `refExp_guard_mul_of_pairDep`: the omitted guard is independent of any function of a pair report and its two guards, $`E_w[G_k\varphi]=\mathtt{refGuard}\cdot E_w[\varphi]`$ for $`\varphi`$ of the pair $`\lbrace i,j\rbrace`$ (exact, for $`t\le1`$);
- `refExp_tail_le`: the event that both guards of a pair are on but the pair does not carry exactly one sign has probability $`O(t^3)`$, and $`O(t^4)`$ jointly with the third guard;
- `abs_refExp_allGuard_mul_sub_le`: conditional on all three types present the report has the law of three singletons up to $`O(t)`$, $`\lvert E_w[G_0G_1G_2\varphi]-\mathtt{refGuard}^3\,\mathtt{singleExp}\,\varphi\rvert=O(t^4)`$ for $`\lvert\varphi\rvert\le1`$;
- `refExp_priceFn_le`: the redraw prices, $`E_w[\mathtt{priceFn}]\le t^4\,\mathtt{doubleWeight}(s)+O(t^5)`$.

**Transfer to the reading** (`IntegerTest/Primitive`; the law of three singletons in `IntegerTest/Singletons`, `singleExp_expand`). A function of the twelve bits bounded by $`c`$ has expectations under the reading and under $`w_{12}`$ within $`2ct^{100}`$ (`Setup.abs_E_rd_sub_refExp_le`), since the two laws are within $`2t^{100}`$. The five facts therefore pass to every setup, for small $`t`$: $`p_i=t+O(t^2)`$ (`abs_pr_sub_le`, `eventually_pr_bounds`); $`\mathop{\mathrm{Cov}}(G_k,\varphi)=O(t^{100})`$ for $`\varphi`$ of the pair $`\lbrace i,j\rbrace`$ (`abs_cov_G_rd_le`); $`EH=p_0p_1p_2+O(t^{100})\asymp t^3`$ (`abs_E_H_sub_le`, `eventually_E_H_bounds`); the count tails (`E_tail_le`); $`\lvert E_H\varphi-\mathtt{singleExp}\,\varphi\rvert=O(t)`$ for $`\lvert\varphi\rvert\le1`$ (`abs_EH_rd_sub_singleExp_le`); and the redraw prices $`E[\mathtt{priceFn}]\le t^4\,\mathtt{doubleWeight}(s)+O(t^5)`$ (`E_rd_priceFn_le`). The values of the law of three singletons that the later steps use are computed here by finite sums: $`P(i<j)=(1-s)/2`$, $`P(i=j)=s`$ (`singleExp_cmpBit_lt`, `singleExp_cmpBit_eq`), and $`i`$ strictly lowest, or strictly highest, has probability `nameBelow s` (`singleExp_low`, `singleExp_high`); the conditional probability of a report that is not that of three singletons is $`O(t)`$.

**Covariance comparisons** (`BernoulliCube.Covariance`). The tests of the test estimate (8) form a class closed under the operations of the proof, by comparisons of covariance on a Bernoulli product. Against an increasing $`V`$, covariance grows along increasing differences: $`\mathop{\mathrm{Cov}}(A,V)\le\mathop{\mathrm{Cov}}(C,V)`$ when $`C-A`$ is increasing (`bernCov_le_bernCov_of_monotone_sub`, from Harris' inequality). Hence for increasing $`[0,1]`$-valued $`X,Y`$: $`\mathop{\mathrm{Cov}}(XY,V)\le\mathop{\mathrm{Cov}}(X,V)+\mathop{\mathrm{Cov}}(Y,V)`$, since $`X+Y-XY=1-(1-X)(1-Y)`$ is increasing (`bernCov_mul_le`); and, for increasing $`X,Y`$, $`\mathop{\mathrm{Cov}}(\max(X,Y),V)\le\mathop{\mathrm{Cov}}(X,V)+\mathop{\mathrm{Cov}}(Y,V)`$, since $`X+Y-\max(X,Y)=\min(X,Y)`$ (`bernCov_max_le`). Covariance is additive over finite sums (`bernCov_finset_sum_left`).

**The projected chances: (3), (6)–(8)** (`IntegerTest/ProjectionsResidual`, `ProjectionsBounds`, `Projections`). Fix the averaged type $`i`$ and its opponents $`j,k`$. Each estimate is proved first as an exact inequality on one setup (namespace `IntegerTest.Proj`), then made asymptotic with the transferred facts and the arithmetic of the powers of $`t`$ (`Projections`).

- *(3), the residual* (`E_P`, `residual_nonneg`, `residual_le`). The projection with a penalty of §6.5 gives $`EP^a_{ij}=EB^a_{ij}`$ (so $`p_iEU^a_{ij}=EB^a_{ij}`$, `pr_mul_E_U`) and $`0\le E[(B^a_{ij}-P^a_{ij})V]\le L\mathop{\mathrm{Cov}}(G_i,V)`$ for every increasing $`V`$.
- *(6), leakage and covariances.* $`E[U^a_{ij}(1-G_j)]=O(t^{69})`$ (`E_U_mul_one_sub_G_le`): by (3) at $`V=G_j`$, as $`B^a_{ij}`$ vanishes off $`G_j`$. $`\mathop{\mathrm{Cov}}(G_i,U^a_{ij})=O(t^{29})`$ (`cov_G_U_self_le`): the orthogonality $`E[(B-P)P]=0`$ of the projection gives $`L\mathop{\mathrm{Cov}}(G_i,P)=E[BP-P^2]\le EB/4`$, so $`\mathop{\mathrm{Cov}}(G_i,U)\le t^{30}/4`$ exactly. $`\mathop{\mathrm{Cov}}(G_k,U^a_{ij})=O(t^{99})`$ for the omitted guard (`cov_G_U_other_le`): by the contraction $`\mathop{\mathrm{Cov}}(G_k,P)\le\mathop{\mathrm{Cov}}(G_k,B)`$ and the reference independence.
- *(7), square bounds.* With $`U=\sum_aU^a_{ij}`$: $`E[G_k(U-G_j)^2]=O(t^3)`$ (`E_G_mul_sum_U_sub_sq_le`) and $`E_H[(U-1)^2]=O(t)`$ (`EH_sum_U_sub_one_sq_le`). The residual (3) at $`G_jG_k`$ (upper sign, with Harris' inequality for $`E[G_iG_jG_k]\ge p_iE[G_jG_k]`$) and at $`UG_k`$ (lower sign) give $`p_iE[G_k(U-G_j)^2]\le4T+3L\mathop{\mathrm{Cov}}(G_i,G_jG_k)+3\mathop{\mathrm{Cov}}(G_i,G_jG_k)+\mathop{\mathrm{Cov}}(G_i,U)`$, with $`T=E[G_k\lvert\sum_aB^a_{ij}-G_iG_j\rvert]=O(t^4)`$ the count tail. Conditionally, $`H(U-1)^2\le G_iG_k(U-G_j)^2`$, and $`\mathop{\mathrm{Cov}}(G_i,G_k(U-G_j)^2)`$ is bounded by expanding the square and the product bound.
- *(8), the test estimate* (`abs_EH_B_sub_U_mul_le`). For every increasing $`[0,1]`$-valued *test* $`J`$ with $`\mathop{\mathrm{Cov}}(G_i,J)\le t^{20}`$, $`\lvert E_H[(B^a_{ij}-U^a_{ij})J]\rvert=O(\sqrt t)`$. Only the *sum* of the three nonnegative residuals $`R_a=E[(B^a_{ij}-P^a_{ij})G_jG_kJ]`$ is bounded (`sum_residual_le`; each bound alone would cost $`t^{-10}`$): $`\sum_aR_a=E[(\sum_aB^a_{ij}-G_iG_j)G_jG_kJ]+p_iE[(1-U)G_jG_kJ]+\mathop{\mathrm{Cov}}(G_i,G_jG_kJ)`$, by the count tail, Cauchy–Schwarz with (7), and the product bound. Then $`E[H(B^a_{ij}-U^a_{ij})J]=R_a-\mathop{\mathrm{Cov}}(G_i,U^a_{ij}G_jG_kJ)`$, and one divides by $`EH\asymp t^3`$.

**Conditional factorization (9)** (`Tools/Probability/LipschitzCov`, `IntegerTest/FactorizationCov`, `IntegerTest/Factorization`; `abs_EH_mul_sub_le`). For distinct types $`i,j,k`$, partial sums $`U'=\sum_{a\in A}U^a_{ij}`$ and $`V'=\sum_{a\in A'}U^a_{ik}`$, and functions $`F,F'`$ bounded by one and $`b`$-Lipschitz on $`[0,3]`$ ($`b\ge1`$), the covariance conditional on $`H`$ is small, uniformly in $`s`$, the setup, $`F,F'`$ and $`b`$:

```math
\bigl\lvert E_H[F(U')F'(V')]-E_H[F(U')]\,E_H[F'(V')]\bigr\rvert=O(b^2\sqrt t).
```

Proof, with the helpers of one step in the namespace `IntegerTest.Fact`; the Lipschitz covariance lemmas (`LipIcc`, …) and `cov_sum_U_le` are in `IntegerTest`, and the guard covariances of (6) are one lemma `cov_guard_bounds`. (i) $`0\le\mathop{\mathrm{Cov}}(U',V')\le\mathop{\mathrm{Cov}}(U,V)=O(t^{5/2})`$ (`cov_sum_U_mem`, `cov_sum_U_le`): split off $`G_j`$, use Cauchy–Schwarz with the square bound (7) where $`G_jG_k=1`$ and the leakage (6) where not. (ii) The increments of a $`b`$-Lipschitz transform $`F(X)`$ are at most $`b`$ times those of $`X`$ (`LipIcc.incrementLE`), so Newman's inequality (`IncrementLE.abs_bernCov_le` of BernoulliCube) gives $`\lvert\mathop{\mathrm{Cov}}(F(X),F'(Y))\rvert\le8b^2\mathop{\mathrm{Cov}}(X,Y)`$ and the guard covariances $`O(bt^{29})`$ and $`O(b^2t^{29})`$ (`abs_bernCov_comp_le`, `abs_bernCov_comp_left_le`, `abs_bernCov_comp_mul_le`). (iii) The numerators $`E[HF]`$, $`E[HF']`$ and $`E[HFF']`$ of the shifted transforms drop the opponent guards by leakage and factor out the guard probabilities (`abs_E_H_comp_sub_le`, `abs_E_H_comp_mul_sub_le`). (iv) A perturbation bound for $`N_1/D-N_fN_g/D^2`$ (`abs_ratio_sub_le`) turns them into the unconditional covariance over $`p_jp_k`$ plus $`O(b^2t^{26})`$, which gives (9) (`abs_EH_mul_sub_le_ratio`, `final_bound`).

**Prices and the tie variance (10)** (`IntegerTest/TieVarianceBasic`, `TieVariancePrices`, `TieVariance`; the twelve-bit facts on `uniq` and single reports are in `IntegerTest`, the step helpers in `IntegerTest.Tie`). Statement (`EH_uniq_mul_U_sub_sq_le`): for distinct $`i,j,k`$, with $`D_a`$ the event that the opponents $`j,k`$ are both present with the unique sign $`a`$ (`uniq j k a`),

```math
E_H\bigl[D_=\,(U^=_{ij}-s)^2\bigr]=O(t^{1/4})\qquad\text{uniformly in }s .
```

*Twelve-bit facts* (`TieVarianceBasic`): the events `uniq` are $`0/1`$-valued, exclusive, depend only on the pair $`\lbrace j,k\rbrace`$ and are the difference $`D^+-D^-`$ of the increasing flag and the increasing event "sign $`a`$ and another sign"; on the report of three singletons the unique sign is the sign, the strict extremes are read consistently, a tied opponent pair is compared alike by the third type, and all three tie with probability $`s^2`$ (`singleExp_allTie`). *Prices* (`TieVariancePrices`): for increasing $`0\le J\le1`$ the test $`D_aJ+D^-`$ is increasing, so the residual (3) at $`D_aJ`$ loses at most $`L\mathop{\mathrm{Cov}}(G_i,D^-)=O(t^{70})`$. Twice ($`J=B^v_{ik}`$, then $`J=U^u_{ij}`$): $`p_i^2E[D_aU_uV_v]\le E[D_aB^u_{ij}B^v_{ik}]+O(t^{70})`$; conditioning on $`H`$ costs the product covariance bound; the ten flag products sum to the price function, so the ten projected prices $`E_H[D_aU_uV_v]`$ sum to at most $`\mathtt{doubleWeight}(s)+O(t)`$ (`Tie.price_sum_le`). *Strict extremes* (`TieVariance`): for $`e\in\lbrace<,>\rbrace`$ and $`f`$ the other strict sign, an exact pointwise identity writes $`(D_e+D_=)U_e+D_fV_e-U_eV_e`$ as five prices of the list plus the extra term $`D_=U_eV_=`$ and a remainder bounded by $`\lvert\sum_aU_a-1\rvert+\lvert\sum_aV_a-1\rvert+\lvert1-\sum_aD_a\rvert`$; the test estimate (8) against the increasing tests $`D^+W`$, $`D^-W`$ and the conditional singleton law evaluate its left side at `nameBelow s`, and (9) gives $`E_H[U_eV_e]=((1-s)/2)^2+O(\sqrt t)`$; so the five prices plus the extra term equal $`\mathtt{nameBelow}(s)-((1-s)/2)^2+O(\sqrt t)`$ (`Tie.abs_extreme_prices_sub_le`). *Tied opponents*: $`E_H[D_=(U_=-V_=)^2]=O(\sqrt t)`$ (on single reports a tied opponent pair is compared alike by $`i`$), so the two remaining extra terms add up to $`E_H[D_=U_=(1-U_=)]+O(t^{1/4})`$ (`Tie.abs_tie_extra_sub_le`). *Completing the square*: with $`E_H[D_=U_=]=s^2+O(\sqrt t)`$, $`E_H[D_=]=s+O(t)`$ and the identity $`2(\mathtt{nameBelow}(s)-((1-s)/2)^2)=\mathtt{doubleWeight}(s)+s^2(1-s)`$, the extra term is at least $`s^2(1-s)-O(t^{1/4})`$, and $`E_H[D_=(U_=-s)^2]=E_H[D_=U_=]-2sE_H[D_=U_=]+s^2E_H[D_=]-E_H[D_=U_=(1-U_=)]\le O(t^{1/4})`$. All constants are independent of $`s`$ (no division by $`s`$).

**Rounding: (11), ranks, bins** (`Tools/Analysis/SoftBins`, `IntegerTest/RoundingReports`, `RoundingTests`, `RoundingTie`, `RoundingRanks`, `RoundingBins`, `Rounding`; namespace `IntegerTest.Round`; `exists_bins`). Types $`i=0`$, $`j=1`$, $`k=2`$ in the root; the *ranks* are $`u=U^<_{ki}`$ and $`v=U^<_{kj}`$ (averaging $`k`$).

1. *Tests* (`RoundingTests`, `RoundingReports`). A *test* for type $`i`$ (`IsTest`) is an increasing $`[0,1]`$-valued function with covariance at most $`t^{20}`$ with $`G_i`$, and (8) holds against every test. For small $`t`$ the following are tests (by the covariance comparisons above): the constant one; projected chances averaging another type, and their squares; a flag of a pair omitting $`k`$ times a projected chance averaging $`k`$; a flag times the halved maximum of two ranks; and a ramp of slope at most $`2t^{-1/8}`$ of a projected chance omitting the type (comparison through $`z/\delta-\mathrm{ramp}(z)`$, which is increasing). The conditional expectation $`E_H`$ is positive and monotone, and reports that are not those of three singletons have conditional chance $`O(t)`$.
2. *The pair-tie bound (11)* (`RoundingTie`). For $`a=U^=_{ij}`$ and $`b=U^=_{kj}`$: the tie variance (10) at the opponents $`j,k`$, with the unique tie replaced by the tie flag (cost $`O(t)`$ off single reports), and (8) averaging $`k`$ against $`(a-s)^2=a^2-2sa+s^2`$ (tests $`a^2`$, $`a`$, $`1`$) give $`E_H[b(a-s)^2]=O(t^{1/4})`$, and likewise with $`i,k`$ exchanged. Then $`s\,a\lvert a-s\rvert\le a\lvert b-s\rvert+b\lvert a-s\rvert`$ and the pointwise $`\lvert x\rvert\le(x^2/c+c)/2`$ with $`c=t^{1/8}`$ give $`E_H[a\lvert a-s\rvert]=O(t^{1/8}/s)`$, and $`E_H[(a-s)^2]\le E_H[a\lvert a-s\rvert]-s(E_Ha-s)`$ with $`E_Ha=s+O(\sqrt t)`$ gives $`E_H[(U^=_{ij}-s)^2]=O(t^{1/8}/s)`$ and $`E_H\lvert U^=_{ij}-s\rvert=O(t^{1/16}/s)`$ (`EH_U_tie_sub_sq_le`, `EH_abs_U_tie_sub_le`).
3. *Rank order* (`RoundingRanks`). The projected ranks respect the order of $`i,j`$: $`E_H[1_{i<j}(r_i+U^=_{ki}-r_j)_+]=O(t^{1/4})`$ and $`E_H[1_{i=j}\lvert r_i-r_j\rvert]=O(t^{1/4})`$ with the actual flags (`EH_flag_lt_mul_pos_le`, `EH_flag_tie_mul_abs_le`). With $`F`$ the flag of $`i<j`$, $`X=r_i+U^=_{ki}-r_j`$ and its flag version $`X'`$, which is nonpositive on $`i<j`$ off non-singleton reports, $`FX_+^2=FX_+(X-X')+FX_+X'`$; the first term is three test estimates (8) against $`FX_+=2F\max(r_i+U^=_{ki},r_j)/2-Fr_j`$, a difference of tests.
4. *Soft bins* (`Tools/Analysis/SoftBins`). The clipped ramp `ramp δ c` is zero below $`c`$, one above $`c+\delta`$ and linear between; the soft bin `bump w δ θ m` is the ramp at the wall $`\theta+(m-1)w`$ minus the ramp at the next wall. It takes values in $`[0,1]`$, is $`2/\delta`$-Lipschitz, and the bins sum to one on $`[0,1]`$ when the walls cover it (`sum_bump`). A soft bin $`\psi`$ is a sharp bin up to its fuzziness: $`\psi(1-\psi)\le\mathtt{fuzz}`$, the sum of $`\rho(1-\rho)`$ over its ramps $`\rho`$; and on a grid of $`N`$ shifts spaced by $`\delta=w/N`$ the fuzziness sums to at most one (`sum_fuzz_le`, a double telescoping). Two numbers in a common bin of width $`w=s/3`$ are within $`2s/3`$, which prices the event "different but in one bin". The grid of shifts (`exists_grid`) and the count of bins (`bins_count`) are here too.
5. *The bins* (`RoundingBins`, `Rounding`). With $`M=\lfloor3/s\rfloor+2\le4/s`$ bins of width $`s/3`$, $`N=\lceil w/t^{1/8}\rceil`$ and $`\delta=w/N\in[t^{1/8}/2,t^{1/8}]`$, one shift $`q\delta`$ of the grid is chosen with $`E_H[\mathtt{fuzz}(u)+\mathtt{fuzz}(v)]\le2/N`$ (`exists_shift`, by an exact average over the grid). Then $`a_m=E_H\psi_m(u)`$ and $`b_m=E_H\psi_m(v)`$, with $`\sum_ma_m=1`$ exactly. For one bin $`\psi`$ put $`P=E_H[\psi(u)\psi(v)]`$; five comparisons give $`a_m\lvert b_m-s\rvert+b_m\lvert a_m-s\rvert\le2\lvert P-a_mb_m\rvert+\lvert T_v-P\rvert+\lvert T_u-P\rvert+\lvert T_v-sb_m\rvert+\lvert T_u-sa_m\rvert`$, where $`T_v=E_H[1_{i=j}\psi(v)]`$ and $`T_u=E_H[1_{i=j}\psi(u)]`$ ($`1_{i=j}`$ the tie flag, symmetric in $`i,j`$): $`\lvert P-a_mb_m\rvert=O(\sqrt t/\delta^2)`$ by the factorization (9), as $`\psi`$ is $`2/\delta`$-Lipschitz (`abs_EH_bump_mul_sub_le`); $`\lvert T_v-sb_m\rvert\le O(\sqrt t)+E_H\lvert U^=_{ij}-s\rvert`$ by (8) against the two ramps of $`\psi(v)`$, which omit $`i`$, and likewise $`\lvert T_u-sa_m\rvert`$ with $`U^=_{ji}`$ (`abs_EH_tie_mul_bump_sub_le`); and the mismatch $`\lvert T_v-P\rvert`$ is bounded by the chance that a tie is split ($`2/\delta\cdot E_H[1_{i=j}\lvert u-v\rvert]`$ plus the fuzziness at $`v`$) and the chance that an untied pair shares the bin (the pair-tie bound (11) for $`U^=_{ki}`$, $`U^=_{kj}`$, the rank order bounds, and the non-single reports; `abs_EH_tie_mul_bump_sub_EH_bump_mul_le`). The sum is $`O(t^{1/16}s^{-3})`$. For $`s<3t^{1/16}`$ the bound is trivial with one bin and $`a=b=1`$.

**Rounding a register** (`Undecidability/RegisterRounding`), used by §6.9 and §11.4. Let a register $`v\ge0`$ have the scale $`x\in(0,1/16]`$, and let a gate give $`s`$ with $`s(v+8x)\approx x`$, so that $`1/s\approx v/x+8`$. If $`w_{12}(s,t)`$ with $`t\approx x^{512}`$ is near a law of $`U(B_{12})`$, then $`1/s`$ is within $`2^{66}x^{25}`$ of an integer (`Rounding.exists_int_abs_inv_sub_le`), and $`v/x`$ is near a natural number (`Rounding.exists_nat_abs_div_sub_le`).

**Files:** `Undecidability/IntegerTest`, `Undecidability/IntegerTest/` (`Setup`, `Singletons`, `ReferenceCounts`, `ReferenceReports`, `Reference`, `Primitive`, `ProjectionsResidual`, `ProjectionsBounds`, `Projections`, `FactorizationCov`, `Factorization`, `TieVarianceBasic`, `TieVariancePrices`, `TieVariance`, `RoundingReports`, `RoundingTests`, `RoundingTie`, `RoundingRanks`, `RoundingBins`, `Rounding`), `Undecidability/CombLaw` (and `CombLaw/`), `Undecidability/RegisterRounding`, `Tools/Combinatorics/WeakOrders`, `RankIn`, `Tools/Probability/PenaltyProjection`, `LipschitzCov`, `Tools/Analysis/NearInteger`, `SoftBins`. **Uses:** §4.1, §6.5, `Tools/Probability/IsotonicBounds` (§12.5).

### 6.8 The display construction

**Statement.** The map `instanceOf` from quadratic systems and penalties $`h\in\mathbb N`$ to instances on $`B_{34}`$ is primitive recursive (`primrec_instanceOf`), and its form $`Z`$ has nonnegative coefficients (`zForm_nonneg`). For a small system $`S`$ and $`h\ge`$ `penalty S` the instance is valid exactly if $`S`$ has no solution in $`\mathbb N`$ (`quadValid_instanceOf_iff_not_soluble`, §6.9).

**Layout** (`Undecidability/QuadValidity/Layout`). The $`34`$ bits are $`22`$ tag bits and $`12`$ payload bits; `join` is `Fin.append`; it is injective (`join_injective`) and reflects the order in both parts (`Cube.append_le_append_iff`).

**Centers** (`Undecidability/QuadValidity/Centers`). Label the $`22`$ tags by the residues $`0,\dots,21`$ modulo $`23`$ and sort the eleven-element sets of tags by their sum and sum of squares modulo $`23`$. By pigeonhole some class has at least $`\binom{22}{11}/23^2`$ members, and $`23^2\cdot1260\le\binom{22}{11}`$. A search through the classes (`Displays.displayCenters`, `Undecidability/Display/Centers`) finds one, and `numDisplays` $`=1260`$ of its members are the *centers* `center k` (`isDisplaySystem_center`). Two distinct centers differ by at least three deletions, since one or two residues are determined by their sum and sum of squares (`eq_or_eq_of_add_eq_of_sq_add_sq_eq`). The *display* of a center $`c`$ (`Displays.NearCenter`) is the set of tag patterns obtained from $`c`$ by at most one deletion and at most one addition. It contains $`c`$ and its tag neighbours (`Displays.nearCenter_self`, `nearCenter_flipTag`) and is order-convex (`Displays.NearCenter.of_le_of_le`), and no pattern of one display lies below a pattern of another (`Displays.IsDisplaySystem`). So a separate finite image law can be shown on each display (§6.9), while the display lemma (§6.6) applies at every center.

**The instance** (`Undecidability/QuadValidity/Construction`; its values are in `QuadValidity/Evaluation`). The instance is a list of *residuals*, linear forms in the atom masses that the intended law makes $`0`$. A residual is a list of *terms* $`(k,e,c)`$, standing for $`c`$ times the mass of the payload event $`e`$ under the payload law of display $`k`$ (`Term`, `resForm`; an event is "every bit of a set of bits is set", or one payload word, `eventOf`, with the set `evSet` and the mass `evMass` in `Undecidability/QuadValidity/Events`). A list of terms has a value `lawVal ν` on every family $`\nu`$ of payload laws, one per display; both directions read the residuals through `lawVal` (§6.9), the nominal one on the *nominal payload laws* $`2^{22}\mu(\mathtt{center}\,k,\cdot)`$ (`nomLaw`). The residuals say that:

- the tags are fair, and each payload mean is the same at a center and at its tag neighbours (`tagRes`, `nbRes`; these are the hypotheses of the display lemma);
- on the displays, gates multiply readings. A gate display carries bits $`P,C,H`$ with $`\mathbb EP=a`$, $`\mathbb EC=1-a`$, $`\mathbb EH=b`$, $`\mathbb E[(P+C)H]=\mathbb EH`$, and its output is $`\mathbb E[PH]`$ (`gateRes`);
- sixteen squarings give $`z=x^{65536}`$ and $`t=x^{512}`$ from a free scalar $`x`$; reciprocal gates give $`a_i(v_i+8x)=8x`$ for $`v_i=xn_i`$; the table displays carry independent bits of means $`a_i=8s_i`$, $`q`$, $`t^{2^s}`$ and the complements of $`a_i`$ and $`q`$; the comparison displays are tied to the explicit polynomial of $`w_{12}(s_i,t)`$ (§6.7); and each equation of $`S`$ times $`x^2`$ is read from the product gates (`fixedRes`, `tabRes`, `cmpRes`, `prodRes`, `eqRes`).

The display indices are: $`0`$ the scalar $`x`$; $`1+\lfloor i/10\rfloor`$ the registers $`v_i`$; $`49+i`$ the table of register $`i`$; $`524+i`$ its comparison display; $`999+\lfloor\gamma/4\rfloor`$ the gate $`\gamma`$, four gates to a display. The forms $`L_j`$ are the multiples $`h\,r`$ of the residuals $`r`$ in the list `residuals S`, and $`Z`$ reads $`z`$, the output of the last squaring gate (`zForm`), so the quadratic of the instance is (`oneNegSquare_instanceOf`)

```math
h^2\sum_rr(\mu)^2-z(\mu)^2 .
```

The *forcing residual* is the output of the gate that multiplies $`x`$ and $`z`$, so it is $`xz`$; it is the one residual that does not vanish at the law built from a solution (§6.9), and it is what makes the quadratic negative there. Computability is by primitive recursion on the structure of the lists (`Undecidability/QuadValidity/Computability`). Every term of a display residual of a small system lies on a display, that is, its index is below $`1260`$ (`lt_of_mem_dispRes`). There every form, times $`2^{22}`$, evaluates to the value of its terms on the nominal payload laws (`eval_resForm`).

Three details. All gates are packed four to a display ($`239`$ gate displays, $`1238`$ displays in all, at most $`1260`$). Every residual is homogeneous in the masses: a constant $`1`$ is the display's own total mass (event $`0`$), so that only the tag residuals compare masses between displays (`tagMass b - tagMass 0`; fairness follows from $`\sum\mu=1`$). The bit of mean $`q`$ on a table display is free: summing the comparison residuals over the payload already forces $`qD_0^3\approx1`$ (§6.9).

**Files:** `Undecidability/QuadValidity/Layout`, `Centers`, `Events`, `Construction`, `Evaluation`, `Computability`; `Undecidability/Display/Gluing`, `Centers`. **Uses:** §6.7, `Undecidability/QuadSystem`.

### 6.9 The two directions

**Soluble systems give violations** (`not_quadValid_instanceOf`). If a small system $`S`$ has a solution $`n`$ in $`\mathbb N`$, then for every penalty $`h`$ the instance `instanceOf (S, h)` is violated by a finite image law of $`B_{34}`$.

*Proof.* The solution is first truncated to the registers below $`475`$ (`Witness.truncate`), and a scale $`x`$ is chosen with $`0<x\le1`$, $`xn_i\le1`$ and $`h^2\cdot\#\text{residuals}\cdot x^2<1`$ (`Witness.exists_scale`). Every display gets a law on $`B_{12}`$ with the intended means (`Witness.law`): independent bits of means `Witness.bias k j` on the scalar, register, table and gate displays, and the comparison law $`w_{12}(s_i,t)`$ on the comparison displays, $`s_i=1/(n_i+8)`$, $`t=x^{512}`$ (a finite image law by §6.7); a gate $`\gamma`$ has inputs `Witness.gateIn γ`. The display laws are glued over $`22`$ fair tag bits (`exists_glued_law`): the payload is the reading of display $`k`$ on display $`k`$, the top payload on the strict upper shadow of the displays and the bottom elsewhere; it is monotone because displays are order-convex and cross-incomparable (§6.8). Under the glued law the nominal payload law of display $`k`$ is the display law (`Witness.nomLaw_eq`), so every display residual reads $`2^{-22}`$ times its value `lawVal` on the display laws (`Witness.eval_resForm_eq`; on a display of independent bits the event "all bits of $`J`$ are set" has probability $`\prod_{j\in J}`$ of the means, `Witness.evMass_law_eq_prod`); the tag and neighbour residuals vanish, and every display residual has value $`0`$ (`Witness.lawVal_law_dispRes`) except the forcing residual $`xz`$:

- gate residuals vanish by independence at consistent inputs (`Witness.lawVal_law_gateRes`), and the complement tests because complementary bits have complementary means;
- the comparison residuals vanish by $`720D_0^3w_{12}=\sum c(y,a,j)s^at^j`$ and $`qD_0^3=1`$ (§6.7), the monomials coming from `prod_monoFactor`;
- the equation residual of an equation $`p`$ is $`x^2`$ times the value of $`p`$ at $`n`$, which is $`0`$.

So every squared residual is at most $`(2^{-22}xz)^2`$, $`Z=2^{-22}z`$, and the quadratic is $`h^2\sum r^2-Z^2\le(h^2\cdot\#\text{residuals}\cdot x^2-1)(2^{-22}z)^2<0`$ (`Witness.eval_residual_sq_le`).

**Files:** `Undecidability/QuadValidity/WitnessLaws` (the display laws, the probabilities `evMass` of the events, the gate residuals), `WitnessResiduals` (the other residuals), `Witness` (the glued law and the theorem). **Uses:** §6.7, §6.8.

**A violation for the explicit penalty gives a solution** (`soluble_of_not_quadValid`, `Undecidability/QuadValidity/Converse`). Let $`K`$ be the sum of the absolute values of the coefficients of a small system $`S`$ (`QuadSystem.coeffSize`), and let $`h\ge`$ `penalty S` $`=(2^{98}(K+1))^3`$. If the instance is violated in $`U(B_{34})`$, then $`S`$ has a solution in $`\mathbb N`$. Three stages:

1. *Laws* (`Undecidability/QuadValidity/Converse`). At a violation $`\mu`$ (`exists_violation`) the reading $`z`$ of the forcing register is positive and at most $`1`$, and every residual is below $`\varepsilon=z/h`$ (since $`h^2\sum r^2<z^2`$). The tag residuals and $`\sum\mu=1`$ put every tag mass within $`2\varepsilon`$ of the fair mass $`2^{-22}`$ (`abs_tagMass_sub_one_le`), and the neighbour residuals bound the differences of the nominal payload means by $`2^{22}\varepsilon`$ (`abs_payloadMean_center_sub_le`). The display lemma (§6.6) then gives on every display $`k<1260`$ a law $`\nu_k\in U(B_{12})`$ within $`2^{103}\varepsilon`$ of the nominal payload law $`2^{22}\mu(\mathtt{center}\,k,\cdot)`$ (`exists_payloadLaws`). Every display residual has size at most $`2^{58}(K+1)`$ (`termSize_le_of_mem_dispRes`, `Undecidability/QuadValidity/ResidualSize`). So, read on these laws, the display residuals are at most $`2^{153}(K+1)Z/h`$, where $`Z>0`$ is the reading of $`z`$. This is `LawSol S ν η` (`exists_lawSol`): genuine laws on every display, with every display residual at most $`\eta`$.
2. *Readings* (`Undecidability/QuadValidity/ConverseGates`, `Undecidability/QuadValidity/ConverseReadings`). On genuine laws association makes the gates multiply: a complement test bounds a covariance, and sum minus product turns the table displays into monomials $`q_ia_i^at^j`$. These two tools hold for up-sets of any finite poset (§4.2), and `ConverseGates` applies them to the events of the payload, which are up-sets of $`B_{12}`$: bit events, their pairs (intersections) and the monomial events (intersections of bit events, `evSet_pairEv`, `evSet_monoEv` in `Events`). If $`\mathbb EP+\mathbb EC\approx1`$ and $`\mathbb E[PH]+\mathbb E[CH]\approx\mathbb EH`$, then $`\mathop{\mathrm{cov}}(P,H)`$ is at most the sum of the two errors, since $`\mathop{\mathrm{cov}}(C,H)\ge0`$ (`Laws.IsAssociated.setCov_le_of_compl`, `bitCov_le_of_compl`), so a gate with $`\mathbb EP\approx a`$ outputs $`\mathbb E[PH]\approx a\,\mathbb EH`$ (`Laws.IsAssociated.abs_sum_inter_sub_mul_le`, `abs_evMass_pairEv_sub_le`). If all pair covariances of $`n`$ up-sets are at most $`\eta`$, the mass of their intersection is within $`n^2\eta`$ of the product of their masses (`Laws.IsAssociated.abs_sum_inf_sub_prod_le`, `abs_evMass_monoEv_sub_prod_le`): the covariance of an up-set with an intersection of up-sets is at most the sum of the covariances, by $`1_{B\cap C}=1_B+1_C-1_{B\cup C}`$ and association (`Laws.IsAssociated.setCov_inf_le`). The readings satisfy, up to $`2^{62}(K+1)\eta`$ (`LawSol.approxSol`), the relations collected in the structure `ApproxSol`: the squaring chain $`z\approx x^{65536}`$ (`LawSol.abs_chain_sub_le`, by induction on the squarings, from `LawSol.abs_out_sub_le`: a gate with inputs $`a`$, $`b/\beta`$ outputs $`ab/\beta`$ up to $`5\eta`$), the forcing gate $`xz\approx0`$ (`LawSol.abs_force_le`), the reciprocal gates $`a_i(v_i+8x)\approx8x`$ (`LawSol.abs_recip_le`), the comparison law $`\nu_i\approx q_iD_0^3w_{12}(a_i/8,x^{512})`$ as the explicit polynomial of the comparison coefficients with $`q_i`$ free (`LawSol.abs_cmp_sub_le`), and every equation multiplied by $`x^2`$ (`LawSol.abs_homog_le`). On a table display all pair covariances of the first ten bits are $`O(\eta)`$: complement tests for pairs with one of the first six bits, the pair gates for two scale bits (`LawSol.bitCov_tab_le`); sum minus product then gives the monomials (`LawSol.abs_tab_mono_sub_le`).
3. *Rounding* (`Undecidability/QuadValidity/ConverseRounding`). The forcing gate and $`z>0`$ make $`x\le\varepsilon`$, and $`z\le x^{65536}+\varepsilon z`$ makes $`z\le2x^{65536}`$, so $`\eta\le x^{65536}`$ (`pos_le_of_approxSol`). For small $`x`$ the reciprocal gate puts $`s_i=a_i/8`$ in $`[7x/72,1/6)`$ with $`1/s_i-8=v_i/x+O(x^{65534})`$ (`Rounding.reciprocal_bounds`, `Rounding.abs_inv_sub_div_sub_eight_le`). Summing the comparison law over the payload fixes $`q_iD_0^3=1+O(\eta)`$, so $`\nu_i`$ is within $`t^{100}`$ of $`w_{12}(s_i,t)`$ at $`t=x^{512}`$ (`Rounding.sum_abs_w12_sub_le`). The robust integer test (§6.7), with $`t^{1/16}=x^{32}`$ and $`s_i\ge7x/72`$, makes $`1/s_i`$ an integer up to $`O(x^{25})`$, hence $`v_i/x\ge0`$ is within $`2^{76}x^{25}`$ of a natural number $`n_i`$ (`exists_near_nat`). Every equation at $`n`$ differs from its value at the readings $`v_i/x`$, which is at most $`\eta/x^2\le x^{65534}`$, by $`O(x^{24})`$ (`QuadEq.abs_evalR_sub_le`, `QuadEq.homog_eq`); it is an integer (`QuadEq.evalR_natCast`) of absolute value below $`1`$, so $`0`$ (`soluble_of_approxSol`).

*Assembly.* `pos_le_of_approxSol` gives $`0<x\le\varepsilon`$, and the rounding works for $`x\le1/(2^{79}(K+1))`$ (`soluble_of_approxSol`). The penalty is chosen so that the errors of the first two stages are at most $`Z/(2^{79}(K+1))`$.

**Files:** `Undecidability/QuadValidity/Converse`, `ConverseGates`, `ConverseReadings`, `ConverseRounding`, `ResidualSize`. **Uses:** the display lemma (§6.6), the robust integer test and the rounding of a register (§6.7), §4.2, §6.8, `Tools/Algebra/ProductEstimates`, `Tools/Algebra/Sums`.

### 6.10 The invalid instances are computably enumerable

**Statement** (`quadraticViolationRE`). For every $`m`$, the instances $`(L,Z)`$ on $`B_m`$ that are
*not* valid on $`U(B_m)`$ form a computably enumerable set. With `cubeEquationReduction` this gives
`cubeViolationComplete`: for $`m\ge34`$ the violated instances are complete among the computably
enumerable sets.

**Fair readings** (`Undecidability/Compactness/FairReadings`, any finite poset $`P`$). The binary numbering
$`B_k\simeq\lbrace0,\dots,2^k-1\rbrace`$ (`Cube.equivFin`) gives the point with number $`i`$ the binary
digits of $`i`$ (`Cube.equivFin_symm_apply`, with Mathlib's `Nat.testBit`); it is monotone
(`Cube.monotone_equivFin`), and two points compare as the digits of their numbers
(`Cube.equivFin_symm_le_iff`). The *fair image law* of $`f:B_k\to P`$ is the law of $`f(X)`$ for
$`k`$ independent fair bits, $`\mu_f(v)=\#\lbrace\omega: f(\omega)=v\rbrace/2^k`$ (`fairImageLaw`, defined
in `Undecidability/Compactness/Statements`, §7.1); it is the reading law of $`f`$ at bias
$`1/2`$ (`fairImageLaw_eq_readingLaw`), and for monotone $`f`$ a finite image law
(`fairImageLaw_mem_finiteImageLaws`). Padding by unused bits keeps it (`fairImageLaw_comp_proj`) and
every value of $`f`$ has positive mass (`fairImageLaw_pos`).
*Density* (`exists_monotone_fairImageLaw_mem`): every open set meeting $`U(P)`$ contains the fair
image law of a monotone map; so every law of $`U(P)`$ is a limit of such laws
(`mem_closure_fairImageLaws`). An open set meeting the closure meets $`\mathcal F(P)`$, so it contains a
reading law `readingLaw p f` (§6.5); the reading law is continuous in the biases $`p`$
(`continuous_readingLaw`), so dyadic biases $`j_i/2^N`$ close to $`p`$ (`exists_dyadic_near`) still
give a law in the set. A bit of bias $`j/2^N`$, $`j\le2^N`$, is the monotone reading
$`[\,2^N\le x+j\,]`$ of the binary number $`x`$ of $`N`$ fair bits (`dyadicBit`, `monotone_dyadicBit`,
`bernProb_dyadicBit`). Reading each of the $`n`$ biased bits from its own block of $`N`$ fair bits
(`dyadicMap`) turns the product weight of the fair bits into the product weight of the biases, so
`readingLaw (j/2^N) f` is the fair image law of $`f\circ\mathrm{dyadicMap}`$ (`readingLaw_dyadicMap`), renumbered onto a cube
(`exists_fairImageLaw_eq_readingLaw_half`).

**Enumeration** (`Undecidability/Compactness/Enumeration`, any nonempty finite poset $`P`$). *Statement*
(`rePred_exists_mem_closure_finiteImageLaws`): let $`U_a`$, for instances $`a`$, be open sets of
laws on $`P`$ whose membership is decided computably on the *empirical laws* of nonempty lists $`t`$,
$`v\mapsto\#\lbrace i: t_i=v\rbrace/|t|`$ (`empiricalLaw`). Then the instances $`a`$ whose open set
meets $`U(P)`$ form a computably enumerable set. This is the computably enumerable half of
computable compactness ($`U(P)`$ is a c.e. closed set); the other half, the c.e. nonmembership of
rational laws, needs the fold and is §7. *Proof.* A monotone $`f:B_k\to P`$ is given by
its *table*, the list of its values in the order of the binary numbering (`tableOf`, read back by
`tableFun`; `tableFun_tableOf`, `tableOf_tableFun`), and the empirical law of the table is the fair
image law of $`f`$ (`empiricalLaw_tableOf`, `fairImageLaw_tableFun`). Monotonicity of a table $`t`$
is its *digit test* for the order (`TableMono`): entry $`i`$ lies below entry $`j`$ whenever every
binary digit of $`i`$ lies below that of $`j`$, for $`i,j<2^k`$ (`monotone_tableFun_iff`). The digit
test of any relation that is primitive recursive in a parameter is a primitive recursive predicate
of the parameter and $`(k,t)`$ (`primrecPred_tableMono`, with the bounded quantifier
`PrimrecRel.forall_lt_comp` and the digits `Primrec.nat_testBit` of ComputableAnalysis); §7.6 uses it for
coded posets. By density, an
open set meets $`U(P)`$ iff it contains the empirical law of a monotone table of length $`2^k`$, so
the instances are the projection of a computable predicate of the instance and $`(k,t)`$, which
is computably enumerable (`ComputablePred.exists_re`, Mrdp).

**The integer test** (`Undecidability/QuadValidity/Violation`). An instance is invalid iff the open
set where its quadratic is negative (`continuous_oneNegSquare`, §6.4) meets $`U(B_m)`$, so
`quadraticViolationRE` is the case $`U_e=\lbrace\mu:\ \mathrm{oneNegSquare}\ e\ \mu<0\rbrace`$ of the
enumeration. The quadratic is homogeneous of degree two (`oneNegSquare_smul`, §6.4), so its sign at
the empirical law of $`t`$ is its sign at the entry counts $`c(v)=`$ `t.count v`, where the forms
take integer values (`LinForm.eval`): the test is the inequality of integers
$`\sum_jL_j(c)^2<Z(c)^2`$ (`oneNegSquare_empiricalLaw_neg_iff`). It is primitive
recursive in the instance and the list (`primrec_eval_count`, `primrecRel_oneNegSquare_count_neg`:
list sums and products of integers and counts in lists, ComputableAnalysis's `Primrec.int_list_sum`,
`Primrec.int_mul`, `Primrec.int_lt` and `Primrec.list_count`).

**Files:** `Undecidability/Compactness/FairReadings`, `Undecidability/Compactness/Enumeration`,
`Undecidability/CubeNumbering`, `Undecidability/QuadValidity/Violation`.
**Uses:** §4.1, §6.4.

## 7. Computable compactness of $`U(P)`$

For every finite poset $`P`$ the closure $`U(P)`$ of the finite image laws is computable as a compact set, and nonmembership of rational vectors in it is computably enumerable. With §6.10, which enumerates the open sets that meet $`U(P)`$, this says that $`U(P)`$ is a computable compact set. The key is a quantitative fold: every law of $`U(P)`$ is, up to an explicit error, the law of a monotone map of $`N`$ fair bits.

### 7.1 The statements

**Setting** (`Undecidability/Compactness/Statements`). Paths `Compactness/X` in this section stand for `Undecidability/Compactness/X`. $`P`$ is a finite poset with $`m=|P|`$, $`\mathcal F(P)=`$ `finiteImageLaws P` and $`U(P)`$ its closure. `fairImageLaw f` is the law of a map $`f:B_N\to P`$ under $`N`$ independent fair bits, $`v\mapsto\#\lbrace\omega: f(\omega)=v\rbrace/2^N`$; its API (reading law at bias $`1/2`$, density in $`U(P)`$) is in `Compactness/FairReadings` (§6.10). `Laws.tvDist x y` is the total variation $`\tfrac12\sum_a|x_a-y_a|`$. A rational vector is syntax, `RatVec P`: a list of integer terms $`(a,c)`$ and a denominator $`H`$, with value $`a\mapsto(\sum c)/H`$ (`RatVec.toFun`). A poset given as data is a `PosetCode`: a size $`m`$ and a list of pairs, read as an order on `Fin m` when it is one (`PosetCode.IsPartialOrder`, `PosetCode.Poset`); `RatVec.onPoset` reads a rational vector on $`\mathbb N`$ on that poset.

**The six statements**, all proved (`Undecidability/Compactness/Main`):

- `FairBudget` (`fairBudget`): for $`v\in U(P)`$ and $`N\ge2^{m+1}`$ there is a probability distribution $`w`$ on the monotone maps $`B_N\to P`$ whose random fair law $`W`$ has mean exactly $`v`$ and $`\mathbb E\|W-v\|^2\le8m(m+1)N^{-2/(m+1)}`$.
- `FairBudgetTV` (`fairBudgetTV`): for $`v\in U(P)`$ and $`N\ge2^{m+1}`$ some monotone $`f:B_N\to P`$ with values in the support of $`v`$ has $`d_{TV}(\mathrm{fairImageLaw}\,f,v)\le m\sqrt{2(m+1)}\,N^{-1/(m+1)}`$.
- `ClosureComputablyCompact` (`closureComputablyCompact`) and `ClosureComputablyCompactUniform` (`closureComputablyCompactUniform`): a computable function lists, for each $`k`$, finitely many rational vectors that are finite image laws, with every law of $`U(P)`$ within total variation $`1/(k+1)`$ of one of them; for a fixed poset ($`P`$ with a `Primcodable` instance) and uniformly in a `PosetCode`.
- `RationalNonmemberRE` (`rationalNonmemberRE`) and `RationalNonmemberREUniform` (`rationalNonmemberREUniform`): the rational vectors outside $`U(P)`$ form a computably enumerable set (`REPred`); for a fixed poset and uniformly in a valid `PosetCode`.

**The two statements of the support** (`Undecidability/Compactness/SupportStatements`; proved in `Undecidability/Compactness/Support`, §7.7):

- `ClosureFace` (`closureFace`): for `S : Finset P` with the induced order and a vector $`v`$ on $`P`$ vanishing off $`S`$, $`v\in U(P)`$ iff its restriction `fun a : S => v a` lies in $`U(S)`$; that is, $`U(P)\cap\Delta_S=U(S)`$. For $`S=\emptyset`$ both sides are false.
- `FairBudgetTVSupport` (`fairBudgetTVSupport`): `FairBudgetTV` with the size $`s=\#\lbrace a: v_a\ne0\rbrace`$ of the support of $`v`$ in place of $`m`$, in the radius $`s\sqrt{2(s+1)}\,N^{-1/(s+1)}`$ and in the threshold $`N\ge2^{s+1}`$.

Points worth checking in `Compactness/Statements`: the closure is taken in $`\mathbb R^P`$ with the product topology; the net of the compactness statements consists of finite image laws, not merely of nearby vectors; the uniform statements quantify over every code and use only valid ones.

### 7.2 The plan of the proof

1. **The drift-free fold** (§7.3; `Compactness/Fold`). For $`f:B_n\to P`$ and a pair of bits $`i\ne j`$, three monotone maps on $`n-1`$ bits, weighted $`\tfrac12,\tfrac14,\tfrac14`$, have fair laws with mean exactly the law of $`f`$ and mean squared distance to it $`\mathrm{foldCost}\,f\,i\,j=\|b_{ij}\|^2+\tfrac12\|a_i-a_j\|^2`$, where $`a_i`$, $`b_{ij}`$ are the Fourier coefficients of order one and two of $`f`$.
2. **A cheap pair** (§7.4; `Compactness/PairSelection`). If $`n\ge2^{m+1}`$, some pair has $`\mathrm{foldCost}\le16m\,n^{-1-2/(m+1)}`$.
3. **Iteration and limit** (§7.5; `Compactness/FairBudget`). Folding from $`n`$ bits down to $`N`$ costs at most $`16m\sum_{N<k\le n}k^{-1-\alpha}\le8m(m+1)(N^{-\alpha}-n^{-\alpha})`$, $`\alpha=2/(m+1)`$. Fair laws are dense in $`U(P)`$ (§6.10), and the barycenters of budgets form a compact set, so every $`v\in U(P)`$ has a budget: `FairBudget`. Cauchy–Schwarz on one map in the support of the budget gives `FairBudgetTV`.
4. **Computability** (§7.6; `Compactness/CodedPosets`, `Compactness/RationalTest`, `Compactness/Net`). `FairBudgetTV` with $`N`$ explicit in $`k`$ makes the list of all fair laws of monotone maps on $`N`$ bits a computable $`1/(k+1)`$-net, uniformly in a poset code; a rational vector is outside $`U(P)`$ iff some net point list is far from it by an integer test; the fixed-poset statements follow by coding $`P`$ by a constant code.
5. **The support face** (§7.7; `Compactness/Faces`). A fair image of `FairBudgetTV` takes values in the support of the law, so on a face $`\Delta_S`$ the approximating maps are maps into $`S`$: $`U(P)\cap\Delta_S=U(S)`$, the other inclusion by push-forward along $`S\hookrightarrow P`$; `FairBudgetTV` on the support then uses its size in place of $`m`$.

### 7.3 The drift-free fold

**Coefficients** (`Compactness/Fold`). The bit $`\omega_i`$ has the sign $`\xi_i=\pm1`$, the Walsh character `walsh {i}` (`BernoulliCube.WalshBessel`, `walsh_singleton`). Coding the output of $`f`$ by the unit vector $`Y=e_{f(\omega)}`$ of $`\mathbb R^P`$, $`a_i=\mathbb E[Y\xi_i]`$ (`linCoeff f i`), $`b_{ij}=\mathbb E[Y\xi_i\xi_j]`$ (`pairCoeff f i j`), and `foldCost f i j` $`=\|b_{ij}\|^2+\tfrac12\|a_i-a_j\|^2`$.

**The three maps** (`Compactness/Fold`). For $`i`$ and $`j`$ a bit of the remaining $`n-1`$ (the pair is $`(i,\ i.\mathrm{succAbove}\ j)`$): `foldId i j` copies bit $`j`$ into position $`i`$ (`Fin.insertNth`), and `foldPin i j b` puts $`b`$ into position $`i`$ and $`\lnot b`$ into position $`j`$. All are monotone (`monotone_foldId`, `monotone_foldPin`), so $`f`$ composed with them stays monotone. Counting fibres (`sum_comp_foldId`, `sum_comp_foldPin`) and writing the indicators of the patterns as $`(1+\xi_i\xi_j)/2`$ and $`(1\pm\xi_i)(1\mp\xi_j)/4`$ (`sum_comp_foldId_eq_walsh`, `sum_comp_foldPin_eq_walsh`):

```math
L(f\circ\mathrm{foldId})=L(f)+b_{ij},\qquad L(f\circ\mathrm{foldPin}\,b)=L(f)-b_{ij}\pm(a_i-a_j)
```

(`fairImageLaw_comp_foldId`, `fairImageLaw_comp_foldPin`, sign $`+`$ for $`b=`$ `true`). Hence the mixture $`\tfrac12,\tfrac14,\tfrac14`$ has mean $`L(f)`$ (`fold_mean`) and second moment `foldCost f i j` (`fold_sq`). Padding with unused bits keeps the law (`fairImageLaw_comp_proj`), and every point of the cube has positive mass (`fairImageLaw_pos`), both in `Compactness/FairReadings`.

### 7.4 A cheap pair

**Energy** (`Compactness/PairSelection`). $`a_i`$ and $`b_{ij}`$ are the Walsh coefficients of the fibre indicators of $`f`$ (`linCoeff_eq_walsh`, `pairCoeff_eq_walsh`), so Bessel's inequality for the Walsh characters (`BernoulliCube.WalshBessel`, `sum_sq_walshCoeff_le`, from Mathlib's `Orthonormal.sum_inner_products_le`) gives the energy bound $`\sum_i\|a_i\|^2+\sum_{i<j}\|b_{ij}\|^2\le1`$ (`sum_linCoeff_sq_add_sum_pairCoeff_sq_le_one`), and over ordered pairs at most $`2`$ (`sum_offDiag_pairCoeff_sq_le_two`). Every $`a_i`$ has coordinate sum zero (`sum_linCoeff_eq_zero`).

**Box pigeonhole** (`Tools/Analysis/BoxPigeonhole`). At least $`n/2`$ indices have $`\|a_i\|^2\le2/n`$ (`card_le_two_mul_card_filter_linCoeff`). They lie in the $`(m-1)`$-dimensional space of coordinate sum zero; cut a cube of side $`2\rho`$ in an orthonormal basis into $`K=k^{m-1}`$ boxes with $`k=\lfloor n^{1/(m+1)}\rfloor`$: $`l`$ points have at least $`l^2/K-l`$ ordered pairs of distinct indices in a common box (`sq_card_div_sub_card_le_card_close_pairs_of_sum_eq_zero`), each with $`\|a_i-a_j\|^2\le32(m-1)n^{-1-2/(m+1)}`$. Averaging the second-order energy over these pairs gives one with $`\|b_{ij}\|^2\le16n^{-1-2/(m+1)}`$, so $`\mathrm{foldCost}\le16m\,n^{-1-2/(m+1)}`$ (`exists_foldCost_le`). The average runs over ordered pairs $`i\ne j`$.

### 7.5 Iteration and limit

**Budgets** (`Compactness/FairBudget`). `IsFairBudget N u B w`: $`w`$ is a probability weighting of the maps $`B_N\to P`$, supported on monotone maps, with barycenter $`u`$ and $`\sum_gw_g\|L(g)-u\|^2\le B`$. A point mass is a budget with $`B=0`$ (`isFairBudget_single`). A mixture of budgets $`w_k`$ for $`u_k`$ with weights $`c_k`$ is a budget for $`\sum_kc_ku_k`$ with $`B=\sum_kc_k(B_k+\|u_k-v\|^2)`$, the bias–variance identity (`isFairBudget_mixture`, by `Tools.sum_mul_sum_sub_sq_eq` of `Tools/Algebra/Sums`).

**Iteration** (`exists_isFairBudget_of_le`, induction on $`n\ge N`$ by `Nat.le_induction`). A monotone $`f:B_n\to P`$ has a budget on $`N`$ bits for $`L(f)`$ with $`B=8m(m+1)(N^{-\alpha}-n^{-\alpha})`$: fold a cheap pair (§7.4), take budgets for the three folded maps, mix them by §7.3; the step $`16m\,n^{-1-\alpha}\le8m(m+1)((n-1)^{-\alpha}-n^{-\alpha})`$ is the mean value theorem for $`t^{-\alpha}`$ (`mul_rpow_neg_one_sub_le_sub`, `Tools/Analysis/PowEstimates`). Fewer than $`N`$ bits are padded (`exists_isFairBudget_of_monotone`).

**Limit** (`exists_isFairBudget_of_mem_closure`). The weightings with bound $`B`$ form a compact set (`isCompact_budgetSet`) and the barycenter is continuous (`continuous_budgetMean`), so the barycenters form a closed set. It contains every fair law of a monotone map, which are dense in $`U(P)`$ (`mem_closure_fairImageLaws`, §6.10), hence all of $`U(P)`$. This is `FairBudget`.

**One map** (`exists_monotone_tvDist_le`). Some map $`g`$ of positive weight has $`\|L(g)-v\|^2\le B`$ (`IsFairBudget.exists_pos`); it takes values in the support of $`v`$, since every point of the cube has positive mass (`IsFairBudget.ne_zero`); and $`d_{TV}\le\tfrac{\sqrt m}2\|\cdot\|`$ (`tvDist_le_sqrt_mul`). This is `FairBudgetTV`.

### 7.6 Computability

**The net** (`Compactness/CodedPosets`, `Compactness/Net`, uniformly in a poset code $`c`$ of size $`m`$). A map $`f:B_N\to P`$ is stored as its *table*, the list of the numbers of its values in the binary numbering of the cube (`codedTableOf`, as in §6.10). The tables are the lists of length $`2^N`$ with entries $`<m`$ (ComputableAnalysis's `List.listsOver`, `List.mem_listsOver`), and a table comes from a monotone map iff it passes the digit test of §6.10 against the coded relation (`TableMono`; `tableMono_codedTableOf`, `exists_codedTableOf_eq`). Its rational vector, one term $`(a,1)`$ per entry over the denominator $`2^N`$ (`tableVec`), is the fair law of the map (`onPoset_tableVec_codedTableOf`). All three are primitive recursive in the code (`Primrec.list_listsOver`, `primrecPred_tableMono`, `primrec_tableVec`). With $`N=`$ `netDim m k` $`=(2(k+1)(m+1)^2)^{m+1}\ge2^{m+1}`$ (`two_pow_le_netDim`) the radius of `FairBudgetTV` is at most $`1/(k+1)`$ (`netDim_bound`), so the vectors of the monotone tables (`compactNet`, `primrec_compactNet`) are finite image laws within $`1/(k+1)`$ of every law of $`U(P)`$: `closureComputablyCompactUniform_of_fairBudgetTV`.

**Nonmembership** (`Compactness/RationalTest`, `Compactness/Net`). A rational vector has value $`\mathrm{num}/\mathrm{den}`$ with $`\mathrm{den}>0`$ (`RatVec.toFun_eq_num_div_den`), so "$`d_{TV}`$ of two rational vectors on the first $`m`$ coordinates exceeds $`1/(k+1)`$" is an inequality of integers (`TVGap`, `tvGap_iff`), a primitive recursive test (`primrecPred_tvGap`, with the integer arithmetic `ComputableAnalysis.Computability.Primrec.Int` of ComputableAnalysis). Given any net as in `ClosureComputablyCompactUniform`, a rational vector is outside the closed set $`U(P)`$ iff, for some $`k`$, it passes this test against every vector of the net at accuracy $`1/(k+1)`$ (`not_mem_closure_iff_exists_tvGap`, using $`|x_a-y_a|\le2d_{TV}`$, `abs_sub_le_two_mul_tvDist`). Validity of a code is a primitive recursive test too (`PosetCode.isPartialOrder_iff`, `primrecPred_isPartialOrder`, in `Compactness/CodedPosets`), so the pairs of a valid code and a nonmember are the projection of a decidable predicate (`ComputablePred.exists_re`): `rationalNonmemberREUniform_of_closureComputablyCompactUniform`.

**A fixed poset** (`Compactness/CodedPosets`, `Laws/PushForward`, `Compactness/Net`). $`P`$ is order isomorphic to the poset of its constant code `posetCodeOf P` (`posetCodeIso`, through `Fintype.equivFin`); finite image laws, their closure and the total variation transfer along the isomorphism (`pushMass_orderIso`, `comp_orderIso_mem_finiteImageLaws`, `comp_orderIso_mem_closure_iff`, `tvDist_comp_equiv`), and rational vectors are renumbered between $`P`$ and $`\mathbb N`$ by primitive recursive maps (`RatVec.ofNat`, `RatVec.toNat`); `RatVec.ofNat` is the case $`f=`$`Fintype.equivFin P` of `RatVec.comap f`, which reads a rational vector on $`\mathbb N`$ on $`P`$ through any map $`f:P\to\mathbb N`$ (`RatVec.toFun_comap`, `primrec_ratVec_comap`). This gives `closureComputablyCompact_of_closureComputablyCompactUniform` and, by a many-one reduction (`REPred.preimage`), `rationalNonmemberRE_of_rationalNonmemberREUniform`.

**The assembly** (`Undecidability/Compactness/Main`). `fairBudget` and `fairBudgetTV` are `exists_isFairBudget_of_mem_closure` and `exists_monotone_tvDist_le`; the uniform statements follow from `fairBudgetTV` by the two reductions above, and the fixed ones from the uniform ones.

### 7.7 The support face

**The face** (`Compactness/Faces`, any finite poset $`P`$, `S : Finset P` with the induced order of the subtype). A vector vanishing off $`S`$ is the push-forward of its restriction along the monotone inclusion `Subtype.val : S → P` (`pushMass_subtype_val`), so `pushMass_mem_closure` (§6.4) gives $`U(S)\subseteq U(P)`$ on the face (`mem_closure_of_restrict_mem_closure`). Conversely, let $`v\in U(P)`$ vanish off $`S`$. For each $`k`$, `exists_monotone_tvDist_le` on $`N=`$ `netDim m k` bits (§7.6) gives a monotone $`f:B_N\to P`$ with $`v(f(\omega))\ne0`$ for every $`\omega`$, hence with values in $`S`$, and $`d_{TV}(\mathrm{fairImageLaw}\,f,v)\le1/(k+1)`$ (`netDim_bound`). Read in $`S`$, $`f`$ is a monotone map $`g:B_N\to S`$. The fair law of $`f`$ is zero off $`S`$ and is that of $`g`$ on $`S`$, and for two vectors vanishing off $`S`$ the total variation is that of the restrictions (`tvDist_restrict`); so the fair law of $`g`$ is as close to the restriction of $`v`$ as the fair law of $`f`$ is to $`v`$ (`tvDist_fairImageLaw_subtype_val`). So the restriction of $`v`$ is within $`1/(k+1)`$ of a finite image law of $`S`$ for every $`k`$, and lies in $`U(S)`$ (`mem_closure_of_forall_tvDist_le`, by $`|x_a-y_a|\le2d_{TV}`$): `restrict_mem_closure`, and with the first part `mem_closure_iff_restrict_mem_closure`. No increasing retraction $`P\to S`$ is used.

**The budget on the support** (`exists_monotone_tvDist_le_card_support`). Take $`S`$ the support of $`v\in U(P)`$, of size $`s=`$ `Fintype.card S`. The restriction lies in $`U(S)`$, and `exists_monotone_tvDist_le` on $`S`$ gives a monotone $`g:B_N\to S`$ for every $`N\ge2^{s+1}`$; composed with the inclusion it is a monotone map into the support of $`v`$ with the same total variation to $`v`$ (`tvDist_fairImageLaw_subtype_val`).

**The assembly** (`Undecidability/Compactness/Support`). `closureFace` is `mem_closure_iff_restrict_mem_closure`, `fairBudgetTVSupport` is `exists_monotone_tvDist_le_card_support`.

**Files:** `Undecidability/Compactness/Statements`, `SupportStatements`, `Fold`, `PairSelection`, `FairBudget`, `CodedPosets`, `RationalTest`, `Net`, `Faces`, `Main`, `Support`.
**Uses:** `Undecidability/Compactness/FairReadings`, `Undecidability/Compactness/Enumeration` (§6.10), `Laws/PushForward`, `Laws/TotalVariation` (§4.1), `BernoulliCube.WalshBessel` (BernoulliCube), `Tools/Analysis/BoxPigeonhole`, `Tools/Analysis/PowEstimates`, `Tools/Algebra/Sums`.

## 8. Real feasibility and membership in $`\mathcal F(P)`$ are computably enumerable

The systems of polynomial equations and weak and strict inequalities with integer coefficients that have a real solution form a computably enumerable set; as a client, so do the rational laws in $`\mathcal F(P)`$, for a fixed finite poset and uniformly in a poset code. It stands on two Lean dependencies: `Mrdp` (integer polynomial syntax `Mrdp.PolyExpr` and computability) and `Tarski`, whose theorem that a nonempty $`\mathbb Q`$-semialgebraic set has a point with real algebraic coordinates (`IsSemialgebraic.exists_mem_forall_isAlgebraic`) gives the completeness of the certificates.

### 8.1 The statements

**Setting.** A system (`Tools/Computability/PolySystem`, definitions only) is `PolySystem := List PolyExpr × List PolyExpr × List PolyExpr`: equations $`p=0`$, weak inequalities $`p\ge0`$ and strict inequalities $`p>0`$, with $`p`$ a `Mrdp.PolyExpr` (integer coefficients, variables $`x_0,x_1,\dots`$). `PolySystem.RealFeasible S`: some $`x:\mathbb N\to\mathbb R`$ satisfies all its conditions. A system with rational coefficients is one of these after clearing denominators. `RatVec`, `PosetCode` and `RatVec.onPoset` are those of §7.1.

**The three statements** (`Undecidability/Membership/Statements`), all proved (`Undecidability/Membership/Main`):

- `RealFeasibilityRE` (`realFeasibilityRE`): `REPred PolySystem.RealFeasible`.
- `FiniteMembershipREUniform` (`finiteMembershipREUniform`): the pairs of a valid poset code and a rational vector on $`\mathbb N`$ whose reading on the coded poset lies in $`\mathcal F(P)`$ form a computably enumerable set.
- `FiniteMembershipRE` (`finiteMembershipRE`): for a fixed finite poset $`P`$ (with a `Primcodable` instance), the rational vectors in $`\mathcal F(P)`$ form a computably enumerable set.

Points worth checking: `PolySystem.lean` imports only Mathlib and `Mrdp.Computability.PolyExpr`; `Membership/Statements.lean` imports only it and `Undecidability/Compactness/Statements`; membership is in $`\mathcal F(P)`$ itself, not in its closure.

### 8.2 The plan of the proof

1. **Certificates** (§8.3; `Tools/Computability/IntPoly`, `Tools/Computability/FeasCert`). A certificate names a real algebraic point by an integer polynomial with a sign change on a rational interval and polynomial expressions for the coordinates; its validity is a primitive recursive test made only of evaluations at integers and rationals (`primrecPred_certValid`).
2. **Soundness** (§8.4): a system with a valid certificate is feasible (`realFeasible_of_certValid`).
3. **Completeness** (§8.5): a feasible system has a solution with real algebraic coordinates (`exists_isAlgebraic_of_realFeasible`, through Tarski), and such a solution has a valid certificate (`exists_certValid_of_isAlgebraic`).
4. **Real feasibility** (`Tools/Computability/RealFeasibility`, `rePred_realFeasible`): feasibility is the projection of the decidable predicate "`cert` is a valid certificate of `S`" (`computablePred_certValid`), hence computably enumerable by Mrdp's `ComputablePred.exists_re`. This is `realFeasibilityRE`.
5. **The client** (§8.6; `Undecidability/Membership/FiniteMembership`): a rational law is in $`\mathcal F(P)`$ iff some monotone table admits biases solving a polynomial system; enumerate the tables and apply real feasibility.

### 8.3 Certificates and the integer check

**Univariate reading** (`Tools/Computability/IntPoly`, namespace `PosetLaws.Tools.IntPoly`). Polynomials stay `PolyExpr` syntax throughout. `eval1 g t` reads $`g`$ as a polynomial in one variable by setting every variable to $`t`$; `toPoly g` is that polynomial in $`\mathbb Z[X]`$ (`aeval_toPoly`), and every integer polynomial is one (`exists_toPoly_eq`). By folds over the syntax (`PolyExpr.fold`), all primitive recursive by Mrdp's `PolyExpr.primrec_fold`:

- `degBound g` bounds the degree of `toPoly g` (`natDegree_toPoly_le`, `primrec_degBound`);
- `homEval a b g = (v, e)` with $`v=b^e\,g(a/b)`$ (`homEval_fst`, `primrec_homEval`), so the sign of $`g(a/b)`$ is the sign of an integer;
- `homSubst qs d P = (G, e)` with $`G(t)=d^e\,P(q_0(t)/d,q_1(t)/d,\dots)`$ (`eval1_homSubst`, `primrec_homSubst`);
- `lipBound B g = (B', L)` with $`|g(t)|\le B'`$ and $`|g(s)-g(t)|\le L|s-t|`$ on $`[-B,B]`$ (`abs_eval1_le`, `abs_eval1_sub_le`, monotone in $`B`$: `lipBound_mono`; `primrec_lipBound`).

`IdentityCheck k G m h` checks $`kG(j)=m(j)h(j)`$ at the integers $`j\le`$ the sum of the degree bounds; it is decidable (`primrecPred_identityCheck`) and implies the identity at every real (`eval1_eq_of_identityCheck`); a polynomial identity passes it (`identityCheck_of_toPoly`).

**The certificate** (`Tools/Computability/FeasCert`, definitions). `FeasCert` is a tuple `(m, qs, d, c, N, eqW, weakW)`: an integer polynomial $`m`$, numerators `qs` and a denominator $`d>0`$ of the point $`x_i=q_i(\theta)/d`$ (`certPoint`), the interval $`[(c-1)/N,(c+1)/N]`$, and witness lists for the equations and the weak inequalities. `CertValid S cert` asks:

- `SignChange m c N`: $`m`$ has values of opposite signs at the two ends, by `homEval`;
- for each equation $`P`$, with $`G`$ the homogenized substitution of $`P`$, a quotient witness `QuotOK G m (k, h)`: $`k\ne0`$ and `IdentityCheck k G m h`;
- for each strict inequality, `PosOn G c N`: the value at the centre $`c/N`$, by `homEval`, exceeds $`L/N`$, with $`L`$ the Lipschitz bound of `lipBound` on $`[-B,B]`$, $`B=\lfloor|c|/N\rfloor+1`$, which contains the interval;
- for each weak inequality, a quotient witness or `PosOn`.

Every check is an evaluation at integers or rationals, so validity is primitive recursive (`primrecPred_signChange`, `primrecPred_posOn`, `primrecPred_quotOK`, `primrecPred_certValid`, `computablePred_certValid`). No coefficient-list arithmetic, normalization or pseudo-remainder is used.

### 8.4 Soundness

`realFeasible_of_certValid`. A sign change gives a root $`\theta`$ of $`m`$ in the interval by the intermediate value theorem (Mathlib's `intermediate_value_Icc`; `signChange_iff`, `exists_eval1_eq_zero_of_signChange`). At $`\theta`$: a quotient witness gives $`kG(\theta)=m(\theta)h(\theta)=0`$ with $`k\ne0`$, so $`G(\theta)=0`$ (`eval1_eq_zero_of_quotOK`); `PosOn` and the Lipschitz bound give $`G>0`$ on the whole interval (`posOn_iff`, `eval1_pos_of_posOn`). Since $`G(\theta)=d^e P(x)`$ with $`d>0`$, the signs transfer to $`P`$ at the point `certPoint qs d θ` (`eval_certPoint_eq_zero_iff`, `eval_certPoint_pos_iff`).

### 8.5 Completeness

**An algebraic solution** (`Tools/Computability/RealFeasibility`). Only the variables below `systemVarBound S` occur (`lt_systemVarBound`). The solutions in these $`n`$ variables, `solSet n S` (with `toMv n P` a rational `MvPolynomial` indexed by $`\mathrm{Fin}(n)`$, and `aeval_toMv`), form a $`\mathbb Q`$-semialgebraic set (`isSemialgebraic_solSet`, by Tarski's Boolean closure), nonempty when $`S`$ is feasible. Tarski's `IsSemialgebraic.exists_mem_forall_isAlgebraic` gives it a point with algebraic coordinates, extended by zero (`eval_joinEnv_zero_eq`): `exists_isAlgebraic_of_realFeasible`.

**Real algebraic numbers** (`Tools/Algebra/Polynomial/RealAlgebraic`, Mathlib only). Finitely many real algebraic numbers are values of rational polynomials at one real algebraic $`\theta`$ (`exists_isAlgebraic_forall_exists_aeval_eq`, by Mathlib's `Field.exists_primitive_element`); rational polynomials have integer multiples, with a common positive multiple for finitely many (`exists_map_eq_C_mul`, `exists_pos_map_eq_C_mul`, by `IsLocalization.integerNormalization`); an integer polynomial proportional to the minimal polynomial of $`\theta`$ vanishes at $`\theta`$ and its derivative does not (`aeval_derivative_ne_zero_of_map_eq_C_mul_minpoly`: the minimal polynomial is irreducible, hence separable in characteristic zero); and a real polynomial changes sign at a simple root (`exists_mul_neg_of_eval_derivative_ne_zero`).

**The certificate** (`Tools/Computability/FeasCert`). Given an algebraic solution $`x`$: write its first coordinates as $`q_i(\theta)/d`$ (`exists_certPoint_eq`), take for $`m`$ the cleared minimal polynomial of $`\theta`$ (`exists_toPoly_eq`), and the interval $`[(\lfloor\theta N\rfloor-1)/N,(\lfloor\theta N\rfloor+1)/N]`$ for large $`N`$. For large $`N`$ the sign change holds (`eventually_signChange`) and `PosOn` holds for every $`G`$ with $`G(\theta)>0`$ (`eventually_posOn`, using `lipBound_mono` for a bound uniform in $`N`$); every $`G`$ with $`G(\theta)=0`$ is divisible by the minimal polynomial, which gives a quotient witness (`exists_quotOK`). Assembled: `exists_certValid_of_certPoint`, `exists_certValid_of_isAlgebraic`.

### 8.6 The client: membership in $`\mathcal F(P)`$

**The system** (`Undecidability/Membership/FiniteMembership`, definitions). For a table $`t`$ of a map $`B_N\to\lbrace0,\dots,m-1\rbrace`$ (as in §7.6), `cubeWeight N j` is the polynomial $`\prod_{b<N}(\text{bit }b\text{ of }j\ ?\ x_b : 1-x_b)`$ in the biases, `cubeMass N t a` the sum of the weights of the vertices $`j`$ with $`t[j]=a`$, and `membershipSystem m q N t` the system with the equations $`\mathrm{den}(q)\cdot\mathrm{mass}(a)-\mathrm{num}(q,a)=0`$ for $`a<m`$ and the weak inequalities $`x_b\ge0`$, $`1-x_b\ge0`$ for $`b<N`$. It is primitive recursive in its data (`primrec_cubeWeight`, `primrec_cubeMass`, `primrec_membershipSystem`).

**Evaluation.** `cubeWeight` evaluates to the Bernoulli weight of the vertex (`eval_cubeWeight`) and `cubeMass` to the weight of the fibre (`eval_cubeMass`), so the system is feasible iff some biases in $`[0,1]`$ give each value $`a<m`$ the mass $`\mathrm{num}(q,a)/\mathrm{den}(q)`$ (`realFeasible_membershipSystem_iff`); the reading law of a map is the weight of the fibres in its table (`readingLaw_eq_sum_tableFun`). With the tables of §7.6 (`List.listsOver`, `TableMono`, `codedTableOf`, `exists_codedTableOf_eq`): for each $`N`$, a rational vector read on a valid code is the reading law of a monotone map on $`N`$ inputs with biases in $`[0,1]`$ iff some monotone table $`t`$ of length $`2^N`$ has a feasible `membershipSystem` (`exists_readingLaw_iff_exists_realFeasible`). With the full-support readings of `Laws/Reading` (`exists_fullSupport_reading`, `readingLaw_mem_finiteImageLaws`): it is in $`\mathcal F(P)`$ iff this holds for some $`N`$ (`mem_finiteImageLaws_iff_exists_realFeasible`).

**Uniform version** (`finiteMembershipREUniform_of_realFeasibilityRE`). The feasibility of `membershipSystem` is c.e. in $`(c,q,N,t)`$ by a many-one reduction to `RealFeasibilityRE` (`REPred.preimage`); validity of the code, $`t\in`$ `List.listsOver` and `TableMono` are decidable (`primrecPred_isPartialOrder`, `Primrec.list_listsOver`, `primrecPred_tableMono`), so the conjunction is c.e. (`REPred.and`), and the witness $`(N,t)`$, decoded from a natural number, is projected out (`REPred.exists`).

**Fixed poset** (`finiteMembershipRE_of_finiteMembershipREUniform`). The constant code `posetCodeOf P` and the renumbering `RatVec.toNat` give a many-one reduction to the uniform statement; membership transfers along the order isomorphism `posetCodeIso` (`comp_orderIso_mem_finiteImageLaws`, `onPoset_toNat_comp_posetCodeIso`), as in §7.6.

**The assembly** (`Undecidability/Membership/Main`). `realFeasibilityRE` is `Tools.rePred_realFeasible`; `finiteMembershipREUniform` and `finiteMembershipRE` follow by the two reductions above.

**Files:** `Tools/Computability/PolySystem`, `Tools/Computability/IntPoly`, `Tools/Algebra/Polynomial/RealAlgebraic`, `Tools/Computability/FeasCert`, `Tools/Computability/RealFeasibility`, `Undecidability/Membership/Statements`, `Undecidability/Membership/FiniteMembership`, `Undecidability/Membership/Main`.
**Uses:** Mrdp (`PolyExpr`, `PolyExpr.fold`, `PolyExpr.primrec_fold`, `PolyExpr.eval_congr`, `ComputablePred.exists_re`), Tarski (`IsSemialgebraic`, `IsSemialgebraic.exists_mem_forall_isAlgebraic`), `Laws/Reading`, `Undecidability/Compactness/Enumeration` (§6.10), `Undecidability/Compactness/CodedPosets` (§7.6), `Laws/PushForward` (§4.1), ComputableAnalysis's `ComputableAnalysis.Computability.RE`.

## 9. Membership in $`F_m(P)`$ is decidable

Membership of rational laws in $`F_m(P)`$, the finite image laws of a finite poset with a fixed number $`m`$ of Bernoulli inputs, is decidable, for a fixed finite poset and uniformly in a poset code. The reason is that real feasibility of polynomial systems is decidable, by Tarski's theorem that the first-order theory of $`\mathbb R`$ is decidable (Tarski's `Tarski.realTheoryDecidable`; see S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §2.5).

### 9.1 The statements

**Setting.** `finiteImageLawsDim P m` is $`F_m(P)`$ (`ImageLaws.lean`), and $`\mathcal F(P)=\bigcup_mF_m(P)`$ (`finiteImageLaws_eq_iUnion`). `PolySystem`, `RatVec`, `PosetCode` and `RatVec.onPoset` are those of §7.1 and §8.1.

**The three statements** (`Undecidability/Decision/Statements`), all proved (`Undecidability/Decision/Main`):

- `RealFeasibilityDecidable` (`realFeasibilityDecidable`): `ComputablePred PolySystem.RealFeasible`.
- `FiniteMembershipDimDecidable` (`finiteMembershipDimDecidable`): for a fixed finite poset $`P`$ (with a `Primcodable` instance), the pairs $`(m,q)`$ of a number of inputs and a rational vector with $`q\in F_m(P)`$ form a decidable set.
- `FiniteMembershipDimDecidableUniform` (`finiteMembershipDimDecidableUniform`): the triples of a valid poset code, a number $`m`$ and a rational vector on $`\mathbb N`$ whose reading on the coded poset lies in $`F_m(P)`$ form a decidable set.

Points worth checking: `Decision/Statements.lean` imports only `Undecidability/Membership/Statements`; the number of inputs $`m`$ is part of the input, so the statement is uniform in $`m`$; without a bound on $`m`$, membership in $`\mathcal F(P)`$ is only shown computably enumerable (§8).

### 9.2 Real feasibility from Tarski's theorem

`Tools/Computability/RealFeasibilityDecidable`. A polynomial expression of Mrdp is a term of Tarski with the same constructors (`termOf`, `eval_termOf`), and the two codings agree (`encode_termOf`), so `termOf` is primitive recursive. A system $`S`$ becomes the quantifier-free formula `systemFormula S`, the conjunction (Tarski's `Formula.conj`, a fold) of $`p=0`$, $`0\le p`$ (Tarski's `Formula.le`, the formula $`\neg(0<0-p)`$) and $`0<p`$ over its equations, weak and strict inequalities (`holds_systemFormula_iff`); it is primitive recursive (`primrec_systemFormula`, from the constructors that Tarski's `Tarski.ModelTheory.Formula.Primrec` shows primitive recursive: `Formula.primrec_eqZero`, `Formula.primrec_pos`, `Formula.primrec₂_le`, `Formula.primrec_conj`). The system is feasible iff the formula `not (systemFormula S)` does not hold under every environment (`realFeasible_iff_not_forall_holds`), so a decision procedure for the theory of $`\mathbb R`$ decides feasibility by a many-one reduction and a negation: `computablePred_realFeasible_of_realTheoryDecidable`. No quantifier and no bound on the variables is needed, since the free variables of the formula are its environment.

### 9.3 Membership in $`F_m(P)`$

`Undecidability/Membership/FixedInputs`, on the system of §8.6 with the number of inputs fixed.

- **Reading laws** (§4.1). $`F_m(P)`$ consists of the laws `readingLaw p f` of monotone $`f:\lbrace0,1\rbrace^m\to P`$ at biases in $`[0,1]`$ (`Laws.mem_finiteImageLawsDim_iff_readingLaw`), and an order isomorphism $`P\simeq Q`$ identifies $`F_m(Q)`$ with $`F_m(P)`$ (`Laws.comp_orderIso_mem_finiteImageLawsDim_iff`).
- **The tables.** A rational vector read on a valid code lies in $`F_m(P)`$ iff some monotone table $`t`$ of length $`2^m`$ in `List.listsOver` has a feasible `membershipSystem` (`mem_finiteImageLawsDim_iff_exists_realFeasible`: `mem_finiteImageLawsDim_iff_readingLaw`, then `exists_readingLaw_iff_exists_realFeasible` of §8.6 with $`N=m`$): the same system as in §8.6, without the full-support readings, since $`m`$ is fixed.
- **Uniform version** (`finiteMembershipDimDecidableUniform_of_realFeasibilityDecidable`). Feasibility of `membershipSystem` is decidable in $`(c,m,q,t)`$ by composing `RealFeasibilityDecidable` with `primrec_membershipSystem`; `TableMono` and the validity of the code are primitive recursive; the tables form a computable finite list, so the finite disjunction over them is decidable. The closure properties used are in ComputableAnalysis's `ComputableAnalysis.Computability.ComputablePred`: `ComputablePred.comp`, `ComputablePred.and`, and `ComputablePred.exists_mem_list` (a disjunction over a computable list).
- **Fixed poset** (`finiteMembershipDimDecidable_of_finiteMembershipDimDecidableUniform`). The constant code `posetCodeOf P` and `RatVec.toNat` give a many-one reduction to the uniform statement, as in §8.6; membership transfers along `posetCodeIso` (`onPoset_toNat_comp_posetCodeIso`, `comp_orderIso_mem_finiteImageLawsDim_iff`).

**The assembly** (`Undecidability/Decision/Main`). `realFeasibilityDecidable` is `Tools.computablePred_realFeasible_of_realTheoryDecidable Tarski.realTheoryDecidable` (§9.2); `finiteMembershipDimDecidableUniform` and `finiteMembershipDimDecidable` follow by the two reductions of §9.3.

**Files:** `Undecidability/Decision/Statements`, `Tools/Computability/RealFeasibilityDecidable`, `Undecidability/Membership/FixedInputs`, `Undecidability/Decision/Main`.
**Uses:** Tarski (`Tarski.Term`, `Tarski.Formula`, `Tarski.Formula.conj`, the module `Tarski.ModelTheory.Formula.Primrec`, `Tarski.realTheoryDecidable`), Mrdp (`PolyExpr`), `Undecidability/Membership/FiniteMembership` (§8.6), `Undecidability/Compactness/CodedPosets` and `Enumeration` (§7.6, §6.10), `Laws/PushForward` (§4.1).

## 10. Undecidability of moment inequalities and partition polynomials

Let $`f_1,\dots,f_n`$ be increasing functions on a Bernoulli cube, with the squarefree moments $`k_S=\mathbb E\prod_{i\in S}f_i`$. No algorithm decides which integer polynomial inequalities in these moments hold for all such functions. This is so for homogeneous quadratics and functions with values in $`[0,1]`$, for polynomials in which every function occurs in exactly two factors of every monomial, and for *partition polynomials* $`\sum_\pi c_\pi\prod_{A\in\pi}k_A`$, the class to which Sahi's inequalities belong. As in §6 the reason is explicit: one algorithm turns every integer polynomial $`P`$ into an inequality of the class that fails for some functions exactly if $`P`$ has a zero in positive integers. The inequalities are translations of those of §6.

### 10.1 The statements

**Setting** (`Undecidability/Moments/Statements`). Functions $`f_1,\dots,f_n`$ are increasing real functions on one cube `Cube N` with independent Bernoulli bits of arbitrary biases $`p:\mathrm{Fin}\,N\to[0,1]`$; no independence between the functions is assumed. `momentVec p f` is $`S\mapsto\mathbb E\prod_{i\in S}f_i`$, $`S`$ given by its indicator in `Cube n`, so $`k_\emptyset=1`$. `momentSetIn V n` collects these vectors for values in $`V`$: $`M_n`$ (`momentSet`, $`V=[0,\infty)`$), $`C_n`$ (`boundedMomentSet`, $`[0,1]`$), the increasing indicators (`indicatorMomentSet`, $`\lbrace0,1\rbrace`$), and the mean-one points of $`M_n`$ (`meanOneMomentSet`, $`k_{\lbrace i\rbrace}=1`$). An instance is syntax: `MomentPoly n` is a list of monomials $`(c,[S_1,\dots,S_r])`$ standing for $`c\,k_{S_1}\cdots k_{S_r}`$ (a `PolyList (Cube n)`, §6.1); `PolyList.eval` is its value and `PolyList.Valid P K` says the value is nonnegative on $`K`$. The syntactic classes: `IsHomogeneous d` (every monomial has $`d`$ factors, $`k_\emptyset`$ counted), `HasIncidenceDegree r` (every index lies in exactly $`r`$ factors of every monomial, with multiplicity) and `IsPartition` (the factors of every monomial are nonempty and each index lies in exactly one of them, so they are the blocks of a set partition; Sahi's $`E_3=2k_{123}-k_1k_{23}-k_2k_{13}-k_3k_{12}+k_1k_2k_3`$ is one).

**Equations become inequalities** (`Undecidability/Explicit/Statements`, proved in `Undecidability/Explicit/Moments`). For each class there is a primitive recursive map from integer polynomials $`P`$ to inequalities of the class, such that $`P`$ has a zero in positive integers exactly if the inequality fails for some functions:

| class | functions | theorem | map |
|---|---|---|---|
| homogeneous quadratics on $`C_n`$ | $`n\ge34`$ | `momentEquationReduction` | `momentInequality` |
| incidence degree two on $`M_n`$ | $`n\ge68`$ | `incidenceTwoEquationReduction` | `incidenceInequality` |
| partition polynomials on $`M_m`$ | $`m\ge136`$ | `partitionEquationReduction` | `partitionInequality` |

In each class the violated inequalities form a computably enumerable set to which every computably enumerable predicate reduces (`momentViolationComplete`, `incidenceTwoViolationComplete`, `partitionViolationComplete`), and every program becomes a partition inequality that holds exactly if the program does not halt (`partitionInequalityOfProgram`).

**Undecidability** (`Undecidability/Explicit/NotRE`):

- `momentQuadraticValidityNotRE : MomentQuadraticValidityNotRE`: for $`n\ge34`$ the homogeneous quadratics valid on $`C_n`$ are not computably enumerable.
- `incidenceTwoValidityNotRE : IncidenceTwoValidityNotRE`: for $`n\ge68`$ the polynomials of incidence degree two valid on $`M_n`$ are not computably enumerable.
- `partitionValidityNotRE : PartitionValidityNotRE`: for $`m\ge136`$ the partition polynomials valid on $`M_m`$ are not computably enumerable.
- `partitionValidityUndecidable : PartitionValidityUndecidable`: for $`m\ge136`$ validity on $`M_m`$ is undecidable, its valid instances are not computably enumerable, and it stays undecidable among partition polynomials.
- `partitionNoCompleteCertificates : PartitionNoCompleteCertificates`: for $`m\ge136`$, no computably enumerable certificate relation that is sound on partition polynomials proves all valid ones.

**Domains and violations**, for every $`n`$:

- `partitionValidityDomains : PartitionValidityDomains` and `incidenceTwoValidityDomains : IncidenceTwoValidityDomains`: for partition polynomials, and for polynomials of incidence degree two, validity is the same on $`M_n`$, on $`C_n`$, on the increasing indicators, on the functions of mean one, and on the closures of the first three moment sets.
- `momentViolationRE : MomentViolationRE`: the polynomials invalid on $`M_n`$ form a computably enumerable set.

Points worth checking: the instances are integer syntax, so "computably enumerable" is meant for `MomentPoly n` with its `Primcodable` structure; the moment sets allow any number $`N`$ of input bits and any biases, $`N=0`$ included.

### 10.2 The plan of the proof

1. **Moment vectors and syntax** (§10.3). The bounded moment vectors are the upper masses of the image laws on the cube: $`C_n=\mathrm{Ind}_n=J\,\mathcal F(B_n)`$. So an instance of §6 on $`B_n`$ becomes a homogeneous quadratic in the moments of $`n`$ functions.
2. **Domains** (§10.4): positive rescalings of the functions multiply a polynomial of incidence degree $`r\ge1`$ by a positive constant, so all the testing domains agree.
3. **The mask correction** (§10.5, §10.6): from a homogeneous quadratic $`B`$ on $`C_d`$ to a polynomial on $`M_{2d}`$ with the same validity.
4. **Partition polynomials** (§10.7): two copies make the pairs of a quadratic disjoint, which the partition gadget needs, and padding with singleton blocks reaches every larger number of functions.
5. **Violations** (§10.8): invalidity is witnessed by a rescaled empirical law and an integer test, enumerated as in §6.10.

The numbers of functions are $`34`$ for quadratics, $`2\cdot34=68`$ for incidence degree two and $`2\cdot2\cdot34=136`$ for partition polynomials. The three maps are the compositions `momentInequality hn P = quadPoly (cubeInequality hn P)`, `incidenceInequality n P = incidenceReduction n (momentInequality le_rfl P)` and `partitionInequality m P = partitionReduction m (momentInequality le_rfl P)`, with 34 functions in the last two. Undecidability follows from `not_rePred_of_iff_not_hasPosRoot` (§6.2). A sound computably enumerable certificate relation that proves all valid partition polynomials would enumerate them, by dovetailing over the certificates (`partitionNoCompleteCertificates`).

### 10.3 Moment vectors, syntax and bounded moments

- **Any cube** (`Moments/Basic`). `momentOf q f` is the moment vector on any finite cube `ι → Bool` with biases $`q`$, and `momentVec` is its case `ι = Fin N` (`momentVec_eq_momentOf`); moment vectors on any cube with a bias vector lie in the moment sets (`momentOf_mem_momentSetIn`), so constructions may use whatever cube is convenient. $`\mathrm{Ind}_n\subseteq C_n\subseteq M_n`$ (`momentSetIn_mono`), $`k_\emptyset=1`$ (`momentOf_bot`).
- **Syntax** (`Syntax/PolyList`, `Moments/Incidence`). Sums, multiples and products have the expected values (`PolyList.eval_append`, `PolyList.eval_smul`, `PolyList.eval_mul`, §6.4), and keep homogeneity (`PolyList.IsHomogeneous.mul`) and the incidence vector `PolyList.HasIncidence r` (nonempty factors, index $`i`$ in exactly $`r_i`$ factors; `IsPartition` is `HasIncidence 1`, `PolyList.isPartition_iff_hasIncidence`). Homogeneity and being a partition polynomial are decidable (`PolyList.primrecPred_isHomogeneous`, `PolyList.computablePred_isPartition`). The value is continuous in $`k`$ (`PolyList.continuous_eval`), so validity on a set is validity on its closure (`PolyList.valid_closure_iff`).
- **$`C_n=J\,\mathcal F(B_n)`$** (`Moments/Bounded`). The upper mass $`(J\nu)_S=\nu\lbrace v\ge S\rbrace`$ (`Cube.upperMass`) is inverted by an integer Möbius transform (`Cube.mobius_upperMass`). The upper mass of the law of a monotone reading is the moment vector of the indicators of its coordinates (`upperMass_readingLaw`); conversely each bounded function is sampled by an increasing bit on fresh independent coordinates, for a family indexed by any finite type (`exists_sample_family` of `BernoulliCube.Extension`), so `exists_upperMass_eq_of_mem_boundedMomentSet` and `boundedMomentSet_eq_indicatorMomentSet`.
- **Quadratics** (`Moments/Quadratic`). For an instance $`e=(L,Z)`$ of §6, `quadPoly e` is the polynomial `oneNegSquarePoly e` with the Möbius transform substituted for the masses (`mobiusPoly`), a homogeneous quadratic in the moments (`isHomogeneous_quadPoly`). At $`J\nu`$ it has the value of the quadratic of $`e`$ at $`\nu`$ (`eval_quadPoly`), so it is valid on $`C_n`$ iff $`e`$ is valid (`quadValid_iff_valid_quadPoly`), and it is primitive recursive (`primrec_quadPoly`).

### 10.4 Scaling and the testing domains

`Moments/Scaling`. Multiplying $`f_i`$ by $`m_i`$ multiplies $`k_S`$ by $`\prod_{i\in S}m_i`$ (`momentOf_mul_left`), so a polynomial of incidence degree $`r`$ is multiplied by $`\prod_i m_i^r`$ (`eval_scale_of_hasIncidenceDegree`). Every point of $`M_n`$ is a rescaling by a positive integer of a point of $`C_n`$ (`exists_bounded_scale_of_mem_momentSet`), and rescalings of points of $`C_n`$ lie in $`M_n`$ (`scale_mem_momentSet`); positive means rescale to mean one (`exists_meanOne_scale`), and a zero mean forces $`k_S=0`$ for every $`S\ni i`$ (`eq_zero_of_mean_eq_zero`). Moment vectors of positive functions are dense in $`M_n`$ (`momentSet_subset_closure_pos`, by $`f+\varepsilon`$), and those of $`(0,1]`$-valued functions in $`C_n`$ (`boundedMomentSet_subset_closure_pos`, by $`\varepsilon+(1-\varepsilon)f`$).

`Moments/Domains`. For incidence degree $`r\ge1`$, validity on $`M_n`$ is validity on $`C_n`$ (`valid_momentSet_iff_valid_boundedMomentSet`) and on the mean-one points (`valid_momentSet_iff_valid_meanOneMomentSet`: a zero mean kills every monomial, since every monomial contains every index); with $`C_n=\mathrm{Ind}_n`$ and `valid_closure_iff` this gives the six equivalences (`validity_domains`), whose cases $`r=1`$ and $`r=2`$ are `partitionValidityDomains` and `incidenceTwoValidityDomains`.

### 10.5 Factor replacement and isotonic calibration

Two tools on the Bernoulli cube of §6.5.

- **Isotonic calibration** (`Tools/Probability/IsotonicCalibration`). For $`F,G`$ increasing and nonnegative on a full-support cube, $`g=\mathbb EG`$, $`h=\mathbb E[FG]>0`$, $`U=Fg/h`$, $`T=FG/h`$ and $`V=\mathrm{isoProj}(U-T+1)`$: $`V`$ is increasing with values in $`[0,1]`$, and $`0\le\mathbb E[(U-V)W]\le\mathbb E[TW]-\mathbb EW`$ for every increasing $`W\ge0`$ (`exists_isCalibrated`, predicate `IsCalibrated`). The bounds are the contraction inequality (`contraction`, §6.5) with $`f=U`$, $`g=T-1`$; the range is the bounds of the projection tested on lower and upper sets (§12.5, `le_isoProj_of_forall_isLowerSet`, `isoProj_le_of_forall_isUpperSet`): on every lower set $`L`$ the data $`U-T+1`$ have nonnegative integral, since $`U\ge0`$ and the increasing $`T`$ of mean one has nonpositive covariance with $`\mathbf 1_L`$; on every upper set $`W`$ the integral of $`U-T`$ is $`-\mathop{\mathrm{cov}}(F\mathbf 1_W,G)/h\le0`$ by Harris (`isoProj_calibration_nonneg`, `isoProj_calibration_le_one`, `isoProj_calibration_mem_Icc`).
- **Factor replacement** (`Tools/Probability/FactorReplacement`). With $`u_S=\mathbb E\prod_SU_i`$, $`v_S=\mathbb E\prod_SV_i`$ and the costs $`D_{i,A}=\mathbb E[T_i\prod_AU_j]-u_A`$ (`replacementCost`, nonnegative: `replacementCost_nonneg`), the recursion $`R_\emptyset=0`$, $`R_S=\sum_{i\in S}(D_{i,S\setminus i}+R_{S\setminus i})`$ (`replaceBound`, a recursion on a fuel argument with the unfolding lemma `replaceBound_eq`) bounds the loss: $`0\le u_S-v_S\le R_S`$ (`factor_replacement`) and $`0\le u_Su_T-v_Sv_T\le R_Su_T+u_SR_T`$ (`factor_replacement_mul`). The proof replaces the factors one at a time (`factor_replacement_partial_le`, with the lower bound `factor_replacement_lower`).

### 10.6 The mask correction

- **Pinning** (`BernoulliCube.Extension`). Every Bernoulli product is the image of a full-support product under a monotone expectation-preserving map (`exists_fullSupport_isCubeExt`, with `IsCubeExt` of §6.5), so the calibration may assume full support.
- **Gadgets** (`Moments/Gadgets`). On $`2d`$ functions $`F_1,\dots,F_d,G_1,\dots,G_d`$ (indices `castAdd d i`, `natAdd d i`), from a point $`K`$: $`g_i=k_{G_i}`$ (`gK`), $`h_i=k_{F_iG_i}`$ (`hK`), $`u_S=k_{F_S}\prod_Sg_i/h_i`$ (`uK`), $`D_{i,A}`$ (`DK`) and $`R_S`$ (`RK`). Multiplied by products of the $`h`$'s these are integer moment polynomials (`uNum`, `dNum`, `rNum`; values `eval_uNum`, `eval_dNum`, `eval_rNum`), each monomial containing every index of $`F_S`$ and $`G_S`$ exactly once (`hasIncidence_uNum`, …). The partition gadget `partGadget S T` (disjoint $`S,T`$) and the incidence-two gadget `incGadget S T` fill the missing indices with the blocks $`F_iG_i`$ (`eval_partGadget`, `isPartition_partGadget`, `eval_incGadget`, `hasIncidence_incGadget`, and the error polynomials `partGadgetErr`, `incGadgetErr`).
- **Extraction** (`Moments/Extraction`, `exists_bounded_of_mem_momentSetIn_pos`). At the moment vector of positive functions, every $`h_i>0`$, every $`u_S\ge0`$, and some $`v\in C_d`$ has $`0\le u_Su_T-v_Sv_T\le R_Su_T+u_SR_T`$: pin, calibrate $`U_i=F_ig_i/h_i`$ against $`T_i=F_iG_i/h_i`$, and replace the factors.
- **The mask** (`Moments/Mask`, `exists_mask`). Conversely, for $`f_i`$ increasing with values in $`(0,1]`$ and $`\rho<\min f_i`$, fresh mask bits $`z_i`$ of bias $`\rho`$ and $`G_i=z_i/\rho`$, $`F_i=1`$ on a hit and $`(f_i-\rho)/(1-\rho)`$ otherwise, give a point of $`M_{2d}`$ with $`h=1`$, $`u_S=\mathbb E\prod_Sf_i`$ and all $`D_{i,A}=0`$ (the block moment `momentOf_mask_pairBlock`, with `bernExp_prod_apply`).
- **The transfer** (`Moments/Transfer`). A pair gadget (`IsPairGadget`) gives, for admissible pairs, polynomials worth $`W\,u_Su_T`$ and $`W(R_Su_T+u_SR_T)`$ with $`W\ge0`$, $`W=1`$ when all $`h_i=1`$. The transfer of a homogeneous quadratic $`B=\sum c_{ST}k_Sk_T`$ is $`\sum c_{ST}\,\mathrm{Gad}(S,T)+\lvert c_{ST}\rvert\,\mathrm{Err}(S,T)`$ (`transferPoly`), valid on $`M_{2d}`$ iff $`B`$ is valid on $`C_d`$ when all pairs are admissible (`valid_transferPoly_iff`): if $`B`$ is valid, by density it suffices to test positive functions, where the value is at least $`W\,B(v)\ge0`$ (`mul_le_mul_add_abs_mul`); if $`B(v)<0`$, by density and openness also at $`(0,1]`$-valued functions, and the mask realizes $`B(v)`$ as a value of the transfer. It keeps the incidence vector of the gadgets (`hasIncidence_transferPoly`) and is primitive recursive (`primrec_transferPoly`). `isPairGadget_part` (disjoint pairs, $`W=\prod h_i`$) and `isPairGadget_inc` (all pairs, $`W=(\prod h_i)^2`$).

### 10.7 Two copies, padding, and the reductions

- **Two copies** (`Moments/TwoCopies`). For $`Q=\sum c_{ST}k_Sk_T`$ on $`n`$ slots, `twoCopies Q` on $`2n`$ slots $`X_1,\dots,X_n,Y_1,\dots,Y_n`$ is $`\sum c_{ST}\,\mathbb E X_S\,\mathbb E Y_T+(\sum\lvert c_{ST}\rvert)\sum_i(\mathbb EX_i+\mathbb EY_i-2\mathbb E[X_iY_i])`$ (`penaltyPoly`); it is homogeneous of degree two (`isHomogeneous_twoCopies`), its pairs are disjoint (`disjoint_pairOf_twoCopies`), and it is valid on $`C_{2n}`$ iff $`Q`$ is valid on $`C_n`$ (`valid_twoCopies_iff`): $`a+b-2ab\ge\lvert a-b\rvert`$ on $`[0,1]`$ and `Finset.abs_prod_sub_prod_le_of_mem_Icc` bound the move from $`\mathbb EX_T`$ to $`\mathbb EY_T`$ by the penalty; conversely, indicators (`boundedMomentSet_eq_indicatorMomentSet`) copied into both slots make the penalty vanish.
- **Padding** (`Moments/Padding`). `padPoly r P` lifts every factor from `Cube k` to `Cube m` (`Cube.pad`) and appends $`r`$ copies of each singleton $`\lbrace j\rbrace`$, $`k\le j<m`$ (`padSingles`); its value is the value of $`P`$ at the first $`k`$ functions times $`\prod_{j\ge k}(\mathbb Ef_j)^r`$ (`eval_padPoly`), so it keeps validity in both directions (`valid_padPoly_iff`, constants one for the converse) and the incidence vector (`hasIncidence_padPoly`), and is primitive recursive (`primrec_padPoly`).
- **Partition polynomials** (`Moments/Partition`). `partitionReduction m Q = padPoly 1 (transferPoly partGadget partGadgetErr (twoCopies Q))` is a partition polynomial (`isPartition_partitionReduction`), valid on $`M_m`$ iff $`Q`$ is valid on $`C_{34}`$ (`valid_partitionReduction_iff`), and primitive recursive.
- **Incidence degree two** (`Moments/IncidenceTwo`). `incidenceReduction n Q = padPoly 2 (transferPoly incGadget incGadgetErr Q)` needs no second copy; it has incidence degree two, the same validity, and is primitive recursive.

### 10.8 Violations are computably enumerable

`Moments/Violation`. $`P`$ is invalid on $`M_n`$ iff for some $`L\in\mathbb N`$ some law $`\nu`$ in the closure of the finite image laws on `Cube n` makes $`P(L^{|S|}(J\nu)_S)`$ negative (`not_valid_momentSet_iff`, from `exists_bounded_scale_of_mem_momentSet` and $`C_n=J\,\mathcal F(B_n)`$), an open condition on $`\nu`$ (`isOpen_eval_scaledUpperMass_neg`). At the empirical law of a nonempty list of points, the sign is the sign of an integer computed primitive recursively (`ViolatesAt`, `violatesAt_iff_eval_neg`, `computablePred_violatesAt`), and the enumeration of §6.10 (`rePred_exists_mem_closure_finiteImageLaws`) with dovetailing over $`L`$ (`REPred.exists`) gives `momentViolationRE`.

**Files:** `Undecidability/Moments/Statements`, `Basic`, `Incidence`, `Bounded`, `Quadratic`, `Scaling`, `Domains`, `Gadgets`, `Extraction`, `Mask`, `Transfer`, `TwoCopies`, `Padding`, `Partition`, `IncidenceTwo`, `Violation`; `Undecidability/Explicit/Moments`, `NotRE`; `Tools/Probability/IsotonicCalibration`, `FactorReplacement`.
**Uses:** §6 (`cubeInequality`, `quadraticViolationRE`, the readings of §4.1, the enumeration of §6.10), `BernoulliCube.Extension` (BernoulliCube), §6.5, `Tools/Probability/IsotonicBounds` (§12.5), `Tools/Algebra/ProductEstimates`.

## 11. A fixed quadratic that reads all partial computable functions

For a rational polynomial $`f`$ in the atom masses of a Boolean cube $`B_m`$, let $`A_f(\delta)`$ be the maximum of $`f`$ over the laws $`\mu\in U(B_m)`$ with top mass $`\mu_\top\le\delta`$, and $`D(\delta)=A_f(\delta)-A_f(0)-\delta`$ its *dilated excess*. One fixed quadratic $`f`$ on $`B_{55}`$ has an excess that is flat at $`0`$, whose positive loci are exactly the effectively open subsets of $`[0,1]`$, whose ratios approximate every computable continuous function on them, and which reads every partial computable function $`\varphi_i(n)`$ at two caps and at one cap. The proof uses the display construction and the integer test of §6, the computable compactness of §7, and two Lean dependencies: `Mrdp` (DPRM, Cantor's pairing, the monomial registers, and Jones's universal pair $`(58,4)`$) and `ComputableAnalysis` (`ComputableAnalysis`: Cauchy names, prefix machines, effectively open subsets of $`[0,1]`$, certified intervals, rational polygons and computable continuous functions).

### 11.1 The statements

**Setting** (`Undecidability/CapCompiler/Defs`, `Undecidability/Wildness/Setting`). For an objective $`F`$ on the laws of $`B_m`$, `capMax F δ` is $`A_F(\delta)`$, the supremum of $`F`$ over the laws of $`U(B_m)`$ with $`\mu_\top\le\delta`$, and `capSup F δ` the supremum over $`\mathcal F(B_m)`$ alone. For a rational `MvPolynomial` $`f`$ indexed by $`B_m`$, evaluated by `MvPolynomial.aeval`, `capExcess f` is $`D`$. For a cap $`\tau>0`$, an address $`e`$ and $`y\in[0,1]`$: the sample $`q_e(y)=\tau(4+y)2^{-3e-5}`$ (`sampleCap`), the ratio $`R_e(y)=D(2q_e(y))/D(q_e(y))`$ (`capRatio`) on $`\mathop{\mathrm{dom}}R_e=\lbrace y\in[0,1]:D(q_e(y))>0\rbrace`$ (`capRatioDom`). $`\Phi(i,n)=\varphi_i(n)`$ for the numbering of Mathlib's `Nat.Partrec.Code` (`phi`); $`\langle i,n,r\rangle=\langle\langle i,n\rangle,r\rangle`$ with Cantor's pairing `Nat.cantorPair` of Mrdp, not Mathlib's `Nat.pair` (`readAddress`); $`\delta_j=\tau2^{-6j-3}`$ (`readCap`); $`\Theta=(c/x)^{1/(4M)}`$ (`oneCapTheta`) and the value $`v_2(Y)/(2M-1)-2j-1`$, $`Y`$ the integer nearest to $`\Theta`$ (`oneCapValue`). The notions of computable analysis are those of ComputableAnalysis: a name of $`O\subseteq[0,1]`$ (`IsUnitOpenName`, `EffectivelyOpenUnit`), a computable continuous function for a name (`IsComputableContinuousFor`), Cauchy names (`Real.IsCauchyName`) and type-2 algorithms run on prefixes (`evalPrefix`).

**Statements 0–3** (`Undecidability/Wildness/Statements`, namespace `PosetLaws.Undecidability.Wildness`), for an excess $`D`$ and a cap $`\tau`$:

- `BaselineFlat` (statement 0): $`D\ge0`$ on $`[0,\tau]`$; $`D(\delta)\le K2^{-\tau/\delta}`$ on $`(0,\tau]`$; $`D(\delta)=o(\delta^k)`$ for every $`k`$; $`D(q_e(y))>0`$ iff $`D(2q_e(y))>0`$.
- `PositiveLoci` (statement 1): the domains $`\mathop{\mathrm{dom}}R_e`$ are exactly the effectively open subsets of $`[0,1]`$; a name of $`\mathop{\mathrm{dom}}R_e`$ is computable from $`e`$, and an address from a name.
- `Approximation` (statement 2): one computable map takes a name of $`O`$ and codes of computable continuous $`r,\varepsilon:O\to(0,\infty)`$ to an $`e`$ with $`\mathop{\mathrm{dom}}R_e=O`$ and $`\lvert R_e-r\rvert<\varepsilon`$ on $`O`$; `ApproximationConverse`: a computable sequence of addresses approximating $`r`$ to $`2^{-k}`$ on $`O`$ makes $`O`$ effectively open and $`r`$ computable continuous.
- `TwoCapReading` (statement 3, two caps), at an offset $`r_0`$: with $`j=\langle i,n,r_0\rangle`$, if $`\Phi(i,n)`$ is undefined then $`D(\delta_j)=D(2\delta_j)=0`$; if $`\Phi(i,n)=k`$ both are positive and $`\lvert D(2\delta_j)/D(\delta_j)-(1+k)\rvert<1/4`$.
- `OneCapReading` (statement 3, one cap): if $`\Phi(i,n)=k`$, then $`\Theta`$ at $`x=D(\delta_j)`$ is within $`1/4`$ of an integer and `oneCapValue` is $`k`$.
- `OneCapDecoder`: one computable prefix machine that reads only $`j`$ and a Cauchy name of a real $`x`$ and, under the promise that $`\Theta`$ is within $`1/4`$ of an integer when $`x>0`$, halts exactly when $`x>0`$, with output `oneCapValue`.

`IsFixedQuadraticReader m τ M f c` collects, for one objective and one rational $`c`$: total degree at most two (`totalDegree_le`), $`c>0`$ (`pos`), $`A_f(0)=0`$ (`capMax_zero`), the suprema over $`\mathcal F(B_m)`$ equal to the maxima over $`U(B_m)`$ at every cap $`\delta\ge0`$ (`capSup_eq`), and statements 0–3 with the decoder (`baseline`, `loci`, `approx`, `converse`, `reading` at one offset $`r_0`$ for both readings, `decoder`).

**The three statements**, all proved (`Undecidability/Wildness/Main`):

- `FixedQuadraticReaderFiftyFive` (`fixedQuadraticReaderFiftyFive`): some rational quadratic $`f`$ on $`B_{55}`$ and some rational $`c`$ satisfy `IsFixedQuadraticReader 55 (2^(-42)) 131076 f c`.
- `FixedQuadraticReader` (`fixedQuadraticReader`): the same for some $`d`$, with $`m=d+15`$ and $`\tau=2^{-d-2}`$.
- `DilatedExcessReading` (`dilatedExcessReading`): for some $`d`$, a quadratic on $`B_{d+15}`$ with $`A_f(0)=0`$, the suprema equal to the maxima, statement 0 and the reading at two caps.

Points worth checking: the exponent $`M=131076`$ is `FourPortPrice.priceExp`. The sentence "a single algorithm, given $`(i,n)`$ and approximations of $`D(\delta_j)`$, halts exactly when $`\Phi(i,n)`$ is defined" would be vacuous, since such an algorithm may ignore the approximations and run $`\varphi_i(n)`$. Its place take `OneCapReading` and `OneCapDecoder`: the machine sees only $`j`$ and the name of $`x`$ and must work for every $`x`$ of the promise.

### 11.2 The plan of the proof

1. **The display gate machine** (§11.3, §11.4; `gateMachine`): products and affine constraints between readings of a law, with a test that certain readings are natural multiples of another one.
2. **Representations and the four-port price** (§11.5, §11.6; `FourPortPrice.exists_representation`, `fourPortPrice`): a quadratic $`Q(t,\mu)`$ that is positive only near certificates of quadruples of a computably enumerable set, and whose maximum is a known price.
3. **The cap modulus** (§11.7; `isGreatest_capMax`, `capSup_eq_capMax`, `capMax_sub_capMax_le`): how fast the capped maximum can grow.
4. **The dilated cap sampler** (§11.8, §11.9; `Wildness.exists_readerData`): the objective $`f`$ and the bounds of its excess at the samples, for a given table of records. The structure `Wildness.ReaderData` is all that the readers use.
5. **The readers** (§11.9–§11.12) prove statements 0–3 and the decoder from `ReaderData`, for the fixed table (`Wildness/Table`).
6. **The main theorems** (§11.13, §11.14; `Undecidability/Wildness/Main`): `generalReader` for every representation of the table and every admissible dimension; `fixedQuadraticReader` with a representation from DPRM; `fixedQuadraticReaderFiftyFive` with one from Jones's universal pair.

### 11.3 Product laws and display systems

- **Product and append laws** (`Laws/Product`, `Undecidability/CubeLaws`). The product of two laws (`Laws.prodLaw`, §4.1) read on the concatenated cube (`appendLaw`, along `Cube.splitIso`) is a finite image law if the factors are (`appendLaw_mem_finiteImageLaws`); a Bernoulli weight is one (`Laws.bernWeight_mem_finiteImageLaws`).
- **Gluing** (`Tools/Order/MonotoneGlue`). Monotone maps on pieces of a preorder that are cross-incomparable (`CrossIncomparable`) glue into one monotone map, constant top above the pieces and bottom elsewhere (`crossGlue`, `monotone_crossGlue`).
- **Display systems** (`Undecidability/Display/Gluing`, namespace `Displays`). A word $`b`$ of $`B_d`$ is *near* a center $`c`$ (`NearCenter`) if it differs from $`c`$ by at most one added and one removed bit. A display system (`IsDisplaySystem`) is a family of centers whose near sets are pairwise cross-incomparable and avoid the top word. For $`d\ge4`$ and $`4d^2L\le\binom{d}{d/2}`$ there is one with $`L`$ centers (`exists_isDisplaySystem`): the middle layer has a class of a sum-and-square code over $`\mathbb Z/p`$, $`p`$ a Bertrand prime, of size at least $`\binom{d}{d/2}/p^2`$ (`exists_le_card_sumSqCode`, `Tools/Combinatorics/SumSquareCode`), and two words of one class differ in at least three places on each side. Gluing finite image laws $`\nu_i`$ of $`B_l`$ on the near sets, with fair tags elsewhere, gives one finite image law of $`B_{d+l}`$ (`glueMap`, `readingLaw_glueMap`, `IsDisplaySystem.exists_glued_law`). Admissible $`d`$ exist for every $`L`$ (`Nat.exists_even_four_mul_sq_mul_le_choose`, `Tools/Combinatorics/CentralBinom`).

### 11.4 The display gate machine

**Setting** (`Undecidability/GateMachine/Defs`, namespace `GateMachine`). A gate program (`GateProgram V k`) has a finite type $`V`$ of slots, a scale slot $`x`$, $`k`$ register slots $`v_1,\dots,v_k`$, product constraints $`w_c=w_aw_b`$ and rational affine constraints in a parameter $`t`$ (`AffConstr`, `AffConstr.eval`); a realizable point (`GateProgram.Realizable`) satisfies all of them in $`[0,1]^V`$, with zero scale and registers or with every register a natural multiple of a positive scale. A residual form on $`B_m`$ (`ResForm`, `ResForm.eval`) is a rational linear form in the atom masses plus a slope times $`t`$; $`\eta`$ is the largest absolute value over a list $`R`$ of them (`resMax`). The machine reads a slot by $`\ell_w(\mu)=2^d\mu(S_w)`$ for a set $`S_w`$ of words of $`B_{d+12}`$ (`reading`), and an affine constraint becomes a residual form through the readings (`affForm`). `displayCount` is the number $`L`$ of displays, and `AdmissibleDim d L` says $`d`$ is even, $`d\ge4`$ and $`4d^2L\le\binom{d}{d/2}`$. `GateMachine/Basic` gives the basic API (`ResForm.eval_affForm`, `abs_le_resMax`, `resMax_sq_le_sum`, `reading_nonneg`, `reading_le`).

**Statement** (`gateMachine`, `GateMachine/Main`). For all sizes $`(|V|,|P|,k)`$, $`k\ge1`$, and every admissible $`d`$ there are $`C\ge1`$ and $`0<x_0\le1/16`$ such that every program has readings and residual forms with: the affine forms are in $`R`$ and are its only forms with a nonzero slope; on $`U(B_{d+12})`$, $`0\le\ell_w\le1+2^d\eta`$ and $`\lvert\ell_c-\ell_a\ell_b\rvert\le C\eta`$ for each product; if $`0<x=\ell_x\le x_0`$ and $`\eta\le x^{51201}`$, every register is within $`Cx^{26}`$ of a natural multiple of $`x`$; and every realizable point is read exactly by a law of $`\mathcal F(B_{d+12})`$ with all residuals zero and top mass $`2^{-d}`$. The constants are chosen after the sizes and $`d`$ and before the program.

**Proof.**

1. *Extended program and layout* (`GateMachine/Program`, `GateMachine/Layout`). The machine adds the exposure chain $`\varepsilon_{r+1}=\varepsilon_r^2`$ ($`\varepsilon_0=x`$, $`r<9`$), and for each register the slots $`g,s,p`$, $`q`$ and the monomials $`M_{rj}`$, $`r\le5`$, $`j\le9`$, with the products $`p=sg`$, $`M_{r+1,0}=M_{r0}s`$, $`M_{r,j+1}=M_{rj}\varepsilon_9`$ (`ExtSlot`, `extProd`; $`|V|+9+62k`$ home slots and $`|P|+9+60k`$ products, `card_homeSlot`, `card_extProd`). A layout (`Layout`, `exists_layout`) puts on a display system the centers of $`k`$ register displays, $`\lceil(|V|+9+62k)/12\rceil`$ home displays (twelve slots each) and $`\lceil(|P|+9+60k)/4\rceil`$ gate displays (four gates each). An event is a tag pattern and a set of payload words (`Event`, `evSet`).
2. *Residuals* (`GateMachine/Residuals`). Besides the affine forms, $`R`$ has, all of slope zero (`machineForms`): the tag forms $`\ell(\tau,B_{12})-1`$ (`tagConstr`), the neighbour forms at the centers (`nbrConstr`), five gate forms per product (`gateConstrs`: for the bits $`X_1,X_2,X_3`$ of a gate, $`X_1\approx a`$, $`X_2\approx1-a`$, $`X_3\approx b`$, $`X_1X_3+X_2X_3\approx X_3`$, $`c\approx X_1X_3`$), the register forms $`9g-v-8x`$ and $`9p-x`$ (`regConstrs`), and the atom forms $`720\,\ell(W,\lbrace y\rbrace)-\sum_{a,j}c(y,a,j)\,\ell(M_{aj})`$ of the coefficients of the comparison law of §6.7 (`atomConstr`). Only affine forms have a slope (`exists_eq_affForm_of_slope_ne_zero`).
3. *Range and products* (`GateMachine/Range`). A tag form bounds every reading by $`1+2^d\eta`$ (`reading_evSet_mem`). At a gate center the display lemma (§6.6) gives a law of $`U(B_{12})`$ within $`C\eta`$ of the nominal payload law when $`\eta\le1/8`$ (`IsDisplayBound`, `exists_isDisplayBound`), and the gate estimate gives $`\lvert\ell_c-\ell_a\ell_b\rvert\le K\eta`$ (`IsDisplayBound.abs_gate_le_of_le`); for $`\eta>1/8`$ the readings are at most $`2^d`$ (`abs_gate_le_of_gt`; `exists_isGateBound`).
4. *Rounding* (`GateMachine/Rounding`, `exists_register_rounding`). With $`\delta=\max(K,0)\,\eta`$ the exposure chain ends within $`4^9\delta`$ of $`x^{512}`$ (`Rounding.abs_sub_pow_512_le`), and the product chains give $`\lvert M_{rj}-qs^r\varepsilon_9^j\rvert\le2^{17}\delta`$ with $`q=M_{00}`$ (`Rounding.abs_monomial_sub_le`). Then the rounding of a register (§6.7, `Undecidability/RegisterRounding`) puts $`v/x`$ near a natural number. Each smallness condition has the form $`Ax\le1`$ and becomes a power of $`x`$ (`Rounding.mul_mul_le_pow`). The rounding bound $`Cx^{26}`$ for the readings of one register is `exists_nat_reg_le` (`GateMachine/Main`).
5. *Exact realization* (`GateMachine/Realization`, `exists_realization`). With $`v_i=n_ix`$, $`t=x^{512}`$ and $`s_i=1/(n_i+8)`$, the extended slots take the values `extVal` ($`\varepsilon_r=x^{2^r}`$, $`g_i=(v_i+8x)/9`$, $`p_i=x/9`$, $`M^i_{aj}=q_is_i^at^j`$), which satisfy every product exactly (`extVal_extProd`). The display laws (`dispLaw`) are $`w_{12}(s_i,t)`$ on the register displays (the point mass at $`\bot`$ when $`t=0`$, `w12_zero`) and Bernoulli laws on the home and gate displays. The glued law reads every slot exactly (`reading_slotEv`) and every residual vanishes (`eval_internalConstrs_eq_zero`).

### 11.5 Representations

**Setting** (`Undecidability/FourPortPrice/Defs`, namespace `FourPortPrice`). A `Representation` has unknowns $`n_0,\dots,n_k`$, $`k\ge4`$, and a list of homogeneous integer quadratic forms. A certificate of $`j=(A,B,P,T)\in\mathbb N^4`$ (`IsCertificate`) is a natural vector with $`n_0=1`$, the ports $`n_1,\dots,n_4`$ (`port`) equal to $`j`$, at which every form vanishes; `Represents W` says the certified $`j`$ are exactly those of $`W`$. The height is $`\max(1,n_1,\dots,n_k)`$ (`height`) and $`R_j`$ the least height (`leastHeight`); `pairs` are the monomials $`n_an_b`$ that occur, `pairCount` their number $`N_E`$, and `priceDisplays` the number of displays of the price program.

**Statement** (`exists_representation`, `FourPortPrice/Representation`). Every computably enumerable set of quadruples has a representation.

**Proof.** A c.e. set $`W`$ of quadruples is Diophantine (`Dioph.of_rePred`), so $`j\in W`$ exactly when one integer polynomial in the four ports and $`n`$ further unknowns has a natural root with the ports $`j`$. The register compiler (`Representation.ofPolySystem`, described in §11.14) turns this polynomial into a representation whose certificates of $`j`$ are exactly these roots (`exists_isCertificate_ofPolySystem_iff`). `FourPortPrice/Basic` gives the API of ports, heights, tents, ramps and labels (`exists_height_eq_leastHeight`, `Represents.exists_isCertificate`, `tent_pos_iff`).

### 11.6 The four-port relative price

**Statement** (`fourPortPrice`, `FourPortPrice/Main`; the bounds are the structure `PriceBounds` of `FourPortPrice/Defs`). For $`j\in W`$, a phase $`l\in\lbrace0,1\rbrace`$ and real $`t`$: the ramp $`\gamma_{jl}(t)=\max(0,\min(1,B2^{-l}t-A,A+2-B2^{-l}t))`$ (`ramp`, through `tent`), the labels $`P_{j0}=B`$, $`P_{j1}=P`$ (`label`), $`M=131076`$ (`priceExp`) and $`\pi_{jl}(t)=P_{jl}^2(\gamma_{jl}(t)/R_j)^M`$ (`pricePi`). Let $`E`$ represent $`W`$ with positive ports, $`d`$ be admissible for `E.priceDisplays`, $`m=d+15`$ and $`\tau=2^{-d-2}`$. Then there are a rational polynomial $`Q`$ of total degree at most two in $`t`$ and the atom masses (evaluated by `priceEval`), a rational $`\xi\in(0,1/32]`$, $`C\ge1`$ and an integer $`h>0`$ such that for every $`t\in[0,1]`$: (1) some $`\mu\in\mathcal F(B_m)`$ with $`\mu_\top=\tau t`$ has $`Q(t,\mu)\ge0`$; (2) for $`j\in W`$ and each phase, some $`\mu\in\mathcal F(B_m)`$ with $`\mu_\top=\tau t`$ has $`Q(t,\mu)\ge P_{jl}^2\min(\xi,\gamma_{jl}(t)/R_j)^M`$; (3) every $`\mu\in U(B_m)`$ with $`Q(t,\mu)>0`$ is charged to an active $`(j,l)`$: $`Q(t,\mu)\le(1+C/R_j)\pi_{jl}(t)`$; (4) $`Q`$ is Lipschitz in $`t`$ with constant $`2h^2(2^d+1)`$ on probability vectors. Statements 1–2 are stated with witness laws at the exact cap, since `sSup ∅ = 0` in Lean would make a supremum form of statement 1 vacuous.

**The price program** (`FourPortPrice/Program`). For a representation with $`N`$ pairs, the gate program `Representation.priceProgram` has the registers $`v_a`$, the products $`\Pi_{ab}`$, the slacks $`\sigma_a`$, fifteen named slots (`PriceSlot`) and the chain $`y_1,\dots,y_{16}`$: $`2k+N+33`$ slots (`card_slot`) and $`N+23`$ products (`Representation.length_prods`). Its affine constraints are listed by `Representation.forall_mem_affs_iff`; only $`t'=t`$ contains the parameter (`Representation.ct_eq_zero_of_mem_affs`).

**The objective** (`FourPortPrice/Objective`). It lives on $`B_{d+15}`$: the machine cube $`B_{d+12}`$ (the marginal `marg`) and three output bits (`outBit`). It is $`Z^2-2Z+2b_1b_2-h^2\bigl(\sum_\rho\rho^2+(b_1-\ell_x)^2+(b_2-\ell_{P^*})^2\bigr)`$ (`priceObj`), where $`b_i`$ are the masses of $`O_i=0`$ (`bitMass`), $`Z`$ the mass of $`O_1=O_2=0`$ (`bothMass`), and the sum runs over the residual forms of the machine without repetitions. `priceQ` is the same expression as a polynomial of total degree two (`priceEval_priceQ`, `totalDegree_priceQ_le`). Statement 4 (`abs_priceObj_sub_le`) holds because the residual of $`t'=t`$ is the only one with a slope.

**Lower bounds** (`FourPortPrice/Lower`). The machine reads a realizable point exactly with a law $`\mu_0`$; its product with independent output bits (`outLaw`, an `appendLaw` of §11.3) has objective $`((1-q_1)(1-q_2))^2-h^2(\dots)`$ (`priceObj_outLaw`). The zero point (`zeroPoint`) gives statement 1 (`exists_lower_zero`). For a record of $`j`$, the integral point `recordPoint` of a certificate of least height, with scale $`x=\min(\xi,\gamma/R_j)`$, has objective $`P_{jl}^2x^M`$, which gives statement 2 (`exists_lower_record`). The third output bit fixes the top mass $`2^{-d-2}t`$.

**The upper bound** (`FourPortPrice/Upper`, `UpperStepsCore`, `UpperSteps`, `UpperStepsPrice`).
- *Step 0* is proved on laws (`Upper`): association on the up-sets $`\lbrace O_1=1\rbrace`$ and $`\lbrace O_2=1\rbrace`$ (§4.2) gives $`Z\ge b_1b_2`$ (`bitMass_mul_bitMass_le_bothMass`), hence $`Q\le(b_1b_2)^2-h^2\eta^2`$ (`priceObj_le_sq_sub_sq`), $`\eta`$ the largest residual.
- *Steps 1–8* are real inequalities on the readings of the price program (`UpperStepsCore`): the chain $`y_1,\dots,y_{16}`$ pins the scale (`abs_chain_sub_pow_le`, `scale_bounds_of_approx`); the rounding of the machine gives a certificate of $`j`$ (`exists_isCertificate_of_approx`); the phase and the ramp are read within $`O(\eta)`$; Steps 6–8 (`UpperStepsPrice`) compare $`b_1b_2`$ with $`x^{65537}\hat P`$, and $`Q`$ with $`(1+C_p/R_j)\pi_{jl}(t)`$ (`le_one_add_div_mul_sq_mul_div_pow`); `exists_charge_of_approx` assembles them.
- *Constants.* All constants are explicit (`UpperSteps`: `chainConst`, `scaleConst`, `upperEps`, `upperH`, `upperCp`; `exists_upper_constants`).

**The assembly** (`FourPortPrice/Main`): run the machine on the price program, take a rational $`\xi\le\min(\varepsilon,1/32)`$ (`exists_rat_pos_le`) and $`h=\max(\lceil H\rceil,1)`$, and use the four statements as above.

### 11.7 The cap modulus

**Statement** (`CapCompiler/Modulus`). Let $`m\ge1`$, and let the objective $`F`$ on $`U(B_m)`$ be $`B`$-Lipschitz in total variation. At every cap $`\delta\ge0`$ the maximum $`A_F(\delta)`$ is attained (`isGreatest_capMax`) and equals the supremum over $`\mathcal F(B_m)`$ (`capSup_eq_capMax`); and $`0\le A_F(\delta)-A_F(\sigma)\le B(1-\sigma/\delta)\delta^{1/m}`$ for $`0\le\sigma\le\delta`$, $`\delta>0`$ (`capMax_mono`, `capMax_sub_capMax_le`).

**Proof.** The cap set is compact (`isCompact_capSet`) and nonempty (`capSet_nonempty`), so $`A_F(\delta)`$ is attained. The single tool is thinning (`CapCompiler/Thinning`): some coordinate has mean at most $`\mu_\top^{1/m}`$ (`exists_coordMean_le_rpow`), and lowering it (`thinLaw`, which keeps $`\mathcal F`$ and $`U`$: `thinLaw_mem_finiteImageLaws`, `thinLaw_mem_closure`) moves the law by a controlled total variation (`tvDist_thinLaw_le`); this gives the modulus (`exists_thin_top_eq`). For the equality of the supremum and the maximum, a law of $`U(B_m)`$ is approximated by finite image laws (`exists_mem_finiteImageLaws_near`) and an approximant above the cap is thinned back below it (`exists_mem_finiteImageLaws_capped_near`).

### 11.8 The fixed table, records and the sampler

**Records and the fixed table** (`Wildness/SamplerDefs` and `Wildness/Table`, namespace `Wildness`). A `Record` is $`(a,b,p)`$ with integers $`b\ge8`$, $`p\ge1`$, $`-1\le a\le b-1`$; its ramp `Record.ramp` is positive exactly on the window $`(a/b,(a+2)/b)`$; at the address $`e`$, with $`N_e=2^{3e+5}`$ (`addrScale`), its labels are $`N_eb`$ and $`N_ep`$ (`Record.label`) and its tuple is $`(4b+a,N_eb,N_ep,2^{N_eb+N_ep})`$ (`Record.tuple`, `tableTuples`). Records are `Primcodable` through the valid triples (`Record.IsValid`, `Record.equivValid`). The fixed table `fixedTable` has at the odd address $`2i+1`$ the records whose code is in the domain of $`\varphi_i`$ (`recordsOf`, `mem_fixedTable_odd`), and at the even address $`2\langle i,n,r\rangle`$, when $`\Phi(i,n)=k`$, the single record $`(-1,b,p)`$ (`readRecord`) with $`b=2^{2M(e+k+1)-3e-5}`$ (`readScale`) and $`p`$ the integer nearest to $`b\sqrt{k+1}`$ (`readNum`, through `Nat.sqrt`).

**The charged representation** (`Wildness/SamplerDefs`, `Wildness/Charge`, namespace `FourPortPrice.Representation`). `charge` adds four unknowns $`S,J,J_2,J_4`$ (`chargeNew`) and forms that force $`S=1+\sum n_a`$, $`J=B(2S+1)`$, $`J_2=J^2`$, $`J_4=J^4`$, so the least height of $`j`$ becomes $`[B(2S_j+1)]^4`$ with $`S_j`$ the least witness sum (`leastSum`, `leastHeight_charge`); for the tuple of a record this is `chargedHeight`.

**The sampler.** Let $`E_0`$ represent the tuples of a table and $`d`$ be admissible for the price program of its charged representation. There are a rational quadratic $`f`$ on $`B_{d+15}`$ and constants $`c,\xi,C,K`$ with $`A_f(0)=0`$, $`0\le D(\delta)\le K2^{-\tau/\delta}`$ on $`(0,\tau]`$, and at every cap $`2^lq_e(y)`$: a witness law of $`\mathcal F(B_m)`$ at the exact cap with $`f(\mu)-2^lq_e(y)\ge c\Lambda^2\min(\xi,\gamma_\rho(y)/R_{e,\rho})^M`$ for every active record $`\rho`$ at $`e`$, and for every law of $`U(B_m)`$ below the cap, $`f(\mu)-2^lq_e(y)\le0`$ or $`\le c(1+C/R_{e,\rho})\Lambda^2(\gamma_\rho(y)/R_{e,\rho})^M`$ for some active $`\rho`$.

**Proof** (`Wildness/Sampler`). The four-port price is applied to the charged representation; its bounds (`FourPortPrice.PriceBounds`) hold for a quadratic $`Q(t,\mu)`$. The objective is $`f(\mu)=\mu_\top+c\,Q(\mu_\top/\tau,\mu)`$ with $`\tau=2^{-d-2}`$ and $`c=\tau/(2L)`$ (`Wildness/Objective`: `samplerObjective`, of total degree at most two, `totalDegree_samplerObjective_le`). Below the cap $`\tau t`$, $`f(\mu)-\tau t\le c\,Q(t,\mu)`$ (`FourPortPrice.PriceBounds.aeval_sub_le`); $`A_f(0)=0`$ (`FourPortPrice.PriceBounds.capMax_zero`); flatness follows from $`\pi\le K2^{-\tau/\delta}`$ (`pricePi_le_two_rpow`, `FourPortPrice.PriceBounds.capExcess_le`); and the bounds at the caps are `FourPortPrice.PriceBounds.sampler_lower` and `FourPortPrice.PriceBounds.sampler_upper`, with the record facts of `Wildness/Records` (the sample parameter, the tuple and its ramp, `pricePi_le_inv_leastHeight`).

### 11.9 Reader data and statement 0

**Reader data** (`Wildness/ReaderData`; `Wildness/Sampler`). `ReaderData T d f c ξ C K S` bundles the conclusion of the sampler for the table $`T`$ with heights $`R_{e,\rho}=[N_eb(2S_{e,\rho}+1)]^4`$ written through witness sums $`S`$, and the equality of the suprema and the maxima (`capSup_eq`). `exists_readerData` builds it from the sampler and the cap modulus, applied with the Lipschitz constant of $`f`$ in total variation (`exists_tvLipschitz_aeval`, `Wildness/Lipschitz`). Every reader below takes only `ReaderData`.

**The excess at the samples** (`Wildness/ReaderBasic`). With $`R_{e,\rho}`$ = `readerHeight`, at $`2^lq_e(y)`$: $`D`$ is positive exactly when a record at $`e`$ is active at $`y`$ (`ReaderData.capExcess_pos_iff_active`); it is at least $`c\Lambda_l^2\min(\xi,\gamma/R)^M`$ for an active record (`ReaderData.le_capExcess_of_active`), and at most $`c(1+C/R)\Lambda_l^2(\gamma/R)^M`$ when the record is the only one at $`e`$ (`ReaderData.capExcess_le_of_unique`).

**Statement 0** (`ReaderData.baselineFlat`): $`D\ge0`$ on $`[0,\tau]`$; the flatness bound; $`D(\delta)=o(\delta^k)`$ for every $`k`$, from $`2^{-\tau/\delta}=o(\delta^k)`$ (`isLittleO_two_rpow_neg_div`); and $`D(q_e(y))>0\iff D(2q_e(y))>0`$, both being equivalent to an active record.

### 11.10 Statement 1: positive loci

**The table is c.e.** (`Wildness/TableRE`). Both kinds of rows are projections of c.e. relations built from $`\Phi`$ (`partrec₂_phi`) and primitive recursive record arithmetic (`primrec₂_readScale`, `primrec₂_readNum`, `primrec_readAddress`): `rePred_mem_fixedTable`, and the tuples, `rePred_mem_tableTuples_fixedTable`.

**Statement 1** (`Wildness/Loci`, `ReaderData.positiveLoci`). By the bounds at active records, $`D(2^lq_e(y))>0`$ exactly when some record $`\rho`$ at $`e`$ has $`y`$ in its window (`ReaderData.capExcess_pos_iff_active`), and then it is at most the upper bound of an active record, since the cap maximum is attained (`ReaderData.exists_active_capExcess_le`); so $`\mathop{\mathrm{dom}}R_e`$ is $`[0,1]`$ intersected with the union of the windows at $`e`$ (`ReaderData.capRatioDom_eq`); since the table is c.e., this is a name computable from $`e`$ (ComputableAnalysis's `exists_computable_isUnitOpenName`). Conversely, for a name $`c`$ of $`O`$, the records with $`p=1`$ whose closed window has a certificate for $`c`$ (`nameRecords`) are c.e. (`rePred_mem_nameRecords`) and their windows cover exactly $`O`$ (`IsUnitOpenName.union_nameRecords`, through `Record.exists_record_of_scale`); an index $`i`$ of them is computable from $`c`$ (`Code.exists_computable_eval_dom_iff`), and the address is $`2i+1`$.

### 11.11 Statement 2 and its converse

**Statement 2** (`Wildness/ApproxRecords`, `Wildness/Approximation`; `ReaderData.approximation`). At active records the ratio satisfies $`(p/b)^2/\kappa\le R_e(y)\le\kappa(p/b)^2`$ with $`\kappa\le1+1/b`$ once $`b\ge\lceil C\rceil`$ (`ReaderData.capRatio_bracket`, `one_add_div_readerHeight_le`). A record is approximating (`IsApproxRecord`) when $`b\ge\max(\lceil C\rceil,\lceil1/\xi\rceil)`$, its closed window is certified, and the rational polygons of $`r`$ and $`\varepsilon`$ on it pass two rational tests. These records form a c.e. relation (`rePred_isApproxRecord`, with ComputableAnalysis's `RatPolygon.primrecPred_forall_le_add`), they are sound (`IsApproxRecord.bounds`) and they cover $`O`$ (`exists_isApproxRecord`, from continuity and the density of $`(p/b)^2`$); together, $`\lvert R_e-r\rvert<\varepsilon`$ on $`O`$ (`ReaderData.abs_capRatio_sub_lt`).

**The converse** (`Wildness/Converse`, `ReaderData.approximationConverse`). `Wildness/Compute` and `Wildness/ComputeSamples` give computable Cauchy names of the samples $`D(q_e(y))`$ and $`D(2q_e(y))`$ at rational $`y`$, uniformly in $`e`$, from a computable dense net of rational laws and the cap modulus (`CapExcessData`, `exists_capExcessData`, `CapExcessData.computableRealOn_capExcess_sampleCap`), with Lipschitz constants in $`y`$ independent of $`e`$ (`CapExcessData.lipschitzOnWith_capExcess_sampleCap`). ComputableAnalysis then gives codes for the samples, for their quotient on certified intervals inside $`\mathop{\mathrm{dom}}R_e`$, and for the uniform limit (`approximationConverse_of_computable`, `approximationConverse_capExcess`); statement 1 supplies the effectively open loci. The values of a rational vector in $`\mathbb Q`$ and the total variation distance of two of them are in `Compactness/RationalTest` (§7.6).

### 11.12 Statement 3 and the decoder

**The offset** (`Wildness/TableBasic`, `Wildness/Reading`). Choose $`r_0\ge1`$ from the constants (`exists_readOffset`). Put $`j=\langle i,n,r_0\rangle`$ and $`e=2j`$ (`readAddress_inj`, `le_readAddress`); the reading cap $`\delta_j`$ is the sample $`q_{2j}(0)`$ (`sampleCap_two_mul_zero`).

- *$`\Phi(i,n)`$ undefined.* No record of the fixed table lies at $`e`$ (`mem_fixedTable_even_iff`), so $`D(\delta_j)=D(2\delta_j)=0`$ (`ReaderData.capExcess_readCap_eq_zero`).
- *$`\Phi(i,n)=k`$.* The reading record is the only record at $`e`$ and is fully active at $`y=0`$; $`R\ge2^{e+k+1}`$ (`two_pow_le_readerHeight`), so $`1/R\le\xi`$ and $`(k+2)C/R\le1/16`$ (`inv_readerHeight_le_and_mul_div_le`); so $`D(2^l\delta_j)\in[c\Lambda_l^2R^{-M},(1+C/R)c\Lambda_l^2R^{-M}]`$ (`ReaderData.capExcess_mem_Icc`).
- *Two caps* (`ReaderData.twoCapReading`). $`(p/b)^2`$ is within $`1/8`$ of $`k+1`$ (`abs_sq_readNum_div_sub_le`, `eight_mul_le_readScale`), so the ratio $`D(2\delta_j)/D(\delta_j)`$ is within $`1/4`$ of $`k+1`$ (`abs_div_sub_lt_of_mem_Icc`).
- *One cap* (`ReaderData.oneCapReading`). $`R^M=I^{4M}\Lambda_0^2`$ with $`I=2^{(2M-1)(e+k+1)}(2S+1)`$ (`readerHeight_pow_priceExp`), so $`\Theta=(c/D(\delta_j))^{1/(4M)}`$ lies in $`[I(1+C/R)^{-1/(4M)},I]`$ (`oneCap_bounds`, proved for a general exponent $`M`$) and within $`1/4`$ of $`I`$ (`abs_oneCapTheta_sub_lt`); then $`\mathop{\mathrm{round}}\Theta=I`$ (`round_eq_of_abs_sub_lt_half`) and $`v_2(I)=(2M-1)(e+k+1)`$ (`padicValInt_two_pow_mul_odd`), which decodes $`k`$.

Both readings hold at the same $`r_0`$ (`ReaderData.exists_reading`).

**The decoder** (`Wildness/Decoder`, `oneCapDecoder`). `oneCapDec M c` searches, at the last term of a prefix, for the least $`Y`$ with a rational certificate that $`\mathop{\mathrm{round}}\Theta=Y`$ (`OneCapCert`, `round_oneCapTheta_eq_of_oneCapCert`); it outputs $`v_2(Y)/(2M-1)-2j-1`$ (`oneCapOut`, with the bounded search `Nat.multiplicity_eq_findGreatest` of `Tools/NumberTheory/Multiplicity`), is computable (`computable₂_oneCapDec`), and halts exactly when $`x>0`$ under the promise.

### 11.13 The general reader and the dilated excess

**The general reader** (`generalReader`, `Wildness/Main`). For every representation $`E_0`$ of the tuples of the fixed table and every $`d`$ admissible for the price program of its charged representation, some rational quadratic $`f`$ on $`B_{d+15}`$ and some rational $`c`$ satisfy `IsFixedQuadraticReader (d + 15) (2^(-d-2)) 131076 f c`.

**Proof.** `exists_readerData` gives `ReaderData` for the fixed table, and `ReaderData.isFixedQuadraticReader` assembles the fields: degree, $`c>0`$, $`A_f(0)=0`$ and the suprema are fields of `ReaderData`; statement 0 is `ReaderData.baselineFlat`; statement 1 is `ReaderData.positiveLoci`; statement 2 is `ReaderData.approximation` and its converse `ReaderData.approximationConverse`; statement 3 is `ReaderData.exists_reading`; the decoder is `oneCapDecoder`.

**The dilated excess** (`dilatedExcessReading`) is the part of statements 0 and 3 at two caps, for one objective.

### 11.14 The readers, and fifty-five bits

**The readers** (`Wildness/Main`). `fixedQuadraticReader` applies the general reader to a representation from DPRM (`FourPortPrice.exists_representation`, with `rePred_mem_tableTuples_fixedTable`) and to a dimension from the central binomial bound (`Nat.exists_even_four_mul_sq_mul_le_choose`). `fixedQuadraticReaderFiftyFive` applies it to the explicit representation below and $`d=40`$.

**The explicit representation** (`Wildness/FiftyFive`, `exists_representation_fiftyFive`): a c.e. set of quadruples has a representation with $`k=864\,500`$ unknowns besides $`n_0`$ and at most $`1\,728\,936`$ pairs.

- *Coding.* A quadruple $`j=(A,B,P,T)`$ is coded by $`\langle A,\langle B,\langle P,T\rangle\rangle\rangle`$ with Cantor's pairing (`quadCode`; `quadDecode` is computable and inverts it). Jones's universal pair, in the form `Mrdp.isUniversalPair_iff_forall`, gives an integer polynomial $`\mathsf P(x,z_1,\dots,z_{58})`$ of total degree at most $`4`$ with $`j\in W`$ exactly when $`\mathsf P(\langle j\rangle,z)=0`$ for some natural $`z`$ (`exists_jones_quadCode`).
- *The system* (`fiftyFiveSystem`) has $`65`$ variables $`A,B,P,T,Y_1,Y_2,X,z_1,\dots,z_{58}`$: three pairing equations $`(a+b)(a+b+1)+2b-2c=0`$ (`cantorPairPoly`) for $`Y_1=\langle P,T\rangle`$, $`Y_2=\langle B,Y_1\rangle`$, $`X=\langle A,Y_2\rangle`$, and $`\mathsf P(X,z)=0`$; it has a natural solution with the ports $`j`$ exactly when $`j\in W`$ (`exists_fiftyFiveSystem_iff`).
- *The register compiler* (`FourPortPrice/Representation`, `Representation.ofPolySystem n δ Ps`, §11.5). For a list of integer polynomials of total degree at most $`\delta`$ in the four ports and $`n`$ further unknowns, one register $`w_\alpha`$ for every monomial $`\alpha`$ of degree $`2,\dots,\delta`$ in all $`4+n`$ variables (Mrdp's `MonomialRegister`); the register equations and the linearized equations (`linearize`) are homogenized to degree two with $`n_0`$ (`registerForm`, `systemForm`, through `MvPolynomial.homogenize` of `Tools/Algebra/MvPolynomial/Homogenize`) and reindexed into a representation (`Representation.ofForms`). Its certificates of $`j`$ are the natural solutions with the ports $`j`$ (`exists_isCertificate_ofPolySystem_iff`, with Mrdp's `forall_eq_parent_mul_iff` and `eval_linearize`); it has $`k=4+n+\#\mathrm{Reg}`$ (`ofPolySystem_k`) and at most $`1+k+\#\mathrm{Reg}`$ pairs (`pairCount_ofPolySystem_le`).
- *Counts.* With $`n=61`$ and $`\delta=4`$: $`\#\mathrm{Reg}=\binom{66}2+\binom{67}3+\binom{68}4=864\,435`$ (`sum_choose_sixtyFive`), so $`k=864\,500`$ and $`N\le1\,728\,936`$.

**The dimension** (`priceDisplays_charge_le`). The charge adds four unknowns and at most $`k+9`$ pairs (`Representation.pairCount_charge_le`); with the monotonicity of `displayCount` (`displayCount_mono`), the charged price program has at most $`L=19\,307\,246`$ displays. `admissibleDim_forty` shows that $`d=40`$ is admissible for every $`L\le21\,538\,520`$ ($`\binom{40}{20}=137\,846\,528\,820`$), so `exists_representation_admissibleDim_forty`, $`m=55`$ and $`\tau=2^{-42}`$.

**Files:** `Undecidability/CapCompiler/Defs`, `Thinning`, `Modulus`; `Undecidability/Display/Gluing`, `Undecidability/CubeLaws`; `Undecidability/GateMachine/Defs`, `Basic`, `Program`, `Layout`, `Residuals`, `Range`, `Rounding`, `Realization`, `Main`; `Undecidability/FourPortPrice/Defs`, `Basic`, `Representation`, `Program`, `Objective`, `Lower`, `UpperSteps`, `UpperStepsPrice`, `UpperStepsCore`, `Upper`, `Main`; `Undecidability/Wildness/Setting`, `Statements`, `SamplerDefs`, `Table`, `ReaderData`, `Charge`, `Records`, `Objective`, `Sampler`, `Lipschitz`, `ReaderBasic`, `TableRE`, `TableBasic`, `Loci`, `ApproxRecords`, `Approximation`, `Compute`, `ComputeSamples`, `Converse`, `Reading`, `Decoder`, `SystemRepresentation`, `FiftyFive`, `Main`; `Tools/Order/MonotoneGlue`, `Tools/Combinatorics/SumSquareCode`, `CentralBinom`, `Tools/Analysis/MvPolynomial`, `Tools/Algebra/ProductEstimates`, `Tools/Algebra/MvPolynomial/Homogenize`, `Tools/NumberTheory/Multiplicity`.
**Uses:** §4.1, §4.2, §6.6–§6.8 (the display lemma, the comparison law, the integer test and the rounding of a register), §7 (total variation, the rational test and computable compactness), Mrdp (`Dioph.of_rePred`, `Nat.cantorPair`, `MonomialRegister`, `linearize`, `Mrdp.Jones.jonesUniversalPair`), ComputableAnalysis (names, prefix machines, polygons, computable continuous functions).

## 12. Sahi's inequality for three functions

On the cube `ι → Bool` with a Bernoulli product (any finite $`\iota`$, biases in $`[0,1]`$) let $`f_1,f_2,f_3`$ be nonnegative increasing functions, $`e_i=\mathbb Ef_i`$, $`e_{ij}=\mathbb E[f_if_j]`$, $`e_{123}=\mathbb E[f_1f_2f_3]`$ and $`\Sigma=e_1e_{23}+e_2e_{13}+e_3e_{12}`$. *Sahi's functional of order three* is $`E_3=2e_{123}-\Sigma+e_1e_2e_3`$, and Sahi's inequality, $`E_3\ge0`$, is open. This section proves

```math
E_3\ \ge\ -\tfrac14\,(e_{123}-e_1e_2e_3),
```

shows that a violation has other small bounds (§12.7), and proves $`E_3\ge0`$ in many cases (§12.8). Names without a prefix are in `PosetLaws.Sahi`.

### 12.1 The statements

**Main theorem** (`Sahi/Statements`, `Sahi/Main`). For every $`t\in[\tfrac14,1]`$,

```math
\Sigma\ \le\ (2+t)\,e_{123}+(1-t)\,e_1e_2e_3 .
```

At $`t=\tfrac14`$ this is the bound above; $`t=1`$ is Harris' inequality summed over the three choices of the singled-out function; $`t=0`$ is Sahi's inequality, which is not claimed.

- `sahiIntervalFun : SahiIntervalFun`: for functions. The same for `ι : Type*` is `sahi_interval`.
- `sahiInterval : SahiInterval`: for the indicators of three up-sets, with $`\mu_i=\mu(A_i)`$, $`\mu_{ij}=\mu(A_i\cap A_j)`$, $`\mu_{123}=\mu(A_1\cap A_2\cap A_3)`$. The same for `ι : Type*` is `sahi_interval_bernProb`.
- `sahi_quarter`: $`4\Sigma\le9e_{123}+3e_1e_2e_3`$, the case $`t=\tfrac14`$; `sahi_quarter_harris_slack`: the same as a bound for $`E_3`$.

**The crossed-tail bound**, used for the absolute estimate of §12.7. For nonnegative increasing $`X,Y,Z`$ of mean one put $`a=\mathbb E[YZ]`$, $`b=\mathbb E[XZ]`$, $`c=\mathbb E[XY]`$, $`d=\mathbb E[XYZ]`$ and $`A=a+b+c`$. Then $`(A+3)(2d+1-A)\ge3-d^2A/(abc)`$ (`crossedTail_le_of_monotone`).

Points worth checking: `Sahi/Statements` imports only `BernoulliCube.Event` of BernoulliCube; `IsBias p` allows the endpoint biases $`0`$ and $`1`$, and the cube may be empty.

**The functional** (`Sahi/Functional`). `sahiThree μ f g h` is $`E_3`$ for any mass vector $`\mu`$ on a finite set (`Laws.mean`, `Laws.cov`). It is symmetric and linear in each function, $`E_3(1,g,h)=\mathop{\mathrm{Cov}}(g,h)`$ (`sahiThree_one_left`), and

```math
\begin{aligned}
E_3(f,g,h)&=\mathop{\mathrm{Cov}}(fg,h)+\mathop{\mathrm{Cov}}(fh,g)-\mathbb Ef\,\mathop{\mathrm{Cov}}(g,h),\\
E_3(f,g,h)&=\mathop{\mathrm{Cov}}\nolimits_f(g,h)+\mathop{\mathrm{Cov}}(f,gh)+\mathop{\mathrm{Cov}}(f,g)\mathop{\mathrm{Cov}}(f,h)\qquad(\mathbb Ef=1),
\end{aligned}
```

where $`\mathop{\mathrm{Cov}}\nolimits_f`$ is the covariance for the masses $`f\mu`$ (`sahiThree_eq_cov_mul`, `sahiThree_eq_tilt`).

### 12.2 The cost of one pair

For nonnegative increasing functions of independent bits the bound `neg_third_mul_cov_le_sahiThree`
(`Sahi/Payment`) is

```math
 E_3(f,g,h)\ge-\tfrac13\,\mathbb E f\,\mathop{\mathrm{Cov}}(g,h).
```

### 12.3 Mean-one functions

With the notation of §12.1, suppose $`E_3=-\varepsilon<0`$. The payment estimate
`one_sub_sahiThree_mul_mean_le` bounds each of $`(1+\varepsilon)a`$, $`(1+\varepsilon)b`$,
$`(1+\varepsilon)c`$ by $`d`$. Since $`a+b+c=2d+1+\varepsilon`$, this gives

```math
a\ge 1+\varepsilon+\frac{2d\varepsilon}{1+\varepsilon}
 \ge 1+\varepsilon+2a\varepsilon\ge 1+3\varepsilon.
```

The last step uses Harris' inequality. Rescaling yields the claim for positive means. If a mean
is zero, that nonnegative function vanishes on the support of the law.

### 12.4 Averaging the three choices

Adding the three choices of the singled-out function gives `sahi_quarter_harris_slack` and
`sahi_quarter`. Harris' inequality gives $`e_1e_2e_3\le e_{123}`$, hence `sahi_interval`
for $`1/4\le t\le1`$. With the indicators of three up-sets this is `sahi_interval_bernProb`.
The crossed-tail bound below is a separate estimate.

### 12.5 Crossed fits and the crossed-tail bound

**Tools on the isotonic projection** (`Tools/Probability/IsotonicBounds`), for $`P`$ = `isoProj p` on a full-support cube (§6.5):
- *calibration on levels* (`bernExp_isoProj_mul_comp`): $`E[Py\cdot\psi(Py)]=E[y\cdot\psi(Py)]`$ for every $`\psi:\mathbb R\to\mathbb R`$, the orthogonality of the residual to functions of the projection (`bernExp_sub_isoProj_mul_comp`, §6.5); so the projection and its data have the same integral over every level set of the projection;
- *bounds*: data above (below) antitone data $`z`$ project above (below) the mean of $`z`$ (`bernExp_le_isoProj_of_antitone`, `isoProj_le_bernExp_of_antitone`), in particular constant bounds pass to the projection (`le_isoProj_of_le`, `isoProj_le_of_le`); more sharply, if $`E[(y-M)\mathbf 1_U]\le0`$ for every up-set $`U`$ then $`Py\le M`$ (`isoProj_le_of_forall_isUpperSet`), calibrating on the up-set $`\lbrace Py>M\rbrace`$, and dually on down-sets (`le_isoProj_of_forall_isLowerSet`);
- *cuts to a down-set* $`L`$: $`P(y\mathbf 1_L)\le y`$ for increasing nonnegative $`y`$ (`isoProj_mul_indicator_le`), $`P(y\mathbf 1_L)\le M\,P(L)`$ for data in $`[0,M]`$ (`isoProj_mul_indicator_le_mul`), and $`E[P(y\mathbf 1_L)V]\le E[yV]-E[y\mathbf 1_{L^c}]\,EV`$ for increasing $`V`$ (`bernExp_isoProj_mul_indicator_mul_le`, the contraction of §6.5 with $`f=y`$, $`g=y\mathbf 1_{L^c}`$).

The bounds also serve §6 and §10: the reset step (`Undecidability/Display/ResetStep`), the projections of the integer test (`Undecidability/IntegerTest/Setup`) and the range of the isotonic calibration (`isoProj_calibration_nonneg`, `isoProj_calibration_le_one`, `Tools/Probability/IsotonicCalibration`) use them.

**Crossed fits** (`Sahi/CrossedTailFit`). For $`X,Y,Z`$ nonnegative increasing of mean one on a full-support cube and $`a,b,c,d`$ as in §12.1, the *fit* of $`Y`$ against $`Z`$ is `crossFit p Y Z` $`=Q=P(Y-YZ+a)`$. It is increasing (`monotone_crossFit`) with values in $`[0,a]`$ (`crossFit_mem_Icc`): below by comparison with the decreasing data $`a-YZ`$ of mean $`0`$; above since $`E[(Y-YZ)\mathbf 1_U]\le0`$ for every up-set $`U`$, by Harris for $`Y\mathbf 1_U`$ and $`Z`$. Against an increasing test $`T`$, $`E[TQ]\le E[TY]`$ (`bernExp_mul_crossFit_le`), and $`E[XQ]\ge c-d+a`$ (`le_bernExp_mul_crossFit`), by the contraction with $`f=Y`$, $`g=YZ-a`$. With $`R`$ the fit of $`Z`$ against $`Y`$:
- **bound (1)** (`mul_le_bernExp_mul_crossFit_mul_crossFit`): $`a(a+b+c-2d)\le E[XQR]`$, from $`(a-Q)(a-R)\ge0`$;
- **estimate (2)** (`mul_bernExp_max_sub_crossFit_le`): if $`Y`$ is a multiple of the indicator of an up-set, then with the cutoff $`q=E[YZQ']/b`$, $`Q'`$ the fit of $`X`$ against $`Z`$, $`b\,E[(q-Q)_+]\le d-b`$. The proof cuts $`Y`$ to the down-set $`L=\lbrace Q\le q\rbrace`$ and projects, $`J=P(Y\mathbf 1_L)`$; then $`0\le J\le P(L)\,Y`$, and $`E[JXZ]`$ is priced from above by the contraction and from below through the fit $`Q'`$, against the calibration of $`Q`$ on $`L`$;
- **estimate (3)** (`bernExp_mul_max_crossFit_sub_le`): $`E[XZ(Q-q)_+]\le E[XZQ]-E[YZQ']+d-b`$, from (2) and Harris for $`XZ`$ and $`(q-Q)_+`$.

**The crossed-tail bound** (`Sahi/CrossedTail`, `crossedTail_le_of_isUpperSet_indicator`), for multiples $`X,Y,Z`$ of indicators of up-sets of mean one on a full-support product. A multiple of positive mean is a positive multiple, so it is increasing and nonnegative (`monotone_and_nonneg_of_isUpperSet_indicator`), and $`1\le a,b,c`$ by Harris' inequality in product form.
- *Crossing* (`bernExp_mul_crossFit_mul_crossFit_le`): the pointwise identity $`QR=HR+IQ+\min(Q,q)\min(R,t)-HI`$ for the high tails $`H=(Q-q)_+`$, $`I=(R-t)_+`$ (`mul_eq_max_sub_mul_add`) tests $`R`$ against the increasing $`XH`$ and $`Q`$ against $`XI`$, so $`E[XQR]\le E[XZH]+E[XYI]+qt`$.
- *One tilt* (`crossedTail_tilt_le`): bound (1), the crossing, estimate (3) for $`H`$ and its mirror for $`I`$, with $`q\le d/b`$ and $`t\le d/c`$, give $`a(A-2d)\le2d-b-c+d^2/(bc)+\lambda_X`$, where the remainder $`\lambda_X`$ is a signed sum of four moments $`E[UW\cdot\mathrm{crossFit}\,V\,W]`$.
- *The cyclic sum* (`crossedTail_of_tilt_le`): summing over the three cyclic choices of the tilt, each moment of the remainders occurs once with each sign, and the three bounds add up to $`3-d^2A/(abc)\le(A+3)(2d+1-A)`$.

### 12.6 Reduction to indicator multiples

`crossedTail_le_of_monotone` (`Sahi/CrossedTailReduction`) is the crossed-tail bound for nonnegative increasing $`X,Y,Z`$ of mean one on any Bernoulli product, endpoint biases allowed. The bound is a function of the squarefree moments $`E X, E Y, E Z, E[YZ], E[XZ], E[XY], E[XYZ]`$ only, and these moments are realized by multiples of increasing indicators on a full-support product.

**Statement** (`exists_upperSet_indicator_moments`, `BernoulliCube.Extension`). Let $`f_i`$, $`i\in\kappa`$, be a finite family of nonnegative increasing functions on a Bernoulli product $`\mu_p`$ (`IsBias p`). There are a full-support product $`q`$ on the cube `ι ⊕ (Σ i, Fin (k i))`, an extension of cubes $`\pi`$ onto the old cube (`IsCubeExt q p π`, §6.5), up-sets $`S_i`$ and constants $`r_i\ge0`$ such that for every $`s\subseteq\kappa`$
```math
\mathbb E_q\Big[\prod_{i\in s} r_i\,\mathbf 1_{S_i}\Big]\ =\ \mathbb E_p\Big[\prod_{i\in s} f_i\Big].
```

**Proof.** Pin the deterministic coordinates (`exists_fullSupport_isCubeExt`). Divide each field by the sum $`r_i=\sum_x f_i(x)`$ of its values; the quotient $`h_i=f_i/r_i`$ is increasing with values in $`[0,1]`$ (it is $`0`$ when $`r_i=0`$, where $`f_i=0`$). Sample the quotients by increasing bits $`B_i`$ on separate blocks of fresh full-support coordinates (`exists_sample_family`, §10.3); by conditional independence given the old coordinates, $`\mathbb E\prod_{i\in s}B_i=\mathbb E\prod_{i\in s}h_i`$. Put $`S_i=\lbrace B_i=1\rbrace`$, an up-set (`Monotone.isUpperSet_setOf_eq_true`), so that $`r_i\mathbf 1_{S_i}=r_iB_i`$ (`indicator_setOf_eq_true_apply`), and multiply by $`\prod_{i\in s}r_i`$. `crossedTail_le_of_monotone` takes $`\kappa=\mathrm{Fin}\,3`$ and $`f=(X,Y,Z)`$ and applies `crossedTail_le_of_isUpperSet_indicator` on the new cube.

**Files:** `Sahi/Statements`, `Functional`, `Payment`, `CrossedTailFit`, `CrossedTail`, `CrossedTailReduction`, `Quarter`, `Main`; `Laws/Mean`; `Tools/Probability/IsotonicBounds`.
**Uses:** §6.5 (`contraction`), BernoulliCube (`BernoulliCube.Event`, `BernoulliCube.Covariance` with Harris' inequality `bernCov_nonneg`, `BernoulliCube.Extension`).

### 12.7 How large can a violation be

`Sahi/Payment`. Let $`X,Y,Z\ge0`$ be increasing functions of independent bits with mean one.

- *A violation has to pay* (`one_sub_sahiThree_mul_mean_le`): $`(1-E_3)\,\mathbb E[YZ]\le\mathbb E[XYZ]`$, by the fits of §12.5. By symmetry the same holds for the other two pairs.
- *The curve.* With $`\sigma=\mathbb E[YZ]+\mathbb E[XZ]+\mathbb E[XY]`$ this gives $`\mathbb E[XYZ]\ge\sigma^2/(2\sigma+3)`$. For functions with positive means and $`\sigma`$ the sum of the normalized pair moments (`pairMoments`) it reads

```math
E_3(f,g,h)\ \ge\ -\frac{\sigma-3}{2\sigma+3}\ \mathbb Ef\,\mathbb Eg\,\mathbb Eh
```

(`sq_div_le_normalized`, `neg_div_mul_le_sahiThree`).
- *An absolute bound* (`neg_mul_lt_sahiThree`): $`E_3(f,g,h)>-\tfrac{19}{100}\,\mathbb Ef\,\mathbb Eg\,\mathbb Eh`$ for positive means, from the curve's first statement and the crossed-tail bound.

### 12.8 Cases of Sahi's inequality

In each case $`f,g,h\ge0`$ are increasing, and $`E_3\ge0`$.

**From positive correlation** (`Sahi/Tilt`), for an associated law (§4.2) on a finite poset:

- $`f`$ is the indicator of an up-set on which $`g`$ is constant (`sahiThree_nonneg_of_eqOn`); so for three up-sets, one of which contains another (`sahiThree_indicator_nonneg_of_subset`);
- three up-sets with $`\nu(A\cap B)\,\nu(A\cap C)\,\nu(B\cap C)\le\nu(A\cap B\cap C)^2`$ (`sahiThree_indicator_nonneg_of_inter`);
- on a finite distributive lattice, if the law and $`f`$ satisfy the lattice condition (`sahiThree_nonneg_of_mul_le_inf_mul_sup`); for independent bits in particular if $`f`$ is the indicator of a *principal* event, that all bits of a set are on (`sahiThree_bernWeight_nonneg_of_principal`).

**For independent bits:**

- *One common bit* (`Sahi/CommonBit`). $`g`$ reads the bits in $`S`$, $`h`$ those in $`T`$, and $`S\cap T`$ has at most one element (`sahiThree_nonneg_of_subsingleton_inter`). If $`j`$ is this bit and $`p`$ its bias, then $`E_3\ge p(1-p)^2\,\mathbb ED_jf\,\mathbb ED_jg\,\mathbb ED_jh`$, where $`D_j`$ is the difference that the bit makes (`mul_influence_le_sahiThree`).
- *A clause* (`Sahi/Clause`). $`f`$ says that at least one bit of a set is on (`sahiThree_clause_nonneg`), or $`f`$ is a constant $`c\ge0`$ plus nonnegative multiples of such indicators (`sahiThree_sum_clause_nonneg`). The proof is an identity for $`E_3`$ with four terms that Harris' inequality makes nonnegative.
- *One function on the union of two events* (`Sahi/Covered`). $`g=1_B`$, $`h=1_C`$ and $`f=0`$ outside $`B\cup C`$ (`sahiThree_nonneg_of_eq_zero`). For all increasing events the points of $`A`$ outside $`B\cup C`$ have a price (`neg_mul_le_sahiThree_indicator`):

```math
E_3(A,B,C)\ \ge\ -\Pr\big(A\setminus(B\cup C)\big)\,\big(\Pr(B\cap C)-\Pr(B)\Pr(C)\big).
```

- *One of the eight patterns does not occur* (`Sahi/Patterns`, `sahiThree_indicator_nonneg_of_pattern`). If one of the eight patterns "which of the three events occur" has probability zero, then $`E_3(A_0,A_1,A_2)\ge0`$. Each pattern leads to one of the cases above; the main one is $`A\subseteq B\cup C`$.
- *Three colors* (`Sahi/ThreeColors`). Under a law in $`U(M_3)`$ the inequality holds for any three up-sets of $`M_3`$ (`sahiThree_indicator_nonneg_of_mem_closure`), by the classification of §2.2. So it holds for three increasing events if it is at least as likely that all three occur as that at most one occurs (`sahiThree_indicator_nonneg_of_bernProb_le`).

### 12.9 Portrait of a counterexample

`Sahi/Portrait`. If three increasing events $`A,B,C`$ of independent bits satisfy $`E_3(A,B,C)<0`$, then, for the events in any order:

- no event contains another (`not_subset_of_sahiThree_neg`), none is principal (`ne_principal_of_sahiThree_neg`), and at least two bits are read both by $`A`$ and by $`B`$ (`nontrivial_inter_of_sahiThree_neg`);
- given $`A`$, the events $`B`$ and $`C`$ are negatively correlated (`cond_lt_of_sahiThree_neg`);
- $`\Pr(A\cap B\cap C)^2<\Pr(A\cap B)\Pr(A\cap C)\Pr(B\cap C)`$ (`sq_lt_of_sahiThree_neg`), and it is less likely that all three occur than that at most one occurs (`inter_lt_of_sahiThree_neg`);
- the normalized covariances satisfy strict triangle inequalities (`triangle_of_sahiThree_neg`).

## 13. Sahi's functionals of every order

Names are in `PosetLaws.Sahi`; the modules are in the folder `Sahi/Orders`.

### 13.1 The functionals

For functions $`f_1,\dots,f_n`$ let $`f_B=\prod_{j\in B}f_j`$. *Sahi's functional of order $`n`$* is a sum over the partitions $`\pi`$ of $`\lbrace1,\dots,n\rbrace`$ into nonempty blocks (`sahi`):

```math
E_n(f_1,\dots,f_n)=\sum_\pi(-1)^{\lvert\pi\rvert-1}\prod_{B\in\pi}(\lvert B\rvert-1)!\ \mathbb E f_B .
```

It depends only on the numbers $`m(B)=\mathbb Ef_B`$, so it is defined for any set function $`m`$ (`sahiSum m S`). It is the mean for $`n=1`$, the covariance for $`n=2`$ and $`E_3`$ of §12 for $`n=3`$ (`sahi_fin_one`, `sahi_fin_two`, `sahi_fin_three`). It is linear in each function (`sahiMultilinear`), and it is the sum over all permutations of the indices, with the sign $`(-1)^{c-1}`$ for $`c`$ cycles, of the product of the $`m(C)`$ over the cycles (`Orders/Permutations`, `sahi_eq_sum_perm`).

*Insertion* (`Orders/Insertion`): $`E_{n+1}(f_1,\dots,f_n,1)=(n-1)E_n(f_1,\dots,f_n)`$ (`sahi_snoc_one`). For a chain of events $`A_1\subseteq\dots\subseteq A_n`$ with the probabilities $`a_i`$ the functional is $`a_1(1-a_2)(2-a_3)\cdots(n-1-a_n)`$ (`sahiSum_measureReal_of_monotone`).

### 13.2 Products of chains, and polynomials

**Theorem** (Lieb and Sahi; `sahiSum_measureReal_nonneg_of_nested`, `Orders/ChainProducts`). Let $`X_e`$ be independent random elements, and let $`A_j`$ be the event that $`X_e\in C_{j,e}`$ for all $`e`$. If for every $`e`$ the sets $`C_{1,e},\dots,C_{n,e}`$ are nested, then $`E_n(A_1,\dots,A_n)\ge0`$.

*Proof.* The probabilities of the intersections are products of minima, so the theorem is about numbers (`sahiSum_prod_inf_nonneg`). The factors are removed one after the other: raising a number other than the smallest one to $`1`$ does not increase the functional (`sahiSum_raise_le`), and at the end the smallest number is a factor (`le_sahiSum_inf_mul`).

**Theorem** (Sahi; `sahi_bernWeight_nonneg_of_coeff_nonneg`, `Orders/PositivePolynomials`). $`E_n(f_1,\dots,f_n)\ge0`$ if the $`f_j`$ are polynomials with nonnegative coefficients in independent bits. By linearity it is enough to take products of bits, and for these the first theorem applies.

### 13.3 Random closed families

A family of finite sets is *closed* if the union of two disjoint members is a member. For a family $`\mathcal C`$ let `signedCount` be the number of permutations with all cycles supported on members, where $`c`$ cycles count with the sign $`(-1)^{c-1}`$.

**Theorem** (`Orders/ClosedFamilies`).

- For a closed family the signed count is nonnegative (`signedCount_nonneg`). The proof adds a largest set that is not a member to the family.
- Let $`K_S`$ be events that depend only on the independent random elements with indices in $`S`$. Sahi's functional of the numbers $`\Pr(K_S)`$ is the mean of the signed count of the random family $`\lbrace S: K_S\text{ occurs}\rbrace`$ (`sahiSum_measureReal_eq_integral_signedCount`).
- So $`E_n(A_1,\dots,A_n)\ge0`$ if $`\Pr(\bigcap_{j\in S}A_j)=\Pr(K_S)`$ for all nonempty $`S`$, with such events and $`K_S\cap K_T\subseteq K_{S\cup T}`$ for disjoint $`S,T`$ (`sahiSum_nonneg_of_closed`).

### 13.4 A scale between Harris and Sahi

For $`0\le q\le1`$ let (`sahiPower` in `Orders/Functional`, with its theorems in `Orders/Scale`)

```math
E_n^{(q)}(f_1,\dots,f_n)=\sum_\pi(-1)^{\lvert\pi\rvert-1}\prod_{1\le i<\lvert\pi\rvert}(1-iq)\prod_{B\in\pi}\ \prod_{1\le i<\lvert B\rvert}(i-q)\ \mathbb Ef_B .
```

For $`q=0`$ this is $`E_n`$ (`sahiPower_zero`). For two functions it is $`(1-q)`$ times the covariance, and for three functions $`(1-q)^2E_3+q(1-q)(\mathbb E[f_1f_2f_3]-\mathbb Ef_1\mathbb Ef_2\mathbb Ef_3)`$ (`sahiPower_fin_two`, `sahiPower_fin_three`).

- *From one half on* (`sahiPower_nonneg`). For $`\tfrac12\le q\le1`$, $`E_n^{(q)}\ge0`$ for nonnegative increasing functions under every associated law. Since $`E_n^{(q)}(1,\dots,1)=0`$ for $`n\ge2`$, the functional is a combination of the differences $`\mathbb E[f_1\cdots f_n]-\prod_B\mathbb Ef_B`$ (`sahiPowerSum_eq_sum_sub`), and for these $`q`$ all coefficients are nonnegative.
- *One half is best possible for associated laws.* Under the permutation law of §3.15 there are three increasing events with $`E_3^{(q)}=-(1-q)(1-2q)/24`$ (`sahiPower_permutationLaw`), and for every $`n\ge3`$ and $`q<\tfrac12`$ there are $`n`$ increasing events with $`E_n^{(q)}<0`$ (`exists_sahiPower_permutationLaw_neg`).
- *Below one half for independent bits* (`sahiPower_bernWeight_nonneg_of_le`, `Orders/BelowHalf`). For $`n\ge3`$ and $`\frac{8(n-2)}{16(n-2)+3}\le q\le1`$, $`E_n^{(q)}\ge0`$ for nonnegative increasing functions of independent bits. The input is Harris' inequality and the main theorem of §12; the partitions into two blocks pay for all others (`IsBitLike.sub_prod_le_sum`, `Orders/ManyBlocks`).
- *A smaller exponent says more* (`Orders/SmallerExponent`). If $`E_n^{(q_0)}\ge0`$ for all nonnegative increasing functions of some independent bits, then the same holds for every $`q\in[0,1]`$ with $`q\ge q_0`$ (`sahiPower_bernWeight_nonneg_of_forall`). The functional for $`q`$ is a combination of products of functionals for $`q_0`$ with nonnegative coefficients (`sahiPowerSum_eq_sum_transferWeight`, `transferWeight_nonneg`).

**Four functions.** For nonnegative increasing functions of independent bits the range extends
to $`1/3\le q\le1`$ (`sahiPower_four_nonneg`, `sahiPower_four_indicator_nonneg` for events).
The estimate at $`1/3`$ comes from applying §12.2 with two functions grouped as a product and
summing over the six pairs. Association and the third-order inequalities alone do not suffice
for unscaled order four (`exists_associated_sahiThree_nonneg_sahi_neg`). On the star with masses
$`(3;1,1,1,1;2)/9`$, the four upper sets each omitting one color and the bottom have
$`E_4=-85/6561`$ (`sahi_starFourLaw_upperOf_compl`).

**Enlarging up-sets.** Suppose the functional is nonnegative on up-sets for every nonempty
proper subfamily of the index set. Enlarging all the up-sets without changing their common
intersection can only decrease the functional (`sahi_indicator_anti`). For one enlargement,
`sahiSum_sub_sahiSum` separates out the changed blocks. The term for the full block vanishes
and each remaining contribution has the required sign. For triples of up-sets under an
associated law, the lower-order inequalities hold by association (`sahiThree_indicator_anti`).

### 13.5 One power series

Attach a variable $`t_j`$ to every function and put $`G=\sum_jt_jf_j`$ and $`Z_q=1-\big(\mathbb E(1-G)^q\big)^{1/q}`$, for $`q=0`$ $`Z_0=1-\exp\mathbb E\log(1-G)`$ (`sahiSeries`, `Orders/PowerMeans`).

- The coefficient of $`t_1\cdots t_n`$ in $`Z_q`$ is $`E_n^{(q)}(f_1,\dots,f_n)`$ (`coeff_sahiSeries_sum_single`), and every other coefficient is such a functional with repeated functions, divided by factorials (`coeff_sahiSeries`). For $`\tfrac12\le q\le1`$ all coefficients are nonnegative under an associated law (`coeff_sahiSeries_nonneg`).
- *Removing a bit* (`Orders/RemoveBit`). Taking the geometric mean of $`1-G`$ over the two values of a bit (`removeBit`) has an explicit series (`coeff_removeBit`), and it keeps the property that all coefficients are polynomials in the bits with nonnegative coefficients (`isPositivePolynomial_coeff_removeBit`). This is Sahi's induction.
- *No list of linear hypotheses* (`Orders/NoLinearHypothesis`, `exists_coeff_eq_of_convex_of_removeAt`). Suppose that for every $`k`$ a convex set $`W_k`$ of such functions on the cube of $`k`$ bits contains $`t_11_{A_1}+t_21_{A_2}+t_31_{A_3}`$ for all up-sets, and that removing a fair bit leads from $`W_{k+1}`$ to $`W_k`$. Then $`W_0`$ contains a series in which the coefficient of $`t_1t_2t_3`$ is $`-1/512`$. So an induction over the bits for Sahi's inequality cannot use a list of linear inequalities between the coefficients at the points of the cube.

**Files:** `Sahi/Orders/Functional`, `Permutations`, `Insertion`, `ChainProducts`, `PositivePolynomials`, `ClosedFamilies`, `Enlargement`, `FourFunctions`, `FourColors`, `Scale`, `ManyBlocks`, `BelowHalf`, `SmallerExponent`, `PowerMeans`, `RemoveBit`, `NoLinearHypothesis`; `Tools/Combinatorics/PartitionSum`, `OrderedPartitionSum`, `PartitionComposition`; `Tools/Algebra/PolarCoeff`, `BinomialPower`.
