# Reading Guide: BernoulliCube

Let $`X_i`$, $`i\in\iota`$, be independent bits with $`\mathbb P(X_i=1)=p_i`$. BernoulliCube
studies functions and events on the Boolean cube with this finite product of Bernoulli measures.
When are increasing events independent? How much less likely is it that they have disjoint
witnesses? How do the bits one must inspect control a function's variance and its response to a
change of bias? Section 21 passes from finite cubes to infinite products.

**Notation.** A word $`x\in\{0,1\}^\iota`$ is a function into `Bool`. It has open bits ($`1`$, `true`) and closed bits ($`0`$, `false`).
Write $`x^{i\to b}`$ for the word with bit $`i`$ set to $`b`$ (`Function.update`) and $`\mathbf1_A`$ for
an indicator. Increasing means monotone in the coordinatewise order; increasing events are upper
sets. Unless restricted, $`p`$ is a real vector: the finite sums still make sense outside the
probability range. Names are relative to `BernoulliCube` unless otherwise indicated.

## Where to start

| Section | Subject | Main theorems |
|---|---|---|
| [§1](#1-the-bernoulli-product) | Product weights and expectation | `sum_bernWeight`, `bernWeight_mul_bernWeight` |
| [§2](#2-events) | Events, prescribed bits and conditional means | `bernProb_forall_mem_eq`, `bernCondExp_mul_sq_le` |
| [§3](#3-covariance-and-harris-inequality) | Harris' inequality and Newman's comparison | `bernCov_nonneg`, `IncrementLE.abs_bernCov_le` |
| [§4](#4-independent-blocks) | Independent readings of disjoint blocks | `bernExp_prod_sigma`, `bernExp_comp_eq_sum_of_dependsOn` |
| [§5](#5-extensions-of-cubes-and-sampling) | Monotone sampling and the lattice condition | `exists_sample_family`, `exists_monotone_bernProb_eq_of_lattice` |
| [§6](#6-independence-fresh-coordinates-and-stopping-sets) | Fresh bits after an exploration | `bernExp_fresh`, `bernExp_stoppingSet` |
| [§7](#7-influences-and-russos-formula) | Russo's formula, rates and rare bits | `hasDerivAt_bernExp`, `bernExp_eq_sum_rareCoeff_mul_prod`, `LevelSetData.bernExp_eq` |
| [§8](#8-disjoint-occurrence) | Disjoint certificates | `IsUpperSet.mem_boxAll_iff`, `boxAll_option_eq_box` |
| [§9](#9-the-product-measure) | Finite sums as integrals | `bernExp_eq_integral`, `bernProb_eq_measureReal` |
| [§10](#10-poissonized-occupancy) | Poissonized occupancy | `hasSum_poissonOccupancy` |
| [§11](#11-walsh-characters) | Walsh characters and Bessel's inequality | `sum_sq_walshCoeff_le` |
| [§12](#12-push-forward-of-mass-vectors) | Push-forward of mass vectors | `sum_pushMass_mul`, `bernProb_eq_pushMass` |
| [§13](#13-generating-functions-of-events) | Generating functions and odds | `bernProb_eq_mul_openWeight` |
| [§14](#14-reimers-inequality) | Reimer's inequality and the BK bound | `ncard_box_le_ncard_inter_xor`, `bernProb_box_le_mul`, `infinitePi_boxAll_le_prod` |
| [§15](#15-the-loomiswhitney-inequality-for-disjoint-occurrence) | Loomis–Whitney bounds and the sharp constant | `openWeight_boxAll_pow_le_prod`, `pow_mul_openWeight_boxPow_succ_pow_le` |
| [§16](#16-what-fails-for-general-increasing-events) | Failures of log-concavity and root monotonicity | `exists_bernProb_const_boxPow_two_sq_lt`, `exists_mul_bernProb_const_boxPow_pow_lt` |
| [§17](#17-variance-conditioning-and-the-covariance-formula) | Variance, concentration and threshold transfer | `bernCov_self_le_sum_coordDeriv_sq`, `sum_influence_mul_div_le_bernCov`, `HasLevelMajorants.bernCov_self_le` |
| [§18](#18-decision-trees-zero-covariance-pinned-coordinates-and-changes-of-the-biases) | Decision trees, equality in Harris and pinning | `IsDecisionTree.bernExp_mul_le`, `bernCov_eq_zero_iff_of_monotone` |
| [§19](#19-paths-of-biases-and-readings-of-disjoint-coordinates) | Paths to deterministic laws and coupling | `exists_joinedIn_ite`, `sum_abs_bernProb_sub_le` |
| [§20](#20-probe-rules-coupled-levels-and-sequential-trials) | Adaptive probes, changes of law and trials | `ProbeRule.hasDerivAt_bernExp_eq_score`, `ProbeRule.bernExp_half_sub_le`, `sum_bernExp_trials_le` |
| [§21](#21-countably-many-independent-bits) | Infinite products, Harris and local modification | `tendsto_bernProb_certifying`, `mul_le_bernMeasure_inter`, `prod_min_mul_bernMeasure_le` |
| [§22](#22-general-tools) | Entropy, fair steps and limits | `mul_entropy_le_sum_entropy`, `integral_exp_mul_sum_le_of_condExp_eq_zero`, `tendsto_div_iInf_of_subadditive` |

**How to read.** Start with §§1–2 for the finite sums. For correlation, read §3 and then §18
for the equality case, or §17 for quantitative bounds. For disjoint occurrence, take §8 to §14;
§13 supplies the weights for §§15–16. For exploration, read §§6–7 before §§17–20. The examples
and tools in §§9–12 and §22 can be read separately. Section 21 uses the measure of §9 and the
certificates of §8; its Harris proof returns to §3.

**Trust base.** Read `BernoulliCube.Basic` for `bernWeight`, `bernExp`, `IsBias` and `FullSupport`,
then `BernoulliCube.Event` for `bernProb`. These definitions specify the finite law independently
of the inequalities. To inspect the axioms of a result, use `#print axioms` on its full name,
for example `BernoulliCube.bernCov_nonneg`. BernoulliCube is a foundational library verified
together with PosetLaws and Percolation in independent-bits-lean.

## 1. The Bernoulli product

Module `BernoulliCube.Basic`.

### 1.1 From a word to its weight

The weight of a word and the expectation of a function are

```math
\mu_p(x) = \prod_{i} \bigl( p_i \text{ if } x_i = 1,\ 1 - p_i \text{ if } x_i = 0 \bigr), \qquad
\mathbb{E}_p f = \sum_x \mu_p(x) f(x)
```

(`bernWeight`, `bernExp`). Two hypotheses on the biases occur: $`p_i \in [0,1]`$ for all $`i`$
(`IsBias`) and $`p_i \in (0,1)`$ for all $`i`$ (`FullSupport`).

**Theorem (`sum_bernWeight`).** For any finite index set and every real vector $`p`$,

```math
\sum_x\mu_p(x)=\prod_i\bigl((1-p_i)+p_i\bigr)=1.
```

Normalization does not require positivity. The same coordinatewise factorization gives
modularity (`bernWeight_mul_bernWeight`):

```math
\mu_p(x)\mu_p(y)=\mu_p(x\wedge y)\mu_p(x\vee y).
```

This is the equality case of the lattice condition in §5. At $`p\equiv0`$ the entire mass is on
the zero word (`bernWeight_zero`); at $`p\equiv1/2`$ each word weighs $`2^{-\lvert\iota\rvert}`$
(`bernWeight_half`).

### 1.2 Expectations and changes of coordinates

Expectation is linear (`bernExp_add`, `bernExp_const_mul`, `bernExp_finset_sum`) and, for
biases in $`[0,1]`$, monotone (`bernExp_mono`), with the Cauchy–Schwarz inequality
$`\mathbb{E}_p[fg]^2 \le \mathbb{E}_p[f^2]\,\mathbb{E}_p[g^2]`$ (`bernExp_mul_sq_le`). The second
moment of a sum of pairwise orthogonal functions is the sum of their second moments
(`bernExp_sum_sq_of_orthogonal`). For $`p \equiv 1`$ the expectation of $`f`$ is its value at the word
of ones (`bernExp_one`).

*Null functions.* Let $`f \ge 0`$ and $`\mathbb{E}_p f = 0`$. Under full support $`f = 0`$
(`eq_zero_of_bernExp_eq_zero`). For biases in $`[0,1]`$ every function that vanishes wherever $`f`$
vanishes has mean zero (`bernExp_eq_zero_of_bernExp_eq_zero`).

*Laws.* Let $`X`$ be a function on the cube with values in a finite set. For all real functions $`c`$
on the cube and $`g`$ on the values,
$`\sum_k \mathbb{E}_p[c\, \mathbf{1}[X = k]]\, g(k) = \mathbb{E}_p[c \cdot g(X)]`$
(`sum_bernExp_ite_mul`). For $`c \equiv 1`$ this is the mean of $`g`$ under the law of $`X`$.

*Reindexing.* An expectation over $`\iota \sqcup \kappa`$ integrates in two steps (`bernExp_sumElim`),
and two expectations over independent words may be taken in either order (`bernExp_comm`). On
$`\{0,1\}^{n+1}`$ the first bit can be taken out (`bernExp_fin_succ`). A function of the coordinates
in the range of an embedding $`e : \alpha \hookrightarrow \iota`$ has the expectation of the product
with biases $`p \circ e`$ (`bernExp_comp_embedding`).

*Symmetry and monotonicity.* The reflection $`x \mapsto \neg x`$ exchanges the biases $`p`$ and
$`1 - p`$ (`bernExp_one_sub_comp_not`); so for $`p \equiv 1/2`$ the expectation is invariant under it.
A function is increasing as soon as changing one coordinate from $`0`$ to $`1`$ never lowers it
(`monotone_of_le_update`).

The real indicator of a Boolean is `bitInd`, and `onesPoint` is the word that is $`1`$ exactly on the
finite set $`O`$ of coordinates.

## 2. Events

Modules `BernoulliCube.Event`, `BernoulliCube.OpenBits` and `BernoulliCube.ConditionalMean`; the
indicators of upper and lower sets are in `BernoulliCube.Tools.Order.Indicator`.

### 2.1 Event calculus

The probability of an event is $`\mathbb{P}_p(A) = \mathbb{E}_p \mathbf{1}_A`$ (`bernProb`). It is
finitely additive:

```math
\begin{aligned}
\mathbb P_p(A\cup B)&=\mathbb P_p(A)+\mathbb P_p(B) &&(A\cap B=\emptyset),\\
\mathbb P_p(A\cap B)+\mathbb P_p(A\setminus B)&=\mathbb P_p(A),\\
\mathbb P_p(A^c)&=1-\mathbb P_p(A).
\end{aligned}
```

(`bernProb_union_disjoint`, `bernProb_inter_add_bernProb_diff`, `bernProb_compl`), with
$`\mathbb{P}_p(\emptyset) = 0`$ and $`\mathbb{P}_p(\{0,1\}^\iota) = 1`$ (`bernProb_empty`, `bernProb_univ`).
For biases in $`[0,1]`$ it lies in $`[0,1]`$ and is monotone in the event (`bernProb_nonneg`,
`bernProb_le_one`, `bernProb_mono`). In this case
$`\mathbb{P}_p(\bigcup_a A_a) \le \sum_a \mathbb{P}_p(A_a)`$ for finite families (`bernProb_iUnion_le`),
and $`\mathbb{P}_p(f \ge a) \le \mathbb{E}_p f / a`$ for $`f \ge 0`$ and $`a > 0`$ (Markov's inequality,
`bernProb_le_bernExp_div`). The expectation of the function that is $`1`$ where a predicate holds and $`0`$
elsewhere is the probability of the predicate (`bernExp_ite_one`).

If $`X`$ is a function on the cube with values in a finite set, then $`\sum_k \mathbb{P}_p(X = k) = 1`$
and $`\sum_k \mathbb{P}_p(A \cap \{X = k\}) = \mathbb{P}_p(A)`$ (`sum_bernProb_eq_one`,
`sum_bernProb_inter_eq`).

### 2.2 Prescribing bits and varying the biases

**Theorem (`bernProb_forall_mem_eq`).** Fix a set $`J\subseteq\iota`$ and a word $`v`$. For every real
vector $`p`$ the mass of the cylinder specified by $`v`$ on $`J`$ is

```math
\mathbb{P}_p(x_i = v_i \text{ for all } i \in J)
= \prod_{i \in J} \bigl( p_i \text{ if } v_i = 1,\ 1 - p_i \text{ if } v_i = 0 \bigr)
```

Only the prescribed bits contribute. Special cases: all coordinates in $`J`$ are $`1`$, or all are $`0`$
(`bernProb_forall_mem`, `bernProb_forall_mem_false`); one coordinate is $`1`$, or $`0`$
(`bernProb_eq_true`, `bernProb_eq_false`); those in $`J`$ are $`1`$ and those in a disjoint set are
$`0`$ (`bernProb_forall_true_and_forall_false`); exactly the coordinate $`j`$ of $`J`$ is $`1`$, with
probability $`p_j \prod_{i \in J \setminus \{j\}} (1 - p_i)`$ (`bernProb_eq_true_and_forall_ne`).

**Changing the coordinates and the biases.** Probabilities do not change when the coordinates are
relabelled along a bijection $`e`$: $`\mathbb{P}_p(x \circ e \in A) = \mathbb{P}_{p \circ e}(A)`$
(`bernProb_comp_equiv`), and the same holds for an embedding $`e`$ (`bernProb_comp_embedding`).
Expectations and probabilities are continuous functions of the biases (`continuous_bernExp`,
`continuous_bernProb`), and the biases in $`[0,1]`$ form a compact set (`isCompact_setOf_isBias`), in
which the biases in $`(0,1)`$ are dense: a closed condition on the biases that holds for all biases in
$`(0,1)`$ holds for all biases in $`[0,1]`$ (`IsBias.mem_of_isClosed`). On a disjoint union of index
sets, a block of coordinates with biases $`1`$ may be fixed to the word of ones (`bernProb_sumElim_one`,
`bernProb_one_sumElim`), and a probability is the mean of the conditional probabilities given one block
(`bernProb_sumElim`). Coordinates of bias $`0`$ may be dropped: if every coordinate outside the range of
an embedding $`k : \kappa \hookrightarrow \iota`$ has the bias $`0`$, and $`f(x) = g(x \circ k)`$ for
the words $`x`$ that vanish outside this range, then $`f`$ and $`g`$ have the same expectation
(`bernExp_of_forall_eq_zero`).

### 2.3 Bounds for unions, intersections and open sets of bits

**Inequalities.** Inclusion–exclusion holds for two events,
$`\mathbb{P}_p(A \cup B) + \mathbb{P}_p(A \cap B) = \mathbb{P}_p(A) + \mathbb{P}_p(B)`$
(`bernProb_union_add_inter`), and for biases in $`[0,1]`$ Bonferroni's inequality
$`\mathbb{P}_p(Y) - \mathbb{P}_p(X^c) \le \mathbb{P}_p(X \cap Y)`$ holds (`sub_le_bernProb_inter`). If,
for such biases, each step of a chain of events $`K_0, K_1, \dots, K_n`$ fails with probability at most
$`c`$, that is, $`\mathbb{P}_p(K_k \setminus K_{k+1}) \le c`$ for $`k < n`$, then
$`\mathbb{P}_p(K_0 \setminus K_n) \le nc`$ (`bernProb_sdiff_le_of_forall_lt`).

The indicator of an upper set is increasing and that of a lower set is decreasing
(`IsUpperSet.monotone_indicator_one`, `IsLowerSet.antitone_indicator_one`; `Monotone.ite_one_zero` for
the function that is $`1`$ where a monotone predicate holds and $`0`$ elsewhere). For probability biases, if a multiple
$`r \mathbf{1}_S`$ has positive mean, then $`r > 0`$ (`pos_of_bernExp_indicator_const_pos`). The
indicator of an event reads the same coordinates as the event (`dependsOn_indicator_one_iff`).

**Words with many ones** (module `BernoulliCube.OpenBits`). The word is at least $`z`$ with probability
$`\mathbb{P}_p(x \ge z) = \prod_{i \,:\, z_i = 1} p_i`$ (`bernProb_Ici`), and these probabilities are
modular in $`z`$ (`bernProb_Ici_mul_bernProb_Ici`). So for biases in $`[0,1]`$ and two words with a
common one at the bit $`i`$

```math
\mathbb{P}_p(x \ge z)\, \mathbb{P}_p(x \ge z') \le p_i\, \mathbb{P}_p(x \ge z \vee z')
```

(`bernProb_Ici_mul_bernProb_Ici_le`). If all bits have bias $`p\in[0,1]`$, then all bits of one of $`N`$
given sets with $`c`$ elements are $`1`$ with probability at most $`N p^c`$
(`bernProb_exists_forall_le`); in particular at least $`m`$ of $`n`$ bits are $`1`$ with probability at
most $`\binom{n}{m} p^m`$ (`bernProb_le_card_le`). If they have the bias $`1 - e^{-1/T}`$ with $`T>0`$, then a set of
$`y`$ bits is $`0`$ with probability at least $`e^{-1}`$ for $`y \le T`$, and at most $`T / (e y)`$ for
every $`y \ge 1`$ (`exp_neg_one_le_bernProb_forall_false`, `bernProb_forall_false_mul_card_le`).

### 2.4 Conditioning on a weight

In `BernoulliCube.ConditionalMean`, take $`p_i\in[0,1]`$ and a weight $`w\ge0`$. Put
$`\mathbb{E}_p[\varphi \mid w] = \mathbb{E}_p[w \varphi] / \mathbb{E}_p w`$ (`bernCondExp`); for the
indicator of an event this is the expectation conditional on the event. It is linear and monotone in
$`\varphi`$ (`bernCondExp_add`, `bernCondExp_const_mul`, `bernCondExp_mono`), has the value $`c`$ on the
constant $`c`$ if $`\mathbb{E}_p w > 0`$ (`bernCondExp_const`), and satisfies the triangle inequality
(`abs_bernCondExp_le`). At zero total weight the quotient is zero by Lean's convention.

**Theorem (`bernCondExp_mul_sq_le`).** For these biases and weight, and arbitrary real functions
$`\varphi,\psi`$, conditional Cauchy–Schwarz takes the form

```math
\mathbb E_p[\varphi\psi\mid w]^2
\le \mathbb E_p[\varphi^2\mid w]\,\mathbb E_p[\psi^2\mid w].
```

## 3. Covariance and Harris' inequality

Modules `BernoulliCube.Covariance`, `BernoulliCube.Increments`, and `BernoulliCube.LipschitzOver`.

### 3.1 Positive correlation

The covariance is
$`\mathop{\mathrm{Cov}}\nolimits_p(f, g) = \mathbb{E}_p[fg] - \mathbb{E}_p f \cdot \mathbb{E}_p g`$ (`bernCov`). It
is symmetric and bilinear and ignores added constants (`bernCov_comm`, `bernCov_add_left`,
`bernCov_const_mul_left`, `bernCov_add_const_left` and their versions on the right). For two events,
$`\mathop{\mathrm{Cov}}\nolimits_p(\mathbf{1}_A, \mathbf{1}_B) = \mathbb{P}_p(A \cap B) - \mathbb{P}_p(A)\, \mathbb{P}_p(B)`$
(`bernCov_indicator_one`).

**Theorem (`bernCov_nonneg`).** Harris' inequality holds for any two increasing real functions
$`f,g`$ and all biases $`p_i\in[0,1]`$:

```math
\mathop{\mathrm{Cov}}\nolimits_p(f, g) \ge 0
```

Mathlib's FKG inequality `fkg` applies by modularity (§1). The same sign holds for two decreasing
functions, and the sign is reversed for one increasing and one decreasing function
(`bernCov_nonneg_of_antitone`, `bernCov_nonpos`). In product form,
$`\mathbb{E}_p f \cdot \mathbb{E}_p g \le \mathbb{E}_p[fg]`$ (`bernExp_mul_bernExp_le_bernExp_mul`), and
for increasing events $`\mathbb{P}_p(A)\,\mathbb{P}_p(B) \le \mathbb{P}_p(A \cap B)`$
(`bernProb_mul_le_bernProb_inter`). Harris' inequality for laws that are not products is in §5.

*From events to functions.* An increasing function $`f \ge 0`$ with the positive values
$`t_1 < \dots < t_r`$, and $`t_0 = 0`$, is the sum of its layers
$`f = \sum_{j < r} (t_{j+1} - t_j)\, \mathbf{1}[f \ge t_{j+1}]`$, multiples of the indicators of
increasing events (`eq_sum_layers`, `exists_eq_sum_layers`, module `BernoulliCube.Tools.Order.Layers`).
So an inequality between expressions that are linear in $`f`$ needs to be proved for increasing events
only.

### 3.2 Comparing covariances

Fix $`p_i\in[0,1]`$ and increasing $`V`$. If $`C-A`$ is increasing, Harris applied to that
difference gives $`\mathop{\mathrm{Cov}}\nolimits_p(A,V)\le\mathop{\mathrm{Cov}}\nolimits_p(C,V)`$
(`bernCov_le_bernCov_of_monotone_sub`). For increasing $`X,Y`$, take $`C=X+Y`$. The difference
$`C-\max(X,Y)=\min(X,Y)`$ is increasing. If $`X,Y`$ take values in $`[0,1]`$, so is
$`C-XY=1-(1-X)(1-Y)`$. Thus

```math
\mathop{\mathrm{Cov}}\nolimits_p(A,V)\le
\mathop{\mathrm{Cov}}\nolimits_p(X,V)+\mathop{\mathrm{Cov}}\nolimits_p(Y,V)
```

for $`A=\max(X,Y)`$ (`bernCov_max_le`) and, under the range restriction, for $`A=XY`$ (`bernCov_mul_le`).

**Companions.** For increasing $`X'`$ and $`Y`$ and any $`X`$

```math
\mathop{\mathrm{Cov}}\nolimits_p(X, Y) \le \mathbb{E}_p\bigl[(X + X' - 1)\, Y\bigr]
- (\mathbb{E}_p X + \mathbb{E}_p X' - 1)\, \mathbb{E}_p Y
```

(`bernCov_le_bernExp_companion`). In particular, if $`X`$ is increasing too,
$`\mathbb{E}_p X + \mathbb{E}_p X' = 1`$ and $`\mathbb{E}_p[(X + X' - 1) Y] = 0`$, then
$`\mathbb{E}_p[XY] = \mathbb{E}_p X\, \mathbb{E}_p Y`$ (`bernExp_mul_eq_of_companion`): two conditions
that are linear in the masses imply a product formula.

### 3.3 Newman's inequality and products

**Theorem (`IncrementLE.abs_bernCov_le`).** Suppose $`p_i\in[0,1]`$. Let $`a,b`$ control the increments
of real functions $`f,g`$ on the cube:
$`\lvert f(y) - f(x) \rvert \le a(y) - a(x)`$ and $`\lvert g(y) - g(x) \rvert \le b(y) - b(x)`$ for all
$`x \le y`$ (`IncrementLE`); then $`a`$ and $`b`$ are increasing, and

```math
\bigl\lvert \mathop{\mathrm{Cov}}\nolimits_p(f, g) \bigr\rvert \le \mathop{\mathrm{Cov}}\nolimits_p(a, b)
```

The bounds add under sums, products of functions with values in
$`[-1, 1]`$ (`IncrementLE.mul`, `IncrementLE.finset_prod`), and under Lipschitz functions of several
variables with the Lipschitz constants as weights (`IncrementLE.comp`). So
$`\mathop{\mathrm{Cov}}\nolimits_p(\prod_i f_i, V) \le \sum_i \mathop{\mathrm{Cov}}\nolimits_p(f_i, V)`$
for increasing $`V`$ and increasing $`f_i`$ with values in $`[0, 1]`$ (`bernCov_finset_prod_le`).

*Two patterns.* For increasing maps $`G : \{0,1\}^\iota \to \{0,1\}^J`$ and
$`T : \{0,1\}^\iota \to \{0,1\}^I`$ and fixed patterns $`y`$ and $`c`$,

```math
\bigl\lvert \mathop{\mathrm{Cov}}\nolimits_p(\mathbf{1}[G = y], \mathbf{1}[T = c]) \bigr\rvert \le \sum_{j \in J} \sum_{i \in I} \mathop{\mathrm{Cov}}\nolimits_p(G_j, T_i)
```

(`abs_bernCov_ite_eq_le`), since the increments of $`\mathbf{1}[\,\cdot = y]`$ are bounded by those of
the sum of the bits (`incrementLE_ite_eq`).

*Many factors.* If increasing functions $`Y_1, \dots, Y_m`$ with values in $`[0, 1]`$ have pairwise
covariances at most $`\kappa`$, then $`\mathbb{E}_p \prod_i Y_i - \prod_i \mathbb{E}_p Y_i`$ lies
between $`0`$ and $`\tfrac{m(m-1)}{2} \kappa`$ (`bernExp_prod_sub_prod_bernExp_mem`). In general,
functions $`f_i`$ with $`\lvert f_i\rvert\le1`$ whose bounds have pairwise covariances at most $`\kappa`$ and whose means are
$`q_i`$ up to $`\kappa`$ satisfy
$`\lvert \mathbb{E}_p \prod_{i \in S} f_i - \prod_{i \in S} q_i \rvert \le \lvert S \rvert^2 \kappa`$
for $`\lvert q_i \rvert \le 1`$ (`abs_bernExp_finset_prod_sub_le`).

**Lipschitz functions over a convex set.** For a set $`\mathcal C`$ of functions, `LipschitzOver`
says that $`f`$ has values in $`[-1, 1]`$ and increments at most $`M`$ times those of one member of
$`\mathcal C`$. For a convex set $`\mathcal C`$ the constants add under products
(`LipschitzOver.mul`, `LipschitzOver.finset_prod`) and combine with the Lipschitz constants under
functions of several variables (`LipschitzOver.comp`); differences of two increasing members with
values in $`[0, 1]`$ have the constant $`2`$ (`LipschitzOver.sub_of_mem`).

### 3.4 Total covariance

**Total covariance.** On a cube indexed by $`\iota \sqcup \kappa`$ the covariance is the mean of the
conditional covariances given the coordinates in $`\iota`$ plus the covariance of the conditional means
(`bernCov_sumElim`). The variance of a weighted sum $`\sum_i a_i f_i`$ is
$`\sum_{i, j} a_i a_j \mathop{\mathrm{Cov}}\nolimits_p(f_i, f_j)`$ (`bernCov_sum_mul_self`). Variances are treated in
§17.

## 4. Independent blocks

Modules `BernoulliCube.Product` and `BernoulliCube.ProductBlocks`.

### 4.1 Factorization on blocks

**Theorem (`bernExp_prod_sigma`).** Partition the coordinates into finitely many blocks
$`\bigsqcup_i\beta_i`$. For real biases $`q`$ and any real function $`g_i`$ on each block,

```math
\mathbb{E}_q \prod_i g_i(w|_{\beta_i}) = \prod_i \mathbb{E}_{q|_{\beta_i}} g_i
```

For single coordinates this is `bernExp_prod_apply`. Under full support a nonnegative
function that is positive at some word has positive expectation (`bernExp_pos`).

Two identities for sums of product weights, over any commutative semiring, regroup along the fibres
of a coordinatewise map (`sum_fiber_prod`, `sum_pi_prod_fiber`). The first is

```math
\sum_{X \,:\, G_i(X_i) = Y_i \ \forall i} \ \prod_i a_i(X_i)
= \prod_i \ \sum_{b \,:\, G_i(b) = Y_i} a_i(b).
```

### 4.2 The joint law of disjoint readings

**Theorem (`bernExp_comp_eq_sum_of_dependsOn`).** Let $`X_k`$, $`k\in\kappa`$, be finitely many
functions with values in a finite set, each determined by a set of bits disjoint from all the
others. For every real vector $`p`$ and every real function $`\Phi`$ of the readings,

```math
\mathbb E_p[\Phi(X)]=\sum_c\Bigl(\prod_k\mathbb P_p(X_k=c_k)\Bigr)\Phi(c).
```

For intersections the corresponding formula is `bernProb_iInter_of_dependsOn`.

So two families of such readings with the same laws of the single readings have the same joint law,
also on two different cubes (`bernExp_comp_eq_of_dependsOn`).

*Bits as readings.* If the values are bits, then $`X`$ is again a Bernoulli configuration, with the
biases $`q_k = \mathbb{P}_p(X_k = 1)`$: $`\mathbb{E}_p F(X) = \mathbb{E}_q F`$
(`bernExp_comp_of_dependsOn`; `bernExp_comp_blocks` for the blocks $`\{i\} \times \beta`$ of
$`\iota \times \beta`$).

*One more bit.* The bit `none` of the index set `Option` can be taken out (`bernExp_option`). If a
function depends on a further bit of bias $`q`$, its mean is the mixture of the two means
(`bernExp_ite_inr`). If $`J(x)`$ is a set of indices that depends on the first word $`x`$, then a
second family of independent bits of bias $`q`$ is $`0`$ on $`J(x)`$ with probability
$`\mathbb{E}_p (1 - q)^{\lvert J(x) \rvert}`$ (`bernProb_forall_inr`).

*Unions.* The union $`x \vee y`$ of independent words with the biases $`p`$ and $`q`$ has the biases
$`1 - (1 - p_i)(1 - q_i)`$ (`bernExp_sup`). Hence for biases in $`[0,1]`$ a decreasing event $`D`$
satisfies $`\mathbb{P}(x \vee y \in D) \le \mathbb{P}_p(D)\, \mathbb{P}_q(D)`$ (`bernProb_sup_le`).

## 5. Extensions of cubes and sampling

Modules `BernoulliCube.ChainLaw`, `BernoulliCube.Extension` and `BernoulliCube.LatticeLaw`, with
`BernoulliCube.Tools.Order.FourFunctions`.

### 5.1 Sampling a chain with independent bits

**Laws on a chain.** Let $`I(x)`$ be the number of ones before the first zero of a word $`x`$ of $`l`$
bits (`initialRun`). It is an increasing function with values in $`0 < 1 < \dots < l`$, and
$`\mathbb{P}_q(I \ge j) = q_1 \cdots q_j`$ (`bernProb_le_initialRun`). So every law on a chain with
$`l + 1`$ points is the law of an increasing function of $`l`$ independent bits
(`exists_bernProb_initialRun_eq`).

**Theorem (`exists_threshold_events`).** Given a finite $`S\subset(0,1)`$, one can choose
$`\lvert S\rvert`$ independent bits with biases strictly between zero and one and a family of
increasing events $`B_\theta`$, indexed by real $`\theta`$, such that

```math
\theta\le\theta'\implies B_\theta\subseteq B_{\theta'},\qquad
\mathbb P(B_\theta)=\theta\quad(\theta\in S).
```

The event is empty for $`\theta\le0`$ and certain for $`\theta\ge1`$. At the prescribed thresholds
these events play the role of $`\{T<\theta\}`$ for a single uniform random variable $`T`$.

### 5.2 Enlarging the cube without changing the law

An *extension* of the cube $`(\{0,1\}^\iota, p)`$ is a cube $`(\{0,1\}^\kappa, q)`$ with an increasing map
$`\pi : \{0,1\}^\kappa \to \{0,1\}^\iota`$ such that $`\mathbb{E}_q[\varphi \circ \pi] = \mathbb{E}_p \varphi`$ for every $`\varphi`$ (`IsCubeExt`). Extensions compose and preserve covariances
(`IsCubeExt.comp`, `IsCubeExt.bernCov_eq`).

*Pinning.* For biases in $`[0,1]`$ there is an extension on the same index set whose biases all lie
in $`(0,1)`$ (`exists_fullSupport_isCubeExt`): a deterministic coordinate receives a fair bit, and
$`\pi`$ pins its value (`pin`, §18).

*Sampling.* An increasing function $`h`$ with values in $`[0,1]`$ is the conditional success
probability of an increasing bit $`B(x, z)`$, where $`z`$ is a word of finitely many fresh coordinates
with biases in $`(0,1)`$ (`exists_sample`): $`B(x, z) = 1`$ if $`z`$ lies in the nested event
$`B_{h(x)}`$. On the extended cube, $`\mathbb{E}[\varphi(x) B(x, z)] = \mathbb{E}_p[\varphi h]`$ for
every $`\varphi`$ (`exists_sampleExt`).

**Theorem (`exists_sample_family`).** Let $`h_1,\dots,h_m`$ be increasing functions into $`[0,1]`$.
One can adjoin finitely many independent bits of biases strictly between zero and one and find
increasing bits $`B_i`$ on the enlarged cube such that, simultaneously for every $`S\subseteq\{1,\dots,m\}`$,

```math
\mathbb E_{p\sqcup q}\prod_{i\in S}B_i=\mathbb E_p\prod_{i\in S}h_i.
```

Here $`q`$ denotes the fresh biases. The identity holds for real $`p`$; for probability biases the
left side is the probability of simultaneous success. Each function gets its own fresh block.

*Multiples of indicators.* For nonnegative increasing $`f_1, \dots, f_m`$ and biases in $`[0,1]`$
there are an extension with biases $`q`$ in $`(0,1)`$, increasing events $`S_i`$ and constants
$`r_i \ge 0`$ with
$`\mathbb{E}_q \prod_{i \in s} r_i \mathbf{1}_{S_i} = \mathbb{E}_p \prod_{i \in s} f_i`$ for every
set $`s`$ of indices (`exists_upperSet_indicator_moments`).

### 5.3 From the lattice condition to a monotone map

**Theorem (`exists_monotone_bernProb_eq_of_lattice`).** Let $`\mu`$ be a probability mass function
on $`\{0,1\}^\iota`$ with $`\mu(x)\mu(y)\le\mu(x\wedge y)\mu(x\vee y)`$ for every $`x,y`$. There are
an increasing map $`F:\{0,1\}^N\to\{0,1\}^\iota`$ and independent input bits of biases $`q`$ with

```math
N\le 2^{\lvert\iota\rvert}-1,\qquad 0<q_i<1,\qquad
\mathbb P_q(F=x)=\mu(x)\quad\text{for every }x.
```

Full support is required of the inputs, not of the law to be sampled.

*Proof.* Sample the coordinates one after the other. The marginal law of the first coordinates satisfies
the lattice condition again, by the four functions theorem. So the conditional probability that the next
coordinate is $`1`$ increases with the past, and the next coordinate is decided by a nested family of
events of fresh bits, one bit for each value of this probability in $`(0,1)`$. $`\square`$

So the inequality of Fortuin, Kasteleyn and Ginibre for $`\mu`$ is Harris' inequality for independent
bits, seen through an increasing map. Directly, and for every finite distributive lattice, it is
`sum_mul_sum_le_of_lattice`; Holley's comparison of two weights is `sum_mul_le_sum_mul_of_lattice`. Both
follow from Mathlib's four functions theorem and hold without the condition that the functions are
nonnegative. The case of a lattice with two points is an inequality for eight numbers
(`add_mul_add_le_add_mul_add`).

## 6. Independence, fresh coordinates and stopping sets

Module `BernoulliCube.Fresh`.

### 6.1 Fixed sets of coordinates

A function $`f`$ *reads only* the set $`s`$ of coordinates when $`f(x) = f(y)`$ for all $`x, y`$ that agree on
$`s`$; this is Mathlib's predicate `DependsOn`. The word that is $`a`$ on $`s`$ and $`b`$ outside $`s`$ is
`glue`, and an expectation integrates first over $`b`$ and then over $`a`$ (`bernExp_block`).

*Independence.* If $`f`$ reads only $`s`$, $`g`$ reads only $`t`$ and $`s \cap t = \emptyset`$, then
$`\mathbb{E}_p[fg] = \mathbb{E}_p f \cdot \mathbb{E}_p g`$ (`bernExp_mul_of_dependsOn`).

*Locality in the biases.* If $`f`$ reads only $`s`$ and $`p = q`$ on $`s`$, then
$`\mathbb{E}_p f = \mathbb{E}_q f`$ (`bernExp_congr_bias`).

### 6.2 What stays fresh after an exploration?

**Theorem (`bernExp_fresh`).** Let $`W`$ be a function on the cube with values in any set. Assign a set
of coordinates $`R(w)`$ to each possible value $`w`$. Suppose that $`\mathbf{1}[W = w] f_w`$ reads only $`R(w)`$ and that
$`g_w`$ reads only the complement of $`R(w)`$. Then

```math
\mathbb{E}_p\bigl[ f_{W(x)}(x)\, g_{W(x)}(x) \bigr]
= \mathbb{E}_p\bigl[ f_{W(x)}(x)\, \mathbb{E}_p[g_w]\big|_{w = W(x)} \bigr]
```

For probability biases this is the strong Markov property of an exploration: $`W`$ is what the exploration
finds, and $`R(w)`$ is the set of coordinates it has read when it finds $`w`$.

**Conditioning.** For a set $`J`$ of coordinates let $`\mathbb{E}_p[f \mid J](x)`$ be the expectation of
$`f`$ at the word that is $`x`$ on $`J`$ and a fresh sample outside $`J`$ (`condOn`). It reads only
$`J`$ (`dependsOn_condOn`), and $`\mathbb{E}_p \mathbb{E}_p[f \mid J] = \mathbb{E}_p f`$
(`bernExp_condOn`).

### 6.3 Stopping and resampling

A random set $`S(x)\subseteq\iota`$ is a *stopping set* if $`S(y)=S(x)`$ whenever $`y`$ agrees with
$`x`$ on $`S(x)`$ (`IsStoppingSet`). Thus the revealed bits determine which bits were revealed.

**Theorem (`bernExp_stoppingSet`).** For every stopping set $`S`$, real bias vector $`p`$ and family
of real functions $`F_J`$ indexed by subsets $`J\subseteq\iota`$,

```math
\mathbb{E}_p\bigl[ F_{S(x)}(x) \bigr]
= \mathbb{E}_p\bigl[ \mathbb{E}_p[F_J \mid J](x)\big|_{J = S(x)} \bigr]
```

**Resampling.** For probability biases let $`\eta`$ be an independent word and $`x'`$ the
word that is $`\eta`$ on $`S(x)`$ and $`x`$ elsewhere. If $`F(x)`$ reads only the coordinates in $`S(x)`$, then
$`\mathbb{E}[F(x)\, g(x')] = \mathbb{E}_p F \cdot \mathbb{E}_p g`$ for every $`g`$: the resampled word is
independent of $`F`$ and has the law of $`x`$ (`bernExp_mul_piecewise_stoppingSet`).

## 7. Influences and Russo's formula

Modules `BernoulliCube.Influence`, `BernoulliCube.Rates`, `BernoulliCube.RareBits`,
`BernoulliCube.CoordinateAffine`, `BernoulliCube.LevelSet.Basic` and `BernoulliCube.LevelSet.Main`.

### 7.1 The slope in one coordinate

The discrete derivative of $`f`$ at $`i`$ is $`D_i f(x) = f(x^{i \to 1}) - f(x^{i \to 0})`$
(`coordDeriv`), and the *influence* of $`i`$ is $`I_i(f) = \mathbb{E}_p D_i f`$ (`influence`). It is
nonnegative for increasing $`f`$ and biases in $`[0,1]`$ (`influence_nonneg`) and linear in $`f`$
(`influence_const_mul`, `influence_finset_sum`). If $`f`$ and $`g`$ read disjoint sets of coordinates
and $`f`$ reads $`i`$, then $`I_i(fg) = I_i(f)\, \mathbb{E}_p g`$ (`influence_mul_of_dependsOn`).

*Splitting.*
$`\mathbb{E}_p f = p_i\, \mathbb{E}_p f(x^{i \to 1}) + (1 - p_i)\, \mathbb{E}_p f(x^{i \to 0})`$
(`bernExp_split`; `bernProb_split` for events). On a cube with one coordinate the expectation is the
mean of the two values (`bernExp_unique`).

*Affine dependence.* With the bias of $`i`$ replaced by $`t`$, the expectation is
$`\mathbb{E}_p f(x^{i \to 0}) + t\, I_i(f) = \mathbb{E}_p f + (t - p_i)\, I_i(f)`$
(`bernExp_update_bias_eq`, `bernExp_update_bias_eq_add`). The probability of an event that does not see
the coordinate $`i`$ does not depend on its bias (`bernProb_update_bias_of_iff`).

### 7.2 Differentiation along a path

**Theorem (`hasDerivAt_bernExp`).** Let $`f`$ be any fixed real function on the finite cube. If every
component of a real bias path $`s\mapsto p(s)`$ has derivative $`p_i'`$ at $`t`$, then Russo's formula is

```math
\frac{d}{ds} \mathbb{E}_{p(s)} f \Big|_{s = t} = \sum_i p_i'\, I_i(f),
```

where the influences are taken at $`p(t)`$. For one varying bias see `hasDerivAt_bernExp_update`.
The formula differentiates a polynomial, so it applies at deterministic biases as well. For a
nonmonotone function the influence is signed; it need not count changes in either direction.

**Pivotal coordinates.** The coordinate $`i`$ is *pivotal* for $`A`$ at $`x`$ when exactly one of
$`x^{i \to 1}`$ and $`x^{i \to 0}`$ lies in $`A`$ (`IsPivotal`). For an increasing event,
$`I_i(\mathbf{1}_A) = \mathbb{P}_p(i \text{ is pivotal for } A)`$ (`influence_indicator_eq_bernProb`),
and $`(1 - p_i)\, I_i(\mathbf{1}_A)`$ is the probability that $`A`$ fails at $`x`$ and holds at $`x^{i \to 1}`$
(`one_sub_mul_influence_indicator`).

**Covariance along one coordinate.** With $`f^b(x) = f(x^{i \to b})`$ and $`g^b(x) = g(x^{i \to b})`$,

```math
\mathop{\mathrm{Cov}}\nolimits_p(f, g) = p_i \mathop{\mathrm{Cov}}\nolimits_p(f^1, g^1)
+ (1 - p_i) \mathop{\mathrm{Cov}}\nolimits_p(f^0, g^0) + p_i (1 - p_i)\, I_i(f)\, I_i(g)
```

(`bernCov_split`).

### 7.3 Opening rates

Let the coordinate $`i`$ be $`1`$ with probability $`p_i = 1 - e^{-r_i}`$ (`rateBias`). This is
the state at time $`1`$ of a coordinate that opens at rate $`r_i\ge0`$ and never closes. Nonnegative
rates give biases in $`[0,1]`$ (`isBias_rateBias`), and every vector of biases below $`1`$ is given by
the rates $`r_i = -\ln(1 - p_i)`$ (`rateBias_neg_log`).

**Theorem (`hasDerivAt_bernExp_rateBias`).** Fix any real function $`f`$. If $`r_i(s)`$ has derivative $`r_i'`$ at $`t`$
for every $`i`$, then

```math
\frac{d}{ds} \mathbb{E}_{p(r(s))} f \Big|_{s = t} = \mathbb{E}_{p(r(t))} \Bigl[ \sum_i r_i' \bigl( f(x^{i \to 1}) - f(x) \bigr) \Bigr]
```

The function in the bracket does not depend on the rates $`r_i(t)`$,
so for paths with constant derivatives $`r_i'`$ the formula can be iterated and gives derivatives of
all orders. All coordinates in $`J`$ are $`0`$ with probability $`e^{-\sum_{i \in J} r_i}`$
(`bernProb_rateBias_forall_mem_false`).

### 7.4 Which sets contribute when bits are rare?

**Theorem (`bernExp_eq_sum_rareCoeff_mul_prod`).** For every real function $`f`$ and real vector
$`p`$, the expectation is a polynomial of degree at most one in each bias:

```math
\mathbb{E}_p f = \sum_{A \subseteq \iota} c_f(A) \prod_{i \in A} p_i, \qquad
c_f(A) = \sum_{O \subseteq A} (-1)^{\lvert A \setminus O \rvert} f(\mathbf{1}_O)
```

Here $`c_f(A)`$ is `rareCoeff` and $`\mathbf1_O`$ is the word open exactly on $`O`$. Along a ray
$`p_i=tq_i`$ each set of size $`d`$ contributes a term of order $`t^d`$. Terms of the same degree
can cancel; the following tests apply before summation.

If $`\lvert f \rvert \le M`$, then $`\lvert c_f(A) \rvert \le 2^{\lvert A \rvert} M`$
(`abs_rareCoeff_le`).

$`c_f(A) = 0`$ if some $`i \in A`$ is superfluous, that is, $`f`$ does not change
when $`i`$ is added to any set of ones inside $`A`$ (`rareCoeff_eq_zero_of_superfluous`).

If $`f`$ vanishes at all proper subsets of $`A`$, then $`c_f(A) = f(\mathbf{1}_A)`$
(`rareCoeff_eq_of_forall_ssubset`).

### 7.5 When two means cannot both increase

Let $`Z`$ be increasing and $`W`$ decreasing, and let $`p \in (0,1)^\iota`$
be a bias vector at which no change of the biases improves both means: there is no $`q \in [0,1]^\iota`$
with $`\mathbb{E}_q Z > \mathbb{E}_p Z`$ and $`\mathbb{E}_q W > \mathbb{E}_p W`$.

*The two gradients are parallel.* $`I_i(Z)\, I_j(W) = I_j(Z)\, I_i(W)`$ for all $`i, j`$
(`influence_mul_influence_eq`). Suppose moreover that every coordinate influences $`Z`$ or $`W`$ and
that each of the two functions is influenced by some coordinate. Then there is $`r > 0`$ with
$`I_i(Z) > 0`$ and $`I_i(W) = -r\, I_i(Z)`$ for all $`i`$ (`exists_levelSetData`; these are the
hypotheses `LevelSetData` of what follows). So the gradient of $`\mathbb{E}[V]`$, $`V = rZ + W`$,
vanishes at $`p`$. For a set $`S`$ of coordinates let $`c_S`$ be the coefficient of
$`\prod_{i \in S} \Delta_i`$ in $`\mathbb{E}_{p + \Delta} V`$, a function of $`\Delta`$ that is affine
in each coordinate.

**Theorem (`LevelSetData.bernExp_eq`).** Under the level-set hypotheses above, suppose
$`c_{\{i,j\}}\le0`$ on the edges of a connected graph on the coordinates. Then

```math
\mathbb E_q[rZ+W]=\mathbb E_p[rZ+W]\qquad(q\in\mathbb R^\iota).
```

The hypothesis tests only pairs along the graph. The conclusion also controls all higher orders.

*Proof.* On the level set $`\{q \in (0,1)^\iota : \mathbb{E}_q Z = \mathbb{E}_p Z\}`$ the expectation
$`\mathbb{E}_q V`$ is largest at $`p`$ (`LevelSetData.bernExp_le_of_eq`). One moves along curves in this
level set: $`\mathbb{E}[Z]`$ is affine in one coordinate with a positive slope, so one solves for this
coordinate, and no implicit function theorem is needed (`LevelSetData.exists_levelCurve`). This gives
$`c_{\{i,j\}} \ge 0`$ for all $`i \ne j`$ (`LevelSetData.le_bernExp_add_single_add_single`), and
$`c_{\{i,k\}} \le 0`$ if $`c_{\{i,j\}} = c_{\{j,k\}} = 0`$
(`LevelSetData.bernExp_add_single_add_single_le`). By the connected graph all coefficients of order two
vanish (`LevelSetData.bernExp_add_single_add_single_eq`). A coefficient of order at least three vanishes
if those of all nonempty proper subsets do (`LevelSetData.eq_zero_of_three_le_card`): then the increment
of $`\mathbb{E}[V]`$ along $`S`$ is a multiple of $`\prod_{i \in S} \Delta_i`$
(`eq_mul_prod_of_forall_eq_zero`), and moving along the level set gives both signs. $`\square`$

Percolation uses this argument for networks with three terminals (§7 of its reading guide).

## 8. Disjoint occurrence

Module `BernoulliCube.DisjointOccurrence`.

### 8.1 Finite certificates on a product

Here the space is any product $`\prod_{i \in \kappa} \alpha_i`$, and $`\kappa`$ may be infinite. A finite
set $`K`$ of coordinates *certifies* the event $`A`$ at $`x`$ when every $`y`$ that agrees with $`x`$ on $`K`$ lies
in $`A`$ (`Certifies`).

$`A \mathbin{\square} B`$ is the set of points at which disjoint finite sets certify $`A`$ and $`B`$
(`box`). It is contained in $`A \cap B`$, symmetric, and monotone in both events (`box_subset_inter`,
`box_comm`, `box_mono`).

For a family $`(A_j)`$, `boxAll` asks for pairwise disjoint certificates, and `box` is the case of two
events (`box_eq_boxAll`). The $`k`$-fold power $`A^{\square k}`$ is `boxPow`: it is the whole space
for $`k = 0`$, equals $`A`$ for $`k = 1`$ when $`\kappa`$ is finite, and decreases in $`k`$ (`boxPow_zero`,
`boxPow_one`, `boxPow_antitone`).

If pairwise disjoint sets $`K_j`$ certify the events $`A_j`$ of a finite family at $`x`$, then
$`\bigcup_j K_j`$ certifies their disjoint occurrence at $`x`$ (`certifies_boxAll`). So a disjoint
occurrence of $`A_1, \dots, A_m`$ is a disjoint occurrence of $`A_m`$ and of the event that
$`A_1, \dots, A_{m-1}`$ occur disjointly (`boxAll_option_subset`). For increasing events on the
Boolean cube the two are equal (`boxAll_option_eq_box`), so brackets do not matter for them.

Disjoint occurrence does not depend on the labels of the events or of the coordinates
(`boxAll_comp_equiv`, `boxAll_preimage_comp_equiv`), and it passes to preimages under coordinatewise
maps (`preimage_piMap_box_subset`).

### 8.2 Why closed bits can be discarded

For an increasing Boolean event $`A`$, $`K`$ certifies $`A`$ at $`x`$ exactly when the least word
that agrees with $`x`$ on $`K`$ lies in $`A`$ (`IsUpperSet.certifies_iff`). It has zeros off $`K`$.

**Theorem (`IsUpperSet.mem_boxAll_iff`).** Let $`(A_j)`$ be any family of increasing events on a
Boolean cube, possibly with infinitely many coordinates. Then

```math
x\in\mathop{\square}\nolimits_j A_j
\quad\Longleftrightarrow\quad
\begin{gathered}
\text{there are pairwise disjoint finite }K_j\subseteq\{i:x_i=1\}\\
\text{with }\mathbf1_{K_j}\in A_j\text{ for every }j.
\end{gathered}
```

Opening more bits preserves every such witness. Thus disjoint occurrence preserves increasing
events (`isUpperSet_boxAll`, `isUpperSet_box`, `isUpperSet_boxPow`).

## 9. The product measure

Module `BernoulliCube.Measure`.

**Theorem (`bernExp_eq_integral`).** Let $`p_i\in[0,1]`$ (in Lean, `unitInterval`). Write
$`\mathrm{Ber}(p_i)`$ for Mathlib's measure on `Bool` with mass $`p_i`$ at `true`. For every real
function $`f`$ and event $`A`$ on the finite cube, the integral and event formulas are

```math
\mathbb{E}_p f = \int f \, d \bigotimes_{i} \mathrm{Ber}(p_i), \qquad
\mathbb{P}_p(A) = \Bigl( \bigotimes_{i} \mathrm{Ber}(p_i) \Bigr)(A)
```

The second identity is `bernProb_eq_measureReal`. Both include point masses. Section 21 uses
the same one-bit measures, but there a sum over individual configurations no longer suffices.

## 10. Poissonized occupancy

Module `BernoulliCube.PoissonOccupancy`.

Let $`E`$ be a finite set of cells with real parameters $`\mu_a`$, and $`\Lambda = \sum_a \mu_a`$. For a
placement $`\pi`$ of $`n`$ balls let $`\mathrm{occ}(\pi) \in \{0,1\}^E`$ mark the cells that receive a ball
(`occupied`).

**Theorem (`hasSum_poissonOccupancy`).** For any real parameters, the following series converges
for every real function $`G`$ on $`\{0,1\}^E`$, with $`[n]=\{1,\dots,n\}`$:

```math
\sum_{n \ge 0} \frac{e^{-\Lambda}}{n!} \sum_{\pi : [n] \to E} \Bigl( \prod_{k} \mu_{\pi(k)} \Bigr)
G(\mathrm{occ}(\pi))
= \mathbb{E}_{p(\mu)} G, \qquad p(\mu)_a = 1 - e^{-\mu_a}
```

The biases are `rateBias` from §7. If all intensities vanish, only the empty placement contributes.
For $`\mu_a \ge 0`$ with $`\Lambda > 0`$ the left side is the expectation of $`G`$ after
$`N \sim \mathrm{Poisson}(\Lambda)`$ balls fall independently, each into $`a`$ with probability
$`\mu_a / \Lambda`$. The identity then says that the cells are occupied independently, $`a`$ with
probability $`1 - e^{-\mu_a}`$.

## 11. Walsh characters

Module `BernoulliCube.WalshBessel`.

On $`\{0,1\}^n`$ the Walsh character of a set $`S`$ of coordinates is
$`\chi_S(\omega) = \prod_{i \in S} (2 \omega_i - 1)`$ (`walsh`). The characters are orthogonal:
$`\sum_\omega \chi_S(\omega) \chi_T(\omega)`$ is $`2^n`$ for $`S = T`$ and $`0`$ otherwise
(`sum_walsh_mul_walsh`).

**Theorem (`sum_sq_walshCoeff_le`).** For a finite family of distinct sets $`S_a`$ and any
$`g : \{0,1\}^n \to \mathbb{R}`$, with $`\mathbb{E}`$ the uniform average,

```math
\sum_a \mathbb{E}[g \chi_{S_a}]^2 \le \mathbb{E}[g^2]
```

Bessel's inequality here is a case of the inequality for any orthogonal family of functions with
equal square sums on a finite set (`sum_sq_sum_mul_le_of_orthogonal`, module
`BernoulliCube.Tools.Analysis.Bessel`).

## 12. Push-forward of mass vectors

Module `BernoulliCube.Tools.Probability.PushForward`.

A mass vector on a finite type $`\alpha`$ is any function $`\mu : \alpha \to \mathbb{R}`$. Its push-forward
along $`g : \alpha \to \beta`$ gives each point the total mass of its fibre (`pushMass`):

```math
(g_* \mu)(b) = \sum_{a \,:\, g(a) = b} \mu(a).
```

If $`\mu`$ is the law of $`X`$, then $`g_* \mu`$ is the law of $`g(X)`$. In particular the law of a
function $`X`$ of the cube is the push-forward of the weights, $`\mathbb{P}_p(X = k) = (X_* \mu_p)(k)`$
(`bernProb_eq_pushMass`).

**Theorem (`sum_pushMass_mul`).** For any real mass vector on finite $`\alpha`$, map
$`g:\alpha\to\beta`$ with finite $`\beta`$, and $`\varphi : \beta \to \mathbb{R}`$,

```math
\sum_b (g_* \mu)(b)\, \varphi(b) = \sum_a \mu(a)\, \varphi(g(a))
```

Thus the total mass is kept (`sum_pushMass`), and the mass of a set is the mass of
its preimage (`sum_mem_pushMass`). The push-forward is additive (`pushMass_add`) and functorial,
$`\mathrm{id}_* \mu = \mu`$ and $`g_* h_* \mu = (g \circ h)_* \mu`$ (`pushMass_id`,
`pushMass_pushMass`), and continuous in $`\mu`$ (`continuous_pushMass`). Along a bijection $`e`$ it is
$`\mu \circ e^{-1}`$ (`pushMass_equiv`).

## 13. Generating functions of events

Module `BernoulliCube.OpenWeight`.

For weights $`\lambda \in \mathbb{R}^\iota`$ the *generating function* of an event $`A`$ is

```math
Z_\lambda(A) = \sum_{x \in A} \ \prod_{i \,:\, x_i = 1} \lambda_i
```

(`openWeight`). It is also a sum over the sets of open coordinates, that is the coordinates with
$`x_i = 1`$ (`openWeight_eq_sum_finset`). For $`\lambda \ge 0`$ it is nonnegative and monotone in the event,
and $`Z_\lambda(\{0,1\}^\iota) \ge 1`$ (`openWeight_nonneg`, `openWeight_mono`, `one_le_openWeight_univ`).

**Theorem (`bernProb_eq_mul_openWeight`).** For any event $`A`$, if no bias equals $`1`$ and $`\lambda_i = p_i / (1 - p_i)`$, then

```math
\mathbb{P}_p(A) = \prod_i (1 - p_i) \cdot Z_\lambda(A)
```

The factor is the mass of the empty open set. The condition excludes bias $`1`$ because the
odds would be undefined. Section 15 first uses the formula away from that face and then extends
probability inequalities to it by continuity.

A word is the set $`X`$ of its open coordinates (`openSetEquiv`, with the inverse `onesPoint`). Its
weight is the product of $`p_i`$ over $`X`$ and of $`1 - p_i`$ over the complement
(`bernWeight_eq_prod_filter`), and also the alternating sum
$`\sum_{V \supseteq X} (-1)^{\lvert V \setminus X \rvert} \prod_{i \in V} p_i`$
(`bernWeight_eq_sum_superset`).

## 14. Reimer's inequality

Modules `BernoulliCube.ReimerInjections`, `BernoulliCube.Reimer`, `BernoulliCube.CountableProduct` and
`BernoulliCube.Faces`, and, for the linear algebra,
`BernoulliCube.Tools.LinearAlgebra.LinearIndependent` and
`BernoulliCube.Tools.LinearAlgebra.RankMethod`.

### 14.1 The probability bound

**Theorem (`bernProb_box_le_mul`).** For any events $`A,B`$ on a finite Boolean cube with
independent bits of biases $`p_i\in[0,1]`$,

```math
\mathbb P_p(A\mathbin{\square} B)\le\mathbb P_p(A)\,\mathbb P_p(B).
```

For increasing events this is the van den Berg–Kesten (BK) inequality. Reimer's theorem needs
no monotonicity. The distinction from Harris (§3) is the requirement of disjoint certificates
(§8): for increasing events the product lies between the probabilities of disjoint occurrence
and ordinary intersection. If the events read disjoint fixed blocks, both inequalities are
equalities by §6. The proof starts with a comparison of cardinalities.

### 14.2 Counting words by injections

**The cube.** For $`z \in \{0,1\}^\iota`$ let $`B \oplus z = \{x \oplus z : x \in B\}`$, with coordinatewise
addition modulo $`2`$.

**Theorem (`ncard_box_le_ncard_inter_xor`).** For arbitrary $`A, B \subseteq \{0,1\}^\iota`$ and every $`z`$,

```math
\lvert A \mathbin{\square} B \rvert \le \lvert A \cap (B \oplus z) \rvert
```

For $`z = (1, \dots, 1)`$ the right side is the number of the points
of $`P = \{x : x \in A,\ \neg x \in B\}`$, where $`\neg x`$ is the point opposite to $`x`$. In this case
there are even injective maps that respect the certificates.

**Theorem (`exists_injective_of_certifies`).** For every point $`\omega`$ of a set $`S`$
let $`K_\omega`$ be a set of coordinates that certifies $`A`$ at $`\omega`$, while its complement
certifies $`B`$ at $`\omega`$. Then there are injective maps $`\alpha, \beta : S \to P`$ such that
for every $`\omega\in S`$,

```math
\alpha(\omega)_i=\omega_i\quad(i\in K_\omega),\qquad
\beta(\omega)_i\ne\omega_i\quad(i\notin K_\omega).
```

*Proof.* Let $`G(x, y) = 2^{\lvert \{i : x_i = y_i\} \rvert}`$ (`agreeKernel`).

1. *The kernel is positive definite*, since $`\sum_x \varphi(x)^2 \le \sum_x \varphi(x) (G\varphi)(x)`$
   for every function $`\varphi`$ (`sum_sq_le_sum_mul_agreeKernel`, `posDef_agreeKernel`). Indeed
   $`G(x, y)`$ is the number of the sets $`J`$ of coordinates on which $`x`$ and $`y`$ agree; so the
   right side is a sum over $`J`$ of sums of squares, and $`J = \iota`$ gives the left side.
2. *Test functions.* Let $`\varphi_\omega(y)`$ be the product over the coordinates of the factors $`2`$
   if $`y_i = \omega_i`$ and $`-1`$ if not, for $`i \in K_\omega`$, and $`0`$ if $`y_i = \omega_i`$ and
   $`1`$ if not, for $`i \notin K_\omega`$ (`testFunction`). It lives on the points $`y`$ that differ
   from $`\omega`$ outside $`K_\omega`$, so $`\neg y \in B`$. Its image is
   $`G\varphi_\omega(x) = 3^{\lvert K_\omega \rvert}\, 2^{\lvert \{i : x_i \ne \omega_i\} \rvert}`$ if
   $`x`$ agrees with $`\omega`$ on $`K_\omega`$, and $`0`$ otherwise
   (`agreeKernel_mulVec_testFunction`); so it lives on points of $`A`$.
3. *Independence.* The values of $`G\varphi_\omega`$ are integers, odd at $`\omega`$ and even at the
   other points of $`S`$. So the matrix of these values is the identity modulo $`2`$, and the functions
   $`G\varphi_\omega`$ are linearly independent (`linearIndependent_intCast_of_minor_eq_one`).
4. *Restriction to $`P`$.* The products $`\varphi_\omega \cdot G\varphi_{\omega'}`$ vanish outside
   $`P`$. If a combination $`\varphi`$ of the $`\varphi_\omega`$ vanishes on $`P`$, then
   $`\sum_x \varphi(x) (G\varphi)(x) = 0`$, hence $`\varphi = 0`$. So the restrictions of the
   $`\varphi_\omega`$ to $`P`$ are linearly independent, and by the same argument with $`G^{-1}`$ those
   of the $`G\varphi_\omega`$ (`linearIndependent_restrict_of_posDef`).
5. *Injective maps.* Vectors $`v_\omega`$, $`\omega \in S`$, that are linearly independent on $`P`$ have
   an injective map $`\alpha : S \to P`$ with $`v_\omega(\alpha(\omega)) \ne 0`$
   (`exists_injective_apply_ne_zero`): every set of these vectors has at most as many elements as the
   union of their supports, and Hall's marriage theorem applies. The functions $`G\varphi_\omega`$ give
   $`\alpha`$, and the $`\varphi_\omega`$ give $`\beta`$. $`\square`$

For a general shift $`z`$, first fix the coordinates it leaves unchanged. Apply the injection
on each resulting subcube, with the fixed coordinates included in the certificate of $`A`$.
The images for different fixed patterns cannot collide, since $`\alpha`$ preserves those patterns.

*Increasing events.* If $`A`$ and $`B`$ are increasing and $`\omega \in A`$, $`\neg\omega \in B`$, one
can take for $`K_\omega`$ the ones of $`\omega`$. So there is an injective map from $`P`$ to
$`A \cap B`$ that never goes down (`exists_injective_le_of_isUpperSet`), and
$`\lvert \{x \in A : \neg x \in B\} \rvert \le \lvert A \cap B \rvert`$
(`ncard_inter_compl_le_ncard_inter`). This is a combinatorial form of Harris' inequality.

### 14.3 From counts to product laws

**From points to probabilities: random faces** (module `Faces`). A *face* of a product
$`\Omega = \prod_i \alpha_i`$ of countable sets prescribes for every coordinate an unordered pair of
values, which may be equal; two points $`u, v`$ are opposite corners of exactly one face (`faceOf`,
`oppositeCorner`). If $`x`$ and $`y`$ are independent with the same product law, then, given their face,
$`x`$ is uniformly distributed on it, and $`y`$ is the opposite corner: for all points $`u`$ of the face
$`F`$ the event that $`x = u`$ and $`y`$ is the corner opposite to $`u`$ has the same probability $`w(F)`$
(`measureReal_mul_measureReal_oppositeCorner`, `faceWeight`). Hence $`\mathbb{P}(A)\,\mathbb{P}(B)`$ is
the sum over the faces $`F`$ of $`w(F)`$ times the number of the points $`u \in A`$ of $`F`$ whose
opposite corner lies in $`B`$, and $`\mathbb{P}(A)`$ is the sum of $`w(F)`$ times the number of the points
of $`A`$ in $`F`$ (`hasSum_faceWeight_mul_ncard`, `hasSum_faceWeight_mul_ncard_inter`;
`hasSum_faceWeight_mul_sum` for functions). So an inequality between numbers of points that holds in
every face holds for the probabilities, for every product law.

**Theorem (`tsum_box_mul_tsum_le`).** Let $`\Omega=\prod_{i\in\iota}\alpha_i`$ be a finite product
of arbitrary sets. For $`w_i:\alpha_i\to[0,\infty]`$ put $`W(x)=\prod_i w_i(x_i)`$ and
$`W(A)=\sum_{x\in A}W(x)`$, with sums in the extended nonnegative reals. For any events $`A,B`$,

```math
W(A \mathbin{\square} B)\, W(\Omega) \le W(A)\, W(B)
```

For finite sums of nonnegative real weights see `sum_box_mul_prod_sum_le`. For
$`x, y \in \Omega`$ and $`u \in \{0,1\}^\iota`$ let $`m_{x,y}(u)`$ take the coordinate $`i`$ from $`y`$ if
$`u_i = 1`$ and from $`x`$ otherwise, and let $`\neg u`$ be the word opposite to $`u`$. For fixed $`u`$ the map
$`(x, y) \mapsto (m_{x,y}(u), m_{x,y}(\neg u))`$ is an involution that preserves $`W(x) W(y)`$. So both
sides are averages over $`u`$, and for fixed $`x, y`$ the inequality on the cube applies to the events
$`m_{x,y}^{-1}(A)`$ and $`m_{x,y}^{-1}(B)`$.

### 14.4 Families and countable products

**Theorem (`bernProb_boxAll_le_prod`).** Let $`(A_j)`$ be a finite family of arbitrary events
on a finite cube with $`p_i\in[0,1]`$. Then

```math
\mathbb P_p\Bigl(\mathop{\square}\nolimits_j A_j\Bigr)\le\prod_j\mathbb P_p(A_j).
```

Split off one event at a time (`boxAll_option_subset`, §8) and apply the two-event bound.
Only inclusion is needed, not associativity. For repeated events this gives `bernProb_boxPow_le_pow`.
The same argument works for finite products of probability measures on countable discrete
spaces (`pi_boxAll_le_prod`, `pi_box_le_mul`).

**Countable products.** Let $`\mathbb{P}`$ be a product of probability measures on countably many
countable sets. For a finite set $`F`$ of coordinates let $`\mathbb{P}_F`$ be the product over $`F`$, and let
$`A^F`$ be the set of the partial points on $`F`$ all of whose extensions lie in $`A`$ (`certifying`).
Certificates are finite, so a finite family uses only finitely many coordinates at each point.

**Theorem (`tendsto_pi_boxAll_certifying`).** For this countable product and any finite family
of events $`A_j`$,

```math
\mathbb{P}\Bigl(\mathop{\square}\nolimits_j A_j\Bigr) = \lim_F \mathbb{P}_F\Bigl(\mathop{\square}\nolimits_j A_j^F\Bigr)
= \sup_F \mathbb{P}_F\Bigl(\mathop{\square}\nolimits_j A_j^F\Bigr),
```

with the limit along the finite sets $`F`$ ordered by inclusion
(`infinitePi_boxAll_eq_iSup`; `tendsto_bernProb_boxAll_certifying` for Bernoulli products). In particular
the event $`\mathop{\square}\nolimits_j A_j`$ is measurable (`measurableSet_boxAll`).

**Theorem (`infinitePi_boxAll_le_prod`).** For a product of probability laws on countably many
countable discrete spaces and a finite family of arbitrary events,

```math
\mathbb P\Bigl(\mathop{\square}\nolimits_j A_j\Bigr)\le\prod_j\mathbb P(A_j).
```

For two events and for powers see `infinitePi_box_le_mul` and `infinitePi_boxPow_le_pow`.
On the right, a nonmeasurable event is assigned its outer measure. The finite certificates on
the left avoid any need to approximate such an event from within by measurable sets of equal mass.

## 15. The Loomis–Whitney inequality for disjoint occurrence

Modules `BernoulliCube.Splitting`, `BernoulliCube.LoomisWhitney`, `BernoulliCube.LoomisWhitneySharp`,
`BernoulliCube.MinimalSets`, `BernoulliCube.SplittingLaw` and `BernoulliCube.LoomisWhitneyRareBits`,
and, for the tools, `FinnerInequality`, `MeanInequalities` and `GibbsShearer` in
`BernoulliCube.Tools.Analysis` and `BernoulliCube.Tools.LinearAlgebra.PartsCount`.

### 15.1 The functional inequality

**Theorem (`lintegral_prod_restrict_rpow_le`).** Let $`f_j`$, for $`j`$ in a finite set, be nonnegative measurable functions on a
finite product of $`\sigma`$-finite measure spaces. Let $`f_j`$ depend only on the coordinates in $`S_j`$, and
let the exponents $`p_j \ge 0`$ satisfy $`\sum_{j \,:\, i \in S_j} p_j = 1`$ for every coordinate $`i`$. Then

```math
\int \prod_j f_j^{p_j} \le \prod_j \Bigl( \int f_j \Bigr)^{p_j},
```

where $`f_j`$ is integrated over the coordinates in $`S_j`$ (Finner’s inequality;
`sum_prod_restrict_rpow_le` for finite sums). The proof integrates one coordinate after the other and
uses Hölder's inequality in each step (`lmarginal_prod_rpow_le`). If there are $`K`$ coordinates and $`f_j`$
is a function of all of them except the $`j`$-th, then

```math
\Bigl( \sum_x \prod_{j=1}^K f_j(x) \Bigr)^{K-1} \le \prod_{j=1}^K \sum_y f_j(y)^{K-1}
```

(`sum_prod_pow_le_prod_sum_pow`). This is the functional form of the Loomis–Whitney inequality.

### 15.2 Deleting one event and repeating one event

For increasing events $`A_1,\dots,A_K`$ write $`D`$ for their disjoint occurrence, and $`D_l`$ for
that of all events except $`A_l`$. The empty family gives the whole cube. Write $`Z=Z_\lambda`$
for the generating function of §13.

**Theorem (`openWeight_boxAll_pow_le_prod`).** For any such family and nonnegative weights
$`\lambda_i`$,

```math
Z(D)^{(K-1)_+} \le \prod_{l=1}^{K} Z(D_l)
```

Here the exponent is truncated at zero for the empty family. Repetitions allow an improvement.

**Theorem (`pow_mul_openWeight_boxPow_succ_pow_le`).** Let $`\lambda_i\ge0`$ and let $`A`$ be an
increasing event other than the whole cube. For every integer $`k\ge0`$,

```math
Z(A^{\square (k+1)})^k \le \frac{k!}{(k+1)^k} \, Z(A^{\square k})^{k+1}
```

For each $`k`$ the constant is best possible (`exists_lt_openWeight_boxPow`, §15.5). At $`k=0`$
the right side is the weight of the whole cube, at least one. The exclusion of the whole
cube matters: its empty certificate can be reused arbitrarily often.

*Where the content lies.* In the classical inequality the sets on the right are projections, which have
at most as many points as the set on the left. Here $`D \subseteq D_l`$. So the first inequality is
trivial, for arbitrary events, whenever $`Z(D) \ge 1`$: then $`Z(D)^{K-1} \le Z(D)^K \le \prod_l Z(D_l)`$.
In particular it has no content for $`\lambda = (1, \dots, 1)`$, where $`Z`$ counts points. The theorem is
about small weights, for which $`Z(D) < 1`$, and there the proof uses that the events are increasing.

### 15.3 Probability bounds and the cost of normalization

**Theorem (`prod_mul_bernProb_boxAll_pow_le_prod`).** For $`K\ge1`$ increasing events as above
and $`p_i\in[0,1]`$, the first inequality below holds. For a proper increasing event $`A`$ and
$`k\ge0`$, the second is `prod_mul_pow_mul_bernProb_boxPow_succ_pow_le`.
```math
\begin{aligned}
\Bigl(\prod_i(1-p_i)\Bigr)\mathbb P_p(D)^{K-1}&\le\prod_{l=1}^K\mathbb P_p(D_l),\\
\Bigl(\prod_i(1-p_i)\Bigr)\mathbb P_p(A^{\square(k+1)})^k
&\le\frac{k!}{(k+1)^k}\,\mathbb P_p(A^{\square k})^{k+1}.
\end{aligned}
```

The extra factor is the probability of the all-closed word. It comes from §13 because the
two sides have different degrees. If any bias equals one, the left sides vanish.

**Theorem (`bernProb_boxPow_succ_pow_le_of_two_ninths_le`).** If $`p_i\in[0,1]`$ and
$`\prod_i(1-p_i)\ge 2/9`$, then for every increasing event $`A`$ and every integer $`k\ge0`$,

```math
\mathbb{P}_p(A^{\square (k+1)})^k \le \mathbb{P}_p(A^{\square k})^{k+1}
```

Thus $`\mathbb{P}_p(A^{\square k})^{1/k}`$ does not
increase in $`k \ge 1`$. For $`k \ge 2`$ this follows from $`k! / (k+1)^k \le \tfrac{2}{9}`$, and for $`k = 1`$
from §14. Without the condition it can fail (§16).

**Theorem (`bernProb_boxAll_pow_le_exp_mul_prod`).** For $`K\ge1`$ increasing events and
$`0\le p_i<1`$, let $`L=\sum_i p_i/(1-p_i)`$. Then

```math
\mathbb{P}_p(D)^{K-1} \le e^{(K + 1/4) L^2} \prod_{l=1}^K \mathbb{P}_p(D_l)
```

The correction has no linear term in $`L`$, unlike the factor $`\prod_i(1-p_i)^{-1}`$ above.
For three events, with
$`A \mathbin{\square} B \mathbin{\square} C`$ for their disjoint occurrence,

```math
\mathbb{P}_p(A \mathbin{\square} B \mathbin{\square} C)^2 \le e^{\frac{13}{4} L^2}\,
\mathbb{P}_p(A \mathbin{\square} B)\, \mathbb{P}_p(A \mathbin{\square} C)\, \mathbb{P}_p(B \mathbin{\square} C)
```

(`bernProb_box_box_sq_le_exp_mul`). For generating functions with nonnegative weights of sum $`L`$ the
factor is $`e^{(K + 1/4) L^2 - L}`$ (`openWeight_boxAll_pow_le_exp_mul_prod`).

### 15.4 Counting splittings

*Proof of §15.2.* A *splitting* of a set $`U`$ of coordinates is a family
$`t = (t_1, \dots, t_K)`$ of pairwise disjoint sets with union $`U`$ such that $`A_j`$ contains the word
that is $`1`$ exactly on $`t_j`$ (`splittings`). The word that is $`1`$ exactly on $`U`$ lies in $`D`$
if and only if $`U`$ has a splitting (`mem_boxAll_iff_splittings_nonempty`). Let
$`\lambda^U = \prod_{i \in U} \lambda_i`$, and let $`r_l(V)`$ be the number of splittings of $`V`$ for
the events other than $`A_l`$. Let $`K \ge 2`$; the case $`K = 1`$ is trivial.

1. *Hölder.* Let $`f_l`$ be the function on families of $`K - 1`$ sets with the value
   $`(\lambda^V / r_l(V))^{1/(K-1)}`$ at every splitting of a set $`V`$ for the events other than $`A_l`$, and
   the value $`0`$ at all other families (`splittingRoot`). The sum of $`f_l^{K-1}`$ is $`Z(D_l)`$
   (`sum_splittingRoot_pow`), so the functional Loomis–Whitney inequality bounds $`\prod_l Z(D_l)`$ from
   below. If $`t`$ is a splitting of $`U`$, then $`t`$ without $`t_l`$ is a splitting of $`U \setminus t_l`$, and
   every coordinate of $`U`$ lies in all but one of the sets $`U \setminus t_l`$. Hence

   $$\prod_l Z(D_l) \ge \Bigl( \sum_U \lambda^U \sum_{t \text{ splits } U} \ \prod_l r_l(U \setminus t_l)^{-1/(K-1)} \Bigr)^{K-1}.$$

2. *Jensen.* Let $`r`$ be the number of splittings of $`U`$. If
   $`\sum_t \prod_l r_l(U \setminus t_l) \le c\, r^K`$ for every $`U`$, then the inner sum is at least
   $`c^{-1/(K-1)}`$ whenever $`r > 0`$, and $`Z(D)^{K-1} \le c \prod_l Z(D_l)`$
   (`openWeight_boxAll_pow_le_mul_prod`).
3. *Distinct or repeated events.* The number $`r_l(U \setminus t_l)`$ counts the splittings of $`U`$ with the $`l`$-th part
   $`t_l`$ (`card_filter_splittings_eq`). So the sum in the second step is at most $`r^K`$
   (`sum_prod_card_filter_le`), and $`c = 1`$.
4. *Equal events.* Divided by $`r^K`$, the sum is the probability that $`K`$ independent random sets form a
   splitting of $`U`$, where each of them has the law of one part of a uniformly chosen splitting. This
   probability is at most $`K! / K^K`$ (`pow_mul_sum_prod_splittings_le`,
   `pow_mul_sum_prod_card_filter_splittings_le`). For the proof let $`x \in U`$, and let $`p`$ be the
   probability that one of the random sets contains $`x`$. In a splitting exactly one set contains $`x`$,
   and the others split the rest. By induction the probability is at most
   $`K p (1-p)^{K-1} (K-1)! / (K-1)^{K-1} \le K! / K^K`$. With $`K = k + 1`$ this is the constant
   $`c = k! / (k+1)^k`$. $`\square`$

The inequality for random sets has a use of its own: $`m`$ independent random finite sets with a common
law that does not charge the empty set, are pairwise disjoint with a prescribed union with probability
at most $`m! / m^m`$ (`pow_mul_sum_prod_pairwise_disjoint_le`).

### 15.5 Why the constant cannot be lowered

Let $`A`$ be the event that some coordinate is $`1`$, on $`n`$ coordinates of weight $`1/n^2`$.
Then $`A^{\square k}`$ is the event that at least $`k`$ coordinates are $`1`$ (`boxPow_exists_open`). Its
generating function lies between $`\binom{n}{k} n^{-2k}`$ and $`e^{1/n}\, n^{-k} / k!`$, so
$`Z(A^{\square (k+1)})^k / Z(A^{\square k})^{k+1}`$ tends to $`(k!)^{k+1} / ((k+1)!)^k = k! / (k+1)^k`$ as
$`n \to \infty`$.

### 15.6 How minimal sets remove the linear loss

For the rare-bit bound in §15.3, take $`K\ge2`$, $`D\ne\emptyset`$ and positive weights of
small sum $`L`$. The cases of an empty event or a single factor follow directly. Continuity
handles zero weights; for large $`L`$ the first inequality of §15.2 suffices.

1. *Minimal sets.* A *minimal set* of an increasing event is a minimal set $`U`$ of coordinates such
   that the event contains the word that is $`1`$ exactly on $`U`$ (`minimalSets`). Every member
   contains a minimal one. Let $`z`$ and $`z_l`$ be the weights of the minimal sets of $`D`$ and of
   $`D_l`$ (`minimalWeight`). The other members of an event weigh at most $`e^L - 1`$ times as much as
   its minimal sets (`sum_nonminimalSets_le`), and those with at least two more coordinates than a
   minimal set at most $`e^L - 1 - L`$ times as much (`sum_nonminimalSets_le_add`).
2. *A random splitting.* Choose a minimal set $`U`$ of $`D`$ with probability proportional to
   $`\lambda^U`$, and then one of its splittings $`t`$, all with the same probability (`splittingLaw`).
   Then $`U \setminus t_l`$ is a minimal set of $`D_l`$ (`sdiff_mem_minimalSets`). The probability of
   $`t_l = c`$ is $`g_l(c)\, \lambda^c z_l / z`$ with a number $`g_l(c) \le 1`$ (`completionShare`,
   `completionShare_le_one`).
3. *The reserve.* By a conditional form of Han's inequality for entropies
   (`sum_mul_sum_log_sub_le_zero`) for each $`l`$ the mean of $`1 - g_l(t_l)`$ is at most
   $`\delta = \sum_l \ln z_l - (K-1) \ln z`$ (`sum_splittingLaw_mul_one_sub_le`). So
   $`z^{K-1} \le \prod_l z_l`$: the minimal sets alone satisfy the Loomis–Whitney inequality, and if
   there is almost equality, then a typical part completes almost all minimal sets of $`D_l`$.
4. *One more coordinate.* Let $`z_l h_l`$ be the weight of the members of $`D_l`$ that are not minimal,
   and $`z w`$ the weight of the sets with one coordinate more than a minimal set of $`D`$. Then

   $$\sum_l h_l \ge L + (K-1)\thinspace w - K L\thinspace \delta$$

   (`sum_add_le_sum_div_add_reserve`). For the proof take a minimal set $`U`$ of $`D`$, a splitting
   $`t`$ of $`U`$ and one more coordinate $`i`$. If $`i \notin U`$, then for every $`l`$ the part
   $`t_l`$ and the set $`(U \setminus t_l) \cup \{i\}`$ are a pair of an $`l`$-th part and a member of
   $`D_l`$ that is not minimal; if $`i \in U`$, this is so for the one $`l`$ with $`i \in t_l`$.
   Different pairs $`(U, i)`$ with the same union can give the same pair. How often this happens is
   bounded by a lemma on partitions: if every set $`W \setminus \{i\}`$, $`i \in P`$, is divided into
   $`m`$ parts, then the numbers $`N_j`$ of different $`j`$-th parts satisfy
   $`\sum_j N_j \ge \lvert P \rvert + m - 1`$ (`card_add_card_le_sum_card_image`).
5. *Conclusion.* The three bounds together give the inequality for the logarithms of the generating
   functions, since $`K L \delta \le \delta`$ for $`K L \le 1`$: the reserve pays for the loss
   (`log_openWeight_boxAll_le`). $`\square`$

## 16. What fails for general increasing events

Modules `BernoulliCube.GeneratedEvent`, `BernoulliCube.ExtraBit`, `BernoulliCube.Gadget`,
`BernoulliCube.BiasTransfer`, `BernoulliCube.PlaneDesign` and `BernoulliCube.BoxCounterexamples`.

### 16.1 Two different failures

Write $`f(k)=\mathbb P_p(A^{\square k})`$. Reimer bounds each $`f(k)`$ by $`f(1)^k`$.
Does the same comparison hold between successive roots? Is the sequence log-concave?
The two answers are negative even when the common bias is fixed in advance.

**Theorem (`exists_bernProb_const_boxPow_two_sq_lt`).** For each $`p\in(0,1)`$ there are a
finite cube of bias $`p`$ and an increasing event $`A`$ with

```math
f(2)^2<f(1)f(3).
```

**Theorem (`exists_mul_bernProb_const_boxPow_pow_lt`).** For every $`p\in(0,1)`$, integer
$`k\ge2`$ and real $`C`$, some increasing event on a finite cube of common bias $`p`$ satisfies

```math
C f(k)^{k+1}< f(k+1)^k.
```

Taking $`C=1`$ gives strictly increasing successive roots at the specified index. Allowing
arbitrary $`C`$ rules out even a fixed multiplicative correction. At $`k=1`$ the BK bound applies.

The examples are built with suitable biases and then transferred to the bias $`p`$. A set of coordinates
is called open if all its coordinates are.

### 16.2 How deterministic bits constrain the certificates

**Generated events.** For finite sets $`s_j`$ of coordinates let $`A`$ be the event that some $`s_j`$ is
open (`generatedEvent`). Then $`A^{\square k}`$ is the event that $`k`$ pairwise disjoint sets among the
$`s_j`$ are open (`mem_boxPow_generatedEvent`). Several generated events occur disjointly when one can
choose pairwise disjoint open sets from the families (`mem_boxAll_generatedEvent`).

*Blocks.* Let finite sets $`F_j`$ of coordinates be divided into *blocks* such that different sets of
one block are disjoint. Add coordinates of bias $`1`$, and enlarge every $`F_j`$ by some of them to a
set $`\hat F_j`$ such that $`\hat F_j`$ and $`\hat F_{j'}`$ are disjoint exactly when they are different
sets of one block (`blockExtension`, `disjoint_blockExtension_iff`). The new coordinates are always
open, but each can be used only once. So for all $`k \ge 1`$ the event generated by the sets
$`\hat F_j`$ occurs $`k`$ times disjointly with the probability that some block has at least $`k`$ open
sets (`bernProb_boxPow_blockExtension`; `exists_isUpperSet_bernProb_boxPow_eq` for blocks with equally
many sets). If every block contains one set for each of several events, then some of these events occur
disjointly with the probability that their sets in some block are all open
(`bernProb_boxAll_blockExtension`).

**Theorem (`exists_bernProb_boxAll_three`).** There are three increasing events $`A,B,C`$ on
four bits of common bias $`p`$ (the corners of a square) and finitely many extra bits of bias
one. The same events work for every $`p`$, with

```math
\mathbb{P}(A \mathbin{\square} B \mathbin{\square} C) = p^3 (4 - 3p), \qquad
\mathbb{P}(A \mathbin{\square} B) = \mathbb{P}(A \mathbin{\square} C)
= \mathbb{P}(B \mathbin{\square} C) = p^2 (2 - p^2).
```

For $`0<p<1`$ the square of the first probability is $`(4 - 3p)^2 / (2 - p^2)^3`$ times the product of the three
others, almost $`2`$ times for small $`p`$. The Loomis–Whitney inequality of §15 does not hold
for probabilities without a correction.

### 16.3 Transferring a strict inequality to one bias

**Theorem (`exists_monotone_abs_bernProb_boxAll_sub_le`).** Let $`p \in (0,1)`$, let $`\nu`$ be the Bernoulli product on $`\{0,1\}^\kappa`$ with
arbitrary biases $`r_i \in [0,1]`$, and let $`\varepsilon > 0`$. There are $`n`$ and an increasing map
$`g : \{0,1\}^n \to \{0,1\}^\kappa`$ such that for all families of increasing events $`A_j`$

```math
\Bigl\lvert \mathbb{P}_p\Bigl(\mathop{\square}\nolimits_j g^{-1}(A_j)\Bigr)
  - \nu\Bigl(\mathop{\square}\nolimits_j A_j\Bigr) \Bigr\rvert \le \varepsilon,
```

where all coordinates of $`\{0,1\}^n`$ have the bias $`p`$.
Thus a strict inequality between continuous functions of
finitely many such probabilities passes to the bias $`p`$ (`exists_monotone_bernProb_boxAll_mem`).
Conversely, an inequality $`\Phi \ge 0`$ for a continuous function $`\Phi`$ of the probabilities of
finitely many disjoint occurrences of increasing events holds for all biases as soon as it holds when
all coordinates have one bias $`q \in (0,1)`$ (`nonneg_of_forall_const_bias`).

*Proof.* The coordinates of $`y \in \{0,1\}^n`$ are divided into groups, one for each $`i \in \kappa`$, and
$`g(y)_i = 1`$ when the $`i`$-th group of $`y`$ lies in an increasing event $`G_i`$ (`blockMap`,
`isCubeExt_blockMap`). The events $`G_i`$ are chosen such that $`\mathbb{P}_p(G_i)`$ is close to $`r_i`$ and
$`\mathbb{P}_p(G_i \mathbin{\square} G_i)`$ is close to $`0`$. If the events $`A_j`$ occur disjointly at
$`g(y)`$, then their preimages occur disjointly at $`y`$ (`preimage_blockMap_boxAll_subset`). The converse
holds unless some $`G_i`$ occurs twice disjointly in its group (`boxAll_preimage_blockMap_subset`).

The events $`G_i`$ exist by `exists_isUpperSet_bernProb_box_le`. On $`s`$ coordinates let $`T`$ be the event
that at least $`\tfrac34 sp`$ of them are open. By Chebyshev's inequality
(`bernProb_sq_le_sq_sum_bitInd_sub_le`), for large $`s`$ the event $`T`$ has probability close to $`1`$. The
event $`T \mathbin{\square} T`$ needs $`\tfrac32 sp`$ open coordinates, so its probability is close to $`0`$.
Increasing events inside $`T`$ can grow from $`\emptyset`$ to $`T`$ one word at a time, so one of them has the
wanted probability up to the largest weight of a word (`exists_isUpperSet_subset_bernProb`).

### 16.4 The plane construction and induction on the power

**Growing roots at the second power** (`exists_mul_bernProb_boxPow_two_pow_lt`). The coordinates are the $`n = 2^d`$
points $`\varphi`$ of $`\mathbb{F}_2^d`$, all with the bias $`q = 1/(2n)`$. For $`u \ne 0`$ let
$`V_u = \{\varphi : \varphi \cdot u \ne 0\}`$ (`hypCompl`), a set of $`n/2`$ points. A block is a pair of
distinct vectors $`u, v \ne 0`$. Its three sets are the parts of $`V_u \cup V_v`$ orthogonal to $`u`$, to $`v`$,
and to $`u + v`$ (`planeSet`); they are pairwise disjoint.

Two of the three sets cover some $`V_s`$, $`s \ne 0`$. So $`f(2) \le n\, q^{n/2}`$
(`bernProb_two_planeSet_le`).

The union $`V_u \cup V_v`$ has $`3n/4`$ points and determines the plane $`\{0, u, v, u + v\}`$
(`mem_of_hypCompl_subset`). So there are at least a constant times $`n^2`$ different unions, and $`f(3)`$
is at least a constant times $`n^2 q^{3n/4}`$ (`le_bernProb_three_planeSet`).

Hence $`f(3)^2 / f(2)^3`$ is at least a constant times $`n`$, and $`n`$ is arbitrarily large.

**One more way to occur.** Add one coordinate $`e`$ of bias $`y`$, and let $`A'`$ be the event that
$`A`$ occurs or $`e`$ is open (`addCoord`). If $`e`$ is closed, $`A'`$ occurs $`k + 1`$ times disjointly
exactly when $`A`$ does; if $`e`$ is open, exactly when $`A`$ occurs $`k`$ times disjointly. So for
every event $`A`$ the probabilities $`f'`$ for $`A'`$ satisfy

```math
f'(k+1) = (1 - y)\, f(k+1) + y\, f(k)
```

(`bernProb_boxPow_addCoord`).

**The induction step** (`exists_mul_bernProb_boxPow_addCoord_pow_lt`). For
$`y = f(k+1)/f(k)`$ this gives $`f'(k+2) \ge f(k+1)^2 / f(k)`$ and $`f'(k+1) \le 2 f(k+1)`$. So

```math
\frac{f'(k+2)^{k+1}}{f'(k+1)^{k+2}} \ge 2^{-(k+2)}\, \frac{f(k+1)^k}{f(k)^{k+1}}.
```

The right side is arbitrarily large for suitable $`A`$, by the previous case and induction
(`exists_mul_bernProb_boxPow_pow_lt`).

### 16.5 Six bits suffice before transfer

On six coordinates $`l_1, l_2, l_3`$ of bias $`p`$ and $`r_1, r_2, r_3`$ of bias $`r`$ let
$`A`$ be the event that all $`l_i`$ are open or some pair $`\{l_i, r_i\}`$ is open (`sixEvent`). Then

```math
f(1) \ge p^3, \qquad f(2) = (pr)^2 (3 - 2pr), \qquad f(3) = (pr)^3
```

(`pow_three_le_bernProb_sixEvent`, `bernProb_boxPow_two_sixEvent`, `bernProb_boxPow_three_sixEvent`). So
$`f(2)^2 < f(1) f(3)`$ if $`0 < p \le 1`$, $`r > 0`$ and $`9r \le p^2`$ (`bernProb_boxPow_two_sq_lt_sixEvent`).

## 17. Variance, conditioning, and the covariance formula

Modules `BernoulliCube.Variance`, `BernoulliCube.EfronStein`, `BernoulliCube.MajorityInfluence`,
`BernoulliCube.ClosedCount`, `BernoulliCube.Conditioning`, `BernoulliCube.VarianceTail`,
`BernoulliCube.ThresholdTransfer`, `BernoulliCube.StoppingSetInfluence`,
`BernoulliCube.CovarianceFormula`,
`BernoulliCube.ReverseHypercontractivity` and `BernoulliCube.CovarianceLowerBound`.

The variance is $`\mathop{\mathrm{Var}}\nolimits_p f = \mathop{\mathrm{Cov}}\nolimits_p(f, f)`$ (`bernCov`), and
$`\mathop{\mathrm{sd}}\nolimits_p f = \sqrt{\mathop{\mathrm{Var}}\nolimits_p f}`$. The statements with an inequality assume
biases in $`[0,1]`$. Percolation uses the results for the masses of the largest clusters (§8 of
its reading guide). Two inequalities put the variance between a sum of squared mean derivatives
and a sum of mean squared derivatives (§17.2). The difference matters when a bit is rarely pivotal.

### 17.1 Centering and comparing variances

**Identities.** $`\mathop{\mathrm{Cov}}\nolimits_p(f, g) = \mathbb{E}_p[(f - \mathbb{E}_p f)(g - \mathbb{E}_p g)]`$
and $`\mathop{\mathrm{Var}}\nolimits_p f = \mathbb{E}_p (f - \mathbb{E}_p f)^2`$
(`bernCov_eq_bernExp_sub_mul_sub`, `bernCov_self_eq_bernExp_sub_sq`). For every constant $`c`$

```math
\mathbb{E}_p (f - c)^2 = \mathop{\mathrm{Var}}\nolimits_p f + (\mathbb{E}_p f - c)^2
```

(`bernExp_sub_sq_eq`), so $`\mathop{\mathrm{Var}}\nolimits_p f \le \mathbb{E}_p (f - c)^2`$
(`bernCov_self_le_bernExp_sub_sq`). For biases in $`[0,1]`$ the variance is nonnegative
(`bernCov_self_nonneg`).

*Cauchy–Schwarz.*
$`\mathop{\mathrm{Cov}}\nolimits_p(f, g)^2 \le \mathop{\mathrm{Var}}\nolimits_p f \cdot \mathop{\mathrm{Var}}\nolimits_p g`$
(`bernCov_sq_le_mul`), and
$`\mathop{\mathrm{Cov}}\nolimits_p(f, g) \le \mathop{\mathrm{sd}}\nolimits_p f \cdot \mathop{\mathrm{sd}}\nolimits_p g`$
(`bernCov_le_sqrt_mul_sqrt`). For means,
$`\mathbb{E}_p[fg] \le \sqrt{\mathbb{E}_p f^2} \sqrt{\mathbb{E}_p g^2}`$
(`bernExp_mul_le_sqrt_mul_sqrt`).

*Minkowski.* $`\sqrt{\mathbb{E}_p (f + g)^2} \le \sqrt{\mathbb{E}_p f^2} + \sqrt{\mathbb{E}_p g^2}`$
(`sqrt_bernExp_add_sq_le`).

*Popoviciu.* If $`a \le f \le b`$, then $`\mathop{\mathrm{Var}}\nolimits_p f \le \bigl(\tfrac{b - a}{2}\bigr)^2`$
(`bernCov_self_le_sq_of_bounded`).

*Chebyshev.* $`\mathbb{P}_p(\lvert f - \mathbb{E}_p f \rvert \ge \delta) \le \mathop{\mathrm{Var}}\nolimits_p f / \delta^2`$
for $`\delta > 0`$ (`bernProb_le_bernCov_div_sq`).

*A difference.* For $`l > 0`$,
$`\mathop{\mathrm{Var}}\nolimits_p(f - g) \le (1 + l) \mathop{\mathrm{Var}}\nolimits_p f + (1 + l^{-1})\, \mathbb{E}_p g^2`$
(`bernCov_sub_self_le`), from the Peter–Paul inequality
$`(a + b)^2 \le (1 + l)\, a^2 + (1 + l^{-1})\, b^2`$ (`add_sq_le_one_add_mul`, in
`BernoulliCube.Tools.Analysis.MeanInequalities`).

*Rare positivity.* If $`f \ge 0`$ and $`\mathbb{P}_p(f > 0) \le \tfrac{1}{2}`$, then
$`(\mathbb{E}_p f)^2 \le \mathop{\mathrm{Var}}\nolimits_p f`$ (`sq_bernExp_le_bernCov`): by Cauchy–Schwarz,
$`(\mathbb{E}_p f)^2 \le \mathbb{P}_p(f > 0)\, \mathbb{E}_p f^2 \le \tfrac{1}{2}\bigl(\mathop{\mathrm{Var}}\nolimits_p f + (\mathbb{E}_p f)^2\bigr)`$.

*Comparison by Harris' inequality.* If $`c g + f`$ and $`c g - f`$ are increasing, then
$`\mathop{\mathrm{Var}}\nolimits_p f \le c^2 \mathop{\mathrm{Var}}\nolimits_p g`$ (`bernCov_self_le_of_monotone`), because
$`\mathop{\mathrm{Cov}}\nolimits_p(c g + f, c g - f) = c^2 \mathop{\mathrm{Var}}\nolimits_p g - \mathop{\mathrm{Var}}\nolimits_p f \ge 0`$
(§3).

*Integrals.* Let $`f_u`$, $`a \le u \le b`$, be a family of functions that is integrable in $`u`$ at every
word. Expectation and covariance commute with $`\int_a^b du`$ (`bernExp_intervalIntegral`,
`bernCov_intervalIntegral_left`). If $`\sigma`$ is integrable and $`\mathop{\mathrm{sd}}\nolimits_p f_u \le \sigma(u)`$ for $`a < u < b`$, then

```math
\mathop{\mathrm{Var}}\nolimits_p \int_a^b f_u\thinspace du \le \Bigl(\int_a^b \sigma(u)\thinspace du\Bigr)^2
```

(`bernCov_intervalIntegral_le`). With $`Y = \int_a^b f_u\, du`$ this is Cauchy–Schwarz alone:
$`\mathop{\mathrm{Var}}\nolimits_p Y = \int_a^b \mathop{\mathrm{Cov}}\nolimits_p(f_u, Y)\, du \le \mathop{\mathrm{sd}}\nolimits_p Y \int_a^b \sigma(u)\, du`$.

### 17.2 Efron–Stein, Poincaré and the reverse comparison

**Theorem (`bernCov_self_le_sum_coordDeriv_sq`).** For any real function $`f`$ on the cube and
$`p_i\in[0,1]`$, the Efron–Stein (product Poincaré) inequality is

```math
\mathop{\mathrm{Var}}\nolimits_p f \le \sum_{i \in \iota} p_i (1 - p_i)\, \mathbb{E}_p (D_i f)^2
```

If $`f`$ reads only the coordinates in $`S`$, the sum runs over
$`S`$ (`bernCov_self_le_sum_coordDeriv_sq_of_dependsOn`). The proof is an induction over $`S`$ with the
covariance along one coordinate (§7, `bernCov_split`): the last term there is
$`p_i (1 - p_i)\, I_i(f)^2`$, and $`I_i(f)^2 \le \mathbb{E}_p (D_i f)^2`$ (`influence_sq_le`). On the
way, the covariance of $`f`$ with the coordinate $`i`$ is
$`\mathop{\mathrm{Cov}}\nolimits_p(\mathbf{1}[x_i = 1], f) = p_i (1 - p_i)\, I_i(f)`$
(`bernCov_bitInd_left`, `bernCov_bitInd_right`); in particular the bits are uncorrelated
(`bernCov_bitInd_bitInd`). A single bit attains the bound: its derivative is one in its own
coordinate and zero elsewhere, and its variance is $`p_i(1-p_i)`$.

The term of $`i`$ can be read at the words where $`i`$ is $`0`$:
$`p_i (1 - p_i)\, \mathbb{E}_p (D_i f)^2 = \mathbb{E}_p\bigl[\mathbf{1}[x_i = 0]\; p_i \bigl(f(x^{i \to 1}) - f(x)\bigr)^2\bigr]`$
(`bernExp_closed_eq`). Hence

```math
\mathop{\mathrm{Var}}\nolimits_p f \le \sum_{i \in \iota} \mathbb{E}_p\Bigl[\mathbf{1}[x_i = 0]\; p_i \bigl(f(x^{i \to 1}) - f(x)\bigr)^2\Bigr]
```

(`bernCov_self_le_sum_closed`). This form divides by no bias and needs only the change of $`f`$ when a
coordinate that is $`0`$ becomes $`1`$.

**Theorem (`sum_mul_influence_sq_le_bernCov`).** For the same $`p,f`$ and any set $`S`$ of
coordinates, Bessel's inequality for the centered bits gives

```math
\sum_{i \in S} p_i (1 - p_i)\, I_i(f)^2 \le \mathop{\mathrm{Var}}\nolimits_p f
```

For an event $`A`$ and fair bits in $`S`$ the squares of the
influences sum to at most $`4\, \mathbb{P}_p(A)\, \mathbb{P}_p(A^c)`$ (`sum_influence_indicator_sq_le`).

### 17.3 Majority and the count of closed bits

**Theorem (`sum_influence_le_bernExp_abs`).** Suppose $`p_i=1/2`$ in $`S`$ and $`p_i\in[0,1]`$
elsewhere. For every $`f`$ with values in $`[0,1]`$,

```math
\sum_{i \in S} I_i(f) \le \mathbb{E}_p \Bigl\lvert \sum_{i \in S} (2 x_i - 1) \Bigr\rvert \le \sqrt{\lvert S \rvert}
```

The second inequality is `bernExp_abs_sum_sign_le_sqrt`. The left side equals
$`\mathbb E_p[(2f-1)\sum_{i\in S}(2x_i-1)]`$. Hence majority attains the first bound: take an event that
contains all words with a positive sum of the signs and no word with a negative one
(`sum_influence_indicator_eq_bernExp_abs`). Ties can go either way. In particular the influences of $`N`$ fair bits sum to at most $`\sqrt N`$ (`sum_influence_le_sqrt_card`).

**The number of closed coordinates** (module `ClosedCount`). Let $`Q(x)`$ be the number of the
coordinates with $`x_i = 0`$. For every function $`f`$ and all biases

```math
\mathop{\mathrm{Cov}}\nolimits_p(f, Q) = -\sum_i p_i (1 - p_i)\, I_i(f), \qquad
\mathop{\mathrm{Var}}\nolimits_p Q = \sum_i p_i (1 - p_i)
```

(`bernCov_card_closed_right`, `bernCov_card_closed`). For $`M`$ fair coordinates and
$`1 \le k \le \frac{M+1}{2}`$ the clipped count $`\max(Q + 1 - k, 0)`$ has a covariance at least
$`\frac{M}{8}`$ with $`Q`$ (`div_eight_le_bernCov_card_closed`).

### 17.4 Conditioning and restarting

**Conditioning.** Let $`\mathbb{E}_p[f \mid J]`$ and stopping sets be as in §6.

*Conditioning is a change of biases.* $`\mathbb{E}_p[f \mid J](x) = \mathbb{E}_q f`$, where $`q = p`$
outside $`J`$ and $`q_i = x_i`$ on $`J`$ (`condOn_eq_bernExp_piecewise`); these biases lie in $`[0,1]`$ if
$`p`$ does (`IsBias.piecewise_bitInd`). In particular $`\mathbb{E}_p[f \mid \iota] = f`$ and
$`\mathbb{E}_p[f \mid \emptyset] = \mathbb{E}_p f`$ (`condOn_univ`, `condOn_empty`).

*Rules.* Conditioning commutes with subtracting a constant (`condOn_sub_const`), a factor that reads
only $`J`$ comes out of $`\mathbb{E}_p[\cdot \mid J]`$ (`condOn_mul_of_dependsOn`), and
$`\mathbb{E}_p[f \mid J]^2 \le \mathbb{E}_p[f^2 \mid J]`$ (`sq_condOn_le`).

*Revealing more.* For $`J \subseteq J'`$ the value $`\mathbb{E}_p[f \mid J](x)`$ is the mean of
$`\mathbb{E}_p[f \mid J']`$ over the words that agree with $`x`$ on $`J`$ and are random elsewhere
(`condOn_eq_bernExp_condOn`). Revealing in addition coordinates that $`f`$ does not read changes
nothing (`condOn_congr_of_dependsOn`).

*Increasing functions.* For biases in $`[0,1]`$ conditioning preserves increasing functions
(`monotone_condOn`). A function that ignores $`i`$ still ignores $`i`$ after conditioning
(`condOn_update_of_forall`).

*One more coordinate.* Conditioning on one more coordinate fixes it (`condOn_insert`), and
$`\mathbb{E}_p[f \mid J]`$ is the mean of the two values (`condOn_split`). If changing one coordinate
changes $`f`$ by at most $`c`$, then revealing one more coordinate changes $`\mathbb{E}_p[f \mid J]`$
by at most $`c`$ (`abs_condOn_insert_sub_le`).

*Stopping does not raise the variance.* For a stopping set $`S`$,
$`\mathbb{E}_p\bigl(\mathbb{E}_p[f \mid S](x) - \mathbb{E}_p f\bigr)^2 \le \mathop{\mathrm{Var}}\nolimits_p f`$
(`bernExp_condOn_stoppingSet_sub_sq_le`).

*Restart at a stopping set.* Suppose that $`\mathbb{P}_q(\lvert f - \mathbb{E}_q f \rvert \ge t) \le \theta`$
for all biases $`q`$ in $`[0,1]`$. Let $`S`$ be a stopping set and let the event $`A_J`$ read only $`J`$ for
every $`J`$. Then the probability that $`x \in A_{S(x)}`$ and
$`\lvert f(x) - \mathbb{E}_p[f \mid S](x) \rvert \ge t`$ is at most $`\theta\, \mathbb{P}_p(x \in A_{S(x)})`$
(`bernProb_inter_le_mul_of_stoppingSet`).

### 17.5 Exponential concentration from uniform variance

**Theorem (`bernProb_le_pow_of_bernCov_le`).** Suppose $`\lvert D_i f(x)\rvert\le c`$ for every
$`i,x`$, with $`c\ge0`$. Let $`h>0`$ and suppose $`\mathop{\mathrm{Var}}\nolimits_q f\le\theta h^2`$
for every $`q\in[0,1]^\iota`$. For every such $`p`$ and $`r\in\mathbb N`$,

```math
\mathbb{P}_p\bigl(\lvert f - \mathbb{E}_p f \rvert \ge r (h + c)\bigr) \le \theta^r.
```

The bound decays geometrically for $`\theta<1`$. Uniformity in $`q`$ is what permits a restart.

*Proof.* This is the argument of John and Nirenberg, by induction on $`r`$. Reveal the coordinates in a
fixed order and stop at the first prefix after which $`\mathbb{E}_p[f \mid J]`$ is at distance at least
$`h`$ from $`\mathbb{E}_p f`$, or at the end. The revealed set is a stopping set. Stopping does not raise
the variance, so by Chebyshev's inequality the walk stops before the end with probability at most
$`\theta`$. At the stop the conditional mean has moved by less than $`h + c`$, by the bound for one more
coordinate. Since conditioning is a change of biases, the bound for $`r - 1`$ holds for the conditional
law, and the restart gives the factor $`\theta^{r-1}`$. No martingale theory is used. $`\square`$

**Theorem (`bernExp_indicator_sq_le_of_tail`).** Let $`p_i\in[0,1]`$ and $`B>0`$. If $`\mathbb{P}_p(\lvert X \rvert \ge u) \le 4 e^{-u/B}`$ for all $`u \ge 0`$, then for
every event $`A`$ of probability $`q`$

```math
\mathbb{E}_p[X^2 \mathbf{1}_A] \le B^2 q\, (3 - \ln q)^2
```

Thus the second moment on a rare event is small, up to a square of a
logarithm. The general form for measures is in §22.

### 17.6 The derivative versus the number of bits read

**Theorem (`sq_sum_mul_influence_le_of_stoppingSet`).** Let $`S`$ be a stopping set and suppose
$`f(y)=f(x)`$ whenever $`y`$ agrees with $`x`$ on $`S(x)`$. For $`p_i\in[0,1]`$ and any real $`c_i`$,

```math
\Bigl( \sum_i c_i\, p_i (1 - p_i)\, I_i(f) \Bigr)^2
\le \mathop{\mathrm{Var}}\nolimits_p f \cdot \sum_i c_i^2\, p_i (1 - p_i)\, \mathbb{P}_p(i \in S)
```

*Proof.* The bits that have not been read are fresh, so the
sum on the left is $`\mathbb{E}_p[f W]`$ with $`W = \sum_{i \in S} c_i (x_i - p_i)`$
(`bernExp_mul_ite_centered`). The terms of $`W`$ are orthogonal (`bernExp_centered_mul_centered`), so
the last sum is the second moment of $`W`$. The claim is the Cauchy–Schwarz inequality. $`\square`$

If the bits in a set $`B`$ have the common bias $`u \in (0,1)`$ and $`J`$ is the mean number of bits of
$`B`$ that are read, then for an event $`A`$ decided by the bits in $`S`$

```math
\Bigl\lvert \sum_{i \in B} I_i(\mathbf{1}_A) \Bigr\rvert
\le \sqrt{\mathbb{P}_p(A)\, \mathbb{P}_p(A^c)}\, \sqrt{\frac{J}{u (1 - u)}}
```

(`abs_sum_influence_le_of_stoppingSet`; with $`\frac12`$ in place of the first root in
`abs_sum_influence_le_half_of_stoppingSet`). The sum is the derivative of $`\mathbb{P}_p(A)`$ in the
common bias of $`B`$ (`hasDerivAt_bernProb_piecewise`), and the mean number of ones among the bits of
$`B`$ that are read is $`uJ`$ (`bernExp_card_stoppingSet_ones`).

### 17.7 Covariance as an integral over shared bits

**Theorem (`bernCov_eq_sum_intervalIntegral`).** For $`0 \le t \le 1`$ let
$`R_t`$ be a random set that contains every coordinate with probability $`t`$, independently. For all
real functions $`f,g`$ and all real $`p`$, with the outer mean over $`R_t`$ and the base word,

```math
\mathop{\mathrm{Cov}}\nolimits_p(f, g) = \sum_j p_j (1 - p_j) \int_0^1
\mathbb{E}\bigl[ \mathbb{E}_p[D_j f \mid R_t]\; \mathbb{E}_p[D_j g \mid R_t] \bigr]\, dt .
```

*Proof.* The mean of $`\mathbb{E}_p[f \mid R_t]\, \mathbb{E}_p[g \mid R_t]`$ is
$`\mathbb{E}_p f\, \mathbb{E}_p g`$ for $`t = 0`$ and $`\mathbb{E}_p[fg]`$ for $`t = 1`$
(`meanProdCondOn_empty`, `meanProdCondOn_univ`; `meanProdCondOn` is the mean for a fixed set
$`K`$). Reading one more bit $`j`$ adds $`p_j (1 - p_j)`$ times the same mean for $`D_j f`$, $`D_j g`$
(`meanProdCondOn_insert_sub`). So the derivative in $`t`$ is given by Russo's formula for the bits that
describe $`R_t`$. $`\square`$

The same mean belongs to two words that share the bits in $`K`$ and are independent otherwise:
it is $`\mathbb{E} f(x)\, g(y')`$, where $`y'`$ is $`x`$ on $`K`$ and an independent word elsewhere
(`meanProdCondOn_eq`).

*Upper bounds.* For biases in $`[0,1]`$ the Cauchy–Schwarz inequality for every $`t`$ gives

```math
\lvert \mathop{\mathrm{Cov}}\nolimits_p(f, g) \rvert \le \sum_j p_j (1 - p_j)
\sqrt{\mathbb{E}_p (D_j f)^2\; \mathbb{E}_p (D_j g)^2}
```

(`abs_bernCov_le_sum_sqrt`), and for two increasing events the root is
$`\sqrt{I_j(\mathbf{1}_A)\, I_j(\mathbf{1}_B)}`$ (`bernCov_indicator_le_sum_sqrt_influence`).

### 17.8 Reverse hypercontractivity and a Talagrand-type correlation bound

**Theorem (`rpow_bernExp_mul_rpow_bernExp_le`).** Let $`x`$ be a word of fair bits,
and let $`y`$ copy every bit of $`x`$ independently with probability $`0\le t\le1`$ and toss it anew otherwise. For
$`f, g \ge 0`$ and exponents $`0 < a, b \le 1`$ with $`t^2 \le (1-a)(1-b)`$

```math
(\mathbb{E} f^a)^{1/a}\, (\mathbb{E} g^b)^{1/b} \le \mathbb{E}\bigl[ f(x)\, g(y) \bigr].
```

At $`t=0`$ the two words are independent; $`t=1`$ is excluded by the positive exponents.
The case of one bit is an inequality for four numbers (`rpow_mean_mul_rpow_mean_le`, module
`BernoulliCube.Tools.Analysis.TwoPointInequality`), and the step to many bits is an induction. For
functions with the values $`0`$ and $`1`$ and $`a = b = 1 - t`$, $`0\le t<1`$, the left side is
$`(\mathbb{E} f\, \mathbb{E} g)^{1/(1-t)}`$ (`rpow_mul_le_meanProdCondOn`).

**Theorem (`sum_influence_mul_div_le_bernCov`).** For increasing
events $`A, B`$ of fair bits let $`z_j = I_j(\mathbf{1}_A)\, I_j(\mathbf{1}_B)`$. Then

```math
\mathop{\mathrm{Cov}}(\mathbf{1}_A, \mathbf{1}_B) \ge \frac18 \sum_j \frac{z_j}{1 + \ln(1/z_j)},
```

where a bit with $`z_j = 0`$ contributes $`0`$.

*Proof.* In the covariance formula the integrand of the
bit $`j`$ is at least $`z_j^{1/(1-t)} \ge z_j^{1+2t}`$ for $`t \le \frac12`$, by reverse
hypercontractivity for $`D_j \mathbf{1}_A`$ and $`D_j \mathbf{1}_B`$, and the integral of this bound
over $`[0, \frac12]`$ is at least $`\frac{z_j}{2 (1 + \ln(1/z_j))}`$ (`Real.div_le_integral_rpow`).
$`\square`$

### 17.9 Transferring variance bounds to a random threshold

The module `BernoulliCube.ThresholdTransfer` compares $`S`$ with functions whose variance is
controlled at deterministic levels. Let $`S,L`$ be real functions, $`L\ge0`$, and $`c\ge0`$.
The condition `HasLevelMajorants` asks that for every $`s>0`$ there be a single $`T_s`$ with

```math
T_s\ge S,\qquad T_s=S\ \text{on }\{L\le s\},\qquad
\mathop{\mathrm{Var}}\nolimits_q T_s\le cs\quad\text{for every }q\in[0,1]^\iota.
```

**Theorem (`bernExp_posPart_sub_sq_le_of_thresholdTransfer`).** Under these hypotheses, for
every $`p\in[0,1]^\iota`$ the lower deviation satisfies

```math
\mathbb E_p[(\mathbb E_p S-S)_+^2]\le49c\,\mathbb E_p L.
```

**Theorem (`HasLevelMajorants.bernCov_self_le`).** For the same $`S,L,c,p`$ and majorants,

```math
\mathop{\mathrm{Var}}\nolimits_p S\le\frac{1153}{16}c\,\mathbb E_p L.
```

Neither monotonicity of $`S`$ nor independence of $`S`$ and $`L`$ is required. The right side
uses the mean of the random threshold, not its maximum.

The proof uses the freedom to change the biases. Under one constraint $`\mathbb E_q g\le b`$
we can increase $`\mathbb E_q f`$ weakly until the constraint is tight or every bit is pinned
(`exists_isBias_tight_or_pinned`). Indeed, take the path of §19 for $`-f`$ and stop at the
constraint if the endpoint is infeasible. For $`u\ge0`$, assume $`\mathbb E_pY\le a+u`$ and
$`\mathop{\mathrm{Var}}\nolimits_qY\le u^2`$ for all probability biases $`q`$. Take $`g=Y`$, $`b=a+u`$ and
$`f=(Y-a)_+^2-2u(Y-a)_+`$. At a tight point the mean of $`f`$ is at most the variance minus
$`u^2`$; at a pinned point $`f\le0`$. This proves `bernExp_posPart_quad_le_zero`.

For $`c>0`$ and $`L>0`$, apply this test to $`Y=\mathbb E_p S-T_{u^2/c}`$ with $`a=3u/2`$.
The scalar estimate `ThresholdTransfer.integral_kernel` integrates a lower bound for
$`f/u`$ and gives the first inequality. For the second, take $`t>\mathbb E_p L`$. The majorant
$`T_{9t}`$ can differ from $`S`$ only on a set of probability at most $`1/9`$. Cauchy–Schwarz
on this set bounds the square of the difference of the means by $`225ct/16`$. Add the
lower-tail estimate and the variance bound $`9ct`$, then let $`t`$ decrease to the mean.
Positive perturbations of $`c`$ and $`L`$ cover zero values.

## 18. Decision trees, zero covariance, pinned coordinates, and changes of the biases

Modules `BernoulliCube.DecisionTree`, `BernoulliCube.Mixing`, `BernoulliCube.EssentialCoordinates`,
`BernoulliCube.ZeroCovariance`, `BernoulliCube.Pinned`, `BernoulliCube.Biases`,
`BernoulliCube.PinPattern.Basic` and `BernoulliCube.PinPattern.Branches`, with
`BernoulliCube.Tools.Logic.DependsOn`. Percolation uses these results for four terminals
(§9 of its reading guide).

### 18.1 Harris along a decision tree

A *decision tree* reads the coordinates one at a time, each choice depending on
the values read so far. A random set $`S(x)`$ of coordinates is read by a decision tree
(`IsDecisionTree`) when it is a fixed set, or when one coordinate $`i`$ is read first and the rest
is read by one of two decision trees, according to $`x_i`$, neither of which looks at $`i`$. The set
read by a decision tree is a stopping set (`IsDecisionTree.isStoppingSet`, §6).

**Theorem (`IsDecisionTree.bernExp_mul_le`).** Let $`S`$ be read by a decision tree, let
$`p_i\in[0,1]`$, and let $`f,g`$ be increasing. The equivalent covariance statement is
`IsDecisionTree.bernExp_bernCov_le`:

```math
\mathbb{E}_p f \; \mathbb{E}_p g \le \mathbb{E}_p\bigl[\mathbb{E}_p[f \mid S]\; \mathbb{E}_p[g \mid S]\bigr], \qquad
\mathbb{E}_p\bigl[\mathop{\mathrm{Cov}}\nolimits_p(f, g \mid S)\bigr] \le \mathop{\mathrm{Cov}}\nolimits_p(f, g),
```

where $`\mathop{\mathrm{Cov}}\nolimits_p(f, g \mid S)`$ at $`x`$ is the covariance of $`f`$ and $`g`$ with the
coordinates of $`S(x)`$ fixed to their values in $`x`$.

*Proof.* Induction on the tree. At a node that reads $`i`$, with $`\pi = p_i`$ and with $`a_b`$, $`c_b`$ the
means of $`f`$ and $`g`$ on the branch where $`x_i = b`$,

```math
\pi a_1 c_1 + (1 - \pi) a_0 c_0 - \bigl(\pi a_1 + (1 - \pi) a_0\bigr)\bigl(\pi c_1 + (1 - \pi) c_0\bigr) = \pi (1 - \pi)(a_1 - a_0)(c_1 - c_0) \ge 0,
```

because the conditional means of increasing functions are increasing. The second inequality is the
first one subtracted from $`\mathbb{E}_p[fg] = \mathbb{E}_p \mathbb{E}_p[fg \mid S]`$. $`\square`$

In Percolation the exploration of an open cluster is a decision tree, and the theorem gives
Harris' inequality for the conditional means given the explored cluster.

### 18.2 Adaptive exchange of two words

**Theorem (`IsExchangeRule.bernExp_exchange`).** Let $`\omega`$ and $`\eta`$ be
independent words with the biases $`p`$. A reader takes the coordinates one after the other; the choice
of the next one may depend on everything read so far in both words. Before reading the coordinate $`i`$
the reader decides which of the two bits $`\omega_i`$, $`\eta_i`$ goes into a new word $`\zeta`$; the
other one goes into $`\zeta'`$ (`exchange`, `IsExchangeRule`). For every real test function $`F`$
and every real vector $`p`$ the product sums agree:

```math
\mathbb E_{p\otimes p} F(\zeta,\zeta')=\mathbb E_{p\otimes p}F(\omega,\eta).
```

For probability biases this says that the two new words are independent with the original law
(`IsExchangeRule.bernExp_exchange_mul`, `IsExchangeRule.bernExp_exchange_left`).

### 18.3 When does equality hold in Harris?

**Essential coordinates.** A function of finitely many variables takes the same value at two points of a
box that differ only in variables along which it is constant on the box
(`eq_of_mem_pi_of_forall_update_eq`). So a function depends only on the variables at which it can change
(`dependsOn_setOf_exists_update_ne`). On the cube: $`f`$ reads only the coordinates $`i`$ with
$`D_i f \ne 0`$ somewhere (`dependsOn_setOf_coordDeriv_ne_zero`), and an event reads only the
coordinates that can be pivotal for it (`dependsOn_setOf_isPivotal`,
`dependsOn_indicator_setOf_isPivotal`, `coordDeriv_indicator_eq_zero_iff`). On an interval $`[L, U]`$ of
the cube, an event takes the same value at two words of the interval that differ only at coordinates
where it is nowhere pivotal in the interval (`mem_iff_mem_of_not_isPivotal`). Pivotality at $`i`$ does
not depend on $`x_i`$ (`isPivotal_update_self`).

**Theorem (`bernCov_eq_zero_iff_of_monotone`).** For increasing $`f,g`$ with $`0<p_i<1`$ for
every $`i`$, zero covariance means that the functions have no essential coordinate in common:

```math
\mathop{\mathrm{Cov}}\nolimits_p(f,g)=0\quad\Longleftrightarrow\quad
\forall i,\quad D_i f\equiv0\ \text{or}\ D_i g\equiv0.
```

For increasing events $`A,B`$ the criterion (`bernCov_indicator_eq_zero_iff`)
reads: $`\mathop{\mathrm{Cov}}\nolimits_p(\mathbf{1}_A, \mathbf{1}_B) = 0`$ if and only if no
coordinate can be pivotal for both. So two increasing events are independent exactly when they are
decided by two disjoint sets of coordinates (`bernProb_inter_eq_mul_iff_exists_dependsOn`).

*Proof.* If no coordinate is essential for both, $`f`$ and $`g`$ read disjoint sets of coordinates and
are uncorrelated, for every real $`p`$ (`bernCov_eq_zero_of_dependsOn`,
`bernCov_eq_zero_of_forall_coordDeriv`). Conversely, for increasing $`f`$, $`g`$ and biases in $`[0,1]`$,

```math
p_i (1 - p_i)\, I_i(f)\, I_i(g) \le \mathop{\mathrm{Cov}}\nolimits_p(f, g)
```

for every $`i`$ (`mul_influence_mul_influence_le_bernCov`): split the covariance along $`i`$ (§7,
`bernCov_split`) and apply Harris' inequality to the two halves. Under full support an increasing
function that can change at $`i`$ has $`I_i(f) > 0`$ (`influence_pos_iff`), and such a coordinate exists
unless $`f`$ is constant (`exists_influence_pos`); conversely, for all real biases, a nonzero influence
needs a word where $`f`$ changes at $`i`$ (`exists_coordDeriv_ne_zero_of_influence_ne_zero`, and for
events `exists_isPivotal_of_influence_ne_zero`). $`\square`$

### 18.4 What changes on the boundary?

If $`p_i=0`$ and $`f=g=x_i`$, the covariance vanishes although the two functions share an
essential coordinate. Restricting the test to the support gives the following sufficient condition.

**Theorem (`bernExp_mul_of_forall_coordDeriv_support`).** Let $`p_i\in[0,1]`$. For every
$`i`$ with $`0<p_i<1`$, suppose that one of $`D_i f,D_i g`$ vanishes on **all** words of positive
weight. Then, without monotonicity,

```math
\mathbb E_p[fg]=\mathbb E_p f\,\mathbb E_p g.
```

Thus two events are independent if no nondeterministic bit can be pivotal for both on the
support (`bernProb_inter_of_forall_not_isPivotal`). The two pivotal words need not coincide.

**Pinned coordinates.** A coordinate is *deterministic* if $`p_i = 0`$ or $`p_i = 1`$, and a word
*respects* the deterministic coordinates if it is $`0`$ where $`p_i = 0`$ and $`1`$ where $`p_i = 1`$.

A word has nonzero weight exactly when it respects the deterministic coordinates, for all real
biases (`bernWeight_ne_zero_iff`); for biases in $`[0,1]`$ the weight is then positive
(`bernWeight_pos_iff`), and the words of positive weight form the interval between `sureConfig`,
the word that is $`1`$ exactly where $`p_i = 1`$, and the word that is $`1`$ exactly where $`p_i \ne 0`$
(`bernWeight_pos_iff_mem_Icc`).

Two functions that agree on the words that respect the deterministic coordinates have the same
mean, for all real biases (`bernExp_congr_of_pinned`); likewise for events
(`bernProb_congr_of_pinned`). A bound that holds on the words of nonzero weight bounds the mean
(`bernExp_le_of_bernWeight_ne_zero`).

`pin` is the word $`x`$ with the deterministic coordinates set to their values. For biases in
$`[0,1]`$ it has positive weight (`bernWeight_pin_pos`), and pinning is increasing and does not change
expectations (`monotone_pin`, `bernExp_comp_pin`).

If the coordinates outside $`F`$ are deterministic, the means and influences in $`F`$ are those on the cube
of $`F`$, with the other coordinates at their values (`bernExp_eq_bernExp_pinWord`,
`influence_eq_influence_pinWord`, `sum_influence_eq_sum_influence_pinWord`).

Replacing the biases off a set $`S`$ by $`0`$ has the same effect on probabilities as setting the
coordinates off $`S`$ to $`0`$ (`bernProb_piecewise_zero`).

### 18.5 Changing and averaging biases

**Theorem (`bernExp_bernExp_bias`).** For each coordinate choose two real biases
$`\varphi_i(0),\varphi_i(1)`$. Select between them with the corresponding bit of a word
$`\sigma`$ of biases $`q`$. Then for every real function $`g`$,

```math
\mathbb E_q\bigl[\mathbb E_{\varphi(\sigma)}g\bigr]=\mathbb E_{\bar p}g,\qquad
\bar p_i=q_i\varphi_i(1)+(1-q_i)\varphi_i(0).
```

Each coordinate uses its own selector. This is where independence enters: the expectation is
affine in each bias separately, not jointly affine in the vector of biases.

*Selected coordinates (`sum_mul_bernExp_bias`).* Select each coordinate $`j`$ with probability
$`a_j`$, and give it the bias $`\varphi_j(1)`$ if it is selected and $`\varphi_j(0)`$ if not. If
$`f_i`$ does not read $`i`$, then $`\sum_i a_i\, \mathbb{E} f_i`$ at the mean biases is the mean over
the selections of the sum of $`\mathbb{E} f_i`$ over the selected $`i`$.

*One bias.* The influence of $`i`$ does not depend on $`p_i`$ (`influence_update_bias`), and
$`\mathop{\mathrm{Cov}}\nolimits_p(f, g)`$ is a quadratic polynomial in $`p_i`$ with the leading coefficient
$`-I_i(f)\, I_i(g)`$ (`exists_bernCov_update_bias_eq`).

*Relabelling.* Influences are invariant under a relabelling of the coordinates along an equivalence
(`influence_comp_equiv`).

*Fair coins.* For $`p = \tfrac{1}{2}`$ the mean is the average over all words and the probability of
an event is the number of its words over $`2^{\lvert \iota \rvert}`$ (`bernExp_half`, `bernProb_half`).

### 18.6 Random restrictions and their branches

**Pin patterns and random restrictions** (modules `PinPattern.Basic`, `PinPattern.Branches`). A *pin
pattern* $`\pi`$ leaves some coordinates free and fair and pins the others to $`1`$ or $`0`$. Its law is
the product law `pinBias`; `lowerBias` is the same law with the free coordinates open with
probability $`u`$. A random restriction keeps some of the free coordinates and pins the others at
random. The restrictions share the same random choices (`eraseBias`): every coordinate is *erased* with probability
$`\tau`$, and has a fair value, independently.

*Resampling (`bernExp_mul_bernExp_pinOff`).* Keep free a set of coordinates that is chosen without
reading their values, and pin the others to a word that has the fair values on the free set. Given the
pins, this word has the law of the pin pattern so obtained.

*The lower word (`bernExp_lowerWord_fairWord`).* Closing the erased coordinates in the fair word gives
a word of the level $`u = \frac{1 - \tau}{2}`$ on the free coordinates, and the two words have the law
of the monotone coupling of the levels $`u`$ and $`\frac12`$ (§20).

*Branches.* Let a rule $`g`$, which reads only the lower word, sort the coordinates into groups. In
the branch $`j`$ the erased free coordinates of the group $`j`$ stay free, and all others are pinned
to their fair values (`branchChild`). Given the child, the fair word has its law
(`bernExp_mul_bernExp_branchChild`). Summed over the branches, the laws of the children in which a
given free coordinate stays free are $`\tau`$ times the law of $`\pi`$ (`sum_bernExp_branchChild`). If
the group of a free coordinate does not depend on its own value, every branch keeps at most $`\tau m`$
free coordinates on average, where $`m`$ is their number in $`\pi`$
(`bernExp_card_freeCoords_branchChild_le`).

### 18.7 Lower bounds from independent factors

$`-\mathop{\mathrm{Cov}}\nolimits_p(\mathbf{1}_D, \mathbf{1}_{D'}) \le \mathbb{P}_p(D)`$ for biases in $`[0,1]`$
(`neg_bernCov_indicator_le`).

*An independent factor (`bernExp_mul_sub_mul_le_bernCov`).* Let $`j \ge 0`$ read only $`s`$, and let
$`f`$, $`f'`$, $`t`$ read only a set disjoint from $`s`$, with $`f'`$ and $`t`$ increasing and $`f - f'`$ zero
where $`t \ne 1`$. Then for biases in $`[0,1]`$
$`\mathbb{E}_p[j (f - f')]\, (1 - \mathbb{E}_p t) \le \mathop{\mathrm{Cov}}\nolimits_p(f, j t)`$.

An event that does not depend on the coordinate $`i`$ is independent of $`x_i`$:
$`\mathbb{P}_p(\{x_i = 0\} \cap D) = (1 - p_i)\, \mathbb{P}_p(D)`$ (`bernProb_eq_false_inter`). For
probability biases with $`0 \le p_i \le \frac12`$ at least half of its probability is on $`x_i = 0`$
(`bernProb_le_two_mul_bernProb_false_inter`).

## 19. Paths of biases and readings of disjoint coordinates

Module `BernoulliCube.BiasPaths`, with lemmas of `Basic`, `Event`, `Biases`, `Fresh` and `Product`.
Percolation uses these facts to study computability, undecidability and definability of
terminal-partition laws (§10 of its reading guide).

### 19.1 Staying inside an expectation sublevel set

Changing one bias of a vector in $`[0,1]^\iota`$ to a value in $`[0,1]`$ gives a
vector in $`[0,1]^\iota`$ (`IsBias.update`, module `Basic`). An expectation is affine in the bias of one
coordinate: with $`p^{i \to t}`$ the vector $`p`$ with its coordinate $`i`$ set to $`t`$,

```math
\mathbb{E}_{p^{i \to t}} f = (1 - t)\, \mathbb{E}_{p^{i \to 0}} f + t\, \mathbb{E}_{p^{i \to 1}} f
```

for every real vector $`p`$ (`bernExp_update_bias_eq_endpoints`, module `Biases`). So for biases in
$`[0,1]`$ one of the end points $`0`$ and $`1`$ does not increase the expectation
(`exists_bernExp_update_le`). If moving the bias of $`i`$ to some $`c \in [0,1]`$ does not increase it,
the segment from $`p`$ to $`p^{i \to c}`$ stays among the vectors $`q \in [0,1]^\iota`$ with
$`\mathbb{E}_q f \le \varepsilon`$, for every $`\varepsilon \ge \mathbb{E}_p f`$ (`joinedIn_update`).
The *bias vector of a word* $`\omega`$ is $`1`$ where $`\omega`$ is $`1`$ and $`0`$ elsewhere. Its
weight is the point mass at $`\omega`$ (`bernWeight_ite_word`), so the expectation there is
$`f(\omega)`$, and an event has probability $`1`$ or $`0`$ according to whether it contains $`\omega`$
(`bernExp_ite_word`, `bernProb_ite_word`; modules `Basic` and `Event`).

**Theorem (`exists_joinedIn_ite`).** Let $`p\in[0,1]^\iota`$ and $`\mathbb E_p f\le\varepsilon`$
for a real function $`f`$. There are a word $`\omega`$ and a continuous path
$`\gamma:[0,1]\to[0,1]^\iota`$ such that

```math
\gamma(0)=p,\qquad \gamma(1)_i=\omega_i,\qquad
\mathbb E_{\gamma(t)}f\le\varepsilon\quad(0\le t\le1).
```

The conclusion joins each point to *some* vertex. It does not assert that all such vertices
belong to one path component.

*Proof.* Move the coordinates one after the other, each to the end point that does not increase the
expectation, and join the segments. $`\square`$

### 19.2 Independent readings and the cost of disagreement

**Readings of disjoint coordinates.** A function *reads* a set $`D`$ of coordinates if it depends only
on them (`DependsOn`).

**Theorem (`bernExp_prod_of_dependsOn`).** Let $`s`$ be finite and let the real functions
$`f_k`$, $`k\in s`$, read pairwise disjoint sets of coordinates. For every real vector $`p`$,

```math
\mathbb E_p\prod_{k\in s} f_k=\prod_{k\in s}\mathbb E_p f_k.
```

A reading $`z : \{0,1\}^\iota \to \{0,1\}^\kappa`$ whose coordinates read pairwise disjoint sets has the
Bernoulli law with the biases $`q_k = \mathbb{P}_p(z_k = 1)`$ (`bernExp_comp_of_dependsOn`, §4).

**Theorem (`sum_abs_bernProb_sub_le`).** For biases in
$`[0,1]`$ and two functions $`X`$, $`Y`$ of the cube with values in a finite set,

```math
\sum_a \bigl\lvert \mathbb{P}_p(X = a) - \mathbb{P}_p(Y = a) \bigr\rvert \le 2\, \mathbb{P}_p(X \ne Y).
```

For a single value the difference is at most $`\mathbb{P}_p(X \ne Y)`$ (`abs_bernProb_sub_le`), and the
sum of the squares of the differences is at most $`2\, \mathbb{P}_p(X \ne Y)^2`$
(`sum_sq_bernProb_sub_le`).

In Percolation the paths join a law of a network to a point mass inside a coordinate face, the
readings of disjoint coordinates give the presentation of networks without edges between hidden
vertices as independent stars, and the coupling inequality compares such a network with independent
groups of terminals.

## 20. Probe rules, coupled levels, and sequential trials

Modules `BernoulliCube.ProbeRule.Basic`, `ProbeRule.Law`, `ProbeRule.Score`, `ProbeRule.Tilt`,
`ProbeRule.Concentration`, `ProbeRule.Moments`, `Coordinate`, `Jensen`, `Russo`, `Concentration`,
`LowerBias`, `StoppingLaw`, `Levels`, `LevelScores`, `WindowScores`, `Trials`, and
`Tools.Analysis.ExpBounds`. Percolation uses the resulting influence bounds in §11 of its
reading guide.

### 20.1 What a transcript determines

A *probe rule* reads the coordinates of a word one at a time: from the answers
$`(i, x_i)`$ read so far it chooses the next coordinate, never one already read, or it stops
(`ProbeRule`). The first $`k`$ probes with their answers form the *transcript* (`ProbeRule.history`).
Let $`S_k(x)`$ be the set of the first $`k`$ probes (`ProbeRule.prefixSet`), $`J_k = \lvert S_k \rvert`$
their number (`ProbeRule.probeCount`; it is less than $`k`$ if the rule has stopped before), and $`N_k`$
the number of open answers among them (`ProbeRule.openCount`).

Every rule has stopped after $`\lvert \iota \rvert`$ steps (`ProbeRule.next_history_card`).

$`S_k`$ is read by a decision tree, hence is a stopping set (`ProbeRule.isDecisionTree_prefixSet`,
`ProbeRule.isStoppingSet_prefixSet`). The transcript of $`y`$ is that of $`x`$ exactly when $`y`$ agrees
with $`x`$ on $`S_k(x)`$ (`ProbeRule.history_eq_iff`).

The transcript of $`x`$ has the probability
$`\prod_{i \in S_k(x)} \bigl( p_i \text{ if } x_i = 1,\ 1 - p_i \text{ if } x_i = 0 \bigr)`$
(`ProbeRule.bernProb_history_eq`).

A function $`F`$ is *decided by the first $`k`$ probes* if it takes the same value at any two words with
the same transcript of $`k`$ steps.

### 20.2 Fresh answers and orthogonal increments

Let $`a_j`$ be the $`j`$-th answer, at the coordinate $`i_j`$, and
let $`f_j`$ be a function of answers with the mean
$`\bar f_j(i) = p_i f_j(i, 1) + (1 - p_i) f_j(i, 0)`$ over the bit of $`i`$. Steps after the rule has
stopped contribute nothing to a sum. Each answer is fresh given the past, so

```math
\mathbb{E}_p \sum_{j < k} f_j(a_j) = \mathbb{E}_p \sum_{j < k} \bar f_j(i_j)
```

(`ProbeRule.bernExp_sum_answer`). For example $`\mathbb{E}_p N_k = \mathbb{E}_p \sum_{i \in S_k} p_i`$
(`ProbeRule.bernExp_openCount`). If all $`\bar f_j = 0`$, the cross terms vanish:

```math
\mathbb{E}_p \Bigl( \sum_{j < k} f_j(a_j) \Bigr)^2
= \mathbb{E}_p \sum_{j < k} \overline{f_j^2}(i_j)
```

(`ProbeRule.bernExp_sum_answer_sq`). For products let $`g_j \ge 0`$, let the factor of a step after the
rule has stopped be a constant $`c_j`$ with $`0 \le c_j \le \rho_j`$, and let $`\bar g_j(i) \le \rho_j`$ for
every coordinate $`i`$ that the rule reads. Then for biases in $`[0,1]`$ the mean of the product of the
first $`k`$ factors is at most $`\prod_{j < k} \rho_j`$ (`ProbeRule.bernExp_prod_answer_le`). The proofs are
inductions over the first probe (§7, `bernExp_split`).

### 20.3 Azuma and Chernoff bounds for prefixes

**Theorem (`ProbeRule.bernExp_exp_sum_answer_le`).** Let the biases
lie in $`[0,1]`$, and let $`\bar f_j(i) = 0`$ and $`\lvert f_j(i, \cdot) \rvert \le c_j`$ for every coordinate
$`i`$ that the rule reads. Then

```math
\mathbb{E}_p \exp \Bigl( \sum_{j < k} f_j(a_j) \Bigr) \le \exp \Bigl( \tfrac{1}{2} \sum_{j < k} c_j^2 \Bigr).
```

**Theorem (`ProbeRule.bernProb_openCount_lt_le_exp_mul`).** Let the biases
lie in $`[0,1]`$, and let $`p_i \ge u`$ for every coordinate $`i`$ that the rule reads, with $`u \le 1`$. Then for
every real $`s`$ and every $`\xi \ge 0`$

```math
\mathbb{P}_p(J_k = k,\ N_k < s) \le e^{\xi s} \bigl( 1 - u (1 - e^{-\xi}) \bigr)^k .
```

*Proof.* On the event $`e^{\xi (s - N_k)} \ge 1`$. The mean of $`e^{-\xi N_k} \mathbf{1}[J_k = k]`$ is the mean of
a product along the answers, with the factor $`e^{-\xi x_i}`$ of an answer and the factor $`0`$ after the rule
has stopped. The mean of $`e^{-\xi x_i}`$ is $`1 - p_i (1 - e^{-\xi}) \le 1 - u (1 - e^{-\xi})`$. $`\square`$

For $`\xi = 1`$ the bound is $`e^s (1 - u + u/e)^k`$ (`ProbeRule.bernProb_openCount_lt_le`). It is at most
$`\exp \bigl( s - (1 - 1/e) k u \bigr)`$ (`ProbeRule.bernProb_openCount_lt_le_exp`), by $`1 + t \le e^t`$
(`Real.one_sub_add_div_exp_one_pow_le`); this form holds for every real $`u`$, since a rule with $`u > 1`$ reads
no coordinate.

### 20.4 Differentiating a transcript

**Scores.** The *score* of the answer $`(i, x_i)`$ is $`\dfrac{x_i - p_i}{p_i (1 - p_i)}`$ (`probeScore`). It
is centered (`mean_probeScore`) with second moment $`\dfrac{1}{p_i (1 - p_i)}`$ (`mean_probeScore_sq`), and
the influence of $`i`$ is the mean of $`f`$ times the score of $`i`$, for $`p_i \notin \{0, 1\}`$
(`influence_eq_bernExp_mul_probeScore`). Let $`Y_j`$ be the score of the $`j`$-th probe, $`0`$ after the rule
has stopped (`ProbeRule.score`).

**Theorem (`ProbeRule.hasDerivAt_bernExp_eq_score`).** Let $`F`$ be decided by the first $`k`$
probes. For nondegenerate biases the sum of its influences is
$`\mathbb E_p[F\sum_{j<k}Y_j]`$ (`ProbeRule.sum_influence_eq_bernExp_mul_sum_score`). At a
common bias $`u\in(0,1)`$ this gives

```math
\frac{d}{du} \mathbb{E}_u F = \mathbb{E}_u \Bigl[ F \sum_{j < k} Y_j \Bigr].
```

*Proof.* Given the first $`k`$ probes, the score of a coordinate that is not probed has mean $`0`$
(`ProbeRule.influence_eq_bernExp_mul_ite`). $`\square`$

At a common bias $`\mathbb{E}_u \bigl( \sum_{j < k} Y_j \bigr)^2 = \dfrac{\mathbb{E}_u J_k}{u (1 - u)}`$
(`ProbeRule.bernExp_sum_mul_score_sq`, for weighted sums and all biases). For an event $`A`$ decided by
the first $`k`$ probes the theorem of §17 on stopping sets, applied to $`S_k`$, gives

```math
\Bigl\lvert \frac{d}{du} \mathbb{P}_u(A) \Bigr\rvert
\le \sqrt{\frac{\mathbb{P}_u(A)\, \mathbb{E}_u J_k}{u (1 - u)}}
```

(`ProbeRule.abs_deriv_bernProb_le`).

### 20.5 Choosing a level by the mean value theorem

**Russo's formula and the mean value theorem.** At a common bias $`u`$ the derivative of
$`\mathbb{E}_u \Phi`$ is $`\sum_i I_i(\Phi)`$ (`hasDerivAt_bernExp_const`). If $`f_i \le D_i \Phi`$ for every $`i`$
and $`0 \le l < h \le 1`$, then some $`u \in (l, h)`$ has

```math
\sum_i \mathbb{E}_u f_i \le \frac{\mathbb{E}_h \Phi - \mathbb{E}_l \Phi}{h - l}
```

(`exists_mem_Ioo_sum_bernExp_le_slope`; `exists_mem_Ioo_mul_sum_bernProb_le_slope` for events). The
version of Cauchy's mean value theorem compares with a second function $`g`$ of the level: for differentiable
$`g`$ with $`g(l) \le g(h)`$, some $`u \in (l, h)`$ has
$`(g(h) - g(l)) \sum_i \mathbb{E}_u f_i \le (\mathbb{E}_h \Phi - \mathbb{E}_l \Phi)\, g'(u)`$
(`exists_mem_Ioo_mul_sum_bernExp_le`). With $`g(u) = -(c - u)^2`$ and $`h < c \le 1`$ this is

```math
\frac{1}{c - u} \sum_i \mathbb{E}_u f_i \le \frac{2 (\mathbb{E}_h \Phi - \mathbb{E}_l \Phi)}{(c - l)^2 - (c - h)^2}
```

(`exists_mem_Ioo_sum_bernExp_div_le`).

### 20.6 Coupling two levels and resampling the exterior

Let $`0\le p'\le p\le1`$ coordinatewise. Take independent words $`x,y`$ of biases $`p'`$ and
$`t`$, where $`t_i=(p_i-p'_i)/(1-p'_i)`$ if $`p'_i<1`$ and $`t_i=0`$ otherwise (`tiltBias`).
Then $`x\vee y`$ has biases $`p`$ (`bernExp_sup_tiltBias`). In fact the expectation identity
holds for real vectors whenever $`p'_i=1`$ implies $`p_i=1`$.

**Theorem (`bernExp_mono_bias`).** For $`0\le p'\le p\le1`$, every increasing real function
$`F`$ and every increasing event $`A`$ satisfy

```math
\mathbb E_{p'}F\le\mathbb E_pF,\qquad \mathbb P_{p'}(A)\le\mathbb P_p(A).
```

The first inequality follows from $`x\le x\vee y`$; the second is `bernProb_mono_bias`.

A decreasing event that reads only the coordinates in $`S`$ becomes
less probable, or keeps its probability, when the biases on $`S`$ grow, whatever the other biases in $`[0,1]`$ are
(`bernProb_le_of_isLowerSet`). If $`F`$ increases by at most $`K`$ between comparable words, and every increase
from $`x`$ to $`y \ge x`$ needs $`x \in B`$, or $`x \notin C`$ and $`y \in C`$ for an increasing event $`C`$, then

```math
\mathbb{E}_p F - \mathbb{E}_{p'} F \le K \bigl( \mathbb{P}_{p'}(B) + \mathbb{P}_p(C) - \mathbb{P}_{p'}(C) \bigr)
```

(`bernExp_sub_le_of_increment`). For a fixed word $`x`$ and $`y`$ of bias $`q`$ the word $`x \vee y`$ has the bias
$`1`$ where $`x`$ is $`1`$ and $`q`$ elsewhere (`bernExp_comp_sup_left`, module `Product`).

**Mixed laws over a stopping set.** Let $`S`$ be a stopping set. Draw $`x`$ with the biases $`p`$, and draw the
coordinates outside $`S(x)`$ afresh with the biases $`q`$. The word $`\omega`$ so obtained has the weight of the
biases $`p`$ on $`S(\omega)`$ and $`q`$ elsewhere (`IsStoppingSet.bernExp_condOn`). A function decided by the
coordinates in $`S`$ does not see $`q`$ (`IsStoppingSet.bernExp_eq_sum_of_forall`). For independent $`x`$ of bias
$`p`$ and $`y`$ of bias $`q`$, the word equal to $`x`$ on $`S(x)`$ and to $`x \vee y`$ elsewhere has the mixed law with
the biases $`p`$ on $`S`$ and $`1 - (1 - p)(1 - q)`$ off $`S`$ (`IsStoppingSet.bernExp_piecewise_sup`).

### 20.7 The likelihood ratio of a prefix

**Tilted prefixes.** Let $`0 \le p' \le p < 1`$ (`IsLowerBias`). In the monotone coupling the *hybrid word* is
$`x`$ on $`S_k(x)`$ and $`x \vee y`$ elsewhere (`ProbeRule.hybrid`). It has the transcript of $`x`$ for the first $`k`$
steps (`ProbeRule.history_hybrid`). Let $`L_k(\omega)`$ be the product over $`i \in S_k(\omega)`$ of the ratios of
the weights of $`\omega_i`$ under $`p'`$ and $`p`$ (`ProbeRule.lr`).

**Theorem (`ProbeRule.bernExp_hybrid`).** With $`0\le p'\le p<1`$ as above and $`H_k`$ the
hybrid word, for any real function $`F`$,

```math
\mathbb E[F(H_k)]=\mathbb E_p[L_kF].
```

If the first $`k`$ probes decide $`F`$, the left side is $`\mathbb E_{p'} F`$
(`ProbeRule.bernExp_eq_bernExp_lr_mul`). For an integer $`q\ge0`$, suppose $`\rho\ge1`$ bounds
the $`q`$-th moment under $`p`$ of the single-bit ratio at each coordinate the rule can read.
Then $`\mathbb E_p L_k^q\le\rho^k`$ (`ProbeRule.bernExp_lr_pow_le`).

**Theorem (`ProbeRule.bernProb_le_sqrt_pow_mul`).** Under the same bias assumptions let
$`\delta\ge0`$ bound $`(p_i-p'_i)^2/(p_i(1-p_i))`$ on every coordinate the rule can read.
This is the excess of the second moment over one, taken as zero if $`p_i=p'_i=0`$. If the
first $`k`$ probes decide $`A`$, then

```math
\mathbb{P}_{p'}(A) \le \sqrt{(1 + \delta)^k\, \mathbb{P}_p(A)}.
```

For common biases $`0\le u \le q<1`$ with $`q>0`$, a bound $`K`$ for $`1/q`$ and $`1/(1 - q)`$, and $`K (q - u) \le \tfrac{1}{2}`$,

```math
1 - L_k \le (q - u) \sum_{j < k} Y_j + k (q - u)^2 K^2
```

(`ProbeRule.one_sub_lr_le`), by $`-\ln(1 - z) \le z + z^2`$ for $`\lvert z \rvert \le \tfrac{1}{2}`$
(`Real.neg_log_one_sub_le`).

### 20.8 Truncation for rare events

**Truncated comparison.** The square root above is lossy when $`A`$ is rare. Truncate the likelihood ratio at
$`T > 0`$ instead: for $`0 \le f \le 1`$ decided by the first $`k`$ probes,

```math
\mathbb{E}_{p'} f \le T\, \mathbb{E}_p f + T^{-q}\, \mathbb{E}_p L_k^{q+1}
```

(`ProbeRule.bernExp_le_add_div_pow`), since $`L_k f \le T f`$ where $`L_k \le T`$, and
$`L_k f \le L_k^{q+1} / T^q`$ elsewhere. From the bias $`\tfrac12`$ down to $`\tfrac12 - \eta`$ the moments are
$`\mathbb{E}_{1/2} L_k^q \le e^{2 q (q - 1) \eta^2 k}`$ (`ProbeRule.bernExp_lr_pow_le_exp`), by the two-point
inequality $`\tfrac12 (1 + t)^q + \tfrac12 (1 - t)^q \le e^{q (q - 1) t^2 / 2}`$
(`Real.one_add_pow_add_one_sub_pow_le`; by induction on $`q`$, together with the bound $`q t`$ times the right
side for half the difference).

**Theorem (`ProbeRule.bernExp_half_sub_le`).** Let $`0 \le f \le 1`$ be decided by the complete transcript, and let
$`N_k < s`$ on every word on which the rule has not stopped after $`k`$ probes. Then for
$`0 \le \eta \le \tfrac12`$, $`\xi \ge 0`$, $`T > 0`$ and $`q \in \mathbb{N}`$

```math
\mathbb{E}_{1/2 - \eta} f \le T\, \mathbb{E}_{1/2} f
+ e^{\xi s} \bigl( 1 - (\tfrac12 - \eta)(1 - e^{-\xi}) \bigr)^k + T^{-q} e^{2 (q + 1) q \eta^2 k} .
```

*Proof.* Chernoff's inequality bounds the probability that the rule is still active after
$`k`$ probes. On the other words the prefix decides $`f`$, so the truncated comparison applies.
$`\square`$

If the rule starts at $`i`$ and $`f=0`$ when $`x_i=0`$, the last two terms are halved
(`ProbeRule.bernExp_half_sub_le_of_next_nil`). Here the hypothesis on the open count is at
$`k+1`$ probes, not $`k`$: condition on the first answer being open.

### 20.9 Exponential moments and transport to an event

**Theorem (`bernExp_exp_mul_le`).** Suppose $`p_i\in[0,1]`$, $`\mathbb E_pY=0`$ and
$`\lvert Y\rvert\le K`$. Hoeffding's lemma gives, for every real $`z`$,

```math
\mathbb E_p e^{zY}\le e^{z^2K^2/2}.
```

The proof uses Mathlib's sub-Gaussian bound through §9. The next estimate converts a bound on
the whole cube into a bound on an event, with a logarithmic cost in its probability.

**Theorem (`bernExp_indicator_le_of_exp_le`).** Suppose $`p_i\in[0,1]`$ and
$`\mathbb E_p e^{zW}\le e^{z^2\sigma^2/2}`$ for every $`z>0`$. If $`w=\mathbb P_p(A)>0`$, then

```math
\mathbb E_p[W\mathbf1_A]\le w\sqrt{2\sigma^2\ln(1/w)}.
```

*Jensen (`ConvexOn.map_bernExp_le`, `ConcaveOn.le_map_bernExp`).* In particular
$`\mathbb{E}_p f^a \le (\mathbb{E}_p f)^a`$ for $`f \ge 0`$ and $`0 \le a \le 1`$
(`bernExp_rpow_le_rpow`), and $`\mathbb{E}_p \sqrt{f} \le \sqrt{\mathbb{E}_p f}`$
(`bernExp_sqrt_le_sqrt`). The inequality holds for conditional means too
(`ConvexOn.map_bernCondExp_le`).

*One coordinate.* $`\mathbb{E}_p g(x_i) = p_i g(1) + (1 - p_i) g(0)`$, and $`g(x_i)`$ is independent of every
function that does not read $`i`$ (`bernExp_comp_apply`, `bernExp_comp_apply_mul`, for every real $`p`$).

### 20.10 Many levels on one probability space

**Coupled levels.** Let $`0 = \ell_0 \le \ell_1 \le \dots \le \ell_L < 1`$. Take independent bits
$`\xi_{i,k}`$, $`k < L`$, with the biases $`\dfrac{\ell_{k+1} - \ell_k}{1 - \ell_k}`$ (`levelBias`), and let
$`x^{(k)}_i = \max_{j < k} \xi_{i,j}`$ (`levelConfig`). Then $`x^{(0)} \le \dots \le x^{(L)}`$
(`levelConfig_mono`), the word $`x^{(k)}`$ has the law of the common bias $`\ell_k`$ (`bernExp_levelConfig`), and
$`(x^{(a)}, x^{(b)})`$ with $`a \le b`$ has the law of $`(x, x \vee y)`$ for independent $`x`$ of bias $`\ell_a`$ and $`y`$
of bias $`\dfrac{\ell_b - \ell_a}{1 - \ell_a}`$ (`bernExp_levelConfig_two`). The levels of the windows
$`[u_k, v_k]`$, $`k < n`$, below a level $`q`$ are listed by `windowLevels`.

**Scores of a window.** Let $`u = \ell_a < v = \ell_{a+1}`$. The score $`Z_i`$ of the window is $`\dfrac{1}{v - u}`$
if $`i`$ is closed at the level $`u`$ and open at $`v`$, $`-\dfrac{1}{1 - v}`$ if it is closed at $`v`$, and $`0`$ if it is
open at $`u`$ (`levelScore`). For functions $`g_i`$ of $`x^{(a)}`$ let $`H = \sum_i g_i Z_i`$ (`scoreSum`).

For two distinct nondegenerate windows the score sums are orthogonal
(`bernExp_scoreSum_mul_scoreSum`). Within one window the coefficients must ignore their own bits.

**Theorem (`bernExp_scoreSum_sq`).** Suppose $`0\le u<v<1`$ are consecutive levels as above
and each $`g_i`$ depends only on the other coordinates of the lower word. Then

```math
\mathbb{E} H^2 = \Bigl( \frac{1}{v - u} + \frac{1}{1 - v} \Bigr) \sum_i \mathbb{E}_u g_i^2.
```

**Theorem (`bernExp_mul_scoreSum`).** Under the same hypotheses, for any real function $`F`$
of the word at a later level $`q=\ell_b`$ with $`a<b\le L`$,

```math
\mathbb{E}\bigl[ F(x^{(b)})\, H \bigr]
= \frac{1 - q}{1 - v} \sum_i \mathbb{E}\bigl[ g_i(x^{(a)})\, D_i F(x^{(b)}) \bigr].
```

*Proof.* Given every bit except $`\xi_{i,a}`$, the score of $`i`$ has mean $`0`$ (`bernExp_mul_levelScore_eq_zero`). This gives the
orthogonality, removes the products $`g_i Z_i g_j Z_j`$ with $`i \ne j`$, and removes the part
$`F(x^{i \to 0})`$ of $`F(x) = F(x^{i \to 0}) + x_i D_i F(x)`$. In the other part $`x_i Z_i`$ is independent of the
other coordinates and has the mean $`\frac{1 - q}{1 - v}`$. $`\square`$

**Corollary (`sum_mul_sum_bernExp_coordDeriv_le`).** For a set $`A`$ of windows $`[u_a, v_a]`$ below the top level
$`q = \ell_L`$ and functions $`g_{a,i}`$ of $`x^{(a)}`$ that do not read $`i`$,

```math
\sum_{a \in A} \frac{1 - q}{1 - v_a} \sum_i \mathbb{E}\bigl[ g_{a,i}(x^{(a)})\, D_i F(x^{(L)}) \bigr]
\le \mathop{\mathrm{sd}}\nolimits_q F \cdot
\sqrt{\sum_{a \in A} \Bigl( \frac{1}{v_a - u_a} + \frac{1}{1 - v_a} \Bigr) \sum_i \mathbb{E}_{u_a} g_{a,i}^2}.
```

`mul_sum_bernExp_mul_coordDeriv_le_sqrt` is the form for given windows $`[u_k, v_k]`$ below $`q`$, with
$`g \ge 0`$ and an increasing $`F`$ with values in $`[0, 1]`$; then
$`\mathop{\mathrm{sd}}\nolimits_q F \le \frac12`$.

### 20.11 Sequential trials with a loss on success

**Theorem (`sum_bernExp_trials_le`).** Let the biases lie in $`[0,1]`$. For $`k < n`$ let $`Q_k`$
be a stopping set (the history of the trial $`k`$), $`A_k`$ an event (its success), $`0 \le \lambda_k \le \Lambda`$ a
loss, and $`\chi_k \ge 0`$ a selector that is known from the coordinates in $`Q_k`$. Let $`c, e, \theta \ge 0`$, and
suppose that, given every history, $`\mathbb{E}[\mathbf{1}_{A_k} \lambda_k] \le c\, \mathbb{P}(A_k) + e`$ whenever
$`\mathbb{P}(A_k) \ge \theta`$. Then

```math
\sum_{k < n} \mathbb{E}_p[\mathbf{1}_{A_k} \lambda_k \chi_k]
\le c \sum_{k < n} \mathbb{E}_p[\mathbf{1}_{A_k} \chi_k] + (\Lambda \theta + e) \sum_{k < n} \mathbb{E}_p \chi_k.
```

*Proof.* Given a history with $`\mathbb{P}(A_k) < \theta`$ the mean loss on $`A_k`$ is at most $`\Lambda \theta`$. So the
mean loss is at most $`c\, \mathbb{P}(A_k) + \Lambda \theta + e`$ given every history. Multiply by $`\chi_k`$ and take
the mean (`IsStoppingSet.bernExp_mul`). $`\square`$

## 21. Countably many independent bits

Modules `BernoulliCube.CountableMeasure`, `BernoulliCube.CountableIndependence`,
`BernoulliCube.CountableHarris`, `BernoulliCube.LocalModification`, and `BernoulliCube.Replicas`.

### 21.1 Finite cylinders and approximation from inside

In this section the index set $`\iota`$ may be infinite, and the biases $`p_i \in [0,1]`$ are elements of
`unitInterval`. A *configuration* is a point $`\omega \in \{0,1\}^\iota`$. The law of independent bits is the
product measure $`\mathbb{P}_p = \bigotimes_i \mathrm{Ber}(p_i)`$ (`bernMeasure`). That a given bit has a given
value is a measurable event (`measurableSet_setOf_apply_eq`). For finite $`\iota`$ the measure agrees
with §2 (`measureReal_bernMeasure`), and an event that depends only on the coordinates in a finite set
$`F`$ has its probability on the cube $`\{0,1\}^F`$ (`bernMeasure_real_restrict_preimage`).

**Theorem (`tendsto_bernProb_certifying`).** Suppose $`\iota`$ is countable. Let every point
of $`A`$ have a finite certificate (§8). For finite $`F\subseteq\iota`$, let $`A^F`$ consist of
words on $`F`$ **all** of whose extensions lie in $`A`$. Then

```math
\mathbb P_p(A)=\lim_{F\uparrow\iota}\mathbb P_{p|_F}(A^F).
```

The limit is directed by inclusion. It uses certifying words, not projections: a projection
requires only one extension. The finite-certificate hypothesis is equivalent to openness
(`isOpen_iff_exists_certifies`).

### 21.2 Relabelling and independence

All bits in a finite set $`F`$ are $`1`$ with probability $`\prod_{i \in F} p_i`$ and $`0`$ with
probability $`\prod_{i \in F} (1 - p_i)`$ (`bernMeasure_forall_mem`, `bernMeasure_forall_mem_false`).
Those in $`F`$ are $`1`$ and those in a disjoint finite set $`F'`$ are $`0`$ with the product of the
two probabilities (`bernMeasure_forall_mem_inter_forall_mem_false`).

The bits read along an injection $`f : \kappa \to \iota`$ are independent bits with the biases $`p \circ f`$
(`measurePreserving_bernMeasure_comp`). For a bijection this is the invariance of the law under relabelling.

**Theorem (`indepFun_bernMeasure_of_dependsOn`).** On an arbitrary index set, measurable
functions determined by disjoint sets of bits are independent. In particular, for measurable
events $`A,B`$ determined by disjoint sets (`bernMeasure_inter_eq_mul_of_dependsOn`),

```math
\mathbb P_p(A\cap B)=\mathbb P_p(A)\,\mathbb P_p(B).
```

The probability of an event that depends on finitely many bits is a continuous function of the biases
(`continuous_bernMeasure_of_dependsOn`).

Let $`F_1, \dots, F_k`$ be disjoint finite sets of bits with at most $`m`$ elements each, and let every bit be
$`0`$ with probability at most $`q\ge0`$. Then the event that every set contains a closed bit has probability
at most $`(mq)^k`$ (`bernMeasure_biInter_exists_false_le`).

### 21.3 Harris by approximation from outside

**Theorem (`mul_le_bernMeasure_inter`).** Let $`\iota`$ be countable. For increasing
measurable events $`A`$, $`B`$

```math
\mathbb{P}_p(A)\, \mathbb{P}_p(B) \le \mathbb{P}_p(A \cap B).
```

For an increasing and a decreasing event the inequality is reversed, and it holds for two decreasing events
(`bernMeasure_inter_le_mul`, `mul_le_bernMeasure_inter_of_isLowerSet`). For finitely many increasing events,
or finitely many decreasing ones, the probability that all of them occur is at least the product of their
probabilities (`prod_le_bernMeasure_biInter`, `prod_le_bernMeasure_biInter_of_isLowerSet`).

*Proof.* If $`A`$ and $`B`$ are open, both sides are limits of the probabilities on finite cubes, where the
inequality is known (§3). The general case follows by approximation from outside: for every increasing
measurable event $`A`$ and $`\varepsilon > 0`$ there is an open increasing event $`U \supseteq A`$ with
$`\mathbb{P}_p(U \setminus A) < \varepsilon`$ (`IsUpperSet.exists_isOpen_bernMeasure_sdiff_lt`). To find it,
take a compact set $`K`$ in the complement of $`A`$ that has almost the same probability as this complement. The
set of all points below some point of $`K`$ is closed (`IsCompact.isClosed_lowerClosure`), and it does not meet
$`A`$, because $`A`$ is increasing. Its complement is $`U`$. $`\square`$

The approximation works for every finite regular measure on a space with a closed order
(`IsUpperSet.exists_isOpen_measure_sdiff_lt`, module `BernoulliCube.Tools.MeasureTheory.UpperSet`). It
also shows that the probability of an increasing measurable event does not decrease when the biases
increase (`bernMeasure_mono_bias`).

**Theorem (`integral_mul_integral_le_bernMeasure`).** Let $`\iota`$ be countable. Increasing
measurable real functions $`f,g`$ are bounded by their values at the two constant configurations,
so they have moments of all orders (`Monotone.memLp_bernMeasure`). They satisfy

```math
\int f \, d\mathbb{P}_p \int g \, d\mathbb{P}_p \le \int f g \, d\mathbb{P}_p
```

In covariance form this is `covariance_bernMeasure_nonneg`. The proof
integrates the inequality for events over the level sets of $`f`$ and $`g`$.

### 21.4 Disjoint witnesses and local modification

**Theorem (`bernMeasure_boxAll_le_prod`).** On a countable product of bits, for any finite
family of events, without monotonicity or measurability assumptions,

```math
\mathbb P_p\Bigl(\mathop{\square}\nolimits_j A_j\Bigr)\le\prod_j\mathbb P_p(A_j).
```

Here §14 supplies the outer-measure convention and the proof. The two-event and repeated-event
forms are `bernMeasure_box_le_mul` and `bernMeasure_boxPow_le_pow`.

**Theorem (`prod_min_mul_bernMeasure_le`).** On any index set let $`F \subseteq \iota`$ be finite, let $`B`$ be
a measurable event, and let $`A`$ be an event such that every $`\omega \in A`$ can be changed on $`F`$ into a
configuration of $`B`$. Then

```math
\Bigl( \prod_{i \in F} \min(p_i, 1 - p_i) \Bigr) \mathbb{P}_p(A) \le \mathbb{P}_p(B).
```

*Proof.* For a word $`y`$ on $`F`$ let $`B_y`$ be the event that the configuration that is $`y`$ on $`F`$ and $`\omega`$
elsewhere lies in $`B`$. Then $`\mathbb{P}_p(B) = \sum_y \mu_p(y)\, \mathbb{P}_p(B_y)`$
(`sum_bernWeight_mul_bernMeasure`). The events $`B_y`$ cover $`A`$, and every weight $`\mu_p(y)`$ is at least the
product on the left. $`\square`$

For one common bias $`p`$ the factor is $`\min(p, 1 - p)^{\lvert F \rvert}`$ (`pow_min_mul_bernMeasure_le`). In
percolation this principle is known as finite energy. If a modified bit is deterministic, the factor vanishes.

### 21.5 Replicas of a decreasing event

**Theorem (`measureReal_pow_le_of_replicas`).** Let $`\iota`$ be countable. Let
$`W_j`$, for $`j`$ in a finite set $`s \ne \varnothing`$, be increasing measurable events with the same probability
$`\pi > 0`$, let $`Y`$ be the number of those that occur, and let $`\mathop{\mathrm{Var}} Y \le v\, (\mathbb{E} Y)^2`$.
Let $`D`$ be a decreasing measurable event, and let $`\Psi`$ be a finite set. For $`j \in s`$ and $`\psi \in \Psi`$
let $`T_{j,\psi}`$ be a monotone map of the configurations that preserves $`\mathbb{P}_p`$ and satisfies $`T_{j,\psi}^{-1}(W_j)=W_j`$,
such that for every $`\omega \in W_j`$ some $`\psi`$ has $`T_{j,\psi}(\omega) \notin D`$. Then

```math
\mathbb{P}_p(D)^{\lvert \Psi \rvert} \le \lvert \Psi \rvert \sqrt{v}.
```

*Proof.* For a decreasing event $`E`$ put $`c_j(E) = \pi\, \mathbb{P}_p(E) - \mathbb{P}_p(E \cap W_j)`$. By
Harris' inequality $`c_j(E) \ge 0`$, and $`c_j`$ is subadditive on intersections of decreasing events. Let $`E_j`$
be the event that $`T_{j,\psi}(\omega) \in D`$ for all $`\psi`$. It does not meet $`W_j`$, so
$`c_j(E_j) = \pi\, \mathbb{P}_p(E_j) \ge \pi\, \mathbb{P}_p(D)^{\lvert \Psi \rvert}`$ by Harris' inequality
again, and $`c_j(E_j) \le \lvert \Psi \rvert\, c_j(D)`$. The sum of $`c_j(D)`$ over $`j`$ is
$`-\mathop{\mathrm{Cov}}(\mathbf{1}_D, Y) \le \sqrt{\mathop{\mathrm{Var}} Y} \le \sqrt{v}\, \lvert s \rvert \pi`$. Now
sum over $`j`$. $`\square`$

Percolation uses these results for countably many hyperedges and for the lattice $`\mathbb Z^d`$
(§12 of its reading guide).

## 22. General tools

Modules under `BernoulliCube.Tools` that import only Mathlib and do not mention the cube. Those that
belong to one topic are named in their sections: `Order.FourFunctions` (§5), `Order.Layers` (§3),
`Order.Indicator` (§2), `Logic.DependsOn` (§18), `LinearAlgebra` and `Analysis` (§§14–17, 20),
`Probability.PushForward` (§12). The others are used by the libraries that build on this one.

### 22.1 Entropy of a family and its restrictions

**Entropy** (`Tools.Probability.Entropy`, `Tools.Probability.Shearer`). For random variables with
finitely many values on a probability space,
$`H(X) = \sum_s \mathbb{P}(X = s) \ln \frac{1}{\mathbb{P}(X = s)}`$ (`entropy`), and $`H(Y \mid X)`$ is
the mean of the entropies of $`Y`$ under the conditional laws given the values of $`X`$ (`condEntropy`).

*Chain rule.* $`H(X, Y) = H(X) + H(Y \mid X)`$ (`entropy_prodMk`; `entropy_fin` for $`m`$ variables).

*Conditioning lowers entropy.* $`H(Y \mid X) \le H(Y)`$, with equality if and only if $`X`$ and $`Y`$
are independent (`condEntropy_le`, `condEntropy_eq_iff_indepFun`); $`H(Y \mid X) \le H(Y \mid X')`$ if
$`X'`$ is a function of $`X`$ (`condEntropy_anti`). A function of $`X`$ has at most the entropy of
$`X`$ (`entropy_comp_le`).

*The number of values.* If $`X`$ takes at most $`r`$ values, then $`H(X) \le \ln r`$, with equality if
and only if $`X`$ is uniform on a set of $`r`$ values (`entropy_le_log_card`,
`entropy_eq_log_card_iff`).

**Theorem (`mul_entropy_le_sum_entropy`).** Let $`X=(X_i)`$ be a finite family of measurable
finite-valued variables on a probability space. Suppose each index lies in at least $`k`$ of
the finitely many sets $`F_j`$, with $`k\in\mathbb N`$. Shearer's inequality states that

```math
k H(X)\le\sum_j H(X_{F_j}).
```

For complements of singletons this is Han's inequality (`card_sub_one_mul_entropy_le_sum_entropy`).

### 22.2 Relative entropy of joint laws

**Theorem (`klDiv_compProd_eq_add_lintegral`).** Let $`\mu,\nu`$ be finite measures on the first
space and $`K,L`$ Markov kernels into the second. Assume the first space is countable or the
second has a countably generated measurable structure. The Kullback–Leibler divergence obeys

```math
D(\mu\otimes K\Vert\nu\otimes L)=D(\mu\Vert\nu)+\int D(K_x\Vert L_x)\,d\mu(x).
```

The integral uses the **first** marginal $`\mu`$. For a finite first space it is a sum
(`klDiv_compProd_eq_add_sum`, `Tools.Probability.KLChainRule`).

### 22.3 Fair steps and second moments on rare sets

**Theorem (`integral_exp_mul_sum_le_of_condExp_eq_zero`).** Let $`X_r`$ be measurable real
variables on a probability space, with $`\lvert X_r\rvert\le1`$ almost surely. For each $`r`$ let
a sub-$`\sigma`$-algebra make all earlier variables measurable and give $`X_r`$ conditional mean
zero. For real $`b_r,z`$ and $`n\ge0`$,

```math
\mathbb{E} \exp \Bigl( z \sum_{r < n} b_r X_r \Bigr) \le \exp \Bigl( \frac{z^2}{2} \sum_{r < n} b_r^2 \Bigr)
```

This is Azuma–Hoeffding in `Tools.Probability.FairSteps`; `hasSubgaussianMGF_sum_mul_of_condExp_eq_zero`
states the sub-Gaussian form.

**Theorem (`MeasureTheory.setIntegral_sq_le_of_tail`).** For a finite measure $`\mu`$ and $`B>0`$,
suppose $`\mu(\lvert X\rvert\ge u)\le4e^{-u/B}`$ for all $`u\ge0`$. On every set $`A`$ of measure
$`q\le1`$,

```math
\int_A X^2\,d\mu\le B^2 q\,(3-\ln q)^2.
```

At $`q=0`$ the bound is zero. With a free cutoff $`l\ge0`$, `Tools.Probability.TailMoment` gives
$`B^2 (l^2 \mu(A) + 8 (l + 1) e^{-l})`$ (`MeasureTheory.setIntegral_sq_le_add_of_tail`).

### 22.4 Two ways to take limits

**Theorem (`tendsto_div_iInf_of_subadditive`).** For a real sequence with $`u_{m+n}\le u_m+u_n`$
for all $`m,n\ge1`$, Fekete's lemma (`Tools.Analysis.Fekete`) gives

```math
\lim_{n\to\infty}\frac{u_n}{n}=\inf_{m\ge1}\frac{u_m}{m}
```

in the extended reals, even when the infimum is $`-\infty`$.

**Theorem (`exists_subseq_tendsto_integral`).** Let $`X_n`$ be almost everywhere measurable
random points of a compact metrizable space with its Borel sets. The probability spaces may
vary with $`n`$. There are a strictly increasing sequence $`n_j`$ and a probability law $`\nu`$
such that for every continuous real function $`H`$,

```math
\lim_{j\to\infty}\mathbb E[H(X_{n_j})]=\int H\,d\nu.
```

The same subsequence works for all test functions (`Tools.Probability.LimitLaws`).
