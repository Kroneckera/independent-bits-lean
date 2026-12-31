# Reading Guide: Percolation

This guide explains the mathematics of the library, section by section, with the Lean name of each
statement in parentheses. Most of §§1–11 concern Bernoulli percolation on a finite network:
hyperedges (edges, or vertices in site percolation) are open independently of each other, and the
objects of study are the clusters that they form and the random partition that the clusters induce
on a few marked vertices, the *terminals*. Sections 10.12–10.18 and Chapter 12 also study bond
percolation on $`\mathbb Z^d`$.

Every theorem with a Lean name is proved without `sorry`. The proofs are in `src/`, except for the
following names.

- The names of §6.1, §6.5, and §6.6, those with the prefix `BernoulliCube`, and a few others that
  are marked in the text are in `BernoulliCube`.
- Names with the prefix `PosetLaws` are in `PosetLaws`, those with the prefix `Tarski` in
  `Tarski`, those with the prefix `Mrdp` in `Mrdp`, and `ComputableRealOn` and its lemmas
  in `ComputableAnalysis`.

## Where to start

| Section | Subject | Main theorems |
|---|---|---|
| 1 | The structure of the library, conventions, and tools that do not mention networks. | `Setoid.comap_iSup_map`, `Markov.neumannPotential_sub_mulVec`, `pow_succ_le_pow_of_logConcave` |
| 2 | Hyperedge, bond, and site networks, their clusters, and the fresh exterior. | `Network.bernExp_cluster_fresh`, `Network.clusterExec_eq_cluster`, `Network.certifies_cluster_eq_of_exploredEdges` |
| 3 | Laws of terminal partitions. | `siteLaws_eq_hyperLaws`, `lawJoin_mem_bondClosure`, `hyperLaws_subset_finiteImageLaws` |
| 4 | Monotone elimination, normal forms, and Kozma–Nitzan gluing. | `covarianceTransfer`, `externalRepresentation`, `clusterNormalForm`, `kozmaNitzan` |
| 5 | Two-set peeling, the `BHK06` inequalities, the covariance cap, regeneration, and path comparison. | `bhkTwoSet`, `bhkRepulsion`, `covarianceCap`, `regenerationContraction`, `hyperedgePathComparison` |
| 6 | Disjoint occurrence: Reimer's inequality, disjoint paths, even clusters, the Loomis–Whitney inequality, counterexamples, and Menger's theorem. | `reimer`, `gladkovConjecture`, `evenClustersHafnian`, `boxPowLoomisWhitney` |
| 7 | Three terminals: isolation and reverse Harris inequalities, the root covariance, the star ratio, entropy bounds and the entropy constant, the region of laws with its floor and roof, the closure gap, and the counterexample to the bunkbed conjecture. | `rootCovariance`, `entropyConstantBounds`, `floor_and_roof`, `bunkbed_conjecture_false` |
| 8 | Marked clusters, capped mergers, top masses, crossing rates, merger Poincaré, the annealed four-point bound, exponential clocks and Aldous's Conjecture 3.2. | `topMassVariance`, `giantTightness`, `annealedFourPoint`, `aldousCorrected` |
| 9 | Four terminals: two independent copies and stages, the near-miss bound, pivotal edges and zero covariance, few random edges, two outer clusters, the bound by one terminal, the transfer from influences to the four-point inequality, the doubled ladder, and the random-cluster model. | `fourPointPowerRate`, `fourPointRateLowerBound`, `hyperedgeFourPointFails` |
| 10 | Computable compactness, decision procedures, integer registers, polynomial and quadratic reductions for hub, bond and site laws and their pair matrices, and lattice inequalities. | `lawSpacesComputablyCompact`, `hubQuadraticUndecidable`, `bondPairQuadraticUndecidable`, `sitePairQuadraticUndecidable`, `pairValidityUndecidable`, `bondIntegersDefinable` |
| 11 | Explicit and power bounds for influences, operational clocks, upper and lower bounds for the bond exponent, and series-parallel networks. | `influencePowerSaving`, `explicitInfluenceBound`, `bondInfluenceNorm`, `bondInfluenceLowerBound` |
| 12 | Percolation on $`\mathbb Z^d`$: Harris' inequality and the van den Berg–Kesten inequality on countable networks, bounds for the critical bias, sharpness of the phase transition, the correlation length, the mean number of clusters, the nearest-neighbour gap, the Peierls argument, the detour inequality, the renewal structure below criticality with the smoothness of the tilted two-point function and Ornstein–Zernike decay in all directions, the continuity of the phase transition, and a test of the phase by inequalities between connection probabilities. | `sharpPhaseTransition`, `nearestNeighbourMaximum`, `ornsteinZernikeAllDirections`, `continuousPhaseTransition`, `phaseByPairInequalities` |

Sections 1–3 list foundational library theorems; the later rows list headline theorems.
Where applicable, theorem names omit the `Percolation` namespace.

**How to read.** §1.2, §1.3, §2.1–§2.3, and §3.1 fix the notation of the whole guide. The other
tools of §1 can wait until a later section refers to them: §1.4 is used in §4.2, §1.5 in §5.4,
§1.6–§1.8 in §6, §1.9 in §8 and §11.6, §1.10 in §7, §1.11–§1.13, §1.15, and §1.16 in §12, and §1.13
and §1.14 in §10.13. §12 can be read after §1.2 and §2.1; it refers to single facts of other
sections where it needs them. §§10.12–10.18 use §12. The table in §1.1 shows which chapters
build on which. The main theorems, called *headline statements*, are listed in the tables of §5.5,
§6.7, §7.9, §8.8, §9.9, §10.10, §11.1, and §12.16.

[`CONTENTS.md`](../CONTENTS.md) lists the modules with their main declarations.

**Trust base.** To check a headline theorem, start with its statement, then check its axioms and
compare it with the theorem proved by the library.

1. **The statement.** The `Statements.lean` modules define most headline propositions without
   importing their proofs. `PercolationChallenge.lean` restates the headlines with `sorry` in
   place of their proofs. Its docstring identifies the definitions it imports as the trust base.

2. **The axioms.** `scripts/PrintAxioms.lean` lists the axioms used by the headline theorems.
   The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

3. **The comparison.** `comparator.json` (`comparator-percolation.json` in the unified
   `independent-bits-lean` package) tells Comparator to check the 84 headline theorems against
   the challenge statements and enforce the axiom list.

## 1. Overview, Architecture, and Layer 0 Tools

### 1.1 Layers

All modules lie under `Percolation/`, in one folder for each branch of the library. The last column
says what a branch builds on besides Mathlib; the sibling libraries are abbreviated as BC
(`BernoulliCube`) and FS (`PosetLaws`).

| Layer | Folder | Sections | Builds on |
|---|---|---|---|
| 0. Tools | `Tools` | §1.3–§1.16, others where they are used | single lemmas of BC, FS, and `Tarski` |
| 1. Networks | `Network` | §2; §12.1–§12.3, §12.10 for infinite networks; others where they are used | `Tools`, BC |
| 2. Laws | `Law` | §3 | `Network`, BC, FS |
| 3. Elimination | `Elimination` | §4, §5 | `Tools`, `Network`, BC |
| 3. Path comparison | `PathComparison` | §5.6 | `Tools`, `Network`, `Elimination` (§5.2), BC |
| 3. Disjoint occurrence | `DisjointOccurrence` | §6 | `Tools`, `Network`, BC |
| 3. Three terminals | `ThreePoint` | §7 | `Tools`, `Network`, `Law`, `Elimination`, BC, FS |
| 3. Bunk beds | `Bunkbed` | §7.10 | `Tools`, `Network`, `Elimination` (§5.2), `ThreePoint` (§7.6), BC |
| 3. Largest clusters | `Giant` | §8 | `Tools`, `Network`, Menger's theorem (§6.8), threshold transfer in BC |
| 3. Four terminals | `FourPoint` | §9 | `Tools`, `Network`, `Law`, the entropy bound (§7.6), resampling (§4.7), `ClusterCount` (§9.10), BC |
| 3. Influences | `Influence` | §11 | `Tools`, `Network`, `FourPoint`, `Giant/CrossingRate` (§8.5), BC |
| 3. Sharpness | `Sharpness` | §12.4 | `Network`, BC |
| 3. Lattice | `Lattice` | §12, §10.13 (clocks) | `Tools`, `Network`, `Law`, `Sharpness` (§12.4), `PathComparison` (§12.15), `ClusterCount` (§12.16), BC |
| 3. Mean number of clusters | `ClusterCount` | §12.7, §12.8 | `Tools`, `Network`, `Lattice` (§12.8), BC |
| 4. Undecidability | `Undecidability` | §10 | `Tools`, `Network`, `Law`, `ThreePoint`, `FourPoint`, `Influence`, `Lattice` (§§10.12–10.18), all sibling libraries |

From `ThreePoint` the undecidability chapter uses the entropy bound with the binary cascade
(`ThreePoint/Entropy/Basic`, `ThreePoint/Entropy/Cascade`) and the description of the laws of three
terminals (`ThreePoint/Laws/ImageLaws`, `ThreePoint/Laws/SiteLaws`); from `FourPoint` only the
definitions; and from `Influence` the explicit influence bound and the power saving.

Imports between modules have no cycles, but some of them go against the numbering of the layers.

- `Network/Measure`, `Network/EdgeInduction`, and `Network/CompleteGraph` import `Law/Basic`: they
  compare the law of the terminal partition with a Mathlib measure, compute it along one edge, and
  compute it for complete graphs.
- `Law/HyperedgeRank` imports `Elimination/ResampleProtected`, and `Law/Separation` imports
  `Elimination/BHK`, because their proofs resample clusters and use the repulsion of separated
  clusters. `Law/SeparatedTerminals` imports `ThreePoint/Defs`, the definitions of §7.
- `PathComparison/FairTreeMeans` imports `ThreePoint/ReverseHarris/Sharp`, for the probability that
  the root of the binary tree is joined to a leaf (§7.3).

**Statements and proofs.** The headline statements are the main unconditional results of the
chapters and the counterexamples that show their limits. Most of them are propositions
(`def … : Prop`) in a module `Statements`, which imports only definitions. The theorem that proves
such a proposition has the same name in small letters at the beginning, such as `bhkTwoSet` for
`BHKTwoSet`. Most of these theorems are in the module `Main` next to `Statements`, the others in the
module that contains the proof; `InfluencePowerSaving` and `FourPointPowerRate` are proved in
`Influence/Main` (§11), and `LawSpacesComputablyCompact` in
`Undecidability/Compactness/ExplicitLaws` (§10.3). `PercolationChallenge.lean` repeats all headline
statements without proofs for the Comparator check. Intermediate steps, special cases, and weaker
bounds are ordinary library theorems; the text under each table names them.

### 1.2 Conventions

- **Names.** Declarations live in the namespace `Percolation`, which is omitted below. The lemmas on
  partitions extend Mathlib's namespace `Setoid`.
- **Bernoulli products.** Expectations, probabilities, and covariances on the cube $`\{0, 1\}^E`$, $`E`$
  finite, come from the library `BernoulliCube`. With the weights
  $`\mu_p(\omega) = \prod_{\omega(e) = 1} p_e \prod_{\omega(e) = 0} (1 - p_e)`$ they are
  $`E_p[f] = \sum_\omega \mu_p(\omega) f(\omega)`$ (`bernExp p f`), $`P_p(A) = E_p[\mathbf{1}_A]`$
  (`bernProb p A`), and $`\mathop{\mathrm{Cov}}\nolimits_p(f, g) = E_p[fg] - E_p[f] E_p[g]`$ (`bernCov p f g`).
  The index $`p`$ is often omitted, and $`E[f; A] = E[f \mathbf{1}_A]`$. These are finite sums, so there
  are no measurability conditions. For countably many independent hyperedges (§6.3, §12)
  probabilities refer to Mathlib's product measure `Measure.infinitePi`; for Bernoulli products it
  is called `bernMeasure` (§12.2).
- **Biases.** The parameter $`p`$ is a real vector. The hypothesis $`p \in [0, 1]^E`$ is `IsBias p`, and
  the endpoints $`0`$ and $`1`$ are always included. Identities that are polynomial in $`p`$ are stated
  without it.
- **No division.** An inequality for a law conditioned on an event of probability $`q`$ is stated
  after multiplication by a power of $`q`$. It then holds for $`q = 0`$ as well.
- **Order.** Configurations are ordered coordinatewise. A set that contains with a point every
  larger one is an *up-set* (Mathlib's `IsUpperSet`), and a set that contains with a point every
  smaller one is a *lower set*. An up-set of configurations is called an *increasing event*.
- **Reading.** A function *reads only* the coordinates in $`R`$, or *depends only* on them, if it has
  the same value at any two points that agree on $`R`$ (Mathlib's `DependsOn`).
- **Logarithms** are natural.

The library uses the following results of `BernoulliCube`: Harris' inequality
$`\mathop{\mathrm{Cov}}\nolimits_p(f, g) \ge 0`$ for nondecreasing $`f, g`$ (`bernCov_nonneg`), the Cauchy–Schwarz
inequality (`bernExp_mul_sq_le`), averaging over one coordinate (`bernExp_split`), the
fresh-exterior identity for an exploration (`bernExp_fresh`), certificates of events (`Certifies`),
and the comparison with integrals (`bernExp_eq_integral`). The results on disjoint occurrence are
listed in §6. §8 also uses the Efron–Stein inequality (`bernCov_self_le_sum_closed`) and the Poisson
form of independent occupied cells (`hasSum_poissonOccupancy`).

### 1.3 The lattice of partitions

Modules `Tools/Order/SetoidLattice` and, for gluing, `Tools/Order/SetoidGluing`.

A partition of $`V`$ is an equivalence relation `r : Setoid V`. Partitions are ordered by coarsening:
$`r \le s`$ when $`r(x, y)`$ implies $`s(x, y)`$. The finest partition $`\bot`$ has only singletons, the
coarsest $`\top`$ has one block, and the join $`r \sqcup s`$ is the finest partition coarser than both.
(Between sets, $`\sqcup`$ is the disjoint union.) A map $`f : T \to V`$ pulls a partition $`r`$ of $`V`$
back to its *trace* `r.comap f` on $`T`$, in which $`x`$ and $`y`$ are equivalent when $`r(f(x), f(y))`$. In
the other direction, the *image* `r.map f` of a partition $`r`$ of $`T`$ is the finest partition of $`V`$
that joins $`f(x)`$ and $`f(y)`$ whenever $`r(x, y)`$.

- **Blocks.** $`\mathrm{block}(S)`$ has the block $`S`$ and singletons outside $`S`$ (`Setoid.block`), and
  $`\mathrm{block}(S) \le r`$ exactly when $`r`$ joins all points of $`S`$ (`Setoid.block_le_iff`). The
  partition generated by joining the points of each set of a family is the supremum of the blocks
  (`Setoid.eqvGen_exists_mem_eq_iSup_block`). If $`S \cap S' \ne \varnothing`$, then
  $`\mathrm{block}(S) \sqcup \mathrm{block}(S') = \mathrm{block}(S \cup S')`$
  (`Setoid.block_sup_block_of_nonempty_inter`). Joining a block,
  $`(r \sqcup \mathrm{block}(S))(a, b)`$ holds exactly when $`r(a, b)`$ holds or both $`a`$ and $`b`$ are
  $`r`$-equivalent to points of $`S`$ (`Setoid.sup_block_iff`). For $`S = \{x, y\}`$ this is the merger of
  the classes of $`x`$ and $`y`$ (`Setoid.sup_block_pair_iff`): after it, $`a`$ and $`b`$ are equivalent
  when $`r(a, b)`$, or $`r(a, x)`$ and $`r(y, b)`$, or $`r(a, y)`$ and $`r(x, b)`$
  (`Setoid.sup_block_pair_iff'`). The partitions below $`\mathrm{block}\{x, y\}`$ are $`\bot`$ and the
  block itself (`Setoid.le_block_pair_iff`).
- **Contraction.** For $`f : V \to W`$ the image satisfies
  $`(r.\mathrm{map}\, f).\mathrm{comap}\, f = r \sqcup \ker f`$, where $`\ker f`$ joins the points with
  the same value of $`f`$ (`Setoid.comap_map_eq_sup_ker`). Images commute with joins
  (`Setoid.map_sup`, `Setoid.map_iSup`).
- **Prescribed trace.** If $`J`$ is coarser than the trace of $`r`$ along $`f : T \to V`$, then
  $`r \sqcup J.\mathrm{map}\, f`$ has the trace $`J`$ (`Setoid.comap_sup_map_of_comap_le`).
- **Gluing.** `Setoid.glue r s` glues partitions of $`T \sqcup A`$ and $`T \sqcup B`$ along $`T`$.
  Its trace on $`T`$ is the join of the two traces (`Setoid.comap_inl_glue`). Gluing is commutative
  and associative up to relabelling (`Setoid.map_swap_glue`, `Setoid.map_sumAssoc_glue`). More
  generally, if any number of pieces meet only in the points of a set $`B`$, the trace on $`B`$ of
  the join of all pieces is the join of their traces (`Setoid.comap_iSup_map`).
- **Finiteness.** A finite type has finitely many partitions (`Setoid.instFinite`). A type with two
  different points has two different partitions (`Setoid.instNontrivial`), and on at most two points
  every partition is $`\bot`$ or $`\top`$ (`Setoid.eq_bot_or_eq_top_of_card_le_two`). The instances
  `Fintype`, `DecidableEq`, and the discrete `MeasurableSpace` on `Setoid V` are scoped in
  `Percolation.Partitions`.

### 1.4 Oscillation of a Markov kernel and the Poisson equation

Module `Tools/Markov/Oscillation`.

Let $`X`$ be finite and let $`T \in \mathbb{R}^{X \times X}`$ be a stochastic matrix
(`Matrix.rowStochastic`), with $`(Tf)(x) = \sum_y T(x, y) f(y)`$ (Mathlib's `T *ᵥ f`). Suppose
$`T(x, z_0) \ge \varepsilon`$ for one state $`z_0`$ and all $`x`$.

- **Contraction.** If $`g(x) - g(y) \le c`$ for all $`x, y`$, then
  $`(Tg)(x) - (Tg)(y) \le (1 - \varepsilon) c`$ (`Markov.osc_le`). After $`n`$ steps the factor is
  $`(1 - \varepsilon)^n`$ (`Markov.abs_pow_mulVec_sub_le`). For $`\varepsilon > 0`$ the functions
  $`T^n f`$ converge to a constant (`Markov.exists_tendsto_pow_mulVec`).
- **Potential.** For $`\varepsilon > 0`$ the series
  $`h(x) = \sum_{n \ge 0} \bigl(T^n f(x) - T^n f(z_0)\bigr)`$ converges (`Markov.neumannPotential`,
  `Markov.summable_neumannPotential`), and $`h(z_0) = 0`$ (`Markov.neumannPotential_self`).
- **Poisson equation.** If $`\pi`$ has total mass one and is invariant under $`T`$, that is
  $`\pi T = \pi`$ (`π ᵥ* T = π`), then

  $$h - Th = f - \sum_y \pi(y) f(y)$$

  (`Markov.neumannPotential_sub_mulVec`).
- **Monotonicity.** Let $`X`$ be preordered, let $`T`$ preserve monotone functions, and let $`f`$ be
  monotone. Then $`h`$ is monotone (`Markov.neumannPotential_mono`), and $`h \ge 0`$ above $`z_0`$
  (`Markov.neumannPotential_nonneg`).

### 1.5 Quadratic contraction under regeneration

Module `Tools/Markov/L2Contraction`.

Let $`T \in \mathbb{R}^{X \times X}`$ be a matrix whose rows have sum one, let $`\pi`$ be a probability
vector with $`\pi T = \pi`$, and suppose $`T(x, y) \ge q\, \pi(y)`$ for all $`x, y`$. If
$`\sum_x \pi(x) f(x) = 0`$, then

```math
\sum_x \pi(x) f(x) (Tf)(x) \le (1 - q) \sum_x \pi(x) f(x)^2
```

(`Markov.sum_mul_mul_mulVec_le`). Neither reversibility of $`T`$ nor nonnegativity of its entries is
assumed.

### 1.6 The rank of independent elements of a matroid

Modules `Tools/Matroid/RankFunction`, `Tools/Matroid/RankTail`, `Tools/Matroid/MatroidRank`, and,
for quadratic forms, `Tools/LinearAlgebra/ReverseCauchySchwarz` and
`Tools/LinearAlgebra/LorentzianFunction`.

A *rank function* on a set $`E`$ assigns to every finite $`A \subseteq E`$ a number
$`\mathop{\mathrm{rk}}(A) \in \mathbb{N}`$ such that $`\mathop{\mathrm{rk}}(\varnothing) = 0`$,
$`\mathop{\mathrm{rk}}`$ is nondecreasing, one more element raises it by at most one, and

```math
\mathop{\mathrm{rk}}(A \cup B) + \mathop{\mathrm{rk}}(A \cap B) \le
\mathop{\mathrm{rk}}(A) + \mathop{\mathrm{rk}}(B)
```

(`RankFunction`). The rank of a matroid and the dimension of the span of a finite set of vectors are
rank functions (`RankFunction.ofMatroid`, `RankFunction.ofSpan`).

**Theorem (`RankFunction.tail_mul_tail_le_sq`).** Let $`X_1, \dots, X_n`$ be independent random
elements of $`E`$, each with finitely many values, and let
$`a_k = P(\mathop{\mathrm{rk}}\{X_1, \dots, X_n\} \ge k)`$. Then for all $`k \ge 0`$

```math
a_k\, a_{k+2} \le a_{k+1}^2.
```

The laws of the $`X_i`$ may differ. The theorem holds for every Mathlib matroid
(`eRk_tail_mul_tail_le_sq`; headline statement `RankTailLogConcave`) and for the rank of a random
matrix with independent columns over any field (`finrank_span_tail_mul_tail_le_sq`).

The proof uses quadratic forms with a sign condition. A real matrix $`H`$ satisfies the *reverse
Cauchy–Schwarz inequality* (`ReverseCauchySchwarz`) if for all vectors $`x, z`$

```math
x^{\mathsf T} H x > 0 \implies (z^{\mathsf T} H z)(x^{\mathsf T} H x) \le (z^{\mathsf T} H x)^2.
```

A symmetric $`H`$ has this property exactly when its form is nonpositive on some hyperplane
(`ReverseCauchySchwarz.iff_exists_nonpos_of_orthogonal`), and the property passes to limits
(`ReverseCauchySchwarz.of_tendsto`).

Let $`F`$ be a finite set. From here on $`A`$ is a finite multiset of elements of $`F`$, and
$`A + \{x, y\}`$ is $`A`$ with $`x`$ and $`y`$ added. A function $`c`$ on these multisets is *Lorentzian*
(`IsLorentzian`) if $`c > 0`$ and, for every $`A`$, the matrix $`(c(A + \{x, y\}))_{x, y \in F}`$
satisfies the reverse Cauchy–Schwarz inequality.

*Step 1: averages of Lorentzian functions are Lorentzian.* Let $`c`$ be Lorentzian, and let the
weights $`v_e \ge 0`$, $`e \in F`$, be not all zero. Then $`A \mapsto \sum_e v_e\, c(A + \{e\})`$ is
Lorentzian (`IsLorentzian.sum_cons`). By iteration the same holds for the mean of
$`c(A + \{Y_1, \dots, Y_n\})`$ over independent random elements $`Y_i`$ of $`F`$ (`IsLorentzian.sum_pi`).

Weights with zeros are limits of positive weights, so we may assume $`v > 0`$. For fixed $`A`$ let $`T_e`$
be the matrix with the entries $`T_e(x, y) = c(A + \{e, x, y\})`$. The claim is that
$`H = \sum_e v_e T_e`$ satisfies the reverse Cauchy–Schwarz inequality if every $`T_e`$ does
(`ReverseCauchySchwarz.sum_smul`).

- The number $`T_e(x, y)`$ is symmetric in $`e, x, y`$. So $`T_e v`$ is the column $`e`$ of $`H`$, and
  $`z^{\mathsf T} T_e v = (Hz)_e`$ for every $`z`$. The inequality for $`T_e`$ with $`x = v`$ reads
  $`(z^{\mathsf T} T_e z)\,(Hv)_e \le (Hz)_e^2`$. Multiply it by $`v_e / (Hv)_e`$ and sum over $`e`$:

  $$z^{\mathsf T} H z \le \sum_e \frac{v_e}{(Hv)_ e}\thinspace (Hz)_ e^2.$$

- Let $`d_e = \sqrt{v_e / (Hv)_e}`$ and $`S(x, y) = d_x H(x, y) d_y`$. Then $`S`$ is symmetric with
  positive entries, it fixes the positive vector $`u = (v_e / d_e)_e`$, and the last inequality says
  $`z^{\mathsf T} S z \le \lVert Sz \rVert^2`$ for all $`z`$.
- The formula

  $$\lVert z \rVert^2 - z^{\mathsf T} S z = \frac{1}{2} \sum_{x, y} S(x, y)\thinspace u_x u_y \Bigl(\frac{z_x}{u_x} - \frac{z_y}{u_y}\Bigr)^2$$

  shows that $`z^{\mathsf T} S z < \lVert z \rVert^2`$ for every $`z \ne 0`$ orthogonal to $`u`$
  (`dotProduct_mulVec_lt_of_orthogonal`). So an eigenvalue $`\lambda`$ of $`S`$ with an eigenvector
  orthogonal to $`u`$ satisfies $`\lambda < 1`$ and $`\lambda \le \lambda^2`$, that is $`\lambda \le 0`$.
  The form of $`S`$ is therefore nonpositive on the hyperplane orthogonal to $`u`$
  (`dotProduct_mulVec_nonpos_of_orthogonal`). The forms of $`S`$ and $`H`$ differ by the change of
  coordinates $`z_e \mapsto d_e z_e`$, so the form of $`H`$ is nonpositive on a hyperplane too
  (`ReverseCauchySchwarz.of_le_sum_sq`). The Perron–Frobenius theorem is not needed.

*Step 2: powers of a corank are Lorentzian.* Let $`D`$ be a function on multisets with values in
$`\mathbb{N}`$. Suppose that adding an element lowers $`D`$ by $`0`$ or $`1`$, and that
$`D(A + \{x\}) + D(A + \{y\}) \le D(A + \{x, y\}) + D(A)`$. Then $`q^D`$ is Lorentzian for $`0 < q \le 1`$
(`isLorentzian_pow_corank`).

Fix $`A`$ and let $`m = D(A)`$. Call $`x`$ and $`y`$ *parallel*, $`x \sim y`$, if $`D`$ equals $`m - 1`$ at
$`A + \{x\}`$, $`A + \{y\}`$, and $`A + \{x, y\}`$. This relation is symmetric and transitive. The
hypotheses on $`D`$ give, for $`m \ge 1`$,

```math
q^m\, q^{D(A + \{x, y\})} = q^{D(A + \{x\})}\, q^{D(A + \{y\})} - \kappa\, \mathbf{1}\{x \sim y\}, \qquad \kappa = q^{2(m - 1)} (1 - q) \ge 0
```

(`pow_corank_mul_pow_corank_cons_cons`). On the hyperplane $`\sum_x q^{D(A + \{x\})} z_x = 0`$ the
form of the matrix $`(q^m q^{D(A + \{x, y\})})_{x, y}`$ is therefore
$`-\kappa \sum_C \bigl(\sum_{x \in C} z_x\bigr)^2 \le 0`$, where $`C`$ runs over the classes of parallel
elements. If $`m = 0`$, no elements are parallel, and the same holds with $`\kappa = 0`$.

*Step 3: a loop and a generic element.* Fix $`k`$. Let $`F`$ consist of the values of the $`X_i`$ and of
two additional elements: a *loop* $`o`$, which changes no rank, and a *generic element* $`g`$, each
occurrence of which raises every rank by one. For a multiset $`A`$ let $`\mathop{\mathrm{rk}}(A)`$ be the
rank of the set of those elements of $`A`$ that are values of the $`X_i`$. The function

```math
D(A) = \max\bigl(0,\; k + 2 - \mathop{\mathrm{rk}}(A) - \#\{\text{occurrences of } g \text{ in } A\}\bigr)
```

satisfies the hypotheses of Step 2 (`RankFunction.isLorentzian_pow_corank`). By Step 1 the function
$`c(A) = \mathbb{E}\bigl[q^{D(A + \{X_1, \dots, X_n\})}\bigr]`$, where $`\mathbb{E}`$ is the
expectation, is Lorentzian. Its inequality for $`A = \varnothing`$ and the two elements $`g, o`$ is
$`c(\{g, g\})\, c(\{o, o\}) \le c(\{g, o\})^2`$ (`IsLorentzian.mul_le_sq`), that is

```math
G_k(q)\, G_{k+2}(q) \le G_{k+1}(q)^2, \qquad G_j(q) = \mathbb{E}\bigl[q^{\max(0,\; j - \mathop{\mathrm{rk}}\{X_1, \dots, X_n\})}\bigr].
```

As $`q \to 0`$, $`G_j(q)`$ tends to $`P(\mathop{\mathrm{rk}}\{X_1, \dots, X_n\} \ge j) = a_j`$. $`\square`$

*Relation to the literature.* P. Brändén and J. Huh, *Lorentzian polynomials*, Annals of Mathematics
192 (2020), Theorem 4.10, show that for $`0 < q \le 1`$ the polynomial

```math
\sum_{B \subseteq E} q^{-\mathop{\mathrm{rk}}(B)} w_0^{\lvert E \rvert - \lvert B \rvert}
\prod_{e \in B} w_e
```

of a matroid on a finite set $`E`$ is Lorentzian. The proof above does not use this theorem. A
function of multisets takes the place of the polynomial, and $`c(A)`$ plays the role of the derivative
along the elements of $`A`$. A derivative is then a shift $`A \mapsto A + \{e\}`$, and shifts commute,
so Step 1 replaces an induction on the degree. A multiset may contain $`g`$ and $`o`$ twice, so one
generic element and one loop suffice.

### 1.7 Transversal rank

Module `Tools/Matroid/TransversalRank`.

Let $`N`$ assign to every $`e \in E`$ a finite set $`N(e)`$. The *transversal rank* of a finite
$`A \subseteq E`$ is

```math
\mathop{\mathrm{rk}}\nolimits_N(A) = \min_{J \subseteq A} \Bigl(\Bigl\lvert \bigcup_{e \in J} N(e) \Bigr\rvert + \lvert A \setminus J \rvert\Bigr)
```

(`transversalRank`). The minimum is attained (`exists_transversalRank_eq`, and
`exists_transversalRank_image_eq` for an indexed family of sets, used in §6.8). The transversal rank
is a rank function in the sense of §1.6 (`RankFunction.transversal`): if the minimum is attained at
$`J`$ for $`A`$ and at $`K`$ for $`B`$, then $`J \cup K`$ and $`J \cap K`$ bound the ranks of $`A \cup B`$ and
$`A \cap B`$, which gives submodularity.

**Hall's theorem with deficiency (`le_transversalRank_iff`).** $`\mathop{\mathrm{rk}}\nolimits_N(A) \ge n`$
exactly when there are distinct $`e_1, \dots, e_n \in A`$ and distinct $`r_1, \dots, r_n`$ with
$`r_j \in N(e_j)`$ for all $`j`$.

For the nontrivial direction add the same $`\lvert A \rvert - n`$ new elements to every set $`N(e)`$.
The new family satisfies Hall's condition on $`A`$, so by Hall's theorem of Mathlib all elements of
$`A`$ have distinct representatives. At most $`\lvert A \rvert - n`$ of these are new. In
`le_transversalRank_image_iff` the sets form an indexed family, and equal sets with different
indices count as different.

### 1.8 Roots of a log-concave sequence

Module `Tools/Order/LogConcave`.

**Lemma (`pow_succ_le_pow_of_logConcave`).** Let $`f_0, f_1, \dots \ge 0`$ satisfy $`f_0 \ge 1`$ and
$`f_k f_{k+2} \le f_{k+1}^2`$ for all $`k \ge 0`$, and suppose that $`f_k = 0`$ implies $`f_{k+1} = 0`$.
Then for all $`k \ge 0`$

```math
f_{k+1}^k \le f_k^{k+1}.
```

For $`k \ge 1`$ this says that $`f_k^{1/k}`$ does not increase. The proof is an induction on $`k`$:
by log-concavity and the inequality for $`k`$,
$`f_k^{k+1} f_{k+2}^{k+1} \le f_{k+1}^{k}\, f_{k+1}^{k+2} \le f_k^{k+1} f_{k+1}^{k+2}`$, and the
factor $`f_k^{k+1}`$ cancels if it is positive. If $`f_k = 0`$, then $`f_{k+1} = f_{k+2} = 0`$. For
$`f_0 = 1`$ the inequalities of the lemma give $`f_{k+m} \le f_k f_m`$
(`le_mul_of_pow_succ_le_pow`).

### 1.9 Moments from tails, monotone limits, and relative entropy

Modules `BernoulliCube/Tools/Probability/TailMoment` (in `BernoulliCube`),
`Tools/Probability/VarianceTwoTails`, `Tools/Probability/WaitingTime`,
`Tools/Analysis/IntervalIntegral`, `Tools/Analysis/MonotoneLimits`, `Tools/Probability/FiniteLaw`,
`Tools/Probability/RelEntropy`, and `Tools/Analysis/LogSum`.

§8 uses three kinds of facts on real random variables and real functions: tails bound moments, two
tails bound a variance from below, and the convergence of monotone functions at countably many times
controls their crossings of a level. The last part, on relative entropy, is for §11.6.

**Second moment on a rare event (`MeasureTheory.setIntegral_sq_le_of_tail`).** Let $`\mu`$ be a finite
measure, $`B > 0`$, and let $`X`$ satisfy $`\mu\{\lvert X \rvert \ge u\} \le 4 e^{-u/B}`$ for all
$`u \ge 0`$. For every set $`A`$ with $`q = \mu(A) \le 1`$

```math
\int_A X^2 \, d\mu \le B^2 q \bigl(\log(e^2/q) + 1\bigr)^2 = B^2 q\, (3 - \log q)^2.
```

The right side is $`0`$ for $`q = 0`$. By the layer-cake formula and the tail bound, the integral is at
most $`q s^2 + 4 \int_{s^2}^\infty e^{-\sqrt{t}/B}\, dt`$ for every $`s > 0`$, and

```math
\int_{s^2}^\infty e^{-\sqrt{t}/B}\, dt = 2B (s + B)\, e^{-s/B}
```

(`integral_Ioi_exp_neg_sqrt_div`). The cutoff $`s = B \log(e^2/q)`$ gives the bound; the bound for
any cutoff is `MeasureTheory.setIntegral_sq_le_add_of_tail`.

**Tangent line (`Real.mul_two_sub_log_sq_le`).** The function $`f(p) = p \log^2(e^2/p)`$ is concave on
$`[0, 1]`$. In the form used in §8.4: for $`0 < x \le 1`$ and $`L = \log(e^2/x)`$,

```math
f(p) \le 2 L x + L (L - 2)\, p \qquad (0 \le p \le 1).
```

With $`p = x e^{-d}`$ this is the inequality $`d^2 \le 2L (e^d - 1 - d)`$ for $`L \ge 2`$ and
$`d \ge 2 - L`$ (`Real.sq_le_two_mul_mul_exp_sub_one_sub`). Summing the tangent line takes the place
of Jensen's inequality.

**Variance from two tails (`ProbabilityTheory.sq_sub_mul_mul_le_add_mul_variance`).** Let $`X`$ be
square integrable, $`a \le b`$, and $`q_1, q_2 \ge 0`$ with $`P(X \le a) \ge q_1`$ and
$`P(X \ge b) \ge q_2`$. Then

```math
(b - a)^2\, q_1 q_2 \le (q_1 + q_2) \mathop{\mathrm{Var}} X.
```

With $`x = \max(E X - a, 0)`$ and $`y = \max(b - E X, 0)`$ one has $`x + y \ge b - a`$ and
$`(X - E X)^2 \ge x^2 \mathbf{1}\{X \le a\} + y^2 \mathbf{1}\{X \ge b\}`$, so
$`\mathop{\mathrm{Var}} X \ge q_1 x^2 + q_2 y^2`$. The identity
$`(q_1 + q_2)(q_1 x^2 + q_2 y^2) - q_1 q_2 (x + y)^2 = (q_1 x - q_2 y)^2`$ finishes the proof.

**Waiting times** (module `Tools/Probability/WaitingTime`). Let $`T \ge 0`$ be a random time.

- *Second moment (`MeasureTheory.integral_sq_le_of_geometric_tail`).* If $`P(T > j t_0) \le 2^{-j}`$
  for all $`j \in \mathbb{N}`$, where $`t_0 > 0`$, then $`E[T^2] \le 6\, t_0^2`$. Indeed
  $`T^2 \le t_0^2 \sum_{j \ge 0} (2j + 1)\, \mathbf{1}\{T > j t_0\}`$, and
  $`\sum_{j \ge 0} (2j + 1)\, 2^{-j} = 6`$. Other powers are in
  `MeasureTheory.integral_pow_le_of_geometric_tail`.
- *The time still missing (`MeasureTheory.integral_max_sub_pow_le`).* Let $`a \ge 0`$ be a time with
  $`P(T > a + u) \le P(T > a)\, P(T > u)`$ for all $`u \ge 0`$. Then
  $`E\bigl[\max(T - a, 0)^n\bigr] \le P(T > a)\, E[T^n]`$ for $`n \ge 1`$ if $`E[T^n]`$ is finite,
  by the layer-cake formula.

An exponential random variable has moments of all orders (`ProbabilityTheory.memLp_id_expMeasure`).

**Two interval integrals.** $`\int_0^T u^{-1/2}\, du = 2 \sqrt{T}`$ (`integral_inv_sqrt`,
`intervalIntegrable_inv_sqrt`) and
$`\int_0^T m \bigl(1 - e^{-u m}\bigr)\, du = m T - \bigl(1 - e^{-m T}\bigr)`$
(`integral_mul_one_sub_exp_neg_mul`).

**Monotone limits.** Modules `Tools/Analysis/MonotoneLimits` and `Tools/Analysis/Helly`; the names
are in the root namespace.

- *Diagonal extraction (`exists_strictMono_tendsto_of_bounded`).* A uniformly bounded sequence
  of real functions on a countable set has a subsequence that converges at every point. Uniformly
  bounded nondecreasing functions on any set of real numbers have such a subsequence too (Helly's
  theorem, `exists_strictMono_tendsto_of_monotoneOn`).
- *Windows (`exists_crossing_window`, `exists_window`).* Let $`Q \subseteq [0, \infty)`$ be dense in
  $`[0, \infty)`$, and let $`\mu`$ be nondecreasing on $`Q`$, take the value $`s`$ at most once on $`Q`$, and
  exceed $`s`$ somewhere on $`Q`$. Then for every $`\eta > 0`$ there are times
  $`t_1 \le t_2 \le t_1 + \eta`$ with $`\mu(t_2) > s`$ and either $`t_1 = 0`$ or $`\mu(t_1) < s`$. If
  functions $`m_n`$ converge to $`\mu`$ on $`Q`$, then for some $`\delta > 0`$ and all large $`n`$,
  $`m_n(t_2) \ge s + \delta`$, and $`t_1 = 0`$ or $`m_n(t_1) \le s - \delta`$.
- *Grid lemma (`abs_sub_le_two_mul_of_grid`).* Let $`m`$ be continuous and nondecreasing on
  $`[0, \infty)`$ with $`0 \le m \le c \le 1`$ and limit $`c`$, and let $`X \le c`$ be nondecreasing. If $`X`$
  is within $`\delta`$ of $`m`$ at the first times at which $`m`$ reaches the levels $`i \delta`$,
  $`i \le \lfloor 1/\delta \rfloor`$, then $`X`$ is within $`2\delta`$ of $`m`$ at all times $`t \ge 0`$:
  between two such times both functions increase and $`m`$ grows by at most $`\delta`$.

**Laws on a finite set** (module `Tools/Probability/FiniteLaw`). A law on a finite set $`\Omega`$ is
given by its masses $`\mu : \Omega \to \mathbb{R}`$, and `lawProb μ A` is the sum $`\mu(A)`$ of the
masses of the points of $`A`$. It is additive in $`A`$ and linear and continuous in $`\mu`$
(`lawProb_union`, `lawProb_add`, `lawProb_smul`, `continuous_lawProb`); for the weights of a
Bernoulli product it is `bernProb` (`lawProb_bernWeight`). The law of one random bit with the values
$`x`$ and $`y`$, with the mass $`1 - t`$ at $`x`$ and $`t`$ at $`y`$, is `coinLaw t x y`.

**Relative entropy** (modules `Tools/Probability/RelEntropy` and `Tools/Analysis/LogSum`). Let laws
on a finite set have the masses $`a, b \ge 0`$, and let $`a \ll b`$ mean that $`a_x = 0`$ where
$`b_x = 0`$. The relative entropy is

```math
D(a \,\Vert\, b) = \sum_x b_x \mathop{\mathrm{klFun}}(a_x / b_x), \qquad \mathop{\mathrm{klFun}}(u) = u \log u + 1 - u
```

(`relEntropy`). For the weights of finite measures $`\mu \ll \nu`$ it is Mathlib's
`InformationTheory.klDiv` (`toReal_klDiv_eq_relEntropy`). It is nonnegative (`relEntropy_nonneg`),
and for $`a \ll b`$ it does not grow when both measures are pushed forward by a map
(`relEntropy_map_le`). In the next two items $`a`$ and $`b`$ are probability vectors with $`a \ll b`$.

- *Transport (`sum_mul_le_log_sum_exp_add_relEntropy`).* For every function $`W`$ and $`z > 0`$,
  $`E_a W \le \tfrac1z \bigl(\log E_b e^{zW} + D(a \,\Vert\, b)\bigr)`$.
- *Rare sets (`lawProb_le_of_le_exp_neg`).* If $`b(A) \le e^{-c}`$ with $`c > 0`$, then
  $`a(A) \le \bigl(D(a \,\Vert\, b) + \log 2\bigr) / c`$.

*The information of an event.* For a finite measure $`P`$ on a finite set $`\Omega`$, an event $`A`$, and
a function $`S`$ on $`\Omega`$ let $`I_P(A \mid S) = \int_A \log \tfrac{1}{P(A \mid S)}\, dP`$
(`eventInfo`). Then $`0 \le I_P(A \mid S) \le P(A) \log\bigl(P(\Omega) / P(A)\bigr)`$
(`eventInfo_nonneg`, `eventInfo_le`). If $`P = \sum_t Q_t`$ is a sum of finite measures, then
$`I_P(A \mid S) - \sum_t I_{Q_t}(A \mid S)`$ is a sum of relative entropies
(`eventInfo_sub_sum_eventInfo`). So mixing can only increase the information, and fixing a part of
the randomness can only lower it (`sum_eventInfo_le`).

*Logarithms of sums.* The module `Tools/Analysis/LogSum` has Jensen's inequality for the logarithm
with weights of any total mass (`Real.sum_mul_log_le`), the log-sum inequality
(`Real.mul_log_sum_div_le`), and
$`\sum_{i \in s} q_i \log \tfrac{1}{q_i} \le M \log \tfrac{\lvert s \rvert}{M}`$ for $`q \ge 0`$ of
total mass $`M`$ (`Real.sum_negMulLog_le`).

### 1.10 Log-convexity and the endpoint principle

Modules `Tools/Analysis/EndpointPrinciple`, whose two theorems are in the root namespace, and
`Tools/Analysis/LogConvex`.

The inductions of §7 open one edge at a time. Along the edge the probabilities are affine in its
probability (§2.7), and an inequality that holds at the two ends, the edge erased and the edge
contracted, has to pass to every probability in between. The two facts below do this.

**Endpoint principle (`nonneg_of_deriv2_nonpos_of_neg`).** Let $`f`$ be continuous on $`[0, 1]`$ and
twice differentiable on $`(0, 1)`$, with $`f(0) \ge 0`$, $`f(1) \ge 0`$, and $`f''(t) \le 0`$ at every
$`t \in (0, 1)`$ with $`f(t) < 0`$. Then $`f \ge 0`$ on $`[0, 1]`$. If $`f(t_0) < 0`$, then on the largest
interval around $`t_0`$ on which $`f < 0`$ the function is concave and vanishes at both ends, which is
impossible. Along an edge the functions are built from affine segments
$`y \mapsto (1 - y)\, a + y\, b`$, whose derivative is $`b - a`$ (`hasDerivAt_affineSegment`).

**Convexity from logarithmic derivatives.** If $`g`$ is continuous on an interval and
$`g'' + g'^2 \ge 0`$ inside it, then $`e^g`$ is convex there, because
$`(e^g)'' = (g'' + g'^2)\, e^g`$ (`convexOn_exp_comp`). Let
$`\varepsilon_j \ge 0`$ with $`\sum_j \varepsilon_j \le \xi < 1`$, and suppose that

```math
\Bigl(s X - \sum_j c_j E_j\Bigr)^2 - s X^2 + \sum_j c_j E_j^2 \ge 0 \qquad \text{whenever } E_j \ge 0,\; \sum_j E_j \le X.
```

Then $`t \mapsto (1 - t\xi)^s \prod_j (1 - t\varepsilon_j)^{-c_j}`$ is convex on $`[0, 1]`$
(`convexOn_rpow_mul_prod_rpow`; for $`\xi = 1`$, $`s > 0`$, and $`c_j < s`$ see
`convexOn_rpow_mul_prod_rpow_of_le_one` in `Tools/Analysis/LogConvexEndpoint`). Indeed the
logarithmic derivatives $`X = \xi / (1 - t\xi)`$ and $`E_j = \varepsilon_j / (1 - t\varepsilon_j)`$
have their own squares as derivatives, they satisfy $`\sum_j E_j \le X`$, and $`g'' + g'^2`$ is the
form above for $`g = \log`$ of the function.

**The lift step (`rpow_le_prod_rpow_of_affine`).** Let $`o`$, $`x`$, and $`y_j`$ be affine in $`r \in [0, 1]`$, with the
values $`o_0, o_1`$, $`x_0, x_1`$, $`y_{j,0}, y_{j,1}`$ at the ends, such that $`0 \le o_1 \le o_0`$,
$`o_1 \le x_1 \le x_0`$, $`o_1 \le y_{j,1} \le y_{j,0}`$, and $`o_0 \le y_{j,0}`$, and let the relative
losses satisfy

```math
\sum_j \frac{y_{j,0} - y_{j,1}}{y_{j,0}} \le \frac{o_0 - o_1}{o_0}.
```

Let $`a, \beta > 0`$ and $`0 \le b_j < \beta`$, and let the form

```math
Q(X, E) = \Bigl(\beta X - \sum_j b_j E_j\Bigr)^2 - a \beta X^2 + a \sum_j b_j E_j^2
```

be nonnegative for $`E_j \ge 0`$, $`\sum_j E_j \le X`$. If $`o^\beta \le x^a \prod_j y_j^{b_j}`$ at
$`r = 0`$ and at $`r = 1`$, then it holds for every $`r \in [0, 1]`$. For $`o_1 > 0`$ the bound
$`\bigl(o^\beta \prod_j y_j^{-b_j}\bigr)^{1/a}`$ that $`x`$ has to exceed is convex in $`r`$, by the
previous lemma with $`s = \beta / a`$ and $`c_j = b_j / a`$, while $`x`$ is affine.
For $`o_1 = 0`$ the form at a vertex of the simplex gives $`a + b_j \le \beta`$, and
$`\prod_j (1 - r\varepsilon_j) \ge 1 - r`$ finishes the proof.

### 1.11 Separating sets contain chains

Module `Tools/Combinatorics/MinimalCutset`; the names have the prefix `SimpleGraph.`. The module
`Tools/Combinatorics/Walk` has two elementary facts: a function with values in $`\mathbb N`$ that
changes by at most one along every edge takes along a walk every value between its values at the
ends (`Walk.exists_mem_support_eq`, used in §12.15), and a walk into a set contains a path that
stops at its first vertex in this set (`Walk.exists_isPath_forall_mem_eq`, used in §5.6).

Let $`c_i`$, $`i \in I`$, be closed walks in a graph that *generate its cycles modulo* $`2`$: for every
closed walk, the set of the edges that it uses an odd number of times is a sum modulo $`2`$ of such
sets for walks $`c_i`$ (`CyclesSpannedBy`). In $`\mathbb Z^d`$ the unit squares have this property
(§12.9). An equivalent dual form is this: a function on the edges with values in $`\mathbb Z / 2`$
whose sum along every $`c_i`$ is zero has the sum zero along every closed walk
(`cyclesSpannedBy_iff`).

**Theorem (`exists_edge_chain_of_forall_walk`, `exists_vertex_chain_of_forall_walk`).** Let
$`\gamma_1`$ and $`\gamma_2`$ be walks from $`x`$ to $`y`$, and let $`S`$ be a set of edges that meets every
walk from $`x`$ to $`y`$. Then $`S`$ contains a chain from an edge of $`\gamma_1`$ to an edge of $`\gamma_2`$
in which any two consecutive edges lie on a common walk $`c_i`$. The same holds for sets of vertices.

*Proof for edges.* Let $`C`$ be the set of the vertices that can be reached from $`x`$ without edges of
$`S`$, so $`x \in C`$ and $`y \notin C`$. Let $`K`$ be the part of $`S`$ that is joined to $`\gamma_1`$ by such
chains. For an edge $`e = \{u, v\}`$ let $`f(e) = \mathbf 1_C(u) + \mathbf 1_C(v)`$ modulo $`2`$ if
$`e \in K`$, and $`f(e) = 0`$ otherwise. An edge outside $`S`$ has both ends in $`C`$ or none. If $`c_i`$
meets $`K`$, all edges of $`S`$ on $`c_i`$ lie in $`K`$, so $`f`$ sums to zero along $`c_i`$; if not, $`f = 0`$ on
$`c_i`$. Hence $`f`$ has the same sum along $`\gamma_1`$ and $`\gamma_2`$. All edges of $`S`$ on $`\gamma_1`$
lie in $`K`$, so the sum along $`\gamma_1`$ is $`\mathbf 1_C(x) + \mathbf 1_C(y) = 1`$. If no edge of
$`\gamma_2`$ were in $`K`$, the sum along $`\gamma_2`$ would be $`0`$. $`\square`$

For a set $`S`$ of vertices with $`x \notin S`$ apply this to the set of the edges with an end in $`S`$,
and choose in every edge of the chain an end in $`S`$. If $`x \in S`$, the chain is $`x`$ alone.

**Corollary (`CyclesSpannedBy.reflTransGen_of_minimal_edges`,
`CyclesSpannedBy.reflTransGen_of_minimal_vertices`).** If $`S`$ is minimal among the sets of edges (or
of vertices) that meet every walk from $`x`$ to $`y`$, then any two elements of $`S`$ are joined by a
chain in $`S`$ in which consecutive elements lie on a common $`c_i`$. Indeed for $`e, e' \in S`$ there are
walks from $`x`$ to $`y`$ that meet $`S`$ only in $`e`$ and only in $`e'`$.

*Literature.* For minimal sets of edges this is the key lemma of Á. Timár, *Boundary-connectivity
via graph theory*, Proc. Amer. Math. Soc. 141 (2013), 475–480, with a similar proof. The theorem
above needs no minimality, and it says between which two walks the chain runs. This is the form that
§12.9 uses.

### 1.12 Equal division of a path

Modules `Tools/Topology/SignVectorFlag`, `Tools/Topology/SignBalancing`, and
`Tools/Topology/EqualDivision`.

A path in a space of dimension $`D`$ can be cut at $`D`$ points such that the pieces with even numbers
and the pieces with odd numbers have the same total increment. §12.6 uses this to divide an open
path of $`\mathbb Z^d`$ into two halves. The proof is combinatorial.

**Flags of sign vectors (`exists_signVector_flag`).** Let $`n \ge 0`$, and let $`\mathcal P`$ be a set
of vectors in $`\{-1, 0, 1\}^n`$ that contains exactly one of $`x`$ and $`-x`$ for every $`x \ne 0`$. Then
there are $`y_1, \dots, y_n \in \mathcal P`$ such that $`y_k`$ has exactly $`k`$ nonzero entries and is
obtained from $`y_{k + 1}`$ by replacing one of them by zero. This is a combinatorial form of the
Borsuk–Ulam theorem, close to a lemma of Ky Fan (Ann. of Math. 56 (1952), 431–437). The proof shows
by induction on the set of coordinates that the number of such flags is odd.

**Balancing by signs with few changes (`exists_monotone_abs_sum_neg_one_pow_le`).** Let
$`s_1, \dots, s_n \in \mathbb R^d`$ have entries at most $`\delta`$ in absolute value. Then there are
signs $`\varepsilon_1, \dots, \varepsilon_n`$ that change at most $`d`$ times along the sequence such
that all entries of $`\sum_k \varepsilon_k s_k`$ are at most $`2 d \delta`$ in absolute value. The bound
does not depend on $`n`$. The proof applies the theorem on flags to a set $`\mathcal P`$ for which,
roughly, the following decides whether $`x \in \mathcal P`$. If $`x`$ has fewer than $`n - d`$ nonzero
entries, it is the sign of the first nonzero entry; the rule is such that a flag in $`\mathcal P`$ has
to put every new entry in front, with a prescribed sign. For the other $`x`$ it is the sign of the
first large coordinate of $`\sum_k x_k s_k`$, and along a flag the index of this coordinate strictly
decreases. There are $`d + 1`$ such levels and only $`d`$ coordinates, so the sum for the last vector
$`y_n`$ has no large coordinate. The signs are the entries of $`y_n`$.

Let $`E`$ be a real normed space of dimension $`D`$.

**Theorem (Hobby–Rice; `exists_monotone_sum_neg_one_pow_smul_sub_eq_zero`).** For every continuous
path $`\gamma : [a, b] \to E`$ there are points $`a = t_0 \le t_1 \le \dots \le t_{D + 1} = b`$ with

```math
\sum_{j = 0}^{D} (-1)^j \bigl(\gamma(t_{j + 1}) - \gamma(t_j)\bigr) = 0.
```

*Proof.* Divide $`[a, b]`$ into many short intervals and balance the increments of $`\gamma`$. This
gives cut points for which the alternating sum is as small as desired. The sequences of cut points
form a compact set, on which the sum is continuous. $`\square`$

- *Discrete paths (`exists_monotone_norm_sum_neg_one_pow_smul_sub_le`).* A path $`v_0, \dots, v_n`$ in
  $`E`$ with steps of norm at most $`\delta`$ can be cut at $`D`$ of its points such that the alternating
  sum of the increments has norm at most $`D \delta`$. Apply the theorem to the polygonal path and
  round every cut to the nearest $`v_k`$.
- *Lattice paths (`exists_halving_lattice_path`).* A path $`v_0, \dots, v_n`$ in $`\mathbb Z^d`$ with
  steps of $`\ell^1`$ norm at most one can be cut at $`d`$ of its points such that the total increment
  of the pieces with even numbers differs from $`\tfrac12 (v_n - v_0)`$ by at most $`\tfrac d2`$ in the
  $`\ell^1`$ norm, and that of the pieces with odd numbers as well.

*Literature.* C. R. Hobby and J. R. Rice, *A moment problem in $`L_1`$ approximation*, Proc. Amer.
Math. Soc. 16 (1965), 665–670; there the theorem is stated for integrals of functions. It is often
derived from the Borsuk–Ulam theorem; the proof here uses only the theorem on flags and compactness.

### 1.13 Seminorms on the integer lattice, and the rigidity of a clock

Modules `Tools/Analysis/SeminormExtension` and `Tools/Analysis/ClockRigidity`.

**Extension (`Seminorm.ofInt`, `Seminorm.ofInt_intCast`, `Seminorm.eq_ofInt`).** Let
$`q : \mathbb Z^d \to [0, \infty)`$ satisfy $`q(x + y) \le q(x) + q(y)`$ and
$`q(mx) = \lvert m \rvert\, q(x)`$ for $`m \in \mathbb Z`$. Then $`q`$ is the restriction of exactly one
seminorm on $`\mathbb R^d`$. An inequality between two seminorms on $`\mathbb R^d`$ holds everywhere if
it holds at the integer points (`Seminorm.le_of_intCast_le`).

**Supporting functionals (`Seminorm.exists_dual_le_and_apply_eq`,
`Seminorm.exists_dotProduct_le_and_eq`).** For a seminorm $`N`$ on a real vector space and a point $`x`$
there is a linear functional $`f`$ with $`\lvert f \rvert \le N`$ and $`f(x) = N(x)`$, by the Hahn–Banach
theorem. §12.5 applies both facts to the rate of decay of the two-point function.

**The rigidity of a clock** (`norm_clock_sub_sum_le`, `abs_clock_two_sub_two_mul_le`). Let $`N`$ be a
seminorm on $`\mathbb R^d`$ with $`N(x) \le d \lVert x \rVert`$ for the maximum norm, and let
$`m > 2d\, (17 d^3)^{d - 1}`$. A *clock* consists of points $`y_z \in \mathbb R^d`$ for
$`z \in \{0, \dots, m\}^d`$, with $`y_0 = 0`$ and $`\lVert y_z \rVert \le 2dm`$, and of points
$`t_i, t_i' \in \mathbb R^d`$, $`1 \le i \le d`$, that read the coordinates of $`z`$: for all $`z`$ and $`i`$

```math
\bigl\lvert N(y_z - t_i) - N(t_i) - z_i \bigr\rvert \le \varepsilon, \qquad \bigl\lvert N(y_z - t_i') - N(t_i') + z_i \bigr\rvert \le \varepsilon.
```

Then the map $`z \mapsto y_z`$ is nearly linear, and $`N`$ nearly doubles from $`y_{e_j}`$ to $`y_{2 e_j}`$:

```math
\Bigl\lVert y_z - \sum_j z_j\, y_{e_j} \Bigr\rVert \le 16 d^2 m\, (16 d^3 m + 1) \Bigl(1 + \sum_j z_j\Bigr) \varepsilon, \qquad \bigl\lvert N(y_{2 e_j}) - 2 N(y_{e_j}) \bigr\rvert \le 48 d^3 m\, (16 d^3 m + 1)\, \varepsilon .
```

The seminorm need not be strictly convex. *Proof idea.* At a point $`y_z`$ take subgradients $`g_i`$ and
$`g_i'`$ of the convex functions $`N(\cdot - t_i)`$ and $`N(\cdot - t_i')`$. By the readings $`g_i + g_i'`$
is at most $`4\varepsilon`$ on all differences $`y_u - y_z`$. Let $`\varepsilon \le \tfrac14`$; for larger
$`\varepsilon`$ the claims follow from the size of the points. Then there is one $`z`$ at which all
entries of all functionals $`g_i + g_i'`$ are at most $`16 d \varepsilon`$ in absolute value. Suppose
not, and choose for every $`z`$ a functional $`g_i + g_i'`$ with a larger entry. The $`(m + 1)^d`$ points
$`y_z`$ lie in a cube of side $`4dm`$, so by the pigeonhole principle there are two of them for which
the largest entry has the same index and the same sign, and whose other coordinates nearly agree.
The bounds by $`4\varepsilon`$ at both points force the remaining coordinates to be close as well, but
the readings keep the two points apart. At the $`z`$ in the claim the functionals $`g_i`$ satisfy
$`g_i(y_u) = u_i`$ for all $`u`$, up to a multiple of $`\varepsilon`$, so they are nearly the dual basis
of the vectors $`y_{e_j}`$. §10.13 applies this to the rate of decay of the two-point function.

### 1.14 Interpolation on integer boxes

Modules `FiniteDifference`, `TensorInterpolation`, `IntegerMatrix`, `AbsCoeffSum`,
`CoefficientBound`, and `FrequentIncrement`, all in `Tools/Interpolation`.

These are elementary facts with explicit constants on polynomials and functions on boxes of
$`\mathbb Z^d`$. §10.13 uses them.

- **High differences (`norm_le_of_norm_fwdDiff_iter_le`).** Let $`f`$ be a function on the integers in
  $`[a, b]`$, where $`a \le 0`$ and $`[a, b]`$ contains the nodes $`0, \dots, k - 1`$. If
  $`\lvert f \rvert \le E`$ at the nodes and all $`k`$-th forward differences of $`f`$ inside $`[a, b]`$ are
  at most $`E`$ in absolute value, then $`\lvert f(x) \rvert \le (1 + 2 \lvert x \rvert)^k E`$ on
  $`[a, b]`$. The proof is an induction on $`k`$, applied to the first difference with $`2E`$. On a box in
  $`\mathbb Z^\iota`$ it is enough to bound $`f`$ at the nodes $`\{0, \dots, k - 1\}^\iota`$ and its
  $`k`$-th differences in each single coordinate; the bound is then
  $`\prod_i (1 + 2 \lvert x_i \rvert)^k E`$ (`norm_le_prod_of_norm_fwdDiff_iter_le`).
- **Interpolation (`MvPolynomial.tensorInterpolate`,
  `MvPolynomial.abs_sub_eval_tensorInterpolate_le`).** The tensor interpolation polynomial of $`f`$ at
  the nodes $`\{0, \dots, k - 1\}^\iota`$ differs from $`f`$ at a point $`x`$ of the box by at most
  $`\prod_i (1 + 2 \lvert x_i \rvert)^k E`$, if the $`k`$-th differences of $`f`$ in the single
  coordinates are at most $`E`$ on the box. Indeed the error vanishes at the nodes and has the same
  differences as $`f`$.
- **Integer matrices.** Let $`U`$ be an integer $`d \times d`$ matrix with entries at most $`L`$ in
  absolute value, $`L \ge 1`$. If $`U`$ is singular, it has a nonzero integral kernel vector with
  entries at most $`(d - 1)!\, L^{d - 1}`$ (`Matrix.exists_mulVec_eq_zero_abs_le`). If not, the
  absolute row sums of $`U^{-1}`$ are at most $`d!\, L^{d - 1}`$ (`Matrix.sum_abs_inv_le`), and
  $`(d!\, L^d)!\; U^{-1} y`$ is integral for every integral $`y`$
  (`Matrix.exists_intCast_eq_mul_inv_mulVec`). If an integer matrix $`A`$ with $`n`$ columns and entries
  at most $`L`$ has trivial kernel, and all entries of $`Ac`$ are at most $`E`$, then all entries of $`c`$
  are at most $`n!\, L^{n - 1} E`$ (`Matrix.abs_le_of_abs_mulVec_le`).
- **Coefficients from many points (`MvPolynomial.absCoeffSum_le_samplingConst_mul`).** Let $`q`$ be a
  polynomial in $`d`$ variables of degree at most $`m`$, and let $`T`$ be a set of $`n`$ integers in
  $`[-r, r]`$, $`r \ge 1`$. If $`\lvert q \rvert \le E`$ at more than $`m\, n^{d - 1}`$ points of $`T^d`$,
  then the sum of the absolute values of the coefficients of $`q`$ is at most $`N \cdot N!\; r^{mN} E`$
  with $`N = (m + 1)^d`$. By the Schwartz–Zippel lemma the matrix of the monomials at these points has
  trivial kernel, and the last bound for integer matrices applies.
- **Frequent increments (`exists_frequent_increment`, `frequentIncrementSide_spec`).** Let $`\varphi`$
  be an injective map from $`\{0, \dots, l\}^d`$ to $`\mathbb Z^d`$ whose increments along the edges
  have entries at most $`L`$. If $`l \ge m\, (2L + 1)^d (2dL + 1)^{d - 1} + 1`$, then in each direction
  some increment occurs at more than $`m\, (2dLl + 1)^{d - 1}`$ values of $`\varphi`$. All values lie in
  a box with $`2dLl + 1`$ points on each side, so this number of points is what the previous item
  needs.

### 1.15 Renewal equations with a transverse displacement

Modules `Equation`, `PowerSeries`, `Transform`, `GeneratingFunction`, `RealRoot`, `Frequency`,
`GaussianLayer`, `FourierInversion`, `LocalLimit`, `Asymptotics`, and `Criteria`, all in
`Tools/Renewal`, and `Tools/Convolution/Basic`. The module `HeightSeries` of the same folder solves
a renewal equation by a series of convolution powers; §12.11 uses it.

A classical renewal equation describes the visits of a random walk on $`\mathbb N`$ with positive
steps. Here every step has a positive height in $`\mathbb N`$ and a displacement in $`\mathbb Z^m`$. The
theorem says how the mass at a large height is distributed over the displacements. §12.14 applies it
to the two-point function of the lattice near a coordinate axis. The names of this section are in
the namespace `Renewal`, and the theorems about a renewal kernel in `Renewal.IsRenewalKernel`; both
prefixes are omitted.

**Setting.** Let $`\iota`$ be a finite set with $`m \ge 1`$ elements. A point $`(n, y)`$ of
$`\mathbb N \times \mathbb Z^\iota`$ consists of a *height* $`n`$ and a *displacement* $`y`$, and
$`\lvert y \rvert`$ is the Euclidean norm. Convolution is $`(g * h)(v) = \sum_{a + b = v} g(a)\, h(b)`$.
Fix $`r > 1`$. A function $`g`$ *has moments* if
$`\sum_{n, y} r^n (1 + \lvert y \rvert^2)^2\, \lvert g(n, y) \rvert < \infty`$ (`momentWeight`).

A *renewal kernel* (`IsRenewalKernel`) is a function $`f \ge 0`$ with moments, with total mass one and
$`f(0, \cdot) = 0`$, such that

- $`f(n, -y) = f(n, y)`$, and
  $`\sum_{n, y} f(n, y)\, (\theta \cdot y)^2 = \kappa \lvert \theta \rvert^2`$ for all
  $`\theta \in \mathbb R^\iota`$ with a constant $`\kappa`$;
- no proper subgroup of $`\mathbb Z \times \mathbb Z^\iota`$ contains the support of $`f`$.

Let $`\mu = \sum_{n, y} n f(n, y)`$ (`meanHeight`) and $`V = \kappa / \mu`$; both are positive. Let $`w`$
have moments and satisfy $`w(n, -y) = w(n, y)`$; it may change its sign. Let $`F`$ be a solution of

```math
F = w + f * F, \qquad \text{and let} \qquad A = \frac{\sum_{n, y} w(n, y)}{\mu\, (2 \pi V)^{m/2}}
```

(`amplitude`).

**Theorem (`exists_abs_rpow_mul_sub_le`, `exists_abs_rpow_mul_sub_sub_le`).** There is a constant
$`C`$ such that for all $`n \ge 1`$ and all $`y \in \mathbb Z^\iota`$

```math
\Bigl\lvert n^{m/2} F(n, y) - A\, e^{-\lvert y \rvert^2 / (2 V n)} \Bigr\rvert \le \frac{C}{n}, \qquad \Bigl\lvert n^{m/2 + 1} \bigl(F(n, 0) - F(n, y)\bigr) - \frac{A \lvert y \rvert^2}{2V} \Bigr\rvert \le \frac{C\, (1 + \lvert y \rvert^2)^2}{n}.
```

The second estimate does not follow from the first: for bounded $`y`$ the difference
$`F(n, 0) - F(n, y)`$ has the order $`n^{-m/2 - 1}`$, which is the order of the error in the first. The
constant $`C`$ is not computed.

**Corollaries** for $`\sum w > 0`$ and all sufficiently large $`n`$; then $`F(n, 0) > 0`$.

- $`\ln F(n, y) = \ln A - \tfrac m2 \ln n - \tfrac{\lvert y \rvert^2}{2Vn} + O(\tfrac1n)`$, uniformly
  for $`\lvert y \rvert^2 \le R n`$ with any fixed $`R`$ (`exists_abs_log_sub_le`;
  `exists_abs_log_zero_sub_le` for $`y = 0`$).
- $`F(n, y) / F(n, 0) = 1 - \tfrac{\lvert y \rvert^2}{2Vn} + O(q\, n^{-2})`$ with
  $`q = (1 + \lvert y \rvert^2)^2`$, uniformly in $`y`$ (`exists_abs_one_sub_div_zero_sub_le`).
- $`F(n, z) / F(n, y) = 1 + \tfrac{\lvert y \rvert^2 - \lvert z \rvert^2}{2Vn} + O(n^{-2})`$ for fixed
  $`y`$ and $`z`$ (`exists_abs_div_sub_le`; `exists_abs_div_sub_single_le` for $`z = y - e_i`$).

*Proof of the theorem.*

1. *Generating functions.* Let
   $`\widehat f(z, \theta) = \sum_{n, y} f(n, y)\, z^n e^{i \theta \cdot y}`$ and
   $`u_n(\theta) = \sum_y F(n, y)\, e^{i \theta \cdot y}`$ (`layer`). For $`\lvert z \rvert < 1`$ the
   equation gives $`\sum_n u_n(\theta) z^n = \widehat w(z, \theta) / (1 - \widehat f(z, \theta))`$
   (`hasSum_layer`). By the condition on the support, $`\widehat f(z, \theta) = 1`$ with
   $`\lvert z \rvert \le 1`$ and $`\theta \in [-\pi, \pi]^\iota`$ holds only for $`z = 1`$, $`\theta = 0`$
   (`eq_one_of_pair_eq_one`).
2. *Away from* $`\theta = 0`$ the denominator has no zero in the closed unit disc. By compactness it
   is bounded below on a disc of radius larger than one, uniformly for the
   $`\theta \in [-\pi, \pi]^\iota`$ with $`\lvert \theta \rvert^2 \ge \delta`$. So Cauchy's estimate
   gives $`\lvert u_n(\theta) \rvert \le C q^n`$ for these $`\theta`$, with some $`q < 1`$
   (`exists_norm_layer_le`).
3. *Near* $`\theta = 0`$ the denominator has a zero close to $`1`$. Since $`f`$ is even in $`y`$,
   $`\widehat f(x, \theta)`$ is real for real $`x`$. It is at most $`1`$ at $`x = 1`$. It is at least
   $`1`$ at $`x = 1 + c \lvert \theta \rvert^2`$ for a suitable $`c`$, because
   $`\widehat f(1, \theta) \ge 1 - \tfrac\kappa2 \lvert \theta \rvert^2`$ and the derivative in $`x`$ at
   $`(1, 0)`$ is $`\mu > 0`$. So the intermediate value theorem gives a real zero $`\rho \ge 1`$, and
   $`\ln \rho = \tfrac V2 \lvert \theta \rvert^2 + O(\lvert \theta \rvert^4)`$ (`exists_root`).
   Division by $`\rho - z`$ leaves a function without zeros on a larger disc. For $`\theta = 0`$ this
   holds because $`z = 1`$ is a simple zero and the only one in the closed unit disc, and for small
   $`\theta`$ it follows by continuity. So $`u_n(\theta)`$ is $`a(\theta)\, \rho^{-n}`$ up to an error
   $`C q^n`$, with $`a(\theta) = \tfrac{\sum w}{\mu} + O(\lvert \theta \rvert^2)`$
   (`exists_norm_layer_sub_exp_le`).
4. *All frequencies.* The two cases together give for $`\theta \in [-\pi, \pi]^\iota`$ and $`n \ge 1`$

   $$\Bigl\lvert u_n(\theta) - \tfrac{\sum w}{\mu}\thinspace e^{-n V \lvert \theta \rvert^2 / 2} \Bigr\rvert \le \frac Cn\thinspace e^{-c n \lvert \theta \rvert^2},$$

   and outside of the cube the Gaussian alone has this bound (`exists_norm_layer_sub_gaussian_le`).
   By Fourier inversion $`(2\pi)^m F(n, y)`$ is the integral of $`u_n(\theta)\, e^{-i \theta \cdot y}`$
   over the cube, and this gives the first estimate. Since $`u_n`$ is even,
   $`(2\pi)^m (F(n, 0) - F(n, y))`$ is the integral of $`u_n(\theta)\, (1 - \cos(\theta \cdot y))`$. The
   Gaussian contributes the main term, because $`1 - e^{-s} = s + O(s^2)`$ for
   $`s = \lvert y \rvert^2 / (2Vn)`$, and
   $`1 - \cos(\theta \cdot y) \le \tfrac12 \lvert \theta \rvert^2 \lvert y \rvert^2`$ bounds the
   error. This is the second estimate. $`\square`$

**From two equations to one, and the total mass.** In §12.11 a function $`F`$ satisfies
$`F = D + E * H`$ and $`H = P + f * H`$, and it is not known in advance that $`f`$ has total mass one. Let
$`f \ge 0`$ be summable and vanish at height $`0`$.

- If $`\sum f \le 1`$, and $`D`$, $`E`$, $`P`$ are absolutely summable, then $`F = w + f * F`$ with
  $`w = D - f * D + E * P`$ (`eq_add_conv_of_two_step`). For a renewal kernel $`f`$ and even $`D`$, $`E`$,
  $`P`$ with moments the total mass of $`w`$ is $`\sum E \sum P`$ (`exists_eq_add_conv`).
- If $`H \ge 0`$ is summable against $`x^n`$ for every $`x < 1`$, and $`P \ge 0`$ is not zero, then
  $`\sum f \le 1`$ (`tsum_le_one_of_eq_add_conv`). If $`D`$, $`E`$, $`P`$, $`f`$ have moments and
  $`x^n F(n, y)`$ is unbounded as a function of $`(n, y)`$ for every $`x > 1`$, then $`\sum f \ge 1`$
  (`one_le_tsum_of_eq_add_conv`).
- A kernel of total mass one with moments that is invariant under the signed permutations of the
  coordinates of $`y`$ and charges $`(1, 0)`$ and, for each $`i`$, some $`(n, e_i)`$ is a renewal kernel
  (`of_symmetric`).

`Lattice.exists_isRenewalKernel_axisProfile` (§12.14) combines these facts.

*Literature.* Local limit theorems of this kind are a standard step in the Ornstein–Zernike theory
of connection probabilities; see the papers cited in §12.14. The proof here was written for the
library.

### 1.16 Differences of the solutions of a renewal equation

Modules `BinomialSmoothing`, `Translation`, `BoundedRenewal`, and `RenewalDifference`, all in
`Tools/Convolution`.

This section bounds the differences of a bounded solution of a renewal equation on an abelian group.
In contrast to §1.15 all constants are explicit, there is no Fourier transform, and the total mass
of the kernel may be smaller than one. §12.13 uses the result.

**Binomial smoothing (`norm_one_sub_mul_pow_le`).** Let $`x, a, b`$ be commuting elements of a normed
algebra over $`\mathbb R`$ whose unit has norm one, let $`c > 0`$, $`\lVert x \rVert \le 1`$,
$`\lVert a \rVert \le 1`$, $`\lVert b \rVert \le 1 - 2c`$, and $`T = c\, a\, (1 + x) + b`$. Then for all
$`N \ge 0`$

```math
\bigl\lVert (1 - x)\, T^N \bigr\rVert \le \sqrt{\frac{2}{c\, (N + 1)}}.
```

*Proof.* The coefficients of $`(1 - x)(1 + x)^j`$ are the differences of consecutive binomial
coefficients. These increase up to the middle and then decrease, so
$`\lVert (1 - x)(1 + x)^j \rVert \le 2 \binom{j}{\lfloor j/2 \rfloor} \le 2^{j + 1} / \sqrt{j + 1}`$
(`norm_one_sub_mul_one_add_pow_le`, `Nat.choose_half_sq_mul_le`). Expand $`T^N`$ by the number $`j`$ of
factors $`a (1 + x)`$. The bound becomes the mean of $`2 / \sqrt{j + 1}`$ for a binomial variable $`j`$
with $`N`$ trials of probability $`2c`$, and the Cauchy–Schwarz inequality gives the claim. $`\square`$

**Convolution operators.** Let $`G`$ be an abelian group. An absolutely summable function $`f`$ on $`G`$
acts on the bounded functions by $`g \mapsto f * g`$. The norm of this operator is at most
$`\sum \lvert f \rvert`$, and the operators commute and multiply by convolution (`convOp`,
`norm_convOp_le`, `commute_convOp`, `convOp_mul`). The translations are among them, and so are the
differences $`\Delta_e g(y) = g(y + e) - g(y)`$ (`translationOp`, `fwdDiff_iter_eq_translationOp`).
Let $`\psi \ge 0`$ have total mass at most one, and let $`\psi * \psi`$ be at least $`c`$ at two points
$`u`$ and $`u + e`$, $`e \ne 0`$. By binomial smoothing, for $`\lvert g \rvert \le 1`$, $`J \ge 0`$, and
$`k \ge 1`$

```math
\bigl\lvert \Delta_e^k (\psi^{*J} * g) \bigr\rvert \le \Bigl(\frac{2}{c\, (\lfloor J / 2k \rfloor + 1)}\Bigr)^{k/2}
```

(`norm_sub_one_pow_mul_convOp_pow_le`).

**Theorem (`abs_fwdDiff_iter_le_of_renewal`).** Let $`g = w + f * g`$ with $`\lvert g \rvert \le 1`$,
$`f \ge 0`$, and $`\sum f \le 1`$, and let $`\psi = \tfrac12 (\delta_0 + f)`$ satisfy the condition above.
Let $`\omega > 0`$ be a function on $`G`$ with $`\omega(0) = 1`$ and
$`\omega(a + b) \le \omega(a)\, \omega(b)`$ such that $`\sum f \omega \le A`$, where $`A \ge 1`$, and
$`\lvert w \rvert\, \omega \le W`$. If $`\omega \ge \delta > 0`$ at the points
$`y, y + e, \dots, y + ke`$, then for all $`J \ge 0`$ and $`k \ge 1`$

```math
\lvert \Delta_e^k g(y) \rvert \le \Bigl(\frac{2}{c\, (\lfloor J / 2k \rfloor + 1)}\Bigr)^{k/2} + \frac{J\, 2^k A^J\, W}{2 \delta}.
```

*Proof.* The equation is the same as $`g = \tfrac12 w + \psi * g`$. Hence
$`g = \psi^{*J} * g + \tfrac12 \sum_{j < J} \psi^{*j} * w`$. The first term has small differences by
smoothing. For the second, $`\lvert \psi^{*j} * w \rvert\, \omega \le A^j W`$, so it is small where
$`\omega`$ is large. $`\square`$

**Two equations as one (`eq_add_conv_of_two_step_of_bounded`).** If $`F = D + E * H`$ and
$`H = P + f * H`$ with absolutely summable $`f`$ and $`E`$ and bounded $`D`$ and $`H`$, then
$`F = (D - f * D + E * P) + f * F`$. This is the form of the reduction in §1.15 for functions that are
bounded and need not be summable.

## 2. Hyperedge, Bond, and Site Networks, Fresh Exterior, and Executable Certificates

### 2.1 Networks and their open clusters

Module `Network/Basic`.

A network `G : Network V E` assigns to each label $`e \in E`$ a finite set $`\mathrm{members}(e)`$ of
vertices, the hyperedge $`e`$. Repeated, one-point, and empty hyperedges are allowed. A configuration
$`\omega : E \to \{0, 1\}`$ opens the hyperedges with $`\omega(e) = 1`$ and closes the others, and
$`x \leftrightarrow y`$ means that a chain of open hyperedges, each of which meets the next, leads
from $`x`$ to $`y`$. A bias $`p_e`$ is the probability that $`e`$ is open; a hyperedge with $`p_e = 1`$ is
*sure*.

- The open clusters form the partition `G.conn ω`. It is reachability by open hyperedges
  (`Network.conn_iff_reflTransGen`) and in the open graph (`Network.conn_iff_reachable`), it grows
  with $`\omega`$ (`Network.conn_mono`), and

  $$\mathrm{conn}(\omega) = \bigsqcup_{\omega(e) = 1} \mathrm{block}(\mathrm{members}(e))$$

  (`Network.conn_eq_iSup`).
- *Terminals* are marked vertices, given by a map $`t : T \to V`$. The *terminal partition* is the
  trace of $`\mathrm{conn}(\omega)`$ along $`t`$ (`Network.termPartition`). It is a monotone function of
  $`\omega`$ (`Network.monotone_termPartition`).
- **Bond networks.** `G.IsBond` says that every hyperedge has at most two members. A labelled
  multigraph `ends : E → Sym2 V` gives the bond network `Network.ofBonds ends`
  (`Network.isBond_ofBonds`).
- **One hyperedge at a time.** With all hyperedges closed the clusters are single vertices
  (`Network.conn_false`), and an open hyperedge that contains all vertices joins them
  (`Network.conn_eq_top`). Opening $`e`$ replaces $`\mathrm{conn}(\omega)`$ by its join with
  $`\mathrm{block}(\mathrm{members}(e))`$ (`Network.conn_update_true_eq_sup`). So opening a
  hyperedge inside a cluster changes nothing (`Network.conn_update_true_of_conn`), and a connection
  that is lost when a hyperedge is closed passes through it (`Network.conn_update_false_or`). In a
  bond network an edge with two different members $`x, y`$ is $`\{x, y\}`$
  (`Network.IsBond.members_eq_pair`, `Network.IsBond.eq_or_eq_of_mem`), opening it merges the
  clusters of $`x`$ and $`y`$ (`Network.IsBond.conn_update_true`), and closing one edge splits a
  cluster into at most two parts (`Network.IsBond.conn_update_false_or`).
- **Site percolation.** For a graph $`A`$ on $`V`$ let `siteConn A ω` be the clusters of the open
  vertices. Site percolation is hyperedge percolation: the site $`v`$ becomes the hyperedge of $`v`$ and
  the midpoints of its edges (`Network.ofSites`, `Network.termPartition_ofSites`). Conversely, the
  clusters of a hyperedge network are those of site percolation on its incidence graph, whose sites
  are the vertices, always open, and the hyperedges (`Network.incidence`,
  `Network.siteConn_incidence`).

### 2.2 Clusters of root sets and deletion

Modules `Network/Cluster` and `Network/Deletion`. The vertex set is finite.

The configuration $`\omega - S`$ closes every hyperedge that meets $`S`$ (`Network.avoid`). The vertex
set does not change, so successive explorations need no subtypes. The cluster of a root set $`U`$ is

```math
K_U(\omega) = \{v \in V : u \leftrightarrow v \text{ for some } u \in U\}
```

(`Network.cluster`). It is the least set that contains $`U`$ and is closed under open hyperedges
(`Network.subset_cluster`, `Network.members_subset_cluster`, `Network.cluster_subset`). For sets $`U`$
and $`B`$ of vertices write $`U \nleftrightarrow B`$ if $`U \cap K_B(\omega) = \varnothing`$, that is, if
no point of $`U`$ is joined to a point of $`B`$, and $`U \leftrightarrow B`$ otherwise. This relation is
symmetric (`Network.disjoint_cluster_comm`).

- **Deletion.** If $`S \subseteq S'`$, then $`K_U(\omega - S') \subseteq K_U(\omega - S)`$
  (`Network.cluster_avoid_anti`).
- **Restoration.** Let $`W = K_B(\omega - S)`$ and $`U \cap W = \varnothing`$. Then
  $`K_U(\omega - S) \subseteq K_U(\omega - W)`$ (`Network.cluster_avoid_subset_restore`).
- **Regeneration.** If $`U \nleftrightarrow B`$ and $`W \subseteq K_B(\omega)`$, then
  $`K_U(\omega - W) = K_U(\omega)`$ (`Network.cluster_avoid_of_subset`). In particular
  $`K_U(\omega - K_B(\omega - S)) = K_U(\omega)`$ for every $`S`$
  (`Network.cluster_avoid_cluster_avoid`).
- **Open hyperedges.** `Network.openCluster G ω U` is the set of open hyperedges that meet
  $`K_U(\omega)`$. It grows with $`\omega`$ (`Network.openCluster_mono`).
- **One vertex.** $`v \in K_{\{u\}}(\omega)`$ exactly when $`u \leftrightarrow v`$
  (`Network.mem_cluster_singleton`), and the clusters of $`u`$ and $`v`$ are disjoint exactly when
  $`u \nleftrightarrow v`$ (`Network.disjoint_cluster_singleton`).
- **Locality.** A cluster is decided by the hyperedges that meet it: if $`\omega'`$ agrees with
  $`\omega`$ on them, $`U`$ has the same cluster in $`\omega'`$
  (`Network.cluster_eq_of_forall_not_disjoint`).

**Deleting vertices** (module `Network/Deletion`). Deleting $`S`$ after $`T`$ is deleting $`S \cup T`$
(`Network.avoid_avoid_eq_union`), and a deleted vertex is joined only to itself
(`Network.eq_of_conn_avoid`). Deleting a set that misses a cluster does not change the cluster
(`Network.cluster_avoid_eq_of_disjoint`), and deleting a part of the cluster of $`B`$ does not change
the connections of a vertex outside that cluster (`Network.conn_avoid_iff_of_subset_cluster`). Let
$`c \notin B`$. If $`c \leftrightarrow B`$, then some open hyperedge meets both $`B`$ and the cluster of
$`c`$ in $`\omega - B`$ (`Network.exists_bridge_of_not_disjoint`). This holds in particular when the
deletion of $`B`$ destroys a connection of $`c`$ (`Network.bridge_of_lost`), and a connection that the
deletion of a vertex $`z`$ destroys passes through $`z`$ (`Network.conn_of_not_conn_avoid`). If every
open hyperedge that meets $`W`$ lies in $`W \cup \{a\}`$, two vertices outside $`W`$ are joined exactly
when they are joined in $`\omega - W`$ (`Network.conn_avoid_iff_of_boundary`). In a bond network, for
$`a \notin U`$, the cluster of $`U`$ in $`\omega - a`$ is attached to the rest of $`\omega`$ only at $`a`$
(`Network.IsBond.members_subset_insert_cluster_avoid`), and an open edge with two distinct ends
outside $`S`$ carries one end into every cluster of $`\omega - S`$ that contains the other
(`Network.IsBond.mem_cluster_avoid`).

### 2.3 The fresh exterior

Module `Network/FreshExterior`. All identities hold for every real vector $`p`$.

The exploration of $`K_U(\omega - S)`$ with the outcome $`W`$ reads only the hyperedges that avoid $`S`$
and meet $`W`$ (`Network.readSet`):

- the event $`\{K_U(\omega - S) = W\}`$ depends only on them (`Network.dependsOn_cluster_avoid_eq`);
- the explored hyperedges form a *stopping set*: whether a set is the explored one depends only on
  the hyperedges in this set (`Network.isStoppingSet_avoidExploredEdges`, and
  `Network.isStoppingSet_exploredEdges` for $`S = \varnothing`$).

Let $`W = K_B(\omega - S)`$, and let $`\omega'`$ be an independent copy of $`\omega`$.

- **Strong form.** If $`\varphi_w`$ reads only $`\mathrm{readSet}(S, w)`$ and $`H_w`$ reads only its
  complement, then
  $`E[\varphi_W(\omega) H_W(\omega)] = E\bigl[\varphi_W(\omega)\, E[H_w]|_{w = W}\bigr]`$
  (`Network.bernExp_cluster_strong`).
- **Restoration.** Given $`W`$, the configuration $`\omega - W`$ has the law of $`\omega' - W`$
  (`Network.bernExp_cluster_fresh`). The hyperedges at $`S`$ that were closed for the exploration are
  fresh again.
- **Two explorations.** For root sets $`A, B`$ and all functions $`\varphi, g`$ of vertex sets,

  $$E\bigl[\varphi(K_B(\omega))\thinspace g(K_A(\omega));\ A \nleftrightarrow B\bigr] = E\Bigl[\varphi(K_B(\omega))\thinspace E_{\omega'}\bigl[g(K_A(\omega' - K_B(\omega)))\bigr];\ A \nleftrightarrow B\Bigr]$$

  (`Network.bernExp_two_clusters`).

### 2.4 Operations on networks

Module `Network/Operations`.

| Operation | Effect on the clusters |
|---|---|
| `Network.union G H`: two families of hyperedges on the same vertices | join of the partitions (`Network.conn_union`) |
| `Network.map G f`: image under a vertex map | image partition (`Network.conn_map`) |
| `Network.comp G e`: relabelling of the hyperedges | unchanged (`Network.conn_comp`) |
| `Network.glue G H`: gluing along common terminals | join of the terminal partitions (`Network.termPartition_glue`) |
| `Network.pend G t`: new terminals attached by sure hyperedges | terminal partition of $`t`$ (`Network.termPartition_pend`) |
| `Network.erase G e`: the hyperedge $`e`$ becomes empty | see below |
| `Network.subdivide G`: a private vertex in every hyperedge | the cluster of $`U`$ records $`K_U(\omega)`$ and its open hyperedges (`Network.cluster_subdivide`) |
| `Network.withTarget G t`: a new vertex, joined to the vertices $`t_a`$ by new edges (module `Network/Target`) | a vertex is joined to the new one when it is joined to a $`t_a`$ whose new edge is open (`Network.conn_withTarget_none_iff`) |

`union`, `map`, `comp`, `glue`, and `pend` keep bond networks (`Network.isBond_union`,
`Network.isBond_map`, `Network.isBond_comp`, `Network.isBond_glue`, `Network.isBond_pend`).

*Peeling.* A closed hyperedge may be erased (`Network.cluster_eq_erase_of_closed`). If $`e`$ is open
and meets $`W`$, then $`K_W`$ in $`G`$ is $`K_{W \cup \mathrm{members}(e)}`$ in the network without $`e`$
(`Network.cluster_eq_erase_union`).

*Finitely many hyperedges need finitely many vertices.* A network with finitely many hyperedges is
the image of a network on a finite set of its vertices (`Network.exists_map_subtypeVal_eq`). So a
theorem for finite vertex sets often holds without this hypothesis.

**Substitution** (module `Network/Substitution`). Let every edge $`k`$ of a set of edges of $`G`$ be
replaced by its own copy of a network $`H_k`$, whose two marked vertices $`u_k \ne v_k`$ become the
ends of $`k`$ (`Network.substitute`), and let $`r_k = P(u_k \leftrightarrow v_k)`$ in $`H_k`$. Then
the old vertices are joined with the same law as in $`G`$ when the edge $`k`$ is open with
probability $`r_k`$ (`Network.bernExp_substitute`). The influence of an edge $`f`$ of the copy $`k`$
on a connection of two old vertices is the influence of $`k`$ in $`G`$ times the influence of $`f`$
on $`u_k \leftrightarrow v_k`$ in $`H_k`$ (`Network.influence_substitute`). §11.6 uses this.

### 2.5 Executable clusters and certificates

Module `Network/Executable`.

One round of closure adds to $`S`$ the members of all open hyperedges that meet $`S`$ (`Network.step`).
After $`\lvert V \rvert`$ rounds nothing is added (`Network.step_iterate_card`), and the result
`Network.clusterExec G ω U` is the cluster of $`U`$ (`Network.clusterExec_eq_cluster`). Connectivity
is therefore decidable (`Network.decidableConn`).

A finite set $`K`$ of hyperedges *certifies* an event at $`\omega`$ when every configuration that agrees
with $`\omega`$ on $`K`$ lies in the event.

- The open hyperedges that meet $`K_U(\omega)`$ certify the event $`\{K_U \supseteq K_U(\omega)\}`$
  (`Network.certifies_mem_cluster_of_openCluster`), and in particular every connection
  $`u \leftrightarrow v`$ that holds in $`\omega`$ (`Network.certifies_conn_of_mem_cluster`).
- All hyperedges that meet $`K_U(\omega)`$, open or closed, certify the exact value of the cluster
  (`Network.certifies_cluster_eq_of_exploredEdges`).

#### Traces and crossing rates

A family of sampled vertices sees the join of two partitions as the join of their traces
if it contains the common support of the two relations. `Setoid.comap_sup_of_inter_subset_range`
requires neither finiteness nor injectivity. A finite partition has an unordered index set
`Setoid.classPairs` of distinct classes. `Setoid.classMass` sums weights in any additive
commutative monoid along the quotient map.

`Network.crossingRate r π P` counts each hyperedge with representatives in both classes
exactly once. Mapping vertices commutes with this sum after pulling back the partition.
Use the connectivity partition for clusters and its join with the initial partition for
contracted networks. No second definition for ordered pairs is needed.

### 2.6 Comparison with Mathlib's product measure

Module `Network/Measure`.

For $`p : E \to [0, 1]`$ let $`\mathbb{P} = \bigotimes_e \mathrm{Ber}(p_e)`$ be the product of Mathlib's
Bernoulli measures. Then $`E_p[f(K_U)] = \int f(K_U(\omega))\, d\mathbb{P}(\omega)`$
(`Network.bernExp_cluster_eq_integral`), connection probabilities are measures of connection events
(`Network.bernProb_conn_eq_measureReal`), and the law of the terminal partition is the image of
$`\mathbb{P}`$ (`Network.termLaw_eq_map_measureReal`).

### 2.7 Induction on edges

Module `Network/EdgeInduction`.

Condition on the state of one edge $`e`$ with the ends $`x`$ and $`w`$. When $`e`$ is closed it may be
erased, and when it is open it may be contracted: `Network.contractTo x w` sends $`w`$ to $`x`$ and
fixes the other vertices, so that its kernel is $`\mathrm{block}\{x, w\}`$ (`Network.ker_contractTo`).

- **Terminal partitions.** With $`e`$ closed the terminal partition of $`G`$ is that of `G.erase e`
  (`Network.termPartition_erase`). With $`e`$ open it is that of the contracted network
  `(G.erase e).map (contractTo x w)` with the terminals `contractTo x w ∘ t`
  (`Network.termPartition_contractTo`). Hence the probability of every event of the terminal
  partition, and every value of its law, is affine in the probability of $`e`$, with the erased
  network at $`0`$ and the contracted one at $`1`$ (`Network.bernProb_termPartition_mem`,
  `Network.termLaw_eq_erase_add_contract`, `Network.termLaw_update`).
- **Joining two vertices.** In $`r \sqcup \mathrm{block}\{x, w\}`$ the points $`a`$ and $`b`$ are related
  when $`r(a, b)`$, or $`r(a, x)`$ and $`r(w, b)`$, or $`r(a, w)`$ and $`r(x, b)`$
  (`Setoid.sup_block_pair_iff'`, §1.3). So contraction makes it less likely that the terminal
  partition lies in a given lower set (`Network.bernProb_map_contractTo_le`).
- **Clusters of a root set.** Let a hyperedge $`e`$ meet the root set $`U`$. For every function $`F`$ of
  the cluster of $`U`$, the mean of $`F(K_U)`$ is affine in the probability of $`e`$: when $`e`$ is closed
  it is erased, and when it is open it is erased after its members have been added to $`U`$
  (`Network.bernExp_cluster_peel`, `Network.bernProb_cluster_peel`, and
  `Network.bernExp_cluster_update` for a changed probability of $`e`$). The same holds in $`\omega - S`$
  for a hyperedge without members in $`S`$ (`Network.bernExp_cluster_avoid_peel`).

*Inductions.* `Network.IsBond.induction_at` proves a statement for all bond networks and terminal
maps from two cases: no edge joins the terminal $`t_i`$ to another vertex, and the step from the
erased and the contracted network along an edge $`\{t_i, w\}`$ with $`w \ne t_i`$. The measure is the
number of edges with two different members. `Network.induction_rootSet` does the same for a root set
$`U`$ and hyperedges of any size. The first case is that no hyperedge meets $`U`$. In the step a
hyperedge that meets $`U`$ is erased, once without a change of $`U`$ and once with its members added to
$`U`$.

## 3. Terminal-Partition Law Spaces, Gluing Algebra, and Bridges

### 3.1 Laws and classes of laws

Modules `Law/Basic` and `Law/BiasSlope`.

The law of the terminal partition of a network is the function
$`\pi \mapsto P_p(\mathrm{termPartition}(\omega) = \pi)`$ on partitions of $`T`$ (`Network.termLaw`).
The vertices that are not terminals are called *hidden*. For site percolation on a graph with the
vertices $`T \sqcup K`$, the terminals are open and only the hidden sites, those in $`K`$, are random
(`siteLaw`). The values of `Network.termLaw` lie in $`[0, 1]`$ for $`p \in [0, 1]^E`$
(`Network.termLaw_nonneg`, `Network.termLaw_le_one`), and their sum is one for every real $`p`$
(`Network.sum_termLaw_eq_one`).

For a terminal set $`T`$ the library has four sets of laws in $`\mathbb{R}^{\mathrm{Setoid}\, T}`$:

- `hyperLaws T`: laws of finite hyperedge networks;
- `bondLaws T`: laws of finite bond networks, written $`\mathcal{P}_n`$ for $`T = \mathrm{Fin}\, n`$;
- `siteLaws T`: laws of site percolation on finite graphs, written $`\mathcal{S}_n`$, with the closure
  $`\overline{\mathcal{S}}_n`$;
- `bondClosure T`: the closure $`K(T)`$ of `bondLaws T`, written $`K_n`$.

The law is continuous in the biases (`Network.continuous_termLaw`), and at the bias vector of a
configuration $`\omega`$, with the biases $`0`$ and $`1`$ only, it is the point mass at the terminal
partition of $`\omega`$ (`Network.termLaw_ite`). The closure of any set of laws of hyperedge networks
is compact (`isCompact_closure_of_subset_hyperLaws`).

**One probability at a time** (module `Law/BiasSlope`). The law is affine in the probability of each
hyperedge $`i`$: $`\nu(p_i \mapsto s) = \nu + (s - p_i)\, \Delta_i`$
(`Network.termLaw_update_eq_add_sub_smul_lawDiff`, `Network.termLaw_update_eq_add_smul_lawDiff`),
where the slope $`\Delta_i`$ (`Network.lawDiff`) is the law with $`i`$ open minus the law with $`i`$
closed (`Network.lawDiff_eq_sub`, `Network.lawDiff_apply_eq_sub`) and does not depend on $`p_i`$.
For $`p \in [0, 1]^E`$ its $`\ell^1`$ norm is at most $`2`$ (`Network.sum_abs_lawDiff_le_two`). A
sharper bound uses the *influence* $`I_i^{xy}`$ of $`i`$ on $`\{x \leftrightarrow y\}`$, the
probability that $`i`$ is *pivotal*: that $`x`$ and $`y`$ are joined if $`i`$ is open and not joined
if $`i`$ is closed. The partition changes with $`i`$ only if $`i`$ is pivotal for some pair of
terminals, so this has probability at most $`q_i = \sum_{\{x, y\}} I_i^{xy}`$, over the unordered
pairs of terminals (`Network.bernProb_termPartition_update_ne_le`). Hence no coordinate of
$`\Delta_i`$ exceeds $`q_i`$ in absolute value, and $`\sum_\pi \Delta_i(\pi)^2 \le 2 q_i^2`$
(`Network.sum_sq_lawDiff_le`). §7.8 and §10.3 use the slope.

### 3.2 Comparison of the classes

Module `Law/Classes`. It defines two more classes: `boundedBondLaws T h m`, the laws of bond
networks with $`h`$ hidden vertices and $`m`$ edges (of any probabilities, also $`0`$, so that $`h`$
and $`m`$ are upper bounds), and `rankLaws T k`, the laws of networks whose hyperedges have at most
$`k`$ members, so that `rankLaws T 2 = bondLaws T` (`rankLaws_two`).

- **Normal form.** The law of a finite network with any terminal map $`t : T \to V`$, injective or
  not, is the law of a network on $`T \sqcup \{1, \dots, h\}`$ with the labels $`\{1, \dots, m\}`$,
  and bond networks stay bond networks (`Network.exists_termLaw_eq`). Hence every such law belongs
  to its class (`Network.termLaw_mem_hyperLaws`, `Network.termLaw_mem_bondLaws`). Hyperedges with at
  most one member may be dropped (`Network.termLaw_comp_of_card_le_one`), and hyperedges with the
  same members may be merged to one, which is open if one of them is open
  (`Network.termLaw_eq_of_members_eq`, module `Law/Merge`).
- **Site and hyperedge percolation.** For finite $`T`$, `siteLaws T = hyperLaws T`
  (`siteLaws_eq_hyperLaws`). Bond laws are hyperedge laws (`bondLaws_subset_hyperLaws`).
- **Compactness.** `bondClosure T` is compact (`isCompact_bondClosure`, a case of
  `isCompact_closure_of_subset_hyperLaws`). Its points have nonnegative coordinates, and for finite
  $`T`$ the coordinates add up to one (`nonneg_of_mem_bondClosure`, `sum_eq_one_of_mem_bondClosure`).

### 3.3 Join and trace

Modules `Law/Algebra` and `Law/Probability`. The terminal sets are finite.

The *join* $`\mu \vee \nu`$ is the law of $`\sigma \sqcup \tau`$ for independent partitions
$`\sigma, \tau`$ with the laws $`\mu, \nu`$ (`lawJoin`). The *trace* of $`\mu`$ along $`f : T' \to T`$ is
the law of $`\sigma.\mathrm{comap}\, f`$ (`lawComap`). Both are push-forwards of mass vectors
(`BernoulliCube.pushMass`): of the product of $`\mu`$ and $`\nu`$ under $`\sqcup`$
(`lawJoin_eq_pushMass`), and of $`\mu`$ under $`\sigma \mapsto \sigma.\mathrm{comap}\, f`$
(`lawComap_eq_pushMass`).

- The join is commutative and associative (`lawJoin_comm`, `lawJoin_assoc`), the trace is functorial
  (`lawComap_id`, `lawComap_comp`), keeps the total mass (`sum_lawComap`), and along an equivalence
  is undone by the inverse (`lawComap_lawComap_symm`), and both are continuous
  (`continuous_lawJoin`, `continuous_lawComap`).
- Gluing two networks along the terminals joins their laws (`Network.termLaw_glue`), and changing
  the terminal map takes the trace (`Network.lawComap_termLaw`).
- `hyperLaws`, `bondLaws`, and `bondClosure` are closed under both operations
  (`lawJoin_mem_hyperLaws`, `lawJoin_mem_bondLaws`, `lawJoin_mem_bondClosure`,
  `lawComap_mem_hyperLaws`, `lawComap_mem_bondLaws`, `lawComap_mem_bondClosure`).

**Probabilities under a law.** The probability `lawProb μ A` of a set $`A`$ of partitions (§1.9) is
also written $`\mu(A)`$ or $`P_\mu(A)`$. `connProb μ i j` is the probability that $`i`$ and $`j`$
are joined, and `isolProb μ i` the probability that $`i`$ is *isolated*, that is, joined to no other
terminal. For the law of a network these are the probabilities of the corresponding events
(`lawProb_termLaw`, `connProb_termLaw`, `isolProb_termLaw`). They are continuous in $`\mu`$, so an
inequality between them that holds for all bond networks holds on `bondClosure T`
(`bondClosure_subset_of_forall_termLaw_mem`). Under a trace an event has the probability of its
preimage (`lawProb_lawComap`).

The distribution function $`F_\mu(\pi) = P_\mu(\sigma \le \pi)`$ is multiplicative under joins,
$`F_{\mu \vee \nu} = F_\mu F_\nu`$ (`lawProb_Iic_lawJoin`), because $`\sigma \sqcup \tau \le \pi`$
exactly when $`\sigma \le \pi`$ and $`\tau \le \pi`$. The terminal $`i`$ is isolated exactly when
the partition lies below $`\mathrm{alone}\ i`$, the partition with the blocks $`\{i\}`$ and
$`\{i\}^c`$ (`isolProb_eq_lawProb_Iic`), so isolation probabilities multiply under joins as well
(`isolProb_lawJoin`).

### 3.4 Terminal laws as finite image laws

Module `Law/ImageLaws`.

In the library `PosetLaws`, a finite image law on a poset $`P`$ is the law of a monotone
function of finitely many independent bits with values in $`P`$. The terminal partition is such a
function with values in `Setoid T`. Hence `hyperLaws T` and `bondLaws T` lie in
`finiteImageLaws (Setoid T)` (`hyperLaws_subset_finiteImageLaws`,
`bondLaws_subset_finiteImageLaws`), and `bondClosure T` lies in its closure
(`bondClosure_subset_closure_finiteImageLaws`). Finite image laws are closed under the image of the
terminals: for $`f : T \to T'`$ the law of $`\sigma.\mathrm{map}\, f`$ is again a finite image law,
because $`\sigma \mapsto \sigma.\mathrm{map}\, f`$ is monotone (`lawMap_mem_finiteImageLaws`;
`lawMap` is defined in §3.5). For $`x \le y`$ the law of one random bit with the values $`x`$ and
$`y`$ is a finite image law (`coinLaw_mem_finiteImageLaws`).

### 3.5 Transformations of laws

Modules `Law/Transform` (the operations on laws), `Law/HyperedgeLaw`, `Law/Star`, and
`Law/TransformClasses` (the networks that realize them, and the closure of the classes). The
terminal sets are finite.

Besides the join and the trace (§3.3), two operations act on laws, images and thinning, and both map
laws of bond networks to laws of bond networks. Two special families of laws, those of one hyperedge
and of one star, serve as building blocks.

- **Images.** `lawMap f μ` is the law of $`\sigma.\mathrm{map}\, f`$ along $`f : T \to T'`$:
  relabelling, identification of terminals, and new isolated terminals. On a network it moves the
  terminals along $`f`$ (`Network.lawMap_termLaw`), and along an injective $`f`$ the trace undoes it
  (`lawComap_lawMap`).
- **Thinning.** `lawThin i q μ` is the law after the terminal $`i`$ has been moved to the end of a new
  edge of probability $`q`$. With probability $`1 - q`$ the terminal is cut off by $`\mathrm{detach}_i`$
  (`detach`), so $`\mathrm{thin}_i^q\, \mu = q\, \mu + (1 - q)\, (\mathrm{detach}_i)_* \mu`$
  (`lawThin_eq_pushMass`). On a network this is `Network.thin`, in which the old vertex of $`i`$
  becomes hidden (`Network.termLaw_thin`). A partition in which $`i`$ is joined to another terminal
  keeps the fraction $`q`$ of its mass (`lawThin_apply_of_rel`); the finest partition gains the masses
  of the partitions in which $`i`$ is joined to one other terminal only,

  $$\mathrm{thin}_ i^q\thinspace \mu(\bot) = \mu(\bot) + (1 - q) \sum_{j \ne i} \mu(\mathrm{block}\lbrace i, j\rbrace)$$

  (`lawThin_apply_bot`); and $`i`$ is isolated with probability
  $`q\, P_\mu(i \text{ isolated}) + (1 - q) \sum_\pi \mu(\pi)`$ (`isolProb_lawThin_self`).
  Connections of $`i`$ are multiplied by $`q`$, and the other connections do not change
  (`connProb_lawThin_left`, `connProb_lawThin_of_ne`).
- **One hyperedge** (module `Law/HyperedgeLaw`). `hyperedgeLaw S q` is the law of one hyperedge with
  the members $`S`$ and the probability $`q`$ (`Network.termLaw_single`): one random bit with the
  values $`\bot`$ and $`\mathrm{block}(S)`$ (`lawProb_hyperedgeLaw`).
- **One star** (module `Law/Star`). `starLaw q` is the law of one hidden vertex joined to each
  terminal $`i`$ by an edge of probability $`q_i`$: the open arms form a set $`S`$ and the partition is
  $`\mathrm{block}(S)`$ (`starLaw_apply`, `lawProb_starLaw`). A block $`S`$ with $`\lvert S \rvert \ge 2`$
  has the mass $`\prod_{i \in S} q_i \prod_{i \notin S} (1 - q_i)`$ (`starLaw_block`), every other
  partition except $`\bot`$ the mass $`0`$ (`starLaw_eq_zero`), the total mass is one (`sum_starLaw`),
  two terminals are joined with probability $`q_i q_j`$ (`connProb_starLaw`), and all of them, if
  there are at least two, with probability $`\prod_i q_i`$ (`starLaw_top`). Stars are used on three
  terminals (§7.7) and for hub networks (§10.4).

Images are linear in the law (`lawMap_add`, `lawMap_smul`), and so are traces and joins with a fixed
law (`lawComap_add`, `lawComap_smul`, `lawJoin_add_right`, `lawJoin_smul_right`, in `Law/Algebra`).

**Closure of the classes.** The classes `bondLaws`, `bondClosure`, and `rankLaws T k` with $`k \ge 2`$
are closed under images, thinning with $`q \in [0, 1]`$, joins, and traces (`lawMap_mem_bondLaws`,
`lawThin_mem_bondLaws`, `lawMap_mem_bondClosure`, `lawThin_mem_bondClosure`, `lawMap_mem_rankLaws`,
`lawThin_mem_rankLaws`, `lawJoin_mem_rankLaws`, `lawComap_mem_rankLaws`; for the joins and traces of
the first two see §3.3). The counting versions add the hidden vertices and the edges: the join of
laws in `boundedBondLaws T h m` and `boundedBondLaws T h' m'` lies in
`boundedBondLaws T (h + h') (m + m')` (`lawJoin_mem_boundedBondLaws`), thinning adds one hidden
vertex and one edge (`lawThin_mem_boundedBondLaws`), and one edge lies in `boundedBondLaws T 0 1`
(`hyperedgeLaw_mem_boundedBondLaws`). These statements rest on the counting normal form: a bond
network with the hidden vertices $`A`$ and the edges $`E`$ has a law in `boundedBondLaws T |A| |E|`
(`Network.termLaw_mem_boundedBondLaws`).

### 3.6 The rank hierarchy

Module `Law/HyperedgeRank`.

**Theorem (`Network.isolProb_termLaw_mul_le`, `Network.termLaw_bot_mul_termLaw_top_le`).** Let a
network have $`r \ge 3`$ terminals and hyperedges with fewer than $`r`$ members. Let $`\mu`$ be the
law of its terminal partition, and let $`I`$ be the probability that a given terminal $`i`$ is
isolated. Then

```math
I\, (1 - I) \le (r - 2)\bigl(1 - \mu(\bot) - \mu(\top)\bigr), \qquad \mu(\bot)\, \mu(\top) \le (r - 2)\bigl(1 - \mu(\bot) - \mu(\top)\bigr).
```

So if $`I`$ is neither close to $`0`$ nor close to $`1`$, the partitions between $`\bot`$ and
$`\top`$ cannot be rare. The second inequality follows from the first, since
$`\mu(\bot) \le I \le 1 - \mu(\top)`$.

*Proof.* Let $`\Pi`$ be the terminal partition, and $`C_j(X)`$ the cluster of the terminal $`j`$ in
a configuration $`X`$. Let $`X, Y`$ be independent configurations. Let $`F_0`$ be $`X`$ with the
hyperedges that meet $`C_i(X)`$ taken from $`Y`$, and let $`F_j`$, $`j \ne i`$, be $`X`$ with only
those of them taken from $`Y`$ that do not meet $`C_j(X)`$ (`Network.resampleProtected`, §4.7). Then
$`F_0`$ is independent of $`C_i(X)`$, and $`F_0`$ and every $`F_j`$ have the law of $`X`$. So
$`I (1 - I)`$ is the probability that $`i`$ is isolated in $`X`$ and not isolated in $`F_0`$.

Suppose that this occurs and that all terminals are separated in $`X`$. Then for some $`j \ne i`$
the terminal $`j`$ is isolated in $`F_j`$ and $`i`$ is not
(`Network.exists_isolated_of_resampleProtected`). To see this, follow an open chain of $`F_0`$ from
$`i`$ up to the first hyperedge $`e`$ that meets another cluster $`C_l(X)`$, $`l \ne i`$. One member
of $`e`$ lies in none of the clusters $`C_j(X)`$, $`j \ne i`$, and $`e`$ has fewer than $`r`$
members, so $`e`$ misses some $`C_j(X)`$ with $`j \ne i`$. In $`F_j`$ the chain up to $`e`$ and the
cluster $`C_l(X)`$ are still open, so $`i`$ is joined to $`l`$, and $`C_j(X)`$ is still the cluster
of $`j`$. Hence

```math
I\, (1 - I) \le P(i \text{ isolated},\; \Pi \ne \bot) + \sum_{j \ne i} P(j \text{ isolated},\; i \text{ not isolated})
```

(`Network.bernProb_isolated_mul_le_sum`). The right side is the mean of a function of $`\Pi`$ that
vanishes at $`\bot`$ and $`\top`$ and is at most $`r - 2`$ elsewhere
(`Network.bernProb_isolated_add_sum_le`). $`\square`$

- **Closure (`isolProb_mul_le_of_mem_closure_rankLaws`, `mul_le_of_mem_closure_rankLaws`).** The
  inequalities hold on the closure of `rankLaws T (r - 1)`.
- **Strict hierarchy (`closure_rankLaws_ssubset`; `HyperedgeRankStrict`).** For $`2 \le k`$ below the
  number of terminals, the closure of `rankLaws T k` is a proper subset of the closure of
  `rankLaws T (k + 1)`. One hyperedge with $`k + 1`$ members $`S`$, open with probability $`\tfrac{1}{2}`$
  and traced to $`S`$, has $`\mu(\bot) = \mu(\top) = \tfrac{1}{2}`$ (`exists_mem_rankLaws_half`), which
  violates the bound for the $`r = k + 1`$ terminals of $`S`$. Traces map the closure of `rankLaws T k`
  into the closure of `rankLaws S k` (§3.5), so this law of one hyperedge is not in the closure of
  `rankLaws T k`.

For $`k = 2`$ and at least three terminals this says that the closed law space of bond networks is a
proper subset of the closure of the laws with hyperedges of at most three members.

### 3.7 Separation and non-convexity

Modules `Law/Separation`, `Law/TwoValues`, and `Law/FourTerminals`.

Two inequalities hold on closures of law spaces. Simple laws that violate one of them show that some
of these spaces are different, or not convex. Write $`a \sim b`$ if the partition joins $`a`$ and $`b`$.

- **Harris' inequality (`lawProb_mul_le_lawProb_inter`).** Under a law in the closure of
  `finiteImageLaws (Setoid T)` (§3.4), two up-sets $`A, B`$ of partitions satisfy
  $`\mu(A)\, \mu(B) \le \mu(A \cap B)`$: for the law of an increasing function of independent bits,
  $`A`$ and $`B`$ pull back to increasing events of the cube.
- **Separated clusters repel (`lawProb_not_rel_mul_le`).** Under a law in the closure of
  `hyperLaws T`, with $`D = \{a \nsim c\}`$,

  $$\mu(D)\thinspace \mu(D \cap \lbrace a \sim b\rbrace \cap \lbrace c \sim d\rbrace) \le \mu(D \cap \lbrace a \sim b\rbrace)\thinspace \mu(D \cap \lbrace c \sim d\rbrace).$$

  For a network this is the case of two increasing events of §5.2
  (`Network.bernProb_disjoint_cluster_inter_le`).

- **Sites against increasing functions (`closure_siteLaws_ssubset`; `SiteLawsEqImageLawsIff`).** For
  four distinct terminals $`a, b, c, d`$ let $`\pi`$ have the blocks $`\{c, d\}`$ and $`\{c, d\}^c`$. The
  fair bit with the values $`\bot`$ and $`\pi`$ violates repulsion: the left side is
  $`1 \cdot \tfrac{1}{2}`$ and the right side $`\tfrac{1}{2} \cdot \tfrac{1}{2}`$. Since
  `siteLaws T = hyperLaws T` (§3.2), the closure of the site laws is a proper subset of the closure
  of the finite image laws when $`\lvert T \rvert \ge 4`$. For at most three terminals the two sets
  are equal (§7.7, `finiteImageLaws_eq_siteLaws`), so the two closures agree exactly when
  $`\lvert T \rvert \le 3`$ (`closure_siteLaws_eq_iff`).
- **No convexity (`not_convex_of_bondLaws_subset`).** For three distinct terminals the mean of the
  point masses at $`\mathrm{block}\{a, b\}`$ and $`\mathrm{block}\{a, c\}`$ violates Harris' inequality
  for $`\{a \sim b\}`$ and $`\{a \sim c\}`$: $`\tfrac{1}{4} > 0`$. Point masses are laws of bond networks
  with sure edges, so no set between `bondLaws T` and the closure of `finiteImageLaws (Setoid T)` is
  convex when $`\lvert T \rvert \ge 3`$.

**Laws with two values** (module `Law/TwoValues`). Let $`\sigma, \pi`$ be partitions of $`T`$ and
$`0 < t < 1`$, and let $`\lambda`$ have the mass $`1 - t`$ at $`\sigma`$ and $`t`$ at $`\pi`$.

- $`\lambda`$ lies in the closure of `finiteImageLaws (Setoid T)` exactly when $`\sigma \le \pi`$ or
  $`\pi \le \sigma`$ (`coinLaw_mem_closure_finiteImageLaws_iff`).
- $`\lambda`$ lies in the closure of `hyperLaws T` exactly when one of the partitions arises from
  the other by uniting some of its blocks to one block (`coinLaw_mem_closure_hyperLaws_iff`).
- For $`k \ge 2`$, $`\lambda`$ lies in the closure of `rankLaws T k` exactly when one of the
  partitions arises from the other by uniting at most $`k`$ blocks
  (`coinLaw_mem_closure_rankLaws_iff`).

If the condition holds, no limit is needed: one random bit, or one random hyperedge together with
sure edges, has the law $`\lambda`$ (`coinLaw_mem_finiteImageLaws`,
`coinLaw_sup_block_mem_rankLaws`).

**One switch for two edges** (module `Law/FourTerminals`). Under a law in the closure of
`hyperLaws T` let $`m`$ be the probability that $`a \sim b`$ and $`c \sim d`$ but $`a \nsim c`$, and
$`q`$ the probability that $`a \nsim b`$, $`c \nsim d`$, and $`a \nsim c`$. The repulsion of
separated clusters gives $`\sqrt m + \sqrt q \le 1`$ (`sqrt_lawProb_add_sqrt_lawProb_le_one`). The
*switch* is the law on four terminals of one fair bit with the values $`\bot`$ and $`ab \mid cd`$
(`switchLaw`); here $`m = q = \tfrac12`$. Its least total variation distance from the closure of the
network laws is $`\sqrt2 - 1`$ (`isLeast_tvDist_switchLaw`), and the law of two independent edges
$`ab`$ and $`cd`$ that are open with probability $`1 / \sqrt2`$ has this distance
(`tvDist_twoEdges_switchLaw`).

**Total variation and patterns of up-sets** (used in §10). The *total variation distance* of two
laws is $`\tfrac12 \sum_\pi \lvert \mu(\pi) - \nu(\pi) \rvert`$ (`tvDist`, in `PosetLaws`). The
probabilities of a set of partitions under two laws of the same total mass differ by at most this
distance (`abs_lawProb_sub_le_tvDist`), and under a law of the closure of
`finiteImageLaws (Setoid T)` probabilities lie in $`[0, 1]`$ (`lawProb_mem_Icc_of_mem_closure`). If
$`J`$ and $`K`$ are disjoint and the up-sets $`U_a`$, $`a \in J \cup K`$, have pairwise covariances
at most $`\eta`$ under such a law, then the probability that those of $`J`$ occur and those of $`K`$
do not is within $`2^{\lvert K \rvert} (\lvert J \rvert + \lvert K \rvert)^2 \eta`$ of
$`\prod_J P(U_a) \prod_K (1 - P(U_a))`$ (`abs_lawProb_pattern_sub_le`, by association and
inclusion–exclusion). The *complement test* bounds a covariance from above. Let $`C`$ and $`H`$ be
up-sets and $`A`$ any set, such that $`P(A) + P(C)`$ differs from $`1`$ by at most $`\eta_1`$, and
$`P(A \cap H) + P(C \cap H)`$ from $`P(H)`$ by at most $`\eta_2`$. Then
$`P(A \cap H) - P(A) P(H) \le \eta_1 + \eta_2`$ (`lawProb_inter_sub_mul_le_of_compl`).

### 3.8 Complete graphs, and counting with colours

Modules `Network/CompleteGraph`, `Law/SeparatedTerminals`, and `Tools/Order/FreeClassCount`.

**Complete graphs.** Let every edge of the complete graph on $`n`$ vertices be closed with
probability $`q`$. Outside the graph let there be points, divided into blocks $`j \in J`$, and let
every vertex be joined to the block $`j`$ with probability $`1 - t_j`$; all these connections are
independent. The component of a vertex in the graph is a given set of $`k`$ vertices with
probability $`c_k\, q^{k(n - k)}`$ (`bernProb_componentIn_eq_mul`, `bernProb_componentIn_self`),
where $`c_k`$ is the probability that the graph on $`k`$ vertices is connected. So $`c_k`$, and the
probability that no two blocks are joined, satisfy recursions (`completeConn_eq`, `completeSep_eq`)
and can be calculated exactly (`bernProb_completeGraph_conn_eq_top`, `termLaw_completeNetwork_bot`).

**Counting with colours.** If a network consists of parts that have only the points of a finite set
$`Z`$ in common, the probability $`F(\pi)`$ that no two points of different classes of a partition
$`\pi`$ of $`Z`$ are joined is a product over the parts (§3.3). The terminals are points of $`Z`$.
Let $`\tau`$ be a partition of the terminals with $`k`$ classes. Then no two terminals of different
classes of $`\tau`$ are joined with probability

```math
\sum_{\pi} (-1)^{\ell} (k - 1)\, k \cdots (k + \ell - 2)\, F(\pi),
```

where $`\pi`$ runs over the partitions of $`Z`$ that induce $`\tau`$ on the terminals, and $`\ell`$
is the number of classes of $`\pi`$ without a terminal (`lawProb_comap_le_eq_sum`). For three
terminals the coefficients are $`(-1)^\ell (\ell + 1)!`$ for the event that no two are joined, and
$`(-1)^\ell\, \ell!`$ for the event that a given one is isolated (`Network.termLaw_bot_eq_sum`,
`Network.isolProb_termLaw_eq_sum`).

*Proof.* Let $`w(\ell)`$ be the coefficient. It is enough that for every $`\sigma`$ that joins no
terminals of different classes of $`\tau`$ the weights $`w(\ell)`$ of the partitions
$`\pi \ge \sigma`$ that induce $`\tau`$ have the sum $`1`$
(`Setoid.sum_colourWeight_freeCount_of_le`). Remove the points that are not terminals one after the
other. (If $`\sigma \ne \bot`$, take its classes in the place of the points.) A partition of the
remaining points with $`k + \ell`$ classes extends to the removed point in $`k + \ell`$ ways with
$`\ell`$ classes without a terminal and in one way with $`\ell + 1`$, and
$`(k + \ell)\, w(\ell) + w(\ell + 1) = w(\ell)`$. $`\square`$

### 3.9 Independent leaves and terminal thinning

`Law/AttachLeaves` glues the law of an independent star, with its centre retained, to an old
terminal law. If their images meet only at the root, restriction recovers both laws
(`attachLeaves_traces`). Thus all old pair probabilities are unchanged. The root-to-leaf
probability is $`q_i`$, and two different leaves connect with probability $`q_i q_j`$
(`attachLeaves_spec`). In `thinTerminals` a fresh edge replaces the contact at each listed
terminal. With no repeated labels, a pair probability acquires one factor for each listed
endpoint (`connProb_thinTerminals`). The construction preserves bond and higher rank bounds
allowing bonds, and preserves site realizability.

## 4. Monotone Elimination, Normal Forms, Two Separated Roots, and Kozma–Nitzan Gluing

Fix a finite hyperedge network $`G`$ and $`p \in [0, 1]^E`$. Write $`C_U = K_U(\omega)`$,
$`C_u = C_{\{u\}}`$, and $`E[Y; \mathcal{H}] = E[Y \mathbf{1}_{\mathcal{H}}]`$. Functions $`F`$ of vertex
sets are *monotone* if $`S \subseteq S'`$ implies $`F(S) \le F(S')`$. The index $`*`$ in
$`\mathop{\mathrm{Cov}}\nolimits_*`$, $`E_*`$, $`\mathop{\mathrm{Var}}\nolimits_*`$ marks the law conditioned on the event that is
named there. The Lean statements multiply such inequalities and identities by a power of the
probability of this event (§1.2); only the conditional form of the covariance transfer (§4.2) is
stated with quotients. Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapters 14–15 and 25).

### 4.1 Weights of a cluster that avoids a set

Modules `Elimination/Defs` and, for the least relay value and the largest value on a set,
`Elimination/Extremes`.

| Notation | Meaning | Lean |
|---|---|---|
| $`E[F(C_U);\, U \nleftrightarrow B]`$ | weight of $`F`$ | `Network.rootedWeight G p U B F` |
| $`q_B(U) = P(U \nleftrightarrow B)`$ | probability to avoid $`B`$ | `Network.avoidProb G p U B` |
| $`p_B(u, z) = P(u \leftrightarrow z,\, u \nleftrightarrow B)`$ | probability to meet $`z`$ and avoid $`B`$ | `Network.meetProb G p B u z` |
| $`a_B^F(u) = E[F(C_u);\, u \nleftrightarrow B]`$ | weight for one root | `Network.rootedWeight G p {u} B F` |
| $`m_B^F(u) = a_B^F(u) / q_B(u)`$ | level; $`0`$ if $`q_B(u) = 0`$ | `Network.level G p B F u` |
| $`g^1(W) = E[g(K_U(\omega - W))]`$ | response to the deletion of $`W`$ | `Network.response G p U g W` |
| $`\min_{a \in A \cap S} c_a`$ | relay minimum; $`0`$ if $`A \cap S = \varnothing`$ | `relayMin A c S` |
| $`\max_{v \in S} w_v`$ | cluster maximum; $`0`$ if $`S = \varnothing`$ | `clusterMax w S` |

The weights are linear and monotone in $`F`$ (`Network.rootedWeight_add`,
`Network.rootedWeight_const_mul`, `Network.rootedWeight_mono`), and all of them vanish when
$`q_B(U) = 0`$ (`Network.rootedWeight_eq_zero`). On $`u \nleftrightarrow B`$, either
$`u \leftrightarrow z`$ and $`C_u = C_z`$, or $`u`$ avoids $`z`$ as well:

```math
a_B^F(u) = E[F(C_z) \mathbf{1}\{u \in C_z\};\; z \nleftrightarrow B] + a_{\{z\} \cup B}^F(u)
```

(`Network.rootedWeight_split`). Outside its cluster the configuration is fresh: for all functions
$`\varphi`$ and $`H`$, in the mean of $`\varphi(C_U)\, H(C_U, \omega - C_U)`$ over
$`U \nleftrightarrow B`$ the second factor may be replaced by its mean $`E'[H(C_U, \omega' - C_U)]`$
over an independent copy $`\omega'`$ of $`\omega`$ (`Network.rootedWeight_mul_fresh`).

### 4.2 Covariance transfer

Module `Elimination/Transfer`.

The *double exploration kernel* $`T`$ moves from $`S`$ to $`K_U(\omega - K_B(\omega - S))`$
(`Network.avoidKernel`, a matrix indexed by vertex sets). It is stochastic
(`Network.avoidKernel_mem_rowStochastic`), preserves monotone functions
(`Network.monotone_avoidKernel_mulVec`), and leaves the law of $`C_U`$ on $`\{U \nleftrightarrow B\}`$
invariant (`Network.rootedLaw_vecMul_avoidKernel`). By regeneration (§2.2),

```math
T(S, S') \ge P(C_U = S',\; U \nleftrightarrow B) \qquad \text{for all } S, S'
```

(`Network.rootedLaw_le_avoidKernel`). So one step contracts oscillations by the factor
$`1 - q_B(U)`$ (`Network.avoidKernel_mulVec_sub_le`). If $`q_B(U) > 0`$, some state $`S_0`$ has
positive mass on the right, and §1.4 applies with $`z_0 = S_0`$. For monotone $`f`$ this gives a
monotone potential $`h`$ with $`h - Th = f - E[f(C_U) \mid U \nleftrightarrow B]`$
(`Markov.neumannPotential_sub_mulVec`).

Let $`q = q_B(U) > 0`$, let $`f`$ be monotone, and let $`P_*`$, $`E_*`$, $`\mathop{\mathrm{Cov}}\nolimits_*`$ refer to the
law given $`U \nleftrightarrow B`$. In each of the next three statements $`h`$ depends on $`f`$ and not on
$`J`$, and $`J`$ is an arbitrary real function of vertex sets.

- **Potential form (`Network.exists_potential`).** There is a monotone $`h`$ such that for every $`J`$

  $$q \mathop{\mathrm{Cov}}\nolimits_\ast\bigl(f(C_U), J(C_U)\bigr) = E\bigl[(h(C_U) - h^1(C_B))\thinspace J(C_U);\ U \nleftrightarrow B\bigr].$$

  By the equation for $`h`$ the left side is $`E[(h - Th)(C_U)\, J(C_U);\; U \nleftrightarrow B]`$, and
  in the mean against $`J(C_U)`$ the factor $`(Th)(C_U)`$ may be replaced by $`h^1(C_B)`$
  (`Network.rootedWeight_mul_avoidKernel_mulVec`).
- **Monotone covariance transfer, fresh-exterior form (`Network.exists_transfer`).** There is a
  monotone $`h \ge 0`$ such that for every $`J`$

  $$q \mathop{\mathrm{Cov}}\nolimits_\ast\bigl(f(C_U), J(C_U)\bigr) = E\Bigl[\mathop{\mathrm{Cov}}\nolimits_{\omega'}\bigl(h(K_U(\omega' - C_B)),\thinspace J(K_U(\omega' - C_B))\bigr);\ U \nleftrightarrow B\Bigr].$$

  Here $`\omega'`$ is an independent copy of $`\omega`$, and the inner covariance is taken over
  $`\omega'`$ with $`C_B`$ fixed. Given $`C_B`$, the cluster $`C_U`$ has the law of $`K_U(\omega' - C_B)`$
  (§2.3), and $`h^1(C_B)`$ is the mean of $`h(C_U)`$. Subtracting the constant $`h(\varnothing)`$ from the
  potential makes it nonnegative and changes no covariance.
- **Monotone covariance transfer, conditional form (`Network.exists_avoidCov_eq_avoidCondCov`;
  `CovarianceTransfer`).** With the same $`h`$, for every $`J`$

  $$\mathop{\mathrm{Cov}}\nolimits_\ast\bigl(f(C_U), J(C_U)\bigr) = E_\ast\Bigl[\mathop{\mathrm{Cov}}\nolimits_\ast\bigl(h(C_U), J(C_U) \mid C_B\bigr)\Bigr].$$

  The two sides are `Network.avoidCov` and `Network.avoidCondCov` (module `Elimination/Defs`); the
  second is the sum over the values $`W`$ of $`C_B`$ with $`U \cap W = \varnothing`$ of $`P_*(C_B = W)`$
  times the covariance under $`P_*(\cdot \mid C_B = W)`$, built from $`E[F(C_U);\, C_B = W]`$
  (`Network.clusterWeight`). Given $`C_B = W`$, the cluster of $`U`$ has the law of $`K_U(\omega' - W)`$
  (`Network.clusterWeight_eq_mul_response`, with `Network.bernExp_eq_sum_clusterWeight`). So the
  conditional covariance is the covariance in the fresh exterior
  (`Network.avoidCondCov_eq_bernExp`), and the fresh-exterior form applies.
- **Conditional association (`Network.rootedWeight_mul_le`).** For monotone $`f, g`$ of any sign, and
  also for $`q = 0`$,

  $$E[f(C_U);\thinspace U \nleftrightarrow B] \cdot E[g(C_U);\thinspace U \nleftrightarrow B] \le q \cdot E[f(C_U) g(C_U);\thinspace U \nleftrightarrow B].$$

  This is the transfer with $`J = g`$: each covariance in the fresh exterior is nonnegative by Harris'
  inequality. For $`f, g \ge 0`$ it is also the case $`X = Y = B`$ of the two-set inequality (§5.1), and
  adding constants to $`f`$ and $`g`$ gives any sign. Theorem 1.3 of `BHK06` (§5) is the same inequality
  for functions of the set of open edges of the cluster.

### 4.3 External representation

Module `Elimination/External`.

For $`W^S = K_B(\omega - S)`$ the *external weight* of $`h`$ is

```math
\Psi(S) = E\bigl[h(K_U(\omega - W^S)) - h(K_U(\omega - S));\; U \cap W^S = \varnothing\bigr]
```

(`Network.externalWeight`). For monotone $`h`$ it is nonnegative and monotone
(`Network.externalWeight_nonneg`, `Network.externalWeight_mono`).

**Theorem (`Network.exists_external`; `ExternalRepresentation`).** Let $`q_B(U) > 0`$ and let $`f`$ be
monotone. There is a monotone $`\Psi \ge 0`$ such that for all $`u \in V`$ at once

```math
q_B(U) \mathop{\mathrm{Cov}}\nolimits_*\bigl(f(C_U), \mathbf{1}\{u \in C_U\}\bigr) = E\bigl[\Psi(C_u);\; u \nleftrightarrow U \cup B\bigr].
```

Here $`\mathop{\mathrm{Cov}}\nolimits_*`$ is the covariance given $`U \nleftrightarrow B`$, and $`\Psi`$ is the
external weight of the potential $`h`$ of §4.2. For the proof let $`R = h(C_U) - h^1(C_B)`$ on
$`U \nleftrightarrow B`$ and $`R = 0`$ elsewhere. By the potential form with
$`J(S) = \mathbf{1}\{u \in S\}`$ the left side is $`E[R;\, u \in C_U]`$. Given $`C_B`$, the mean of $`R`$ is
zero, so $`E[R] = 0`$ and $`E[R;\, u \in C_B] = 0`$. On $`U \nleftrightarrow B`$ the vertex $`u`$ lies in
$`C_U`$, or in $`C_B`$, or avoids $`U \cup B`$. Hence the left side is
$`-E[R;\, u \nleftrightarrow U \cup B]`$, and given $`C_u = S`$ the mean of $`-R`$ is $`\Psi(S)`$, by the
fresh exterior of $`C_u`$ (`Network.rootedWeight_externalWeight`).

With the normal forms of §4.5 for the excluded set $`U \cup B`$, these covariances, as functions of
$`u`$, lie in the convex cone generated by the functions
$`u \mapsto P(u \leftrightarrow A,\; u \nleftrightarrow U \cup B)`$.

### 4.4 Exclusion of a vertex

Module `Elimination/Exclusion`.

**Theorem (`Network.exists_exclusion`).** Let $`F`$ be monotone, of any sign. For
all $`B`$ and $`z`$ there is a monotone $`F' \ge F`$ such that for all $`u \in V`$ at once

```math
a_B^F(u) = m_B^F(z)\, p_B(u, z) + a_{\{z\} \cup B}^{F'}(u).
```

Split $`a_B^F(u)`$ by whether $`u \leftrightarrow z`$ (§4.1). The part with $`u \leftrightarrow z`$
differs from $`m_B^F(z)\, p_B(u, z)`$ by the covariance of $`F(C_z)`$ and $`\mathbf{1}\{u \in C_z\}`$
given $`z \nleftrightarrow B`$, times $`q_B(z)`$. By §4.3 for the root $`z`$ this is
$`a_{\{z\} \cup B}^\Psi(u)`$, and $`F' = F + \Psi`$. If $`q_B(z) = 0`$, then $`F' = F`$.

If $`F`$ is positive on nonempty sets, so is $`F'`$ (`Network.exists_exclusion_pos`). If $`F`$ is positive
on all sets, so is $`F'`$ (`Network.exists_exclusion_pos_all`).

### 4.5 Normal forms and two separated roots

Module `Elimination/NormalForm`. Let $`F \ge 0`$ be monotone.

- **Maximum-weight form (`Network.exists_normalForm`; `ClusterNormalForm`).** There are weights
  $`0 \le w_v \le m_B^F(v)`$ such that for all $`u \in V`$ at once

  $$a_B^F(u) = E\Bigl[\max_{v \in C_u} w_v;\ u \nleftrightarrow B\Bigr].$$

  The proof excludes the vertices outside $`B`$ one after another (§4.4), each time a vertex $`z`$ of
  the largest current level, and $`w_z`$ is this level. The levels of the other vertices do not grow,
  so on $`u \nleftrightarrow B`$ the first excluded vertex in $`C_u`$ has the largest weight in $`C_u`$.
- **Chain form (`Network.exists_chain_normalForm`; `ClusterNormalForm`).** There are
  $`t_1, \dots, t_k > 0`$ and nonempty sets $`A_1 \subsetneq \dots \subsetneq A_k`$ disjoint from $`B`$
  such that for all $`u \in V`$ at once

  $$a_B^F(u) = \sum_{i = 1}^k t_i\thinspace P(u \leftrightarrow A_i,\ u \nleftrightarrow B).$$

  It is the layer-cake formula for the maximum (`exists_strictMono_clusterMax_eq_sum`).
- **Two separated roots (`Network.exists_two_roots_full`).** Let $`a, c, d \in V`$, and let
  $`D = \{c \nleftrightarrow d\}`$ have positive probability. There are a monotone $`\Psi \ge 0`$ and
  weights $`w_v \ge 0`$ such that for all $`b \in V`$ at once

  $$P(D) \mathop{\mathrm{Cov}}(\mathbf{1}_ {a \leftrightarrow c}, \mathbf{1}_ {b \leftrightarrow c} \mid D) = E\bigl[\Psi(C_b);\ b \nleftrightarrow \lbrace c, d\rbrace\bigr] = E\Bigl[\max_{v \in C_b} w_v;\ b \nleftrightarrow \lbrace c, d\rbrace\Bigr].$$

  This is §4.3 with $`U = \{c\}`$, $`B = \{d\}`$, $`f(S) = \mathbf{1}\{a \in S\}`$, followed by the
  maximum-weight form for the excluded set $`\{c, d\}`$.

### 4.6 Generalized surplus and gluing

Module `Elimination/Surplus`.

**Generalized surplus (`Network.surplus_le`; `KozmaNitzan`).** Let $`A, B \subseteq V`$; the vertices
of $`A`$ are called *relay points*. Let $`F`$ be monotone, of any sign, and let
$`c_a\, q_B(a) \le a_B^F(a)`$ for all $`a \in A`$. Then for all $`u \in V`$

```math
a_{A \cup B}^F(u) + E\Bigl[\min_{a \in A \cap C_u} c_a;\; u \leftrightarrow A,\; u \nleftrightarrow B\Bigr] \le a_B^F(u).
```

For $`F \ge 0`$ the proof is an induction on $`A`$: exclude the relay point of least level (§4.4) and
apply the inequality to the others. A signed $`F`$ is reduced to this case by subtracting
$`F(\varnothing)`$ from $`F`$ and from all $`c_a`$.

**Gluing with an excluded set (`Network.gluing_avoid_le`; `KozmaNitzan`).** Let $`F \ge 0`$ be
monotone and $`A \ne \varnothing`$. Then for all $`u \in V`$

```math
P(u \leftrightarrow A,\; u \nleftrightarrow B) \cdot \min_{a \in A} m_B^F(a) \le a_B^F(u).
```

This is the surplus inequality with the constant $`c_a = \min_{a' \in A} m_B^F(a')`$, without the
nonnegative term $`a_{A \cup B}^F(u)`$.

**Kozma–Nitzan Conjecture 1 (`Network.kozmaNitzan`; `KozmaNitzan`).** For $`A \ne \varnothing`$ and
all $`x, y \in V`$

```math
P(x \leftrightarrow A) \cdot \min_{a \in A} P(a \leftrightarrow y) \le P(x \leftrightarrow y).
```

This is the case $`B = \varnothing`$, $`F = \mathbf{1}\{y \in \cdot\}`$ of gluing. The headline
`KozmaNitzan` states the generalized surplus inequality, which contains the other two.

**Comparison on one event** (module `Elimination/Comparison`). The gluing inequality for
$`B = \varnothing`$ splits into two steps, and the second one compares the cluster of a vertex with
that of the least relay on the same event.

- *(`Network.bernExp_cluster_relay_le`.)* Let $`F`$ be monotone, of any sign, and let $`a`$ be a
  relay in $`A`$ with the least mean $`E[F(C_a)]`$. Then for all $`x \in V`$

  $$E[F(C_a);\ x \leftrightarrow A] \le E[F(C_x);\ x \leftrightarrow A].$$

  In the case of a connection to $`y`$ Harris' inequality gives the first step,
  $`P(x \leftrightarrow A)\, P(a \leftrightarrow y) \le P(x \leftrightarrow A,\, a \leftrightarrow y) \le P(x \leftrightarrow A,\, x \leftrightarrow y)`$
  (`Network.bernProb_relay_le`).
- *Connection probabilities are enough (`Network.forall_monotone_sum_nonneg_iff`).* For real numbers
  $`c_u`$ the inequality $`\sum_u c_u\, E[F(C_u)] \ge 0`$ holds for all monotone $`F \ge 0`$ exactly
  when $`\sum_u c_u\, P(u \leftrightarrow A) \ge 0`$ for all $`A \subseteq V`$. This follows from
  the chain form of §4.5.

### 4.7 Resampling a cluster

Modules `Elimination/Resample` and `Elimination/ResampleProtected`. The identities hold for every
real vector $`p`$.

Let $`\omega`$ and $`\eta`$ be independent configurations with the law $`p`$. Explore the cluster of a
root set $`U`$ in $`\omega`$ and replace the hyperedges that the exploration has read by those of
$`\eta`$. The cluster is determined by the hyperedges that were read, and the new configuration is
independent of it and has the law of $`\omega`$. This *cluster swap* of two independent configurations
is the step of the two-copy arguments of §3.6 and §7.4.

- **Stopping sets (`BernoulliCube.bernExp_mul_piecewise_stoppingSet`, in `BernoulliCube`).**
  Let $`S`$ be a stopping set on a Bernoulli product, and let $`F(x)`$ depend only on the coordinates of
  $`x`$ in $`S(x)`$. Replace these coordinates by those of an independent copy $`\eta`$. The new point is
  independent of $`F(x)`$ and has the law of $`x`$.
- **Resampling a cluster.** `Network.resample G S U ω η` is $`\omega`$ with the hyperedges read by the
  exploration of the cluster of $`U`$ in $`\omega - S`$ (those without members in $`S`$ that meet this
  cluster) taken from $`\eta`$. For $`S = \varnothing`$ and $`\zeta`$ the resampled configuration,

  $$E\bigl[f(C_U)\thinspace g(\zeta)\bigr] = E\bigl[f(C_U)\bigr]\thinspace E\bigl[g(\omega)\bigr]$$

  for all functions $`f`$ and $`g`$ (`Network.bernExp_resample_cluster`, and
  `Network.bernExp_resample_law` for $`f = 1`$).
- **Off a second cluster (`Network.bernExp_resample`).** Let $`W = C_B`$ and let $`\zeta`$ be
  $`\omega`$ resampled at the cluster of $`U`$ in $`\omega - W`$. Given $`W`$, the cluster $`K_U(\omega - W)`$
  and the configuration $`\zeta - W`$ are independent and have the laws that they have for a fresh
  configuration $`\omega'`$:

  $$E\bigl[\varphi(W)\thinspace f(W, K_U(\omega - W))\thinspace g(W, \zeta - W)\bigr] = E\Bigl[\varphi(W)\thinspace E'\bigl[f(W, K_U(\omega' - W))\bigr]\thinspace E'\bigl[g(W, \omega' - W)\bigr]\Bigr].$$

  Jointly with $`W`$, the resampled configuration off $`W`$ has the law of $`\omega`$ off $`W`$
  (`Network.bernExp_resample_avoid`). The proof conditions on $`W`$ by the fresh exterior (§2.3) and
  then resamples the stopping set of the hyperedges explored from $`U`$
  (`Network.isStoppingSet_avoidExploredEdges`).
- **With a protected cluster (`Network.resampleProtected`).** Take only the hyperedges from $`\eta`$
  that meet the cluster $`C_a`$ and do not meet the cluster $`C_c`$. The new configuration has the
  law of $`\omega`$ (`Network.bernExp_resampleProtected`), and $`c`$ has the same cluster in it
  (`Network.cluster_resampleProtected`). §3.6 uses this.

## 5. Two-Set Peeling, BHK06 Theorems 1.1 & 1.4, Covariance Cap, and Regeneration Contraction

`BHK06` is J. van den Berg, O. Häggström, J. Kahn, *Some conditional correlation inequalities for
percolation and related processes*, Random Structures & Algorithms 29 (2006), 417–435. The notation
of §4 continues.

### 5.1 The two-set inequality

Module `Elimination/TwoSet`.

**Theorem (`Network.rootedWeight_mul_rootedWeight_le`).** Let $`f, g \ge 0`$ be monotone. For all
$`U_1, U_2, X, Y \subseteq V`$

```math
E[f(C_{U_1});\, U_1 \nleftrightarrow X] \cdot E[g(C_{U_2});\, U_2 \nleftrightarrow Y] \le E[f(C_{U_1})\, g(C_{U_2});\, U_1 \cup U_2 \nleftrightarrow X \cap Y] \cdot P(U_1 \cap U_2 \nleftrightarrow X \cup Y).
```

On the right the product has to avoid only $`X \cap Y`$, and the last factor all of $`X \cup Y`$.

- *One root set (`Network.twoSet_le`).* For $`U_1 = U_2`$ this is Theorem 1.1 of `BHK06`, for the
  vertex set of the cluster.
- *One cluster on the right (`Network.twoRootSet_le`).* Since $`f, g \ge 0`$ are monotone, one may
  replace $`f(C_{U_1})\, g(C_{U_2})`$ by the larger number
  $`f(C_{U_1 \cup U_2})\, g(C_{U_1 \cup U_2})`$.
- *Separation is log-supermodular (`Network.avoidProb_mul_le_inter_union`).* For $`f = g = 1`$

  $$P(D_1 \nleftrightarrow R_1)\thinspace P(D_2 \nleftrightarrow R_2) \le P(D_1 \cap D_2 \nleftrightarrow R_1 \cup R_2)\thinspace P(D_1 \cup D_2 \nleftrightarrow R_1 \cap R_2).$$

- *Fewer obstacles, more roots (`Network.rootedWeight_mul_avoidProb_le`,
  `Network.rootedWeight_div_avoidProb_le`).* If $`U_1 \subseteq U_2`$ and $`Y \subseteq X`$, then
  $`E[f(C_{U_1}) \mid U_1 \nleftrightarrow X] \le E[f(C_{U_2}) \mid U_2 \nleftrightarrow Y]`$ for
  monotone $`f`$ of any sign.

*Proof of the theorem.* The proof is an induction on the set of nonempty hyperedges.

- A hyperedge $`e`$ that meets $`X \cap Y`$ is peeled off. Let
  $`\Phi_G(h, W) = E[h(C_U); U \nleftrightarrow W]`$ in the network $`G`$, and let $`G \setminus e`$ be
  $`G`$ without $`e`$ (`Network.erase`). For every $`W`$ that meets $`e`$,

  $$\Phi_G(h, W) = (1 - p_e)\thinspace \Phi_{G \setminus e}(h, W) + p_e\thinspace \Phi_{G \setminus e}(h, W \cup \mathrm{members}(e))$$

  (`Network.rootedWeight_peel`). This writes each of the four factors as a mean over the state of
  $`e`$. The induction hypothesis for $`G \setminus e`$ bounds the four products of the values at the
  two states; for the two mixed products one also uses that $`\Phi(fg, W)`$ decreases in $`W`$. Then
  `four_functions_step`, a four-functions inequality for one coordinate, bounds the product of the
  means.
- If no hyperedge meets $`X \cap Y`$, the event $`U_1 \cup U_2 \nleftrightarrow X \cap Y`$ is sure
  or impossible. In the second case the left side is zero; in the first Harris' inequality is
  applied four times. $`\square`$

### 5.2 The inequalities of van den Berg, Häggström, and Kahn

Module `Elimination/BHK`.

- **`BHK06` Theorem 1.1 (`Network.openCluster_twoSet_le`; `BHKTwoSet`).** The inequality of §5.1
  holds for monotone $`f, g \ge 0`$ of the set of *open hyperedges* of the cluster of $`U`$. The
  proof applies §5.1 to the subdivided network (§2.4), in which the private vertices of a cluster
  are its open hyperedges. The theorem of the paper is the case of a graph, one root $`s`$, sets
  $`X, Y`$ without $`s`$, and indicators $`f, g`$ of increasing events. With two root sets, as in
  §5.1, the inequality is `Network.openCluster_twoRootSet_le`.
- **A separated cluster grows with its roots (`Network.openCluster_avoid_mono`).** Let $`g \ge 0`$
  be a monotone function of the set of open hyperedges of the cluster of $`U`$. Its conditional mean
  given $`U \nleftrightarrow X`$ does not decrease if, in the condition, $`U`$ is replaced by a
  larger set and $`X`$ by a smaller one.
- **Repulsion of two separated clusters (`Network.repulsion`).** For root sets $`A, B`$ and monotone
  functions $`f, g`$, of any sign, of the vertex sets of the clusters

  $$P(A \nleftrightarrow B) \cdot E[f(C_A) g(C_B);\thinspace A \nleftrightarrow B] \le E[f(C_A);\thinspace A \nleftrightarrow B] \cdot E[g(C_B);\thinspace A \nleftrightarrow B].$$

  Given $`C_A`$, the mean of $`g(C_B)`$ is an antitone function of $`C_A`$, and $`C_A`$ is positively
  associated given $`A \nleftrightarrow B`$ (§4.2). The case of two increasing events is
  `Network.bernProb_disjoint_cluster_inter_le`.
- **`BHK06` Theorem 1.4 (`Network.openCluster_repulsion`; `BHKRepulsion`).** The same inequality
  holds for monotone $`f, g`$, of any sign, of the sets of *open hyperedges* of the clusters of $`A`$
  and of $`B`$. As in Theorem 1.1, the proof applies the form for vertex sets to the subdivided
  network. The theorem of the paper is the case of a graph and single vertices $`A`$ and $`B`$.

### 5.3 The covariance cap

Module `Elimination/CovarianceCap`.

**Theorem (`Network.covariance_cap`; `CovarianceCap`).** For any four vertices $`a, b, c, d`$, not
necessarily distinct,

```math
\mathop{\mathrm{Cov}}(\mathbf{1}_{a \leftrightarrow b}, \mathbf{1}_{c \leftrightarrow d}) \le P(a, b, c, d \text{ in one cluster}) \cdot P(a \nleftrightarrow b,\; c \nleftrightarrow d).
```

The proof uses conditional association of $`C_a`$ three times. Given $`a \nleftrightarrow d`$, the
events $`a \leftrightarrow b`$ and $`a \leftrightarrow c`$ are positively correlated
(`Network.bernProb_conn_mul_le`, used also with $`c`$ and $`d`$ exchanged). Given
$`a \nleftrightarrow \{c, d\}`$, the events $`a \leftrightarrow b`$ and $`c \leftrightarrow d`$ are
negatively correlated (`Network.bernProb_conn_conn_le`). The connections of $`a`$ to $`b, c, d`$ and
of $`c`$ to $`d`$ have ten possible patterns, and the theorem follows from the three inequalities
for their probabilities by elementary algebra.

### 5.4 Regeneration contraction

Module `Elimination/Regeneration`.

Let $`A, B`$ be root sets, let $`q = P(A \nleftrightarrow B)`$, and let $`\mathop{\mathrm{Var}}\nolimits_*`$,
$`\mathop{\mathrm{Cov}}\nolimits_*`$ refer to the law given $`A \nleftrightarrow B`$. The functions $`F`$ of $`C_A`$ and
$`H`$ of $`C_B`$ are arbitrary; no monotonicity is assumed.

- **Variance form (`Network.regeneration_variance`).**
  $`\mathop{\mathrm{Var}}\nolimits_*\bigl(E_*[F(C_A) \mid C_B]\bigr) \le (1 - q) \mathop{\mathrm{Var}}\nolimits_* F(C_A)`$.
- **Covariance form (`Network.regeneration_sq_le`; `RegenerationContraction`).**

  $$\mathop{\mathrm{Cov}}\nolimits_\ast\bigl(F(C_A), H(C_B)\bigr)^2 \le (1 - q)\thinspace \mathop{\mathrm{Var}}\nolimits_\ast F(C_A)\thinspace \mathop{\mathrm{Var}}\nolimits_\ast H(C_B).$$

- **Quadratic form (`Network.regeneration_quadForm_nonneg`).**

  $$(1 - q) \mathop{\mathrm{Var}}\nolimits_\ast F(C_A) + 2 \mathop{\mathrm{Cov}}\nolimits_\ast\bigl(F(C_A), H(C_B)\bigr) + \mathop{\mathrm{Var}}\nolimits_\ast H(C_B) \ge 0.$$

The Lean statements are multiplied by powers of $`q`$ and include $`q = 0`$. For the variance form let
$`F(C_A)`$ have mean zero under the conditional law. The kernel $`T`$ of §4.2 for $`U = A`$ explores $`C_B`$
and then $`C_A`$ again, so $`E_*[F(C_A)\, (TF)(C_A)]`$ is the variance of $`E_*[F(C_A) \mid C_B]`$. The
rows of $`T`$ dominate $`q`$ times its invariant law, and §1.5 bounds this mean by
$`(1 - q) \mathop{\mathrm{Var}}\nolimits_* F(C_A)`$ (`Markov.sum_mul_mul_mulVec_le`). The covariance form follows
by the Cauchy–Schwarz inequality, and the quadratic form from it. The covariance form says that
$`\sqrt{1 - q}`$ bounds the maximal correlation of the two separated clusters.

**Theorem (`regeneration_sq_eq_pathThree`, `exists_regeneration_sq_eq`;
`RegenerationContraction`).** The constant $`1 - q`$ is sharp for every $`q \in (0, 1)`$. On the path
$`0 - 1 - 2`$ (`pathThree`) with the edge probabilities $`p_0, p_1`$, let $`A = \{0\}`$ and $`B = \{2\}`$ be
the two ends and $`F = H = \mathbf{1}\{1 \in \cdot\}`$ (`middleIndicator`) record whether the middle
vertex lies in the cluster. Then $`P(A \nleftrightarrow B) = 1 - p_0 p_1`$ and the covariance form
holds with equality. With both probabilities $`\sqrt{1 - q}`$ this gives
$`P(A \nleftrightarrow B) = q`$, positive conditional variances, and equality.

### 5.5 The headline statements

Modules `Statements` and `Main`. Each proposition is defined in `Percolation/Statements.lean` and
proved in `Percolation/Main.lean` under the same name with a lower-case first letter; `BHKTwoSet`
and `BHKRepulsion` are proved by `bhkTwoSet` and `bhkRepulsion`.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `CovarianceTransfer` | monotone covariance transfer in conditional form, $`\mathop{\mathrm{Cov}}\nolimits_*(f(C_U), J(C_U)) = E_*[\mathop{\mathrm{Cov}}\nolimits_*(h(C_U), J(C_U) \mid C_B)]`$ given $`U \nleftrightarrow B`$ | `Network.exists_avoidCov_eq_avoidCondCov`, from `Network.exists_transfer` | §4.2 |
| `ExternalRepresentation` | external representation of a conditional covariance | `Network.exists_external` | §4.3 |
| `ClusterNormalForm` | the maximum-weight and the chain normal forms | `Network.exists_normalForm`, `Network.exists_chain_normalForm` | §4.5 |
| `KozmaNitzan` | the generalized surplus inequality; its cases are gluing with an excluded set and Kozma–Nitzan Conjecture 1 | `Network.surplus_le`; the cases `Network.gluing_avoid_le`, `Network.kozmaNitzan` | §4.6 |
| `BHKTwoSet` | `BHK06` Theorem 1.1 | `Network.openCluster_twoSet_le` | §5.2 |
| `BHKRepulsion` | `BHK06` Theorem 1.4 | `Network.openCluster_repulsion`, from `Network.repulsion` | §5.2 |
| `CovarianceCap` | four-point covariance cap | `Network.covariance_cap` | §5.3 |
| `RegenerationContraction` | regeneration contraction, and the constant $`1 - q`$ is sharp for every $`q \in (0, 1)`$ | `Network.regeneration_sq_le`, `exists_regeneration_sq_eq` | §5.4 |
| `HyperedgePathComparison` | rank at most $`k\ge2`$: exponent $`1/(2^k-1)`$; bonds give $`1/3`$ | `Network.pathComparison_of_card_le` | §5.6 |

Library theorems that are not headlines: the basic facts on law spaces (`siteLaws_eq_hyperLaws`,
`isCompact_bondClosure`, `lawJoin_mem_bondClosure`, `lawComap_mem_bondClosure`; §3.2, §3.3), the
fresh-exterior form of the transfer (`Network.exists_transfer`) and conditional association
(`Network.rootedWeight_mul_le`) of §4.2, the exclusion of a vertex (`Network.exists_exclusion`,
§4.4), and two separated roots (`Network.exists_two_roots_full`, §4.5).

### 5.6 Path comparison

Modules `PathComparison/ColouredRepulsion`, `PathComparison/CubeBound`,
`PathComparison/ArrivalWeight`, `PathComparison/Recursion`, `PathComparison/Main`, and, for the
exponents, `PathComparison/FairTreeMeans` and `PathComparison/Exponents`; the weights $`2^b`$ are in
`Tools/Order/FreeClasses`, and the networks with detached edges in `Network/Subdivision`.

The inequality of Kozma and Nitzan (§4.6) compares the cluster of a vertex with single vertices of a
set $`A`$. The theorem of this section compares it with whole paths to $`A`$. For bonds this is Theorem 2 of Y.
Feng, *Polynomial decay of the one-arm probability for critical percolation in dimensions three and
higher*, arXiv:2612.24674 (`Feng26`).

Let $`G`$ be a finite network of hyperedges, each with at most $`k`$ members for some $`k \ge 2`$ (for
bonds $`k = 2`$), let $`o`$ be a vertex, and let $`A`$, $`T`$ be finite sets of vertices; the set of all
vertices may be infinite. Let $`\gamma`$ run over the self-avoiding paths of $`G`$ that start at $`o`$ and
stop at their first vertex in $`A`$. These are fixed paths and need not be open. In
$`\lbrace\gamma \nleftrightarrow T\rbrace`$ the path stands for the set of its vertices.

**Theorem (`Network.IsBond.pathComparison`).** Let $`G`$ be a bond network. If
$`P(\gamma \nleftrightarrow T) \le \eta`$ for all these paths, then

```math
P(o \leftrightarrow A,\; o \nleftrightarrow T) \le \eta^{1/3}\, P(o \leftrightarrow A).
```

For $`P(o \leftrightarrow A) > 0`$ this says (`Network.IsBond.pathComparison_cond`; with the maximum,
for finitely many vertices, `Network.IsBond.pathComparison_sup'`)

```math
P(o \nleftrightarrow T \mid o \leftrightarrow A) \le \Bigl(\max_\gamma P(\gamma \nleftrightarrow T)\Bigr)^{1/3}.
```

**Bounded rank (`hyperedgePathComparison`, `Network.pathComparison_of_card_le`, `Network.pathComparison_cond_of_card_le`,
`Network.pathComparison_sup'_of_card_le`).** If every hyperedge of $`G`$ has at most $`k \ge 2`$
members, the same three statements hold with the exponent $`1/(2^k - 1)`$ in place of $`1/3`$. The
first one, $`P(o \leftrightarrow A,\; o \nleftrightarrow T) \le \eta^{1/(2^k - 1)} P(o \leftrightarrow A)`$,
needs no positivity assumption. No optimality is claimed for $`k \ge 3`$.

*Proof.* The proof gives weights to configurations, compares two means of the weight, and then
explores a path from $`o`$ to $`A`$ edge by edge.

**The weight.** For sets $`S`$ (*marked* vertices) and $`A`$ (*red* vertices) let $`b(S; A)`$ be the
number of the open clusters that meet $`S`$ and do not meet $`A`$, and let $`w = 2^{b(S; A)}`$
(`Setoid.freeWeight`). This weight counts colourings (`Setoid.freeWeight_eq_card`): it is the number
of the sets $`D \subseteq S`$ (*blue* vertices) such that no vertex of $`D`$ is joined to a vertex of
$`(S \setminus D) \cup A`$.

**Repulsion (`Network.freeWeight_repulsion`).** Let $`T \subseteq A`$, let $`y`$ be a vertex, and let
$`w'`$ be the weight $`w`$ after $`y`$ has been added to $`A`$. Then

```math
E\bigl[w - w';\; S \leftrightarrow T\bigr] \cdot E[w] \le E\bigl[w;\; S \leftrightarrow T\bigr] \cdot E[w - w'].
```

Here $`w - w'`$ counts the colourings in which $`y`$ is joined to a blue vertex, while
$`S \leftrightarrow T`$ is an event of the red clusters. For one colouring the two are negatively
correlated by Theorem 1.4 of `BHK06` (§5.2). The sum over the colourings is treated by the four
functions theorem of Ahlswede and Daykin on the lattice of the blue sets. Its hypothesis uses that
the probability of separation is log-supermodular (`Network.avoidProb_mul_le_inter_union`, §5.1),
and that a separated cluster grows with its roots (`Network.openCluster_avoid_mono`, §5.2). In the
same way one sees that, for fair colours and given that no blue vertex is joined to a red one,
increasing functions of the cluster of the blue vertices are positively correlated
(`Network.sum_rootedWeight_mul_sum_rootedWeight_le`, module `PathComparison/BlueCluster`).

**The cube bound (`Network.IsBond.cube_freeWeight_le`).** For all sets $`S, A, T`$

```math
E\bigl[w;\; S \nleftrightarrow T\bigr]^3 \le P(S \nleftrightarrow T) \cdot E[w]^3.
```

For rank at most $`k`$ the exponent $`3`$ is replaced by $`q = 2^k - 1`$, and the bound holds in the
form $`E[w;\, S \nleftrightarrow T]^{q} \le P(S \nleftrightarrow T)\, E[w]^{q}`$
(`Network.pow_freeWeight_le_of_card_le`).

First let the vertices of $`T`$ be red. The proof is an induction over the edges at $`T`$ (§2.7). An
edge at $`T`$ is erased, and if it was open, its other end is added to $`T`$. The means for the two
states of the edge are combined by an elementary inequality for real numbers (`cube_mix_le`; for
general $`q`$ a mixing inequality for powers). Let
$`M_0`$ and $`Z_0`$ be the means of $`w\, \mathbf 1\lbrace S \nleftrightarrow T\rbrace`$ and of $`w`$ without the
edge, and $`M_1`$ and $`Z_1`$ the same means after the other end $`y`$ has been added to $`T`$. The
inequality needs $`2 M_0 (Z_0 - Z_1) \le (M_0 - M_1) Z_0`$. By the repulsion
$`M_0 (Z_0 - Z_1) \le E[w - w';\, S \nleftrightarrow T]\, Z_0`$, and
$`2 E[w - w';\, S \nleftrightarrow T] \le M_0 - M_1`$: if $`y`$ is not joined to $`S`$, then $`w' = w`$;
otherwise the event in $`M_1`$ does not occur, and $`w \le 2 w'`$. At the end the colour of $`T`$ may be
removed, because this does not change $`w`$ on $`S \nleftrightarrow T`$ and does not decrease it
elsewhere.

**The exploration.** For a vertex $`x`$ let

```math
W_{S, x} = 2^{b(S; A)}\, \mathbf 1\lbrace x \leftrightarrow A\rbrace\, \mathbf 1\lbrace S \cup \lbrace x\rbrace \nleftrightarrow T\rbrace
```

(`Setoid.arrivalWeight`). Here $`x`$ is the current vertex of a path from $`o`$ to $`A`$, and $`S`$ is the
set of the vertices that have been visited. Let $`\omega`$ be a configuration in which the edge
$`e = \lbrace x, y\rbrace`$ is closed, and let $`\omega \cup e`$ be $`\omega`$ with $`e`$ opened. Then
(`Setoid.arrivalWeight_sup_block_pair`)

```math
W_{S, x}(\omega \cup e) = \tfrac12\, W_{S \cup \lbrace x\rbrace,\, y}(\omega) + \tfrac12\, W_{S \cup \lbrace y\rbrace,\, x}(\omega).
```

In the first term the path takes the edge to $`y`$. In the second it stays at $`x`$, and $`y`$ is marked.
To keep the state of $`e`$ random in the second case, $`e`$ is detached from $`x`$ and attached to a new
marked vertex (`Network.setMembers`, `Network.subdivideOn`): if $`e`$ is closed, the new vertex is
isolated and doubles the weight, and if $`e`$ is open, it has the effect of a mark on $`y`$. So the mean
of $`W_{S, x}`$ is a combination of two means in networks with fewer edges between the original
vertices, with nonnegative coefficients that do not depend on $`T`$. The changes of the network do not
change the probability that a set $`U \ni x`$ of vertices, together with the new marked vertices, is
not joined to $`T`$; if the path takes the edge, $`U`$ has to contain $`y`$ as well. Indeed, if both ends
of $`e`$ lie in $`U`$, the state of $`e`$ does not matter, and after the second change $`e`$ still joins $`y`$
to one of these vertices. Splitting an edge preserves the rank bound (module `PathComparison/Recursion`).

The induction ends when $`x \in A`$, or when no edge leads from $`x \notin A`$ to another vertex, so
that the weight is $`0`$. In the first case
$`W_{S, x} = 2^{b(S \cup \lbrace x\rbrace; A)}\, \mathbf 1\lbrace S \cup \lbrace x\rbrace \nleftrightarrow T\rbrace`$, and
$`S \cup \lbrace x\rbrace`$ contains the vertices of a path from $`o`$ to $`A`$. So
$`P(S \cup \lbrace x\rbrace \nleftrightarrow T) \le \eta`$, and by the cube bound the condition on $`T`$ multiplies
the mean of the weight by at most $`\eta^{1/q}`$, where $`q = 3`$ for bonds. At the start $`S = \varnothing`$, and the weight is
the indicator of the event in the theorem (`Network.IsBond.bernProb_conn_and_not_conn_le_mul`, and for
rank $`k`$ `Network.bernProb_conn_and_not_conn_le_mul_of_card_le`).
$`\square`$

**The exponents.** The exponent $`1/3`$ of the path comparison cannot be replaced by a number above
$`1/2`$ (`exists_pathComparison_gt`), and the exponent $`3`$ of the cube bound cannot be replaced by
a smaller one (`exists_cube_freeWeight_gt`). Whether an exponent between $`1/3`$ and $`1/2`$ is
possible is not decided here, and the exponents $`1/(2^k - 1)`$ for $`k \ge 3`$ are not claimed to be
optimal. Both examples are the binary tree of large depth $`n`$ with fair edges
(`binaryTree`, module `Network/FairTree`) and one more vertex, the target (`Network.withTarget`,
§2.4). In the first one every leaf is joined to the target by an edge that is closed with
probability $`x`$, in the second one only the root is. For $`x = 1`$ there is equality in both
inequalities, and the derivatives at $`x = 1`$ decide what happens for $`x`$ just below $`1`$. With
the probability $`\rho_n`$ that the root is joined to a leaf, the first inequality with the exponent
$`s`$ requires $`s\, (1 + \tfrac n2) \le 1 / \rho_n`$, and the second one with the exponent $`k`$
requires $`k \ge 2\, (1 + \tfrac{3n}8)\, \rho_n`$. Since $`n \rho_n \to 4`$
(`tendsto_mul_treeReach`), in the limit $`s \le \tfrac12`$ and $`k \ge 3`$. The example for the path
comparison is due to Feng.

*Differences from `Feng26`.*

- The source first reduces the theorem to graphs without parallel edges and with degrees at most
  three. It then chooses an open path from $`o`$ to $`A`$ at random and computes the conditional law of
  the other edges (Lemma 1 there). The identity for $`W_{S, x}`$ replaces both steps.
- The source encodes the colours by edges to two auxiliary vertices, whose probabilities tend to one
  (Proposition 2 there). Here the four functions theorem takes the average over the colours.
- The inequalities are multiplied out, so edges of probability $`0`$ and $`1`$ need no limit. The
  assumption $`o \notin A`$ of the source is not needed.

The hypothesis on the number of members is used in the cube bound, through the exponent $`q`$, and in
the exploration, which keeps the rank bound at every step. Feng's paper applies the theorem to the
one-arm probability of critical percolation on $`\mathbb Z^d`$, $`d \ge 3`$ (Theorem 1 there); for this
application see §12.15.

## 6. Disjoint Occurrence

Events that occur *disjointly* are certified by disjoint sets of coordinates. This section proves
upper bounds for the probability of a disjoint occurrence (§6.1, §6.4, §6.5), log-concavity in the
number of disjoint occurrences of a connection (§6.2, §6.3), the failure of log-concavity for
general increasing events (§6.6), and Menger's theorem, which says when connections occur disjointly
(§6.8).

The definitions and the theorems of §6.1, §6.5, and §6.6 belong to the library
`BernoulliCube`. Its `GUIDE.md` treats them in sections 8 and
13–16. Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapters 4 and 22).

**Definitions.** Let $`\Omega = \prod_{i \in \kappa} \Omega_i`$ be a product of sets; $`\kappa`$ may be
infinite.

- A finite set $`K \subseteq \kappa`$ of coordinates *certifies* the event $`A \subseteq \Omega`$ at $`x`$
  if every $`y \in \Omega`$ that agrees with $`x`$ on $`K`$ lies in $`A`$ (`Certifies`).
- The events $`A_j`$, $`j \in J`$, *occur disjointly* at $`x`$ if there are pairwise disjoint finite sets
  $`K_j`$ such that $`K_j`$ certifies $`A_j`$ at $`x`$. The set of these points $`x`$ is written
  $`\mathop{\square}_j A_j`$ (`boxAll`), and $`A \mathbin{\square} B`$ for two events (`box`).
- $`A^{\square k}`$ is the event that $`k`$ copies of $`A`$ occur disjointly (`boxPow`), and
  $`A^{\square 0} = \Omega`$.

For increasing events on $`\{0, 1\}^\kappa`$ only open coordinates matter: the $`A_j`$ occur disjointly
at $`\omega`$ exactly when there are pairwise disjoint finite sets $`K_j`$ of open coordinates such that
$`A_j`$ contains the configuration in which exactly the coordinates in $`K_j`$ are open
(`IsUpperSet.mem_boxAll_iff`).

### 6.1 Reimer's inequality

**Theorem (`infinitePi_boxAll_le_prod`; `Reimer`).** Let $`P`$ be the product of probability
measures on countably many countable sets. For every finite family of arbitrary events $`A_j`$

```math
P\Bigl(\mathop{\square}_j A_j\Bigr) \le \prod_j P(A_j).
```

No monotonicity is assumed. The events need not be measurable; then $`P(A_j)`$ is the outer measure,
and the event on the left is measurable in every case (`measurableSet_boxAll`). For a finite
Bernoulli product with $`p \in [0, 1]^E`$ this is the van den Berg–Kesten–Reimer inequality
$`P_p(\mathop{\square}_j A_j) \le \prod_j P_p(A_j)`$ (`bernProb_boxAll_le_prod`). In particular
$`P_p(A \mathbin{\square} B) \le P_p(A) P_p(B)`$ and $`P_p(A^{\square k}) \le P_p(A)^k`$
(`bernProb_box_le_mul`, `bernProb_boxPow_le_pow`).

The core of the proof is an inequality for numbers of points. Let $`\oplus`$ be the coordinatewise
addition modulo $`2`$ on $`\{0, 1\}^n`$, and let $`B \oplus z = \{x \oplus z : x \in B\}`$.

**Theorem (`ncard_box_le_ncard_inter_xor`; `Reimer`).** For arbitrary
$`A, B \subseteq \{0, 1\}^n`$ and every $`z \in \{0, 1\}^n`$

```math
\lvert A \mathbin{\square} B \rvert \le \lvert Q \rvert, \qquad Q = A \cap (B \oplus z).
```

For $`z = (1, \dots, 1)`$ the set $`B \oplus z`$ consists of the points opposite to those of $`B`$.

*Proof.* First let $`z = (1, \dots, 1)`$, and let $`x^c`$ be the point opposite to $`x`$, so that
$`Q = \{x \in A : x^c \in B\}`$. For every $`\omega \in A \mathbin{\square} B`$ we construct a
function $`\varphi_\omega`$ on $`\{0, 1\}^n`$ such that the restrictions of the functions
$`\varphi_\omega`$ to $`Q`$ are linearly independent. Their number is then at most
$`\lvert Q \rvert`$. The tools are a positive definite kernel and reduction modulo $`2`$.

1. *The kernel.* Let $`G(x, y) = 2^{\#\{i\ :\ x_i = y_i\}}`$ (`agreeKernel`). This is the number of
   the sets $`J \subseteq \{1, \dots, n\}`$ on which $`x`$ and $`y`$ agree, so

   $$\sum_{x, y} \varphi(x)\thinspace G(x, y)\thinspace \varphi(y) = \sum_J \sum_{a \in \lbrace0, 1\rbrace^J} \Bigl(\sum_{x = a \text{ on } J} \varphi(x)\Bigr)^2 \ge \sum_x \varphi(x)^2,$$

   where the last sum is the term of $`J = \{1, \dots, n\}`$ (`sum_sq_le_sum_mul_agreeKernel`).
2. *The functions.* Let $`\omega \in A \mathbin{\square} B`$, and let $`K`$ be a certificate of
   $`A`$ at $`\omega`$ whose complement certifies $`B`$. Let
   $`\varphi_\omega(y) = \prod_i w_i(y_i)`$ (`testFunction`), where $`w_i`$ has the value $`2`$ at
   $`\omega_i`$ and $`-1`$ at the other point if $`i \in K`$, and the values $`0`$ and $`1`$ if
   $`i \notin K`$. Then

   $`\displaystyle (G \varphi_\omega)(x) = \begin{cases} 3^{\lvert K \rvert}\, 2^{\#\{i\ :\ x_i \ne \omega_i\}} & \text{if } x = \omega \text{ on } K, \\ 0 & \text{otherwise} \end{cases}`$

   (`agreeKernel_mulVec_testFunction`). So $`G \varphi_\omega`$ vanishes outside $`A`$. If
   $`\varphi_\omega(y) \ne 0`$, then $`y^c`$ agrees with $`\omega`$ outside $`K`$, so $`y^c \in B`$.
3. *Reduction modulo $`2`$.* The values of $`G \varphi_\omega`$ are integers, odd at $`\omega`$ and
   even at all other points. So the square matrix of the numbers $`(G \varphi_\omega)(\omega')`$,
   $`\omega, \omega' \in A \mathbin{\square} B`$, is the identity modulo $`2`$, its determinant is
   odd, and the functions $`G \varphi_\omega`$ are linearly independent
   (`linearIndependent_agreeKernel_mulVec_testFunction`).
4. *Restriction to $`Q`$.* Let $`\varphi = \sum_\omega c_\omega \varphi_\omega`$ vanish on $`Q`$.
   Outside $`Q`$ either all $`\varphi_\omega`$ or all $`G \varphi_\omega`$ vanish, by the second
   item. Hence $`\sum_x \varphi(x) (G \varphi)(x) = 0`$, so $`\varphi = 0`$ by the first item. Then
   $`\sum_\omega c_\omega G \varphi_\omega = 0`$, and all $`c_\omega`$ vanish by the third item
   (`linearIndependent_restrict_of_posDef`).

For a general $`z`$ fix the coordinates $`i`$ with $`z_i = 0`$ and apply the first case to the
others. Restrictions to $`Q`$ of the functions $`G \varphi_\omega`$ are linearly independent as
well, by the same argument with $`G^{-1}`$. Hence there is an injective map
$`\alpha : A \mathbin{\square} B \to Q`$ with $`(G \varphi_\omega)(\alpha(\omega)) \ne 0`$, so that
$`\alpha(\omega)`$ agrees with $`\omega`$ on $`K`$ (`exists_injective_of_certifies`). Put the fixed
coordinates into $`K`$. Then the maps for the different values of these coordinates have disjoint
images, and together they are injective. $`\square`$

*From the cube to product measures.* Let $`P`$ be a product measure on a finite product $`\Omega`$ of
$`n`$ countable sets. For $`x, y \in \Omega`$ and $`u \in \{0, 1\}^n`$ let $`m(u)`$ be the point that takes
the coordinate $`i`$ from $`y`$ if $`u_i = 1`$ and from $`x`$ if $`u_i = 0`$. The exchange
$`(x, y) \mapsto (m(u), m(u \oplus (1, \dots, 1)))`$ preserves $`P \otimes P`$ for every $`u`$. So
$`P(A) P(B)`$ and $`P(A \mathbin{\square} B)`$ are averages, over independent $`x, y`$ with the law $`P`$,
of $`2^{-n}`$ times the numbers of points in $`m^{-1}(A) \cap (m^{-1}(B) \oplus (1, \dots, 1))`$ and in
$`m^{-1}(A \mathbin{\square} B) \subseteq m^{-1}(A) \mathbin{\square} m^{-1}(B)`$. For fixed $`x, y`$
the inequality on the cube compares these two numbers (`tsum_box_mul_tsum_le`). A family of events
is treated by induction, because the union of the certificates of its members certifies their
disjoint occurrence (`certifies_boxAll`). Certificates are finite, so countable products are limits
of finite ones (`tendsto_pi_boxAll_certifying`).

*Relation to the literature.* The inequality is due to J. van den Berg and H. Kesten, J. Appl.
Probab. 22 (1985), 556–569, for increasing events, and to D. Reimer, Combin. Probab. Comput. 9
(2000), 27–32, for arbitrary events. The proof on the cube given above is Reimer's linear algebra in
another form. Let $`z = (1, \dots, 1)`$, as in his theorem. He considers three families of vectors
with $`2^n`$ coordinates: one vector for each point of $`A \mathbin{\square} B`$, and two auxiliary
families, which together have one vector for each point outside $`Q`$. He shows that the families
are orthogonal to each other and that each is linearly independent, the first one by computing
modulo $`2`$, and counts dimensions. A self-contained account is C. Borgs, J. T. Chayes, and D.
Randall, *The van den Berg–Kesten–Reimer inequality: a review*, in: Perplexing Problems in
Probability, Birkhäuser, 1999, 159–173. The proof above needs only the first family; the quadratic
form of the positive definite kernel $`G`$ takes over the role of the other two. With $`\sqrt2`$ in
place of $`2`$ in the kernel, and suitable $`w_i`$, the functions $`G \varphi_\omega`$ become
Reimer's vectors, up to constant factors and a linear change of variables in each coordinate.

### 6.2 Vertex-disjoint paths

Modules `DisjointOccurrence/Defs` and `DisjointOccurrence/VertexPaths`, and, for orbits of injective
maps, `Tools/Combinatorics/InjectiveMap`.

Let $`V`$ be a finite set of vertices. Every vertex $`v`$ has a *state*: it is closed, or it is open
with a set $`N(v) \subseteq V`$ of out-neighbours. An *open path* from $`A \subseteq V`$ to
$`B \subseteq V`$ is a sequence of distinct open vertices that starts in $`A`$, ends in $`B`$, and in
which every vertex is an out-neighbour of the preceding one (`IsOpenVertexPath`). A single open
vertex of $`A \cap B`$ is such a path.

**Theorem (`vertexDisjointPaths_logConcave`).** Let the states of
different vertices be independent, and let $`f(k)`$ be the probability that there are $`k`$ pairwise
vertex-disjoint open paths from $`A`$ to $`B`$. Then for all $`k \ge 0`$

```math
f(k) f(k + 2) \le f(k + 1)^2.
```

The proof expresses the number of paths as a rank. Attach to every vertex $`v`$ the finite set
(`pathTargets`)

```math
T(v) = \{w \in V \setminus A : w = v, \text{ or } v \text{ is open and } w \in N(v)\} \cup \{\tau_v : v \text{ is open and } v \in B\},
```

where the *sinks* $`\tau_v`$, $`v \in V`$, are additional elements.

**Theorem (`ncard_compl_add_le_transversalRank_iff`).** There are $`k`$ pairwise vertex-disjoint open
paths from $`A`$ to $`B`$ exactly when $`\lvert V \setminus A \rvert + k`$ of the sets $`T(v)`$, $`v \in V`$,
have distinct representatives.

- *From paths to representatives.* A vertex $`w \notin A`$ on one of the $`k`$ paths represents $`T(v)`$
  for its predecessor $`v`$ on this path. A vertex $`w \notin A`$ on none of the paths represents its
  own set $`T(w)`$. For the last vertex $`v`$ of a path, the sink $`\tau_v`$ represents $`T(v)`$.
- *From representatives to paths.* Choose distinct representatives of exactly
  $`\lvert V \setminus A \rvert + k`$ of the sets. If the representative of $`T(v)`$ is a vertex, call
  it $`g(v)`$, and extend $`g`$ to an injective map $`V \to V`$ (`exists_injective_extend`). Follow $`g`$
  from every $`a \in A`$ up to the first vertex $`v`$ for which $`T(v)`$ is not represented by a vertex.
  No representative lies in $`A`$, so these orbits are pairwise disjoint and end
  (`exists_disjoint_iterates`), and each of their steps leads to an out-neighbour. For exactly
  $`\lvert A \rvert - k`$ vertices $`v`$ the set $`T(v)`$ has no representative. So at least $`k`$ of the
  $`\lvert A \rvert`$ orbits end at a vertex $`v`$ with the representative $`\tau_v`$, that is, at an open
  vertex of $`B`$.

The set $`T(v)`$ depends only on the state of $`v`$. So the pairs $`(v, T(v))`$ are independent random
elements, and §1.6 applies to their transversal rank (§1.7), with $`\lvert V \setminus A \rvert + k`$
in place of $`k`$.

### 6.3 Disjoint connections in networks, digraphs, and graphs

Modules `DisjointOccurrence/OpenConnections` and `DisjointOccurrence/GraphPaths`, and, for chains
without repetitions, `Tools/Combinatorics/SimpleChain`; the bond network of a simple graph is in
`Network/OfSimpleGraph`.

Let $`V`$ be any set of vertices and $`E`$ a finite or countable set of hyperedges. The hyperedge $`e`$ is
open with probability $`p_e \in [0, 1]`$, independently of the others. It leads from every vertex of a
set $`I(e) \subseteq V`$ to every vertex of a set $`O(e) \subseteq V`$. For $`S, T \subseteq V`$ let
$`\{S \to T\}`$ be the event that a chain of open hyperedges leads from a vertex of $`S`$ to a vertex of
$`T`$ (`openConn`).

- In a network (§2.1), $`I(e) = O(e) = \mathrm{members}(e)`$, and $`\{\{s\} \to \{t\}\}`$ is the event
  $`s \leftrightarrow t`$ (`Network.setOf_conn_eq_openConn`).
- In a directed multigraph, $`I(e)`$ consists of the tail and $`O(e)`$ of the head of the arc $`e`$.

**Theorem (`boxPow_openConn_logConcave`, `boxPow_openConn_rootMonotone`).** Let
$`f(k) = P(\{S \to T\}^{\square k})`$. Then for all $`k \ge 0`$

```math
f(k) f(k + 2) \le f(k + 1)^2, \qquad f(k + 1)^k \le f(k)^{k + 1}.
```

For $`k \ge 1`$ the second inequality says that $`f(k)^{1/k}`$ does not increase. For open paths in a
graph this is Conjecture 1.4 of N. Gladkov, *Percolation Inequalities and Decision Trees*,
arXiv:2408.08457. The library states the following cases.

- **Networks (`Network.disjointPathProb_logConcave`, `Network.disjointPathProb_rootMonotone`;
  `GladkovConjecture`).** Here $`f(k)`$ is `Network.disjointPathProb G p s t k`, the probability that
  $`\{s \leftrightarrow t\}`$ occurs $`k`$ times disjointly. This event means that there are $`k`$
  pairwise disjoint finite sets of open hyperedges, each of which joins $`s`$ to $`t`$
  (`Network.mem_boxPow_conn_iff`). Hyperedges of all sizes, loops, and parallel edges are allowed.
- **Simple graphs (`edgeDisjointPaths_logConcave`).** The event means that there are $`k`$ pairwise
  edge-disjoint open paths from $`s`$ to $`t`$ (`mem_boxPow_conn_edgeSet_iff`).
- **Directed multigraphs (`directedPaths_logConcave`, `directedPaths_rootMonotone`;
  `GladkovConjecture`).** The event means that there are $`k`$ pairwise disjoint finite sets of open
  arcs, each of which contains a directed path from $`s`$ to $`t`$ (`IsUpperSet.mem_boxAll_iff`); the
  connection by open arcs is $`\{\{s\} \to \{t\}\}`$ (`setOf_reflTransGen_eq_openConn`).

*Proof.* If $`S \cap T \ne \varnothing`$, the event $`\{S \to T\}`$ is certain (`openConn_eq_univ`). Let
$`S \cap T = \varnothing`$.

- *Finite $`E`$.* Regard the hyperedges as the vertices of a directed graph in which an open $`e`$ has
  the out-neighbours $`e'`$ with $`O(e) \cap I(e') \ne \varnothing`$. Then $`\{S \to T\}`$ occurs $`k`$
  times disjointly exactly when this graph has $`k`$ pairwise vertex-disjoint open paths from the
  hyperedges $`e`$ with $`I(e) \cap S \ne \varnothing`$ to those with $`O(e) \cap T \ne \varnothing`$
  (`mem_boxPow_openConn_iff`). The states of the hyperedges are independent, and §6.2 applies.
- *Countable $`E`$.* Certificates are finite, so $`f(k)`$ is the limit of the corresponding
  probabilities for the finite subsets of $`E`$ (`BernoulliCube.tendsto_pi_real_boxPow_certifying`,
  `certifying_openConn`).
- *Roots.* $`f(0) = 1`$ and $`f`$ does not increase, so §1.8 gives the second inequality. $`\square`$

**Two connections.** By §6.1 the probability that $`a \leftrightarrow b`$ and
$`c \leftrightarrow d`$ hold through disjoint sets of open hyperedges is at most
$`P(a \leftrightarrow b)\, P(c \leftrightarrow d)`$ (`Network.bernProb_disjoint_chains_le`, module
`Network/TwoConnections`).

### 6.4 Even clusters and pairings

Modules `DisjointOccurrence/TJoin` and `DisjointOccurrence/EvenClusters`.

Let $`G`$ be a multigraph, that is a network whose hyperedges have at most two members
(`Network.IsBond`). *Terminals* are given by a map $`t : \iota \to V`$ and may coincide; they are
counted by their labels. Let $`S \subseteq \iota`$ be a finite set of labels. A *pairing* of $`S`$ is a
partition of $`S`$ into sets with two elements.

**Theorem (`Network.setOf_even_eq_iUnion_boxAll`).** Every open cluster contains an even number of
the terminals $`t_i`$, $`i \in S`$, exactly when for some pairing $`M`$ of $`S`$ the events
$`\{t_i \leftrightarrow t_j\}`$, $`\{i, j\} \in M`$, occur disjointly.

The sets of vertices and edges may be infinite. For a set $`T`$ of vertices of a finite multigraph
this is the identity (`Network.setOf_even_inter_cluster_eq_iUnion_boxAll`; `EvenClustersHafnian`)

```math
\{\lvert T \cap K_v(\omega) \rvert \text{ is even for all } v \in V\} = \bigcup_M \mathop{\square}_{\{x, y\} \in M} \{x \leftrightarrow y\},
```

where $`M`$ runs over the pairings of $`T`$ and $`K_v(\omega)`$ is the cluster of $`v`$.

**Pairing inequality (`Network.bernProb_even_le_sum_prod`,
`Network.bernProb_even_inter_cluster_le_sum_prod`; `EvenClustersHafnian`).** For finitely many
independent edges,

```math
P\bigl(\lvert T \cap K_v \rvert \text{ is even for all } v\bigr) \le \sum_M \prod_{\{x, y\} \in M} P(x \leftrightarrow y).
```

This follows from the identity by §6.1. The right side is the hafnian of the matrix of the
connection probabilities of the points of $`T`$. For hyperedges with more than two members the
inequality can fail (not formalized): if $`T`$ consists of the members of a single hyperedge with four
members, open with probability $`p \in (0, \tfrac{1}{3})`$, the left side is $`p`$ and the right side is
$`3p^2 < p`$.

*Proof of the identity.* If the two terminals of every pair of $`M`$ are joined, every cluster
contains both or none of them, so it contains an even number of terminals
(`Network.even_card_of_finpartition`). The converse uses boundaries modulo $`2`$. The boundary of an
edge with ends $`x \ne y`$ is the formal sum $`\partial e = [x] + [y]`$ with coefficients in
$`\mathbb{Z}/2`$, and $`\partial e = 0`$ for a loop or an empty hyperedge (`Network.boundary`). A finite
set $`K`$ of edges is an *$`S`$-join* if $`\sum_{e \in K} \partial e = \sum_{i \in S} [t_i]`$
(`Network.IsTJoin`).

1. If some $`S`$-join consists of open edges, every cluster contains an even number of the terminals
   in $`S`$ (`Network.IsTJoin.even_card`). Indeed the number of points in a given cluster, modulo $`2`$,
   is a linear function of formal sums that vanishes on the boundary of every open edge.
2. Conversely, if all clusters are even, some set of open edges is an $`S`$-join
   (`Network.exists_isTJoin`). Let $`r(x)`$ be a chosen point of the cluster of $`x`$. Evenness gives
   $`\sum_{i \in S} [r(t_i)] = 0`$, so $`\sum_{i \in S} [t_i] = \sum_{i \in S} ([t_i] - [r(t_i)])`$, and
   $`[x] - [y]`$ is a sum of boundaries of open edges whenever $`x \leftrightarrow y`$.
3. Let $`J`$ be an $`S`$-join and $`i \in S`$. There are $`j \in S`$, $`j \ne i`$, and $`K \subseteq J`$ such
   that $`K`$ is an $`\{i, j\}`$-join and $`J \setminus K`$ is an $`(S \setminus \{i, j\})`$-join
   (`Network.IsTJoin.exists_pair`). To see this, open exactly the edges of $`J`$. By the first item
   the cluster of $`t_i`$ contains another terminal $`t_j`$ with $`j \in S`$, and the second item gives
   $`K`$.
4. Induction on $`S`$ gives a pairing of $`S`$ with pairwise disjoint joins of its pairs
   (`Network.IsTJoin.exists_finpartition`). An open join of $`\{i, j\}`$ joins $`t_i`$ to $`t_j`$, by the
   first item. $`\square`$

**Four vertices.** For vertices $`a, b, c, d`$ of a multigraph, possibly equal, let

```math
L = P(a \leftrightarrow b,\, c \leftrightarrow d) + P(a \leftrightarrow c,\, b \leftrightarrow d,\, a \nleftrightarrow b) + P(a \leftrightarrow d,\, b \leftrightarrow c,\, a \nleftrightarrow b).
```

This is the probability that $`a, b, c, d`$ are joined in pairs in one of the three possible ways: if
the second or the third way occurs together with $`a \leftrightarrow b`$, so does the first. Then

```math
L \le P(a \leftrightarrow b) P(c \leftrightarrow d) + P(a \leftrightarrow c) P(b \leftrightarrow d) + P(a \leftrightarrow d) P(b \leftrightarrow c),
```

```math
L \le P\bigl(a \leftrightarrow b \text{ or } a \leftrightarrow c \text{ or } a \leftrightarrow d\bigr) \cdot P\bigl(b \leftrightarrow c \text{ or } b \leftrightarrow d \text{ or } c \leftrightarrow d\bigr)
```

(`Network.bernProb_four_point_le_pairing`, `Network.bernProb_four_point_le_mul`). Both follow from
§6.1 and one inclusion: if $`a, b, c, d`$ are joined in pairs, then they are joined disjointly in
pairs, possibly in other ones (`Network.setOf_four_point_subset`).

### 6.5 The Loomis–Whitney inequality for increasing events

Library `BernoulliCube`; its guide has the proofs in section 15.

Identify a configuration in $`\{0, 1\}^n`$ with the set $`U \subseteq \{1, \dots, n\}`$ of its open
coordinates. For weights $`\lambda \in [0, \infty)^n`$ the *generating function* of an event
$`D \subseteq \{0, 1\}^n`$ is $`Z(D) = \sum_{U \in D} \prod_{i \in U} \lambda_i`$ (`openWeight`). If
$`p_i < 1`$ and $`\lambda_i = p_i / (1 - p_i)`$ for all $`i`$, then
$`P_p(D) = \prod_i (1 - p_i) \cdot Z(D)`$ (`bernProb_eq_mul_openWeight`).

Let $`A_1, \dots, A_K`$ be increasing events, let $`D`$ be their disjoint occurrence, and let $`D_l`$ be
the disjoint occurrence of all of them except $`A_l`$. Let $`A \ne \{0, 1\}^n`$ be an increasing event.

- **Families (`openWeight_boxAll_pow_le_prod`).**
  $`Z(D)^{K - 1} \le \prod_{l = 1}^K Z(D_l)`$.
- **Equal events (`pow_mul_openWeight_boxPow_succ_pow_le`; `BoxPowLoomisWhitney`).** For all
  $`k \ge 0`$

  $$Z(A^{\square (k + 1)})^k \le \frac{k!}{(k + 1)^k}\thinspace Z(A^{\square k})^{k + 1}.$$

- **Sharpness (`exists_lt_openWeight_boxPow`; `BoxPowLoomisWhitney`).** For no $`k`$ can the constant
  $`k! / (k + 1)^k`$ be replaced by a smaller one that is valid for all $`n`$, $`\lambda`$, and $`A`$.

The form is that of the Loomis–Whitney inequality, with $`D_l`$ in place of the projections of $`D`$.
But here $`D \subseteq D_l`$. So the inequality for families is trivial, for arbitrary events,
whenever $`Z(D) \ge 1`$: then $`Z(D)^{K - 1} \le Z(D)^K \le \prod_l Z(D_l)`$. In particular it has no
content for $`\lambda = (1, \dots, 1)`$, where $`Z`$ counts points. The theorem is about small weights,
for which $`Z(D) < 1`$, and there the proof uses that the events are increasing.

Its use is for product measures. For $`p \in [0, 1]^n`$

```math
\prod_i (1 - p_i) \cdot P_p(D)^{K - 1} \le \prod_{l = 1}^K P_p(D_l), \qquad \prod_i (1 - p_i) \cdot P_p(A^{\square (k + 1)})^k \le \frac{k!}{(k + 1)^k}\, P_p(A^{\square k})^{k + 1}
```

(`prod_mul_bernProb_boxAll_pow_le_prod`, `prod_mul_pow_mul_bernProb_boxPow_succ_pow_le`). Since
$`k! / (k + 1)^k \le \tfrac{2}{9}`$ for $`k \ge 2`$, the second inequality has the following
consequence; its case $`k = 1`$ is §6.1.

**Theorem (`bernProb_boxPow_succ_pow_le_of_two_ninths_le`).** If
$`\prod_i (1 - p_i) \ge \tfrac{2}{9}`$, that is if all coordinates are closed with probability at
least $`\tfrac{2}{9}`$, then for every increasing event $`A`$ and all $`k \ge 0`$

```math
P_p(A^{\square (k + 1)})^k \le P_p(A^{\square k})^{k + 1}.
```

So $`P_p(A^{\square k})^{1/k}`$ does not increase in $`k \ge 1`$. Without the condition this can fail,
by §6.6.

**Rare open coordinates (`bernProb_boxAll_pow_le_exp_mul_prod`).** Let $`p_i < 1`$ and
$`L = \sum_i p_i / (1 - p_i)`$. The factor $`\prod_i (1 - p_i)^{-1}`$, which is about $`e^L`$ for
small $`L`$, can be replaced by one without a term of order $`L`$ in the exponent:
$`P_p(D)^{K - 1} \le e^{(K + 1/4) L^2} \prod_{l = 1}^K P_p(D_l)`$.

### 6.6 What fails for general increasing events

Library `BernoulliCube`; its guide has the constructions in section 16.

For an increasing event $`A \subseteq \{0, 1\}^n`$ let $`f(k) = P(A^{\square k})`$. The inequalities of
§6.3 for connection events do not hold for all increasing events, not even if all coordinates have
one prescribed bias $`p \in (0, 1)`$.

- **Log-concavity (`exists_bernProb_const_boxPow_two_sq_lt`).** For every
  $`p \in (0, 1)`$ some increasing event on a finite cube with all biases $`p`$ satisfies
  $`f(2)^2 < f(1) f(3)`$.
- **Roots (`exists_mul_bernProb_const_boxPow_pow_lt`; `BoxPowRootMonotoneFails`).** For every
  $`k \ge 2`$, every $`p \in (0, 1)`$, and every constant $`C`$ some increasing event on a finite cube
  with all biases $`p`$ satisfies $`C f(k)^{k + 1} < f(k + 1)^k`$. For $`k = 1`$ and $`C = 1`$ this is
  impossible, by §6.1.

Both are first proved for suitable biases and then transferred to the bias $`p`$.

**Transfer (`exists_monotone_abs_bernProb_boxAll_sub_le`).** Let $`p \in (0, 1)`$, let $`P_r`$ be the
Bernoulli product on $`\{0, 1\}^N`$ with the biases $`r \in [0, 1]^N`$, and let $`\varepsilon > 0`$. There
are $`n`$ and a monotone map $`g : \{0, 1\}^n \to \{0, 1\}^N`$ such that for all families of increasing
events $`A_j`$

```math
\Bigl\lvert P_p\Bigl(\mathop{\square}_j g^{-1}(A_j)\Bigr) - P_r\Bigl(\mathop{\square}_j A_j\Bigr) \Bigr\rvert \le \varepsilon,
```

where all coordinates of $`\{0, 1\}^n`$ have the bias $`p`$. Each coordinate $`i`$ of $`\{0, 1\}^N`$ is
replaced by a block of coordinates of bias $`p`$ and an increasing event of this block that has
probability close to $`r_i`$ and occurs twice disjointly with probability close to $`0`$.

*The examples.* For log-concavity, take six coordinates $`l_1, l_2, l_3`$ of bias $`p`$ and
$`r_1, r_2, r_3`$ of bias $`r`$, and let $`A`$ be the event that all $`l_i`$ are open or some pair
$`\{l_i, r_i\}`$ is open. Then $`f(2)^2 < f(1) f(3)`$ if $`0 < p \le 1`$, $`r > 0`$, and $`9r \le p^2`$
(`bernProb_boxPow_two_sq_lt_sixEvent`). For the roots with $`k = 2`$, the example comes from the
planes of $`\mathbb{F}_2^d`$ (`exists_mul_bernProb_boxPow_two_pow_lt`), and one more coordinate leads
from $`k`$ to $`k + 1`$ (`exists_mul_bernProb_boxPow_addCoord_pow_lt`).

### 6.7 The headline statements on disjoint occurrence

Modules `DisjointOccurrence/Statements` and `DisjointOccurrence/Main`. As in §5.5, each proposition
is defined in `Statements` and proved in `Main` under the same name with a lower-case first letter.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `Reimer` | Reimer's inequality for a finite family of events on a countable product of finite spaces, and $`\lvert A \mathbin{\square} B \rvert \le \lvert A \cap (B \oplus z) \rvert`$ on the cube | `BernoulliCube.infinitePi_boxAll_le_prod`, `BernoulliCube.ncard_box_le_ncard_inter_xor` | §6.1 |
| `RankTailLogConcave` | rank of independent random elements of a matroid | `eRk_tail_mul_tail_le_sq` | §1.6 |
| `GladkovConjecture` | Gladkov's Conjecture 1.4: log-concavity and roots, for networks with countably many hyperedges and for directed multigraphs | `Network.disjointPathProb_logConcave`, `Network.disjointPathProb_rootMonotone`, `directedPaths_logConcave`, `directedPaths_rootMonotone` | §6.3 |
| `EvenClustersHafnian` | even clusters are disjointly joined pairs, and the pairing (hafnian) inequality | `Network.setOf_even_inter_cluster_eq_iUnion_boxAll`, `Network.bernProb_even_inter_cluster_le_sum_prod` | §6.4 |
| `BoxPowLoomisWhitney` | the Loomis–Whitney inequality for equal events with the constant $`k! / (k + 1)^k`$, which is best possible | `BernoulliCube.pow_mul_openWeight_boxPow_succ_pow_le`, `BernoulliCube.exists_lt_openWeight_boxPow` | §6.5 |
| `BoxPowRootMonotoneFails` | roots fail at every step $`k \ge 2`$ and every bias | `BernoulliCube.exists_mul_bernProb_const_boxPow_pow_lt` | §6.6 |

The special cases and steps are library theorems: the van den Berg–Kesten–Reimer inequality for a
finite Bernoulli product (`BernoulliCube.bernProb_boxAll_le_prod`, §6.1), the rank of a random
matrix (`finrank_span_tail_mul_tail_le_sq`, §1.6), vertex-disjoint paths
(`vertexDisjointPaths_logConcave`, §6.2), edge-disjoint paths in a simple graph
(`edgeDisjointPaths_logConcave`, §6.3), the two inequalities for four vertices
(`Network.bernProb_four_point_le_pairing`, `Network.bernProb_four_point_le_mul`, §6.4), the
Loomis–Whitney inequality for a family (`BernoulliCube.openWeight_boxAll_pow_le_prod`) and its
consequence for small total mass (`BernoulliCube.bernProb_boxPow_succ_pow_le_of_two_ninths_le`,
§6.5), the transfer to one bias (`BernoulliCube.exists_monotone_abs_bernProb_boxAll_sub_le`), and
the failure of log-concavity (`BernoulliCube.exists_bernProb_const_boxPow_two_sq_lt`, §6.6).

### 6.8 Menger's theorem for connections to a root

Module `DisjointOccurrence/Menger`.

Menger's theorem is not in Mathlib. It is proved here first for the directed graphs of §6.2 and then
for connections of several vertices to one root in a network, the form used in §8.2.

**Theorem (vertex form, `exists_disjoint_isOpenVertexPath_iff`).** Let $`V`$ be finite, and let every
vertex be closed or open with a set of out-neighbours, as in §6.2. There are $`k`$ pairwise
vertex-disjoint open paths from $`A`$ to $`B`$ exactly when every set $`C \subseteq V`$ that meets all
open paths from $`A`$ to $`B`$ has $`\lvert C \rvert \ge k`$.

*Proof.* The vertices of $`k`$ disjoint paths meet $`C`$ in $`k`$ different points
(`le_card_of_isOpenVertexPath`). Conversely, suppose there are no $`k`$ disjoint paths. By §6.2 the
transversal rank of the sets $`T(v)`$ (`pathTargets`) is then less than
$`\lvert V \setminus A \rvert + k`$. The minimum in the formula of §1.7 is attained at some
$`D \subseteq V`$ (`exists_transversalRank_image_eq`), so the rank is
$`\bigl\lvert \bigcup_{v \in D} T(v) \bigr\rvert + \lvert V \setminus D \rvert`$. Let $`C(D)`$ consist
of the vertices outside $`D`$ that lie in $`A`$ or are out-neighbours of vertices of $`D`$, and of the
open vertices of $`D \cap B`$ (`pathCut`). An open path that avoided $`C(D)`$ would start in $`D`$, stay
in $`D`$, and end at an open vertex of $`D \cap B`$, which lies in $`C(D)`$. So $`C(D)`$ meets every open
path (`exists_mem_pathCut`). Counting gives

```math
\lvert C(D) \rvert + \lvert V \setminus A \rvert \le
\Bigl\lvert \bigcup_{v \in D} T(v) \Bigr\rvert + \lvert V \setminus D \rvert
```

(`card_pathCut_add_le`), hence $`\lvert C(D) \rvert < k`$ (`exists_card_lt_of_not_exists_paths`).
$`\square`$

**Theorem (connections to a root, `Network.mem_boxAll_conn_iff`).** Let $`G`$ be a network
with finitely many hyperedges, $`(t_j)_{j \in J}`$ a finite family of vertices, possibly with
repetitions, $`r`$ a vertex, and $`\omega`$ a configuration. The events $`\{t_j \leftrightarrow r\}`$,
$`j \in J`$, occur disjointly at $`\omega`$ exactly when every finite set $`Z`$ of hyperedges satisfies

```math
\#\{j \in J : t_j \nleftrightarrow r \text{ after the hyperedges of } Z \text{ are closed}\} \le \lvert Z \rvert.
```

The events occur disjointly when the vertices $`t_j`$ are joined to $`r`$ by pairwise disjoint sets of
open hyperedges (`IsUpperSet.mem_boxAll_iff`). If $`t_j = s`$ for all $`j \in J`$, the condition says
that no set of fewer than $`\lvert J \rvert`$ hyperedges separates $`s`$ from $`r`$: this is Menger's
theorem for the pair $`s, r`$, for hyperedges of any size.

*Proof.* Disjoint connections that are cut by $`Z`$ meet $`Z`$ in different hyperedges
(`Network.ncard_not_conn_le_of_mem_boxAll`). For the converse consider the directed graph on
$`J \sqcup E`$ (`Network.fanState`): the index $`j`$ is open and points to the hyperedges that contain
$`t_j`$, an open hyperedge points to the hyperedges that meet it, and a closed hyperedge is closed.
The paths start at the indices and end at the hyperedges that contain $`r`$ or at the indices $`j`$ with
$`t_j = r`$ (`Network.fanEnds`). No vertex points to an index, so an open path visits only its first
index $`j`$, and its hyperedges are open and join $`t_j`$ to $`r`$ (`IsOpenVertexPath.fan_conn`). Suppose
a set $`C`$ of fewer than $`\lvert J \rvert`$ vertices met all open paths, and let $`Z = C \cap E`$. A
connection of $`t_j`$ to $`r`$ that avoids $`Z`$ gives an open path that visits only $`j`$ and hyperedges
outside $`Z`$ (`Network.exists_isOpenVertexPath_fan_of_conn`), so every index outside $`C`$ is separated
from $`r`$ by closing $`Z`$. There are more than $`\lvert Z \rvert`$ such indices, against the hypothesis.
The vertex form therefore gives $`\lvert J \rvert`$ disjoint open paths (`Network.exists_fan_paths`),
one from each index, and their hyperedges are the disjoint connections
(`Network.mem_boxAll_of_fan_paths`). $`\square`$

## 7. Three Terminals

This chapter proves inequalities for the partition of three terminals in bond percolation and some
of their extensions to more terminals: isolation inequalities, reverse Harris inequalities and their
sharpness, the root covariance bound $`v^2 \le 3pq\delta`$, the star ratio, entropy bounds for the
root covariance and the entropy constant, the exact set of the laws of site percolation on three
terminals, the floor and the roof of the set of the laws of bond percolation, and the gap between
finite bond networks and their limits. The last section uses networks with three terminals as
gadgets in a counterexample to the bunkbed conjecture. Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapters 15–20), which also
lists what is not formalized. The proofs use conditional association and the repulsion of separated
clusters (§4.2, §5.2), resampling of clusters (§4.7), and induction on edges (§2.7, §1.10).

**Setting.** Module `ThreePoint/Defs`. A law on three terminals is a function $`\mu`$ on
`Setoid (Fin 3)`. Its five partitions are $`\bot`$, $`\mathrm{alone}\ 0`$, $`\mathrm{alone}\ 1`$,
$`\mathrm{alone}\ 2`$, and $`\top`$, where `alone i` has the blocks $`\{i\}`$ and $`\{i\}^c`$
(`setoid_fin_three_cases`, `sum_setoid_fin_three`). Write

```math
o = \mu(\bot), \qquad x_i = \mu(\mathrm{alone}\ i), \qquad s = \mu(\top),
```

so that the isolation probabilities are $`I_i = o + x_i`$ (`isolProb_fin_three`) and the connection
probabilities are $`P_{jk} = s + x_i`$ for $`\{i, j, k\} = \{0, 1, 2\}`$ (`connProb_fin_three`). The
*root covariance* at $`i`$ is the covariance of $`\{i \sim j\}`$ and $`\{i \sim k\}`$,
$`v = s - P_{ij} P_{ik}`$ (`rootCov μ i j k`), and its *defect* is $`\delta = x_i`$, the probability
that $`j`$ and $`k`$ are joined and $`i`$ is alone. An inequality between such numbers that holds
for all bond networks holds on `bondClosure T` (§3.3). The law of three vertices of a bond network,
distinct or not, lies in `bondClosure (Fin 3)` (§3.2), so every statement on `bondClosure (Fin 3)`
holds for any three vertices of a finite multigraph.

### 7.1 Isolation

Modules `ThreePoint/Isolation/Basic`, `ThreePoint/Isolation/Exponent`, and, for the last part,
`ThreePoint/Isolation/Constant`, `ThreePoint/Isolation/CriticalTree`, and
`ThreePoint/Isolation/Corollaries`.

Let $`t : T \to V`$ be terminals of a bond network and $`S`$ a finite set of terminals. Write $`o_S`$ for
the probability that the terminals of $`S`$ are pairwise disconnected (`Network.separationProb`) and
$`I_i^S`$ for the probability that $`i`$ is joined to no other terminal of $`S`$
(`Network.isolationProb`). For the law $`\mu`$ of the network, $`\mu(\bot) = o_T`$ and `isolProb μ i`
$`= I_i^T`$.

**Theorem (`isolProb_goldenRatio`; `IsolationGoldenRatio`).** For every finite set of terminals and
every $`\mu`$ in `bondClosure T`,

```math
\mu(\bot)^{\varphi^2} \le \prod_i I_i, \qquad \varphi^2 = \frac{3 + \sqrt{5}}{2}.
```

The exponent does not depend on the number of terminals. The inequality fails for hyperedges: one
hyperedge that contains three terminals and is open with probability $`\tfrac{1}{2}`$ has
$`o = \tfrac{1}{2}`$ and $`\prod_i I_i = \tfrac{1}{8} < o^{\varphi^2}`$
(`exists_mem_hyperLaws_prod_isolProb_lt`).

**Theorem (`isolProb_isolationExponent`).** For $`k`$ terminals,
$`\mu(\bot)^{s_k} \le \prod_i I_i`$, where

```math
s_2 = 2, \qquad s_{k+1} = \frac{(k + 1)\, (s_k - 1/k)}{s_k + k - 2}
```

(`isolationExponent`, `isolationExponent_succ`). So $`s_3 = \tfrac{9}{4}`$ (`isolationExponent_three`)
and $`s_4 = \tfrac{92}{39}`$.

**Theorem (`isolationExponent_strictMonoOn`, `tendsto_isolationExponent`).** The exponents $`s_k`$
increase strictly from $`k = 2`$ on and tend to $`\varphi^2`$.

Since $`s_k < \varphi^2`$ (`isolationExponent_lt_goldenRatio_sq`) and $`\mu(\bot) \le 1`$, the bound
with $`\varphi^2`$ is weaker than the bound with $`s_k`$, but in its induction on the number of
terminals the exponent stays the same. The proofs have two parts.

- **Transfer (`Network.isolation_transfer`).** For $`j \in S`$ and a vertex $`v`$,

  $$P(R_j,\ t_j \sim v)\ o_S \le I_j^S\ P(O_S,\ t_j \sim v),$$

  where $`R_j`$ is the event that $`j`$ is isolated in $`S`$ and $`O_S`$ the event that the terminals of $`S`$
  are separated. It is the conditional association of §4.2 (`Network.rootedWeight_mul_le`) for the
  cluster of $`t_j`$ that avoids the other terminals, with the increasing functions
  $`\mathbf{1}\{v \in \cdot\}`$ and the probability that $`S \setminus \{j\}`$ is separated off the
  cluster.
- **Lift (`Network.separationProb_rpow_le_of_lift`).** Suppose that $`o_S^\beta \le \prod_{j \in S} (I_j^S)^{b_j}`$ on every bond network, with $`0 \le b_j < \beta`$. Let $`a > 0`$ be such that the form
  $`Q(X, E)`$ of §1.10 is nonnegative for $`E_j \ge 0`$, $`\sum_j E_j \le X`$. Then for a new terminal $`i`$

  $$o_{S \cup \lbrace i\rbrace}^\beta \le I_i^a \prod_{j \in S} I_j^{b_j}$$

  on every bond network, all probabilities taken for $`S \cup \{i\}`$. The proof is the induction on
  the edges at $`t_i`$ (§2.7) with the lift step of §1.10; one step is
  `Network.separationProb_rpow_le_of_edge`. Its loss condition is `Network.isolation_loss`: along an
  edge $`\{t_i, w\}`$ the relative loss of each $`I_j`$ is at most the share of the loss of $`o`$ in
  which $`w`$ is joined to $`t_j`$ (the transfer with $`v = w`$), and these shares add up to at most
  the loss of $`o`$, because $`w`$ is one vertex. Here the network must be a bond network.

*The golden ratio.* For unit weights, $`\beta = \varphi^2`$, and $`0 \le \sum_j E_j \le X`$,

```math
Q \ge \Bigl(\beta X - \sum_j E_j\Bigr)^2 - \beta X^2 \ge \bigl((\beta - 1)^2 - \beta\bigr) X^2 = 0
```

(`Network.goldenRatio_liftForm`). So the lift returns the inequality it started from, for one more
terminal (`Network.separationProb_rpow_goldenRatio_le`).

*The exponents $`s_k`$.* The step from $`k`$ to $`k + 1`$ terminals is the lift with unit far weights, the
exponent $`s_k`$, and the root weight $`r_k = (s_k - 1)^2 / (s_k - 1/k)`$ (`isolationRootWeight`,
`isolationExponent_liftForm`), followed by the product over the $`k + 1`$ choices of the root: if
$`o^\beta \le x_i^r \prod_{j \ne i} x_j`$ for each of $`n`$ roots $`i`$, then
$`o^{n\beta/(r + n - 1)} \le \prod_i x_i`$ (`rpow_le_prod_of_forall_rooted`), and
$`(k + 1)\, s_k / (r_k + k) = s_{k+1}`$ (`Network.separationProb_rpow_isolationExponent_le`). For
example $`r_3 = \tfrac{75}{92}`$. The increment

```math
s_{k+1} - s_k = \frac{3 s_k - s_k^2 - 1 - 1/k}{s_k + k - 2}
```

is positive while $`s_k`$ lies below the fixed point $`\alpha_k = \bigl(3 + \sqrt{5 - 4/k}\bigr)/2`$ of
the step (`isolationFixedPoint`, `isolationExponent_lt_isolationFixedPoint`,
`isolationExponent_lt_succ`), and $`s_k \ge \varphi^2 - 2/k`$
(`goldenRatio_sq_sub_le_isolationExponent`). Both bounds tend to $`\varphi^2`$.

**Theorem (`isolProb_weighted`; `WeightedIsolation`).** For a law $`\mu`$ in `bondClosure (Fin 3)`,
distinct terminals $`i, j, k`$, and $`\alpha \ge 0`$, $`\beta, \gamma > 0`$ with
$`\alpha (\beta^2 + \beta\gamma + \gamma^2) \le \beta\gamma (\beta + \gamma)`$,

```math
\mu(\bot)^{\beta + \gamma} \le I_i^\alpha\, I_j^\beta\, I_k^\gamma.
```

For the two terminals $`j, k`$ the separation and the isolation probabilities coincide, so
$`o^{\beta + \gamma} = I_j^\beta I_k^\gamma`$. For $`\alpha > 0`$ the lift with the root weight $`\alpha`$
and the far weights $`\beta, \gamma`$ applies, because its form is nonnegative under the condition on
$`\alpha`$ (`weighted_liftForm`); for $`\alpha = 0`$ the inequality follows from $`o \le I_j, I_k`$. With
$`\alpha = 1`$, $`\beta = \gamma = \tfrac{3}{2}`$ it reads $`o^6 \le I_i^2 I_j^3 I_k^3`$.

**Best exponents and consequences.**

- *The best exponent (`bestIsolationExponent`, `isLeast_bestIsolationExponent`).* For at least two
  terminals there is a smallest $`\kappa`$ such that $`\mu(\bot)^\kappa \le \prod_i I_i`$ on
  `bondClosure T`. It lies between $`2`$ and $`s_k`$ (`two_le_bestIsolationExponent`,
  `bestIsolationExponent_le`). Its value is not known, already for three terminals.
- *The weights $`2, 3, 3`$ (`eventually_isolProb_criticalTreeLaw_lt`).* For $`\alpha > 2`$ the
  inequality $`o^6 \le I_i^\alpha I_j^3 I_k^3`$ fails for the critical trees of §7.3.
- *Terminals with company (`sum_mul_card_joined_le`).* For any number of terminals and $`o > 0`$ the
  mean number of the terminals that are joined to another one is at most $`\varphi^2 \log(1/o)`$,
  because it is $`\sum_i (1 - I_i) \le \sum_i \log(1/I_i)`$.
- *Three edges and one hyperedge (`lawJoin_triangleLaw_hyperedgeLaw_notMem_bondClosure`).* For
  $`p < u < 1`$ the law of a triangle of three edges of probability $`p`$ together with a hyperedge
  on the three terminals of probability $`u`$ is not in `bondClosure (Fin 3)`.
- *Intermediate states.* For three terminals §3.6 gives $`I_i (1 - I_i) \le x_0 + x_1 + x_2`$
  (`isolProb_mul_le_of_mem_bondClosure`), hence $`\max(o, s) \le (1 - \min(o, s))^2`$ and
  $`\min(o, s) \le (3 - \sqrt5)/2 < 0.382`$ (`max_le_of_mem_bondClosure`,
  `min_le_of_mem_bondClosure`).

### 7.2 Reverse Harris inequalities

Modules `ThreePoint/ReverseHarris/Basic`, `ThreePoint/ReverseHarris/Potential`,
`ThreePoint/ReverseHarris/Local`, and `ThreePoint/ReverseHarris/Many`.

Harris' inequality says $`P(Y)\, P(U) \ge P(Y \cap U)`$ for an increasing event $`Y`$ and a decreasing
event $`U`$. A reverse inequality bounds $`P(Y)\, P(U)`$ by a constant times $`P(Y \cap U)`$. Let $`x`$ be a
root and $`S`$ a set of far vertices of a bond network, $`Y`$ the event that $`x`$ is joined to a vertex
of $`S`$, and $`U`$ the event that the vertices of $`S`$ are pairwise disconnected. Write $`y = P(Y)`$,
$`u = P(U)`$, and $`D = P(Y \cap U)`$. The vertices need not be distinct.

**Theorem (`Network.reverseHarris_refined`, `Network.reverseHarris`; `ReverseHarrisConstants`).**
For $`S = \{c, d\}`$, with $`o`$ the probability that $`x, c, d`$ are pairwise disconnected,

```math
(2 o)^3 \le P(x \nsim c,\; x \nsim d)\, (u + o)^3, \qquad y\, u \le \tfrac{3}{2}\, D.
```

The first inequality is weighted isolation with the weights $`1, \tfrac{3}{2}, \tfrac{3}{2}`$ for the
law of $`(x, c, d)`$ (`reverseHarris_refined_law`), $`o^3 \le I_x (I_c I_d)^{3/2}`$, together with
$`I_c I_d \le \bigl((I_c + I_d)/2\bigr)^2`$ and $`I_c + I_d = u + o`$. For the second, $`I_x = 1 - y`$,
$`D = u - o`$, and

```math
3 (u - o)(u + o)^3 - 2 u \bigl((u + o)^3 - 8 o^3\bigr) = (u - o)^3 (u + 3 o) \ge 0
```

(`mul_le_three_halves_of_refined`).

**Theorem (`Network.reverseHarrisMany`; `ReverseHarrisConstants`).** For every finite set $`S`$,
$`y\, u \le 4\, D`$.

The far terminals are indexed by a type $`\iota`$ and the root is `none : Option ι`; $`y`$, $`u`$, $`D`$ are
`Network.reachProb`, `Network.farSepProb`, and `Network.reachSepProb`. The proof shows $`D \ge u\, \Phi(y)`$ for the potential

```math
\Phi(y) = \frac{1}{2} - \frac{1}{2 - \log(1 - y)} \quad (y < 1), \qquad \Phi(1) = \frac{1}{2}
```

(`reverseHarrisPotential`), by induction on the edges at the root (`Network.reachSepProb_ge`), and
then uses $`y \le 4\, \Phi(y)`$ (`le_four_mul_reverseHarrisPotential`). If no edge joins the root to
another vertex, either a far terminal sits at the root and $`y = 1`$, $`D = u`$, or $`y = D = 0`$
(`Network.reverseHarris_base`). Along an edge $`\{x, w\}`$ the three probabilities are affine in its
probability, contraction joins the root more often and separates fewer far terminals, and $`u - D`$
decreases as well (`Network.reverseHarris_edge`). Write $`0`$ and $`1`$ for the erased and the
contracted edge.

- **Local inequality (`Network.reverseHarris_local`).** $`(u_0 - u_1)(1 - y_0) \le D_0 (y_1 - y_0)`$.
  For each far terminal $`j`$, with $`L_j = U \cap \{x \sim v_j\}`$,
  $`H_j = \{w \sim v_k \text{ for some } k \ne j\}`$, and $`R = Y^c`$, all in the erased network,

  $$P(L_j \cap H_j)\thinspace P(R) \le P(L_j)\thinspace P(R \cap H_j)$$

  (`Network.reverseHarris_one`). This is the two-set inequality of §5.1 for the cluster of $`x`$, with
  the increasing function $`\mathbf{1}\{v_j \in \cdot\}`$ times the probability that the other far
  terminals are separated off the cluster, and the decreasing probability that $`w`$ is joined to
  another far terminal off the cluster, together with Harris' inequality in the fresh exterior. The
  contraction destroys $`U`$ only on the events $`L_j \cap H_j`$, and it creates $`Y`$ on every
  $`R \cap H_j`$. So $`u_0 - u_1 \le \sum_j P(L_j \cap H_j)`$ and $`P(R \cap H_j) \le y_1 - y_0`$. The
  $`L_j`$ are disjoint with the union $`Y \cap U`$, so $`\sum_j P(L_j) = D_0`$, and the sum over $`j`$ gives
  the local inequality.
- **Scalar step (`reverseHarris_step`).** Since $`u - D`$ decreases, the local inequality gives
  $`-u' (1 - y) \le D\, y'`$ along the whole edge. Where $`f = D - u\, \Phi(y) < 0`$,

  $$f'' = -2 u' y' \Phi' - u\thinspace y'^2 \Phi'' \le u\thinspace y'^2 \Bigl(\frac{2 \Phi \Phi'}{1 - y} - \Phi''\Bigr) = 0$$

  by the differential equation $`(1 - y)\, \Phi'' = 2 \Phi \Phi'`$ (`reverseHarrisPotential_ode`), and
  the endpoint principle of §1.10 applies. The method gives no constant below $`4`$ (this remark is
  not in Lean): if $`\Phi(0) = 0`$ and $`(1 - y)\, \Phi'' \ge 2 \Phi \Phi'`$, then
  $`(1 - y)\, \Phi' + \Phi - \Phi^2`$ does not decrease, and for $`\Phi'(0) > \tfrac{1}{4}`$ this makes
  $`\Phi`$ unbounded on $`[0, 1)`$.

### 7.3 Critical trees and sharpness

Modules `ThreePoint/ReverseHarris/CriticalTree` and `ThreePoint/ReverseHarris/Sharp`.

Fix a root terminal $`x`$. One level of the *critical tree* takes two independent copies of a network,
moves the root of each to the end of a new edge of probability $`q`$, and glues the copies along all
terminals. On laws this is `treeStep x q μ = lawJoin (lawThin x q μ) (lawThin x q μ)` (§3.5); no
graph is needed. By the multiplicativity of the distribution function, with $`o = \mu(\bot)`$,
$`\lambda_j = \mu(\mathrm{block}\{x, j\})`$, $`I = P(x \text{ isolated})`$, and total mass one,

```math
o' = \Bigl(o + (1 - q) \sum_l \lambda_l\Bigr)^2, \qquad o' + \lambda_j' = \Bigl(o + (1 - q) \sum_l \lambda_l + q \lambda_j\Bigr)^2, \qquad I' = (q I + 1 - q)^2
```

(`treeStep_apply_bot`, `treeStep_apply_block`, `isolProb_treeStep`). If the far terminals are
pairwise separated, the partition is $`\bot`$ or $`\mathrm{block}\{x, j\}`$, so
$`P(U) = o + \sum_j \lambda_j`$ and $`P(Y \cap U) = \sum_j \lambda_j`$ (`lawProb_farSeparated`,
`lawProb_farSeparated_joined`).

**Theorem (`exists_mem_bondLaws_reverseHarris_gt`; `ReverseHarrisConstants`).** For $`m \ge 1`$ far
terminals no constant below $`2 - 1/m`$ is possible in the reverse Harris inequality: for every
$`C < 2 - 1/m`$ some law of a bond network has $`C\, P(Y \cap U) < P(Y)\, P(U)`$. For $`m = 2`$ the
constant $`\tfrac{3}{2}`$ of §7.2 is best possible.

*Proof.* The terminals are the root `none` and the far terminals `some j`. Start from the star with
fair edges (`fairStarLaw`) and apply `treeStep none (1 / 2)` $`n`$ times (`criticalTreeLaw m n`). By
symmetry $`\lambda_j = \lambda`$ for all $`j`$. With $`R = \lambda / o`$ and $`y = P(Y)`$,

```math
R' = \frac{R\, \bigl(4 + (2m + 1) R\bigr)}{(2 + m R)^2}, \qquad y' = y - \frac{y^2}{4}
```

(`criticalTreeLaw_ratio_succ`, `criticalTreeLaw_reach_succ`), and the reverse Harris ratio is
$`P(Y)\, P(U) / P(Y \cap U) = y\, (1 + m R) / (m R)`$. The increments of $`1/y`$ and $`1/R`$ tend to
$`\tfrac{1}{4}`$ and $`\tfrac{2m - 1}{4}`$, so by Cesàro's lemma (`tendsto_div_natCast_of_tendsto_sub`)
$`n y \to 4`$ and $`n R \to 4/(2m - 1)`$, and the ratio tends to $`2 - 1/m`$
(`tendsto_reverseHarris_ratio_criticalTreeLaw`). $`\square`$

The same tree over two edges of different probabilities is the binary cascade of §7.6.

### 7.4 The root covariance

Modules `ThreePoint/RootCovariance/VertexDeletion`, `ThreePoint/RootCovariance/FirstVariation`, and
`ThreePoint/RootCovariance/Basic`.

**Theorem (`Network.bernCov_sq_le_three_mul`; `RootCovariance`).** For vertices $`a, b, c`$ of a bond
network let $`p = P(a \sim b)`$, $`q = P(a \sim c)`$, $`\delta = P(b \sim c,\; a \nsim b)`$, and let $`v`$
be the covariance of $`\{a \sim b\}`$ and $`\{a \sim c\}`$. Then

```math
v^2 \le 3\, p\, q\, \delta.
```

The bound is multiplicative in $`p`$ and $`q`$, so it is incomparable with the entropy bounds of
§7.6 and much stronger when $`p`$ and $`q`$ are small. The best constant $`K`$ in
$`v^2 \le K p q \delta`$ is open. The catalog derives $`1.1689 < K`$ from a computer-assisted lower
bound for the star ratio of §7.5; this is not formalized.

The proof replaces $`b`$ by a set $`B`$ of roots, read as one contracted vertex, and inducts on the
edges at $`B`$. Let $`a`$, $`c`$ be vertices.

- **Deletion (`Network.one_sub_mul_sub_le_deletion`).** Let $`p = P(a \sim B)`$, let $`q`$ be the
  probability that $`a`$ and $`c`$ are joined through $`B`$ (joined, or both joined to $`B`$), let $`g`$ be
  the probability that $`a \sim c`$ after the edges at $`B`$ have been deleted, and let
  $`\delta = P(c \sim B,\; a \nsim B)`$. Then $`(1 - p)(q - g) \le p\, \delta`$. A lost connection uses
  an open edge between $`B`$ and the cluster $`K`$ of $`c`$ in $`\omega - B`$, and $`a \notin K`$. Given $`K`$,
  such an edge and the event $`a \sim B`$ off $`K`$ read disjoint sets of edges
  (`Network.bernProb_bridge_le`). With probability $`\delta + (q - g)`$ there is such an edge and
  $`a \notin K`$, so $`q - g \le p\, (\delta + q - g)`$. For $`c \in B`$ both sides are equal.
- **First variation (`Network.sq_mul_le_firstVariation`).** Let $`u = P(a \nsim B)`$,
  $`m = P(a \sim c,\; a \nsim B)`$, $`\delta = P(c \sim B,\; a \nsim B)`$, and
  $`s = P(a \sim B,\; c \sim B)`$. Then $`u^2 s \le u (2 - u)\, m + (1 - u^2)\, \delta`$. Take
  independent configurations $`X, Y`$, and let $`W_3`$ be $`X`$ with the edges at $`C_B(X)`$ taken from $`Y`$,
  $`W_1`$ the same off the cluster $`C_c(X)`$, and $`W_2`$ the same off $`C_a(X)`$. If $`a`$, $`B`$, $`c`$ are
  separated in $`X`$ and $`B`$ is joined to $`a`$ or $`c`$ in $`W_3`$, then $`B \sim a`$ in $`W_1`$ or $`B \sim c`$
  in $`W_2`$ (`Network.mem_or_mem_of_separated`). The resampling of §4.7 computes or bounds the three
  probabilities, and the inequality follows by algebra.
- **Seed (`Network.seed_le`).** Let $`0 \le h < 1`$, $`p = P(a \sim B) \le h`$,
  $`s = P(a \sim B,\; c \sim B)`$, $`r = P(c \sim B)`$, and let $`Q`$ be at least $`g`$. Then

  $$h (2 + h)\thinspace s \le (1 - h^2)\thinspace p\thinspace Q + 3 h^2 r.$$

  If $`P(a \sim B) = h`$, this is deletion plus first variation. Otherwise induct on the edges at
  $`B`$: with $`Q`$ fixed every term is affine in the probability of an edge $`e`$ at $`B`$, and at
  the two ends $`e`$ is erased and the roots are $`B`$ and $`B \cup e`$ (§2.7). If both values of
  $`P(a \sim B)`$ are at most $`h`$, average; if not, write the law as a mixture of the erased edge
  and of the edge at the probability where $`P(a \sim B) = h`$.

For $`B = \{b\}`$ and $`Q = q`$ the seed reads $`(1 - h)^2 p q - 2 h (1 - h)\, v + 3 h^2 \delta \ge 0`$
for $`h \in [p, 1)`$. The choice $`h = v / (v + 3\delta)`$ gives the theorem if it is at least $`p`$. If
it is smaller, then $`v (1 - p) < 3 \delta p`$, and $`v \le q (1 - p)`$ gives $`v^2 \le 3 p q \delta`$.
For $`\delta = 0`$ let $`h \to 1`$ (`sq_le_three_mul_of_seed`); for $`p = 1`$ the covariance vanishes. By
continuity the inequality holds on `bondClosure (Fin 3)` (`rootCov_sq_le_of_mem_bondClosure`).

### 7.5 The star ratio

Modules `ThreePoint/StarRatio/KeyInequality`, `ThreePoint/StarRatio/Algebra`,
`ThreePoint/StarRatio/Edge`, and `ThreePoint/StarRatio/Basic`.

**Theorem (`Network.sq_bernProb_conn_conn_mul_le`, `starRatio_of_mem_bondClosure`; `StarRatio`).**
For three vertices of a bond network, and for every law in `bondClosure (Fin 3)`,

```math
s^2\, (2 - o) \le \tfrac{9}{4}\, P_{01}\, P_{02}\, P_{12}.
```

In particular $`s \le \tfrac{3}{2} \sqrt{P_{01} P_{02} P_{12}}`$ (`top_le_of_mem_bondClosure`). The
proposition `StarRatio` is proved as `starRatio` in `ThreePoint/StarRatio/Basic`. The *star-ratio
constant* $`C_3`$ is the supremum of $`s / \sqrt{P_{01} P_{02} P_{12}}`$ over the laws of
`bondClosure (Fin 3)` with $`P_{01} P_{02} P_{12} > 0`$ (`starRatioConst`, `starRatioConst_def`).
Every such law has ratio at most $`C_3`$ (`top_div_sqrt_le_starRatioConst`), and
$`C_3 \le \tfrac{3}{2}`$ (`starRatioConst_le_three_halves`). The value of $`C_3`$ is not known.

Write $`\Pi = P_{01} P_{02} P_{12}`$ and $`\lvert P \rvert = P_{01} + P_{02} + P_{12}`$. For a law of
total mass one $`2 - o = 1 + \lvert P \rvert - 2s`$ (`two_sub_bot_eq`), so the claim is
$`G_P(s) \le C\, \Pi`$ with $`C = \tfrac{9}{4}`$ for the cubic
$`G_P(f) = f^2 (1 + \lvert P \rvert - 2f)`$. It increases while $`3f \le \lvert P \rvert`$, so a law
that satisfies the bound with $`\tfrac{9}{4}`$ satisfies $`G_P(s - \tau) < C\, \Pi`$ for every
$`C > \tfrac{9}{4}`$ and $`0 < \tau \le s`$ (`StarRatio.shifted_cubic_lt`).

- **One edge (`Network.edge_decomposition`, `Network.join_claim`).** Join a vertex $`w`$ to the
  terminal $`a`$. The probabilities of $`a \sim b`$, $`a \sim c`$, $`b \sim c`$, and $`abc`$ grow by
  $`z_1 + y_2 + y_3`$, $`z_2 + y_1 + y_3`$, $`y_1 + y_2`$, and $`y_1 + y_2 + y_3`$, with
  $`y_1 = P(a \sim b,\; c \sim w,\; a \nsim c)`$, $`y_2 = P(a \sim c,\; b \sim w,\; a \nsim b)`$,
  $`y_3 = P(b \sim c \sim w,\; a \nsim b)`$, and $`z_1, z_2`$ the probabilities that $`a, b, c`$ are
  separated and $`w`$ is joined to $`b`$, to $`c`$. Moreover
  $`y_1 (o + x_c) \le (z_2 + y_1)\, x_c`$, where $`x_c = P(ab \mid c)`$, and the same holds with
  $`b`$ and $`c`$ exchanged. This says that, given that $`c`$ is joined neither to $`a`$ nor to
  $`b`$, the events $`c \sim w`$ and $`a \sim b`$ are negatively correlated
  (`Network.bernProb_conn_conn_le`, §5.3).
- **The extremal shift (`exists_extremal_shift`).** Suppose that $`G_P(s) > C\, \Pi`$ at some bias. On
  the compact set of pairs of biases and shifts $`\tau`$ with $`s - \tau \ge 0`$ and
  $`G_P(s - \tau) \ge C\, \Pi`$, take the largest $`\tau`$. There $`0 < \tau < s`$,
  $`G_P(s - \tau) = C\, \Pi`$, and every other bias with $`s > \tau`$ has $`G_P(s - \tau) \le C\, \Pi`$.
- **The minimal counterexample (`Network.sq_termLaw_top_mul_le`).** Take a network that violates the
  bound with some $`C > \tfrac{9}{4}`$ and has the fewest edges between two different vertices, and
  its extremal point. If an edge had probability $`0`$ or $`1`$, it could be erased or contracted
  (§2.7); the smaller network satisfies the bound with $`\tfrac{9}{4}`$, so
  $`G_P(s - \tau) < C\, \Pi`$, a contradiction. Hence all edge probabilities lie in $`(0, 1)`$. Along an
  edge at the terminal opposite to the largest connection probability the masses are affine
  (`Network.termLaw_update`), and $`C\, \Pi - G_P(s - \tau)`$ is a cubic with a local minimum $`0`$: its
  linear coefficient vanishes and its quadratic coefficient is nonnegative
  (`StarRatio.first_second_order`). The inequality of one edge also holds at the current probability
  of the edge (`StarRatio.edge_at`).
- **The algebra (`StarRatio.false_of_slopes`, `StarRatio.false_of_edge_conditions`).** These three
  conditions contradict each other. Let the edge be at $`a`$, so that $`x_a \ge x_b, x_c`$. The
  numbers $`s - \tau`$, $`o - 2\tau`$, and $`x_l + \tau`$ are positive, have sum one, and give the
  same connection probabilities; write $`s, o, x_l`$ for them, so that $`s^2 (2 - o) = C\, \Pi`$.
  Scale the relative slopes of $`P_{ab}`$ and $`P_{ac}`$ along the edge to $`1 + d`$ and $`1 - d`$,
  and let $`u`$ be the relative slope of $`P_{bc}`$ minus that of $`2 - o`$. The conditions of first
  and second order give $`d^2 \le u`$. The inequality of one edge becomes
  $`\Delta + u K_2 \le d\, (x_b - x_c)\, K_1`$, where $`\Delta, K_1, K_2`$ are functions of the
  masses. Because $`C > \tfrac{9}{4}`$ and $`x_a`$ is the largest, $`\Delta`$ and $`K_2`$ are
  positive and $`(x_b - x_c)^2 K_1^2 < 4 \Delta K_2`$ (`StarRatio.ineq_ten`). So
  $`K_2 d^2 - (x_b - x_c) K_1 d + \Delta > 0`$ for all $`d`$, a contradiction.

### 7.6 Entropy bounds

The modules are in `ThreePoint/Entropy`, `ThreePoint/Budget`, and `ThreePoint/Layers`; each part
names its own.

Let $`a, b, c`$ be vertices of a bond network, $`q = P(a \sim b)`$, $`v`$ the covariance of
$`\{a \sim b\}`$ and $`\{a \sim c\}`$, $`\delta = P(b \sim c,\; a \nsim b)`$, and $`t`$ the
probability that $`b \sim c`$ after all edges at $`a`$ have been deleted. Logarithms are natural,
and $`\log 0 = 0`$ as in Mathlib. The section has four parts: bounds for $`v`$ by an induction on
single edges; sharper bounds by an exploration of the cluster of $`b`$; networks with a large
quotient $`v/\delta`$; and the entropy constant $`\Lambda \in [1, 2]`$, which says how large $`v`$
can be for a small $`\delta`$.

#### Induction on single edges

Modules `ThreePoint/Entropy/Potential`, `ThreePoint/Entropy/RootSet`, `ThreePoint/Entropy/Basic`,
`ThreePoint/Entropy/TwoPairs`, and `ThreePoint/Entropy/SmallLogarithm`.

**Theorem (`Network.bernCov_conn_le_entropy`).** For $`c_2 > 2`$ and
$`c_1 \ge c_2 + 1/(c_2 - 2)`$,

```math
v \le \delta \Bigl(q + c_1 \log \frac{t}{\delta} + c_2 \log (1 - q)\Bigr).
```

For $`\delta = 0`$ the bound says $`v \le 0`$.

**Theorem (`Network.bernCov_conn_le_four_mul_log`; `EntropyBound`).** For all edge probabilities in
$`[0, 1]`$,

```math
0 \le v \le 4\, \delta \log \frac{t}{\delta};
```

for $`\delta = 0`$ this says $`v = 0`$. It is the case $`c_2 = 3`$, $`c_1 = 4`$ of the previous theorem,
since $`q + 3 \log(1 - q) \le 0`$, and it gives $`v \le 4\, \delta \log(1/\delta)`$
(`Network.bernCov_conn_le_four_negMulLog`). The bound fails for hyperedges: one fair hyperedge that
contains $`a, b, c`$ has $`\delta = 0`$ and $`v = \tfrac{1}{4}`$
(`hyperedge_bernProb_eq_zero_bernCov_eq`).

*Proof.* Replace $`b`$ by a root set $`U \not\ni a`$ and put $`u = P(a \nsim U)`$,
$`\delta = P(a \nsim U,\; c \sim U)`$, $`t`$ the probability of $`c \sim U`$ after the edges at $`a`$ have
been deleted, $`y = P(c \sim U \cup \{a\})`$, and $`\sigma = P(a \sim U,\; c \sim U)`$. The *entropy
potential* is

```math
\Xi = \delta \Bigl(c_1 \log \frac{t}{\delta} + c_2 \log u\Bigr) - \bigl(\sigma - (1 - u)\, y\bigr)
```

(`entropyPotential`, `Network.rootSetPotential`). For $`U = \{b\}`$,
$`v = q\, \delta + \bigl(\sigma - (1 - u) y\bigr)`$ (`Network.bernCov_conn_eq`), so $`\Xi \ge 0`$ is the
theorem. $`\Xi \ge 0`$ for every root set $`U \not\ni a`$ (`Network.rootSetPotential_nonneg`), by
induction on the edges at $`U`$ (`Network.induction_rootSet`, §2.7):

- *An edge between $`U`$ and a vertex $`w \ne a`$.* The five numbers are affine in its probability.
  Their values without the edge (index $`0`$) and with $`w`$ added to $`U`$ (index $`1`$) satisfy the local
  inequality $`u_0^2 (y_1 - y_0) \le u_0 \delta_1 - u_1 \delta_0`$
  (`Network.entropy_local_inequality`), which rests on the repulsion of the separated clusters of
  $`a`$ and $`U`$ (§5.2) and on the fresh exterior of the cluster of $`w`$ (§2.3). Then $`\Xi`$ is concave
  in the probability of the edge (`concaveOn_entropyPotential`): with $`T = t'/t`$, $`A = -u'/u`$, and
  $`D = \delta'/\delta + A`$, its second derivative is at most $`-\delta\, Q`$ for the form
  $`Q = c_1 (T - D + A)^2 + c_2 A (2D - A) - 2AD`$, which is nonnegative for $`A, T \ge 0`$
  (`entropyForm_nonneg`).
- *An edge between $`U`$ and* $`a`$, of probability $`r`$, multiplies $`u`$, $`\delta`$, and $`\sigma - y`$ by
  $`1 - r`$ and keeps $`t`$ and $`y`$, so $`\Xi \ge (1 - r)\, \Xi_0`$ because $`c_1 \ge c_2`$
  (`entropyPotential_scale`).
- *If* $`c \in U`$, then $`\Xi = (c_1 - c_2)\, u \log(1/u) \ge 0`$ (`entropyPotential_self_nonneg`). If
  $`c \notin U`$ and no edge meets $`U`$, then $`\Xi = 0`$. $`\square`$

**Theorem (`rootCov_nonneg`, `rootCov_le_four_negMulLog`; `EntropyBound`).** For every law
in `bondClosure (Fin 3)` and every root $`i`$, with $`\delta = \mu(\mathrm{alone}\ i)`$,

```math
0 \le v \le 4\, \delta \log \frac{1}{\delta}.
```

The lower bound is Harris' inequality.

**Theorem (`Network.bernCov_conn_conn_le_entropy`).** For vertices $`a, b, c, d`$ of a bond network,
not necessarily distinct, let $`\eta_{xy}`$ be the probability that $`x \sim y`$, $`x \nsim x'`$, and
$`x \nsim y'`$, for $`x \in \{a, b\}`$ and $`y \in \{c, d\}`$ with the complementary vertices $`x'`$ and
$`y'`$. Then

```math
\mathop{\mathrm{Cov}}(\mathbf{1}_{a \sim b}, \mathbf{1}_{c \sim d}) \le \frac{65}{64} \sum_{x, y} \eta_{xy} \log \frac{1}{\eta_{xy}}.
```

*Proof.* The entropy bound has a form that is symmetric in the two far vertices: for the covariance
$`\Gamma`$ of $`\{z \sim x\}`$ and $`\{z \sim y\}`$ and $`\eta = P(x \sim y,\; z \nsim x)`$,
$`\Gamma \le 4 \eta \log(1/\eta) - \bigl(P(z \sim x) + P(z \sim y)\bigr) \eta`$
(`Network.bernCov_conn_le_sym`). For each cross pair $`(x, y)`$ add a new root $`z`$ joined to
$`x'`$ and $`y'`$ by two sure edges (`Network.rootStar`, `Network.rootStar_conn_some`,
`Network.rootStar_conn_none`), and apply this bound to the extension. An exact identity between
events compares $`\Gamma`$ with the covariance $`v`$ in $`G`$ and gives one inequality for each pair
(`Network.bernCov_le_pair`). In the average of the four inequalities the linear terms cancel, and
$`v \le H + (\eta_{ac} \eta_{bd} + \eta_{ad} \eta_{bc})/2`$, where $`H`$ is the sum on the right. A
scalar inequality turns this into the constant $`\tfrac{65}{64}`$. $`\square`$

**Theorem (`Network.bernCov_conn_le_eight_mul_log`, `Network.bernCov_conn_le_eight_mul_log_mul`).**
Let $`x = P(a \sim c,\; a \nsim b)`$. Then

```math
v \le 8\, \delta \log \frac{8\, (x + \delta)}{\delta}, \qquad v \le 8\, \delta \log \frac{24\, (1 - q)\, P(b \sim c)}{\delta}.
```

By Harris' inequality $`\delta \le (1 - q)\, P(b \sim c)`$, with equality if $`a \sim b`$ and
$`b \sim c`$ are independent. So the second logarithm measures how much smaller than this the defect
is.

*Proof idea.* If the defect is not small, no logarithm is needed, by the reverse Harris inequality
(§7.2). For a small defect the first bound follows from a lower bound for the probability that $`c`$
is isolated, `smallLogBound` (module `ThreePoint/Entropy/SmallLogarithmStep`), which is proved by
induction on the edges at $`c`$ (`Network.smallLogBound_le_isolationProb`). Along an edge the bound
passes from the ends to all points between, because its second derivative is positive where it would
fail most (`smallLogBound_step`). $`\square`$

#### Exploration of one cluster

Modules `ThreePoint/Budget/Exploration`, `ThreePoint/Budget/PivotalPrice`,
`ThreePoint/Budget/HiddenParts`, `ThreePoint/Budget/DepthFirst`, `ThreePoint/Budget/Protected`,
`ThreePoint/Budget/Step`, `ThreePoint/Budget/Bound`, `ThreePoint/Budget/Exponential`, and
`ThreePoint/Budget/EntropyTwo`.

Explore the cluster of $`b`$ edge by edge, by any rule that may depend on what has been read,
without reading an edge at $`a`$ (`Network.Exploration`). The *risk* $`\alpha_g`$ of an edge $`g`$
at the moment when it is read is the conditional probability, in the network without $`g`$, that
$`g`$ leads to $`a`$, given that the vertices found so far do not (`Network.edgeRisk`,
`Network.Exploration.risk`).

**Theorem (`Network.bernCov_conn_le_exploration`).** For every such exploration

```math
v \le E\Bigl[q + \sum_g (1 - p_g)\, \alpha_g;\; b \sim c \nsim a\Bigr],
```

where $`g`$ runs over the open edges whose closing separates $`b`$ from $`c`$
(`Network.pivotalEdges`).

*Proof.* Let $`U`$ be the set of the vertices found so far, and follow the covariance of
$`\{a \sim U\}`$ and $`\{c \sim U \cup \{a\}\}`$ (`Network.rootSetCov`). One reading changes its
mean by $`p_e (1 - p_e)`$ times the product of two effects of the edge $`e`$, and by the fresh
exterior (`Network.fresh_le_defect`) this is at most $`(1 - p_e)\, \alpha_e`$ times the probability
that $`e`$ becomes one of the edges $`g`$. At the end the covariance is zero
(`Network.rootSetCov_le_charge`). $`\square`$

With $`\alpha_g \le 1`$ the exploration disappears from the bound
(`Network.bernCov_conn_le_pivotal`).

**Corollary (`Network.bernCov_conn_le_of_card_hidden_le`).** Delete $`a, b, c`$ and open all other
edges. If no component of the rest has more than $`m`$ vertices, then $`v \le (m + 2)\, \delta`$.

Indeed on $`\{b \sim c \nsim a\}`$ a path from $`b`$ to $`c`$ stays in one of these components. So
it has at most $`m + 1`$ edges, and it contains all edges $`g`$. The constant $`m + 2`$ is best
possible (`Network.exists_lt_rootCov_termLaw_fan`, below).

**Theorem (`Network.bernCov_conn_le_two_mul_log`, `rootCov_le_two_mul_log`,
`rootCov_le_two_negMulLog_add`).** In a bond network, and for every law in `bondClosure (Fin 3)`
with the root $`i`$, $`v`$ the root covariance, $`\delta = \mu(\mathrm{alone}\ i)`$, and
$`q = P_\mu(i \sim j)`$,

```math
v \le 2\, \delta \log \frac{e\, (q + \delta)}{\delta} \le 2\, \delta \log \frac{1}{\delta} + 2\, \delta.
```

*Proof.* Suppose first that no edge is surely open. Take a depth-first exploration from $`b`$, and
let $`L_i`$ be the *charge* of the vertex $`i`$, the sum of $`(1 - p_g)\, \alpha_g`$ over the open
edges that separate it from $`b`$. Let $`e^{-\rho_i}`$ be the probability that all edges between
$`a`$ and $`i`$ are closed, and $`u = P(a \nsim b)`$.

1. *The budget (`Network.payoff_le_budget`).* The mean of $`\sum_i \rho_i\, e^{L_i / 2}`$ over the
   cluster of $`b`$, on the event $`a \nsim b`$, is at most $`u \log \tfrac1u`$. This is an
   induction on the first edge that is read, for a more general statement with protected vertices,
   which must not be joined to the explored cluster. If the edge is open and its end $`z`$ hangs
   only on it, the vertices behind $`z`$ get its charge. A depth-first exploration reads the edges
   behind $`z`$ before all others, so there it is an exploration from $`z`$ with the older vertices
   protected (`Network.charge_depthFirst_append`). The step for the right side is
   `Network.budget_step`. It uses Jensen's inequality for
   $`x \mapsto (1 - x) \log \tfrac{1}{1 - x}`$ (module `Tools/Analysis/NegMulLogOneSub`) and the
   positive correlation `Network.apart_mul_le`.
2. *The exponential inequality (`Network.sum_contactRate_mul_exp_le`).* Let
   $`\delta_i = P(b \sim i,\; a \nsim b)`$, and let $`v_i`$ be the covariance of $`\{a \sim b\}`$
   and $`\{a \sim i\}`$. By the last theorem $`v_i / \delta_i - q`$ is at most the conditional mean
   of $`L_i`$ given $`b \sim i \nsim a`$, so by the first item and Jensen's inequality

   $$\sum_i \rho_i\thinspace \delta_i\thinspace e^{(v_i / \delta_i - q) / 2} \le u \log \frac1u.$$

3. *One more edge.* Add an edge between $`a`$ and $`c`$ that is closed with probability $`1/e`$.
   This divides $`\delta`$ by $`e`$, does not make $`v / \delta`$ smaller, and gives
   $`\rho_c \ge 1`$. In the new network the term of $`c`$ in the second item is the claim.

By continuity the bound holds for all edge probabilities and on `bondClosure (Fin 3)`. $`\square`$

#### Fans, combs, and series composition

Modules `ThreePoint/Laws/Series`, `ThreePoint/Entropy/Fan`, `ThreePoint/Entropy/FanSharp`,
`ThreePoint/Entropy/Comb`, and `ThreePoint/ClosureGap/CovarianceGadget`.

**Series composition.** Read a law on three terminals with the root $`0`$:
$`\delta = \mu(\mathrm{alone}\ 0)`$, $`v`$ = `rootCov μ 0 1 2`, $`p = P(0 \sim 1)`$, $`q = P(0 \sim 2)`$,
and $`K = v / \delta`$. `lawSeries μ ν` glues the terminal $`2`$ of $`\mu`$ to the terminal $`1`$ of $`\nu`$,
which becomes a hidden vertex, and the two roots. It is built from `lawMap`, `lawJoin`, and
`lawComap` and keeps `bondLaws (Fin 3)` (`lawSeries_mem_bondLaws`). For laws of total mass one,

```math
\delta = \delta_1 \delta_2, \qquad v = v_1 \delta_2 + v_2 \delta_1 - q_1 p_2\, \delta_1 \delta_2, \qquad p = p_1 + \delta_1 p_2, \qquad q = q_2 + \delta_2 q_1
```

(`lawSeries_alone_zero`, `rootCov_lawSeries`, `connProb_lawSeries_zero_one`,
`connProb_lawSeries_zero_two`), so $`K = K_1 + K_2 - q_1 p_2`$. For $`n + 1`$ copies in series
(`seriesPow μ n`), $`K \ge (n + 1) K_1 - n`$ (`rootCov_seriesPow_ge`).

*Paths with a root.* Let `twoEdgeLaw β τ` have an edge $`\{1, 2\}`$ of probability $`\beta`$ and an
edge $`\{0, 2\}`$ of probability $`\tau`$, and let $`\theta = \beta (1 - \tau)`$. Then $`m`$ copies
in series are a path with $`m`$ edges in which every vertex except the first is joined to the root.
They have $`\delta = \theta^m`$ and

```math
\frac v\delta = \frac{m\, \tau (1 - \beta)}{1 - \theta} + \frac{\beta \tau^2 (1 - \theta^m)}{(1 - \theta)^2}
```

(`rootCov_seriesPow_twoEdgeLaw`). The networks that are used are of this kind, up to the edges at
the two ends.

- *The covariance gadget (`covarianceGadget`).* Attach the two edges `twoEdgeLaw 1 Q` in series at
  both ends. For every $`Q < 1`$ and $`M > 0`$ some such network has
  $`P(0 \sim 1), P(0 \sim 2) \ge Q`$, $`\delta > 0`$, and $`M \delta \le v \le 1/M`$, since
  $`v/\delta`$ grows linearly with $`m`$, while $`v \to 0`$ by the entropy bound. §7.8 uses this
  gadget. With two more edges the probabilities $`P(0 \sim 1), P(0 \sim 2) < Q`$ can be prescribed
  (`exists_seq_correlated_pair`).
- *The fan (`Network.fan`)* is a path in which every vertex, also the first one, is joined to the
  root by an edge, a *spoke*. If the path has $`n`$ vertices and all edges are fair, then
  $`\delta = 2 / 4^n`$ and $`\mu(\bot)\, \mu(\top) - x_1 x_2 \ge (\tfrac n3 - 1)\, \delta`$
  (`Network.termLaw_fan_alone_zero`, `Network.le_surplus_termLaw_fan`); §7.10 uses this. If the
  $`n`$ spokes are open with probability $`1 - \varepsilon`$ and the edges of the path with
  probability $`\varepsilon`$, then for $`\varepsilon \to 0`$ the quotient $`v / \delta`$ comes
  above every number below $`n`$ (`Network.exists_lt_rootCov_termLaw_fan`). This is the constant
  $`m + 2`$ for $`m = n - 2`$ hidden vertices.
- *The comb (`combLaw`)* is the fan without its two outer spokes. For a path with $`n`$ edges of
  probability $`\beta`$ and $`n - 1`$ spokes of probability $`\tau`$ it has
  $`\delta = \beta \theta^{n - 1}`$, and $`v / \delta`$ is the number above for $`m = n - 1`$
  (`combLaw_alone_zero`, `rootCov_combLaw`). For $`n \to \infty`$ the quotient
  $`v / (\delta \log(1/\delta))`$ tends to
  $`\tau (1 - \beta) / \bigl((1 - \theta) \log(1/\theta)\bigr)`$, which is less than $`\tfrac14`$
  and tends to $`\tfrac14`$ for $`\tau = 1 - \beta \to 0`$ (`tendsto_rootCov_combLaw_div`,
  `combLimit_lt`, `tendsto_combLimit`).

#### The entropy constant

Modules `ThreePoint/Entropy/Constant`, `ThreePoint/Entropy/Additive`, and those in
`ThreePoint/Layers`.

**Theorem (`entropySlope`; `EntropyConstant`, `EntropyConstantBounds`).** Let $`\Lambda`$
(`entropySlope`) be the supremum of $`(K - 1) / \log(1/\delta)`$ over the laws of finite bond
networks with $`0 < \delta < 1`$ (`entropySlopes`). Then $`1 \le \Lambda \le 2`$
(`one_le_entropySlope`, `entropySlope_le_two`), every law of `bondClosure (Fin 3)` satisfies

```math
v \le \delta \Bigl(1 + \Lambda \log \frac{1}{\delta}\Bigr)
```

(`rootCov_le_entropySlope`), and the largest root covariance at the defect $`\delta`$,
`entropyEnvelope δ` (defined in `ThreePoint/Defs`), is $`(\Lambda + o(1))\, \delta \log(1/\delta)`$ as
$`\delta \to 0`$ (`tendsto_entropyEnvelope`).

The value of $`\Lambda`$ is open; the bound $`\Lambda > 1`$ of the catalog is not formalized. The
upper bound is the theorem with the constant two, and the lower bound is proved below. (Combs give
$`\tfrac14 \le \Lambda`$ and `rootCov_le_four_negMulLog` gives $`\Lambda \le 4`$,
`quarter_le_entropySlope` and `entropySlope_le_four`; the proposition `EntropyConstant` is stated
with these two bounds.) For the limit at a small $`\delta`$, compose in series $`n`$ copies of a law
whose slope $`(K - 1)/\log(1/\delta)`$ is close to $`\Lambda`$, and move the terminal $`1`$ to the
end of an edge whose probability adjusts the defect to $`\delta`$ without changing $`K`$
(`exists_rootCov_ge_of_mem_bondLaws`; thinning multiplies $`v`$ and $`\delta`$ by the same factor,
`rootCov_lawThin_one`).

The maximum in `entropyEnvelope δ` is attained (`exists_rootCov_eq_entropyEnvelope`), and
$`\Gamma(\delta) =`$ `entropyEnvelope δ` $`/ \delta`$ is nearly additive: by series composition
$`\Gamma(\delta_1 \delta_2) \ge \Gamma(\delta_1) + \Gamma(\delta_2) - 1`$ for
$`\delta_1, \delta_2 \in (0, 1]`$ (`entropyEnvelope_div_add_le`).

**Theorem (`div_mul_tanh_le_entropySlope`, `one_le_entropySlope`).** Let $`\alpha > 0`$,
$`0 < \eta < 1`$, and $`\eta\, e^{\alpha (1 - \eta)} < 1`$, and let $`\nu > 0`$ be the number with
$`\alpha \eta \cosh \nu = 1`$. Then

```math
\Lambda \ge \frac{1 - \eta}{\nu \tanh \nu}.
```

For $`\eta = 1 - \vartheta`$, $`\alpha = 1 + \vartheta / 2`$, and $`\vartheta \to 0`$ the right side
tends to $`1`$ (`layers_le_entropySlope`).

*Proof.* Take $`L`$ layers of $`n`$ vertices on a circle (`layerGraph`), join any two vertices in
neighboring layers by an edge of probability $`r = \alpha / (2n)`$, and join every vertex to the
root $`a`$ by an edge, its *contact* (`rootedNetwork`). Let $`b`$ lie in the layer $`0`$ and $`c`$
in the layer $`D`$, and let $`L = D^3`$, $`n = D^8`$, $`D \to \infty`$. The contacts are open with
such a probability that a vertex misses the root with probability about $`\eta`$.

- *One cluster.* Explore the cluster of a vertex $`x`$ edge by edge. Two potentials, which bound the
  probability of $`\{x \sim z \nsim a\}`$ from above and from below at every step
  (`missMean_le_potential`, `potential_le_missMean`), show that for two layers at the distance $`k`$
  this probability is about $`\tfrac{\eta}{n \tanh \nu}\, e^{-\nu k}`$ (`missMean_layerGraph_le`,
  `le_missMean_layerGraph`). For $`k = D`$ this is the defect $`\delta`$.
- *The covariance.* Let $`S`$ be the cluster of $`b`$. Then $`v`$ is the mean over
  $`\{a \notin S\}`$ of the amount by which the deletion of $`S`$ raises the probability of
  $`a \nsim c`$ (`Network.bernCov_conn_eq_deletion`). This is at least about $`r (1 - \eta)`$ times
  the mean number of edges between $`S`$ and an independent cluster of $`c`$. These edges may lie
  between any two neighboring layers from $`0`$ to $`D`$, so $`v`$ is at least about
  $`D\, \tfrac{(1 - \eta)\, \eta}{n \tanh^2 \nu}\, e^{-\nu D}`$ (`LayerParams.le_bernCov`).
- *The limit.* Since $`\log n`$ is much smaller than $`D`$, $`\log(1/\delta)`$ is about $`\nu D`$,
  and the quotient $`v / (\delta \log(1/\delta))`$ gives the claim. That the errors are negligible
  for this choice of the parameters is `LayerParams.eventually`. $`\square`$

#### The binary cascade

Modules `ThreePoint/Entropy/CascadeRecursion`, `ThreePoint/Entropy/CascadeAsymptotics`, and
`ThreePoint/Entropy/Cascade`.

**Theorem (`exists_mem_bondLaws_rootCov_gt`).** For every $`C`$ and
every $`c < 2`$ some finite bond network has

```math
v > \delta \Bigl(C + c \log \frac{(1 - p)\, r}{\delta}\Bigr),
```

where $`p = P(0 \sim 1)`$, $`r = P(1 \sim 2)`$, and $`\delta = P(1 \sim 2,\; 0 \text{ alone})`$. Since
$`t \le r`$, this refutes the Harris–entropy bound
$`v \le \delta \bigl(p + \log((1 - p)\, t / \delta)\bigr)`$.

*Proof.* The *binary cascade* (`cascadeLaw`) starts from an edge $`\{2, 0\}`$ of probability $`p_1`$ and
an edge $`\{2, 1\}`$ of probability $`p_2 < p_1`$ (`cascadeSeed`) and applies one level of the critical
tree at the root $`2`$ with $`q = \tfrac{1}{2}`$ (§7.3) $`L`$ times. Let $`o`$, $`a`$, $`b`$ be the masses of
$`\bot`$, $`\mathrm{alone}\ 1`$, $`\mathrm{alone}\ 0`$, let $`\varepsilon = o + a + b = P(0 \nsim 1)`$,
$`\alpha = a/\varepsilon`$, $`\beta = b/\varepsilon`$, and $`\gamma = 1 - P(2 \text{ isolated})`$. Then

```math
\alpha' = \frac{\alpha (1 - \alpha/4 - \beta/2)}{1 - \alpha\beta/2}, \qquad \beta' = \frac{\beta (1 - \beta/4 - \alpha/2)}{1 - \alpha\beta/2}, \qquad \gamma' = \gamma \Bigl(1 - \frac{\gamma}{4}\Bigr)
```

(`isCascade_cascadeLaw`, `IsCascade`), $`v / \delta = \Gamma - \varepsilon`$ with
$`\Gamma = (\gamma - \alpha)/\beta`$ (`rootCov_div_cascadeLaw`), and
$`(1 - p)\, r / \delta \le \gamma / \beta`$ (`cascadeLaw_log_arg`). For $`1 \le \kappa < 2`$,
$`\Gamma - \kappa \log(\gamma / \beta) \to \infty`$ (`IsCascade.tendsto_sub_log`): the partial sums of
$`\alpha`$ are at most $`4 \log(\gamma_0 / \gamma_n)`$ (`IsCascade.sum_alpha_le`), the ratio
$`\beta / \alpha`$ decays like a power of $`\gamma`$, so that $`\beta \le K \gamma^{1 + \theta}`$ and the
errors are summable (`IsCascade.exists_beta_le`, `IsCascade.sum_rpow_le`), and $`\Gamma`$ grows at
least, and $`\log(1/\beta)`$ at most, like half the partial sums of $`\alpha`$
(`IsCascade.exists_ratio_ge`, `IsCascade.exists_log_beta_le`). Together,
$`\Gamma - \kappa \log(\gamma/\beta) \ge (2 - \kappa) \log(1/\gamma) - \mathrm{const}`$. Hence
$`v/\delta - c \log((1 - p)\, r / \delta) \to \infty`$ for every $`c < 2`$ (`tendsto_cascadeLaw`).
$`\square`$

### 7.7 The region of laws on three terminals

Modules `ThreePoint/Laws/ImageLaws`, `ThreePoint/Laws/SiteLaws`, `ThreePoint/Laws/GraphCubic`,
`ThreePoint/Laws/PathLaw`, `ThreePoint/Laws/SmallNetworks`, `ThreePoint/Laws/ThreeTowns`, and, for
the floor and the roof, those in `ThreePoint/Body`.

The *cubic region* (`cubicRegion`) is the set of probability vectors $`\mu`$ on the partitions of
three terminals with

```math
x_0 x_1 + x_0 x_2 + x_1 x_2 \le o\, s, \qquad \prod_i (m + x_i) \le m^2, \quad m = \max(o, s)
```

(`mem_cubicRegion_iff_coords`). For total mass one the second inequality is
$`x_0 x_1 x_2 \le \max(o, s)\, (o s - x_0 x_1 - x_0 x_2 - x_1 x_2)`$. In readable form: a law with
nonnegative masses of total one and $`0 < \max(o, s)`$ lies in `cubicRegion` exactly when
$`I_0 I_1 I_2 \le o^2`$ if $`s \le o`$ (`mem_cubicRegion_iff_isolProb`), and exactly when
$`P_{01} P_{02} P_{12} \le s^2`$ if $`o \le s`$ (`mem_cubicRegion_iff_connProb`); the first
inequality of the region is then automatic. If $`o`$ and $`s`$ are both positive, one of these two
bounds is enough (`mem_cubicRegion_iff_isolProb_or_connProb`).

**Theorem (`finiteImageLaws_fin_three`).** The laws of increasing functions of independent bits with
values in the partitions of three terminals form `cubicRegion`. The partitions of three terminals
form the poset $`M_3`$ (`setoidFinThreeOrderIso : Setoid (Fin 3) ≃o Mk 3`), and the theorem transports
the classification `PosetLaws.M3.finiteImageLaws_three` of `PosetLaws`. So the region contains
`hyperLaws (Fin 3)` (§3.4, `hyperLaws_subset_cubicRegion`) and, since it is closed
(`isClosed_cubicRegion`), also `bondClosure (Fin 3)` (`bondClosure_subset_cubicRegion`).

**Theorem (`siteLaws_fin_three`; `SiteLawsThree`).** The laws of site percolation on three
terminals form `cubicRegion`, and so do the laws of hyperedge networks and of networks whose
hyperedges have at most three members (`hyperLaws_fin_three`, `rankLaws_fin_three_three`).

**Theorem (`finiteImageLaws_eq_siteLaws`, `closure_siteLaws_eq_iff`; `SiteLawsEqImageLawsIff`).**
For at most three terminals the finite image laws are the site laws: embed the terminals into
`Fin 3`, where both sets are `cubicRegion`, and restrict (`lawMap_mem_finiteImageLaws`, §3.4). With
§3.7 the closures of the site laws and of the finite image laws on $`T`$ agree exactly when
$`\lvert T \rvert \le 3`$.

**Three increasing events (`sahiThree_nonneg_of_mem_hyperLaws`).** For the law of a hyperedge
network on three terminals and three increasing events $`A, B, C`$ of the terminal partition,

```math
2 P(A \cap B \cap C) - P(A \cap B) P(C) - P(A \cap C) P(B) - P(B \cap C) P(A) + P(A) P(B) P(C) \ge 0.
```

This is Sahi's inequality; it is transported from `PosetLaws`. For the events that the terminal
$`i`$ is joined to another one it reads
$`I_0 I_1 + I_0 I_2 + I_1 I_2 + I_0 I_1 I_2 \le o\, (1 + I_0 + I_1 + I_2)`$
(`isolProb_add_le_of_mem_hyperLaws`).

A law on three terminals is determined by its total mass, $`o`$, and the $`I_i`$ (`eq_of_isolProb`), or
by its total mass, $`s`$, and the $`P_{jk}`$ (`eq_of_connProb`). The join multiplies $`o`$ and the $`I_i`$,
and thinning a terminal by $`q`$ multiplies $`s`$ and its two connection probabilities by $`q`$ (§3.5).
These rules compute the *triangle* `triangleLaw r`, whose edge opposite to the terminal $`i`$ is open
with probability $`r_i`$, and the *star* `starLaw t` of §3.5, a hidden vertex joined to the terminal
$`i`$ by an edge of probability $`t_i`$ (`triangleLaw_coords`, `starLaw_coords`); on three terminals the
star is the path from $`1`$ through $`0`$ to $`2`$ with the terminal $`0`$ moved to the end of a new edge
(`starLaw_eq_lawThin`). Every law of `cubicRegion` is one of the following
(`cubicRegion_subset_rankLaws`):

- for $`o > 0`$ and $`\prod_i I_i \le o^2`$, the triangle with $`r_i = x_i / I_i`$ joined with the
  hyperedge $`\{0, 1, 2\}`$ of probability $`1 - \prod_i I_i / o^2`$ (`eq_lawJoin_triangleLaw`);
- for $`o > 0`$ and $`\prod_i I_i > o^2`$, so that $`o \le s`$ by the second inequality, the star with
  $`t_i = r/(r + x_i)`$ joined with the hyperedge of probability $`s - r`$, where $`r \in [o, s]`$ solves
  $`\prod_i (r + x_i) = r^2 (o + \sum_i x_i + r)`$ by the intermediate value theorem
  (`exists_star_root`, `eq_lawJoin_starLaw`);
- for $`o = 0`$, two masses $`x_j, x_k`$ vanish by the first inequality, and the law is that of two
  edges at one terminal: a law in which $`j`$ is never alone and whose root covariance at $`j`$
  vanishes is the law of the edges $`\{j, i\}`$ and $`\{j, k\}`$ (`pathLaw`,
  `eq_pathLaw_of_alone_eq_zero`).

**Theorem (`isolProb_prod_le_or_connProb_prod_le`).** Every law of
`cubicRegion`, hence every law in `bondClosure (Fin 3)`, satisfies

```math
I_0\, I_1\, I_2 \le o^2 \qquad \text{or} \qquad P_{01}\, P_{02}\, P_{12} \le s^2.
```

This is the second inequality of the region with $`m = o`$ or $`m = s`$.

**Theorem (`bondClosure_ssubset_siteLaws`, `exists_mem_siteLaws_not_mem_bondClosure`).**
`bondClosure (Fin 3)` is a proper subset of `siteLaws (Fin 3)`. The law
with the masses $`(o, x_0, x_1, x_2, s) = \tfrac{1}{12}(6, 1, 1, 1, 3)`$ lies in `cubicRegion`
(`exists_mem_cubicRegion_masses`) but violates the isolation inequality $`o^{9/4} \le I_0 I_1 I_2`$ of
§7.1, because $`(7/12)^4 < 1/8`$ (`not_mem_bondClosure_of_masses`).

**Theorem (`mem_boundedBondLaws_zero_two`).** A law in `bondClosure (Fin 3)` that gives mass zero to
some partition is the law of two edges between the terminals, with no hidden vertex. If $`x_i = 0`$,
then $`v^2 \le 3 p q x_i`$ (§7.4) gives $`v = 0`$ at the root $`i`$. If $`o = 0`$ or $`s = 0`$, two
masses $`x_i, x_j`$ vanish by the first inequality of the region, and $`v = s I_i - x_j x_k = 0`$ at
the root $`i`$. In all cases the law is that of two edges at $`i`$ (`eq_pathLaw_of_alone_eq_zero`).

**Theorem (`mem_boundedBondLaws_three_six`).** A law in `bondClosure (Fin 3)`
with $`o^2 \le I_0 I_1 I_2`$ or $`s^2 \le P_{01} P_{02} P_{12}`$ is the law of a bond network with three
hidden vertices and six edges. Hence a law of `bondClosure (Fin 3)` that is not the law of a finite
network satisfies both opposite strict inequalities.

*Proof.* A law with a zero mass is covered by the previous theorem, so let all masses be positive.
If $`s^2 < \prod P_{jk}`$, then $`\prod_i I_i \le o^2`$ by the dichotomy above. Scale
$`s \mapsto \kappa^3 s`$ and $`P_{jk} \mapsto \kappa^2 P_{jk}`$ with $`\kappa \ge 1`$, and change $`o`$ so
that the total stays one. The strict inequality is kept, because both sides are multiplied by
$`\kappa^6`$, and as long as $`\prod_i I_i' \le o'^2`$ it keeps all masses positive
(`pos_of_sq_lt_prod`). Since $`x_0' = 0`$ at $`\kappa = P_{12}/s`$, there is a first $`\kappa`$ with
$`\prod_i I_i' = o'^2`$ (`exists_scale`). There the scaled law is a triangle, and three pendant edges
of probability $`1/\kappa`$ return to $`\mu`$ (`eq_lawThin_triangleLaw`). If $`o^2 < \prod_i I_i`$, the
same lemma with $`o`$ and $`s`$ exchanged gives a star joined with a triangle of three edges of
probability $`1 - 1/\kappa`$ (`eq_lawJoin_starLaw_triangleLaw`). If neither strict inequality holds,
one of the two is an equality, and $`\mu`$ is itself a triangle or a star. $`\square`$

These two theorems describe the easy part of `bondClosure (Fin 3)`. The remaining laws, with
$`o^2 > \prod_i I_i`$ and $`s^2 > \prod P_{jk}`$, lie above a surface that is known and below one
that is not.

#### Floor and roof

A law of total mass one is determined by the point $`P = (P_0, P_1, P_2)`$, where $`P_i`$ is the
probability that the two terminals other than $`i`$ are joined (`pairProb`), and by its height
$`s = \mu(\top)`$; it is written `lawOver P s` (module `ThreePoint/Body/Coordinates`). Let $`D`$ be
the set of all $`P \in [0, 1]^3`$ with $`P_j P_k \le P_i`$ for all three choices of $`i`$
(`bodyBase`), and $`D^\circ`$ the set of all $`P \in (0, 1)^3`$ for which these inequalities are
strict (`openBodyBase`). For $`P \in D^\circ`$ let $`s_\star(P) = \sqrt{P_0 P_1 P_2}`$
(`starHeight`). The star with the edge probabilities $`s_\star(P) / P_i`$ has the connection
probabilities $`P`$ and the height $`s_\star(P)`$ (`starLaw_starArm`). Exactly one law over $`P`$ is
that of a triangle with edge probabilities in $`(0, 1)`$ (`exists_triangleLaw_eq_lawOver_iff`); let
$`s_\triangle(P)`$ be its height (`triangleHeight`).

**Theorem (`floor_and_roof`).** There are continuous functions $`s_- \le s_+`$ on $`D`$ such that
`bondClosure (Fin 3)` consists of the laws over the points $`P \in D`$ with the heights
$`s_-(P) \le s \le s_+(P)`$.

- For $`P \in D \setminus D^\circ`$ both are $`s_\star(P)`$.
- For $`P \in D^\circ`$ the *floor* is $`s_-(P) = \min(s_\star(P), s_\triangle(P))`$, and the *roof*
  satisfies $`\max(s_\star(P), s_\triangle(P)) < s_+(P) < \min_i P_i`$.
- For $`P \in D^\circ`$ every law with a height $`s_-(P) \le s < s_+(P)`$ is the law of a finite
  network.

The two functions are `bodyFloor` and `bodyRoof`. No formula for the roof is known.

*Proof.* Two operations keep the laws of bond networks and their limits (module
`ThreePoint/Body/Moves`). A pendant edge at the terminal $`i`$ multiplies the star coordinate
$`t_i = s_\star(P) / P_i`$ by its probability and does not change the quotient $`s / s_\star(P)`$.
Two new edges at one terminal, with suitable small probabilities, raise all three star coordinates
(`exists_hasDerivAt_starArm_pos`, from Harris' inequality). So one can add edges and return to the
same $`P`$ by pendant edges.

- *Over one point the heights form an interval that contains $`s_\star(P)`$.* By compactness every
  height between that of a given law over $`P`$ and that of the star occurs, and it occurs for a
  finite network if the given law is that of a finite network (`segment_starLaw_subset_bondClosure`,
  `segment_starLaw_subset_bondLaws`; module `ThreePoint/Body/Fibre`).
- *Continuity, and finite networks below the roof.* A law near a given one can be moved over every
  point near its base point, and it stays near the given law
  (`exists_eventually_hangAll_lawJoin_mem`).
- *The floor* is the theorem on `cubicRegion` (`isolProb_prod_le_or_connProb_prod_le`) in these
  coordinates.
- *The roof* lies above the star, because the center of the star can be replaced by a triangle of
  edges of probability $`1 - \varepsilon`$, and above the triangle, because a star with arms of
  probability $`\varepsilon`$ can be added; in both cases the law is brought back over $`P`$.
  $`\square`$

**Hyperedges (`hyperLaws_eq_setOf_floor`).** The laws of networks with hyperedges lie over the same
set $`D`$ and have the same floor, and their heights go up to $`\min_i P_i`$. So over every point of
$`D^\circ`$ there are laws of hyperedge networks above the roof of the bond networks
(`exists_lawOver_mem_hyperLaws_notMem_bondClosure`).

**Laws that no finite network has.** For every $`\zeta \in (0, 1)`$ some law of
`bondClosure (Fin 3)` with $`\mu(\top) = \zeta`$ is not the law of a finite network
(`exists_mem_bondClosure_notMem_bondLaws_top_eq`), and all such laws lie on the roof over
$`D^\circ`$ (`eq_bodyRoof_of_notMem_bondLaws`). The first statement uses §7.8.

**The two ends of the roof** (module `ThreePoint/Body/Ends`). Let $`C_3`$ be the star-ratio constant
of §7.5 and $`\kappa`$ the best isolation exponent for three terminals (§7.1). Then $`C_3`$ is the
supremum of $`s_+ / s_\star`$ over $`D^\circ`$ (`isLUB_roofRatio`), and
$`s_+(p, p, p) / p^{3/2} \to C_3`$ as $`p \to 0`$ (`tendsto_bodyRoof_const_div`). If $`\omega(p)`$
is the mass at $`\bot`$ of the law on the roof over $`(p, p, p)`$, then
$`0 < \omega(p) \le (1 - p)^{3/\kappa}`$ and $`\log \omega(p) / \log(1 - p) \to 3/\kappa`$ as
$`p \to 1`$ (`roofBot_pos`, `roofBot_le_rpow`, `tendsto_log_roofBot_div_log`).

### 7.8 The closure gap

Modules `ThreePoint/ClosureGap/EdgePair`, `Law/MinimalRealization`,
`ThreePoint/ClosureGap/MinimalNetwork`, `ThreePoint/ClosureGap/CovarianceGadget`,
`ThreePoint/ClosureGap/ExtremeMasses`, and `ThreePoint/ClosureGap/Main`. The level-set argument is
in the modules `BernoulliCube/LevelSet/Basic` and `BernoulliCube/LevelSet/Main` of
`BernoulliCube`.

**Theorem (`exists_mem_bondLaws_bot_lt_top_lt`).** If a finite bond network gives positive
probabilities to $`a \mid b \mid c`$ and to $`abc`$, then another finite bond network gives larger
probabilities to both.

**Theorem (`isClosed_bondLaws_iff`; `BondLawsClosedIff`).** The laws of finite bond networks form a
closed set exactly for at most two terminals.

*Replacing two edges.* Let $`e = \{v, x\}`$ and $`e' = \{v, y\}`$ be two edges of a network, and let
$`\rho`$ be the law of the partition of all its vertices with $`e`$ and $`e'`$ closed. The linear map
`lawGlue ρ ι t μ = lawComap t (lawJoin ρ (lawMap ι μ))` glues a law $`\mu`$ on three terminals at the
vertices $`\iota = (v, x, y)`$ into $`\rho`$ and reads off the terminals $`t`$; it keeps the laws of bond
networks (`lawGlue_mem_bondLaws`). For `edgePairLaw α β`, the law of two independent edges
$`\{0, 1\}`$ and $`\{0, 2\}`$ of probabilities $`\alpha`$ and $`\beta`$, it gives the law of the network
with these probabilities of $`e`$ and $`e'`$ (`Network.termLaw_update_update_eq_lawGlue`). Every law
$`\gamma`$ on three terminals of total mass one is

```math
\gamma = \mathrm{edgePairLaw}(\alpha, \beta) + \kappa\, U + \eta\, Y,
```

where $`\alpha, \beta`$ are the probabilities that $`0`$ is joined to $`1`$ and to $`2`$, $`\kappa`$ is the
root covariance, $`\eta = \gamma(\mathrm{alone}\ 0)`$, and $`U`$, $`Y`$ are fixed vectors (`edgePairCov`,
`edgePairDefect`; `eq_edgePairLaw_add_smul`). So the law of the network depends on the replacing
network only through these four numbers, linearly in $`\kappa`$ and $`\eta`$.

*The level-set argument* is a theorem on the cube (`BernoulliCube.LevelSetData.bernExp_eq`; the
guide of `BernoulliCube` has the proof in section 7). Let $`Z`$ increase and $`W`$ decrease,
and let $`p`$ be an interior bias such that no bias improves both $`E[Z]`$ and $`E[W]`$. Suppose
that every coordinate influences $`Z`$ or $`W`$, and that each of $`Z`$ and $`W`$ is influenced by
some coordinate. Then the influences $`x_e`$ of $`e`$ on $`Z`$ and $`y_e`$ on $`W`$ at $`p`$ satisfy
$`x_e > 0`$ and $`y_e = -r\, x_e`$ for all $`e`$ with one $`r > 0`$
(`BernoulliCube.exists_levelSetData`). Put $`V = r Z + W`$, and let $`c_{\{e, f\}}`$ be the
coefficient of $`\Delta_e \Delta_f`$ in $`E[V]`$ at the bias $`p + \Delta`$. If
$`c_{\{e, f\}} \le 0`$ for the edges $`\{e, f\}`$ of a connected graph on the coordinates, then
$`E[V]`$ is constant. For the proof one moves along the level set of $`E[Z]`$ through $`p`$, on
which $`E[V]`$ is largest at $`p`$. This gives the signs of the coefficients of $`E[V]`$, and all of
them vanish, first those of order two and then the others.

*No finite network is optimal.* Suppose that no law of a finite bond network improves both masses of
$`\mu`$. Take a realization of $`\mu`$ with the fewest edges (`exists_minimal_realization`). Its
edge probabilities are interior (`fullSupport_of_minimal`: an edge of probability $`0`$ is deleted,
and one of probability $`1`$ is contracted, as its ends are not two terminals). Every edge
influences $`\{\top\}`$ or $`\{\bot\}`$ (`influence_sub_pos_of_minimal`). Otherwise it would never
change the partition of the terminals, because a strict refinement of partitions of three terminals
starts at $`\bot`$ or ends at $`\top`$ (`eq_bot_or_eq_top_of_lt`), and it could be deleted. Each of
the two events is influenced by some edge (`Network.exists_influence_top_pos`,
`Network.exists_influence_bot_ne_zero`). So the level-set argument applies with
$`Z = \mathbf{1}_\top`$ and $`W = \mathbf{1}_\bot`$. By its hypothesis $`x_e > 0`$ every edge is
pivotal for $`\top`$; hence the line graph is connected (`Network.reflTransGen_of_pivotal`).

Let $`c`$ be the coefficient of two edges $`e, e'`$ at a common vertex, and suppose that $`c > 0`$.
Replace the two edges by the covariance gadget, thinned so that $`e'`$ keeps its probability and $`e`$
nearly keeps it. The defect of the gadget is negligible against its covariance $`\kappa`$, so $`E[V]`$
grows by about $`\kappa c`$, and the small change of the probability of $`e`$ divides this gain between
the two masses (`exists_gadget`), against the assumption. So $`c \le 0`$
(`bernExp_add_single_add_single_le_of_members`), and $`E[r\, \mathbf{1}_\top + \mathbf{1}_\bot]`$ is
constant. But it is $`1`$ with all edges closed and $`0`$ in a configuration with two blocks, which
exists because opening one edge merges at most two blocks
(`Network.exists_termPartition_ne_bot_ne_top`).

*The closure gap* (`ThreePoint/ClosureGap/Main`). For at most two terminals every partition is $`\bot`$ or
$`\top`$ (`Setoid.eq_bot_or_eq_top_of_card_le_two`), and every point of `bondClosure T` is the law of
one edge that joins all terminals (`bondClosure_subset_bondLaws_of_card_le_two`). For three
terminals, if `bondLaws (Fin 3)` were closed it would be compact (§3.2), and
$`\min(\mu(\bot), \mu(\top))`$, which is positive for two fair edges
(`exists_mem_bondLaws_bot_pos_top_pos`), would attain its maximum at the law of a network, against
the first theorem (`not_isClosed_bondLaws_fin_three`). Closedness passes to fewer terminals along an
injection, by `lawMap` and `lawComap` (`isClosed_bondLaws_of_injective`).

### 7.9 The headline statements on three terminals

Modules `ThreePoint/Defs`, `ThreePoint/Statements`, and `ThreePoint/Main`. As in §5.5, each
proposition is defined in `ThreePoint/Statements` and proved in `ThreePoint/Main` under the same
name with a lower-case first letter; `StarRatio` is proved by `starRatio` in
`ThreePoint/StarRatio/Basic`.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `IsolationGoldenRatio` | $`\mu(\bot)^{\varphi^2} \le \prod_i I_i`$ for any number of terminals | `isolProb_goldenRatio` | §7.1 |
| `WeightedIsolation` | $`\mu(\bot)^{\beta + \gamma} \le I_i^\alpha I_j^\beta I_k^\gamma`$ | `isolProb_weighted` | §7.1 |
| `ReverseHarrisConstants` | $`P(Y) P(U) \le \tfrac{3}{2} P(Y \cap U)`$ for two far terminals, the constant $`4`$ for any number, and no constant below $`2 - 1/m`$ for $`m`$ far terminals | `Network.reverseHarris`, `Network.reverseHarrisMany`, `exists_mem_bondLaws_reverseHarris_gt` | §7.2, §7.3 |
| `RootCovariance` | $`v^2 \le 3 p q \delta`$ | `Network.bernCov_sq_le_three_mul` | §7.4 |
| `StarRatio` | $`s^2 (2 - o) \le \tfrac{9}{4} P_{01} P_{02} P_{12}`$; hence $`C_3 \le \tfrac{3}{2}`$ (`starRatioConst_le_three_halves`) | `starRatio_of_mem_bondClosure` | §7.5 |
| `EntropyBound` | $`0 \le v \le 4 \delta \log(t/\delta)`$ in networks; $`0 \le v \le 4 \delta \log(1/\delta)`$ on the closed law space | `Network.bernCov_conn_le_four_mul_log`, `rootCov_nonneg`, `rootCov_le_four_negMulLog` | §7.6 |
| `EntropyConstantBounds` | a number $`\Lambda \in [1, 2]`$ with $`v \le \delta (1 + \Lambda \log(1/\delta))`$ and $`\max v / (\delta \log(1/\delta)) \to \Lambda`$ as $`\delta \to 0`$; `EntropyConstant` says the same with $`\Lambda \in [\tfrac14, 4]`$ | `entropySlope`, `one_le_entropySlope`, `entropySlope_le_two`, `rootCov_le_entropySlope`, `tendsto_entropyEnvelope` | §7.6 |
| `SiteLawsThree` | the site laws on three terminals form the cubic region | `siteLaws_fin_three` | §7.7 |
| `BondLawsClosedIff` | finite bond laws are closed exactly for at most two terminals | `isClosed_bondLaws_iff` | §7.8 |
| `HyperedgeRankStrict` | every hyperedge size from $`3`$ up to the number of terminals gives new laws, also in the closure | `closure_rankLaws_ssubset` | §3.6 |
| `SiteLawsEqImageLawsIff` | the closures of the site laws and of the finite image laws agree exactly for at most three terminals | `closure_siteLaws_eq_iff`, from `finiteImageLaws_eq_siteLaws` and `closure_siteLaws_ssubset` | §3.7, §7.7 |

Three headline theorems of this chapter have no proposition in `ThreePoint/Statements`: floor and
roof of the laws of bond percolation (`floor_and_roof`, §7.7), the bunkbed inequality for at most
two posts (`Network.bunkbedProb_le_of_card_le_two`, §7.10), and its failure for three posts
(`bunkbed_conjecture_false`, §7.10).

The following results of this chapter and of related sections are library theorems without a
headline.

- *Isolation (§7.1).* The exponents $`s_k`$ for $`k`$ terminals, with $`s_3 = \tfrac{9}{4}`$, which
  increase strictly to $`\varphi^2`$ (`isolProb_isolationExponent`, `isolationExponent_three`,
  `isolationExponent_strictMonoOn`, `tendsto_isolationExponent`), the best exponent
  (`isLeast_bestIsolationExponent`), and the failure of the golden-ratio bound for hyperedges
  (`exists_mem_hyperLaws_prod_isolProb_lt`).
- *Reverse Harris (§7.2).* The refined inequality (`Network.reverseHarris_refined`).
- *Entropy (§7.6).* The bound with the constant two (`rootCov_le_two_mul_log`), the price in pivotal
  edges (`Network.bernCov_conn_le_exploration`) with the bound $`(m + 2)\, \delta`$ for small hidden
  parts (`Network.bernCov_conn_le_of_card_hidden_le`), the bounds with $`c_2 > 2`$
  (`Network.bernCov_conn_le_entropy`) and with a smaller logarithm
  (`Network.bernCov_conn_le_eight_mul_log`), the failure of all of them for hyperedges
  (`hyperedge_bernProb_eq_zero_bernCov_eq`), the constant $`\tfrac{65}{64}`$ for two pairs
  (`Network.bernCov_conn_conn_le_entropy`), and the refutation of the Harris–entropy bound
  (`exists_mem_bondLaws_rootCov_gt`).
- *Laws on three terminals (§7.7).* The finite image laws (`finiteImageLaws_fin_three`), the
  readable form of the cubic region (`mem_cubicRegion_iff_isolProb`,
  `mem_cubicRegion_iff_connProb`), the dichotomy on the closed bond law space
  (`isolProb_prod_le_or_connProb_prod_le`), the small networks (`mem_boundedBondLaws_zero_two`,
  `mem_boundedBondLaws_three_six`), the separation from the site laws
  (`bondClosure_ssubset_siteLaws`, `exists_mem_siteLaws_not_mem_bondClosure`), and the floor of the
  laws of hyperedge networks (`hyperLaws_eq_setOf_floor`).
- *Improvable extreme masses (§7.8).* `exists_mem_bondLaws_bot_lt_top_lt`.
- *Other sections.* The rank bound (`mul_le_of_mem_closure_rankLaws`, §3.6), non-convexity
  (`not_convex_of_bondLaws_subset`, §3.7), and semialgebraicity of the site laws and decidability on
  them (`isSemialgebraicSet_siteLaws_fin_three`,
  `computablePred_forall_mem_siteLaws_fin_three_nonneg`, §10.8).

### 7.10 Bunk beds

The modules are in `Bunkbed`.

A *bunk bed* over a network $`G`$ has two floors, which are copies of $`G`$, and some *posts*: for
every vertex $`t`$ of a finite set $`T`$ the two copies of $`t`$ are joined by an edge that is
always open. The hyperedges of the floors are open independently, and a hyperedge has the same
probability as its copy (`Network.bunkbed`, `Network.bunkbedProb`). One may also regard the two
copies of a post as one vertex, which belongs to both floors; this gives the same connections
(`Network.conn_bunkbed_iff`). The *bunkbed inequality* says that a vertex $`u`$ is joined to $`v`$
on its own floor with at least the probability of being joined to $`v`$ on the other floor. P. W.
Kasteleyn conjectured it for all graphs.

**Theorem (`Network.bunkbedProb_le_of_card_le_two`).** With at most two posts the bunkbed inequality
holds for all networks with hyperedges of any size, all probabilities, and all $`u, v`$.

For bond networks this is due to P. Lohr. The proof uses Harris' inequality for the event that $`u`$
and $`v`$ reach posts, and the repulsion of separated clusters (§5.2) for the case that the two
posts are not joined on a floor.

**Theorem (`bunkbed_conjecture_false`).** There is a connected simple graph with $`7222`$ vertices
and $`14442`$ edges, three posts, and two vertices $`u, v`$ for which the bunkbed inequality fails
when every edge of the floors is open with probability $`\tfrac12`$.

This is a theorem of N. Gladkov, I. Pak, and A. Zimin, *The bunkbed conjecture is false*. The graph
is planar, but this is not formalized, since Mathlib has no planar graphs. The proof has three
steps.

1. *Hollom's chain (`Network.bunkbedProb_hollom_sub`).* L. Hollom found a network with hyperedges of
   three members for which the inequality fails. It has a row of vertices $`0, 1, \dots, 6`$ and
   three posts; the hyperedge number $`i`$ joins $`i - 1`$, $`i`$, and one post, and the posts of
   the six hyperedges are $`0, 1, 2, 0, 2, 1`$ (`hollomPost`). If the hyperedges are open with the
   probabilities $`p_i`$, then $`0`$ is joined to the vertex $`6`$ of the other floor with a larger
   probability than to the vertex $`6`$ of its own floor, and the difference is
   $`\prod_i p_i (1 - p_i)`$. For the proof compare the two copies of the hyperedge at each place.
   If they are in the same state at some place, exchange the two floors after this place. This does
   not change the probability and exchanges the two events (`chainPartition_mirror`). Of the $`64`$
   configurations that are left, $`12`$ join $`0`$ to $`6`$ on the same floor and $`13`$ on the
   other floor (`card_hollom_same_floor`, `card_hollom_other_floor`).
2. *Gadgets (`Network.bunkbedProb_lt_of_gadget`).* Replace every hyperedge by a copy of a network
   with three terminals, whose terminal $`0`$ is at the post. Let $`\mu`$ be its law and
   $`\Delta = \mu(\bot)\, \mu(\top) - x_1 x_2`$. If $`\Delta > 0`$ and $`400\, x_0 \le \Delta`$, the
   inequality still fails. The mirror cancels everything except the pairs of states in which one
   copy joins all three terminals and the other one none, with the weight $`\Delta`$, and the pairs
   in which a copy joins $`1`$ to $`2`$ without $`0`$; these are rare (`chainSum_pairWeight`,
   `le_chainSum_pairWeight`).
3. *Fans.* The fan with fair edges (§7.6) has $`\Delta \ge (\tfrac n3 - 1)\, x_0`$ if its path has
   $`n`$ vertices. So $`n = 1203`$ is enough, and the inequality fails for every graph
   `bunkbedGraph m` with $`m \ge 1201`$ hidden vertices in each fan (`bunkbedProb_lt_bunkbedGraph`).
   The theorem is the case $`m = 1202`$. $`\square`$

## 8. The Largest Clusters

This chapter bounds the variance and the tails of the masses of the largest open clusters, uniformly
in the graph, the biases, and the weights of the vertices. It gives the variance of the sum of the $`k`$
largest masses in terms of the mean of the next one, a tail bound for functions whose mergers are capped, a
second moment for crossing rates between clusters, a Poincaré inequality for mergers, and an annealed
four-point inequality for signed matrices with its optimal exponent. It applies these to random terminals
and to the time at which a giant cluster reaches a given size, and settles Aldous's Conjecture 3.2: the
conjecture is false at every level, and a corrected form holds. Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapters 23–24). The proofs use the
inequalities of Harris and of van den Berg, Kesten, and Reimer (§6.1), Menger's theorem (§6.8), the
Efron–Stein inequality, Poisson approximation of marks, and the threshold transfer for level majorants of
Bernoulli products (from `BernoulliCube`). No headline statement uses the entropy bound of §7.6.

**Setting.** $`G`$ is a network (§2.1) with independent hyperedges of biases $`p \in [0, 1]^E`$. Most theorems
assume that $`G`$ is a multigraph (`Network.IsBond`: every hyperedge has at most two members); loops and parallel
edges are allowed. The vertices carry weights $`w \ge 0`$, and a *probability weight* (`IsProbWeight w`) has
$`\sum_v w(v) = 1`$. Zero weights and atoms of any size are allowed; cluster sizes divided by $`\lvert V \rvert`$ are
the case $`w = 1 / \lvert V \rvert`$. Every bound holds for all biases, $`0`$ and $`1`$ included, and hence also for the
conditional law given the states of any set of hyperedges.

### 8.1 Masses of partitions

Modules `Giant/Defs`, `Giant/PartitionMass`, `Giant/Merger`, and `Giant/LevelForm`; sums over classes are in
`Tools/Order/ClassSum`.

Let $`r`$ be a partition of a finite set $`V`$ (§1.3) and $`w : V \to \mathbb{R}`$. Write $`K_v`$ for the class of $`v`$
and $`K_U = \bigcup_{u \in U} K_u`$.

- The *mass* of a set $`U`$ of roots is $`w(K_U)`$ (`Setoid.mass r w U`), and $`w(K_v)`$ is the mass of the class of
  $`v`$ (`Setoid.mass_singleton`). For the partition `G.conn ω` into open clusters, $`w(K_U)`$ is the weight of the cluster
  of $`U`$ (`Setoid.mass_conn`).
- $`S_k = \max_{\lvert U \rvert \le k} w(K_U)`$ is the largest total mass of $`k`$ classes (`Setoid.topMass`); the maximum
  is attained (`Setoid.exists_mass_eq_topMass`). Here $`S_0 = 0`$.
- $`L_k = S_k - S_{k-1}`$ for $`k \ge 1`$ (`Setoid.nthMass`), so $`L_1 = S_1`$ (`Setoid.nthMass_one`).

Defining $`L_k`$ by differences avoids sorting the classes. For $`w \ge 0`$ the following theorems show that $`L_k`$ is the
$`k`$-th largest mass of a class, and $`0`$ if there are fewer than $`k`$ classes.

- **Order.** $`L_{k+2} \le L_{k+1}`$ (`Setoid.nthMass_succ_le`, `Setoid.nthMass_anti`). Take sets $`U`$ of at most $`k + 2`$
  and $`U'`$ of at most $`k`$ roots that attain $`S_{k+2}`$ and $`S_k`$. If every root of $`U`$ lies in $`K_{U'}`$, then
  $`S_{k+2} \le S_k`$. Otherwise move a root $`u \in U`$ outside $`K_{U'}`$ from $`U`$ to $`U'`$. A new class adds its mass and a
  class that is present adds nothing (`Setoid.mass_insert`, `Setoid.mass_insert_of_rel`), so
  $`S_{k+2} + S_k \le w(K_{U \setminus \{u\}}) + w(K_{U' \cup \{u\}}) \le 2 S_{k+1}`$.
- **Consequences.** $`S_k = L_1 + \dots + L_k`$ (`Setoid.topMass_eq_sum_nthMass`), $`k L_{k+1} \le S_k`$
  (`Setoid.mul_nthMass_le_topMass`), $`(k + 1) L_{k+1} \le \sum_v w(v)`$ (`Setoid.succ_mul_nthMass_le_sum`), and
  $`S_{k+m} \le S_k + m L_{k+1}`$ (`Setoid.topMass_add_le`). For a probability weight $`L_{k+1} \le 1/(k+1)`$
  (`Setoid.nthMass_succ_le_inv`).
- **The $`k`$-th largest mass.** For $`s > 0`$, $`s \le L_{k+1}`$ exactly when $`k + 1`$ different classes have mass at least
  $`s`$ (`Setoid.le_nthMass_succ_iff`).
- **Mergers.** The merger of the classes of $`x`$ and $`y`$ is $`r \sqcup \mathrm{block}\{x, y\}`$; after it two points are
  equivalent when they were before or when both lie in $`K_x \cup K_y`$ (`Setoid.sup_block_pair_iff`). A merger raises $`S_k`$
  by at most $`\min\{w(K_x), w(K_y), L_{k+1}\}`$ (`Setoid.topMass_sup_block_le`). In a multigraph, opening an edge between two
  clusters merges them (`Network.IsBond.conn_update_true`), and in every network opening a hyperedge inside a cluster changes
  nothing (`Network.conn_update_true_of_conn`).
- **Sums over classes.** `Setoid.classSum r w h` is the sum $`\sum_C h(w(C))`$ over the classes. A sum over the vertices is a sum
  over the classes, $`\sum_v w(v)\, h(w(K_v)) = \sum_C w(C)\, h(w(C))`$ (`Setoid.sum_mul_mass_eq_classSum`), and a merger of
  classes of masses $`x`$ and $`y`$ changes $`\sum_C h(w(C))`$ by $`h(x + y) - h(x) - h(y)`$ (`Setoid.classSum_sup_block_pair`,
  `Setoid.classSum_sup_block`). In particular it lowers the number of classes by one (`Setoid.card_quotient_sup_block`).
- **Penalized mass.** For $`a \ge 0`$ let $`T_{k,a} = \max_U \bigl[w(K_U) - a\, (\lvert U \rvert - k)_+\bigr]`$
  (`Setoid.penalizedMass`). Then $`S_k \le T_{k,a} \le \sum_v w(v)`$, $`T_{k,a}`$ decreases in $`a`$ and grows with the
  partition, and $`T_{k,a} = S_k`$ when $`L_{k+1} \le a`$ (`Setoid.topMass_le_penalizedMass`, `Setoid.penalizedMass_le_sum`,
  `Setoid.penalizedMass_anti`, `Setoid.penalizedMass_mono`, `Setoid.penalizedMass_eq_topMass`). A merger raises it by at most
  $`\min\{w(K_x), w(K_y), a\}`$ (`Setoid.penalizedMass_sup_block_le`): unlike $`S_k`$, its mergers are capped at a level that
  does not depend on the partition.
- **Levels.** Let $`\Phi_s = k s + \sum_C (w(C) - s)_+`$ (`Setoid.levelMass`). Then $`S_k`$ is the minimum of $`\Phi_s`$ over all
  $`s \ge 0`$, attained at $`s = L_{k+1}`$, and $`T_{k,a}`$ is the minimum over $`0 \le s \le a`$
  (`Setoid.isLeast_levelMass_topMass`, `Setoid.levelMass_nthMass`, `Setoid.isLeast_levelMass_penalizedMass`).

`Giant/Defs` also defines the marks (§8.2), the capped mergers (§8.3), the cycle rank (§8.4), the crossing rates (§8.5),
the exponential clocks (§8.6), and the hypotheses of Aldous's conjecture (§8.7).

### 8.2 Marks

Modules `Giant/MarkedClusters` and `Giant/PoissonMarks`.

A *mark* is a vertex chosen by a family $`v_1, \dots, v_k`$, repetitions allowed. The marks determine the open clusters that
they hit. Two counts control their variance.

**Theorem (`Network.IsBond.bernCov_card_range_mk_le`).** Let $`G`$ be a multigraph with independent edges of biases $`p`$, and
let $`N`$ be the number of distinct open clusters that contain at least one of the marks $`v_1, \dots, v_k`$. Then

```math
\mathop{\mathrm{Var}} N \le 2k.
```

The proof uses disjoint walks in a simple graph. It does not require the underlying network to be a tree. For $`k = 0`$ the
count is $`0`$.

**Theorem (`Network.IsBond.bernCov_classSum_one_sub_exp_le`).** Let $`G`$ be a multigraph, $`p`$ the biases, $`w`$ a probability
weight, and $`h \ge 0`$. Then

```math
\mathop{\mathrm{Var}} \sum_C \bigl(1 - e^{-h\, w(C)}\bigr) \le 2h.
```

The sum is the conditional mean, given the configuration, of the number of distinct clusters hit by a Poisson number of
independent samples from $`w`$, of mean $`h`$. The end case $`h = 0`$ is trivial. The second theorem is the marked count that
enters §8.3.

### 8.3 Functions with capped mergers

Modules `Giant/CappedMerger`, `Giant/MergerPotential`, and `Giant/CappedTail`.

A function $`F`$ of partitions of $`V`$ has *mergers capped by* $`a`$ (`HasCappedMergers G w a F`) if for every configuration
$`\omega`$, every hyperedge $`e`$, and all members $`x, y`$ of $`e`$ with $`x \nleftrightarrow y`$, opening $`e`$ changes
$`F(\text{clusters})`$ by at most $`\min\{w(K_x), w(K_y), a\}`$. The function need not be monotone. By §8.1, in a multigraph with
a probability weight $`S_k`$ has mergers capped by $`1 / (k + 1)`$ (`hasCappedMergers_topMass`), and $`T_{k,a}`$ has mergers capped
by $`a`$ (`hasCappedMergers_penalizedMass`).

**Theorem (`HasCappedMergers.bernCov_le`).** Let $`G`$ be a multigraph, $`w`$ a probability weight, $`a \ge 0`$, and let $`F`$ have
mergers capped by $`a`$. Then

```math
\mathop{\mathrm{Var}} F \le 11\, a.
```

For $`a = 0`$ the variance is $`0`$. Together with the tail bound below, this is the statement `CappedMergerConcentration` of §8.8.

*Proof.* The *merger potential* at the scale $`a`$ is

```math
R_a = -\frac{8}{11}\Bigl(\frac{5}{4}\, a \sum_C \bigl(1 - e^{-2 w(C)/a}\bigr) + \int_0^{a/2} \sum_C \bigl(1 - e^{-w(C)/s}\bigr)\, ds\Bigr)
```

(`Setoid.cappedMergerPotential`). It has an atom at the endpoint $`a/2`$ of the integral. A merger of classes of masses $`x`$ and $`y`$
raises it by at least $`\min\{x, y, a\}`$ (`Setoid.min_le_cappedMergerPotential_sub`). Hence for every $`c`$ with $`\lvert c \rvert \le 1`$
the function $`R_a + c F`$ is increasing in the edges, since it suffices to open one edge
(`HasCappedMergers.monotone_cappedMergerPotential`, `BernoulliCube.monotone_of_le_update`). Harris' inequality for $`R_a \pm F`$ gives
$`\mathop{\mathrm{Var}} F \le \mathop{\mathrm{Var}} R_a`$ (`HasCappedMergers.bernCov_le_cappedMergerPotential`).

For $`R_a`$ the marked counts of §8.2 suffice. The standard deviation of an integral is at most the integral of the standard
deviations (`BernoulliCube.bernCov_intervalIntegral_le`), which uses only the Cauchy–Schwarz inequality. By
`Network.IsBond.bernCov_classSum_one_sub_exp_le` at the intensity $`1/s`$, the integrand has standard deviation at most
$`\sqrt{2/s}`$, and $`\int_0^{a/2} \sqrt{2/s}\, ds = 2\sqrt a`$. The atom at intensity $`2/a`$ has standard deviation at most
$`2/\sqrt a`$, so it contributes at most $`\tfrac{5}{2}\sqrt a`$. Hence $`\mathop{\mathrm{sd}} R_a \le \tfrac{8}{11} \cdot \tfrac{9}{2} \sqrt a`$
and $`\mathop{\mathrm{Var}} F \le \bigl(\tfrac{36}{11}\bigr)^2 a < 11 a`$ (`bernCov_cappedMergerPotential_le`). $`\square`$

**Theorem (`HasCappedMergers.bernProb_le`).** Let $`G`$ be a multigraph, $`w`$ a probability weight, $`a \ge 0`$, and let $`F`$ have
mergers capped by $`a`$. Then for all $`u`$

```math
P\bigl(\lvert F - E F \rvert \ge u\bigr) \le 4\, \exp\Bigl(-\frac{u}{6\sqrt a}\Bigr).
```

For $`a = 0`$ the right side is $`4`$, by the convention $`u / 0 = 0`$ of Lean, and the bound is trivial. For $`u \le 0`$ it is
trivial too. If $`a > 1`$, the cap is lowered to the total weight $`1`$, which bounds every mass (`HasCappedMergers.min_sum`), and
the bound for $`a = 1`$ implies the one for $`a`$.

*Proof of the tail.* Let $`0 < a \le 1`$. One edge changes $`F`$ by at most $`a`$ (`HasCappedMergers.abs_sub_le`), and
$`\mathop{\mathrm{Var}} F \le 11 a`$ under every product law. Take $`h = \tfrac{34}{5}\sqrt a`$ and $`c = a \le \sqrt a`$. Then
$`\theta = 11 a / h^2 = \tfrac{275}{1156} < \tfrac14`$, so by the cube estimate below
$`P\bigl(\lvert F - E F \rvert \ge r (h + c)\bigr) \le 4^{-r}`$ for every $`r \in \mathbb{N}`$ (applied to the coordinates of the cube).
Since $`h + c \le \tfrac{39}{5}\sqrt a`$, the event with the larger threshold is smaller. Write $`x = \tfrac{5u}{39\sqrt a}`$. Then
$`4^{-\lfloor x \rfloor} \le 4\, e^{-x \log 4}`$ (`one_div_four_pow_floor_le`), and $`\tfrac{5 \log 4}{39} \ge \tfrac16`$, so
$`e^{-x\log 4} \le e^{-u/(6\sqrt a)}`$ (`bernProb_le_of_cap_le_one`). $`\square`$

**Theorem (`BernoulliCube.bernProb_le_pow_of_bernCov_le`).** Let one coordinate change $`f`$ by at most $`c \ge 0`$, let $`h > 0`$,
and let $`\mathop{\mathrm{Var}}\nolimits_q f \le \theta h^2`$ under every product law $`q`$. Then for every $`r \in \mathbb{N}`$

```math
P\bigl(\lvert f - E f \rvert \ge r (h + c)\bigr) \le \theta^r.
```

*Proof.* Reveal the coordinates in a fixed order and stop at the first prefix after which the conditional mean
(`BernoulliCube.condOn`) is at distance at least $`h`$ from the mean; the revealed coordinates form a stopping set. Stopping does
not raise the variance (`BernoulliCube.bernExp_condOn_stoppingSet_sub_sq_le`), so by Chebyshev's inequality the walk stops with
probability at most $`\theta`$. One more coordinate moves the conditional mean by at most $`c`$
(`BernoulliCube.abs_condOn_insert_sub_le`), so at the stop it has moved by less than $`h + c`$. Conditioning on the revealed
coordinates is the product law with the biases $`0`$ and $`1`$ on them (`BernoulliCube.condOn_eq_bernExp_piecewise`), so the bound
for $`r - 1`$ applies after the stop (`BernoulliCube.bernProb_inter_le_mul_of_stoppingSet`, which rests on
`BernoulliCube.bernExp_stoppingSet`). No martingale theory is used. $`\square`$

### 8.4 The mass of the largest clusters

Modules `Giant/TopMass`, `Giant/FirstBound`, `Giant/Expanders`, `Giant/Forest`, and `Giant/Examples`; the threshold transfer is
`BernoulliCube.ThresholdTransfer` in `BernoulliCube`.

Let $`G`$ be a multigraph and $`w`$ a probability weight.

**Theorem.** For every $`k \ge 0`$:

1. **Rank (`bernCov_topMass_le_rank`).** $`\mathop{\mathrm{Var}} S_k \le 11 / (k + 1)`$.
2. **Saturation (`bernCov_topMass_le_saturation`).** $`\mathop{\mathrm{Var}} S_k \le \bigl(\tfrac{k}{k+1}\bigr)^2 \bigl(1 - (k + 1)\, E L_{k+1}\bigr)`$.
   This holds for every network of hyperedges.
3. **Linear scale (`Network.IsBond.bernCov_topMass_le`; `TopMassVariance`).**
   $$\mathop{\mathrm{Var}} S_k \le 800\ E L_{k+1}.$$
   Moreover $`E\bigl[(E S_k - S_k)_+^2\bigr] \le 539\, E L_{k+1}`$ (`Network.IsBond.bernExp_posPart_sub_topMass_sq_le`).
4. **Unique giant (`Network.IsBond.bernCov_nthMass_one_le`).** The case $`k = 1`$: $`\mathop{\mathrm{Var}} L_1 \le 800\, E L_2`$.

So the largest cluster concentrates as soon as the second largest one is small on average. The bound of part 3 needs no
condition on $`E L_{k+1}`$. The end cases are $`k = 0`$, where $`S_0 = 0`$ and all sides vanish, and $`E L_{k+1} = 0`$, where
$`L_{k+1} = 0`$ almost surely and $`S_k`$ is constant.

*Proof of 1 and 2.* Part 1 is §8.3 for $`S_k`$, whose mergers are capped by $`1 / (k + 1)`$, with the constant $`11`$. For part 2,
$`k L_{k+1} \le S_k \le 1 - L_{k+1}`$ by §8.1. With $`z = 1 - (k + 1) L_{k+1} \in [0, 1]`$ this gives
$`\bigl\lvert S_k - \tfrac{k}{k+1} \bigr\rvert \le \tfrac{k}{k+1}\, z`$ for $`k \ge 1`$, so

```math
\mathop{\mathrm{Var}} S_k \le E\Bigl(S_k - \frac{k}{k+1}\Bigr)^2 \le \Bigl(\frac{k}{k+1}\Bigr)^2 E z
```

(`BernoulliCube.bernCov_self_le_bernExp_sub_sq`). $`\square`$

*Proof of 3.* For $`s > 0`$ let $`T_s = T_{k,s}`$. Then $`S_k \le T_s`$ in every configuration, $`T_s = S_k`$ whenever $`L_{k+1} \le s`$,
and $`T_s`$ has mergers capped by $`s`$, so $`\mathop{\mathrm{Var}} T_s \le 11 s`$ under every product law (§8.3). Thus $`S_k`$ has a
*level majorant* with constant $`11`$ in the sense of `BernoulliCube.HasLevelMajorants`, with respect to $`L_{k+1}`$
(`Network.IsBond.hasLevelMajorants_topMass`). The threshold transfer of `BernoulliCube` converts this into
$`E\bigl[(E S_k - S_k)_+^2\bigr] \le 49 \cdot 11\, E L_{k+1} = 539\, E L_{k+1}`$ and
$`\mathop{\mathrm{Var}} S_k \le \tfrac{1153}{16} \cdot 11\, E L_{k+1} \le 800\, E L_{k+1}`$. The constant $`49`$ is the one of the
transfer, and $`\tfrac{1153}{16}`$ is the one of the variance transfer. $`\square`$

**Two more bounds.** For every $`k \ge 0`$, without a condition on $`E L_{k+1}`$ (`Network.IsBond.bernCov_topMass_le_sqrt`;
`Network.IsBond.bernCov_nthMass_one_le_sqrt` for $`k = 1`$),

```math
\mathop{\mathrm{Var}} S_k \le 24 \sqrt{E L_{k+1}}.
```

The proof replaces $`S_k`$ by $`T_{k, a}`$ with a fixed cap $`a`$ of the order $`\sqrt{E L_{k+1}}`$ and pays at most $`1`$ for the
event $`L_{k+1} \ge a`$.

*Expanders.* N. Alon, I. Benjamini, and A. Stacey (Ann. Probab. 32 (2004), Theorem 2.1) proved that in expanders of bounded degree
two clusters with a positive fraction of the vertices do not occur, as the number of vertices tends to infinity. The library states
this as the proposition `ExpanderUniqueness` and does not prove it. Under this hypothesis the variance of the fraction of the vertices
in the largest cluster tends to $`0`$ uniformly in the common bias (`ExpanderUniqueness.tendsto_iSup_bernCov`). The uniform bound
`Network.IsBond.iSup_bernCov_nthMass_one_le` holds for every bond network with the constant $`800`$.

**Forests and bounded cycle rank** (modules `Network/CycleRank`, `Network/SpanningForest`, and `Giant/Forest`). The *cycle rank* of the
component of $`v`$ (`Network.cycleRank`) is the number of its edges that are not loops, plus one, minus the number of its vertices.
In a multigraph the subtraction in $`\mathbb{N}`$ loses nothing (`Network.IsBond.cycleRank_add_card_cluster`), because a cluster of $`n`$
vertices has at least $`n - 1`$ edges that are not loops (`Network.IsBond.card_cluster_le`). A forest has cycle rank $`0`$ everywhere.

**Theorem (`Network.IsBond.bernCov_topMass_le_of_cycleRank_le`).** Let every component of a multigraph have cycle rank at most $`b`$,
let $`w \ge 0`$ have the total $`W`$, and let the biases be arbitrary. Then for every $`k`$

```math
\mathop{\mathrm{Var}} S_k \le E\Bigl[L_{k+1} \Bigl(\bigl(1 + \tfrac{b}{2}\bigr) W - L_1\Bigr)\Bigr].
```

For a probability weight this is $`\mathop{\mathrm{Var}} S_k \le E\bigl[L_{k+1} \bigl(1 - L_1 + \tfrac{b}{2}\bigr)\bigr]`$
(`Network.IsBond.bernCov_topMass_le_of_cycleRank_le_of_isProbWeight`), and for a forest
$`\mathop{\mathrm{Var}} S_k \le E\bigl[L_{k+1}(1 - L_1)\bigr] \le E L_{k+1}`$ (`Network.IsBond.bernCov_topMass_le_bernExp_nthMass`).

*Proof.* By the Efron–Stein inequality with the closed coordinates (`BernoulliCube.bernCov_self_le_sum_closed`),
$`\mathop{\mathrm{Var}} S_k \le E \sum_{e \text{ closed}} p_e \Delta_e^2`$, where $`\Delta_e`$ is the increase of $`S_k`$ when $`e`$ is
opened. For an edge between clusters of masses $`x`$ and $`y`$, $`0 \le \Delta_e \le \min\{x, y, L_{k+1}\}`$
(`Network.topMass_le_topMass_update_true`, `Network.IsBond.topMass_update_true_le`), and $`\Delta_e = 0`$ for an edge inside a
cluster. So $`p_e \Delta_e^2 \le L_{k+1} \Delta_e`$ (`Network.IsBond.sum_ite_sq_le`), and the rest is a bound for one configuration
(`Network.IsBond.sum_le_of_cycleRank_le`): if $`c_e \le \min\{x, y\}`$ for every closed edge $`e`$ between clusters of masses $`x`$ and
$`y`$, and $`c_e \le 0`$ for every closed edge inside a cluster, then

```math
\sum_{e \text{ closed}} c_e \le \bigl(1 + \tfrac{b}{2}\bigr) W - L_1.
```

This uses a spanning forest of closed edges between the clusters (`Network.IsBond.exists_closed_forest`). In every component of $`G`$
choose a cluster as the root, in the component of the largest cluster this one. Every other cluster takes a closed edge that leads to
another cluster, different clusters take different edges, and at most $`b`$ other closed edges between different clusters remain in
each component (`Network.IsBond.exists_injective`, `Network.card_le_cycleRank_of_injOn`). Inside the clusters a spanning forest of
open edges does the same for the vertices. An edge that a cluster has taken costs at most the mass of this cluster, in total at most
$`W - L_1`$. Each of the other edges costs at most $`\min\{x, y\} \le (x + y)/2`$, at most half the mass of its component
(`Setoid.mass_singleton_add_le`), in total at most $`b W / 2`$ (`Network.sum_sum_not_disjoint_le`). $`\square`$

**The fair star.** Module `Giant/Examples`. The star on $`M`$ leaves has a center and the leaves $`1, \dots, M`$, and the edge $`i`$
joins the center to leaf $`i`$. Give its $`M + 1`$ vertices the weights $`1 / (M + 1)`$ and open every edge with probability
$`\tfrac{1}{2}`$. With $`Q`$ closed edges, $`S_k = 1 - (Q - k + 1)_+ / (M + 1)`$ for $`k \ge 1`$. If $`M \ge 2k - 1`$, then
$`\mathop{\mathrm{Var}} S_k \ge M / \bigl(16 (M + 1)^2\bigr)`$ (`Network.star_le_bernCov_topMass`): with $`D = (Q - k + 1)_+`$, the
Cauchy–Schwarz inequality gives $`\mathop{\mathrm{Cov}}(D, Q)^2 \le \mathop{\mathrm{Var}} D \, \mathop{\mathrm{Var}} Q`$
(`BernoulliCube.bernCov_sq_le_mul`), and $`\mathop{\mathrm{Var}} Q = M / 4`$, $`\mathop{\mathrm{Cov}}(D, Q) \ge M / 8`$
(`BernoulliCube.bernCov_card_closed`, `BernoulliCube.div_eight_le_bernCov_card_closed`).

**Theorem (`Network.exists_star_le_bernCov_topMass`; `TopMassVariance`).** For $`k \ge 1`$ and $`0 < t \le 1 / (k + 1)`$ some fair star
has $`E L_{k+1} \le t`$ and $`\mathop{\mathrm{Var}} S_k \ge t / 64`$.

*Proof.* Take $`N = M + 1 = \max\{2k, \lceil 1/t \rceil\}`$ vertices. Then $`1 \le N t \le 2`$, so $`E L_{k+1} \le 1 / N \le t`$ and
$`\mathop{\mathrm{Var}} S_k \ge (N - 1) / (16 N^2) \ge 1 / (32 N) \ge t / 64`$. $`\square`$

So the order $`E L_{k+1}`$ of part 3 is attained up to the constant: the two theorems together are the headline `TopMassVariance`. For
forests, such as the star, the order is exact by `Network.IsBond.bernCov_topMass_le_bernExp_nthMass`.

### 8.5 Tails, crossing rates, and mergers

Modules `Giant/Tightness`, `Giant/CrossingRate` (with `Giant/CrossingRate/`), `Giant/Merger/Poincare`, and `Giant/Annealed`; the
partition of a weighted graph into pieces is `Tools/Combinatorics/GraphPieces`.

In this section $`G`$ is a multigraph, the weights $`w \ge 0`$ have any total, and $`L_1`$ is the largest mass of an open cluster.

**Lemma (`SimpleGraph.exists_disjoint_pieces`).** Let $`\Phi`$ be an increasing predicate on $`\mathbb{R}`$ and $`s \ge 0`$ such that
$`a \le s`$ whenever $`\Phi(a)`$ fails. Let a finite set $`S`$ of vertices induce a connected subgraph of a simple graph, let $`w \ge 0`$,
let no $`w(v)`$, $`v \in S`$, satisfy $`\Phi`$, and let $`\Phi\bigl(w(S) - 2ks\bigr)`$ hold. Then there are $`k + 1`$ pairwise disjoint
sets $`K_i`$ of edges inside $`S`$ and $`k + 1`$ pairwise disjoint sets $`D_i \subseteq S`$ such that $`\Phi\bigl(w(D_i)\bigr)`$ holds and
$`D_i`$ lies in one component of $`K_i`$.

For $`\Phi(a) \iff s \le a`$ this splits a connected graph with weights below $`s`$ and total at least $`(2k + 1) s`$ into $`k + 1`$ pieces
of weight at least $`s`$. For $`\Phi(a) \iff M < a`$, with weights at most $`M`$ and total above $`(2k + 1) M`$, the pieces have weight above $`M`$.

*Proof.* Induction on $`\lvert S \rvert`$. A connected set of at least two vertices has a vertex $`\ell`$ whose removal leaves it connected,
with a neighbour $`x`$ in $`S`$ (`SimpleGraph.exists_adj_connected_induce_erase`). If $`\Phi\bigl(w(x) + w(\ell)\bigr)`$ fails, move the
weight of $`\ell`$ to $`x`$ and apply the induction to $`S \setminus \{\ell\}`$; the piece that contains $`x`$ receives $`\ell`$ and the edge
$`x\ell`$. Otherwise $`\{x, \ell\}`$ with the edge $`x\ell`$ is a piece. Give $`x`$ the weight $`0`$ and apply the induction with $`k - 1`$ to
$`S \setminus \{\ell\}`$, whose weight is at least $`w(S) - 2s`$; a piece found there that contains $`x`$ keeps its weight without $`x`$. $`\square`$

**Theorem (`Network.bernProb_nthMass_one_ge_le_pow`, `Network.bernProb_nthMass_one_gt_le_pow`; the first is part of `GiantTightness`).**
For $`s > 0`$, $`M \ge 0`$, and $`k \ge 0`$

```math
P\bigl(L_1 \ge (2k + 1) s\bigr) \le P(L_1 \ge s)^{k+1}, \qquad P\bigl(L_1 > (2k + 1) M\bigr) \le P(L_1 > M)^{k+1}.
```

For cluster sizes a bound of this kind, with other constants, is the universal tightness theorem of T. Hutchcroft (catalog Theorem 5.4);
here the clusters are measured by weights on the vertices.

*Proof.* Let $`\Phi`$ be one of the two predicates above. If the event $`\Phi(L_1)`$ holds with all edges closed, it is certain, and it occurs
$`k + 1`$ times disjointly with empty certificates. Otherwise every vertex weight fails $`\Phi`$. Apply the lemma to the largest open cluster,
a connected subgraph of the open graph (`Network.connected_induce_cluster`), and replace every edge by the open hyperedges that carry it
(`Network.edgeLabels`). In a multigraph disjoint sets of edges are carried by disjoint sets of hyperedges
(`Network.IsBond.disjoint_edgeLabels`). So the event $`\Phi(L_1 - 2ks)`$ is contained in the $`(k + 1)`$-fold disjoint occurrence of the
increasing event $`\Phi(L_1)`$ (`Network.mem_boxPow_of_topMass`, `Network.isUpperSet_setOf_topMass`), and §6.1 applies. $`\square`$

**Theorem (`Network.one_sub_mul_bernExp_nthMass_one_le`).** If $`M \ge 0`$ and $`P(L_1 > M) \le q`$, then $`(1 - q)\, E L_1 \le (1 + q)\, M`$.

*Proof.* For $`q \ge 1`$ the left side is not positive. For $`M > 0`$ choose $`N`$ with $`(2N + 1) M \ge \sum_v w(v)`$. Pointwise
$`L_1 \le M + 2M \sum_{k < N} \mathbf{1}\{L_1 > (2k + 1) M\}`$, so by the tail bound $`E L_1 \le M + 2M \sum_{k < N} q^{k+1}`$, and
$`(1 - q) \sum_{k < N} q^{k+1} \le q`$. For $`M = 0`$ the tail bound gives $`P(L_1 > 0) \le P(L_1 > 0)^2`$, so $`P(L_1 > 0) = 0`$ if $`q < 1`$. $`\square`$

**Theorem (`Network.bernProb_nthMass_one_lt_le`; `GiantTightness`).** For $`\delta \ge 0`$

```math
P\bigl(L_1 < \delta\, E L_1\bigr) \le \frac{2\delta}{1 + \delta}.
```

*Proof.* For $`\delta \ge 1`$ the bound is at least $`1`$. Otherwise let $`M`$ be the largest value of $`L_1`$ below $`\delta\, E L_1`$; if there is
none, the event is empty. Then $`\{L_1 > M\} = \{L_1 \ge \delta\, E L_1\}`$. With $`\pi = P(L_1 < \delta\, E L_1)`$ and $`q = 1 - \pi`$ the previous
theorem gives $`\pi\, E L_1 \le (2 - \pi) M \le (2 - \pi)\, \delta\, E L_1`$, so $`\pi (1 + \delta) \le 2\delta`$. $`\square`$

The two tail statements hold for every multigraph and every weight $`w \ge 0`$ of any total, which is the content of `GiantTightness`.

**Crossing rates (`Network.IsBond.bernExp_sum_sq_crossingRate_le`, `Network.IsBond.bernExp_sum_sq_crossingRate_le_mul_sum`).** Let the
edges be open independently with probabilities $`1 - e^{-r_e}`$, where $`r_e \ge 0`$, and let $`M = \sum_e r_e`$. For each unordered pair $`P`$
of distinct open clusters let $`R_P`$ be the sum of the rates of the edges joining them. For every $`s \ge 0`$

```math
E\sum_{P :\, R_P \ge s} R_P^2 \le 32\, M \exp\Bigl[-5\Bigl(\bigl(\tfrac{\log^+ s}{9800}\bigr)^{3/5} - 1\Bigr)_+\Bigr],
```

where $`\log^+ s = \max\{\log s, 0\}`$ and $`\log^+ 0 = 0`$. The end cases are as follows. For $`s = 0`$ the bound is $`32 M`$, so
$`E \sum_P R_P^2 \le 32 M`$ in particular. The bound is $`32 M`$ for all $`s \le e^{9800}`$, and it is nonincreasing in $`s`$. If $`M = 0`$,
every rate is $`0`$ and the left side is $`0`$. The statement needs only a finite vertex set.

*Proof idea.* The proof couples the Poisson counts of the edges with an exploration by exponential waits. One insertion formula gives the
first and mixed differences of cluster sums. At high thresholds, independently thinning the counts leaves a family of candidate edges. After
the other edges are exposed, the child network has a subtype of the edge type and a quotient of the vertex type, and a supremum over two fixed
universes applies to the child without relabelling either type.

**Merger Poincaré inequality (`Network.IsBond.bernCov_le_mergerEnergy`).** Let $`\pi`$ be the random partition of the vertices into open
clusters, let $`\pi^{AB}`$ be its merger of classes $`A`$ and $`B`$, and let $`K = 10^6`$. For any real function $`F`$ on partitions of a finite
bond network,

```math
\mathop{\mathrm{Var}} F(\pi) \le K\, E\sum_{\{A,B\}}\bigl(F(\pi^{AB}) - F(\pi)\bigr)^2.
```

Sum only over distinct pairs joined by some edge of positive opening probability. The sum over all pairs of distinct classes is also an upper
bound (`Network.IsBond.bernCov_le_allPairsMergerEnergy`). The proof first bounds an energy by a bounded increasing weight on crossing rates,
and a single-coordinate derivative compares the maximum variance gap with the gap after contraction.

**Hyperedge obstruction (`exists_hyperedge_mergerPoincare_fails`).** The bond hypothesis cannot be dropped. Take a single hyperedge on the
three vertices with probability one half, and let $`F`$ be the indicator of the partition into one class. Then $`\mathop{\mathrm{Var}} F(\pi) > 0`$,
but for every pair of classes the merger does not change $`F`$ in either possible state, so the right side is $`0`$.

*Consequence for the largest cluster.* Put $`Q=\sum_i L_i^2`$. Apply the merger inequality to
$`\sqrt Q`$, not directly to $`L_1`$. Its all-pairs merger energy plus half the squared error
$`(\sqrt Q-L_1)^2`$ is at most $`Q-L_1^2`$. The variance comparison then gives, for probability weights,

```math
\mathop{\mathrm{Var}} L_1\le(K+2) E\sum_{i\ge2} L_i^2\le(K+2)E[L_2(1-L_1)].
```

(`Network.IsBond.bernCov_nthMass_one_le_sum_sq`, `Network.IsBond.bernCov_nthMass_one_le_second_mul`). The constant is far larger than in §8.4.

**Annealed four-point inequality (`Network.IsBond.sum_mul_mul_bernCov_conn_le`, `AnnealedFourPoint`).** Let $`G`$ be a bond network with
independent biases $`p`$, and let $`m : V \times V \to \mathbb{R}`$ be an arbitrary real matrix on ordered pairs, with no symmetry, positivity or
normalization. Write $`ab`$ for the event $`a \leftrightarrow b`$, and $`ac \mid bd`$ for the event that $`a \leftrightarrow c`$ and $`b \leftrightarrow d`$
hold while $`a \nleftrightarrow b`$. Then

```math
\sum_{a,b,c,d} m(a,b)\, m(c,d)\, \mathop{\mathrm{Cov}}\bigl(\mathbf{1}_{ab}, \mathbf{1}_{cd}\bigr)
\le 10^6 \sum_{a,b,c,d} m(a,b)\, m(c,d)\, \bigl(P(ac \mid bd) + P(ad \mid bc)\bigr).
```

*Proof idea.* Apply the all-pairs merger inequality to the function $`F(\pi) = \sum_{a \sim b} m(a,b)`$ of the partition, where $`a \sim b`$ means
that $`a`$ and $`b`$ lie in one class. The energy of this function is controlled by the crossed events $`ac \mid bd`$ and $`ad \mid bc`$.

Products of two signed weight functions are a special case. With $`m(a,b) = w_L(a) w_R(b)`$ for probability weights $`w_L, w_R`$, the left side is
$`\mathop{\mathrm{Var}} H`$ for $`H = \sum_C w_L(C) w_R(C)`$, which is the probability that two independent samples from $`w_L`$ and $`w_R`$ lie
in one class. The right side is $`10^6`$ times the average crossed probability.

**Sharpness of the exponent (`exists_not_annealedFourPoint_rpow_gt_one`).** The exponent cannot exceed $`1`$. For every $`\alpha > 1`$ and every
constant $`C`$ there is a bond network on two vertices, with a single edge, and with uniform weights $`w = \tfrac12`$ on the two vertices, such that

```math
C \Bigl(\sum_{a,b,c,d} w_a w_b w_c w_d \bigl(P(ac \mid bd) + P(ad \mid bc)\bigr)\Bigr)^{\alpha}
< \sum_{a,b,c,d} w_a w_b w_c w_d \, \mathop{\mathrm{Cov}}\bigl(\mathbf{1}_{ab}, \mathbf{1}_{cd}\bigr).
```

So no bound $`\mathop{\mathrm{Var}} H \le C\, x^{\alpha}`$ with $`\alpha > 1`$ holds, even for uniform product weights on a single bond. The
exponent $`1`$ of the theorem is the largest possible.

**Obstructions.** The two statements of this subsection are each accompanied by an obstruction. The merger inequality fails for hyperedges.
The annealed four-point inequality cannot hold with any exponent above $`1`$, even for uniform weights on one bond.

### 8.6 Exponential clocks and hitting times

Modules `Giant/Clocks`, `Giant/Aldous/Curve`, and `Giant/Aldous/HittingTime`.

The hyperedge $`e`$ opens at the time $`\xi_e`$. Under `clockLaw rate` the times are independent and exponential with the rates $`\lambda_e > 0`$
(Mathlib's `expMeasure`). The configuration at the time $`t`$ is `openBy ξ t`, in which $`e`$ is open when $`\xi_e \le t`$, and $`L_k(t)`$ is the
$`k`$-th largest mass of an open cluster at the time $`t`$. For a level $`s`$ let

```math
T(s) = \inf\{t \ge 0 : L_1(t) \ge s\}
```

(`Network.hittingTime`), with $`T(s) = 0`$ if the level is never reached (`Network.hittingTime_eq_zero`).

- **One time is a Bernoulli product.** For $`t \ge 0`$ the configuration at the time $`t`$ has the biases $`p_e = 1 - e^{-\lambda_e t}`$
  (`integral_comp_openBy`, `measureReal_openBy`, `variance_comp_openBy`).
- **Unions instead of memorylessness.** The closed probabilities multiply, $`1 - p_e(t + u) = (1 - p_e(t))(1 - p_e(u))`$, so the configuration
  at the time $`t + u`$ has the law of the union of independent configurations at the times $`t`$ and $`u`$ (`BernoulliCube.bernExp_sup`,
  `integral_comp_openBy_add`). No coupling of exponential times is used.
- **The hitting time is attained.** The configuration is constant on some interval $`[t, t + \varepsilon)`$ (`exists_openBy_eq`), so the first
  time at which it enters a set of configurations is attained (`sInf_openBy_mem`). It is at most $`\sum_e \lvert \xi_e \rvert`$ and it is a
  measurable function of the clocks (`sInf_openBy_le_sum_abs`, `measurable_sInf_openBy`). If the level $`s`$ is reached at all and $`t \ge 0`$,
  then $`T(s) \le t`$ exactly when $`L_1(t) \ge s`$ (`Network.hittingTime_le_iff`). $`T(s)`$ has moments of all orders
  (`Network.memLp_hittingTime`).
- **The mean curve.** For an increasing function $`F`$ of the configuration, $`t \mapsto E F(t)`$ is nondecreasing, continuous on $`[0, \infty)`$,
  and tends to the value of $`F`$ at the full configuration (`monotone_integral_comp_openBy`, `continuousOn_integral_comp_openBy`,
  `tendsto_integral_comp_openBy`).

**Theorem (`measureReal_exists_lt_abs_sub_le_div`).** Let $`F`$ be an increasing function of the configuration with values in $`[0, 1]`$ such
that $`\mathop{\mathrm{Var}} F(t) \le f`$ for all $`t \ge 0`$. Then for $`\delta > 0`$

```math
P\Bigl(\exists\, t \ge 0 : \bigl\lvert F(t) - E F(t) \bigr\rvert > 2\delta\Bigr) \le \frac{f}{\delta^3}.
```

*Proof.* Let $`m(t) = E F(t)`$, and let $`\tau_i`$ be the first time at which $`m`$ reaches $`i \delta`$, for $`i \le \lfloor 1/\delta \rfloor`$. If $`F`$ is
within $`\delta`$ of $`m`$ at these times, it is within $`2\delta`$ at all times, by the grid lemma of §1.9 (`abs_sub_le_two_mul_of_grid`); after
the last level that $`m`$ reaches, $`F(t) \le F(\text{all open}) = \lim m`$. At the time $`\tau_0 = 0`$ nothing is random, and Chebyshev's inequality
at the other grid times, at most $`1/\delta`$ in number, gives the bound. No connectivity is assumed. $`\square`$

**Theorem (`measureReal_exists_lt_abs_nthMass_one_sub_le`).** Let the edges of a multigraph open at independent exponential times, let $`w`$ be a
probability weight, and let $`E L_2(t) \le \kappa`$ for all $`t \ge 0`$. Then for $`\delta > 0`$

```math
P\Bigl(\exists\, t \ge 0 : 2\delta < \lvert L_1(t) - E L_1(t)\rvert\Bigr) \le \frac{800\, \kappa}{\delta^3}.
```

Indeed $`\mathop{\mathrm{Var}} L_1(t) \le 800\, \kappa`$ at every time, by §8.4 (`variance_nthMass_one_le`), and $`L_1`$ is increasing with values in
$`[0, 1]`$ (`monotone_nthMass_one`, `nthMass_one_le_one`).

**Tails of the hitting time.** Let $`w`$ be a probability weight, $`s < 1`$, $`T = T(s)`$, and $`t, u, t_0 \ge 0`$. If the level $`s`$ is never reached,
then $`T = 0`$. Otherwise the event $`\{T > t\} = \{L_1(t) < s\}`$ is decreasing (`Network.lt_hittingTime_iff`). If the union of two independent
configurations lies in a decreasing event, so do both of them; by the union property $`P(T > t + u) \le P(T > t)\, P(T > u)`$
(`BernoulliCube.bernProb_sup_le`, `Network.measureReal_lt_hittingTime_add_le`). If $`m(t_0) = E L_1(t_0) \ge \tfrac{1 + s}{2}`$, Markov's
inequality for $`1 - L_1(t_0)`$ gives $`P(T > t_0) \le \tfrac{1}{2}`$ (`Network.measureReal_lt_hittingTime_le_half`), hence
$`P(T > j t_0) \le 2^{-j}`$ (`Network.measureReal_lt_hittingTime_le_pow`), and $`E[T^2] \le 6\, t_0^2`$ (`Network.integral_hittingTime_sq_le`).

**Theorem (`Network.measureReal_window_hittingTime_ge`, `Network.variance_hittingTime_le_window`).** Let $`w`$ be a probability weight,
$`s < 1`$, $`\delta > 0`$, and $`\mathop{\mathrm{Var}} L_1(t) \le f`$ for all $`t \ge 0`$. Let $`0 \le t_1 \le t_2`$, $`m(t_1) \le s - \delta`$, and
$`m(t_2) \ge s + \delta`$. Then

```math
P(t_1 < T \le t_2) \ge 1 - \frac{2 f}{\delta^2}.
```

If moreover $`t_2 \le t_0`$ and $`m(t_0) \ge \tfrac{1 + s}{2}`$, then

```math
\mathop{\mathrm{Var}} T \le (t_2 - t_1)^2 + \frac{7 f}{\delta^2}\, t_0^2.
```

For $`t_1 = 0`$ the second bound needs no condition on $`m(t_1)`$.

*Proof.* The first bound is Chebyshev's inequality at the times $`t_1`$ and $`t_2`$. For the second one compare $`T`$ with $`t_2`$. On the window
$`t_1 \le T \le t_2`$ the square $`(T - t_2)^2`$ is at most $`(t_2 - t_1)^2`$. The event $`T < t_1`$ is empty for $`t_1 = 0`$ and otherwise has
probability at most $`f / \delta^2`$, and there the square is at most $`t_2^2 \le t_0^2`$. After the time $`t_2`$ the time that is still missing is
not longer than a new waiting time, so by the tail bound above the event $`T > t_2`$ contributes at most
$`P(T > t_2)\, E[T^2] \le \tfrac{f}{\delta^2} \cdot 6\, t_0^2`$. $`\square`$

In a multigraph with $`E L_2(t) \le \kappa`$ for all $`t`$, one can take $`f = 800\,\kappa`$.

### 8.7 Aldous's Conjecture 3.2

Modules `Giant/Aldous/PathTree`, `Giant/Aldous/PathTreeBernoulli`, `Giant/Aldous/PathClocks`, `Giant/Aldous/Parameters`,
`Giant/Aldous/Counterexample`, `Giant/Aldous/Leg`, `Giant/Aldous/Spider`, `Giant/Aldous/Sequences`, and `Giant/Aldous/Subsequences`.

A *clock graph* (`ClockGraph`) is a finite connected multigraph on the vertices $`0, \dots, N - 1`$ with positive rates on its edges. Its vertices
have the weights $`1/N`$, so $`L_k(t)`$ is the fraction of the vertices in the $`k`$-th largest cluster at the time $`t`$ (`ClockGraph.fraction`). Let
$`m(t) = E L_1(t)`$ (`ClockGraph.meanFraction`) and $`T(s) = \inf\{t \ge 0 : L_1(t) \ge s\}`$ (`ClockGraph.hittingTime`).

D. Aldous, *The incipient giant component in bond percolation on general finite weighted graphs*, Electron. Commun. Probab. 21 (2016), no. 68,
considers sequences of clock graphs with the following properties (`IsAldousSequence`):

- $`N_n \to \infty`$;
- $`\lim_{t \to 0} \limsup_n m_n(t) = 0`$ and $`\lim_{t \to \infty} \liminf_n m_n(t) = 1`$;
- the giant is unique: $`\sup_{t \ge 0} L_{2,n}(t) \to 0`$ in probability.

His Conjecture 3.2 says that then $`\mathop{\mathrm{Var}} T_n(s) \to 0`$. The paper fixes $`s \in (0, 1)`$ without a quantifier; the conjecture is
false for every single $`s`$, and one sequence violates it for all $`s`$ at once.

**Theorem (`exists_aldous_counterexample`).** For every $`s \in (0, 1)`$ there is a sequence of trees with these properties, even with
$`\sup_t L_{2,n}(t) \le \eta_n \to 0`$ with certainty, such that $`\mathop{\mathrm{Var}} T_n(s) \ge \tfrac{1}{25}`$ for all large $`n`$.

**Theorem (`exists_aldous_counterexample_all_levels`; `AldousConjectureFails`).** One such sequence of trees has the following property: for every
$`s \in (0, 1)`$, $`\mathop{\mathrm{Var}} T_n(s) \ge \tfrac{1}{25}`$ for infinitely many $`n`$.

In the first theorem the sequence depends on $`s`$. In the second it does not, and there "for infinitely many $`n`$" cannot be replaced by "for all
large $`n`$", by the theorem on subsequences below. Trees of another shape, the spiders at the end of the section, give the constant $`\tfrac19`$.

*The trees.* For $`\ell \ge 2`$ let $`k = \ell (\lfloor \sqrt{\ell} \rfloor + 1)`$ (`AldousTree.specialLength`), so that
$`\ell^{3/2} < k \le 2 \ell^{3/2}`$. The path tree `pathTree ℓ k` is a hub $`0`$ with $`\ell`$ legs of $`\ell`$ vertices and one special leg of
$`k`$ vertices, $`N = \ell^2 + k + 1`$ vertices in all; the edge $`i`$ joins the vertex $`i + 1`$ to its parent, the hub at the start of a leg and the
vertex $`i`$ otherwise (`PathTree.parent`, `PathTree.leg`). For $`0 \le A \le \ell`$ the tree $`G_{\ell, A}`$ (`aldousTree ℓ A`) has the rates
$`2 \log \ell`$ on the $`A`$ *core* legs, $`\tfrac{1}{6} \log \ell`$ on the other $`\ell - A`$ *dust* legs, $`1`$ on the first edge $`e_S`$ of the
special leg, and $`\ell`$ on its other edges (`AldousTree.rate`).

*Clusters.* A vertex is joined to the hub exactly when all edges of its leg below it are open (`PathTree.conn_succ_zero_iff`). Every other cluster
lies in one leg (`PathTree.card_cluster_le`), so $`L_2 \le k/N \le 2 \ell^{-1/2}`$ in every configuration (`AldousTree.fraction_two_le`,
`AldousTree.tendsto_secondBound`). This uses two facts on partitions: if every class except the class of $`h`$ has mass at most $`m \ge 0`$, then
$`L_2 \le m`$ and $`L_1 \le \max\{w(K_h), m\}`$ (`Setoid.nthMass_two_le`, `Setoid.topMass_one_le_max`). The tree is connected and has cycle rank
$`0`$ (`PathTree.conn_true`, `PathTree.cycleRank_eq_zero`).

*The mean curve.* At a fixed time the configuration is a Bernoulli product (§8.6). If the edges of some legs are open with probability at most
$`p_0 < 1`$, on average at most $`\ell / (1 - p_0)`$ of their vertices are joined to the hub (`PathTree.sum_bernProb_conn_le`); if they are closed
with probability at most $`q`$, on average at most $`\ell^3 q`$ of their vertices are cut from it (`PathTree.sum_bernProb_not_conn_le`). The module
`Giant/Aldous/PathClocks` puts this together for path trees with any rates (`pathClocks`). Hence

```math
m(t) \le \frac{1 + \ell^{1 + 2t} + 2k}{N}, \qquad 1 - m(t) \le \frac{\ell^{3 - t/6} + k}{N}
```

(`AldousTree.meanFraction_le`, `AldousTree.one_sub_meanFraction_le`), so $`m(t) \to 0`$ for $`t < \tfrac{1}{2}`$ and $`m(t) \to 1`$ for $`t > 6`$ as
$`\ell \to \infty`$, uniformly in $`A`$ (`AldousTree.tendsto_earlyBound`, `AldousTree.tendsto_lateBound`). Every sequence $`G_{\ell_n, A_n}`$ with
$`\ell_n \to \infty`$ therefore has the properties of the conjecture (`AldousTree.isAldousSequence`).

*The gate.* The level $`s`$ is *tuned* to $`G_{\ell, A}`$ (`AldousTree.IsTuned`) if $`k < sN`$ and the gap $`g = sN - 1 - A\ell`$ lies in
$`[\tfrac{k}{4}, \tfrac{3k}{4}]`$. On the early good event at the time $`1`$ (`PathTree.goodLow`) fewer than $`k/8`$ vertices of the core legs are cut
and the special leg is open; then $`L_1(1) \ge (1 + A\ell + \tfrac{7}{8} k) / N \ge s`$, so $`T(s) \le 1`$. On the late good event at the time
$`\tfrac{3}{2}`$ (`PathTree.goodHigh`) fewer than $`k/8`$ vertices of the dust legs are joined and $`e_S`$ is closed; then $`L_1(\tfrac{3}{2}) < s`$, so
$`T(s) > \tfrac{3}{2}`$. Each event concerns one time, so no independence between times is needed. By Markov's inequality and a union bound

```math
P\bigl(T(s) \le 1\bigr) \ge 1 - e^{-1} - \frac{8\ell}{k} - k e^{-\ell}, \qquad P\bigl(T(s) > \tfrac{3}{2}\bigr) \ge e^{-3/2} - \frac{8 \ell^{5/4}}{k}
```

(`AldousTree.probLow_le_measureReal`, `AldousTree.probHigh_le_measureReal`, from `PathTree.bernProb_goodLow_ge` and
`PathTree.bernProb_goodHigh_ge`).

*The variance.* By §1.9 with $`a = 1`$ and $`b = \tfrac{3}{2}`$, these two tails give $`\mathop{\mathrm{Var}} T(s) \ge \tfrac{1}{4} q_1 q_2 / (q_1 + q_2)`$
(`AldousTree.variance_ge`), which tends to

```math
c_0 = \frac{(1 - e^{-1})\, e^{-3/2}}{4 \bigl(1 - e^{-1} + e^{-3/2}\bigr)} \approx 0.0412 > \frac{1}{25}
```

(`AldousTree.tendsto_probLow`, `AldousTree.tendsto_probHigh`, `AldousTree.one_div_twentyFive_lt`). So $`\mathop{\mathrm{Var}} T(s) \ge \tfrac{1}{25}`$ for
all large $`\ell`$ at a tuned level (`AldousTree.eventually_variance_ge`).

*Tuning.* With $`A = \min\bigl(\lfloor (sN - 1 - k/2) / \ell \rfloor, \ell\bigr)`$ (`AldousTree.tunedCount`) the gap lies in
$`[\tfrac{k}{2}, \tfrac{k}{2} + \ell)`$, and every $`s \in (0, 1)`$ is tuned for large $`\ell`$ (`AldousTree.eventually_isTuned`). This gives the first
theorem. For the second take $`\ell = 16 + \lfloor \sqrt{n} \rfloor`$ and $`A = \min(n - \lfloor \sqrt{n} \rfloor^2, \ell)`$: these pairs run through all
$`A \le \ell`$ with $`\ell \ge 32`$. $`\square`$

For large $`\ell`$ the mean curve of the tuned trees is close to $`s`$ between the times $`\tfrac{1}{2}`$ and $`6`$: the core legs are joined to the hub,
and the dust legs are not. The limit of the mean curves has a plateau at the height $`s`$, and on it the clock of $`e_S`$ decides when $`L_1`$ crosses
$`s`$. (The proof does not use this picture.) If the mean curves converge to a limit without a plateau at the height $`s`$, the conclusion of the
conjecture holds:

**Theorem (`tendsto_variance_hittingTime_of_tendsto_meanFraction`; `AldousCorrected`).** Let $`(G_n)`$ be clock graphs with $`E L_{2,n}(t) \le \kappa_n`$
for all $`t \ge 0`$ and $`\kappa_n \to 0`$, let $`m_n(t) \to m(t)`$ for every $`t \ge 0`$, and let $`m(t) \to 1`$ as $`t \to \infty`$. If $`s \in (0, 1)`$ and
$`m`$ takes the value $`s`$ at most once on $`[0, \infty)`$, then $`\mathop{\mathrm{Var}} T_n(s) \to 0`$.

**Theorem (`IsAldousSequence.exists_subseq_tendsto_variance_hittingTime`).** Every sequence with the properties of the conjecture has a subsequence
along which $`\mathop{\mathrm{Var}} T_n(s) \to 0`$ for all $`s \in (0, 1)`$ outside a countable set.

*Proof of both.* If $`\kappa_n \to 0`$, $`m_n(t_0) \ge \tfrac{1 + s}{2}`$ for large $`n`$, and for every $`\eta > 0`$ there are fixed times
$`t_1 \le t_2 \le t_1 + \eta`$ and $`\delta > 0`$ with $`m_n(t_2) \ge s + \delta`$ and either $`t_1 = 0`$ or $`m_n(t_1) \le s - \delta`$ for large $`n`$, then
$`\mathop{\mathrm{Var}} T_n(s) \to 0`$ (`tendsto_variance_hittingTime`), by §8.6 with $`f = 800\,\kappa_n`$. A nondecreasing limit that takes the value
$`s`$ at most once on a dense set of times and exceeds $`s`$ provides such windows around its crossing (§1.9, `exists_crossing_window`,
`exists_window`); this gives the corrected form. For the subsequences, a diagonal extraction in the compact product $`[-1, 1]^{\mathbb{Q}}`$ (§1.9,
`exists_strictMono_tendsto_of_bounded`) gives a subsequence along which $`m_n(q)`$ converges at every rational time $`q \ge 0`$. The exceptional levels
are the values of the limit at the rational times, a countable set; every other level is taken at no rational time. Finally
$`\sup_{t \ge 0} E L_{2,n}(t) \le \varepsilon + P\bigl(\exists t : L_{2,n}(t) \ge \varepsilon\bigr)`$ because $`L_2 \le 1`$, so the unique giant gives
$`\kappa_n \to 0`$ (`ClockGraph.integral_fraction_le_add`, `IsAldousSequence.tendsto_iSup_integral_fraction_two`). $`\square`$

**All limit curves.** Let $`\sup_t E L_{2,n}(t) \to 0`$, and let $`\lim_{t \to \infty} \liminf_n m_n(t) = 1`$; small times need no condition. Then
$`\sup_t \mathop{\mathrm{Var}} L_{1,n}(t) \to 0`$ (`tendsto_iSup_variance_fraction_one`).

- *(`exists_subseq_tendsto_meanFraction`.)* Every subsequence has a further subsequence along which the mean curves converge at every time to a
  nondecreasing function with limit $`1`$, by Helly's theorem (§1.9), and along which $`\mathop{\mathrm{Var}} T_n(s) \to 0`$ for all $`s \in (0, 1)`$ outside
  a countable set.
- *(`tendsto_variance_hittingTime_of_forall_subseq`.)* If no limit of the mean curves along a subsequence takes the value $`s`$ more than once, then
  $`\mathop{\mathrm{Var}} T_n(s) \to 0`$ along the whole sequence.

**Spiders (`spider`).** For $`n \ge 2`$ and $`0 \le \nu \le n^2`$ take a hub with $`n^2`$ short legs of $`n^2`$ vertices and one long leg of $`n^3`$
vertices. The edges of $`\nu`$ short legs have the rate $`4 \log n`$ and those of the others the rate $`\tfrac14 \log n`$. The first edge of the long leg
has the rate $`1`$, and its other edges are fast.

- In every configuration $`L_2 \le 1/n`$ (`spider_fraction_two_le`).
- As $`n \to \infty`$, $`m(t) \to 0`$ for $`t < \tfrac12`$ and $`m(t) \to 1`$ for $`t > 8`$, uniformly in $`\nu`$ (`eventually_spider_meanFraction_le`,
  `eventually_le_spider_meanFraction`).
- For every $`s \in (0, 1)`$ and all large $`n`$ some $`\nu`$ gives $`\mathop{\mathrm{Var}} T(s) \ge \tfrac19`$ (`eventually_exists_le_variance_spider`).
  Between the times $`1`$ and $`2`$ the first edge of the long leg decides whether the level $`s`$ is reached. It opens before the time $`1`$ with
  probability $`1 - e^{-1}`$ and after the time $`2`$ with probability $`e^{-2}`$.

### 8.8 The headline statements on the largest clusters

Modules `Giant/Statements` and `Giant/Main`. As in §5.5, each proposition is defined in `Statements` and proved in `Main` under the same name with a
lower-case first letter. There are eight.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `CappedMergerConcentration` | $`\mathop{\mathrm{Var}} F \le 11 a`$ and $`P(\lvert F - E F \rvert \ge u) \le 4 e^{-u / (6 \sqrt{a})}`$ for mergers capped by $`a \ge 0`$ and a probability weight | `HasCappedMergers.bernCov_le`, `HasCappedMergers.bernProb_le` | §8.3 |
| `TopMassVariance` | $`\mathop{\mathrm{Var}} S_k \le 800\, E L_{k+1}`$ for all $`k`$; and for $`k \ge 1`$ and $`0 < t \le 1/(k + 1)`$ some fair star has $`E L_{k+1} \le t`$ and $`\mathop{\mathrm{Var}} S_k \ge t / 64`$ | `Network.IsBond.bernCov_topMass_le`, `Network.exists_star_le_bernCov_topMass` | §8.4 |
| `GiantTightness` | $`P(L_1 \ge (2k + 1) s) \le P(L_1 \ge s)^{k+1}`$ and $`P(L_1 < \delta E L_1) \le 2\delta / (1 + \delta)`$ | `Network.bernProb_nthMass_one_ge_le_pow`, `Network.bernProb_nthMass_one_lt_le` | §8.5 |
| `CrossingRateSecondMoment` | $`E \sum_{R_P \ge s} R_P^2 \le 32\, M \exp\bigl[-5\bigl((\log^+ s / 9800)^{3/5} - 1\bigr)_+\bigr]`$ | `Network.IsBond.bernExp_sum_sq_crossingRate_le` | §8.5 |
| `MergerPoincare` | $`\mathop{\mathrm{Var}} F \le 10^6 E \sum_{\{A,B\}} (F(\pi^{AB}) - F(\pi))^2`$ for bonds; a single hyperedge on three vertices violates it | `Network.IsBond.bernCov_le_mergerEnergy`, `exists_hyperedge_mergerPoincare_fails` | §8.5 |
| `AnnealedFourPoint` | the signed-matrix inequality with constant $`10^6`$, linear in the crossed probabilities; for every $`\alpha > 1`$ a two-vertex bond violates it with $`x^{\alpha}`$ | `Network.IsBond.sum_mul_mul_bernCov_conn_le`, `exists_not_annealedFourPoint_rpow_gt_one` | §8.5 |
| `AldousConjectureFails` | one sequence of trees with the hypotheses of Aldous's Conjecture 3.2 has $`\mathop{\mathrm{Var}} T_n(s) \ge \tfrac{1}{25}`$ for infinitely many $`n`$, at every level $`s \in (0, 1)`$ | `exists_aldous_counterexample_all_levels` | §8.7 |
| `AldousCorrected` | $`\mathop{\mathrm{Var}} T_n(s) \to 0`$ if $`\sup_t E L_{2,n}(t) \to 0`$ and the mean curves converge to a limit that tends to $`1`$ and takes the value $`s`$ at most once | `tendsto_variance_hittingTime_of_tendsto_meanFraction` | §8.7 |

The tools and special cases are library theorems: Menger's theorem for connections to a root (`Network.mem_boxAll_conn_iff`, §6.8); the rank bound
$`11 / (k + 1)`$, the saturation bound, and the bound for bounded cycle rank (`bernCov_topMass_le_rank`, `bernCov_topMass_le_saturation`,
`Network.IsBond.bernCov_topMass_le_of_cycleRank_le_of_isProbWeight`); the bound $`24 \sqrt{E L_{k+1}}`$ (`Network.IsBond.bernCov_topMass_le_sqrt`, §8.4);
the variance of the marked counts (`Network.IsBond.bernCov_card_range_mk_le`, `Network.IsBond.bernCov_classSum_one_sub_exp_le`, §8.2); the mean and the
tail of the largest cluster in terms of a quantile (`Network.bernProb_nthMass_one_gt_le_pow`, `Network.one_sub_mul_bernExp_nthMass_one_le`, §8.5); the
concentration of the curve (`measureReal_exists_lt_abs_nthMass_one_sub_le`) and the finite form for the hitting time
(`Network.variance_hittingTime_le_window`, §8.6); the counterexample at one level (`exists_aldous_counterexample`); the spiders
(`eventually_exists_le_variance_spider`); and the subsequence form (`IsAldousSequence.exists_subseq_tendsto_variance_hittingTime`, §8.7).

## 9. Four Terminals

This chapter bounds the covariance $`v`$ of the connections $`\{a \leftrightarrow b\}`$ and
$`\{c \leftrightarrow d\}`$ in bond percolation by the probability $`\varepsilon`$ of the crossed
partitions. It proves the near-miss bound $`v \le \tfrac{1}{2} n^2 \varepsilon`$ on $`n`$ vertices,
the bounds $`v \le 2^{m-1} \varepsilon`$ and $`v \le (1 + m + \tfrac12 m^2)\, \varepsilon`$ for
$`m`$ random edges, independence when $`\varepsilon = 0`$, the description of the edges that are
pivotal for both connections, lower bounds for $`v`$ by events on which a connection has to pass
through a terminal of the other pair, the oriented deletion inequality, the saturation of one
connection, the bound by one terminal, and the transfer from a bound on influences to the four-point
inequality $`v \le C \varepsilon^\alpha`$ on the closed law space. The bound on influences that this
transfer needs is proved in §11, and with it the four-point inequality
$`v \le 1018\,\varepsilon^{1/1001}`$. The doubled ladder has
$`v \ge \varepsilon \log(1/\varepsilon) / (4 \log 2)`$, so no bound $`v \le f(\varepsilon)`$ with
$`f(\varepsilon) = o(\varepsilon \log(1/\varepsilon))`$ holds, and four hyperedges with three
members show that the four-point inequality needs edges with two ends. The last section relates
$`v`$ and $`\varepsilon`$ to the correlation of two edges in the random-cluster model. Background
and sources are in the companion monograph *Monotone Functions of Independent Bits* (Chapters 21 and 24)
and §4.2–§4.3, which also list what is not formalized. The proofs use two independent copies of the
configuration (§9.1–§9.4), the fresh exterior (§2.3), induction on edges (§2.7), the entropy bound
for three terminals (§7.6), and the cube tools of section 18 of `BernoulliCube`: decision
trees, zero covariance, pinned coordinates, and changes of the biases.

**Setting.** Module `FourPoint/Defs`. Let $`a, b, c, d`$ be vertices of a network,
$`A = \{a \leftrightarrow b\}`$, $`B = \{c \leftrightarrow d\}`$, and
$`v = \mathop{\mathrm{Cov}}(\mathbf{1}_A, \mathbf{1}_B)`$. A partition is *crossing* for $`a, b, c, d`$ if
it separates $`a`$ from $`b`$ and joins each of them to one of $`c, d`$, that is, if it induces
$`ac \mid bd`$ or $`ad \mid bc`$ on the four points (`IsCrossing π a b c d`). Crossing is symmetric
under the exchange of $`a`$ and $`b`$, of $`c`$ and $`d`$, and of the two pairs (`IsCrossing.swap_left`,
`isCrossing_swap_right`, `isCrossing_swap_pairs`), it passes to traces (`isCrossing_comap`), and a
crossing does not join $`c`$ and $`d`$ (`IsCrossing.not_rel_right`). The *crossing event* $`X`$ is the set
of configurations whose partition into open clusters is crossing, and $`\varepsilon = P(X)`$. For a
law $`\mu`$ on the partitions of `Fin 4`, with the terminals $`0, 1, 2, 3 = a, b, c, d`$, `crossProb μ`
and `fourCov μ` are $`\varepsilon`$ and $`v`$. For the law of a network they are the probability of the
crossing event and the covariance of the two connections (`crossProb_termLaw`, `fourCov_termLaw`),
and both are continuous in $`\mu`$ (`continuous_crossProb`, `continuous_fourCov`), so an inequality
between them that holds for all bond networks holds on `bondClosure (Fin 4)` (§3.2). An edge is
*random* if $`p_e \notin \{0, 1\}`$ (`randomEdges p`; for $`p \in [0, 1]^E`$ this means $`0 < p_e < 1`$,
`mem_randomEdges_iff_of_isBias`), and *fair* if $`p_e = \tfrac{1}{2}`$. $`C(x)`$ is the open cluster of
$`x`$, and $`\omega - z`$ is $`\omega`$ with every edge at $`z`$ closed (`Network.avoid`, §2.2). Unless a
statement says otherwise the network is a bond network (`Network.IsBond`), $`p \in [0, 1]^E`$, and the
terminals are any vertices, distinct or not.

### 9.1 Stages and the signed source

Modules `Network/Stage` and `FourPoint/SignedSource`.

Several proofs of this chapter run on two independent copies of the configuration. A *colouring* is
a pair $`D = (\omega_{\mathrm{r}}, \omega_{\mathrm{b}})`$ of configurations, red and blue
(`Network.Colouring`), with the weight
$`\mathrm{pw}(D) = w_p(\omega_{\mathrm{r}})\, w_p(\omega_{\mathrm{b}})`$ (`Network.pairWeight`), where
$`w_p(\omega)`$ is the weight of $`\omega`$ under the biases $`p`$. An edge that is open in both copies is
red and blue, and an exchange of the colours fixes it. Each copy has the law of one configuration,
and

```math
\sum_D \mathrm{pw}(D)\, f(\omega_{\mathrm{r}})\, g(\omega_{\mathrm{b}}) = E_p[f]\; E_p[g]
```

(`Network.sum_pairWeight_fst`, `Network.sum_pairWeight_snd`, `Network.sum_pairWeight_mul`). For
functions and events of colourings $`E`$ and $`P`$ refer to this weight, and
$`E[f; X] = E[f\, \mathbf{1}_X]`$ for an event $`X`$ of one or of two copies.

**Stages.** A list of steps $`(x_1, i_1), \dots, (x_k, i_k)`$, each a vertex and a colour, explores
the sets

```math
K_j = C_{i_j}\bigl(x_j;\ \omega - (K_1 \cup \dots \cup K_{j-1})\bigr),
```

the cluster of $`x_j`$ in the colour $`i_j`$ after the deletion of the earlier sets, with
$`K_j = \varnothing`$ if $`x_j`$ lies in an earlier set (`Network.explore`). An edge has the class
$`j \ge 1`$ if $`K_j`$ is the first explored set that it meets, and the class $`0`$ if it meets none
(`Network.edgeClass`, `Network.edgeClass_eq_succ_iff`, `Network.edgeClass_eq_zero_iff`). The stage
with a set $`J`$ of classes exchanges the two colours on the edges whose class lies in $`J`$
(`Network.stage`).

**Theorem (`Network.stage_flipSteps_stage`, `Network.stage_bijective`,
`Network.pairWeight_stage`).** The stage with the same classes and the colour of the $`j`$-th step
flipped for $`j \in J`$ (`Network.flipSteps`) undoes the stage. So every stage is a bijection of the
colourings that preserves the weight, and sums against the weight are invariant under it
(`Network.sum_pairWeight_comp_stage`).

*Proof.* An $`i`$-cluster has no open $`i`$-edge leaving it, so after the exchange of the colours on the
edges that meet it, it is the cluster of the other colour. Formally: whether $`C(x; \omega - U) = K`$
is decided by the edges that meet $`K`$ and not $`U`$, and these have the class of the step that
explored $`K`$. By induction on the steps (`Network.explore_mapIdx_flip`), the image explores the same
sets under the flipped steps (`Network.explore_flipSteps_stage`), so it has the same classes
(`Network.edgeClass_flipSteps_stage`), and the second exchange undoes the first. The weight is a
product over the edges of $`w_p(\omega_{\mathrm{r}}(e))\, w_p(\omega_{\mathrm{b}}(e))`$, which is
symmetric in the exchange. $`\square`$

Stages need no bond network. The exchange of all colours is `Prod.swap`
(`Network.sum_pairWeight_comp_swap`). With the classes $`\{0\}`$ no step is flipped: the explored sets
stay (`Network.explore_stage_singleton_zero`), and off them the red configuration of the image is
the blue one (`Network.avoid_stage_singleton_zero_fst`).

**The signed source.** Let $`K`$ and $`L`$ be the blue clusters of $`a`$ and $`b`$, and let $`b_W`$ be the
indicator that $`c, d \notin W`$ and that $`c`$ and $`d`$ are joined in red after the deletion of $`W`$
(`Network.redJoinedOff`). The *signed source* is $`s = 0`$ if $`a`$ and $`b`$ are joined in blue, and
otherwise

```math
s = b_\varnothing - b_K - b_L + b_{K \cup L}
```

(`Network.signedSource`).

**Theorem (`Network.bernCov_eq_sum_signedSource`).** For every real vector $`p`$ and all vertices
$`a, b, c, d`$ of a network, $`v = \sum_D \mathrm{pw}(D)\, s(D)`$.

*Proof.* Let $`N`$ be the event that $`a`$ and $`b`$ are not joined in blue. Independence of the copies
gives $`E[\mathbf{1}_N b_\varnothing] = P(B)\, (1 - P(A))`$ and
$`E[\mathbf{1}_N \mathbf{1}\{c \leftrightarrow d \text{ in blue}\}] = P(B) - P(A \cap B)`$. The stage
$`(a, \text{blue})`$ with the classes $`\{0\}`$ keeps $`K`$ and exchanges the colours off $`K`$, so $`b_K`$
may be replaced by the indicator that $`c, d \notin K`$ and $`c \leftrightarrow d`$ in blue
(`Network.sum_pairWeight_redJoinedOff_cluster`). The same holds for $`L`$, and for $`K \cup L`$ with the
stage $`(a, \text{blue}), (b, \text{blue})`$ (`Network.sum_pairWeight_redJoinedOff_union`). A blue
path from $`c`$ to $`d`$ lies in one blue cluster, and $`K \cap L = \varnothing`$ on $`N`$, so the three
replaced terms add up to $`E[\mathbf{1}_N \mathbf{1}\{c \leftrightarrow d \text{ in blue}\}]`$.
$`\square`$

**Theorem (`Network.signedSource_mem`, `Network.signedSource_eq_one_iff`,
`Network.signedSource_eq_neg_one_iff`).** $`s \in \{-1, 0, 1\}`$. On $`N`$, $`s = 1`$ exactly when
$`b_\varnothing = 1`$ and $`b_K = b_L = 0`$, and $`s = -1`$ exactly when $`b_K = b_L = 1`$ and
$`b_{K \cup L} = 0`$. This uses only $`b_{K \cup L} \le b_K, b_L \le b_\varnothing`$
(`Network.redJoinedOff.anti`).

### 9.2 The near-miss bound

Modules `FourPoint/NearMiss`, `FourPoint/Separating`, and `FourPoint/NearMissBounds`.

**Theorem (`Network.bernCov_le_bernExp_crossing`, `Network.bernExp_crossing_le`).** For a bond
network on $`n`$ vertices,

```math
v \le E[w; X] \le \tfrac{1}{2}\, n^2 \varepsilon, \qquad w = 2 \lvert C(a) \rvert\, \lvert C(b) \rvert - \lvert C(a) \rvert - \lvert C(b) \rvert + 1.
```

**Theorem (`Network.bernProb_source_mul_le`, `Network.bernExp_crossing_source_le`).** For
$`z \in \{a, b\}`$ let the *source at* $`z`$ be the event that $`c \leftrightarrow d`$, but not in
$`\omega - z`$, and $`a \nleftrightarrow b`$, and let $`\tau_z`$ be its probability. In a bond network on
$`n`$ vertices

```math
\tau_a \tau_b \le E\bigl[\lvert C(b) \rvert\, (\lvert C(a) \rvert - 1); X\bigr] \le \tfrac{1}{4}\, n^2 \varepsilon.
```

The number of edges does not enter, and the terminals need not be distinct. The second inequalities
hold in every network: on $`X`$ the clusters of $`a`$ and $`b`$ are disjoint, so

```math
w \le 2 \lvert C(a) \rvert \lvert C(b) \rvert
\le \tfrac{1}{2} (\lvert C(a) \rvert + \lvert C(b) \rvert)^2 \le \tfrac{1}{2} n^2
```

(`Network.card_cluster_bounds`). The first inequalities follow from a sharper bound.

**Theorem (`Network.bernCov_le_bernExp_separating`).** On $`X`$ let $`\beta_a`$ be the number of the
open edges with probability less than $`1`$ that separate $`a`$ from the one of $`c, d`$ in its
cluster, and let $`\beta_b`$ be the same for $`b`$ (`Network.sepCount`). In a bond network

```math
v \le E\bigl[1 + \beta_a + \beta_b + 2 \beta_a \beta_b;\; X\bigr].
```

The proof takes three steps. An open edge *separates* $`x`$ from $`z`$ if they are no longer joined
when it is closed, and $`\beta(x, z)`$ is the number of the open red edges with probability less
than $`1`$ that separate $`x`$ from $`z`$ (`Network.separatingEdges`).

- **Near misses.** Two sets of vertices are *adjacent* in $`D`$ if an edge that is open in red or in
  blue meets both (`Network.Adjacent`). Here $`C(\cdot)`$ is the red cluster. For roles
  $`x, y, z, z'`$ let $`\mathcal{X}`$ be the event of a red crossing $`xz \mid yz'`$
  (`Network.RedCross`); $`\mathcal{Y}`$ the event that one edge is missing for it: $`z \in C(x)`$,
  the clusters $`C(x), C(y), C(z')`$ are distinct, and $`C(y)`$, $`C(z')`$ are adjacent
  (`Network.NearY`); and $`\mathcal{W}`$ the event that two edges are missing:
  $`C(x), C(y), C(z), C(z')`$ are distinct, $`C(x)`$ is adjacent to $`C(z)`$, and $`C(y)`$ to
  $`C(z')`$ (`Network.NearW`).
- **The repair of one edge.** If a blue edge joins the red clusters of $`x`$ and $`z`$, exchange its
  two colours (`Network.swapAt`). The weight does not change, $`x`$ and $`z`$ are now joined in red,
  and the edge separates them (`Network.conn_swapAt_of_blue`). So a colouring arises from at most
  $`\beta(x, z)`$ colourings (`Network.sum_repair_le`). One repair leads from $`\mathcal{Y}`$ to
  $`\mathcal{X}`$, and two repairs lead from $`\mathcal{W}`$ to $`\mathcal{X}`$; an edge with two
  ends touches no third cluster, so the other clusters stay. Hence

  $$P(\mathcal{Y}) + P(\mathcal{W}) \le E\bigl[\beta(y, z')\thinspace (1 + \beta(x, z));\ \mathcal{X}\bigr].$$

- **The case $`s = 1`$.** By §9.1, $`v = E[s]`$ and $`s \le 1`$, so $`v \le P(s = 1)`$, and the
  colourings with $`s = -1`$ may be ignored. Let $`s = 1`$, and let blue have no crossing. Then for
  $`(x, y) = (a, b)`$ or $`(b, a)`$ the colouring *splits* (`Network.IsSplit`,
  `Network.isSplit_of_signedSource_eq_one`): $`x \nleftrightarrow y`$ in blue; $`c`$ and $`d`$ lie
  outside the blue cluster $`L_y`$ of $`y`$ and are joined in red, but not after the deletion of
  $`L_y`$; and the blue cluster of $`x`$ meets $`U_c \cup U_d`$, where $`U_c`$ and $`U_d`$ are the
  red clusters of $`c`$ and $`d`$ after the deletion of $`L_y`$. A split gives roles
  $`(x, y; z, z')`$ with $`\{z, z'\} = \{c, d\}`$ (`Network.Roles`, `Network.roles_of_isSplit`):
  with $`V = U_{z'}`$, the blue cluster $`K`$ of $`x`$ after the deletion of $`L_y \cup V`$ meets
  $`U_z`$. Both steps follow the open edge by which a cluster leaves a set
  (`Network.exists_bridge_of_not_disjoint`, `Network.IsBond.mem_cluster_avoid`). The stage
  $`\Sigma = (y, \text{blue}), (z', \text{red}), (x, \text{blue})`$ with the classes $`\{1, 3\}`$
  explores $`L_y`$, $`V`$, and $`K`$ (`Network.explore_roles`), and after it these are the red
  clusters of $`y`$, $`z'`$, and $`x`$ (`Network.cluster_stage_roles_y`,
  `Network.cluster_stage_roles_z'`, `Network.cluster_stage_roles_x`), because a cluster is decided
  by the edges that meet it (`Network.cluster_eq_of_forall_not_disjoint`). A red edge between
  $`L_y`$ and $`V`$ has the class $`1`$ and turns blue. If $`z \in K`$, the image lies in
  $`\mathcal{Y}`$. Otherwise the red edge by which $`U_z`$ enters $`K`$ has the class $`3`$ and
  turns blue, and the image lies in $`\mathcal{W}`$ (`Network.nearY_or_nearW_stage_of_roles`).
  Stages preserve the weight, so the roles $`(x, y; z, z')`$ have probability at most
  $`E[\beta(y, z')\, (1 + \beta(x, z)); \mathcal{X}(x, y; z, z')]`$
  (`Network.sum_roles_le_sepWeight`).

*Proof of the theorems.* The signed source is at most the indicator of a blue crossing plus the
indicators of the four roles (`Network.signedSource_le`). A blue crossing has probability
$`\varepsilon`$, and the bounds for the four roles add up to
$`E[\beta_a + \beta_b + 2 \beta_a \beta_b; X]`$. This is the bound by separating edges. Fewer than
$`\lvert C(a) \rvert`$ edges separate $`a`$ from a vertex of its cluster
(`Network.card_separatingEdges_lt`, `Network.sepCount_lt_card_cluster`), and
$`\beta_a \le \lvert C(a) \rvert - 1`$, $`\beta_b \le \lvert C(b) \rvert - 1`$ give
$`v \le E[w; X]`$. For the sources: if red has the source at $`a`$ and blue the source at $`b`$, the
colouring splits for $`(b, a)`$ (`Network.isSplit_of_source`). By `Network.sum_pairWeight_mul` this
event has the probability $`\tau_a \tau_b`$, so $`\tau_a \tau_b`$ is at most the probability of the
roles $`(b, a; c, d)`$ and $`(b, a; d, c)`$, which is at most
$`E[\beta_a (1 + \beta_b); X] \le E[\lvert C(b) \rvert (\lvert C(a) \rvert - 1); X]`$. $`\square`$

**Three vertices.** For $`c = a`$ the bound by separating edges reads
$`\mathop{\mathrm{Cov}}(\mathbf{1}_{a \leftrightarrow b}, \mathbf{1}_{a \leftrightarrow d}) \le E[1 + \beta(b, d);\ b \leftrightarrow d \nleftrightarrow a]`$,
and on $`n`$ vertices this is at most $`(n - 1)\, P(b \leftrightarrow d \nleftrightarrow a)`$
(`Network.bernCov_conn_le_bernExp_separating`, `Network.bernCov_conn_le_card_sub_one_mul`). §7.6 has
sharper bounds for three vertices.

**What a crossing and a source are** (module `FourPoint/Source`). A new sure edge between $`c`$ and
$`d`$ joins $`a`$ and $`b`$ exactly when they were joined before or the configuration is a crossing
(`Network.conn_union_newEdge_iff`). So it raises $`P(a \leftrightarrow b)`$ by $`\varepsilon`$
(`Network.bernProb_conn_union_newEdge`). In every network $`v`$ is at most the probability that
$`s = 1`$ (`Network.isSource_iff_signedSource_eq_one`, `Network.bernCov_le_sum_source`).

### 9.3 Pivotal edges, crossings, and zero covariance

Modules `FourPoint/CommonPivotal` and `FourPoint/JointPivotal`; the first theorem is in
`BernoulliCube` (module `BernoulliCube/ZeroCovariance`, its §18).

The first theorem concerns the Bernoulli cube alone. The coordinate $`i`$ is *pivotal* for an event
$`A`$ at $`x`$ if exactly one of $`x^{i \to 1}`$ and $`x^{i \to 0}`$, the points $`x`$ with the coordinate $`i`$
set to $`1`$ and to $`0`$, lies in $`A`$ (`IsPivotal A i x`).

**Theorem (`BernoulliCube.bernCov_indicator_eq_zero_iff`).** Let $`p \in (0, 1)^\iota`$, and let
$`A, B`$ be increasing events of the cube. Then $`\mathop{\mathrm{Cov}}(\mathbf{1}_A, \mathbf{1}_B) = 0`$
if and only if no coordinate can be pivotal for both: for every $`i`$, $`i`$ is pivotal for $`A`$ at no
point or for $`B`$ at no point.

- *Essential variables (`dependsOn_setOf_exists_update_ne`, in `BernoulliCube`).* A function
  of finitely many variables depends only on the variables at which it can change. So an event
  depends only on the coordinates that can be pivotal for it
  (`BernoulliCube.dependsOn_indicator_setOf_isPivotal`), and two functions without a common
  coordinate at which both can change are uncorrelated, for every real $`p`$
  (`BernoulliCube.bernCov_eq_zero_of_forall_coordDeriv`).
- *A lower bound (`BernoulliCube.mul_influence_mul_influence_le_bernCov`).* For increasing $`f, g`$
  and $`p \in [0, 1]^\iota`$, $`p_i (1 - p_i)\, I_i(f)\, I_i(g) \le \mathop{\mathrm{Cov}}(f, g)`$ for every
  $`i`$: split the covariance along $`i`$ (`BernoulliCube.bernCov_split`) and apply Harris' inequality
  to the two halves. Under full support a coordinate at which an increasing function can change has
  positive influence (`BernoulliCube.influence_pos_iff`). The same equivalence holds for increasing
  functions (`BernoulliCube.bernCov_eq_zero_iff_of_monotone`).
- *Deterministic coordinates (`BernoulliCube.bernProb_inter_of_forall_not_isPivotal`).* Let
  $`p \in [0, 1]^\iota`$. If no coordinate with $`0 < p_i < 1`$ can be pivotal for both $`A`$ and $`B`$ at
  points of positive weight, then $`A`$ and $`B`$ are independent. The points of positive weight form
  the interval between the point of the sure coordinates and that of the possible ones
  (`BernoulliCube.bernWeight_pos_iff_mem_Icc`), and fixing the deterministic coordinates changes no
  expectation.

**Theorem (`Network.IsBond.exists_isCrossing_of_isPivotal_between`).** Let $`G`$ be a bond network,
$`\omega_0 \le \omega_1`$, and $`e`$ an edge with $`\omega_0(e) = 0`$ and $`\omega_1(e) = 1`$. If $`e`$ is
pivotal for $`A`$ at some configuration of the interval $`[\omega_0, \omega_1]`$ and pivotal for $`B`$ at
some configuration of the interval, then some configuration of the interval has a crossing.

- *The plain form (`Network.IsBond.exists_isCrossing_of_isPivotal`): $`\omega_0 = 0`$ and
  $`\omega_1 = 1`$.* Take repetition-free chains $`P`$ from $`a`$ to $`b`$ and $`Q`$ from $`c`$ to $`d`$ of edges
  that are open in the two witnesses or are $`e`$; both pass through the two ends of $`e`$
  (`Network.exists_mem_members_of_isChain`). Let $`z_0`$ and $`z_1`$ be the first and the last vertex of
  $`P`$ on $`Q`$. Depending on the order of $`z_0`$ and $`z_1`$ on $`Q`$, the vertex sets of
  $`P[a, z_0] \cup Q[c, z_0]`$ and $`P[z_1, b] \cup Q[z_1, d]`$, or the corresponding pair with $`c`$ and
  $`d`$ exchanged, are disjoint (`exists_disjoint_eqvGen_of_isChain`, for chains of any relation).
  Opening exactly the edges that lie inside the first set or inside the second one gives a crossing
  (`Network.IsBond.exists_isCrossing_of_disjoint`).
- *The interval form.* Contract the clusters of $`\omega_0`$ to points and keep only the free edges,
  those closed in $`\omega_0`$ and open in $`\omega_1`$ (`Network.intervalMinor`, a bond network by
  `Network.IsBond.intervalMinor`). For a configuration $`\eta`$ of the free edges, the clusters of
  $`\omega_0`$ with $`\eta`$ added are the traces of the clusters of the minor at $`\eta`$
  (`Network.conn_extendFree`), and pivotality passes to the minor
  (`Network.isPivotal_intervalMinor_iff`). The plain form for the minor gives the interval form.

**Theorem (`Network.IsBond.isPivotal_and_isPivotal_iff`,
`Network.IsBond.sum_mul_bernProb_isPivotal_and_isPivotal`).** In a bond network an edge $`e`$ is
pivotal for both $`A`$ and $`B`$ at $`\omega`$ exactly when $`\omega^{e \to 0}`$ has a crossing and
$`\omega^{e \to 1}`$ has none. Let $`\mathrm{Piv}_e(A)`$ be the event that $`e`$ is pivotal for $`A`$. For
every real vector $`p`$, with $`K_a`$ and $`K_b`$ the clusters of $`a`$ and $`b`$ and $`E(K_a, K_b)`$ the set of
edges that meet both,

```math
J := \sum_e p_e (1 - p_e)\, P\bigl(\mathrm{Piv}_e(A) \cap \mathrm{Piv}_e(B)\bigr) = E\Bigl[\mathbf{1}_X \sum_{e \in E(K_a, K_b)} p_e\Bigr].
```

The implication from the crossing to the pivotality holds in every network
(`Network.isPivotal_and_isPivotal_of_isCrossing`); the converse is proved for bond networks
(`Network.IsBond.isCrossing_of_isPivotal_and_isPivotal`). For the identity: on $`X`$ every edge that
meets both clusters is closed, and a crossing together with an edge that meets both clusters is the
same as the edge being closed and pivotal for both connections
(`Network.IsBond.isCrossing_and_meets_iff`). Pivotality at $`e`$ does not depend on the state of $`e`$
(`BernoulliCube.isPivotal_update_self`), so its part with $`e`$ closed has $`(1 - p_e)`$ times its
probability (`BernoulliCube.bernProb_eq_false_inter`).

**Theorem (`Network.IsBond.bernProb_inter_of_bernProb_isCrossing_eq_zero`).** In bond percolation
with $`p \in [0, 1]^E`$, if $`\varepsilon = 0`$, then $`A`$ and $`B`$ are independent.

*Proof.* Let $`\omega_0`$ open the edges with $`p_e = 1`$ and $`\omega_1`$ the edges with $`p_e > 0`$. Every
configuration between them has positive weight, so none has a crossing. By the interval form no
random edge can be pivotal for both $`A`$ and $`B`$ at a configuration of positive weight, and the
theorem on deterministic coordinates applies. $`\square`$

### 9.4 Few random edges

Modules `FourPoint/BaseBound`, `FourPoint/Separating`, and `FourPoint/NearMissBounds`.

Let $`m`$ be the number of random edges, and let $`D = (D_1, D_2)`$ be two independent copies (§9.1).

**Theorem (`bernCov_eq_sum_pairWeight`).** For every real vector $`p`$ and all functions $`f, g`$ on the
cube,

```math
\mathop{\mathrm{Cov}}(f, g) = \tfrac{1}{2} \sum_D \mathrm{pw}(D)\, \bigl(f(D_1) - f(D_2)\bigr)\bigl(g(D_1) - g(D_2)\bigr).
```

**Theorem (`two_mul_bernCov_le_sum_pairWeight`).** For $`p \in [0, 1]^\iota`$ and all events $`A, B`$
of the cube, $`2 \mathop{\mathrm{Cov}}(\mathbf{1}_A, \mathbf{1}_B)`$ is at most the probability under
two copies that some coordinate free in the interval $`[D_1 \wedge D_2, D_1 \vee D_2]`$ can be pivotal
for $`A`$ and can be pivotal for $`B`$ at points of the interval (`HasCommonPivotal`).

*Proof.* `Network.swapOn S D` exchanges the colours on the coordinates of $`S`$; it keeps
$`D_1 \wedge D_2`$, $`D_1 \vee D_2`$, and the weight (`Network.pairWeight_swapOn`). The fold
`foldSwap B D` exchanges the colours on the coordinates where the copies differ and $`B`$ can be
pivotal in the interval; it is an involution and keeps the weight (`foldSwap_involutive`,
`pairWeight_foldSwap`). An event takes the same value at two points of an interval that differ only
at coordinates where it is nowhere pivotal in the interval
(`BernoulliCube.mem_iff_mem_of_not_isPivotal`). So without a common pivotal coordinate the fold
keeps the values of $`A`$ on the two copies and exchanges those of $`B`$ (`foldSwap_mem_iff`), and
it changes the sign of the summand of the two-copy formula. These colourings cancel
(`sum_pairWeight_eq_zero_of_not_hasCommonPivotal`), and in every other summand the product of the
two differences is at most $`1`$. $`\square`$

**Theorem (`sum_pairWeight_interval_le`).** For $`p \in [0, 1]^\iota`$ and an event $`X`$, the
probability under two copies that $`X`$ meets $`[D_1 \wedge D_2, D_1 \vee D_2]`$ is at most
$`2^m P(X)`$.

*Proof.* A point $`\omega`$ lies in the interval with probability $`\prod_i r_i (2 - r_i)`$, where $`r_i`$
is the probability of the value $`\omega_i`$ (`sum_pairWeight_mem_interval`); and $`r (2 - r) \le 2 r`$
at a random coordinate, while $`r (2 - r) = r`$ at a deterministic one (`prod_mul_two_sub_le`). The
union bound over the points of $`X`$ concludes. $`\square`$

**Theorem (`Network.IsBond.two_mul_bernCov_le_two_pow_mul`,
`Network.IsBond.bernCov_le_two_pow_sub_one_mul`).** In bond percolation with $`m`$ random edges,
$`2 v \le 2^m \varepsilon`$, hence $`v \le 2^{m - 1} \varepsilon`$.

By §9.3 (`Network.IsBond.exists_isCrossing_of_isPivotal_between`) a common pivotal edge of the
interval forces a crossing in the interval, so the two previous theorems apply to the crossing
event. In the second statement $`m - 1`$ is the subtraction of natural numbers, so for $`m = 0`$ it
reads $`v \le \varepsilon`$, which is weaker than $`2 v \le \varepsilon`$.

**Theorem (`Network.bernCov_le_of_card_randomEdges_le`,
`Network.IsBond.bernCov_le_two_mul_sq_mul`).** In bond percolation with at most $`m`$ random edges
and any terminals

```math
v \le \Bigl(1 + m + \frac{m^2}{2}\Bigr) \varepsilon \le 2 (m + 2)^2 \varepsilon.
```

*Proof.* On $`X`$ the edges counted by $`\beta_a`$ and by $`\beta_b`$ lie in two different clusters,
and they are random. So $`\beta_a + \beta_b \le m`$, and
$`1 + \beta_a + \beta_b + 2 \beta_a \beta_b \le 1 + m + m^2 / 2`$ in the bound by separating edges
(§9.2). $`\square`$

For $`m \ge 6`$ this is better than $`2^{m - 1} \varepsilon`$. §9.7 uses the second form.

### 9.5 Two outer clusters

Modules `Network/ExplorationTree`, `FourPoint/OuterClusters`, `FourPoint/SharedSegment`,
`FourPoint/SeparatedEssentiality`, `FourPoint/Saturation`, and `FourPoint/NearlyTouching`; the
decision trees are in `BernoulliCube` (module `BernoulliCube/DecisionTree`, its §18), and the
lemmas on deleted vertices in `Network/Deletion` (§2.2).

**Harris' inequality along an exploration.** A *decision tree* reads the coordinates of a Bernoulli
product one at a time, each choice depending on the values read so far: the random set $`S(x)`$ of
the coordinates read on $`x`$ is a fixed set, or one coordinate $`i`$ followed by one of two
decision trees, according to $`x_i`$, neither of which looks at $`i`$
(`BernoulliCube.IsDecisionTree`). The set read is a stopping set
(`BernoulliCube.IsDecisionTree.isStoppingSet`). Write $`E[f \mid S]`$ for the mean of $`f`$ given
the coordinates read (`BernoulliCube.condOn`).

**Theorem (`BernoulliCube.IsDecisionTree.bernExp_mul_le`,
`BernoulliCube.IsDecisionTree.bernExp_bernCov_le`).** For a decision tree, $`p \in [0, 1]^\iota`$, and
increasing $`f`$ and $`g`$,

```math
E f\; E g \le E\bigl[E[f \mid S]\; E[g \mid S]\bigr], \qquad E\bigl[\mathop{\mathrm{Cov}}(f, g \mid S)\bigr] \le \mathop{\mathrm{Cov}}(f, g).
```

The proof is an induction on the tree. At a node that reads $`i`$, with $`\pi = p_i`$ and with
$`x_\beta`$, $`y_\beta`$ the means of $`f`$ and $`g`$ on the branch where $`x_i = \beta`$,

```math
\pi x_1 y_1 + (1 - \pi) x_0 y_0 - \bigl(\pi x_1 + (1 - \pi) x_0\bigr)\bigl(\pi y_1 + (1 - \pi) y_0\bigr) = \pi (1 - \pi)(x_1 - x_0)(y_1 - y_0) \ge 0,
```

since conditional means of increasing functions are increasing (`BernoulliCube.monotone_condOn`).
The exploration of a cluster $`K_U(\omega - S)`$ is a decision tree
(`Network.isDecisionTree_avoidExploredEdges`, `Network.isDecisionTree_exploredEdges`): it reads one
hyperedge without members in $`S`$ that meets the current cluster, and goes on in the network without
it, from $`U`$ if it is closed and from $`U`$ and its members if it is open.

**Clusters after the deletion of a vertex** (§2.2). A connection destroyed by the deletion of $`z`$
passes through $`z`$ (`Network.conn_of_not_conn_avoid`). If every open hyperedge that meets $`W`$ lies
in $`W \cup \{a\}`$, two vertices outside $`W`$ are joined exactly when they are joined in $`\omega - W`$
(`Network.conn_avoid_iff_of_boundary`). In a bond network this applies to the cluster $`W`$ of a set
$`U`$ in $`\omega - a`$ (`Network.IsBond.members_subset_insert_cluster_avoid`).

**Theorem (`Network.IsBond.orientedDeletion_left`, `Network.IsBond.orientedDeletion`).** Let $`F`$ be
the event that $`c \leftrightarrow d`$, but neither in $`\omega - a`$ nor in $`\omega - b`$, and
$`F_\to = F \cap \{c \leftrightarrow a \text{ in } \omega - b\}`$. Write $`P(ac \mid bd)`$ for the
probability that $`a \leftrightarrow c`$, $`b \leftrightarrow d`$, and $`a \nleftrightarrow b`$. In bond
percolation

```math
P(a \nleftrightarrow b)\, P(F_\to) \le P(a \leftrightarrow b)\, P(ac \mid bd), \qquad P(a \nleftrightarrow b)\, P(F) \le P(a \leftrightarrow b)\, \varepsilon.
```

*Proof.* Let $`R`$ be the event of *two outer clusters*: $`c \leftrightarrow a`$ in $`\omega - b`$,
$`d \leftrightarrow b`$ in $`\omega - a`$, and $`c \nleftrightarrow d`$ in $`\omega - a`$ and in
$`\omega - b`$ (`Network.outerPair`). For $`a \ne b`$, $`F_\to \subseteq R \cap A`$, because on $`F`$ every
open path from $`c`$ to $`d`$ passes through $`a`$ and $`b`$, always in the same order
(`Network.IsBond.conn_avoid_of_oriented`, `Network.IsBond.subset_outerPair`); and
$`R \setminus A \subseteq \{ac \mid bd\}`$ (`Network.outerPair_diff_subset`). For distinct terminals,
given the cluster $`W`$ of $`\{c, d\}`$ in $`\omega - \{a, b\}`$, the event $`R`$ is decided by the edges
that meet $`W`$ (`Network.IsBond.mem_outerPair_of_agree`), and on $`R`$ a connection of $`a`$ and $`b`$
avoids $`W`$ (`Network.IsBond.conn_avoid_cluster_of_mem_outerPair`). The fresh exterior then gives
$`P(R \cap A) \le P(A)\, P(R)`$ (`Network.bernProb_inter_conn_le`,
`Network.IsBond.bernProb_outerPair_inter_le`; the case $`c = a`$ has its own locality lemma,
`Network.IsBond.mem_outerPair_left_of_agree`). With $`P(F_\to) \le P(R \cap A)`$ and
$`P(R) = P(R \cap A) + P(R \setminus A)`$ this rearranges to the first inequality. The second follows
from the first for $`(a, b, c, d)`$ and $`(a, b, d, c)`$: $`F`$ is covered by the two oriented events
(`Network.IsBond.conn_avoid_or_conn_avoid`), and $`X`$ is the disjoint union of $`\{ac \mid bd\}`$ and
$`\{ad \mid bc\}`$. $`\square`$

**Theorem (`Network.IsBond.sharedSegment_crossing`, `Network.IsBond.sharedSegment_cov`).** Let $`S`$
be the event that $`a \leftrightarrow b`$ and $`c \leftrightarrow d`$, that $`a \nleftrightarrow b`$ in
$`\omega - c`$, and that $`c \nleftrightarrow d`$ in $`\omega - a`$: every open path from $`a`$ to $`b`$
passes through $`c`$, and every open path from $`c`$ to $`d`$ through $`a`$. In bond percolation

```math
P(S)\, P(a \nleftrightarrow c) \le P(a \leftrightarrow c)\, P(ad \mid bc), \qquad P(S)\, P(a \nleftrightarrow c) \le v.
```

The first inequality is the oriented deletion inequality for the terminals $`a, c, d, b`$: for
$`a \ne c`$ the event $`S`$ lies in its event $`F_\to`$ (`Network.IsBond.sharedSegment_subset`). For the
second, let $`a \notin \{c, d\}`$; for $`a = c`$ the left side is $`0`$, and the case $`a = d`$ follows by
the exchange of the two pairs. Explore the cluster $`W`$ of $`d`$ in $`\omega - a`$. If $`b, c \notin W`$,
then $`A`$ is the connection of $`a`$ and $`b`$ off $`W`$, and $`B`$ holds exactly when an open edge joins $`a`$
to $`W`$ and $`a \leftrightarrow c`$ off $`W`$ (`Network.IsBond.conn_iff_of_good_leaf`). So, given $`W`$,
the covariance of $`A`$ and $`B`$ is at least $`(1 - P(a \leftrightarrow c))\, P(S \mid W)`$
(`BernoulliCube.bernExp_mul_sub_mul_le_bernCov`, `Network.IsBond.sharedSegment_leaf`). Otherwise $`S`$
fails (`Network.IsBond.not_mem_cluster_of_sharedSegment`). Harris' inequality along the exploration
sums the leaves (`Network.IsBond.sharedSegment_cov_of_ne`).

**Theorem (`Network.IsBond.separatedEssentiality`).** For $`z \in \{c, d\}`$ let the source at $`z`$ be
the event that $`a \leftrightarrow b`$, but not in $`\omega - z`$, and $`c \nleftrightarrow d`$
(`Network.sourceSet`), and let $`\tau_z`$ be its probability. In bond percolation
$`\tau_c \tau_d \le v`$. The same theorem for the terminals $`c, d, a, b`$ gives $`\tau_a \tau_b \le v`$
for the sources of §9.2.

*Proof.* Induction on the edges at $`c`$ (`Network.IsBond.induction_at`, §2.7). Opening an edge at $`c`$
creates the source at $`c`$ only by creating $`A`$ (`Network.sourceSet_left_update`), cannot create the
source at $`d`$ (`Network.sourceSet_right_update_true`), and destroys it only by creating $`B`$
(`Network.sourceSet_right_update_false`). Hence
$`\Delta x\, \Delta y + \Delta \tau_c\, \Delta \tau_d \ge 0`$ for the differences between the open and
the closed edge, where $`x = P(A)`$ and $`y = P(B)`$, and the covariance along the edge gives

```math
v - \tau_c \tau_d = (1 - p_e)\bigl(v_0 - \tau_c^{(0)} \tau_d^{(0)}\bigr) + p_e\bigl(v_1 - \tau_c^{(1)} \tau_d^{(1)}\bigr) + p_e (1 - p_e)\bigl(\Delta x\, \Delta y + \Delta \tau_c\, \Delta \tau_d\bigr)
```

(`Network.sourceSet_step`). A closed edge is erased. An open edge $`cw`$ is contracted into $`c`$, which
can only enlarge the source at $`c`$ (`Network.conn_avoid_update_true_of_contract`) and keeps the
source at $`d`$ (`Network.conn_avoid_update_true_iff`) when $`w \notin \{a, b, d\}`$; otherwise the
source at $`d`$ is empty (`Network.update_true_notMem_sourceSet`). $`\square`$

**Theorem (`Network.twoTerminalSaturation_le`).** In hyperedge percolation, with
$`r = P(a \leftrightarrow b)`$ and the product over the hyperedges that meet the clusters of $`a`$ and
of $`b`$,

```math
r (1 - r) \le E\Bigl[1 - \prod_e (1 - p_e);\ a \nleftrightarrow b\Bigr].
```

*Proof.* For $`b \notin K`$, $`b`$ is not joined to $`K`$ exactly when every hyperedge that meets $`K`$ and
the cluster of $`b`$ off $`K`$ is closed (`Network.not_mem_cluster_iff_forall`). So the mean over a
fresh configuration of the product of $`1 - p_e`$ over these hyperedges is the probability that $`b`$ is
not joined to $`K`$ (`Network.bernExp_prod_eq_bernProb`). Exploring the cluster $`K`$ of $`a`$
(`Network.bernExp_prod_eq`), the mean of the product on $`\{a \nleftrightarrow b\}`$ is the mean there
of a probability at most $`1 - r`$, hence at most $`(1 - r)^2`$ (`Network.bernExp_prod_le`), and
$`(1 - r) - (1 - r)^2 = r (1 - r)`$. $`\square`$

*Separated clusters nearly touch (`Network.mul_le_bernProb_exists_pivotal`).* In every network the
probability that $`a \nleftrightarrow b`$, but a single closed hyperedge would join them, is at
least $`r (1 - r)`$ too.

### 9.6 One terminal

Module `FourPoint/OneTerminal`.

The *entropy cap* is $`h(t) = 4 t \log(1/t)`$ for $`0 \le t \le 1/e`$ and $`h(t) = 4/e`$ for
$`t \ge 1/e`$ (`entropyCap`), with $`0 \log \tfrac{1}{0} = 0`$. It majorizes $`4 t \log(1/t)`$ and
is nondecreasing on $`[0, \infty)`$ (`four_negMulLog_le_entropyCap`, `monotoneOn_entropyCap`),
because $`t \log(1/t)`$ increases on $`[0, 1/e]`$ (`monotoneOn_negMulLog`, module
`Tools/Analysis/NegMulLog`).

**Theorem (`Network.bernCov_conn_le_one_terminal`, `Network.bernCov_conn_le_entropyCap_min`).** In
bond percolation, with
$`\delta_1 = P(b \leftrightarrow c,\ b \nleftrightarrow a,\ b \nleftrightarrow d)`$ and
$`\delta_2 = P(b \leftrightarrow d,\ b \nleftrightarrow a)`$,

```math
v \le 4 \delta_1 \log \frac{1}{\delta_1} + 4 \delta_2 \log \frac{1}{\delta_2} + \delta_2, \qquad v \le 2 h(\Lambda) + \Lambda,
```

where $`\Lambda`$ is the smallest, over the four terminals, of the probability that the terminal is
not joined to its partner but is joined to a terminal of the other pair.

*Proof.* For every partition of $`\{a, c, d\}`$,

```math
\mathbf{1}[c \leftrightarrow d] = \mathbf{1}[c \leftrightarrow a \text{ or } c \leftrightarrow d] + \mathbf{1}[a \leftrightarrow d] - \mathbf{1}[a \leftrightarrow c \text{ or } a \leftrightarrow d]
```

(`Network.indicator_conn_eq`). By Harris' inequality the covariance of $`\mathbf{1}_A`$ with the last
term is nonnegative, so the last term may be dropped. The entropy bound of §7.6 for the terminals
$`a, b, d`$ bounds the covariance of $`\mathbf{1}_A`$ with the second term by
$`4 \delta_2 \log(1/\delta_2)`$ (`Network.bernCov_conn_le_four_negMulLog`, for three vertices of a
bond network, distinct or not). After $`a`$ and $`d`$ are identified, the entropy bound for $`a, b, c`$
gives

```math
\mathop{\mathrm{Cov}}(\mathbf{1}[b \leftrightarrow a \text{ or } b \leftrightarrow d],
\mathbf{1}[c \leftrightarrow a \text{ or } c \leftrightarrow d]) \le 4 \delta_1 \log(1/\delta_1)
```

(`Network.bernCov_conn_pair_le`), and replacing $`\mathbf{1}_A`$ by

```math
\mathbf{1}[b \leftrightarrow a \text{ or } b \leftrightarrow d]
- \mathbf{1}[b \leftrightarrow d,\ b \nleftrightarrow a]
```

(`Network.indicator_conn_eq_sub`) costs at most $`\delta_2`$, because
$`-\mathop{\mathrm{Cov}}(\mathbf{1}_D, \mathbf{1}_{D'}) \le P(D)`$
(`BernoulliCube.neg_bernCov_indicator_le`). So
$`v \le 4 \delta_1 \log(1/\delta_1) + 4 \delta_2 \log(1/\delta_2) + \delta_2`$
(`Network.bernCov_conn_le_one_terminal`), which is the first bound. The events of $`\delta_1`$ and
$`\delta_2`$ split the event that $`b \nleftrightarrow a`$ and $`b`$ is joined to $`c`$ or $`d`$
(`Network.bernProb_add_bernProb_eq`), and $`h`$ is nondecreasing, so
$`v \le 2 h(\lambda_b) + \lambda_b`$ for the probability $`\lambda_b`$ of that event
(`Network.bernCov_conn_le_entropyCap`). The symmetries of $`v`$ under the exchange of $`a`$ and $`b`$, of
$`c`$ and $`d`$, and of the two pairs move $`b`$ to every terminal
(`Network.bernCov_conn_le_entropyCap_min`). $`\square`$

### 9.7 From influences to the four-point inequality

Modules `FourPoint/FairRestriction`, `FourPoint/Transfer`, and `FourPoint/PowerRate`.

For an edge let $`r_e = \min(p_e, 1 - p_e)`$, and let $`a_e`$ and $`b_e`$ be the influences of $`e`$ on $`A`$
and on $`B`$. The transfer uses a bound on the influences of fair networks: `FairInfluenceBound M`
says that in every bond network whose random edges are fair and number at most $`m \ge 1`$, the
influences of the random edges on the connection of two vertices sum to at most $`M(m)`$ (module
`FourPoint/Defs`, for networks on `Fin k` with edges `Fin j`).

**Theorem (`sum_fairProb_mul_influence`).** Let $`p \in [0, 1]^\iota`$ and let $`f`$ be a function on
the cube. Make each coordinate $`i`$ fair with probability $`2 r_i`$, independently, and give it
otherwise its likelier value, $`1`$ if $`p_i > \tfrac{1}{2}`$ and $`0`$ if not; let $`p^\sigma`$ be the
biases after the pattern $`\sigma`$ (`fairProb`, `fairBias`). Then

```math
\sum_i 2 r_i\, I_i(p) = E_\sigma\Bigl[\sum_{i \text{ fair}} I_i(p^\sigma)\Bigr].
```

The identity holds for every real vector $`p`$.

*Proof.* The mean of $`p_i^\sigma`$ is
$`2 r_i \cdot \tfrac{1}{2} + (1 - 2 r_i)\, \mathbf{1}[p_i > \tfrac{1}{2}] = p_i`$
(`fairProb_mul_add`). An expectation is multilinear in the biases, so averaging biases that depend
on independent coordinates of a pattern gives the expectation at the mean biases
(`BernoulliCube.bernExp_bernExp_bias`). The influence $`I_i`$ does not depend on the bias of $`i`$
(`BernoulliCube.influence_update_bias`), so it is independent of the choice for $`i`$, which has mean
$`2 r_i`$. $`\square`$

**Corollary (`FairInfluenceBound.sum_min_mul_influence_le`).** If `FairInfluenceBound M` holds, then
in every bond network with at most $`m \ge 1`$ random edges, $`\sum_e r_e\, I_e \le \tfrac{1}{2} M(m)`$
for the connection of any two vertices. The bound is first carried from networks on `Fin k` to bond
networks on any finite types (`FairInfluenceBound.sum_influence_le`,
`BernoulliCube.influence_comp_equiv`).

For any function on the cube and a concave $`M`$ there is a form without the number $`m`$: if the
influences of the fair coordinates sum to at most $`M(m)`$ whenever $`m`$ coordinates are fair and
the others have the biases $`0`$ or $`1`$, then $`\sum_i 2 r_i\, I_i \le M\bigl(\sum_i 2 r_i\bigr)`$
for all biases, by Jensen's inequality for the number of the fair coordinates
(`sum_two_mul_min_mul_influence_le_of_concaveOn`).

**Theorem (`fourCov_le_add_tsum`).** Let `FairInfluenceBound M` hold and let
$`\sum_m M(m)^2 / m^2`$ converge. Then every law of `bondClosure (Fin 4)` satisfies, for every $`N`$,

```math
v \le 2 (N + 2)^2 \varepsilon + \frac{1}{4} \sum_{m > N} \frac{M(m)^2}{m^2}.
```

*Proof.* The idea: allowing an $`m`$-th random edge raises the supremum of $`v - K \varepsilon`$ by at
most $`M(m)^2 / (4 m^2)`$, whatever $`K`$ is. Let $`F_K = v - K \varepsilon`$ (`fourPenalty`), and let
$`S(m)`$ be the supremum of $`F_K`$ over the laws `bondLawsLE (Fin 4) m` of bond networks on
`Fin 4 ⊕ Fin h` with at most $`m`$ random edges (`penaltySup`; $`F_K \le 1 + \lvert K \rvert`$ there,
`fourPenalty_le_one_add_abs`). Along one edge $`e`$ all probabilities are affine in $`p_e`$, so $`F_K`$ as
a function of $`p_e`$ is a quadratic with the leading coefficient $`-a_e b_e`$
(`BernoulliCube.exists_bernCov_update_bias_eq`, `exists_fourPenalty_termLaw_update`).

- *The step* (`penaltySup_sub_le`): $`S(m) - S(m - 1) \le M(m)^2 / (4 m^2)`$, for every $`K`$. Let
  $`\eta > 0`$ and $`0 < \lambda \le 1`$, and let $`G`$ have $`F_K(G) > S(m) - \eta`$
  (`exists_lt_fourPenalty`). If $`G`$ has fewer than $`m`$ random edges, $`S(m) - S(m - 1) < \eta`$.
  Otherwise move the probability of a random edge by $`\lambda r_e`$ away from its nearer end, which
  keeps at most $`m`$ random edges, and to its nearer end, which leaves at most $`m - 1`$. The quadratic
  gives

  $$S(m) - S(m - 1) - \eta - \frac{\eta}{\lambda} < (1 + \lambda)\thinspace r_e^2\thinspace a_e b_e$$

  (`penaltySup_sub_lt`). With $`\sqrt{a_e b_e} \le \tfrac{1}{2} (a_e + b_e)`$, summing the square
  roots over the $`m`$ random edges and the fair restriction for $`A`$ and for $`B`$ give
  $`m^2 \bigl(S(m) - S(m - 1) - \eta - \eta/\lambda\bigr) \le (1 + \lambda)\, M(m)^2 / 4`$
  (`penaltySup_sub_le_add`); let first $`\eta \to 0`$ and then $`\lambda \to 0`$.
- *Telescoping* (`penaltySup_le_add_sum`) from $`S(N) \le 0`$ for $`K = 2 (N + 2)^2`$
  (`penaltySup_nonpos`, `fourCov_le_of_mem_bondLawsLE`, which is §9.4) gives
  $`F_K \le \tfrac{1}{4} \sum_{m > N} M(m)^2 / m^2`$ on the laws of all bond networks. The set of
  all $`\mu`$ with this bound is closed (`continuous_fourPenalty`), so it contains
  `bondClosure (Fin 4)` (`fourCov_le_add_tsum_of_fairInfluenceBound`, for any $`K`$ with
  $`v \le K \varepsilon`$ on `bondLawsLE (Fin 4) N`). $`\square`$

**Theorem (`fourCov_le_rpow_of_fairInfluenceBound`).** If `FairInfluenceBound` holds with
$`M(m) = C m^\gamma`$ and $`0 \le \gamma < \tfrac{1}{2}`$, then every law of `bondClosure (Fin 4)`
satisfies

```math
v \le \Bigl(18 + \frac{C^2}{2 (1 - 2 \gamma)}\Bigr)\, \varepsilon^{(1 - 2 \gamma)/(3 - 2 \gamma)}.
```

*Proof.* Let $`s = 1 - 2 \gamma`$. The mean value inequality
$`m^{-s-1} \le \bigl((m - 1)^{-s} - m^{-s}\bigr)/s`$ (`PosetLaws.Tools.mul_rpow_neg_one_sub_le_sub`,
in `PosetLaws`) telescopes to $`\sum_{m > N} m^{-s-1} \le N^{-s}/s`$ without integrals
(`tsum_ite_rpow_le`, module `Tools/Analysis/SeriesTail`), so the tail is at most
$`\tfrac{C^2}{4 s} N^{-s}`$. For $`\varepsilon > 0`$ take
$`N = \lfloor \varepsilon^{-1/(3 - 2\gamma)} \rfloor \ge 1`$: then
$`2 (N + 2)^2 \varepsilon \le 18 N^2 \varepsilon \le 18\, \varepsilon^{s/(3 - 2\gamma)}`$, and
$`N \ge \tfrac{1}{2} \varepsilon^{-1/(3 - 2\gamma)}`$ together with $`2^s \le 2`$ bounds the tail.
For $`\varepsilon = 0`$ the tail tends to $`0`$ as $`N \to \infty`$. On the closure
$`0 \le \varepsilon \le 1`$ (`crossProb_nonneg_of_mem_bondClosure`,
`crossProb_le_one_of_mem_bondClosure`). $`\square`$

**The four-point inequality with a power rate (`fourPointPowerRate`).** The bond clock of §11.5 gives a fair bond bound
with exponent $`499 / 1000`$ and prefactor $`2`$ (`fairInfluenceBound_two_bond`, §11.6). Substituting
$`C = 2`$ and $`\gamma = 499 / 1000`$ in the last theorem gives the constant
$`18 + \tfrac{4}{2 \cdot 0.002} = 1018`$ and the exponent $`\tfrac{0.002}{2.002} = \tfrac{1}{1001}`$.
Hence every law $`\mu`$ of `bondClosure (Fin 4)` satisfies

```math
0 \le v \le 1018\, \varepsilon^{1/1001}, \qquad \varepsilon = \mathrm{crossProb}(\mu),
```

and this holds also at $`\varepsilon = 0`$. The statement is `fourCov_le_mul_rpow_of_mem_bondClosure`,
the proposition `FourPointPowerRate` of §9.9. It is proved by `fourPointPowerRate_of_bound`, which
takes any bond bound of exponent $`499 / 1000`$ and any prefactor, since the prefactor is removed
first (`FairInfluenceBound.with_two`).

### 9.8 Examples

Modules `FourPoint/DoubledLadder/Clusters`, `FourPoint/DoubledLadder/Law`, and
`FourPoint/HyperedgeExample`.

The *doubled ladder* with $`n`$ cells (`doubledLadder n`) has the vertices $`(k, s)`$ with
$`0 \le k \le n`$ and a side $`s`$, and the four edges between the levels $`k`$ and $`k + 1`$ for every
$`k < n`$ (`isBond_doubledLadder`). The terminals are $`a, b`$ on the level $`0`$ and $`c, d`$ on the level
$`n`$, and all edges are fair.

**Theorem (`DoubledLadder.crossProb_law`, `DoubledLadder.fourCov_law`, `DoubledLadder.probs_eq`;
`FourPointRateLowerBound`).** For the law `DoubledLadder.law n` of the fair doubled ladder with $`n`$
cells, a law of a finite bond network (`DoubledLadder.law_mem_bondLaws`),

```math
\varepsilon = 8^{-n}, \qquad v = 8^{-n} \Bigl(\frac{3 n}{4} + \frac{1 - 8^{-n}}{4}\Bigr).
```

**Theorem (`DoubledLadder.crossProb_mul_log_le_fourCov_law`,
`exists_mem_bondLaws_lt_fourCov_of_isLittleO`; `FourPointRateLowerBound`).** The doubled ladder has
$`\varepsilon \log(1/\varepsilon) \le 4 \log 2 \cdot v`$, since
$`\varepsilon \log(1/\varepsilon) = 3 n \log 2 \cdot \varepsilon`$ and
$`v \ge \tfrac{3 n}{4} \varepsilon`$. So for every $`f`$ with
$`f(\varepsilon) = o(\varepsilon \log(1/\varepsilon))`$ as $`\varepsilon \to 0^+`$ some law of a finite
bond network has $`0 < \varepsilon`$ and $`f(\varepsilon) < v`$. The case
$`f(\varepsilon) = K \varepsilon`$ says that no bound $`v \le K \varepsilon`$ holds
(`exists_mem_bondLaws_mul_crossProb_lt_fourCov`).

*Proof of the laws.* Write $`\beta_n = P(A)`$, $`b_n = P(B)`$, $`\rho_n = \varepsilon`$, and
$`\pi_n = P(A \cap B)`$. The ladder with $`n + 1`$ cells is the union of its first cell and of the
ladder of the later $`n`$ cells shifted by one level (`DoubledLadder.doubledLadder_succ`), so its
partition into open clusters is the join of the two (`DoubledLadder.conn_config`). Two facts about
joins of partitions describe this join on the terminals. If $`s`$ relates only points of the range of
$`f`$, the trace of $`r \sqcup s`$ along $`f`$ is the join of the traces
(`Setoid.comap_sup_of_le_block_range`). If $`r`$ relates only points of $`P`$ and $`s`$ only points of
$`Q`$, a point of $`P`$ that $`r \sqcup s`$ joins to a point of $`Q`$ is joined to it through $`P \cap Q`$
(`Setoid.exists_mem_inter_of_sup_rel`). So on the first cell the later cells act as one edge between
the two vertices of level $`1`$, and on the later cells the first cell acts in the same way
(`DoubledLadder.comap_cellVertex_conn_config`, `DoubledLadder.comap_shift_conn_config`). Let
$`\sigma`$ be the state of the first cell, one of $`16`$.

- $`A`$ holds when the cell joins $`a`$ and $`b`$, or when $`\sigma`$ is a perfect matching between the two
  levels and the later cells join the two vertices of level $`1`$
  (`DoubledLadder.conn_config_zero_iff`).
- $`B`$ holds when the later cells join $`c`$ and $`d`$, or when the cell joins the two vertices of level
  $`1`$ and the later cells have a crossing (`DoubledLadder.conn_config_last_iff`).
- There is a crossing when $`\sigma`$ is a matching and the later cells have a crossing
  (`DoubledLadder.isCrossing_config_iff`).

The cell joins its pair of level $`0`$ in $`7`$ states, its pair of level $`1`$ in $`7`$, both in $`5`$, and
is a matching in $`2`$. Under fair coins expectations are averages and probabilities are counts
(`BernoulliCube.bernExp_half`, `BernoulliCube.bernProb_half`), so averaging over $`\sigma`$
(`DoubledLadder.bernProb_succ`) gives

```math
\beta_{n+1} = \tfrac{7}{16} + \tfrac{1}{8} \beta_n, \quad b_{n+1} = b_n + \tfrac{7}{16} \rho_n, \quad \rho_{n+1} = \tfrac{1}{8} \rho_n, \quad \pi_{n+1} = \tfrac{7}{16} b_n + \tfrac{5}{16} \rho_n + \tfrac{1}{8} \pi_n
```

(`DoubledLadder.probA_succ`, `DoubledLadder.probB_succ`, `DoubledLadder.probX_succ`,
`DoubledLadder.probAB_succ`), with $`\beta_0 = b_0 = \pi_0 = 0`$ and $`\rho_0 = 1`$: without cells
$`a = c`$ and $`b = d`$, and the partition into singletons is a crossing. The recursion for $`b_n`$ avoids
the reversal symmetry of the ladder. By induction (`DoubledLadder.probs_eq`)
$`\beta_n = b_n = \tfrac{1}{2} (1 - 8^{-n})`$, $`\rho_n = 8^{-n}`$, and
$`\pi_n = \tfrac{1}{4} + \tfrac{3}{4} n 8^{-n} - \tfrac{1}{4} 8^{-n}`$, and $`v = \pi_n - \beta_n b_n`$.
$`\square`$

**Theorem (`hyperedgeFourPointFails`, `not_isCrossing_tripleNetwork`; `HyperedgeFourPointFails`).**
Let `tripleNetwork` be the network on the four terminals $`0, 1, 2, 3`$ whose four hyperedges are the
four triples. For all probabilities it never has a crossing, so $`\varepsilon = 0`$; with fair
hyperedges $`v = \tfrac{7}{256}`$. So the four-point inequality needs edges with two ends.

*Proof.* If $`0 \nleftrightarrow 1`$, no triple that contains $`0`$ and $`1`$ is open, and the two other
triples are not both open, so $`0`$ or $`1`$ is isolated. With fair hyperedges every state has the
probability $`\tfrac{1}{16}`$; $`0 \leftrightarrow 1`$ and $`2 \leftrightarrow 3`$ hold in $`13`$ of the
$`16`$ states each and together in $`11`$, so
$`v = \tfrac{11}{16} - \bigl(\tfrac{13}{16}\bigr)^2 = \tfrac{7}{256}`$. $`\square`$

### 9.9 The headline statements on four terminals

Modules `FourPoint/Defs`, `FourPoint/Statements`, and `FourPoint/Main`. As in §5.5, each proposition
is defined in `FourPoint/Statements` and proved under the same name with a lower-case first letter:
`fourPointRateLowerBound` in `FourPoint/Main` and `hyperedgeFourPointFails` in
`FourPoint/HyperedgeExample`. `fourPointPowerRate` in `Influence/Main` applies
`fourCov_le_mul_rpow_of_mem_bondClosure` from `Influence/BondExponent/Main`, using the
bond exponent $`499/1000`$ and constant $`1018`$. `FourPointRateLowerBound` and
`HyperedgeFourPointFails` are the examples that show the limits of the four-point inequality.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `FourPointPowerRate` | $`0 \le v \le 1018\, \varepsilon^{1/1001}`$ on `bondClosure (Fin 4)` | `fourCov_le_mul_rpow_of_mem_bondClosure` | §9.7, §11.6 |
| `FourPointRateLowerBound` | the fair doubled ladder: $`\varepsilon = 8^{-n}`$ and $`v \ge \varepsilon \log(1/\varepsilon) / (4 \log 2)`$; no bound $`v \le f(\varepsilon)`$ with $`f(\varepsilon) = o(\varepsilon \log(1/\varepsilon))`$ on the bond laws | `DoubledLadder.crossProb_law`, `DoubledLadder.crossProb_mul_log_le_fourCov_law`, `exists_mem_bondLaws_lt_fourCov_of_isLittleO` | §9.8 |
| `HyperedgeFourPointFails` | four triples: $`\varepsilon = 0`$ for all $`p`$, and $`v = \tfrac{7}{256}`$ at $`p = \tfrac{1}{2}`$ | `not_isCrossing_tripleNetwork` | §9.8 |

The other theorems of this chapter are library theorems: the transfer from a bound on influences
(`fourCov_le_add_tsum`) and the power rate from a power bound on fair bond influences
(`fourCov_le_rpow_of_fairInfluenceBound`, §9.7), the bound
$`v \le (1 + m + \tfrac12 m^2)\, \varepsilon`$ with $`m`$ random edges
(`Network.bernCov_le_of_card_randomEdges_le`, §9.4), the bound by separating edges
(`Network.bernCov_le_bernExp_separating`), the near-miss bound
(`Network.bernCov_le_bernExp_crossing`, `Network.bernExp_crossing_le`) and its form for the sources
(`Network.bernProb_source_mul_le`, `Network.bernExp_crossing_source_le`, §9.2), zero covariance
(`BernoulliCube.bernCov_indicator_eq_zero_iff`), the common pivotal edge
(`Network.IsBond.exists_isCrossing_of_isPivotal_between`), joint pivotality
(`Network.IsBond.isPivotal_and_isPivotal_iff`,
`Network.IsBond.sum_mul_bernProb_isPivotal_and_isPivotal`), and independence for $`\varepsilon = 0`$
(`Network.IsBond.bernProb_inter_of_bernProb_isCrossing_eq_zero`, §9.3), the bound
$`v \le 2^{m - 1} \varepsilon`$ (`Network.IsBond.bernCov_le_two_pow_sub_one_mul`, §9.4), oriented
deletion (`Network.IsBond.orientedDeletion_left`, `Network.IsBond.orientedDeletion`), the shared
segment (`Network.IsBond.sharedSegment_crossing`, `Network.IsBond.sharedSegment_cov`), separated
essentialities (`Network.IsBond.separatedEssentiality`), and two-terminal saturation
(`Network.twoTerminalSaturation_le`, §9.5), the bound by one terminal
(`Network.bernCov_conn_le_one_terminal`, `Network.bernCov_conn_le_entropyCap_min`, §9.6), and the
exact laws of the doubled ladder and the failure of every bound $`v \le K \varepsilon`$
(`DoubledLadder.fourCov_law`, `exists_mem_bondLaws_mul_crossProb_lt_fourCov`, §9.8), and two edges
of the random-cluster model (`Network.IsBond.rcCov_addTwo`, `Network.forall_rcCov_open_nonpos_iff`,
§9.10).

### 9.10 The random-cluster model

Module `FourPoint/RandomCluster`.

Let $`G`$ be a finite bond network, $`q \ge 0`$, and $`u_e \ge 0`$ weights of its edges. The
random-cluster model gives the configuration $`\omega`$ a probability proportional to
$`q^{\mathrm{cyc}(\omega)} \prod_{\omega(e) = 1} u_e`$, where $`\mathrm{cyc}(\omega)`$ is the number
of independent cycles of $`\omega`$ (`Network.numCycles`, `Network.rcWeight`). For $`q = 1`$ the
edges are independent. Let $`Z_G`$ be the sum of the weights (`Network.rcPartition`), and let
$`v_G`$ be the covariance of $`\{a \leftrightarrow b\}`$ and $`\{c \leftrightarrow d\}`$ and
$`\varepsilon_G`$ the probability of a crossing in this model (`Network.rcCov`, `Network.rcExp`).

**Theorem (`Network.IsBond.rcCov_addTwo`).** Add to $`G`$ an edge $`f_1`$ between $`a`$ and $`b`$
with the weight $`u_1`$ and an edge $`f_2`$ between $`c`$ and $`d`$ with the weight $`u_2`$, and
call the new network $`H`$. Then

```math
\mathop{\mathrm{Cov}}\nolimits_H(f_1 \text{ open}, f_2 \text{ open}) = \frac{u_1 u_2 (1 - q)}{(Z_H / Z_G)^2} \bigl((1 - q)\, v_G - \varepsilon_G\bigr).
```

*Proof.* A new open edge multiplies the weight by its $`u`$, and by another factor $`q`$ if its ends
are already joined. The ends of $`f_2`$ are joined after the addition of $`f_1`$ if they were joined
before or if the configuration is a crossing (§9.2). So the sums over the four states of $`f_1`$ and
$`f_2`$ are known, and the covariance is $`(z_{11} z_{00} - z_{10} z_{01}) / Z_H^2`$. $`\square`$

**Corollary (`Network.forall_rcCov_open_nonpos_iff`).** For $`0 \le q < 1`$ the following two
statements are equivalent: in the random-cluster model with positive weights on every finite graph,
no two different edges are positively correlated; and $`(1 - q)\, v_G \le \varepsilon_G`$ for every
finite graph $`G`$, all positive weights, and all vertices $`a, b, c, d`$.

The first statement is conjectured for all $`q < 1`$; the library does not decide it.

## 10. Computability, Undecidability, and Definability

This chapter asks what an algorithm can decide about the sets of laws of terminal partitions, and
how complicated these sets are. Its theorems on finite networks are of four kinds.

- **Computability.** For every class of networks, the integer polynomials in the masses that are
  negative at some law form a computably enumerable set. On a computably compact set of laws the
  minimum of a polynomial is a computable real, positivity is computably enumerable, and one
  algorithm decides nonnegativity for all polynomials whose minimum is not $`0`$. The laws of
  networks with at most $`N`$ random hyperedges approximate every law in the closures of the law
  spaces of $`n`$ terminals within $`C_n N^{-\beta}`$, and these closures are computably compact,
  uniformly in $`n`$. Both rest on the bounds for influences of §11.
- **Undecidability at a fixed number of terminals.** Explicit algorithms turn an equation $`P = 0`$
  into an inequality between the masses that is violated exactly if $`P`$ has a zero in positive
  integers. So for bond networks without edges between hidden vertices nonnegativity of polynomials
  of a fixed degree is undecidable from $`36`$ terminals on, and nonnegativity of the forms
  $`\sum_j L_j^2 - Z^2`$ and feasibility of linear systems from $`551`$ terminals on. For site
  percolation the same holds from $`2821`$ and from $`5256`$ terminals on. For all bond networks,
  nonnegativity of polynomials of a fixed degree is undecidable from $`9`$ terminals on (§10.19).
  On the anchor face of eight terminals, a face of the bond laws, the same holds already from
  $`8`$ terminals; for unrestricted bond laws on $`3`$ to $`8`$ terminals the question is open. For
  the matrices of pair connection probabilities of bond networks the same holds from $`6451`$
  terminals on, and for site networks from $`276009`$ terminals on (§10.20).
- **Decidability.** Nonnegativity is decidable for polynomials of degree one, for the laws of one
  network, for hub networks with a bounded number of hidden vertices, for the site laws of three
  terminals, and for marked points on the line $`\mathbb Z`$. Affine and homogeneous inequalities
  in strictly increasing pairs are decidable on every class of laws that contains the bond
  laws and lies in the simplex (§10.8).
- **Definability.** No set between the laws of a class and their closure is semialgebraic: for bond
  networks from $`3`$ terminals on, for bond networks without edges between hidden vertices from
  $`4`$ on, for the pair matrices of bond networks from $`4`$ terminals on, and for site percolation
  from $`36`$ terminals on (§10.11). The site laws of three terminals are semialgebraic. The
  positive integers are definable without parameters from the laws, from $`8`$ terminals on for
  bond laws (§10.19) and from $`36`$ terminals on for site laws (§10.11); validity of formulas in
  these expansions of the real field is then not decidable. For a set $`Z`$ of partitions, every
  law of a network that gives mass $`0`$ to $`Z`$ is joined to a point mass by a path of laws of the
  same class that give mass $`0`$ to $`Z`$.

Sections 10.12–10.18 are about lattices. There the graph is fixed and the marked sites move. Let
$`d \ge 2`$. On $`\mathbb Z^d`$ the polynomial inequalities between the connection probabilities
$`\tau_p(x_i, x_j)`$ that hold for all positions of the sites are undecidable in three forms. For
every set $`I`$ of biases that meets $`(0, p_c)`$, validity at all biases of $`I`$ is not decidable,
and at a fixed number of sites and a fixed degree it is not computably enumerable (§10.12, the
full-range test). At one fixed positive subcritical bias, violation is c.e.-hard for arbitrary
equations, with $`10`$, $`11`$ or $`12`$ labels in the plane, in dimension three and in higher
dimensions; the computable reduction may depend on the bias (§10.17). The uniform reduction
of §10.18 works on any $`I\subseteq [0,p_c]`$ meeting $`(0,p_c)`$. Its polynomial is always
valid at zero; validity on all of $`I`$ is equivalent to absence of a positive integer root.
With nine unknowns it uses $`24`$ labels in the plane and $`77`$ in dimension three. On the
line the inequalities are decidable unless the bias itself may occur in them.

**Where the thresholds come from.** The thresholds are counts of terminals in constructions that
represent an equation by *registers*, groups of terminals from whose law a positive integer can be
read off. They rest on what `Mrdp` proves: Jones's representation of computably enumerable
sets with nine unknowns (`Mrdp.Jones.jonesNineUnknowns`), and the universal pairs $`(58, 4)`$ and
$`(14, 226572)`$ of numbers of unknowns and degrees (`Mrdp.Jones.jonesUniversalPair`,
`Mrdp.Jones.fourteenUnknownsPair`).

| Laws | Terminals of a register | Polynomials | Quadratic forms |
|---|---|---|---|
| hub laws | $`4`$ | $`36 = 9 \cdot 4`$ | $`551 = 58 \cdot (4 + 5) + 29`$ |
| site laws | $`312`$ | $`2821 = 9 \cdot (312 + 1) + 4`$ | $`5256 = 14 \cdot (312 + 53) + 146`$ |

The other terminals are a root and leaves, whose connections to the root represent the other numbers
of the construction. A sharper universal pair would give smaller thresholds in the last column by
the same constructions. The quadratic thresholds also apply to the program reductions.

Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapters 32–36), which also lists what is not formalized. Besides Mathlib's
computability theory (`Primrec`, `Computable`, `Partrec`, `REPred`, `ComputablePred`, and many-one
reductions $`\le_0`$), the chapter uses computable reals of `ComputableAnalysis`
(`ComputableRealOn`), semialgebraic sets and the decision procedure for the real field of
`Tarski`, Jones's theorems of `Mrdp`, the syntax of polynomials and linear forms, rational
vectors, total variation, and association on the closure of the finite image laws of
`PosetLaws`, and the paths of biases and readings of disjoint coordinates of
`BernoulliCube` (its section 19).

**Setting.** Module `Undecidability/Defs`. Laws on the terminals $`T`$ are vectors
$`\mu : \mathrm{Setoid}\,T \to \mathbb R`$, and $`\Pi_n`$ is the set of partitions of `Fin n`. Besides
the classes of Chapter 3, $`\mathcal P_T`$ (`bondLaws T`), $`K_T`$ (`bondClosure T`), $`\mathcal S_T`$
(`hyperLaws T`, equal to `siteLaws T`), and $`\mathcal S^{(k)}_T`$ (`rankLaws T k`, hyperedges of at
most $`k`$ members; $`k = 2`$ gives $`\mathcal P_T`$), the chapter uses:

- $`\mathcal P^{\mathrm{hub}}_T`$ (`hubLaws T`): the laws of bond networks on
  $`T \oplus \mathrm{Fin}\,h`$ in which every edge has at most one hidden member, so that no edge
  joins two hidden vertices; edges between terminals are allowed. They are bond laws
  (`hubLaws_subset_bondLaws`).
- $`\mathcal Q^{(k)}_N`$ (`randomRankLaws T k N`) and $`\mathcal Q_N`$ (`randomHyperLaws T N`): the laws
  of networks with at most $`N`$ random hyperedges (`randomEdges`, §9), with or without the bound $`k`$
  on the size of the hyperedges. They grow with $`N`$ (`randomRankLaws_mono`, `randomHyperLaws_mono`)
  and lie in the classes (`randomRankLaws_subset_rankLaws`, `randomHyperLaws_subset_hyperLaws`).

Instances of decision problems are syntax, so that they can be computed with. Polynomials and linear
forms are those of `PosetLaws` (namespace `PosetLaws`); `PolyListOps` supplies operations
on the syntax, and `NineUnknowns` the computable reduction to nine unknowns.

- `PolyList P` is an integer polynomial in the variables $`P`$, a list of monomials, each an integer
  coefficient and the list of its factors with multiplicity. Its value at a vector
  $`\mu : P \to R`$, for any commutative ring $`R`$, is `PolyList.eval`, and its degree, the largest
  number of factors of a monomial, is `PolyList.degree` (`PolyList.degree_le_iff`).
  `PolyList.HasPosRoot` says that a polynomial in the unknowns $`0, 1, \dots`$ has a zero in positive
  integers.
- `LinForm P` is an integer linear form, a list of terms $`c\,\mu(a)`$ (`LinForm.eval`); constants are
  multiples of the total mass $`\sum_a \mu(a)`$. For a pair $`e = (L, Z)`$ of a list of forms and a
  form, `oneNegSquare e μ` is $`\sum_j L_j(\mu)^2 - Z(\mu)^2`$. A `LinSystem P` is a list of
  equalities $`L = 0`$, a list of weak inequalities $`L \ge 0`$, and one strict inequality $`S > 0`$, and
  `LinSystem.Feasible s X` says that some vector of $`X`$ satisfies it.
- The partitions of `Fin n` are encoded by a scoped instance `Primcodable (Setoid (Fin n))`
  (`Percolation.Codes`), and also by the number $`c(\pi) = \sum_{i \sim_\pi j} 2^{n i + j}`$, a sum
  over ordered pairs, $`i = j`$ included (`partitionCode`). This is one rule for every $`n`$, so that
  one algorithm can read the partitions of all `Fin n`. A rational vector $`q`$ on $`\mathbb N`$ is read
  on the partitions as $`\pi \mapsto q(c(\pi))`$ (`RatVec.onPartitions`).
- A set $`K`$ of vectors on a finite type is *computably compact* (`IsComputablyCompact`) if it is
  compact and a computable function lists, for each $`j`$, finitely many rational vectors of $`K`$, the
  $`j`$-th *net*, such that every vector of $`K`$ is within total variation $`1/(j + 1)`$ of one of them.
  Total variation is half the $`\ell^1`$ distance (`PosetLaws.Laws.tvDist`). The nets lie in $`K`$,
  so this is stronger than approximation of $`K`$ by arbitrary finite lists of rational vectors.

For a law $`\mu`$ on the partitions of $`T`$, $`P_B`$ (`blockProb μ B`) is the probability that the
terminals of $`B`$ lie in one block, so $`P_{\{i, j\}}`$ is the connection probability $`P_{ij}`$
(`blockProb_pair`), and $`C_{ab,cd}`$ (`pairCov μ a b c d`) is the covariance of $`\{a \sim b\}`$ and
$`\{c \sim d\}`$. For a colouring $`g : T \to G`$ of the terminals, `leakage g μ` is the probability
that some block meets two colours, and `groupProduct g ν` is the law of independent partitions of
the colour classes with the laws $`\nu_\gamma`$. `IsSemialgebraicSet R s` says that a set of vectors
on a finite type is $`R`$-semialgebraic (§10.8).

### 10.1 Codes and exact evaluation

Modules `Undecidability/Codes`, `Undecidability/Enumeration/NetCode`, and
`Undecidability/Enumeration/GridLaws`, with the modules `ComputableAnalysis/Computability/Rat/Arith`
of `ComputableAnalysis` and `PosetLaws/Syntax/PolyList` of `PosetLaws`.

An algorithm handles rational vectors and finite networks, not real laws. This section turns both
into data.

**Theorem (`partitionCode_injective`, `partitionCode_inj`).** Different partitions of `Fin n` have
different codes.

*Proof.* Different pairs $`(i, j)`$ have different exponents $`n i + j`$ (`injective_pairExponent`), and
a sum of distinct powers of two determines its exponents (`partitionCode_eq_sum`, with Mathlib's
`Nat.bitIndices`). $`\square`$

Read along the code (`RatVec.comap`), a rational vector $`q`$ on $`\mathbb N`$ becomes the vector
$`\pi \mapsto q(c(\pi))`$ on $`\Pi_n`$ (`RatVec.toFun_comap_partitionCode`). Here `RatVec.comap` of
`PosetLaws` reads a rational vector on $`\mathbb N`$ along any map of a finite type to
$`\mathbb N`$; it is primitive recursive in $`q`$ (`primrec_ratVec_comap`), since every function on a
finite type is (Mathlib's `Primrec.dom_finite`).

**Exact values.** The value of a polynomial at a rational vector is computed in $`\mathbb Q`$. It is
equal to the real value (`PolyList.cast_eval_toRatFun`) and primitive recursive in the polynomial and
the vector (`PolyList.primrec₂_eval_toRatFun`). Polynomials are continuous in the masses
(`PolyList.continuous_eval`).

**Networks as data.** A network on $`\mathrm{Fin}\,n \oplus \mathrm{Fin}\,h`$ with the hyperedges
$`\mathrm{Fin}\,m`$ is a list of member lists of vertex numbers, the terminals $`0, \dots, n - 1`$ first
and the hidden vertices $`n, \dots, n + h - 1`$ after them (`NetCode.ofMemberLists`,
`NetCode.decode`). A configuration is a number $`x < 2^m`$ whose bit $`e`$ opens the hyperedge $`e`$
(`NetCode.config`).

- *Exploration.* One round appends to a list $`S`$ the members of the open hyperedges that meet $`S`$
  (`NetCode.reachStep`). After decoding it is a round of `Network.step`
  (`NetCode.decode_reachStep`), so $`n + h`$ rounds from a terminal give its executable cluster
  (`NetCode.decode_reach`), which is its cluster (`Network.clusterExec_eq_cluster`, §2.5):
  exploration from $`i`$ finds $`j`$ exactly when $`i`$ and $`j`$ are joined (`NetCode.mem_reach_iff`). So
  the number $`\sum_{i, j < n,\ j \in \mathrm{reach}(i)} 2^{n i + j}`$ (`NetCode.configCode`) is the
  code of the terminal partition of $`x`$ (`NetCode.configCode_eq`).
- *Weights.* Fix $`G \in \mathbb N`$ and numerators $`a_e \in \{0, \dots, G + 1\}`$, and let
  $`w(x) = \prod_e w_e(x)`$ with $`w_e(x) = a_e`$ if $`e`$ is open and $`G + 1 - a_e`$ if it is closed
  (`NetCode.configWeight`). Then $`w(x)/(G + 1)^m`$ is the probability of $`x`$ at the biases
  $`a_e/(G + 1)`$ (`NetCode.configWeight_div`).

**Theorem (`NetCode.onPartitions_gridVec`).** The rational vector on $`\mathbb N`$ that puts the
weight $`w(x)`$ at the code of the partition of $`x`$, for every $`x < 2^m`$, over the denominator
$`(G + 1)^m`$ (`NetCode.gridVec`), is, read on the partitions of `Fin n`, the law of the network at
the biases $`a_e/(G + 1)`$.

**Theorem (`exists_network_of_mem_gridLaws`, `exists_mem_gridLaws`, `primrec_gridLaws`).** The
list `gridLaws (n, k, h, m, G)` holds exactly the laws, read through the codes, of the networks on
$`\mathrm{Fin}\,n \oplus \mathrm{Fin}\,h`$ with $`m`$ hyperedges of at most $`k`$ members at biases
$`a_e/(G + 1)`$, $`a_e \le G + 1`$, and it is primitive recursive in $`(n, k, h, m, G)`$.

The listed vectors are laws of the classes (`onPartitions_mem_rankLaws_of_mem_gridLaws`, with
`isBias_natCast_div`). The member lists range over all lists of at most $`k`$ numbers below $`n + h`$
(`NetCode.memberLists`); a repeated member does no harm, since a hyperedge is the set of its members.
The same holds for the networks whose member lists come from any given finite list
(`NetCode.gridLawsOn`, `NetCode.exists_of_mem_gridLawsOn`, `NetCode.exists_mem_gridLawsOn`), for
instance for the bond networks without an edge between two hidden vertices
(`NetCode.hubMemberLists`).

### 10.2 Violation and the consequences of computable compactness

Modules `Undecidability/Enumeration/DenseSequence`, `Undecidability/Enumeration/Violation`,
`Undecidability/Compactness/Consequences`, and `Undecidability/Compactness/Uniform`.

**Theorem (violations can be listed; `rePred_exists_mem_closure_eval_neg_of_dense`).** Let one
algorithm print, for every instance $`a`$, rational vectors of a set $`V_a`$ of real vectors that are
dense in $`V_a`$. Then the pairs of an instance $`a`$ and an integer polynomial that is negative at some
point of $`\overline{V_a}`$ form a computably enumerable set.

*Proof.* The set $`\{\mu : Q(\mu) < 0\}`$ is open. So $`Q`$ is negative somewhere on
$`\overline{V_a}`$ exactly when it is negative at a listed vector (`forall_nonneg_tfae_of_dense`), and
there its sign is computed exactly in $`\mathbb Q`$ (§10.1). $`\square`$

**Networks.** The law of a network is continuous in the biases (`Network.continuous_termLaw`, §3.1),
so an open set that contains the law of a network at the biases $`p`$ contains its law at some biases
$`a_e/(G + 1)`$ with $`a_e \le G + 1`$ (`Network.exists_grid_termLaw_mem`). Let $`\mathcal G`$ be a
decidable set of networks without probabilities, given by member lists, and let `classLaws n 𝒢` be
the set of the laws that arise when the hyperedges of its members get any probabilities.

**Theorem (`exists_computable_dense_classLaws`,
`rePred_exists_mem_closure_classLaws_eval_neg`).** If $`\mathcal G`$ has a law, some algorithm prints
an infinite sequence of rational laws of $`\mathcal G`$ that is dense in the set of all its laws. In
any case the integer polynomials that are negative at some limit of laws of $`\mathcal G`$, or
equivalently at some law of $`\mathcal G`$, form a computably enumerable set.

*Proof.* The sequence consists of the laws at the biases $`a_e/(G + 1)`$, which §10.1 computes.
$`\square`$

The classes of this chapter are of this kind (`rankLaws_eq_classLaws`, `hyperLaws_eq_classLaws`,
`hubLaws_eq_classLaws`): for the hub laws the condition is that every hyperedge has at most two
members and at most one hidden member.

**Theorem (`rePred_exists_mem_closure_rankLaws_eval_neg`,
`rePred_exists_mem_closure_hyperLaws_eval_neg`, `rePred_exists_mem_hubLaws_eval_neg`,
`rePred_exists_mem_siteLaws_eval_neg`).** For every $`n`$, the integer polynomials in the masses that
are negative at some law form a computably enumerable set: for the closure of $`\mathcal S^{(k)}_n`$,
for every $`k`$ (with $`k = 2`$ this is $`K_n`$), for $`\mathcal S_n`$ and $`\overline{\mathcal S}_n`$, and
for $`\mathcal P^{\mathrm{hub}}_n`$. The degree of a polynomial is primitive recursive
(`PolyList.primrec_degree`), so the same holds for the polynomials of degree at most $`D`$.

For the laws of increasing functions of independent bits with values in a finite ordered set, with a
code of this set as input, such a sequence exists as well
(`exists_computable_dense_finiteImageLaws`).

**Computably compact sets.** Let $`K`$ be a computably compact set of vectors on a finite type.

- *The exterior.* For closed $`K`$, a vector $`x`$ lies outside $`K`$ exactly when at some accuracy $`j`$
  every vector $`r`$ of the $`j`$-th net has $`d_{TV}(x, r) > 1/(j + 1)`$
  (`IsComputablyCompact.notMem_iff_exists_forall_lt`). For rational $`x`$ this is an exact test in
  $`\mathbb Q`$ (`RatVec.tvDistRat`, `RatVec.cast_tvDistRat`, `RatVec.primrec₂_tvDistRat`, module
  `PosetLaws/Undecidability/Compactness/RationalTest` of `PosetLaws`).
- *Bounded entries.* The entries of every vector of $`K`$ are at most $`B`$ in absolute value, where $`B`$
  is $`2`$ plus the largest absolute value of an entry of the net with index $`0`$ (`entryBound`,
  `IsComputablyCompact.abs_le_entryBound_net`).
- *A Lipschitz bound.* For vectors with entries at most $`B \ge 1`$ in absolute value, a polynomial
  $`Q`$ of degree $`d`$ whose coefficients have the sum $`\lVert Q \rVert_1`$ of absolute values
  satisfies $`\lvert Q(x) - Q(y) \rvert \le \mathrm{Lip}_B(Q) \max_a \lvert x_a - y_a \rvert`$ with
  $`\mathrm{Lip}_B(Q) = \lVert Q \rVert_1\, d\, B^{d - 1}`$ (`PolyList.lipBound`,
  `PolyList.abs_eval_sub_eval_le`). The largest coordinate difference is at most
  $`2\, d_{TV}(x, y)`$.

**Theorem (`IsComputablyCompact.rePred_notMem`, `IsComputablyCompact.computableRealOn_sInf`,
`IsComputablyCompact.rePred_forall_pos`, `IsComputablyCompact.rePred_exists_neg`,
`IsComputablyCompact.exists_partrec_decide_nonneg`).** Let $`K`$ be a computably compact set of
vectors on a finite type. Then

1. the rational vectors outside $`K`$ form a computably enumerable set;
2. $`\min_K Q`$ is a computable real, uniformly in the integer polynomial $`Q`$;
3. the polynomials positive on $`K`$ form a computably enumerable set, and so do the polynomials that
   are negative somewhere on $`K`$;
4. one partial computable function decides $`Q \ge 0`$ on $`K`$ for every $`Q`$ with $`\min_K Q \ne 0`$.

*Proof.* (2) Let $`u_j`$ be the least value of $`Q`$ on the $`j`$-th net (`Rat.listMin` of
`ComputableAnalysis`). Then
$`u_j - 2\,\mathrm{Lip}_B(Q)/(j + 1) \le \min_K Q \le u_j`$ (`sInf_eval_mem_Icc_listMin`). Both bounds
are computable, and their gap tends to $`0`$, so the minimum is a computable real
(`computableRealOn_of_mem_Icc_listMin`). (3) A strict comparison of a computable real with $`0`$ is
computably enumerable, and on a compact set a continuous function is negative somewhere exactly when
its minimum is negative. (4) The sign of a computable real is computable where the real is not $`0`$
(`ComputableRealOn.exists_partrec_decide_nonneg`). $`\square`$

For $`K = \varnothing`$ every net is empty and $`\min_K Q`$ is read as $`\inf \varnothing = 0`$.

**One algorithm for all numbers of terminals.** The same holds uniformly for a family of nonempty
compact sets $`K_a`$ of vectors with entries in $`[-1, 1]`$, on finite types whose elements are
numbered, if one algorithm computes their nets from the instance $`a`$ (`IsUniformlyComputablyCompact`;
`IsUniformlyComputablyCompact.exists_computableRealOn_sInf`,
`IsUniformlyComputablyCompact.rePred_exists_neg`,
`IsUniformlyComputablyCompact.rePred_forall_pos`,
`IsUniformlyComputablyCompact.exists_partrec_decide_nonneg`). §10.3 shows that the closures of the
law spaces are of this kind, with $`(n, k)`$ or $`n`$ as the instance
(`isUniformlyComputablyCompact_rankLaws`, `isUniformlyComputablyCompact_hyperLaws`), and so are the
closures of the laws of increasing functions of independent bits with values in a finite ordered set,
with a code of this set as the instance (`isUniformlyComputablyCompact_imageLaws`).

### 10.3 Approximation and computable compactness

Modules `Compactness/Shape`, `Compactness/Shapes`, `Compactness/Removal`, `Compactness/Rate`,
`Compactness/Approximation`, `Compactness/Net`, `Compactness/ExplicitNet`, and
`Compactness/ExplicitLaws` of `Undecidability`, with `Law/BiasSlope` (§3.1) and
`Tools/Analysis/SqInfDist`.

The two results of this section are Theorem 6.1, parts 3 and 1, of the catalog. Both start from a
bound on the influences of a connection (§11): the approximation at a power rate from the power
saving (§11.6), and the computable nets from the explicit influence bound (§11.4) alone.

**Influence bounds.** For terminals $`T`$ and a function $`M`$ on $`\mathbb N`$,
`WeightedInfluenceBound T M` says that in every network on $`T \oplus \mathrm{Fin}\,h`$ with
$`p \in [0, 1]^E`$ and $`m`$ random hyperedges, for all terminals $`x, y`$,

```math
\sum_i r_i\, I_i^{xy} \le M(m), \qquad r_i = \min(p_i, 1 - p_i),
```

where $`I_i^{xy}`$ is the influence of the hyperedge $`i`$ on $`\{x \leftrightarrow y\}`$. It holds with
$`M(m) = \tfrac34\, m^{1/2 - 10^{-30}}`$ for every finite $`T`$ (`weightedInfluenceBound_three_quarters`,
from §11.6).

**Shapes.** A hyperedge is *sure* if its probability is $`1`$. The *shape* of a network
(`Network.shape`) contracts the sure clusters (`Network.sureConn`): a sure cluster with a terminal
becomes one of its terminals, and any other sure cluster becomes the set of random hyperedges that
meet it (`Network.sureTrace`, `Network.shapeVertex`), so twin clusters merge. Every terminal is tied
to its new vertex by a sure bond, and the hyperedges of probability $`0`$ or $`1`$ lose their members.

**Theorem (`Network.termPartition_shape`, `Network.termLaw_shape`).** In every configuration that
opens the hyperedges of probability $`1`$ and closes those of probability $`0`$, the shape has the same
terminal partition as the network. Hence it has the same law.

The shape has at most $`2^N`$ hidden vertices when $`N`$ hyperedges are random, and at most
$`\lvert T \rvert - 1`$ of its sure bonds have two ends (`Network.card_shapeVertex_inl_ne_le`).
Hyperedges with at most one member may be dropped (`Network.termLaw_comp_of_card_le_one`). So:

**Theorem (normal form; `Network.exists_termLaw_eq_sure`, `exists_network_of_mem_randomRankLaws`,
`exists_network_of_mem_randomHyperLaws`).** A law with at most $`N`$ random hyperedges is the law of a
network with at most $`2^N`$ hidden vertices, at most $`N`$ random hyperedges, at most
$`\lvert T \rvert - 1`$ sure ones, and no others. If the hyperedges of the given network have at most
$`k`$ members, so do those of the new one.

After adding hyperedges without members (`Network.exists_termLaw_eq_fin_of_card_le`) one may
prescribe their number $`M \ge N + \lvert T \rvert`$ (`exists_shape_of_mem_randomRankLaws`).

Consequently $`\mathcal Q_N = \mathcal Q^{(\lvert T \rvert + 2^N)}_N`$
(`randomHyperLaws_eq_randomRankLaws`), and $`\mathcal Q^{(k)}_N`$ and $`\mathcal Q_N`$ are compact, as
finite unions, over the shapes, of continuous images of cubes of biases (`isCompact_randomRankLaws`,
`isCompact_randomHyperLaws`).

**Removal of one random hyperedge.** The law is affine in the probability of each hyperedge,
$`\nu(p_i \mapsto s) = \nu(p_i \mapsto 0) + s\,\Delta_i`$
(`Network.termLaw_update_eq_add_smul_lawDiff`), with the slope $`\Delta_i`$, the law with $`i`$ open
minus the law with $`i`$ closed (`Network.lawDiff`, `Network.lawDiff_eq_sub`, §3.1). The partition
changes with the state of $`i`$ only if $`i`$ is pivotal for some pair of terminals
(`Network.bernProb_termPartition_update_ne_le`), so

```math
\lVert \Delta_i \rVert_2 \le \sqrt2 \sum_{\lbrace x, y \rbrace} I_i^{xy},
```

where the sum runs over the pairs of different terminals (`Network.sum_sq_lawDiff_le`). Let
$`d_m(z)^2`$ be the least squared Euclidean distance
$`\sum_\pi (\nu_\pi - z_\pi)^2`$ from $`z`$ to a law $`\nu \in \mathcal Q^{(k)}_m`$ (`sqInfDist`, module
`Tools/Analysis/SqInfDist`); on a nonempty compact set it is attained (`exists_sqInfDist_eq`). Let
$`\nu`$ be a law of $`\mathcal Q^{(k)}_{m + 1}`$ nearest to $`z`$; we may assume that its network has
exactly $`m + 1`$ random hyperedges. Along the segment of $`p_i \in (0, 1)`$ the squared distance has an
inner minimum, so moving $`p_i`$ to the nearer end point costs exactly
$`r_i^2 \lVert \Delta_i \rVert_2^2`$ (`sum_sq_eq_of_isMinOn_segment`, `sqInfDist_le_of_segment`) and
leaves at most $`m`$ random hyperedges. The **minimum** over $`i`$ of $`r_i \lVert \Delta_i \rVert_2`$ is
at most the **average**, and the influence bound controls the average:

**Theorem (`WeightedInfluenceBound.sqInfDist_randomRankLaws_le_choose`,
`WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_choose`).** Let $`M`$ bound the weighted
influences, and let $`n = \lvert T \rvert`$. Then

```math
d_m(z)^2 \le d_{m+1}(z)^2 + 2 \binom n2^2 \Bigl(\frac{M(m + 1)}{m + 1}\Bigr)^2,
```

and the same for $`\mathcal Q_m`$.

The average of the squares in place of the square of the average would not be summable for
$`M(m) = C m^\gamma`$.

**Theorem (`WeightedInfluenceBound.sqInfDist_randomRankLaws_le_tsum`,
`WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_tsum`,
`WeightedInfluenceBound.sqInfDist_randomRankLaws_le_rpow`,
`WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_rpow`).** Let $`z`$ lie in the closure of
$`\mathcal S^{(k)}_T`$. If $`\sum_m (M(m)/m)^2`$ converges, then
$`d_N(z)^2 \le 2 \binom n2^2 \sum_{m > N} (M(m)/m)^2`$. In particular, for
$`M(m) = C m^\gamma`$ with $`\gamma < \tfrac12`$ and $`N \ge 1`$

```math
d_N(z)^2 \le \frac{2 \binom n2^2\, C^2}{1 - 2\gamma}\, N^{2\gamma - 1}.
```

The same holds for the closure of $`\mathcal S_T`$ and $`\mathcal Q_N`$.

*Proof.* The number $`d_m(z)`$ takes arbitrarily small values, because every law of the class has
finitely many random hyperedges (`exists_sqInfDist_randomRankLaws_lt`,
`exists_sqInfDist_randomHyperLaws_lt`). So the steps beyond $`N`$ add up
(`le_tsum_ite_of_step_of_frequently_lt`). For the power use
$`\sum_{m > N} m^{2\gamma - 2} \le N^{2\gamma - 1}/(1 - 2\gamma)`$ (`tsum_ite_rpow_le`). $`\square`$

**Theorem (`exists_rank_network_dist_le`, `exists_network_dist_le`).** Let $`z`$ be a limit of laws of
networks with $`n`$ terminals, and let $`N \ge 1`$. Some network with at most $`N`$ random hyperedges, at
most $`n - 1`$ sure ones, no others, and at most $`2^N`$ hidden vertices has a law within Euclidean
distance

```math
\frac{3 \cdot 10^{15}}4 \binom n2\, N^{-10^{-30}}
```

of $`z`$. If $`z`$ is a limit of laws of networks with hyperedges of at most $`k`$ members, for instance
of bond networks ($`k = 2`$), then the network can be chosen of this kind.

*Proof.* This is the last theorem for $`C = \tfrac34`$ and $`\gamma = \tfrac12 - 10^{-30}`$, with the
normal form of the nearest law. $`\square`$

**Theorem (`exists_tvDist_le_rpow`).** There is $`\beta > 0`$ such that for every number $`n`$ of
terminals some $`C_n`$ bounds the total variation distance from every law of the closure of
$`\mathcal S^{(k)}_n`$, for every $`k`$, and of $`\overline{\mathcal S}_n`$ to the laws with at most $`N`$
random hyperedges by $`C_n N^{-\beta}`$.

Since $`d_{TV} \le \tfrac12 \sqrt{\lvert \Pi_n \rvert}\, d_2`$, the proof gives $`\beta = 10^{-30}`$ and
$`C_n = \tfrac{3 \cdot 10^{15}}8 \sqrt{\lvert \Pi_n \rvert} \binom n2`$; the statement does not name
them. With the first theorem of §11.6 in place of the bound without a constant the same argument
would give a larger $`\beta`$ and a much larger $`C_n`$.

**Nets of a given size.** A law of the closure is first approximated by a law with at most $`N`$
random hyperedges, and then the probabilities of its shape are rounded to a grid. Each step may cost
$`\tfrac{1}{2 (j + 1)}`$ in total variation.

- *Approximation.* By the theorem on the sum of the steps some law with at most $`N`$ random
  hyperedges has a squared distance of at most $`4 n^4 \sum_{m > N} (M(m)/m)^2`$
  (`WeightedInfluenceBound.exists_mem_randomRankLaws_sum_sq_le`,
  `WeightedInfluenceBound.exists_mem_randomHyperLaws_sum_sq_le`). Since $`\lvert \Pi_n \rvert \le 2^{n^2}`$
  (`Setoid.natCard_le_two_pow`), a squared distance $`S`$ with $`2^{n^2} S \le (j + 1)^{-2}`$ gives
  total variation at most $`\tfrac{1}{2 (j + 1)}`$ (`tvDist_le_one_div_of_sum_sq_le`).
- *Rounding.* The law of a network is Lipschitz in the probabilities,
  $`d_{TV} \le \sum_e \lvert p_e - p'_e \rvert`$ (`Network.tvDist_termLaw_le`). So rounding the
  probabilities of a shape on $`\mathrm{Fin}\,n \oplus \mathrm{Fin}\,2^N`$ with $`N + n`$ hyperedges to
  multiples of $`1/(G + 1)`$, $`G = 2 (j + 1)(N + n)`$, costs at most $`\tfrac{1}{2 (j + 1)}`$
  (`Network.exists_grid_tvDist_le`, `exists_grid_of_mem_randomRankLaws`).

For a size function $`N(n, j)`$ the nets `rankNetOfSize N (n, k, j)` and `hyperNetOfSize N (n, j)` are
the lists `gridLaws` of §10.1 for these sizes; they are computable when $`N`$ is
(`computable_rankNetOfSize`, `computable_hyperNetOfSize`), and they cover the closures within
$`1/(j + 1)`$ when the tail beyond $`N(n, j)`$ is small (`exists_mem_rankNetOfSize_tvDist_le`,
`exists_mem_hyperNetOfSize_tvDist_le`).

**Theorem (`lawSpacesComputablyCompact_of_tail`, `lawSpacesComputablyCompact_of_le_div_log`).** If
$`M`$ bounds the weighted influences for every number of terminals, $`\sum_m (M(m)/m)^2`$ converges, and
a computable $`N(n, j)`$ makes $`2^{n^2}\, 4 n^4 \sum_{m > N(n, j)} (M(m)/m)^2 \le (j + 1)^{-2}`$, then
the closures of the law spaces are uniformly computably compact. If the tail beyond $`2^{32 B}`$ is at
most $`c / \log B`$ for all $`B \ge b_0`$, the tower $`N(n, j) = 2^{32 B}`$ with
$`B = b_0 + 2^{8 c n^4 2^{n^2} (j + 1)^2}`$ is such a size (`explicitNetScale`, `explicitNetSize`,
`primrec_explicitNetSize`, `two_pow_mul_tsum_ite_explicitNetSize_le`).

**Theorem (`lawSpacesComputablyCompact`; `LawSpacesComputablyCompact`).** The closures of the law
spaces are uniformly computably compact.

*Proof.* The explicit influence bound (§11.4) bounds the weighted influences by
$`M(m) = \tfrac{1}{2}\, \mathtt{explicitInfluence}(m)`$. The series $`\sum_m (M(m)/m)^2`$ converges, and
its tail beyond $`2^{32 B}`$ is at most $`2250000 / \log B`$ for $`B \ge 3`$
(`summable_explicitInfluence_div_two_div_sq`, `tsum_ite_explicitInfluence_div_two_div_sq_le`). So
the previous theorem applies with $`b_0 = 3`$ and $`c = 2250000`$. $`\square`$

The power saving is not used.

For a fixed number of terminals the closures are compact, as closures of sets of laws of hyperedge
networks (`isCompact_closure_of_subset_hyperLaws`), and the uniform nets, read through
`partitionCode`, are nets on $`\Pi_n`$ (`isComputablyCompact_of_net`, with `primrec_ratVec_comap` of
§10.1). So $`K_n`$, the closures of $`\mathcal S^{(k)}_n`$, and $`\overline{\mathcal S}_n`$ are computably
compact (`LawSpacesComputablyCompact.isComputablyCompact_closure_rankLaws`,
`LawSpacesComputablyCompact.isComputablyCompact_closure_hyperLaws`).

### 10.4 Hub networks and star families

Modules `GroupProduct`, `Hub/Stars`, `Hub/StarPresentation`, `Hub/Laws`, `Hub/Groups`,
`Hub/StarCoeff`, `Hub/ArmShapes`, `Hub/Expansion`, `Hub/Covariance`, and `Hub/SlopeGamma` of
`Undecidability`, with
`Law/Star`, `Network/HubPartition`, and the partitions `Setoid.ofFibers` of
`Tools/Order/SetoidLattice`. Source: the hub undecidability theorem of the catalog
(Theorem 6.4), proof §§1 and 3.

**Stars.** A *family of stars* has hidden centres $`h \in H`$, also called *hubs*, and, for every $`h`$
and every terminal $`i`$, an *arm* $`(h, i)`$ that is open with probability $`p^h_i`$
(`Network.starFamily`, `starFamilyLaw p`). If every hyperedge has at most one hidden member, the
terminal partition is the join of the blocks of the terminals attached to each hidden vertex by an
open hyperedge and of the terminal members of the open hyperedges
(`Network.termPartition_eq_sup_iSup_block`, module `Network/HubPartition`). For stars with the open
arm sets $`O_h`$ it is $`\bigvee_h \mathrm{block}(O_h)`$ (`Network.termPartition_starFamily`,
`starFamilyLaw_apply`).

The law of one star with the arm probabilities $`q`$ (`starLaw q`, module `Law/Star`; on three
terminals it is the star of §7.7, `starLaw_eq_lawThin`) gives a block $`S`$ with
$`\lvert S \rvert \ge 2`$ the mass $`\prod_{i \in S} q_i \prod_{i \notin S} (1 - q_i)`$
(`starLaw_block`), and every other partition except $`\bot`$ the mass $`0`$ (`starLaw_eq_zero`); two
different terminals are joined with probability $`q_i q_j`$ (`connProb_starLaw`). The law of two
independent families of stars is the join (§3.3) of their laws (`starFamilyLaw_sumElim`), so the law
of a family is the join of the laws of its stars (`starFamilyLaw_option`,
`starFamilyLaw_of_isEmpty`, `starFamilyLaw_eq_starLaw`); renaming the stars changes nothing
(`starFamilyLaw_comp_equiv`).

**Theorem (`hubLaws_eq_starFamilyLaw`, `exists_starFamilyLaw_eq`, `starFamilyLaw_mem_hubLaws`; star
presentation).** The hub laws are exactly the laws of finite families of independent stars:

```math
\mathcal P^{\mathrm{hub}}_T = \bigl\{\mathtt{starFamilyLaw}\ p : h \in \mathbb N,\ p : \mathrm{Fin}\,h \to T \to [0, 1]\bigr\}.
```

*Proof.* Parallel arms combine into one arm of probability $`1 - \prod_e (1 - p_e)`$, and an edge
between two terminals is a star with the arms $`p_e`$ and $`1`$. The laws agree by a coupling: readings
of pairwise disjoint sets of coordinates of a Bernoulli cube are independent, with the product of
their marginal laws (`BernoulliCube.bernExp_prod_of_dependsOn`,
`BernoulliCube.bernExp_comp_of_dependsOn`). $`\square`$

The laws of stars are nonnegative and have mass one (`nonneg_of_mem_hubLaws`, `sum_starFamilyLaw`),
$`\delta_\bot`$ is a hub law (`single_bot_mem_hubLaws`), so are the laws of bond networks with
finitely many hidden vertices, none joined to another (`Network.termLaw_mem_hubLaws`), images and
renamings of the terminals keep the hub laws, and renamings also their closure
(`lawMap_mem_hubLaws`, `lawComap_mem_hubLaws`, `lawComap_mem_closure_hubLaws`), and the closure of
the hub laws lies in the closure of the finite image laws
(`closure_hubLaws_subset_closure_finiteImageLaws`).

**Groups.** Colour the terminals by $`g : T \to G`$, and let $`\sigma = (\sigma_\gamma)_{\gamma \in G}`$
consist of one partition of every colour class. The partition `Setoid.ofFibers g σ` joins no two
colours and restricts to $`\sigma_\gamma`$ on the class of $`\gamma`$; every partition that joins no two
colours has this form for exactly one $`\sigma`$ (`Setoid.ofFibers_eq_iff`,
`Setoid.ofFibers_injective`, `Setoid.comap_ofFibers`). The law `groupProduct g ν` gives
`Setoid.ofFibers g σ` the mass $`\prod_\gamma \nu_\gamma(\sigma_\gamma)`$ (`groupProduct_ofFibers`)
and the partitions that join two colours the mass $`0`$. Under it the restrictions to the colour
classes are independent with the laws $`\nu_\gamma`$ (`lawProb_groupProduct_forall`,
`lawProb_groupProduct_forall_mem`, `lawProb_groupProduct_comap`, `lawComap_groupProduct`), and the
leakage is $`0`$ (`leakage_groupProduct`). The disjoint union of
networks on the colour classes has the law `groupProduct` of their laws
(`Network.termLaw_ofFibers`, from `bernProb_ofFibers_eq`), so independent hub laws of the classes
give a hub law (`groupProduct_mem_hubLaws`).

**Theorem (`exists_tvDist_groupProduct_le_leakage`; comparison with independent groups).** Every law
$`\mu`$ of the closure of $`\mathcal P^{\mathrm{hub}}_T`$ has laws $`\nu_\gamma`$ of the closures of the
hub laws of the colour classes with

```math
d_{TV}\bigl(\mu,\ \mathtt{groupProduct}\ g\ \nu\bigr) \le \mathtt{leakage}\ g\ \mu .
```

*Proof.* For a family of stars, the *modified restriction* of a class keeps only the arms to that
class. The modified restrictions read disjoint arms, so they are independent, and off the leakage
event their join is the actual partition (`iSup_block_eq_ofFibers`). The coupling inequality
$`d_{TV}(\mathcal L X, \mathcal L Y) \le P(X \ne Y)`$ (`PosetLaws.Laws.tvDist_bernProb_le`,
from `BernoulliCube.sum_abs_bernProb_sub_le`) gives the bound for families of stars
(`tvDist_starFamilyLaw_groupProduct_le`), hence for hub laws
(`exists_tvDist_groupProduct_le_leakage_of_mem_hubLaws`). Compactness
(`isCompact_closure_of_subset_hyperLaws`, `continuous_groupProduct`) carries it to the closure.
$`\square`$

For a part $`R`$ of the terminals this says: if the terminals of $`R`$ are joined to the others with
probability $`\ell`$, then some law of the closure of $`\mathcal P^{\mathrm{hub}}_R`$ gives every event
about the partition of $`R`$ the same probability as $`\mu`$ up to $`\ell`$
(`exists_mem_closure_hubLaws_abs_lawProb_sub_le`). Without such a condition the trace of $`\mu`$ on
$`R`$ need not be close to a hub law, because the forgotten terminals become hidden vertices.

**The expansion.** Let the arm probabilities be $`p^h_i = t\, a^h_i`$ with slopes $`a \ge 0`$ and
$`0 \le t \le 1`$. For arm sets $`U : H \to \mathrm{Finset}\,T`$ let `hubPartition U` be the partition
when the star $`h`$ has the open arms $`U_h`$, and `armCount U` the number of arms. For an observable
$`F`$ of the partition,

```math
\sum_\pi \mu(\pi)\, F(\pi) = \sum_{U} \Bigl(\prod_h \prod_{i \in U_h} p^h_i\Bigr) c_F(U), \qquad c_F(U) = \sum_{\varphi \le U} \prod_h (-1)^{\lvert U_h \rvert - \lvert \varphi_h \rvert}\, F(\mathrm{hubPartition}\,\varphi)
```

(`sum_starFamilyLaw_mul_eq`, `starCoeff`), where $`\varphi \le U`$ means that
$`\varphi_h \subseteq U_h`$ for every $`h`$. The Möbius coefficient $`c_F(U)`$ vanishes if some star has
exactly one arm in $`U`$ (`starCoeff_eq_zero_of_card_eq_one`), and
$`\lvert c_F(U) \rvert \le 2^{\lvert U \rvert} \lVert F \rVert_\infty`$, where $`\lvert U \rvert`$ is
the number of arms (`abs_starCoeff_le`). If $`F`$ vanishes at all partitions made by fewer than $`m`$
arms, then $`c_F(U)`$ is $`0`$ for $`\lvert U \rvert < m`$ and $`F(\mathrm{hubPartition}\,U)`$ for
$`\lvert U \rvert = m`$ (`starCoeff_eq_zero_of_armCount_lt`, `starCoeff_eq_of_armCount_eq`). The terms
with at least $`l`$ arms add up to at most $`\lVert F \rVert_\infty\, t^l e^\Gamma`$, where

```math
\Gamma = \sum_h \sum_{\lvert X \rvert \ge 2} 2^{\lvert X \rvert} \prod_{i \in X} a^h_i
```

(`abs_sum_starFamilyLaw_mul_sub_le`, `slopeGamma`; the coefficient of $`t^j`$ is `armCoeff`). Write
$`M_B = \sum_h \prod_{i \in B} a^h_i`$ for the moments of the slopes (`slopeMoment`), and on four
terminals $`L_z = \sum_h a^h_z \prod_i a^h_i`$ (`slopeL`).

**Theorem (`abs_blockProb_starFamilyLaw_sub_le`, `abs_blockProb_pair_starFamilyLaw_sub_le`,
`abs_pairCov_starFamilyLaw_sub_le`).** For $`\lvert B \rvert \ge 2`$ and terminals $`i \ne j`$,

```math
\bigl\lvert P_B - t^{\lvert B \rvert} M_B \bigr\rvert \le t^{\lvert B \rvert + 1} e^\Gamma, \qquad \bigl\lvert P_{ij} - t^2 M_{ij} \bigr\rvert \le t^4 e^\Gamma,
```

and on four terminals, with $`C = C_{01,23}`$,

```math
\Bigl\lvert C - t^5 \sum_z \bigl(M_{zuv} M_{zw} + M_{zv} M_{zuw} - 2 L_z\bigr) \Bigr\rvert \le t^6 \bigl((1 + M_{01} + M_{23})\, e^\Gamma + e^{2\Gamma}\bigr),
```

where $`u`$ is the partner of $`z`$ and $`\{v, w\}`$ the other pair. The coefficient of $`t^5`$ is
`registerCoeff`.

*Proof.* The low orders come from few arms. A family of at most five arms, none alone at its star,
has its arms at one or two stars (`eq_zero_or_singleArms_or_pairArms`, module `Hub/ArmShapes`), and
the coefficients of such families are alternating sums over subsets (`starCoeff_singleArms`,
`starCoeff_pairArms`). With one arm per terminal of $`B`$, the terminals of $`B`$ are joined only
through one common star (`armCoeff_blockEvent_card`); a third arm at the star of a pair changes
nothing at order three (`armCoeff_blockEvent_pair_three`). For the covariance the terms of order
four cancel (`armCoeff_pairPairEvent_four`). At order five one terminal $`z`$ has arms at two
stars, each of the two terminals of the other pair has an arm at one of these stars, not both at the
same, and the partner of $`z`$ has an arm at one of them; the terms $`-2 L_z`$ exclude equal stars
(`armCoeff_pairPairEvent_five`). $`\square`$

**Theorem (`slopeGamma_le`).** On four terminals, if every pair moment $`M_{ij}`$ is at most $`K`$, then
$`\Gamma \le 4096 \max(1, K)^2`$.

So the expansion holds with constants that depend on the pair moments only; the slopes themselves
need not be bounded.

### 10.5 The four-terminal register

Modules `Hub/Counting`, `Hub/Register`, `Hub/Touch`, `Hub/HiddenEdge`, and `Hub/Deception` of
`Undecidability`. Source: the hub undecidability theorem, proof §§1–2.

A *register* is a group of four terminals from whose law a natural number, the number of its hubs,
can be read off by conditions of degree at most two in the masses.

**Theorem (`register_closure_hubLaws`; the register).** Let $`0 < t < \tfrac14`$, $`0 < s \le 2`$ and
$`0 \le e \le 1`$, and let $`\mu`$ be a law of the closure of $`\mathcal P^{\mathrm{hub}}_4`$ with

```math
\bigl\lvert P_B - t^{\lvert B \rvert} s^{\lvert B \rvert - 1} \bigr\rvert \le e\, t^{\lvert B \rvert} \quad (\lvert B \rvert \ge 2), \qquad \bigl\lvert C_{01,23} - 8 t^5 s^3 (1 - s) \bigr\rvert \le e\, t^5 .
```

Then $`\lvert s^{-1} - k \rvert \le K \sqrt{e + t}\, s^{-5}`$ for some natural number $`k`$, with
$`K = 2 \cdot 10^5 \cdot 3^{4096 \cdot 64}`$ (`registerConst` is $`K/2`$;
`exists_register_closure_hubLaws` is the same without the values of the constants).

**Theorem (`exists_register_witness`; witnesses).** There are constants $`K`$ and $`t_1 > 0`$ such that
for every $`k \ge 1`$ and $`0 < t < t_1`$ the law of $`k`$ equal stars with the arm probabilities $`t/k`$
satisfies these conditions at $`s = 1/k`$ with $`e = K t`$.

For $`k`$ equal stars with slopes $`1/k`$ the moments are $`M_B = k^{1 - \lvert B \rvert}`$
(`slopeMoment_const`), and the coefficient of the covariance is exactly $`8 s^3 (1 - s)`$
(`registerCoeff_const`); the expansion of §10.4 bounds the rest.

*Proof of the register.* Let $`\mu`$ first be the law of a family of stars, with slopes $`a = p/t`$.

- *The pair bound.* The terminals of $`B`$ lie in one block when all arms of some star to them are
  open, so $`P_B \ge 1 - \prod_h \bigl(1 - \prod_{i \in B} p^h_i\bigr)`$
  (`one_sub_prod_le_blockProb`). With $`P_{ij} \le 4 t^2`$ and $`t \le \tfrac{1}{4}`$ this gives
  $`M_{ij} \le 8`$ (`slopeMoment_pair_le_eight`), so $`\Gamma`$ is bounded by an absolute constant
  (`slopeGamma_le`).
- *The moments.* The conditions give
  $`\lvert M_B - s^{\lvert B \rvert - 1} \rvert \le e + t e^\Gamma`$ and the coefficient of the
  covariance within $`e + O(t)`$ of $`8 s^3 (1 - s)`$ (`abs_slopeMoment_sub_le`,
  `abs_registerCoeff_sub_le`). Let $`\delta = O(e + t)`$ be the larger error. If $`\delta > 1`$, then
  $`k = 0`$ satisfies the claim for large $`K`$, because $`s \le 2`$. So let $`\delta \le 1`$.
- *Counting by a weighted variance* (module `Hub/Counting`). If
  $`\lvert M_B - s^{\lvert B \rvert - 1} \rvert \le \delta \le 1`$ for $`\lvert B \rvert \ge 2`$ and the
  coefficient is within $`\delta`$ of $`8 s^3 (1 - s)`$, then
  $`\lvert \sum_z L_z - 4 s^4 \rvert \le 29 \delta`$ (`abs_sum_slopeL_sub_le`). By the identity

  $$\sum_{z, h} w_{-z,h} \bigl(a^h_z - s\bigr)^2 = \sum_z \bigl(L_z - 2 s M_{[4]} + s^2 M_{[4] \setminus z}\bigr), \qquad w_{-z,h} = \prod_{i \ne z} a^h_i$$

  (`sum_sum_weight_mul_sq_eq`) this weighted variance is $`O(\delta)`$. Call a hub *good* if its four
  slopes are within $`s/2`$ of $`s`$. The other hubs carry little weight; at a good hub

  $$\Bigl\lvert \prod_i a^h_i - s^4 \Bigr\rvert \le \frac{54}{s} \prod_i a^h_i \sum_z \lvert a^h_z - s \rvert$$

  (`abs_prod_sub_pow_le`); and by Cauchy–Schwarz the number $`k`$ of good hubs satisfies
  $`\lvert k s^4 - s^3 \rvert \le 20000 \sqrt{\delta}/s`$ (`exists_nat_abs_mul_pow_sub_le`).

Dividing by $`s^4`$ gives the register for families of stars, even with $`e \le \tfrac{3}{2}`$
(`register_starFamilyLaw`), hence for hub laws (§10.4). The conclusion does not depend on the
law. So a law of the closure may be replaced by a nearby hub law that satisfies the conditions with
the error $`e + t \le \tfrac{3}{2}`$, at the cost of a factor $`2`$ in the constant. $`\square`$

**Why only whole numbers.** Let the slopes have the moments $`M_B = s^{\lvert B \rvert - 1}`$ for
$`\lvert B \rvert \ge 2`$, and let
$`\Delta = \sum_{z, h} w_{-z,h} (a^h_z - s)^2 \ge 0`$ be the weighted variance of the proof
(`slopeVariance`). Then the coefficient of the covariance is exactly $`8 s^3 (1 - s) - 2\Delta`$
(`registerCoeff_eq_of_slopeMoment_eq`), so it is at most $`8 s^3 (1 - s)`$, and with equality $`1/s`$
is the number of the hubs whose four slopes are equal to $`s`$ (`card_eq_inv_of_registerCoeff_eq`).

**One hidden edge deceives the register.** For all bond networks the theorem on the register is
false.

**Theorem (`not_exists_register_bondLaws`, `exists_mem_bondLaws_register_two_thirteenths`).** For
$`s = \tfrac2{13}`$ and all small $`t > 0`$ some law of $`\mathcal P_4`$ satisfies the conditions of the
register with an error $`e = O(t)`$. So no constants $`K`$ and $`t_0`$ make the statement of the register
true for $`\mathcal P_4`$.

*Proof.* One star with four arms, four stars with three arms, and six stars with two arms have, for
suitable slopes, the moments $`s^{\lvert B \rvert - 1}`$ of $`\tfrac{13}2`$ equal stars
(`exists_slopes_two_thirteenths`), but the coefficient of the covariance is too small by $`2 \Delta`$.
Add one edge of probability $`q t`$ between two of the centres. The law becomes the mixture of the
laws without the edge and with the two centres united (`hiddenEdgeLaw_eq`). To leading order the
probabilities $`P_B`$ do not change, but the coefficient of the covariance grows by $`q`$ times the
product of the growths of $`M_{01}`$ and $`M_{23}`$ when the centres are united. For the right $`q`$ it
is $`8 s^3 (1 - s)`$ (`exists_hiddenEdge_register`). $`\square`$

This is why the undecidability theorems for bond networks speak about networks without edges between
hidden vertices.

### 10.6 Equations become polynomial inequalities

Modules `Equations`, `Basic`, `ConnectionForms`, `NearZero`, `Register`, `RegisterCore`, `Scale`,
`Witness`, `Layout`, `PolynomialTest`, `Networks`, `Statements`, and `Main` of
`Undecidability/Reduction`; `ExplicitRegister`, `Polynomial`, `PolynomialSound`,
`PolynomialComplete`, and `NoBound` of `Undecidability/Hub`; and `Undecidability/NoAxioms`, with
`Tools/Combinatorics/PartitionList` and `Tools/Analysis/RateCalculus`. Source: Theorems 6.3 and 6.4,
part 1, of the catalog.

An *equation* is an integer polynomial $`P`$ of degree at most $`g`$ in $`b`$ unknowns, given as syntax.
It is *solvable* if it has a zero in positive integers (`PolyList.HasPosRoot`). This section and the
next one turn equations into inequalities between the masses of a law, by functions that can be
executed. A function of this section gives a polynomial $`Q`$, and the inequality $`Q \ge 0`$ is
violated on the class of laws exactly if the equation is solvable.

**Theorem (`hubEquationReduction`, `exists_eval_hubInequality_neg_iff`; `HubEquationReduction`).**
Let $`b, g \ge 1`$ and $`n \ge 4b`$. The polynomial `hubInequality n b g P` has degree at most
$`100 b g + 9652 b + 8`$. For every set $`V`$ with
$`\mathcal P^{\mathrm{hub}}_n \subseteq V \subseteq \overline{\mathcal P^{\mathrm{hub}}_n}`$ it is
negative at some law of $`V`$ exactly if $`P`$ has a zero in positive integers.

**Theorem (`siteEquationReduction`, `exists_eval_siteInequality_neg_iff`;
`SiteEquationReduction`).** The same holds for `siteInequality n b g P` and the site laws
$`\mathcal S_n`$, for $`g \ge 1`$ and $`n \ge 313 b + 4`$, with a degree of at most
$`2^{31} (g + 4098) + 2b (g + 1) + 322`$.

Both functions are primitive recursive in $`b`$, $`g`$, and $`P`$ (`primrec_hubInequality`,
`primrec_siteInequality`).

**From equations to undecidability** (modules `Reduction/Equations`, `Reduction/Basic`). Say that the
equations of degree at most $`g`$ in $`b`$ unknowns *describe all computably enumerable sets* if every
such set $`W`$ has a computable family of these equations, the equation number $`j`$ being solvable
exactly if $`j \in W`$ (`EquationsUniversal b g`). By Jones's theorems this is true for nine unknowns
and some $`g`$ (`exists_equationsUniversal_nine`), and for every universal pair
(`equationsUniversal_of_isUniversalPair`), so for $`(58, 4)`$ and $`(14, 226572)`$
(`equationsUniversal_fiftyEight`, `equationsUniversal_fourteen`). The last step of all
undecidability theorems of this chapter is the same.

**Theorem (`IsEquationReduction.complete`, `IsEquationReduction.exists_program`).** Let a computable
function $`F`$ turn the equations of degree at most $`g`$ in $`b`$ unknowns into instances of a class
$`S`$, such that $`F(P)`$ has a property $`V`$ exactly if $`P`$ is solvable (`IsEquationReduction`), and
let these equations describe all computably enumerable sets. Then every computably enumerable set
reduces to the instances of $`S`$ with the property $`V`$; the instances of $`S`$ without it do not form
a computably enumerable set; no algorithm recognizes them; and one algorithm turns every program
into an instance of $`S`$ that has the property $`V`$ exactly if the program halts on the input $`0`$.

A polynomial is negative somewhere on a set $`V`$ with $`V_0 \subseteq V \subseteq \overline{V_0}`$
exactly when it is negative somewhere on $`V_0`$, because the set where it is negative is open
(`exists_mem_lt_zero_iff_of_subset_closure`). So the answers are the same for all such $`V`$
(`polynomial_of_reduction`). Together with §10.2 this gives:

**Theorem (`hubInequality_complete`, `siteInequality_complete`).** Let the equations of degree at
most $`g`$ in $`b`$ unknowns describe all computably enumerable sets, and let $`n`$, $`V`$, and the bound
$`D`$ of the degree be as in one of the first two theorems. Then the polynomials of degree at most
$`D`$ that are negative at some law of $`V`$ form a computably enumerable set to which every computably
enumerable set reduces: violation is c.e.-complete. The polynomials of degree at most $`D`$ that are
nonnegative on $`V`$ do not form a computably enumerable set, and nonnegativity on $`V`$ is not
decidable.

**Corollaries.** With nine unknowns this is `hubPolynomialComplete` (`HubPolynomialComplete`) for
$`n \ge 36`$ and `sitePolynomialComplete` (§10.11) for $`n \ge 2821`$; the bound $`D`$ does not depend
on $`n`$. The equations of degree $`4`$ in $`58`$ unknowns give explicit degrees.

- *Programs (`hubInequalityOfProgram`, `siteInequalityOfProgram`).* One algorithm turns a program
  into a polynomial of degree at most $`583024`$ in the masses of $`232`$ terminals that is nonnegative
  on $`\mathcal P^{\mathrm{hub}}_{232}`$ exactly if the program does not halt on the input $`0`$. For the
  site laws $`18158`$ terminals and the degree $`2^{31} \cdot 4102 + 902`$ serve.
- *No complete list of axioms (`hubNoCompleteList`).* For some $`D`$ and every $`n \ge 36`$: a
  computably enumerable set of polynomials that are nonnegative on $`\mathcal P^{\mathrm{hub}}_n`$, for
  instance the set of all inequalities that follow from a sound system of axioms, misses such a
  polynomial of degree at most $`D`$.
- *No bound for counterexamples (`hubNoBoundForCounterexamples`).* For some $`D`$, every $`n \ge 36`$,
  and every computable function $`\beta`$ there is a polynomial $`Q`$ of degree at most $`D`$ that is
  negative at the law of some hub network, but at no law of a hub network with at most $`\beta(Q)`$
  hidden vertices. For with a computable bound nonnegativity would be decidable (§10.8,
  `computablePred_forall_card_hidden_le_eval_nonneg`).

**Connection events** (module `Reduction/ConnectionForms`). The tests are written as polynomials in
the probabilities of *connection events*. Such an event is given by a list of pairs of terminals and
occurs if the two terminals of every pair are joined (`connEvent`, `connReading`). Its probability is
a sum of masses, and the partitions of $`n`$ points can be listed by an algorithm
(`Setoid.finListOf`, module `Tools/Combinatorics/PartitionList`). So a polynomial in these
probabilities is translated into a polynomial in the masses, of at most the same degree
(`toMassPoly`, `eval_toMassPoly`, `degree_toMassPoly_le`, `primrec_toMassPoly`).

**Registers as data** (module `Reduction/Register`). A register is described by its number $`R`$ of
terminals, a finite list of *rows*, and some constants (`RegisterData`). A row is a linear
combination of the probabilities of connection events of the $`R`$ terminals, whose coefficients are
integer polynomials in a parameter $`s`$ and a scale $`T`$, together with an *order* $`m`$
(`RegisterRow`). The data are a register for a class of laws (`RegisterData.IsFor`) if the following
holds.

- *Soundness.* Let $`0 < s \le 1`$ and let $`T > 0`$ be small. If in a law of the closure of the class
  every row of a group of $`R`$ terminals is at most $`T^m`$ in absolute value, then $`1/s`$ is within
  $`C\, T\, s^{-c}`$ of an integer. For hub laws one also needs that the group is hardly ever joined to
  another terminal; the bound $`T^M`$ for this *leak*, where $`M`$ is the largest order, is a further
  condition.
- *Witnesses.* For every $`k \ge 1`$ and all small $`T`$ some law of the class has rows of size
  $`O(T^{m + 1})`$ at $`s = 1/k`$.
- *Independence.* Independent registers with laws of the class and independent leaves form a law of
  the class (`witnessLaw`, below).

The four terminals of §10.5 are a register for the hub laws, with $`t = T^4`$, $`M = 22`$, and $`c = 5`$
(`hubRegister`, `hubRegister_isFor`); by `exists_mem_closure_hubLaws_abs_lawProb_sub_le` of §10.4 it
can be used inside a larger network. The $`312`$ terminals of §10.11 are one for the site laws, with
$`t = T^{1024}`$, $`M = 2^{30}`$, and $`c = 4096`$ (`siteRegister`, `siteRegister_isFor`), without a
condition on the leak.

**Witness laws** (module `Reduction/Witness`). One star with a sure arm at the root joins leaves to
the root independently with prescribed probabilities (`leafLaw`, `lawProb_leafLaw`). Independent
leaves and independent registers with given laws form a law on all terminals, under which no other
terminals are joined (`witnessLaw`, `lawProb_witnessLaw_inter`). It is a hub law, or a site law, if
the laws of the registers are (`witnessLaw_mem_hubLaws`, `witnessLaw_mem_siteLaws`).

**The arithmetic core** (module `Reduction/NearZero`). For numbers $`s_i \ne 0`$ let
$`B(s) = (\prod_i s_i)^g\, P(1/s_0, \dots, 1/s_{b - 1})`$, a polynomial in $`s`$ (`recipValue`,
`recipValue_eq`). *Theorem (`solvable_of_abs_recipValue_le`):* let
$`N = 8 (g + 1)\, 3^g\, C\, (\lVert P \rVert_1 + 1)`$ (`zeroConst`), $`0 < x \le 2/N`$, $`0 < s_i \le 1`$,
and $`\prod_i s_i \ge x/2`$. If every $`1/s_i`$ is within $`C x^{g + 2}`$ of an integer and
$`\lvert B(s) \rvert \le C (\lVert P \rVert_1 + 1)\, x^{g + 2}`$, then $`P`$ has a zero in positive
integers. Indeed let $`k_i`$ be these integers. Then $`\lvert P(1/s) \rvert < \tfrac12`$ and
$`\lvert P(k) - P(1/s) \rvert \le \tfrac12`$, so the integer $`P(k)`$ vanishes.

**The test for a class with a register** (module `Reduction/PolynomialTest`). It uses $`b`$ registers,
a root, and $`b + 3`$ leaves, so $`(R + 1) b + 4`$ terminals. The probability that a leaf is joined to
the root stores a number: the scale $`x`$, two slack numbers $`u`$ and $`v`$, and the parameters
$`s_0, \dots, s_{b - 1}`$ of the registers. Put $`T = x^{c + g + 2}`$ and let the *signal* be
$`Z = T^M`$. The polynomial is $`\sum \rho^2 - Z^2`$ (`RegisterData.testPoly`), where $`\rho`$ runs over

```math
N x + N u - 1, \qquad x + v - \prod_i s_i, \qquad B(s),
```

for an explicit $`N`$ (`RegisterData.scaleFactor`), and over the leak and the rows of every register, a
row of the order $`m`$ multiplied by $`T^{M - m}`$. Products are products of polynomials here, so
nothing has to be known about independence.

- *Soundness (`RegisterData.IsFor.solvable_of_eval_testPoly_neg`).* If the polynomial is negative,
  then $`x > 0`$, and every $`\lvert \rho \rvert`$ is less than $`T^M`$. So $`x \le 2/N`$ and
  $`\prod_i s_i \ge x/2`$ (`mul_le_two_of_abs_sub_one_le`, `half_le_of_abs_add_sub_le`), every row is
  at most $`T^m`$, and by the register $`1/s_i`$ is within $`C\, T (2/x)^c \le C\, 2^c x^{g + 2}`$ of an
  integer. The arithmetic core gives the zero (`RegisterData.IsFor.solvable_of_readings`).
- *Completeness (`RegisterData.IsFor.exists_eval_testPoly_neg`).* For a zero $`z`$ let the leaves
  store $`s_i = 1/z_i`$ and a small $`x`$, with $`u = 1/N - x`$ and $`v = \prod_i s_i - x`$, and let the
  register $`i`$ have the law of the witness for $`z_i`$, everything independent (`witnessLaw`). All
  residuals vanish except the rows, which are $`O(T^{M + 1})`$. So the polynomial is negative for
  small $`x`$.
- *Degree (`RegisterData.IsFor.degree_testPoly_le`).* It is at most
  $`2 \bigl((c + g + 2) M + d + 1 + b (g + 1)\bigr)`$, where $`d`$ bounds the degree of the rows in $`s`$.

For the site laws this test is the second theorem.

**The test for hub laws, without leaves** (modules `Hub/Polynomial`, `Hub/PolynomialSound`,
`Hub/PolynomialComplete`). For hub laws the registers can store the scale as well, and four terminals
for every unknown suffice. Let $`z_i`$ be the probability that the first two terminals of the register
$`i`$ are joined, and $`c`$ the probability that the terminals $`0, 1, 2`$ are. Put

```math
t = \frac{z_0^2}c, \qquad s_i = \frac{z_i}{t^2}, \qquad w_i = \frac{t^2}{z_i} = \frac1{s_i}
```

(`exposureForm`, `slopeForm`, `countForm`). The residuals (`hubResiduals`) are rational expressions
in the sense of §10.15:

- $`G\, t\, (1 + \sum_i w_i)^{4 (g + 5)}`$ with an explicit integer $`G`$, the fourth power of
  `hubScale`, which says that $`t`$ is tiny compared with the numbers that are read;
- $`2 P(w_0, \dots, w_{b - 1})`$;
- $`\rho^4 / t^3`$ for the errors $`\rho`$ in the conditions of §10.5 for every register, that is
  $`P_B / t^{\lvert B \rvert} - s_i^{\lvert B \rvert - 1}`$ and $`C / t^5 - 8 s_i^3 (1 - s_i)`$, and for
  its leak divided by $`t^5`$.

`hubPolynomial` is the polynomial of this list of residuals (§10.15). It is negative exactly if all
divisors are different from $`0`$ and the squares of the residuals add up to less than $`1`$.

*Soundness (`solvable_of_eval_hubPolynomial_neg`).* All residuals are less than $`1`$. With $`t = T^4`$
the errors $`\rho`$ are less than $`T^3`$, and the register gives integers $`k_i`$ with
$`\lvert w_i - k_i \rvert \le C\, T\, w_i^5`$ (`hubRegister_sound`). The first residual bounds $`T`$ by a
negative power of $`1 + \sum_i w_i`$, with a constant for which
$`\lvert P(w) - P(k) \rvert < \tfrac12`$. Since $`\lvert P(w) \rvert < \tfrac12`$, the integer $`P(k)`$
vanishes.

*Completeness (`exists_eval_hubPolynomial_neg`).* For a zero $`k`$ take $`k_i`$ equal stars with the
arms $`\tau / k_i`$ on the register $`i`$ and no other edges (`exists_starRegisters`). As
$`\tau \to 0`$, $`t = \tau (1 + O(\tau))`$, $`s_i = 1/k_i + O(\tau)`$, and all errors are $`O(\tau)`$, by
the witnesses of §10.5 and a small calculus of expansions $`f = a + O(g)`$ (module
`Tools/Analysis/RateCalculus`). So all residuals tend to $`0`$.

### 10.7 Equations become quadratic inequalities and linear systems

Modules `Calibration`, `LinearLayout`, `LinearTest`, `LinearSound`, and `LinearComplete` of
`Undecidability/Reduction`, with the modules `Basic`, `Networks`, and `Main` of §10.6. Source:
Theorems 6.3 and 6.4, part 2, of the catalog.

The instances are now pairs $`(L, Z)`$ of a list of integer linear forms $`L_j`$ and an integer linear
form $`Z`$ with nonnegative coefficients. They stand for the inequality $`\sum_j L_j^2 \ge Z^2`$, a
quadratic form with one negative square, and for the linear conditions $`Z > 0`$,
$`\lvert L_j \rvert \le Z`$.

**Theorem (`hubQuadraticReduction`, `tfae_hubQuadratic`; `HubQuadraticReduction`).** Let $`P`$ be an
equation of degree at most $`g`$, $`g \ge 1`$, in $`b`$ unknowns, let
$`n \ge b (5 + \max(4, g)) + g + 25`$, and let
$`\mathcal P^{\mathrm{hub}}_n \subseteq V \subseteq \overline{\mathcal P^{\mathrm{hub}}_n}`$. For the
pair $`(L, Z)`$ = `hubQuadratic n b g P` the following are equivalent:

1. $`P`$ has a zero in positive integers;
2. $`\sum_j L_j^2 < Z^2`$ at some law of $`V`$;
3. $`Z > 0`$ and $`\lvert L_j \rvert \le Z`$ for all $`j`$ at some law of $`V`$.

**Theorem (`siteQuadraticReduction`, `tfae_siteQuadratic`; `SiteQuadraticReduction`).** The same
holds for the site laws and the pair `siteQuadratic n q m b g P`, if $`q \ge 7`$, $`g < 2^{q + 1}`$,
$`g + 4098 < 2^m`$, and $`n \ge (314 + 3q)\, b + 3m + 92`$.

Both functions are primitive recursive (`primrec_hubQuadratic`, `primrec_siteQuadratic`).

**Corollaries.** If the equations of degree at most $`g`$ in $`b`$ unknowns describe all computably
enumerable sets, then for such $`n`$ and $`V`$ the violation of the forms $`\sum_j L_j^2 - Z^2`$ is
c.e.-complete, their nonnegativity is neither computably enumerable nor decidable, and feasibility
on $`V`$ of linear systems with one strict inequality is not decidable (`hubQuadratic_complete`,
`siteQuadratic_complete`). For the pair $`(58, 4)`$ this holds from $`551`$ terminals on, and for the
site laws with the pair $`(14, 226572)`$, $`q = 17`$ and $`m = 18`$ from $`5256`$ on. The headline theorem
for hub laws is:

**Theorem (`hubQuadraticUndecidable`; `HubQuadraticUndecidable`).** Let $`n \ge 551`$.

1. Every computably enumerable set reduces to the pairs $`(L, Z)`$, $`Z`$ with nonnegative
   coefficients, whose form $`\sum_j L_j^2 - Z^2`$ is negative at some law of
   $`\mathcal P^{\mathrm{hub}}_n`$. The pairs of this kind whose form is nonnegative on
   $`\mathcal P^{\mathrm{hub}}_n`$ do not form a computably enumerable set, and nonnegativity is not
   decidable.
2. Every computably enumerable set $`W`$ has a computable reduction $`j \mapsto f(j)`$ to systems of
   linear equalities, weak inequalities, and one strict inequality such that $`f(j)`$ is feasible on
   $`\mathcal P^{\mathrm{hub}}_n`$ if $`j \in W`$, and not even on its closure if $`j \notin W`$. So
   feasibility is undecidable on $`\mathcal P^{\mathrm{hub}}_n`$ and on its closure.

It follows from the reduction by a general theorem (`quadratic_of_reduction`): the form of a pair is
a polynomial in the masses, primitive recursive in the pair (`oneNegSquarePoly`), so its violation is
computably enumerable by §10.2; and $`\sum_j L_j^2 < Z^2`$ with $`Z \ge 0`$ implies the linear system
$`Z > 0`$, $`\lvert L_j \rvert \le Z`$ (`pos_and_abs_le_of_sum_sq_lt`, `LinSystem.sandwich`,
`LinSystem.feasible_sandwich_iff`). Further, a computably enumerable set of polynomials that are
nonnegative on $`\mathcal P^{\mathrm{hub}}_n`$ misses one of the form $`\sum_j L_j^2 - Z^2`$
(`hubNoCompleteListQuadratic`), and every program becomes such a form for $`551`$ terminals, or for
$`5256`$ terminals and the site laws (`hubInequalityOfProgram`, `siteInequalityOfProgram`).

**The difficulty.** A linear form in the masses cannot multiply two probabilities. It reads a product
as the probability of a joint event. This is correct if the events are independent, and the test has
to enforce independence by linear conditions.

**Calibrated bits** (module `Reduction/Calibration`). Let increasing events $`X_b`$ with values $`a_b`$
have increasing *companions* $`X'_b`$ with $`P(X_b) \approx a_b`$, $`P(X'_b) \approx 1 - a_b`$, and
$`E[(X_b + X'_b - 1) X_{b'}] \approx 0`$ for $`b' \ne b`$, all up to $`\delta`$ (`IsCalibrated`). Let $`H`$
be an increasing event for which $`E[(X_b + X'_b - 1) \mathbf 1_H]`$ is at most $`\delta`$ in absolute
value. By association $`\mathop{\mathrm{Cov}}(X_b, H)`$ and $`\mathop{\mathrm{Cov}}(X'_b, H)`$ are
nonnegative, and their sum is at most $`3 \delta`$, so each of them is
(`IsCalibrated.inter_sub_mul_le`). So every set of bits occurs with the product of the values up to
$`O(\delta)`$, also jointly with $`H`$, with an explicit constant (`IsCalibrated.abs_forall_sub_le`,
`IsCalibrated.abs_forall_inter_sub_le`, `calibrationConst`). If each value of a chain is the square of
the previous one up to $`\delta`$, the chain gives the powers $`z^{2^r}`$ up to $`(2^r - 1) \delta`$
(`abs_sub_pow_two_pow_le_of_fin`).

**The layout** (module `Reduction/LinearLayout`). There are again $`b`$ registers of $`R`$ terminals, a
root, and leaves. For the scale $`x`$ and for every parameter $`s_i`$ there is a *squaring chain* of
positions $`0, \dots, L`$; the position $`r`$ stands for the power $`2^r`$. It has two leaves for
$`r < L`$ and $`B`$ leaves for $`r = L`$, all with the same probability, and one companion. So the
exponents $`e < (B + 1) 2^L`$ can be read from the binary digits of $`e`$
(`ChainSizes`, `ChainSizes.monoBits`, `ChainSizes.prod_monoBits`). Two further leaves store $`u`$ and
$`v`$. With the lengths $`L_x, L_s`$ and the numbers $`B_x, B_s`$ for the two kinds of chains the test
needs

```math
R\, b + 1 + (3 L_x + B_x + 1) + b\, (3 L_s + B_s + 1) + 2
```

terminals (`ChainSizes.leafCount`), and the chains have to reach the exponents of $`x`$ up to
$`(c + g + 2) M`$ and those of $`s_i`$ up to the larger of $`g`$ and the degree $`d`$ of the rows (`Fits`).
For hub laws $`L_x = 5`$, $`B_x = g + 6`$, $`L_s = 0`$, and $`B_s = \max(4, g)`$ serve (`hubSizes`), and
for site laws $`L_x = m + 29`$, $`L_s = q`$, and $`B_x = B_s = 1`$ (`siteSizes`).

**The test** (module `Reduction/LinearTest`). As in §10.6 let $`T = x^{c + g + 2}`$. The form $`Z`$ is
the reading of $`x^{(c + g + 2) M}`$, a single probability (`RegisterData.signalForm`). The forms
$`L_j`$ are $`h F`$ for an explicit integer $`h`$ (`RegisterData.penalty`) and the following forms $`F`$
(`RegisterData.linearForms`):

- the conditions that the leaves are calibrated bits, also with respect to the connection events
  that occur in the rows of the registers, and that every position of a chain has the square of the
  probability of the position before it (`RegisterData.calibrationForms`);
- the residuals of §10.6, with every monomial in $`x`$ and $`s`$, and every product of such a monomial
  with the probability of a connection event, read as the probability of a joint event.

- *Soundness (`RegisterData.IsFor.solvable_of_linearTest`).* Let $`Z > 0`$ and
  $`\lvert h F \rvert \le Z`$ for all $`F`$. Then every form $`F`$ is at most $`Z/h`$. So the bits are
  calibrated up to $`Z/h`$, and all readings are correct up to a constant times $`Z/h`$
  (`RegisterData.readings_of_calibrationForms`). In particular
  $`\lvert Z - T^M \rvert \le \mathrm{const} \cdot Z/h`$, which gives $`x > 0`$ and an error of at most
  $`\tfrac12 T^M`$ in all residuals (`pos_and_mul_div_le_of_signal`). The rest is the soundness of
  §10.6.
- *Completeness (`RegisterData.IsFor.exists_linearTest_lt`).* For a zero take independent leaves with
  the probabilities $`x^{2^r}`$ and $`z_i^{-2^r}`$, their complements at the companions, and the witnesses
  of the registers. All forms vanish except the rows of the registers, which are $`O(T Z)`$. So
  $`\sum_j L_j^2 < Z^2`$ for small $`x`$.

### 10.8 Semialgebraic sets, and what is decidable

Modules `BondNotSemialgebraic`, `SetFormula`, and `ImageLawsNotSemialgebraic` of
`Undecidability/Definability`; `Hub/Spectrum` and `Hub/Definable`; and the modules of
`Undecidability/Decidable`, with `Tools/Analysis/LogCorner`, `Tools/Analysis/DominantMonomial` and
`Tools/Topology/LUBFrontier`. The semialgebraic sets are in the folder
`Tarski/RealAlgebraicGeometry/Semialgebraic` of `Tarski`, the formulas in
`Tarski/ModelTheory/Formula`. Background: Theorem 6.2, part 1, and §6.1, item 1, of the catalog.

**Semialgebraic sets of vectors.** A set $`s`$ of vectors on a finite type $`\iota`$ is
$`R`$-semialgebraic (`IsSemialgebraicSet R s`, module `Semialgebraic/FiniteType`) if, after a
numbering $`\iota \simeq \mathrm{Fin}\,n`$ of the coordinates, it is an $`R`$-semialgebraic subset of
$`\mathbb R^n`$ (`IsSemialgebraic`, the case of the real field of `IsSemialgebraicIn`). Every
numbering works (`isSemialgebraicSet_iff_of_equiv`, `isSemialgebraicSet_fin_iff`). With
$`R = \mathbb R`$ this is semialgebraicity with real parameters, and a $`\mathbb Q`$-semialgebraic set
is semialgebraic (`IsSemialgebraicIn.of_isScalarTower`). These sets are closed under complements and
finite intersections and unions (`IsSemialgebraicSet.compl`, `IsSemialgebraicSet.inter`,
`IsSemialgebraicSet.union`, `IsSemialgebraicSet.iInter`), contain the sets $`\{p \le q\}`$,
$`\{p < q\}`$, $`\{p = q\}`$ of polynomials with coefficients in $`R`$
(`isSemialgebraicSet_setOf_aeval_le`, `isSemialgebraicSet_setOf_aeval_lt`,
`isSemialgebraicSet_setOf_aeval_eq`) and every set defined by a quantifier-free formula of ordered
rings without parameters (`isSemialgebraicSet_of_holds_iff`), and are closed under preimages and
images by polynomial maps (`IsSemialgebraicSet.preimage_aeval`, `IsSemialgebraicSet.image_aeval`).
Images rest on the Tarski–Seidenberg theorem: forgetting the last coordinates preserves
semialgebraicity (`IsSemialgebraicIn.image_castAdd`), and an image is the projection of the graph of
the map.

**Theorem (`IsSemialgebraic.exists_frontier_subset`; the frontier lemma; module
`Tarski/RealAlgebraicGeometry/Semialgebraic/Frontier` of `Tarski`).** The frontier of a
semialgebraic set $`S \subseteq \mathbb R^n`$ lies in the zero set of a nonzero real polynomial.

*Proof.* By induction on the definition, $`S`$ is determined by the signs of finitely many
polynomials, so membership in $`S`$ is locally constant off the zero set of the product $`P`$ of the
nonzero ones (`IsSemialgebraic.exists_eventually_mem_iff`). $`\square`$

**Theorem (`MvPolynomial.eventually_eval_ne_zero_of_tendsto`; a dominant monomial).** Let $`P \ne 0`$
be a real polynomial in two variables, and let $`\delta \ne 0`$, $`\ell \to \infty`$, and
$`\delta \ell^d \to 0`$ for every $`d`$ along a filter. Then $`P(\delta, \delta \ell) \ne 0`$ eventually.

*Proof.* Among the monomials $`\delta^i \tau^j`$ of $`P`$ of the least total degree $`k`$, the one with
the largest $`j = j_0`$ dominates: divided by $`\delta^k \ell^{j_0}`$, every other monomial tends to
$`0`$. $`\square`$

The hypothesis $`\ell \to \infty`$ is needed: $`P = \tau - 3 \delta`$ vanishes along $`\ell = 3`$.

**Theorem (`not_isSemialgebraic_of_isLUB_section`; a logarithm at a corner).** Let $`y_k`$ be the
least upper bound of the vertical section of a set $`Y \subseteq \mathbb R^2`$ at $`x_k > 0`$. If
$`y_k / x_k \to \infty`$ and $`y_k \le C x_k \log(1/x_k)`$ with $`C > 0`$, then $`Y`$ is not
semialgebraic, even with real parameters.

*Proof.* The point $`(x_k, y_k)`$ is a frontier point of $`Y`$ (`IsLUB.mem_frontier`, module
`Tools/Topology/LUBFrontier`). If $`Y`$ is semialgebraic, then $`P(x_k, y_k) = 0`$ for one
$`P \ne 0`$. With $`\ell_k = y_k/x_k \to \infty`$ and $`x_k \ell_k^d \to 0`$ for every $`d`$ this
contradicts the dominant monomial. $`\square`$

**Theorem (`not_isSemialgebraicSet_of_bondLaws_subset`, `bondLawsNotSemialgebraic`;
`BondLawsNotSemialgebraic`).** For at least three terminals no set $`X`$ with
$`\mathcal P_T \subseteq X \subseteq K_T`$ is semialgebraic, even with real parameters. In particular
neither $`\mathcal P_T`$ nor $`K_T`$ is (`not_isSemialgebraicSet_bondLaws`,
`not_isSemialgebraicSet_bondClosure`).

The proof uses the entropy bound and the failure of all coefficients below two (§7.6,
`rootCov_le_four_negMulLog`, `exists_mem_bondLaws_rootCov_gt`).

*Proof for three terminals* (`not_isSemialgebraicSet_fin_three`). Let
$`\delta(\mu) = \mu(\mathrm{alone}\ 0)`$ and $`\tau(\mu) = \mathtt{rootCov}\ \mu\ 0\ 1\ 2`$, a
polynomial in the masses (`rootCov_fin_three`). If $`X`$ is semialgebraic, so is the image
$`E = \{(\delta(\mu), \tau(\mu)) : \mu \in X\}`$
(`IsSemialgebraicSet.isSemialgebraic_image_alone_rootCov`). By `exists_mem_bondLaws_rootCov_gt` with
the coefficient $`0`$, for every $`L`$ some $`\mu_L \in \mathcal P_3`$ has
$`\delta_L = \delta(\mu_L) > 0`$ and $`\tau(\mu_L) > L \delta_L`$. By `rootCov_le_four_negMulLog`,
$`\tau \le 4 \delta \log(1/\delta)`$ on $`E`$. So the least upper bounds of the sections of $`E`$ at
$`\delta_L`$ satisfy the hypotheses of the last theorem. $`\square`$

*More terminals.* An embedding $`\iota : \mathrm{Fin}\,3 \hookrightarrow T`$ gives
$`X_3 = \{\mu : \mathtt{lawMap}\ \iota\ \mu \in X\}`$ with $`\mathcal P_3 \subseteq X_3 \subseteq K_3`$
(`lawMap_mem_bondLaws`, `lawComap_lawMap`, `lawComap_mem_bondClosure`, §3.5), and $`X_3`$ is
semialgebraic if $`X`$ is, since `lawMap ι` is linear (`IsSemialgebraicSet.preimage_lawMap`).

**Classes with a register.** Semialgebraic sets of vectors are stable under $`\exists y`$ and under
"for arbitrarily small $`t > 0`$" (`IsSemialgebraicSet.setOf_exists_sumElim`,
`IsSemialgebraicSet.setOf_frequently_nhdsGT_zero`). An infinite semialgebraic set of real numbers has
nonempty interior (`IsSemialgebraicSet.nonempty_interior_of_infinite`), so
$`\{1, \tfrac12, \tfrac13, \dots\}`$ is not semialgebraic (`not_isSemialgebraicSet_inv_natCast`).

**Theorem (`RegisterData.IsFor.frequently_passes_iff`, `RegisterData.IsFor.not_isSemialgebraicSet`;
module `Reduction/RegisterSpectrum`).** Let a class of laws have a register in the sense of §10.6,
and let $`X`$ lie between the laws of the class on the terminals of the register and their closure.
The numbers $`s \in (0, 1]`$ at which laws of $`X`$ have small rows for arbitrarily small scales
$`T > 0`$ are exactly the reciprocals of the positive integers. So $`X`$ is not semialgebraic, even
with real parameters.

*Proof.* The bound $`C\, T\, s^{-c}`$ of the register tends to $`0`$ with $`T`$, and the witnesses give
the converse. For semialgebraic $`X`$ this set of numbers would be semialgebraic. $`\square`$

For the site laws this is `siteLawsNotSemialgebraic` (§10.11). For the hub laws more is true. Let
$`V`$ be a set between $`\mathcal P^{\mathrm{hub}}_T`$ and its closure, $`\lvert T \rvert \ge 4`$.
*Formulas with* $`V`$ are built from polynomial equations and inequalities with integer coefficients
and from statements "this vector lies in $`V`$", by "and", "or", "not", and quantifiers over real
numbers (`SetFormula`, `SetFormula.Holds`, `IsDefinableFrom`).

**Theorem (`isDefinableFrom_intCast`, `not_computablePred_setFormula_holds`,
`not_isSemialgebraicSet_of_hubLaws_subset`).** The integers are definable from $`V`$ by such a
formula, no algorithm decides for every sentence with $`V`$ whether it is true, and $`V`$ is not
semialgebraic, even with real parameters.

*Proof.* Choose four terminals. For $`0 < s \le 1`$ laws of $`V`$ satisfy the conditions of the
register of §10.5 at $`s`$ for arbitrarily small scales, with the other terminals never joined to
these four, exactly if $`s`$ is the reciprocal of a positive integer
(`forall_exists_hubPasses_iff`). This is a formula with $`V`$ (`holds_spectrum_iff`), and the integers
are defined from these reciprocals. So a sentence with $`V`$ can say that a polynomial has a zero in
positive integers (`holds_hasZero_iff`). Every set that is definable from a semialgebraic set is
semialgebraic (`isSemialgebraicSet_of_isDefinableFrom`), and the set of the integers is not.
$`\square`$

**Laws of increasing functions of bits.** For a finite ordered set $`P`$ the laws of increasing
functions of $`m`$ independent bits with values in $`P`$ form a semialgebraic set
(`isSemialgebraicSet_finiteImageLawsDim`). For $`P = \{0, 1\}^m`$ with $`m \ge 12`$ no set between the
laws for all numbers of bits and their closure is semialgebraic
(`not_isSemialgebraicSet_of_finiteImageLaws_subset`), so no number of bits is enough for all of them
(`finiteImageLawsDim_ne_of_not_isSemialgebraicSet`). The proof uses the integer test of
`PosetLaws`.

**Sets that are given by a formula** (module `Decidable/FormulaValidity`). An integer polynomial in
the masses becomes a term of ordered rings (`PolyList.toTerm`, `PolyList.eval_toTerm`), primitive
recursively (`PolyList.primrec_toTerm`). If a set $`K`$ of vectors on a finite type is defined by a
first-order formula $`\varphi`$ of ordered rings without parameters, then $`Q \ge 0`$ on $`K`$ exactly
when the sentence $`\neg \exists x\, (\varphi(x) \wedge Q(x) < 0)`$ holds in $`\mathbb R`$, and Tarski's
theorem (`Tarski.realTheoryDecidable`) decides this.

**Theorem (`PolyList.computablePred_forall_nonneg_of_holds_iff`, `computablePred_mem_of_holds_iff`).**
Nonnegativity of integer polynomials on a set defined by a formula without parameters is decidable,
and so is membership of rational vectors in it. One algorithm does this for all formulas
(`computablePred_forall_holds_imp_eval_nonneg`, `computablePred_holds_toFun`).

**Decidable problems.** Here is a list of the sets of laws on which nonnegativity is decidable, also
when the minimum is $`0`$.

- *Degree one (`computablePred_linear_of_bondLaws_subset`, module `LinearValidity`).* On every set
  between $`\mathcal P_n`$ and $`\overline{\mathcal S}_n`$ a polynomial of degree at most one is
  nonnegative exactly if it is so at the point masses
  (`PolyList.forall_nonneg_iff_of_degree_le_one`). The same holds for laws of increasing functions of
  independent bits (`computablePred_linear_of_finiteImageLaws_subset`).
- *One network (`computablePred_forall_isBias_eval_nonneg`, module `NetworkValidity`).* The masses are
  polynomials in the probabilities of the hyperedges. One algorithm receives a network without
  probabilities and a polynomial $`Q`$, and decides whether $`Q \ge 0`$ at its laws for all
  probabilities.
- *Boundedly many hidden vertices (`computablePred_forall_card_hidden_le_eval_nonneg`).* For hub
  networks with $`n`$ terminals and at most $`h`$ hidden vertices, with $`h`$ as input. Parallel edges
  are merged, so one network with an edge for every admissible pair has all these laws
  (`exists_termLaw_hubMemberLists_eq`).
- *Boundedly many bits (`computablePred_forall_nonneg_finiteImageLawsDim`, module
  `TableValidity`).* For the laws of increasing functions of $`m`$ independent bits with values in a
  finite ordered set, with $`m`$ and the ordered set as input.
- *Laws with an exact description (`computablePred_of_mem_iff`, module `ExactDescription`).* For the
  laws of increasing functions of independent bits with values in a chain, in two parallel chains
  between a bottom and a top, and in the partitions of three points
  (`computablePred_finiteImageLaws_linearOrder`,
  `computablePred_finiteImageLaws_twoChains`, `computablePred_finiteImageLaws_setoid_three`).
- *Marked points on the line* (§10.16).

**Three terminals** (module `Decidable/SiteThree`). The laws of increasing functions of independent
bits with values in the partitions of three points are the site laws of three terminals. For them
there is an explicit formula. With the masses $`(b, a_0, a_1, a_2, t)`$ of $`\bot`$,
$`\mathrm{alone}\ 0`$, $`\mathrm{alone}\ 1`$, $`\mathrm{alone}\ 2`$, $`\top`$ (`setoidFinThreeEquiv`),
the formula `cubicFormula` states

```math
x \ge 0, \qquad \sum_\pi x_\pi = 1, \qquad a_0 a_1 + a_0 a_2 + a_1 a_2 \le b t, \qquad (b \le t \wedge C(t)) \vee (t \le b \wedge C(b)),
```

where $`C(m)`$ is $`\prod_i (m + a_i) \le m^2`$ (`cubicAtom`), and it defines `cubicRegion`
(`holds_cubicFormula_iff`). It is quantifier-free (`isQF_cubicFormula`) and built computably with
the formula constructors of `Tarski` and the formula $`s \le t`$ (`Tarski.Formula.le`,
`Tarski.Formula.holds_le`, `Tarski.Formula.isQF_le`, `Tarski.Formula.primrec₂_le`,
`Tarski.Formula.primrec₂_allN`, `Tarski.Formula.primrec₂_exN`; modules
`Tarski/ModelTheory/Formula/Basic` and `Tarski/ModelTheory/Formula/Primrec` of `Tarski`).

**Theorem (`isSemialgebraicSet_cubicRegion`, `isSemialgebraicSet_siteLaws_fin_three`).** The site
laws of three terminals form a semialgebraic set with rational coefficients.

*Proof.* They form the cubic region (`siteLaws_fin_three`, `SiteLawsThree`, §7.7), which the
quantifier-free formula `cubicFormula` defines (`isSemialgebraicSet_of_holds_iff`). $`\square`$

**Theorem (`computablePred_forall_mem_cubicRegion_nonneg`,
`computablePred_forall_mem_siteLaws_fin_three_nonneg`).** Nonnegativity of integer polynomials in
the masses on the site laws of three terminals is decidable.

#### Two decidable classes of pair inequalities

`pairValidityDecidable` works uniformly in the number of terminals for **any** family of
probability laws containing the bond laws. Affine tests reduce to deterministic partitions;
homogeneous tests on strictly increasing pairs reduce to the nonnegative orthant, uniformly
in the degree. The second reduction uses realizability after scaling positive vectors and
continuity at the boundary. `bondPairQuadratic_boundary` gives both decision procedures
(affine and homogeneous quadratic) in the finite matrix coordinates of the reduction, for
any class between the bond pair matrices and their closure. A negative total linear coefficient
of one unordered pair forces a violation at a single weak bond, provided the polynomial has
only linear and quadratic monomials and no diagonal variables
(`exists_bondPairLaws_eval_neg_of_linear_neg`).

### 10.9 Coordinate faces

Module `Undecidability/Faces`, with `Tools/Topology/CompactComponents` and the module `BiasPaths` of
`BernoulliCube`. Background: the coordinate faces in §6.4 of the catalog.

For a set $`Z`$ of partitions, the *coordinate face* of a set of laws is the set of its laws $`\nu`$
with $`\nu(\pi) = 0`$ for every $`\pi \in Z`$. A set of laws is *bias-stable* (`IsBiasStable`) if each
of its laws is the law of a network whose laws at all biases belong to the set. The classes
$`\mathcal S^{(k)}_T`$, $`\mathcal S_T`$, and $`\mathcal P^{\mathrm{hub}}_T`$ are bias-stable
(`isBiasStable_rankLaws`, `isBiasStable_hyperLaws`, `isBiasStable_hubLaws`). The laws of a
bias-stable set and of its closure are nonnegative (`IsBiasStable.nonneg`,
`IsBiasStable.nonneg_of_mem_closure`), and the closure is compact, since a bias-stable set consists
of laws of hyperedge networks (`IsBiasStable.subset_hyperLaws`,
`isCompact_closure_of_subset_hyperLaws`).

**Theorem (`IsBiasStable.exists_joinedIn_pointMass`).** Inside its coordinate face, every law of a
bias-stable set is joined by a path to a point mass $`\delta_\pi`$ with $`\pi \notin Z`$.

*Proof.* An expectation on the cube is affine in the bias of one coordinate
(`BernoulliCube.bernExp_update_bias_eq_endpoints`):

```math
E_{p[i \mapsto s]}[f] = (1 - s)\, E_{p[i \mapsto 0]}[f] + s\, E_{p[i \mapsto 1]}[f].
```

So at one of the end points $`s \in \{0, 1\}`$ the expectation is not larger
(`BernoulliCube.exists_bernExp_update_le`), and on the segment to it it stays below its initial
value (`BernoulliCube.joinedIn_update`). Moving the coordinates one after the other joins $`p`$, among
the biases under which $`E[f] \le \varepsilon`$, to the bias of a word $`\omega`$
(`BernoulliCube.exists_joinedIn_ite`). At the bias of $`\omega`$ the law of a network is the point
mass at the terminal partition of $`\omega`$ (`Network.termLaw_ite`, from
`BernoulliCube.bernExp_ite_word`). For the probability of $`Z`$ and $`\varepsilon = 0`$ this is a path
inside the face (`Network.exists_joinedIn_termLaw`, `IsBiasStable.exists_joinedIn`, with
`lawProb_eq_zero_iff` and `lawProb_single`), and its end point gives $`Z`$ the mass $`0`$, so
$`\pi \notin Z`$. $`\square`$

**Theorem (`IsBiasStable.exists_pointMass_mem_connectedComponentIn`).** Inside the coordinate face
of the closure of a bias-stable set, every law lies in the connected component of a point mass
$`\delta_\pi`$ with $`\pi \notin Z`$.

*Proof.* Suppose that $`\mu`$ does not. The face $`F`$ is compact, so it is covered by disjoint open
sets $`U \ni \mu`$ and $`V`$ with all point masses of $`F`$ in $`V`$
(`IsCompact.exists_isOpen_of_disjoint_connectedComponentIn`, module
`Tools/Topology/CompactComponents`). By compactness some $`\varepsilon > 0`$ puts every law $`\nu`$ of
the closure with $`\nu(Z) < \varepsilon`$ into $`U \cup V`$ (`IsCompact.exists_gt_forall_lt_imp_mem`). A
network law $`\nu \in U`$ near $`\mu`$ with $`\nu(Z) < \min(\varepsilon, \tfrac{1}{2})`$ is joined to a
point mass $`\delta_\pi`$ by a path of network laws under which $`Z`$ has probability at most $`\nu(Z)`$.
Then $`\pi \notin Z`$, so $`\delta_\pi \in V`$, and the path is a connected subset of $`U \cup V`$ that
meets both. $`\square`$

Both theorems hold for $`\mathcal S^{(k)}_T`$, every $`k`$, so for bond networks, and for
$`\mathcal S_T`$, which are bias-stable (`isBiasStable_rankLaws`, `isBiasStable_hyperLaws`).

#### Zero coordinates and entropy monitors

For a set $`E`$ of partitions, `zeroFace E` consists of vectors vanishing on every member of
$`E`$. Intersecting with this face commutes with closure for rank-bounded, bond, hyperedge and
site laws. The quantitative estimates combine semiconvex approximation with pinning rare
outcomes. Rational grids preserve the required zero coordinates. For fixed arity, rank and
event, strict violations on the face are computably enumerable, even for a class lying between
the laws and their closure (`rePred_exists_mem_rankLaws_zeroFace_eval_neg`). If the rank laws
miss the face, the violation predicate is empty. The theorem does not require a nonempty event
or a nonempty intersection.

`exists_penalty_monitors` replaces strict positivity on that face by strict positivity on
unrestricted bond laws with four extra terminals. For the anchor event, `exists_anchor_monitor`
needs only one extra terminal. It uses four distinct labels and assumes the input vanishes on
simplex points of zero mass at the discrete partition. Both layouts use `monitorPoly`; the
uniform degree bound is $`\max(\deg P,1)+4`$. The scale is chosen once for the arity. Two
three-terminal entropy estimates turn the penalty into a bound on the forbidden mass, while
independent fans supply the converse. The sign convention here is strict positivity, not the
strict negativity used to express a violation.

### 10.10 The headline statements and related reductions

As in §5.5, each proposition is defined in a module of statements and proved under the same name with
a lower-case first letter.

| Propositions defined in | Proved in |
|---|---|
| `Undecidability/Statements` | `Undecidability/Main`; `lawSpacesComputablyCompact` in `Undecidability/Compactness/ExplicitLaws` |
| `Undecidability/Site/Statements` | `Undecidability/Site/Main` |
| `Undecidability/Bond/Statements` | `Undecidability/Bond/Main` |
| `Undecidability/Reduction/Statements` | `Undecidability/Reduction/Main` |
| `Undecidability/Pair/Statements` | `Undecidability/Pair/BondMain`, `Undecidability/Pair/SiteMain`, `Undecidability/Decidable/PairValidity/Main` |
| `Undecidability/Lattice/Statements` | `Undecidability/Lattice/Main`, `Undecidability/Lattice/FixedBias/Main`, `Undecidability/Lattice/UniformFlag/Main` |
| `Undecidability/Line/Statements` | `Undecidability/Line/Main` |

In the table $`V`$ is any set with
$`\mathcal P^{\mathrm{hub}}_n \subseteq V \subseteq \overline{\mathcal P^{\mathrm{hub}}_n}`$, or with
$`\mathcal S_n \subseteq V \subseteq \overline{\mathcal S}_n`$ for the site laws. For bond laws $`V`$
lies between $`\mathcal P_n`$ and $`K_n`$. An equation is an integer polynomial $`P`$ of degree at most
$`g`$ in $`b`$ unknowns, and it is solvable if it has a zero in positive integers.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `LawSpacesComputablyCompact` | computable nets of rational laws, uniformly in $`n`$ and $`k`$, for the closures of $`\mathcal S^{(k)}_n`$ and of $`\mathcal S_n`$ | `lawSpacesComputablyCompact_of_le_div_log` | §10.3, §11.4 |
| `HubEquationReduction` | one algorithm turns an equation into a polynomial of degree $`\le 100 bg + 9652 b + 8`$ in the masses of $`n \ge 4b`$ terminals that is negative somewhere on $`V`$ exactly if the equation is solvable | `exists_eval_hubInequality_neg_iff` | §10.6 |
| `HubQuadraticReduction` | the same with pairs $`(L, Z)`$ for $`n \ge b (5 + \max(4, g)) + g + 25`$: solvable $`\iff \sum_j L_j^2 < Z^2`$ somewhere on $`V \iff Z > 0`$, $`\lvert L_j \rvert \le Z`$ somewhere on $`V`$ | `tfae_hubQuadratic` | §10.7 |
| `HubInequalityOfProgram` | every program as a polynomial of degree $`\le 583024`$ for $`232`$ terminals, and as a pair for $`551`$ terminals, that is valid on $`\mathcal P^{\mathrm{hub}}_n`$ exactly if the program does not halt | `isEquationReduction_hubInequality`, `isEquationReduction_hubQuadratic` | §10.6, §10.7 |
| `HubPolynomialComplete` | some $`D`$; for $`n \ge 36`$ violation of degree $`\le D`$ on $`\mathcal P^{\mathrm{hub}}_n`$ is c.e. and every c.e. set reduces to it; nonnegativity not c.e., not decidable | `hubInequality_complete`, `exists_equationsUniversal_nine` | §10.6 |
| `HubQuadraticUndecidable` | $`n \ge 551`$: every c.e. set reduces to violation of the forms $`\sum_j L_j^2 - Z^2`$, $`Z`$ with nonnegative coefficients, and their nonnegativity is not c.e., not decidable; and a computable reduction of c.e. sets to linear systems, feasible on $`\mathcal P^{\mathrm{hub}}_n`$ or infeasible on its closure, so feasibility is undecidable on both | `exists_hubQuadratic_reduction`, `quadratic_of_reduction`, `equationsUniversal_fiftyEight` | §10.7 |
| `SiteEquationReduction`, `SiteQuadraticReduction`, `SiteInequalityOfProgram` | the same three statements for the site laws: $`n \ge 313 b + 4`$; $`n \ge (314 + 3q) b + 3m + 92`$; $`18158`$ and $`5256`$ terminals | `exists_eval_siteInequality_neg_iff`, `tfae_siteQuadratic` | §10.6, §10.7, §10.11 |
| `SitePolynomialComplete` | some $`D`$; for $`n \ge 2821`$ violation of degree $`\le D`$ on $`V`$ is c.e. and every c.e. set reduces to it; nonnegativity not c.e., not decidable | `siteInequality_complete`, `exists_equationsUniversal_nine` | §10.6, §10.11 |
| `SiteQuadraticUndecidable` | $`n \ge 5256`$: the forms $`\sum_j L_j^2 - Z^2`$ and linear feasibility on $`V`$, as in `HubQuadraticUndecidable` | `exists_siteQuadratic_reduction`, `quadratic_of_reduction`, `equationsUniversal_fourteen` | §10.7, §10.11 |
| `BondLawsNotSemialgebraic` | $`\lvert T \rvert \ge 3`$ and $`\mathcal P_T \subseteq X \subseteq K_T`$: $`X`$ not semialgebraic, even with real parameters | `not_isSemialgebraicSet_of_bondLaws_subset` | §10.8 |
| `SiteLawsNotSemialgebraic`, `SiteIntegersDefinable` | $`\lvert T\rvert\ge36`$: every intermediate site class defines the integers and is not semialgebraic; formula validity is undecidable | `isDefinableFrom_intCast_siteLaws`, `not_computablePred_setFormula_holds_siteLaws` | §10.11 |
| `BondFaceEquationReduction` | one algorithm turns an equation into a polynomial with one degree bound, such that the equation has a positive integer solution exactly if the polynomial is negative somewhere on $`V`$ in the eight-terminal anchor face | `bondFaceEquationReduction` | §10.19 |
| `BondEquationReduction` | from $`9`$ terminals on, one degree bound and one algorithm for the unrestricted bond laws $`\mathcal P_n \subseteq V \subseteq K_n`$ | `bondEquationReduction` | §10.19 |
| `BondPolynomialComplete` | some $`D`$; from $`9`$ terminals on violation of degree $`\le D`$ on $`V`$ is c.e.-complete; nonnegativity not c.e., not decidable | `bondPolynomialComplete` | §10.19 |
| `BondInequalityOfProgram` | an inequality on $`\mathcal P_9`$ valid exactly for nonhalting on input zero | `bondInequalityOfProgram` | §10.19 |
| `BondIntegersDefinable` | from $`8`$ terminals on, the integers are definable and positive primitive satisfiability is c.e.-hard | `bondIntegersDefinable` | §10.19 |
| `BondPairLawsNotSemialgebraic` | $`\lvert T \rvert \ge 4`$ and $`\mathcal B_T \subseteq X \subseteq \overline{\mathcal B_T}`$ for the pair matrices: $`X`$ not semialgebraic | `bondPairLawsNotSemialgebraic` | §10.20 |
| `BondPairEquationReduction`, `BondPairPolynomialComplete`, `BondPairInequalityOfProgram` | from $`6451`$ terminals on, the same three statements for the pair matrices of bond networks | `bondPairEquationReduction`, `bondPairPolynomialComplete`, `bondPairInequalityOfProgram` | §10.20 |
| `BondPairQuadraticReduction`, `BondPairQuadraticUndecidable` | for all sufficiently large $`n`$: equations reduce to violation of `IsPairQuadratic` tests, which is c.e.-complete; validity is not c.e. or decidable | `bondPairQuadraticReduction`, `bondPairQuadraticUndecidable` | §10.20 |
| `SitePairEquationReduction`, `SitePairPolynomialComplete` | $`b + 276000 \le n`$, degree $`\le \max(8, 2g + 2)`$; and for $`n \ge 276009`$ one degree bound: violation c.e.-complete on the pair matrices of site networks | `sitePairEquationReduction`, `sitePairPolynomialComplete` | §10.20 |
| `SitePairQuadraticUndecidable` | for all sufficiently large $`n`$: the same for reduced quadratics in the pair matrices of site networks | `sitePairQuadraticUndecidable` | §10.20 |
| `PairValidityDecidable` | for every family $`\mathcal L_n`$ of probability laws on $`\mathrm{Setoid}\,(\mathrm{Fin}\,n)`$ with $`\mathcal P_n \subseteq \mathcal L_n`$: affine inequalities and homogeneous inequalities of any degree in strictly increasing pairs are decidable on $`\mathcal L_n`$ | `pairValidityDecidable` | §10.8 |
| `PairPolynomialReduction` | one algorithm turns an equation into a pair polynomial that is negative at some placement on $`\mathbb Z^d`$, $`d \ge 2`$, exactly when $`0 < p < p_c`$ and the equation is solvable | `Lattice.not_valid_pairPolynomial_iff` | §10.12 |
| `PairValidityUndecidable` | $`d \ge 2`$, some $`N`$ and $`D`$: for every set $`I`$ of biases that meets $`(0, p_c)`$ validity at all $`p \in I`$ is not decidable, and for $`N`$ labels and degree $`\le D`$ not c.e.; one reduction for all $`I`$ | `Lattice.isEquationReduction_pairPolynomial`, `exists_equationsUniversal_nine` | §10.12 |
| `PairInequalityOfProgram` | one algorithm turns a program into a pair polynomial, with a number of labels and a degree that depend only on $`d`$, that fails to be valid at $`p`$ exactly when $`0 < p < p_c`$ and the program halts | the same | §10.12 |
| `FixedBiasPairReduction` | $`d \ge 2`$ and $`0 < p < p_c(d)`$: a computable map from equations with $`b`$ unknowns of degree $`\le g`$ to pair polynomials on $`b + 4`$ labels, of degree $`\le b + 2\max(g, 3) + 4`$, not valid at $`p`$ exactly if the equation is solvable; for arbitrary equations $`10`$, $`11`$ and $`12`$ labels in dimensions $`2`$, $`3`$ and higher | `fixedBiasPairReduction` | §10.17 |
| `UniformPairReduction` | one computable map for all positive subcritical biases, with $`N(d, b)`$ labels and degree bounded in terms of $`(d, b, g)`$: a root gives a violation at each such bias, and a violation at or below $`p_c`$ gives a root | `uniformPairReduction` | §10.18 |
| `LineEquationReduction` | an equation becomes a polynomial of degree $`\le 2g + 2`$ in the bias and $`n \ge b`$ connection probabilities on $`\mathbb Z`$ that is negative somewhere exactly if the equation is solvable | `Line.tfae_equation` | §10.16 |
| `LineValidityUndecidable` | validity on $`\mathbb Z`$, with the bias visible, is not c.e., not decidable for $`10`$ sites and some degree, and for $`59`$ sites and the degree $`10`$ | `Line.isEquationReduction` | §10.16 |

The other theorems of this chapter are library theorems, stated in their sections.

### 10.11 Site percolation

Modules of `Undecidability/Site`. The names of the register are in the namespace `SiteRegister`, and
those of its executable rows in `SiteRows`; the headline theorems are in `Percolation`. Source:
Theorem 6.3 of the catalog.

Site percolation, or equivalently percolation on networks of hyperedges, gives more laws than bond
percolation, and for it the problems are undecidable without a restriction on the hidden vertices.
Write $`\mathcal S_n`$ for the site laws of $`n`$ terminals.

**Theorem (`sitePolynomialComplete`; `SitePolynomialComplete`).** There is $`D`$ such that for every
$`n \ge 2821`$ and every set $`V`$ with $`\mathcal S_n \subseteq V \subseteq \overline{\mathcal S}_n`$:
the integer polynomials of degree at most $`D`$ that are negative at some law of $`V`$ form a computably
enumerable set to which every computably enumerable set reduces; the polynomials of degree at most
$`D`$ that are nonnegative on $`V`$ do not form a computably enumerable set; and nonnegativity on $`V`$ is
not decidable.

**Theorem (`siteQuadraticUndecidable`; `SiteQuadraticUndecidable`).** For every $`n \ge 5256`$ and
every such $`V`$ the same holds for the forms $`\sum_j L_j^2 - Z^2`$ with integer linear forms $`L_j`$ and
$`Z`$, $`Z`$ with nonnegative coefficients, and feasibility on $`V`$ of linear systems with one strict
inequality is not decidable. Every computably enumerable set $`W`$ has a computable reduction to
linear systems that are feasible on $`\mathcal S_n`$ for the members of $`W`$, and not even on
$`\overline{\mathcal S}_n`$ for the others.

**Theorem (`siteIntegersDefinable`, `siteLawsNotSemialgebraic`).** For at least $`36`$ terminals and every set $`V`$
between the site laws and their closure, the integers are definable from $`V`$ in the ordered real
field with a predicate for $`V`$, and already the positive integral reciprocals are definable
(`isDefinableFrom_inv_natCast_siteLaws`). So $`V`$ is not semialgebraic, and validity of the formulas
of this expansion for all assignments is not decidable. The construction is given at the end of this
section.

**Plan.** As for hub laws, the core is a *register*: finitely many conditions on a law, with
parameters $`s`$ and $`t`$, that force $`1/s`$ to be close to a positive integer when $`t`$ is small, and
that suitable networks satisfy at $`s = 1/k`$. The register of §10.5 counts the hubs of a star
network, and its soundness rests on the star presentation of the hub laws, which site laws do not
have. The register for sites has $`312`$ terminals and counts *names*.

1. *The networks.* The terminals form $`156`$ pairs, called *ports*. In the network with $`k`$ names, a
   port that is switched on carries a random name from $`\{1, \dots, k\}`$, and the connections
   between ports tell how their names compare ($`<`$, $`=`$ or $`>`$), but nothing else about them. The
   ports form four groups of $`39`$, and a group counts only when all its ports carry the same name.
   The conditions of the register are the probabilities of the comparisons between two, three and
   four groups, and between one further port and groups, with $`s`$ in place of $`1/k`$.
2. *Soundness.* Take any law that satisfies the conditions with some $`s \in (0, 1]`$. There are no
   names any more, only comparisons with the right statistics. If all ports are on, the event that
   the four groups count and are pairwise equal has the probability $`s^{155}`$. The proof splits this
   event into *classes*, which play the role of the names, and shows that every class has the
   probability $`s^{156}`$ or $`0`$. So the number of classes is close to $`s^{155} / s^{156} = 1/s`$.
3. *Consequences.* The reductions of §10.6 and §10.7 use $`9\cdot313+4=2821`$ terminals for
   Jones's nine unknowns and $`14\cdot365+146=5256`$ for the pair $`(14,226572)`$. The proof
   of definability uses a smaller construction, given below.

The proof of soundness is not that of the source. It needs the most precise conditions of the
register only up to $`t^{2^{20}}`$, and this precision determines the length of the squaring chain of
§10.7 and so the last number of terminals.

#### The register

Modules `Site/Defs`, `Site/Ports`, `Site/Rows`, and `Site/ExplicitRegister`, and the module
the module of weak orders of `PosetLaws`.

**Ports.** A port is a pair of terminals $`x = (g, c, r)`$ (`Port`). There are four *groups* $`g`$,
three *chunks* $`c`$ in every group, and thirteen indices $`r`$ modulo $`13`$ in every chunk. Each chunk
$`c`$ belongs to a cyclic order of the four groups, in which a group $`g`$ has two *neighbours* and one
*opposite* group (`opposite`). The *opponents* of a port in the chunk $`c`$ of $`g`$ are the two
neighbours of $`g`$ (`Opponent`). Two different groups are neighbours in two of the three chunks and
opposite in the third.

**Designated ports.** Let $`g'`$ be an opponent of $`x = (g, c, r)`$, and let $`a \in \{<, =, >\}`$ be a
*sign*. One port of the chunk $`c`$ of $`g'`$ is *designated* for $`x`$ and $`a`$ (`mate`): its index is $`r`$
plus a shift that depends on $`a`$. For $`g < g'`$ the shifts of the signs $`(<, =, >)`$ are $`(1, 0, 4)`$
or $`(2, 0, 7)`$, alternately along the four edges of the cyclic order (`shift`). For $`g > g'`$ the
designation is reversed: $`y`$ is designated for $`x`$ and $`a`$ exactly when $`x`$ is designated for $`y`$
and the reversed sign $`\bar a`$ (`mate_mate`). The twelve differences of two shifts in one of the
triples are the twelve nonzero residues modulo $`13`$, each once. Hence two ports have at most one
common designated port in a given group (`sign_eq_of_two_common_mates`).

**Events.** Let $`\pi`$ be a partition of the $`312`$ terminals.

- The *guard* of a port is on if its two terminals are joined (`guard`). Two ports are *linked* if
  their first terminals are joined (`link`).
- The *sign bit* $`a`$ of a port $`x`$ against an opponent $`g`$ is on if $`x`$ is linked to the port of $`g`$
  that is designated for $`x`$ and $`a`$ (`signBit`). The *matching bit* $`a`$ of $`g`$ against $`g'`$ is on
  if the sign bits $`a`$ of all ports of $`g`$ with the opponent $`g'`$ are on (`matching`). It is the
  same event as the matching bit $`\bar a`$ of $`g'`$ against $`g`$ (`matching_comm`).
- A port *reports* $`a`$ against an opponent if its sign bit $`a`$ is on and the two others are off
  (`reports`). A group reports $`a`$ against another group if all its ports with this opponent do
  (`groupReports`).
- A group *collapses* if in every chunk of it some port is linked to a port of another chunk of the
  group (`collapse`). Otherwise it is *displayed*. In the networks, a displayed group whose ports
  are all on has one name in common.

Guards, links, bits, and collapses are increasing events; displays and reports are not. The
soundness proof works with five kinds of increasing events, the *local tests* (`LocalTest`,
`LocalTest.isUpperSet_event`). Each of them is read when certain *active* ports are on and all
others are off:

- on one group: its collapse;
- on two groups: the collapse of one of them; and the union of this event with a matching bit;
- on a group $`g`$ and a port $`x`$ with the opponent $`g`$: the collapse of $`g`$; and its union with a
  sign bit of $`x`$ against $`g`$.

**The conditions (`IsRegisterLaw`).** They have parameters $`s`$ and $`t`$. The *pattern* of a set $`A`$
of ports is the event that exactly the guards of $`A`$ are on.

- *Precise conditions*, with an absolute error $`\tau`$: every guard has probability $`t`$, two guards
  are on together with probability $`t^2`$, and the local tests do not feel one further guard: for a
  local test with the active ports $`A`$ and a port $`y \notin A`$, the probabilities of the test
  together with the patterns $`A`$ and $`A \cup \{y\}`$ are as $`1 - t`$ to $`t`$.
- *Tables*, with an error $`\eta`$ relative to the probability $`t^{\lvert A \rvert}`$ of the pattern.
  The port $`x`$ has the listed groups as opponents, and the weight of a report is $`s`$ for $`=`$ and
  $`\tfrac{1 - s}2`$ for $`<`$ and for $`>`$:

| Pattern | Event | Probability divided by $`t^{\lvert A \rvert}`$ |
|---|---|---|
| one group | it is displayed | $`s^{38}`$ |
| two groups | the first is displayed; both are | $`s^{38}`$; $`s^{76}`$ |
| two groups | both displayed, the first reports $`a`$ | $`s^{76}`$ times the weight of $`a`$ |
| three groups | all displayed, reports of the weak order $`o`$ | $`s^{114} w_o(s)`$ |
| four groups | all displayed, all reports are $`=`$ | $`s^{155}`$ |
| a group and a port $`x`$ | displayed, $`x`$ reports $`a`$ | $`s^{38}`$ times the weight of $`a`$ |
| two groups and a port $`x`$ | displayed, reports of the weak order $`o`$ | $`s^{76} w_o(s)`$ |
| two groups and a port $`x`$ | displayed, contradictory reports | $`t\, s^{76} (1 - s)(1 + 3s)(1 - 2s)/6`$ |

Here $`w_o(s)`$ is $`s^2`$, $`s (1 - s)/2`$ or $`(1 - s)(1 - 2s)/6`$ for a weak order $`o`$ of three objects
with one, two or three ranks (`orderWeight₃`). If $`1/s`$ is an integer, this is the probability of
the order $`o`$ for three independent uniform names out of $`1/s`$. The reports of $`o`$ are the signs
with which $`o`$ compares the three objects. These are the three groups, or $`x`$ and its two opponents;
in the second case the sign between the opponents is read from the matching bits.

The last row adds the probabilities of ten *contradictory reports* (`doubleReports`,
`doubleWeight`). Let $`\varepsilon`$ be one of the strict signs $`<`$, $`>`$. In five cases the bits put
$`x`$ on the side $`\varepsilon`$ of the extreme opponent on this side (the lower one if $`\varepsilon`$
is $`<`$), but not on the side $`\varepsilon`$ of the other opponent. The signs of $`g`$ against $`g'`$, of
$`x`$ against $`g`$, and of $`x`$ against $`g'`$ are then

```math
(\varepsilon, \varepsilon, =), \quad (\varepsilon, \varepsilon, \bar\varepsilon), \quad (\bar\varepsilon, =, \varepsilon), \quad (\bar\varepsilon, \bar\varepsilon, \varepsilon), \quad (=, \varepsilon, \bar\varepsilon).
```

The row takes these five for both values of $`\varepsilon`$, so two of the cases are counted twice. It
is of a smaller order in $`t`$ than the others, and so is its error, $`\eta\, t`$ relative to the
pattern: in the networks a port has contradictory reports only if it carries two names.

**Statements.** The register has two halves.

- *Soundness* (`exists_nat_of_isRegisterLaw`): a law in the closure of the laws of increasing
  functions of independent bits, for example of the site laws, that satisfies the conditions with
  $`0 < t < 2^{-156}`$, $`0 < s \le 1`$, $`\tau = t^{2^{20}}`$ (`precision`) and $`\eta = \sqrt t`$ has a
  positive integer $`k`$ with
  $`\lvert 1/s - k \rvert \le 8 \cdot 10^7\, t^{1/1024} s^{-4096}`$.
- *Witnesses* (`exists_mem_siteLaws_isRegisterLaw`): for every $`k \ge 1`$ and all small $`t`$ some
  site law satisfies the conditions with $`s = 1/k`$, $`\tau = 0`$ and $`\eta = O(t)`$; the constant may
  depend on $`k`$.

**The register as data** (`siteRegister_isFor`). The conditions are bounds for finitely many rows,
linear forms in the masses with coefficients that are integer polynomials in $`s`$ and $`t`$, after
multiplication by $`6`$. An algorithm lists them: the precise rows `SiteRows.high` and the rows of the
tables `SiteRows.low` (`SiteRows.isRegisterLaw_iff_rows`). An event that is not a connection event,
such as a display, is given by a formula, a Boolean combination of connections, and inclusion and
exclusion write its probability as an integer combination of probabilities of connection events
(`ConnFormula`, `ConnFormula.expand`, module `Reduction/ConnFormula`). With $`t = T^{1024}`$ the two
halves say that these rows are a register for the site laws in the sense of §10.6 (`siteRegister`),
and this is all that the reductions use.

#### Networks that satisfy the conditions

Modules `Site/Network/*`.

**The network.** Let $`k \ge 1`$ be the number of names. The graph `netGraph k` has the terminals,
which are always open, and one site $`(x, a)`$ for every port $`x`$ and every name $`a \le k`$. The site
$`(x, a)`$ is joined to both terminals of the port $`x`$. Two sites $`(x, a)`$ and $`(y, b)`$ are joined
(`SiteAdj`) if $`x`$ and $`y`$ lie in different chunks of one group and $`a \ne b`$, or if $`y`$ is the port
that is designated for $`x`$ and for the sign of $`a`$ compared with $`b`$. Let $`N_x`$ be the set of the
open names at $`x`$. The open sites of a port are joined through its terminals. So the partition of
the terminals is determined by a relation on the ports: $`x`$ and $`y`$ are *adjacent* (`PortAdj`) if
they carry adjacent open sites. The guard of $`x`$ is on exactly when $`N_x \ne \varnothing`$, and two
ports are linked exactly when a chain of adjacent ports joins them (`hitPartition_mem_guard_iff`,
`hitPartition_mem_link_iff`).

**Theorem (deterministic facts).** Let $`N_x`$ be any sets of open names, and let all ports that are
not mentioned be off.

1. A displayed group whose ports are all on is *synchronized*: all its ports carry one and the same
   name (`exists_synchronized_of_notMem_collapse`; here the other ports are arbitrary).
2. Synchronized groups are displayed, also if one further port is on
   (`mem_display_of_synchronized`). A synchronized group is displayed if a second group is on, with
   any names (`mem_display_singleton`).
3. Two or three synchronized groups report the signs of their names against each other
   (`mem_groupReports_of_card_le`). Four synchronized groups all report $`=`$ exactly when their names
   agree (`forall_mem_groupReports_one_iff`).
4. The sign bits of a port against synchronized opponents are exactly the signs of its names against
   theirs (`mem_signBit_iff`).
5. If exactly the active ports of a local test are on, then one further port does not change whether
   the test holds (`mem_event_update_iff`).

*Proof.* A function $`\kappa`$ of the ports that is constant along adjacent ports has the same value
at linked ports (`apply_eq_of_hitPartition_mem_link`). So every statement that two ports are *not*
linked is proved by one choice of $`\kappa`$.

1. If $`g`$ is displayed, no port of some chunk is adjacent to a port of another chunk, so every name
   in this chunk equals every name outside it.
2. Synchronized groups have no inner adjacency, and adjacent ports of different groups lie in one
   chunk. So the links of a chunk without the further port stay in this chunk; $`\kappa`$ is the
   indicator of the chunk. If a second group is on, use the chunk in which the two groups are
   opposite: there the ports of the synchronized group are adjacent to no port.
3. Let the group $`g_0`$ be off. In the chunk $`c`$ every adjacency between the three other groups
   involves the group opposite to $`g_0`$, so there is no cycle, and the shifts that belong to the
   signs of the names are differences $`\theta(g') - \theta(g)`$ of a function of the groups
   (`exists_potential`). Then $`\kappa(g, c, r) = r - \theta(g)`$ is constant along adjacent ports of
   the chunk $`c`$. A link that is designated for another sign would join different values of
   $`\kappa`$, because the three shifts are different (`mem_reports_of_potential`). For four groups
   with one name all shifts are $`0`$, and $`\theta = 0`$ serves. If two of the four names differ, the
   sign bits of their true sign are on, and this sign is not $`=`$.
4. The two opponents of $`x`$ are opposite to each other in the chunk of $`x`$, so the ports adjacent to
   $`x`$ are adjacent only to $`x`$, and $`\kappa`$ can be the indicator of $`x`$ and these ports.
5. If a full group of the test is not synchronized, it collapses in both configurations by fact 1,
   and the test holds in both. Otherwise the groups are displayed in both, by the argument of fact 2
   in a chunk that contains neither the further port $`y`$ nor the port of the test. A matching bit is
   the sign of the names, by the argument of fact 3 in a chunk that does not contain $`y`$ and in
   which the two groups are neighbours (`mem_matchingReports`). There remain the sign bits of $`x`$
   against $`g`$. The ports $`x`$ and $`y`$ are not adjacent if both have designated ports in $`g`$, because
   a cyclic order of four groups has no triangle. So a false link of $`x`$ to a designated port in
   $`g`$, through $`y`$, would need two common designated ports of $`x`$ and $`y`$ in $`g`$, and there is at
   most one (`mem_link_mate_iff_portAdj`). $`\square`$

**Theorem (`isRegisterLaw_networkLaw`).** Open all sites independently with
probability $`1 - (1 - t)^{1/k}`$. For $`k \ge 1`$ and $`0 < t < 1`$ the law of this network satisfies the
conditions with $`s = 1/k`$, $`\tau = 0`$ and $`\eta = 1560 \cdot 2^{156 k}\, t`$.

*Proof.* A port is on with probability exactly $`t`$, and different ports are independent; this and
fact 5 give the precise conditions (`hitProb_insert`). For the tables one needs the first order in
$`t`$. If all families $`(N_x)`$ in an event have at least $`M \le 156`$ names in total, and $`F`$ of them
have exactly $`M`$, then the probability of the event is $`F\, (t/k)^M`$ up to
$`156 \cdot 2^{156 k}\, t^{M+1}`$ (`abs_hitProb_sub_le`). It remains to count the families of least
size with the facts 1–4 (`card_synchronized`, `card_synchronized_port`, `card_two`).

- Displayed groups carry one name each. So $`M = 39 m`$ for $`m`$ displayed groups, and $`M = 39 m + 1`$
  with a further port. The families with a given weak order of the names are counted by order
  embeddings (`card_filter_order`).
- If only the first of two groups has to be displayed, the ports of the second one have arbitrary
  names. This gives $`M = 78`$ and $`k^{40}`$ families.
- For contradictory reports the port has two names, so $`M = 80`$. The number of choices of the names
  of the two groups and of the port, added over the ten cases, is
  $`6 \binom k3 + 4 \binom k4`$, which is $`k^4`$ times the weight in the table
  (`sum_card_doubleReports`). $`\square`$

#### Soundness, first part: from the tables to functions on a cube

Modules `Site/Fields/*` and `Site/Tables/*`, with `BernoulliCube/Increments` of
`BernoulliCube`, and the penalty projection and localization tools of `PosetLaws`.

**The difficulty.** The tables speak about *exact patterns*: exactly the guards of $`A`$ are on.
Different tables use different patterns, and events on different patterns cannot be compared
directly. The solution is to replace every test by an increasing function on the whole cube that
does not feel the guards outside its own pattern, and to condition on *all* guards being on.

**Setups.** A law as in the statement on soundness is approximated by the law of an increasing function of
finitely many independent bits, with twice the errors (`Setup`, `exists_setup`). On a setup $`G_y`$ is
the indicator of the guard of $`y`$ and $`G_A = \prod_{y \in A} G_y`$ (`Setup.guards`). $`\mathbb E_H`$ is
the expectation conditional on all guards (`Setup.EH`), with the covariance $`\mathop{\mathrm{cov}}\nolimits_H`$
(`Setup.covH`), and $`\mathbb E_A`$ the expectation conditional on the pattern $`A`$ (`Setup.EP`). All
thresholds for $`t`$ are independent of $`s`$, of the number of bits, and of the function. The guards
are only pairwise almost uncorrelated, and this suffices by *Newman's inequality*: if the increments
of $`f`$ and $`f'`$ between comparable points are bounded by those of $`V`$ and $`V'`$, then
$`\lvert \mathop{\mathrm{cov}}(f, f') \rvert \le \mathop{\mathrm{cov}}(V, V')`$
(`BernoulliCube.IncrementLE.abs_bernCov_le`). So exact patterns with $`r`$ ports have the probability
$`t^r (1 - t)^{156 - r}`$ up to $`t^{998}`$ (`Setup.abs_bernExp_activePattern_sub_le`).

**Localization (`Setup.exists_fields`).** Every local test $`J`$ with the active ports $`A`$ is replaced
by an increasing function $`\mathrm{loc} J`$ with $`0 \le \mathrm{loc} J \le G_A`$. It is close to the
indicator of $`J`$ on the pattern $`A`$ and has covariance at most $`t^{900}`$ with every guard outside
$`A`$. The construction starts with the indicator of $`J`$ times $`G_A`$ and treats the guards outside $`A`$
one after another. One step takes the present function $`f`$ and a guard $`G`$ and replaces $`f`$ by
$`G_A \cdot R f`$, where

```math
R f = \frac{P\bigl(f (1 - G) + G - \Lambda (G - \mathbb E G)\bigr) - \mathbb E G}{1 - \mathbb E G},
```

$`P`$ is the isotonic projection, the nearest increasing function in mean square, and $`\Lambda \ge 1`$
is a *penalty*.

- *After the step the guard $`G`$ is hardly felt.* The penalty forces the covariance of $`R f`$ with $`G`$
  to be at most $`1/(4 \Lambda (1 - \mathbb E G))`$ (`PosetLaws.Tools.bernCov_guardReset_self_le`), and
  a later step at most doubles the covariances with the other guards
  (`PosetLaws.Tools.bernCov_localize_le`).
- *On the pattern $`A`$ the step hardly changes $`f`$.* A function that has a small covariance with $`G`$
  is close to its image under $`R`$ (`PosetLaws.Tools.bernExp_guardReset_sub_sq_le`). This is applied to
  the function that is $`f`$ where the other guards outside $`A`$ are off, and $`1`$ elsewhere. The
  precise condition on one further guard says that this function has a small covariance with $`G`$
  (`PosetLaws.Tools.bernExp_onOff_mul_abs_localizeStep_sub_le`).
- *The penalties decrease along the list of guards.* A step with the penalty $`\Lambda`$ disturbs the
  condition for the remaining guards by the order $`1/\Lambda`$, and this has to stay small when it is
  multiplied by the next penalty. If $`j`$ guards remain, the penalty is $`t^{-1804 j}`$. The
  covariances of the guards have to stay small when they are multiplied by the square of the largest
  penalty, and this is what the precision $`t^{2^{20}}`$ is for: $`1804 \cdot 314 < 2^{20}`$
  (`PosetLaws.Tools.bernExp_onOff_mul_abs_localize_sub_le`).

**Averages over a port.** Let $`B`$ be increasing with $`0 \le B \le G_x`$. The function
$`U = P(B - \Lambda (G_x - \mathbb E G_x)) / \mathbb E G_x`$ is increasing with values in $`[0, 1]`$, it
hardly feels $`G_x`$, and

```math
0 \le \mathbb E[B V] - \mathbb E G_x\, \mathbb E[U V] \le \Lambda \mathop{\mathrm{cov}}(G_x, V)
```

for every increasing $`V`$ (`Setup.IsAverage`, `PosetLaws.Tools.bernExp_guardAverage_mul_mem`). It is
the *average* of $`B`$ over the port $`x`$. If $`B`$ is a report of $`x`$, one may think of $`U`$ as the
chance of this report for a new, independent draw of the name of $`x`$.

**Tests** (`Fields/Tests`, `Fields/Calculus`, `Fields/Persistence`). A *test* on $`A`$ is an
increasing function with values in $`[0, 1]`$ that hardly feels the guards outside $`A`$: its
covariances with them are tiny (`Setup.IsTest`). A *Lipschitz test* with the constant $`M`$ has values
in $`[-1, 1]`$ and increments at most $`M`$ times those of a test (`Setup.IsLipTest`); the difference of
two tests is one with $`M = 2`$. They have four properties, up to tiny errors.

- *Exact patterns.* $`\mathbb E_A f = \mathbb E_H f`$ for a Lipschitz test $`f`$ on $`A`$
  (`IsLipTest.abs_EP_sub_EH_le`). So functions from different patterns are compared under one
  expectation.
- *Association.* $`\mathop{\mathrm{cov}}\nolimits_H(V, V') \ge 0`$ for tests on disjoint sets of ports
  (`IsTest.neg_le_covH`).
- *Newman's inequality.* If the increments of $`f`$ and $`f'`$ are at most $`M`$ and $`M'`$ times those of
  tests $`V`$ and $`V'`$ on disjoint sets, then
  $`\lvert \mathop{\mathrm{cov}}\nolimits_H(f, f') \rvert \le M M' \mathop{\mathrm{cov}}\nolimits_H(V, V')`$ (`abs_covH_le`).
- *Persistence.* The localized test $`\mathrm{loc} J`$ lies below the indicator of $`J`$ on the whole
  cube, although it was built from $`J`$ on one pattern only (`Fields.bernExp_loc_mul_one_sub_ev_le`,
  from `IsTest.bernExp_mul_one_sub_le`). For a further guard is almost uncorrelated with
  $`\mathrm{loc} J`$, and by Harris' inequality it does not make the increasing event $`J`$ less likely.

**The tables on the localized functions** (`Tables/*`). From now on the *fields* are the following
functions with values in $`[0, 1]`$.

- $`\varphi_g`$ is the localized collapse of $`g`$.
- $`m^a_{gg'}`$ is the matching bit $`a`$ on the display: the localized test "a collapse of $`g`$ or $`g'`$,
  or the matching bit $`a`$" minus the localized test "a collapse of $`g`$ or $`g'`$" (`Fields.m`).
- $`b^a_{xg} = B^a_{xg} - B^0_{xg}`$ is the sign bit $`a`$ on the display, where $`B^a_{xg}`$ is the
  localized test "a collapse of $`g`$, or the sign bit $`a`$ of $`x`$ against $`g`$" and $`B^0_{xg}`$ is the
  localized collapse of $`g`$, read beside $`x`$ (`Fields.b`).
- $`w^a_{xg}`$ is the *averaged* sign bit: the average of $`B^a_{xg}`$ over the port $`x`$ minus that of
  $`B^0_{xg}`$ (`Fields.w`).

So $`m`$, $`b`$ and $`w`$ are Lipschitz tests with the constant $`2`$, and
$`m^a_{gg'} = m^{\bar a}_{g'g}`$ (`Fields.m_comm`).

All tables pass to the fields by one argument. Let disjoint events $`Q_i`$ have the probabilities
$`c_i`$ on a pattern, and let $`U`$ have a mean of at most $`\sum_i c_i`$ and be $`1`$ on every $`Q_i`$
(`Setup.Exhausts`). Then outside the events there is no room left under $`U`$. So if $`0 \le f \le U`$
and $`f`$ is close to a constant $`r_i`$ on $`Q_i`$, then $`\mathbb E f \approx \sum_i r_i c_i`$
(`Exhausts.abs_EP_sub_le`, `Exhausts.abs_EH_sub_le`).

- *One pair.* For two groups, or a port and an opponent, let $`U`$ be the display and let the $`Q_a`$ be
  the three reports. The argument shows that the three bits add up to the display
  (`IsTriple.EH_defect_le`). So the bits read every report, also on larger patterns: where the
  groups are displayed and only the bit $`a`$ is on, the two other localized bits vanish by
  persistence, and the localized bit $`a`$ is $`1`$ (`IsTriple.reads`).
- *Three objects.* For three groups, or a port and its two opponents, let $`U`$ be the display of the
  groups and let the $`Q_o`$ be the $`13`$ weak orders. Every bit has the value $`0`$ or $`1`$ on every
  $`Q_o`$, and functions with known values are closed under products and complements (`Setup.Reads`).
  This gives the means of the products of bits.

**Theorem (`Fields.facts`).** For $`t \le 10^{-6}`$ the tables hold for the fields under
$`\mathbb E_H`$, with the error $`10^4 \sqrt t`$ (`Fields.Facts`).

They include: the collapses of two groups are almost uncorrelated (`Fields.abs_covH_collapse₁_le`);
the joint table of a matching bit and a sign bit (`Fields.abs_EH_m_mul_b_sub_le`); ties, the
matching bits of the sign $`=`$, are transitive (`Fields.EH_tie_trans_le`); three groups are tied with
probability $`s^{116}`$ (`Fields.abs_EH_tie_three_sub_le`). The ten contradictory reports have a mean
of the order $`t`$, which is smaller than these errors. There the fields are compared with the events
directly, by persistence: the ten means $`\mathbb E_H[m^a_{gg'} B^u_{xg} B^v_{xg'}]`$ add up to at
most $`t`$ times $`s^{76} (1 - s)(1 + 3s)(1 - 2s)/6`$ plus the error (`Fields.EH_double_le`,
`Fields.sum_EH_double_le`).

#### Soundness, second part: at tied opponents the chance of a tie is $`s`$

Modules `Site/Ties/*`. In this part $`e = 10^4\, t^{1/4}`$ with $`t \le 10^{-16}`$, and $`\approx`$ means
equality up to $`O(e)`$. The tables and the statements on averages hold with the error $`e`$
(`Fields.AverageFacts`, `Fields.Facts.averageFacts`).

**Averages against other functions** (`Ties/PortAverage`). Against a Lipschitz test $`f`$ with the
constant $`M`$ that hardly feels $`G_x`$ the average replaces the raw bit:
$`\lvert \mathbb E_H[(b^a_{xg} - w^a_{xg}) f] \rvert \le (M + 1) e`$ (`AverageFacts.b_sub_w`). Indeed,
let $`U`$ be the average of $`B`$ over $`x`$. Then $`\mathbb E_H[U V] \le \mathbb E_H[B V]`$ up to a tiny
error for every test $`V`$ that hardly feels $`G_x`$ (`IsAverage.EH_mul_le`). The three functions
$`B^a_{xg}`$ add up to $`1 + 2 \varphi_g`$, and so do their averages (`AverageFacts.sum_avg`). So the
three differences are almost nonnegative and have almost the sum $`0`$.

For two averages over the same port only one inequality holds,

```math
t\; \mathbb E_H\bigl[m^a_{gg'}\, w^u_{xg}\, w^v_{xg'}\bigr] \le \mathbb E_H\bigl[m^a_{gg'}\, B^u_{xg}\, B^v_{xg'}\bigr] + \text{a tiny error}
```

(`IsAverage.mul_EH_mul_mul_le`): to replace an average by its raw function costs the probability $`t`$
of the guard of $`x`$, and in the product of the two raw functions this guard occurs only once. So the
ten contradictory reports of the *averages* add up to at most $`s^{76} (1 - s)(1 + 3s)(1 - 2s)/6 + e`$
(`AverageFacts.double_w`). For names this is the value for two independent draws of the name of $`x`$,
one for each opponent.

**Independence** (`Ties/Independence`). Functions of the fields of disjoint sets of groups are
almost uncorrelated under $`\mathbb E_H`$: for functions with values in $`[-1, 1]`$ whose increments are
at most $`M`$ and $`M'`$ times those of *tame* tests,
$`\lvert \mathop{\mathrm{cov}}\nolimits_H(f, f') \rvert \le 67 (1 + M)(1 + M') e`$ (`AverageFacts.abs_covH_le`). A
test is tame if its covariance with any test on other groups is bounded by the covariances of the
collapses with it, and collapses of different groups are almost uncorrelated by the tables. The
averages are tame (`AverageFacts.isTame_avg`): the averages for the three signs have almost
nonnegative covariances with the other test, and they add up to $`1 + 2 \varphi_g`$. The same holds
for the localized matching tests (`AverageFacts.isTame_matched`).

**Theorem (the tie variance, `AverageFacts.EH_tie_mul_w_sub_s_sq_le`).** Let $`g`$ and $`g'`$ be the
opponents of $`x`$, and write $`m_a = m^a_{gg'}`$, $`u_a = w^a_{xg}`$ and $`v_a = w^a_{xg'}`$. Then

```math
\mathbb E_H\bigl[m_=\, (u_= - s)^2\bigr] \le 1321\, e + \sqrt{32\, e}.
```

So at tied opponents the averaged chance that $`x`$ is tied with them is the constant $`s`$. For the
networks this is clear; here it is the step that makes the comparisons behave like names.

*Proof.* The idea is to compare one draw of the name of $`x`$ with two independent draws. Let
$`\varepsilon`$ be a strict sign.

- *Two draws.* The averages against different groups are uncorrelated, so the chance
  $`u_\varepsilon v_\varepsilon`$ that $`x`$ lies on the side $`\varepsilon`$ of both opponents has the
  mean $`s^{76} ((1 - s)/2)^2`$.
- *One draw.* With one name, $`x`$ lies on the side $`\varepsilon`$ of both opponents if it does so for
  the extreme one on this side, that is, for the lower one if $`\varepsilon`$ is $`<`$. By the tables

  $$\mathbb E_H[m_\varepsilon u_\varepsilon + m_= u_\varepsilon + m_{\bar\varepsilon} v_\varepsilon] \approx s^{76} \Bigl(\frac{(1 - s)(1 - 2s)}3 + \frac{s (1 - s)}2\Bigr).$$

- *The difference.* Where the matching bit of a sign is on, the three averages of $`x`$ against either
  opponent add up to $`1`$. Expand each of the three products by the averages against the other
  opponent. The terms with $`u_\varepsilon v_\varepsilon`$ are at most the chance for two draws, and
  the others are the five contradictory reports for $`\varepsilon`$ and $`m_= u_\varepsilon v_=`$
  (`extreme_le_reports`). So the sum of the means of these six is at least the difference of the two
  chances, up to $`O(e)`$.

Add this over the two strict signs. The two differences have the sum $`s^{76} (1 - s)(1 + s)/6`$, and
the ten contradictory reports take at most $`s^{76} (1 - s)(1 + s - 6 s^2)/6`$ of it. This gives
$`\mathbb E_H[m_= (u_< + u_>) v_=] \ge s^{78} (1 - s) - O(e)`$. By the tables $`\mathbb E_H[m_= u_=]`$
and $`\mathbb E_H[m_= v_=]`$ are $`s^{78}`$ up to $`O(e)`$, and $`\mathbb E_H[m_=] \le s^{77} + O(e)`$.
Since $`u_< + u_= + u_> \approx 1`$ where $`m_=`$ is on, $`\mathbb E_H[m_= u_= v_=] \le s^{79} + O(e)`$,
and hence $`\mathbb E_H[m_= (u_= - s)(v_= - s)] \le O(e)`$. At tied opponents the reports of $`x`$
against both agree, so $`\mathbb E_H[m_= (u_= - v_=)^2] \le 32 e`$
(`AverageFacts.EH_tie_mul_w_sub_sq_le`), and the claim follows by the Cauchy–Schwarz inequality. No
step divides by $`s`$. $`\square`$

#### Soundness, third part: counting the classes

Modules `Site/Classes/*`. From here on $`e = 370\, t^{1/16}`$, again with $`t \le 10^{-16}`$. All
previous estimates hold with this larger $`e`$, and so do the first moments at tied opponents:
$`\mathbb E_H[m_= \lvert u_= - s \rvert] \le e`$ and $`\mathbb E_H[m_= \lvert u_a - v_a \rvert] \le e`$
(`Fields.TieFacts`, `Fields.tieFacts`). The matching bit $`m^=_{gg'}`$ is called the *tie* of $`g`$ and
$`g'`$. For a set $`T`$ of groups let $`\mathcal T_T`$ be the product of the ties of all pairs in $`T`$
(`Fields.ties`), and let $`\mathcal K`$ be the product for all four groups, the *clique*.

**Cliques** (`Classes/Cliques`, `Classes/Extension`). A group that is tied to one group of $`T`$ is
tied to all of them, where the groups of $`T`$ are tied (`Facts.abs_EH_mul_tie_mul_ties_sub_le`). By
the tie variance a port joins its opponents, where they are tied, with the chance $`s`$:
$`\mathbb E_H[V b^=_{xg}] \approx s\, \mathbb E_H[V]`$ for every Lipschitz test $`V`$ that hardly feels
$`G_x`$ and satisfies $`0 \le V \le m^=_{gg'}`$ (`TieFacts.abs_EH_mul_b_sub_le`). It follows that a
fourth group $`i`$ joins three tied groups with the chance $`s^{39}`$: for every function $`f`$ of the
other three groups with values in $`[0, 1]`$ and Lipschitz constant $`M`$,

```math
\bigl\lvert \mathbb E_H[\mathcal K f] - s^{39}\, \mathbb E_H[\mathcal T_{\{i\}^c} f] \bigr\rvert \le 3600 (1 + M) e
```

(`TieFacts.abs_EH_clique_mul_sub_le`). On the clique all $`39`$ ports of $`i`$ report $`=`$, and adding
these ports one at a time gives the upper bound for $`\mathbb E_H[\mathcal K f]`$. The same upper
bound holds for $`1 - f`$. For the constant function $`1`$ both sides are known from the tables, since
$`\mathbb E_H \mathcal K \ge s^{155} - e`$ and $`\mathbb E_H \mathcal T_{\{i\}^c} \approx s^{116}`$. So
both upper bounds are equalities. In particular $`\mathbb E_H \mathcal K \approx s^{155}`$
(`TieFacts.abs_EH_clique_sub_le`).

**The mass of a class** (`Classes/Relations`). Let $`f`$ and $`f'`$ be functions of the fields of two
groups $`P`$ and $`Q`$ with values in $`[0, 1]`$. Suppose that $`f f'`$ is carried by the tie of $`P`$ and
$`Q`$, and that $`f (1 - f')`$ and $`f' (1 - f)`$ vanish on the clique, so that there $`f = f' = f f'`$; all
this up to small means (`Fields.IsClass`). Think of $`f`$ as the indicator that $`P`$ has a given name,
and of $`f'`$ as the same for $`Q`$. Let $`R`$ and $`S`$ be the other two groups, $`h = s^{39}`$, and

```math
a = \mathbb E_H f, \quad a' = \mathbb E_H f', \quad n = \mathbb E_H[f\, m^=_{PR}], \quad n' = \mathbb E_H[f'\, m^=_{QS}], \quad c = \mathbb E_H[f f' \mathcal K].
```

Independence of disjoint groups and the extension of a clique give, up to an error $`\delta`$,

```math
a c = h c, \qquad a' c = h c, \qquad h a' n = c, \qquad h a n' = c, \qquad n n' = c .
```

- For the first one let $`d = \mathbb E_H[f' \mathcal T_{\{Q, R, S\}}]`$. Extending this clique by $`P`$
  gives $`h d = \mathbb E_H[f' \mathcal K] = c`$. The groups $`P`$ and $`\{Q, R, S\}`$ are disjoint, so
  $`a d = \mathbb E_H[f f' \mathcal T_{\{Q, R, S\}}]`$; there $`P`$ is tied to $`Q`$, hence to all, so
  $`a d = c`$. Together $`a c = h a d = h c`$.
- For the third one, $`a' n = \mathbb E_H[f f' m^=_{PR}]`$, and there $`P`$, $`Q`$, $`R`$ are tied.
  Extending by $`S`$ gives $`h a' n = c`$.
- For the last one, $`n n' = \mathbb E_H[f f' m^=_{PR} m^=_{QS}]`$, and there all four groups are
  tied.
- The second and the fourth relation follow by exchanging $`P`$ with $`Q`$ and $`R`$ with $`S`$.

Multiplying the relations gives
$`c^2 = (h a' n)(h a n') = h^2 a a' (n n') = h^2 a a' c = h^4 c`$, without a division:

```math
c\, \lvert c - s^{156} \rvert \le 5 \delta
```

(`IsClass.mass_mul_abs_sub_le`): a class has the mass $`s^{156}`$ or no mass.

**Labels** (`Classes/Bins`, `Classes/Labels`). It remains to find the classes. Fix a port $`x`$ with
the opponents $`P`$ and $`Q`$. The averages $`u_a = w^a_{xP}`$ tell where $`P`$ stands in the order of the
names: if $`P`$ has the $`j`$-th of $`1/s`$ names, then $`u_< = (j - 1) s`$ and $`u_= = s`$, so the *rank*
$`2 u_< + u_=`$ is $`(2 j - 1) s`$, and different names have ranks with a distance of at least $`2 s`$. In
general let $`v_a = w^a_{xQ}`$. If $`P`$ is lower than $`Q`$, then $`u_< + u_= \le v_<`$, up to a small mean
(`AverageFacts.EH_lt_mul_max_sq_le`): a name below or equal to that of $`P`$ is below that of $`Q`$. So
the ranks of $`P`$ and $`Q`$ differ by at least $`u_= + v_=`$.

Cut the range of the rank into bins of width $`s/8`$, and put a group into a bin only if its $`u_=`$ is
larger than $`s/2`$. Then two groups in one bin are not ordered, and so they are tied, up to the mass
$`28 e / s`$ (`TieFacts.EH_label_mul_label_mul_one_sub_tie_le`). Conversely, tied groups lie in the
same bin, because their averages agree (`TieFacts.EH_tie_mul_abs_label_sub_le`). The bins have to be
Lipschitz functions, so they have soft walls (`softBin`). A bin, read once on $`P`$ and once on $`Q`$,
is a class in the sense above (`TieFacts.isClass_label`), and on the clique, where $`u_= \approx s`$,
the bins add up to one (`TieFacts.EH_clique_mul_one_sub_sum_label_mem`).

**The count** (`Classes/Rounding`, `Classes/Sound`). Among several shifts of the bins there is one
whose soft walls carry little mass of the clique (`exists_isGrid`). Then the masses of at most
$`32/s`$ classes add up to $`s^{155}`$ up to a small error, and each is close to $`0`$ or to $`s^{156}`$
(`TieFacts.exists_class_masses`). So $`1/s`$ is close to the number of classes with mass
(`TieFacts.exists_nat_abs_inv_sub_le`). If no class has mass, or if $`t`$ is not small against $`s`$,
the bound of the theorem is at least $`1/s`$, and $`k = 1`$ serves (`exists_pos_nat_of_exists_nat`). All
errors are explicit.

**Theorem (`exists_nat_of_isRegisterLaw`).** For $`0 < t < 2^{-156}`$ and $`0 < s \le 1`$ every law
in the closure of the laws of increasing functions of independent bits that satisfies the conditions
with $`\tau = t^{2^{20}}`$ and $`\eta = \sqrt t`$ has a positive integer $`k`$ with

```math
\Bigl\lvert \frac1s - k \Bigr\rvert \le 8 \cdot 10^7\, t^{1/1024} s^{-4096}.
```

The proof gives the better exponents $`1/48`$ and $`-314`$.

#### The three theorems

Modules `Site/Laws` and `Site/Main`. Site laws are laws of hyperedge networks, so violation of
polynomials on them is computably enumerable (`rePred_exists_mem_siteLaws_eval_neg`, §10.2). The
class of site laws is closed under images and traces of the terminals and under independent products
(`lawMap_mem_siteLaws`, `lawComap_mem_siteLaws`, `groupProduct_mem_siteLaws`), so independent
registers and leaves form a site law.

- `sitePolynomialComplete` is the polynomial test of §10.6 for `siteRegister` and nine unknowns. The
  registers may depend on each other and on the leaves; the test does not ask for independence.
- `siteQuadraticUndecidable` is the quadratic test of §10.7 with the pair $`(14, 226572)`$. The
  exponents of $`s_i`$ are at most $`226572 < 2^{18}`$, and the exponent of $`x`$ in the signal is
  $`(4096 + 226572 + 2) \cdot 2^{30} < 2^{48}`$. So the chains have the last positions $`17`$ and $`47`$.

#### Integers from 36 terminals

Modules `Site/SmallDefinable` and `Ruler`. This construction does not use the register. It has
eighteen *ports*, each a pair of terminals, and the guard of a port is the event that its two
terminals are connected. On the pair-support face, a guard that is off isolates both terminals of its
port. For independent guards with $`0 < t_i \le 1/2`$,
`exists_contactExperiment_of_closure_siteLaws_pairSupport` approximates every law of the closure of
the site laws on this face, in total absolute error, by a contact experiment with the specified
rates and positive pattern covariances. The proof uses approximation on the face, removal of shared
triggers, and adjustment of rates. Conditional on the environment, the active words (the nonempty
sets of open sites) are independent across the ports.

The `Ruler` module groups the ports into three sets of six. The cut tests compare these groups,
including a test of the probability of a second hit. Under the ruler hypotheses `RulerHyp`, with $`a`$
the small parameter of the hypotheses, `ruler_dist_inv_le` gives a positive integer $`k`$ with

```math
\left|\frac{1}{s}-k\right|\leq a^{1/2048}.
```

Conversely, for $`s=1/k`$ the ordered-name network in `exists_ruler_realization` meets the linear and
cubic tolerances $`ca`$ and $`ca^3`$ for every sufficiently small positive $`a`$, for any fixed
$`c>0`$. Testing arbitrarily small scales isolates the exact reciprocal spectrum. The defining formula
therefore uses arbitrarily small scales; it is not an assertion about the existential fragment. The
encoding transports the formula along an embedding of `Fin 18 × Bool` into the terminal type $`T`$.

### 10.12 Percolation on the lattice: the theorem and the algorithm

Modules `Undecidability/Lattice/Statements`, `Undecidability/Lattice/Main`,
`Undecidability/Lattice/Algorithm`, `Undecidability/Lattice/Tests/Constants`, and
`Undecidability/Lattice/Tests/Defs`.

This section and the next three are about bond percolation on $`\mathbb Z^d`$, with the
notation of §12: $`\tau_p(x, y)`$ is the probability of $`x \leftrightarrow y`$, $`p_c`$ the critical
bias, $`\lambda = \lambda(p)`$ the inverse correlation length, and
$`B = 2 + \tfrac1p + \tfrac1\lambda`$. They use the theorems of §12.5, §12.6, and §12.10–§12.15. Here
the graph is fixed, and the unknown is the position of finitely many marked sites, the *labels*. The
question is which polynomial inequalities between the numbers $`\tau_p(x_i, x_j)`$ hold for all
positions.

A *pair polynomial* $`G`$ is an integer polynomial in variables $`T(i, j)`$, $`0 \le i < j < N`$, one for
each pair of $`N`$ labels (`UsesLabels`). A *placement* gives every label $`i`$ a site
$`x_i \in \mathbb Z^d`$; different labels may have the same site. The inequality $`G \ge 0`$ is *valid*
at the bias $`p`$ if $`G`$ is nonnegative at $`T(i, j) = \tau_p(x_i, x_j)`$ for all placements (`Valid`).

**Theorem (`PairPolynomialReduction`; `not_valid_pairPolynomial_iff`).** There is one algorithm
which, given $`d \ge 2`$, $`b`$, $`g`$, and an integer polynomial $`P`$ of degree at most $`g`$ in $`b`$
unknowns, computes a pair polynomial $`G_P`$ such that for every $`p \in [0, 1]`$

```math
\bigl(\exists x \in (\mathbb Z^d)^N:\ G_P\bigl(\tau_p(x_i, x_j)\bigr) < 0\bigr) \iff \bigl(0 < p < p_c(\mathbb Z^d) \ \text{ and } \ \exists z \in \mathbb Z_{>0}^b:\ P(z) = 0\bigr).
```

The number $`N`$ of labels and a bound for the degree of $`G_P`$ are computable functions of $`d`$, $`b`$,
and $`g`$ alone.

The bias $`p`$ is any real number in $`[0, 1]`$, and it is not an input of the algorithm: the same
polynomial $`G_P`$ works for all $`p`$. At $`p = 0`$ and for $`p \ge p_c`$ the inequality $`G_P \ge 0`$ is
always valid.

**Theorem (`PairValidityUndecidable`).** For every $`d \ge 2`$ there are $`N`$ and $`D`$ such that every
computably enumerable set $`W \subseteq \mathbb N`$ has a computable reduction $`j \mapsto G_j`$ to pair
polynomials of degree at most $`D`$ in $`N`$ labels with the following property. For every set
$`I \subseteq [0, 1]`$ that meets $`(0, p_c)`$, $`j \in W`$ holds exactly when $`G_j \ge 0`$ is not valid at
some $`p \in I`$. Hence for every such $`I`$ it is undecidable whether a pair polynomial is valid at all
$`p \in I`$, and the polynomials of degree at most $`D`$ in $`N`$ labels that are valid at all $`p \in I`$
do not form a computably enumerable set.

For example $`I`$ can be a single bias $`p \in (0, p_c)`$, computable or not, or the whole interval
$`[0, 1]`$. The reduction does not depend on $`I`$. *Proof.* The first theorem is a reduction from
equations in the sense of §10.6 (`isEquationReduction_pairPolynomial`), and the equations in nine
unknowns of some degree describe all computably enumerable sets
(`exists_equationsUniversal_nine`). $`\square`$

**Theorem (`PairInequalityOfProgram`).** There are $`N(d)`$ and $`D(d)`$ and one algorithm that turns
$`d \ge 2`$ and a program $`c`$ into a pair polynomial $`G`$ of degree at most $`D(d)`$ in $`N(d)`$ labels,
such that for every $`p \in [0, 1]`$ the inequality $`G \ge 0`$ is not valid at $`p`$ exactly when
$`0 < p < p_c`$ and $`c`$ halts on the input $`0`$. So at each $`p \in (0, p_c)`$ it is valid exactly when
$`c`$ does not halt.

*What is not formalized.* Statements about provability, for instance in ZFC, that one could deduce
from the last theorem.

**Tests.** The polynomial $`G_P`$ is built from a finite list of rational expressions
$`r_1, r_2, \dots`$ in the variables $`T(i, j)`$, the *residuals*. A placement is *accepted* if no
divisor in any of them vanishes and $`\sum_i r_i^2 < 1`$. In particular $`\lvert r_i \rvert < 1`$ for
all $`i`$. For $`r_i = N_i / M_i`$ with integer polynomials $`N_i`$ and $`M_i`$ let

```math
G = \sum_i N_i^2 \prod_{j \ne i} M_j^2 - \prod_j M_j^2 .
```

This number is negative exactly at the accepted placements (`eval_testPoly_neg_iff`,
`not_valid_testPoly_iff`): if no $`M_j`$ vanishes, it is
$`\prod_j M_j^2\, (\sum_i r_i^2 - 1)`$, and otherwise it is nonnegative. So the task is to find
residuals such that some placement is accepted exactly when $`0 < p < p_c`$ and $`P`$ has a zero.
Conditions on logarithms can be used as well. Let $`\ell(V, W) = -\ln \tau_p(V, W)`$ for two labels,
and let $`E`$ be a linear combination with integer coefficients of such numbers and of logarithms of
other positive rational expressions. Then $`e^{E}`$ is a rational expression, so $`E > 0`$ can be tested
by the residual $`e^{-E}`$, $`\lvert E \rvert < 1`$ by the residual $`e^E - e^{-E}`$, and
$`\lvert r \rvert < e^{-E}`$ by the residual $`e^E r`$. For rational coefficients take a power
(§10.15).

**The labels.** They come in groups; their purposes are explained with the tests below. The fourth
column gives the positions of the *witness*, the placement that is accepted if $`P`$ has a zero. They
are only the intended positions: the tests see nothing but the numbers $`\tau_p(x_i, x_j)`$, and for
the first direction of the theorem nothing may be assumed about the sites.

| Group | Labels | Purpose | Position in the witness | Number |
|---|---|---|---|---|
| chain | $`Z, Z'`$; $`U_0, \dots, U_m`$ | force $`0 < p < p_c`$ and bound $`B`$ | $`0, e_1`$; $`U_j = j n e_1`$ | $`m + 3`$ |
| anchor | $`a_0, a_1, a_2`$ | show how large $`\tau_p`$ is for a short step | $`0, e_1, 2 e_1`$ | $`3`$ |
| first clock | $`X_z`$, $`z \in \{0, \dots, s\}^d`$; $`T_i^+, T_i^-`$ for $`1 \le i \le d`$ | force the time $`S`$ of the second clock to be large in comparison with $`B`$ | $`X_z = h_1 z`$; $`T_i^{\pm} = \mp h_1^3 e_i`$ | $`(s + 1)^d + 2d`$ |
| second clock | the same | give the scale $`S`$ of the tests, and force the probes to be far away | the same with $`h`$ in place of $`h_1`$ | $`(s + 1)^d + 2d`$ |
| grid | $`P_z`$, $`z \in \{0, \dots, l\}^d`$; $`O = P_0`$ | a system of coordinates near $`O`$ | $`P_z = z`$ | $`(l + 1)^d`$ |
| probes | $`Y_i, Y_i'`$ for $`1 \le i \le d`$ | distant sites, from which positions near $`O`$ are read | $`Y_i = h^4 e_{i + 1}`$, $`Y_i' = Y_i + e_i`$, with $`e_{d + 1} = e_1`$ | $`2d`$ |
| unknowns | $`V_0, \dots, V_{4b - 1}`$ | their positions stand for the unknowns | $`V_j = k_j e_1`$ | $`4b`$ |

Here $`m`$ is the number of §12.15, $`s = 2d\, (17 d^3)^{d - 1} + 1`$ (`clockSide`), and $`l`$ is an
explicit function of $`d`$ (`Layout.side`). The integers $`k_j`$ encode a zero of $`P`$. In the witness
$`n`$ is chosen first, then $`h_1`$, and last $`h`$, each large in comparison with what is already fixed.

**The tests, and what they force** (`testList`). Let some placement be accepted.

1. *The phase* (`phaseTests`). The tests are the inequalities of §12.15,
   $`\tau_p(U_0, U_m) < c_Z\, \tau_p(U_j, U_{j + 1})^{m - 1}`$ for $`0 \le j < m`$. The factor $`c_Z`$ is
   computed from $`\tau_p(Z, Z')`$. It vanishes if this number is $`0`$ or $`1`$, in particular at
   $`p = 0`$. Below $`p_c`$ the inequalities hold for long equal steps on an axis, because $`\tau_p`$
   decays exponentially, so that the left side is about the $`m`$-th power of
   $`\tau_p(U_j, U_{j + 1})`$. For $`p \ge p_c`$ the decay is at most polynomial, and then at least one
   of them fails, wherever the labels are. So the tests force $`0 < p < p_c`$. Moreover a number
   $`w > 0`$ that is computed from the chain satisfies $`B \le 1/w`$. After this step the unknown bias
   is under control: every later bound may depend on $`B`$, and $`1/w`$ replaces $`B`$ in the tests.
2. *Short steps* (`anchorTests`, `shortTests`). The anchor satisfies $`a_0 \ne a_1 \ne a_2`$ and
   $`R(a_0, a_1, a_2) < 1`$ for the function $`R`$ of §12.10. For each pair $`P_z, P_{z + e_j}`$ of
   neighbours in the grid and each pair $`Y_i, Y_i'`$ one tests that its connection probability is
   larger than $`\tfrac12 \tau_p(a_0, a_1)`$. Hence the two sites of each of these pairs have distance
   at most $`L`$, where $`L`$ depends only on $`d`$ (`supNorm_sub_le_stepBound`, `stepBound`): for very
   small $`p`$ they are equal or neighbours by §12.10, and otherwise $`\tau_p(a_0, a_1)`$ is bounded
   below, and the bound of §12.15 for distances applies.
3. *Clocks* (`clockTests`). A clock has the *unit* $`u = \ell(T_1^+, X_{e_1}) - \ell(T_1^+, X_0)`$ and
   the *time* $`S = 2 \ell(X_0, X_{e_1}) - \ell(X_0, X_{2 e_1})`$. The tests are, for all $`z`$ and $`i`$,

   $$u > 0, \qquad \ell(X_0, X_z) < 2 d s u, \qquad \bigl\lvert \ell(T_i^{\pm}, X_z) - \ell(T_i^{\pm}, X_0) \mp u z_i \bigr\rvert < 1 .$$

   They force $`S \le C_1 \ln(B (1 + D))`$ for every upper bound $`D`$ of the numbers
   $`\ell(T_i^{\pm}, X_z)`$, with $`C_1 = C_1(d)`$. In other words, a clock that shows a large time
   contains distances that are exponentially large in this time. This is how the algorithm certifies
   a large distance although it does not know $`p`$.
4. *The order of the scales* (`firstForm`, `heightForms`, `orderForms`). Let $`S'`$ and $`S`$ be the
   times of the two clocks, $`M`$ an explicit number that depends only on $`d`$, $`b`$, and $`g`$, and $`H`$ a
   number computed from the coefficients of $`P`$. The tests are $`M \ln(2/w) < S'`$;
   $`\ell(T_i^{\pm}, X_z) + M \ln(2H/w) < S`$ for the labels of the first clock; and
   $`\ell(T_i^{\pm}, X_z) < \ell(O, Y_j)`$ for the labels of the second clock. They force $`S`$ to
   exceed a prescribed power of $`B`$ and a prescribed multiple of $`\ln(2HB)`$, and every probe $`Y_j`$
   to have a distance from $`O`$ of at least $`e^{S / (2 C_1)}`$, and at least the threshold of §12.13
   for the smoothness of $`\tau_p`$.
5. *The reading* (`distinctTests`, `inverseTests`, `fitTests`, `rangeForms`). For a label $`V`$ let
   $`R_i(V) = \tau_p(Y_i', V) / \tau_p(Y_i, V)`$, and let $`A_{ij} = R_i(P_{e_j}) - R_i(O)`$. The tests
   are that the labels $`P_z`$ are different, that $`A`$ is invertible, and that

   $$\bigl\lvert (A^{-1})_ {ij} \bigr\rvert < e^{K S}, \qquad \Bigl\lvert R_i(P_z) - R_i(O) - \sum_j A_{ij} z_j \Bigr\rvert < e^{-J S}, \qquad \ell(O, V_j) < \delta S,$$

   with $`J = \tfrac{12}{d - 1}`$, $`K = \tfrac{10}{d - 1}`$, and $`\delta = \tfrac{1}{8 (d - 1)}`$. The
   *value* of the unknown $`j`$ is the first coordinate $`q_j`$ of the vector
   $`A^{-1} (R_i(V_j) - R_i(O))_i`$. The tests force $`q_j`$ to be very close to a rational number $`y_j`$
   with $`D_0\, y_j \in \mathbb Z`$, where $`D_0 = (d!\, L^d)!`$. The idea is that the probes are so far
   away that $`R_i`$ is nearly an affine function near $`O`$. Its values on the grid determine it, and
   $`q_j`$ is nearly the first coordinate $`y_j`$ of $`V_j - O`$ in a basis of $`\mathbb Q^d`$ that consists
   of $`d`$ steps of the grid. The tests do not force these steps to be $`e_1, \dots, e_d`$, so $`y_j`$
   need not be an integer. But by test 2 the steps have length at most $`L`$. So their determinant is
   a nonzero integer of absolute value at most $`d!\, L^d`$, and hence it divides $`D_0`$.
6. *Arithmetic* (`Layout.arithTest`). Let
   $`Q(y) = P(1 + y_0^2 + y_1^2 + y_2^2 + y_3^2,\ 1 + y_4^2 + \dots + y_7^2,\ \dots)`$, a polynomial
   in $`4b`$ unknowns, and

   $$\widehat Q(y) = \prod_{\rho \in \lbrace0, \dots, D_0 - 1\rbrace^{4b}} Q(D_0\thinspace y + \rho) .$$

   The last residual is $`2 \widehat Q(q_0, \dots, q_{4b - 1})`$. If all $`D_0\, y_j`$ are integers,
   each factor of $`\widehat Q(y)`$ is the value of $`Q`$ at an integer point. All residues $`\rho`$ are
   needed because in the witness $`y_j = k_j`$ is an integer, so that $`D_0\, y_j`$ is a multiple of
   $`D_0`$.

**A negative value gives a root** of $`P`$ (`exists_zero_of_accepts_testList`; details in §10.13). Let
a placement be accepted. By test 1, $`0 < p < p_c`$. By tests 2–5 the value $`q_j`$ is close to $`y_j`$
with $`D_0\, y_j \in \mathbb Z`$. The numbers $`D_0\, y_j + \rho_j`$ are integers, so $`\widehat Q(y)`$ is
an integer. By test 6 $`\lvert \widehat Q(q) \rvert < \tfrac12`$, and by the choice of $`M`$ and $`H`$ the
approximation is so good that $`\lvert \widehat Q(q) - \widehat Q(y) \rvert \le \tfrac12`$. So
$`\lvert \widehat Q(y) \rvert < 1`$, and hence $`\widehat Q(y) = 0`$. One factor $`Q(D_0\, y + \rho)`$
vanishes, and this gives a zero of $`P`$ in positive integers.

**A zero of $`P`$ gives a negative value below criticality** (`exists_accepts_testList`; details in §10.14).
Let $`0 < p < p_c`$ and $`P(z) = 0`$ with positive integers $`z_i`$. By Lagrange's theorem each $`z_i - 1`$
is a sum of four squares. So $`Q`$ has an integral zero $`\zeta`$. Let $`\rho_j`$ be the residue of
$`\zeta_j`$ modulo $`D_0`$, and $`k_j = (\zeta_j - \rho_j) / D_0`$. Then $`\widehat Q(k) = 0`$. Place the
labels as in the table. The residuals of test 2 are then small: their squares have a sum of at most
$`\tfrac{3}{32}`$. All other residuals tend to $`0`$ if first $`n`$, then $`h_1`$, and then $`h`$ tends to
infinity. This follows from the decay near the axes (§12.14),
$`\tau_p(0, n e_i + y) \approx A\, n^{-(d - 1)/2} e^{-\lambda n - \lvert y \rvert^2 / (2Vn)}`$. By it
the distances $`\ell`$ from $`T_i^{\pm}`$ to $`X_z`$ are affine in $`z`$ up to $`o(1)`$, the time of a clock
grows like $`\tfrac{d - 1}{2} \ln h`$, and $`R_i(v)`$ is affine in $`v`$ with a slope of order $`h^{-4}`$
and an error of order $`h^{-8}`$. In particular $`q_j \to k_j`$. So for suitable $`n`$, $`h_1`$, and $`h`$ the
sum of all squares is less than $`1`$.

**Nothing can happen at $`p = 0`$ and for $`p \ge p_c`$.** At these biases test 1 fails for every
placement, whatever $`P`$ is, by part 3 of the theorem of §12.15. So no placement is accepted, and
$`G_P \ge 0`$ at all placements. This is why one polynomial serves all biases. The construction says
nothing about the question which other pair polynomials are valid at a bias $`p \ge p_c`$, and nothing
is claimed about the decidability of validity on a set $`I \subseteq \{0\} \cup [p_c, 1]`$.

**The number of labels and the degree.** The number of labels is (`pairLabels`)

```math
N(d, b) = m + 6 + 2 \bigl((s + 1)^d + 2d\bigr) + (l + 1)^d + 2d + 4b .
```

It does not depend on $`g`$. The degree of $`G_P`$ is at most (`pairDegree`, `degree_pairPolynomial_le`)

```math
2 \Bigl(\sum_{r} \deg r + \sum_{E} \deg E + \bigl(D_0^{4b} \cdot 2g + 1\bigr) \sum_{j < 4b} \deg q_j\Bigr),
```

where $`r`$ runs over the residuals of the tests 1–5 that do not contain $`H`$, and $`\deg E`$ is an
explicit bound for the degrees of the others. It does not depend on the coefficients of $`P`$. The
algorithm and both functions are primitive recursive (`primrec_pairPolynomial`,
`primrec_pairLabels`, `primrec_pairDegree`).

*The size of these numbers.* They are explicit, but far beyond any computation. For $`d = 2`$ the
exponent of §12.15 is $`A = 2^{883}`$, the chain has more than $`2^{887}`$ steps, about $`10^{267}`$, a
clock has $`298120`$ labels, and the bound for short steps is $`L \approx 10^{10^{267.5}}`$. The grid
has about $`L^6`$ labels, so that $`N \approx 10^{10^{268.3}}`$. The bound for the degree is about
$`10^{10^{10^{267.8}}}`$ for $`b = 9`$ and moderate $`g`$, because of the factorial $`D_0`$. (These orders
of magnitude were computed from the definitions with a script; they are not Lean theorems.) No
attempt was made to make the constants small, and the proofs use them only through inequalities. The
theorem gives a phase test on the entire unit interval. For smaller label counts under a
subcriticality assumption see §§10.17–10.18.

*Source:* Theorem 9.14 of the catalog.

### 10.13 Soundness: what an accepted placement forces

Modules `Lattice/Clock`; `ClockTime`, `Constants`, `Defs`, `Scale`, `TiltedQuotient`,
`FrequentStep`, `Extrapolation`, `Unknowns`, and `Main` in `Undecidability/Lattice/Soundness`; and
`Readings` and `Sound` in `Undecidability/Lattice/Tests`.

This section proves the claims about the tests 3–6 of §10.12. The real inequalities behind these
tests are the structures `Clock.Accepts` and `Reader.Accepts`, in which no polynomials occur;
`ClockAt.accepts` and `ReaderAt.accepts` derive them from the residuals. By the tests 1 and 2 we may
assume that $`0 < p < p_c`$ and $`B \le 1/w`$ (`phase_of_accepts`), and that the short steps have length
at most $`L`$ (`ReaderAt.isShort`). The function $`\ell(x, y) = -\ln \tau_p(x, y)`$ (`logDist`) is a
pseudo-metric on $`\mathbb Z^d`$ by Harris' inequality (`logDist_triangle`), and

```math
\frac{\lVert y - x \rVert}{B} \le \ell(x, y) \le d B\, \lVert y - x \rVert
```

(`supNorm_sub_le_mul_logDist`, `logDist_le_mul_supNorm`).

**Step 1. The time of a clock (`Clock.Accepts.time_le`).** Let a clock be accepted, and let
$`D \ge \ell(T_i^{\pm}, X_z)`$ for all its labels. Then $`S \le C_1 \ln(B (1 + D))`$ with $`C_1`$ =
`timeConst d`.

*Proof.* By §12.6 $`\ell(x, y)`$ differs from the norm $`\xi_p(y - x)`$ by at most
$`12 d^3 \ln(B (1 + \lVert y - x \rVert))`$. So the distances from the sensors $`T_i^{\pm}`$ to the
labels $`X_z`$, measured in the norm $`\xi_p`$, are also nearly affine functions of $`z`$. After scaling
this is a clock in the sense of §1.13, and the theorem on its rigidity says that
$`\xi_p(X_{2 e_1} - X_0)`$ is nearly $`2 \xi_p(X_{e_1} - X_0)`$. Therefore
$`S = 2 \ell(X_0, X_{e_1}) - \ell(X_0, X_{2 e_1})`$ is at most a multiple of the error, which is
logarithmic. $`\square`$

The time is a defect of homogeneity of $`\ell`$ under doubling. It vanishes for a norm, and for
equally spaced labels it grows like $`\tfrac{d - 1}{2} \ln h`$ (§10.14). So the logarithmic correction
to the exponential decay is what the clocks measure.

**Step 2. The scales (`Reader.Accepts.exists_scaleBounds`).** Let $`S'`$ and $`S`$ be the times of the
two clocks, and $`n_i = \lVert Y_i - O \rVert`$. Step 1 for the first clock, whose distances are less
than $`S`$, and $`S' > M \ln(2/w)`$ show that $`S`$ exceeds a large power of $`B`$. Step 1 for the second
clock, whose distances are less than $`\ell(O, Y_i)`$, shows $`n_i \ge e^{S / (2 C_1)}`$. Put
$`Z = 2 H B (1 + S)`$. All quantities of polynomial size in the rest of the proof are at most fixed
powers of $`Z`$. Since $`M \ln(2H/w) < S`$ by test 4, the choice of $`M`$ makes the largest of these
powers at most $`e^{S / (4 C_1 d)}`$.
This one inequality replaces all statements of the form "if $`S`$ is large enough".

**Step 3. A reading is a quotient of two functions that are nearly polynomials
(`Reader.ScaleBounds.nearQuotient`).** Fix $`i`$. Let $`x = Y_i - O`$ and $`v = Y_i' - Y_i`$, and let $`t`$
be a supporting tilt at $`x`$. Then

```math
R_i(O + y) = \frac{G_v(y)}{G_0(y)}, \qquad G_u(y) = \frac{e^{-t \cdot y}\, \tau_p(0, x + u - y)}{\tau_p(0, x)}
```

(`tiltedRatio`, `Reader.ratio_origin_add`). By the smoothness theorem of §12.13 the differences of
order $`k = 130\, C_1`$ of $`G_0`$ and $`G_v`$ in every coordinate direction are at most $`B^{dL} e^{-J S}`$
in a box around $`0`$ that contains all sites needed below. By §1.14 both functions agree in this box
with polynomials of degree at most $`d (k - 1)`$, up to a power of $`Z`$ times $`e^{-J S}`$. The order $`k`$
has to be a large multiple of $`C_1`$ for two reasons: the bound of §12.13 is a power of $`1/n_i`$, and
$`n_i`$ is only known to be at least $`e^{S / (2 C_1)}`$; and the normalizing factor
$`\tau_p(0, x)\, e^{\xi_p(x)}`$ can be as small as a power of $`1/n_i`$.

**Step 4. Frequent steps (`Reader.Accepts.exists_frequentSteps`).** The labels $`P_z`$ need not form
the standard grid. It is known only that they are different and that the steps $`P_{z + e_j} - P_z`$
have length at most $`L`$. There are at most $`(2L + 1)^d`$ possible steps, so in each direction $`j`$
some step $`u_j`$ occurs at very many sites (§1.14, `exists_frequent_increment`). By test 5 the
increment of $`R_i`$ along $`u_j`$ at these sites is $`A_{ij}`$, up to $`2 e^{-J S}`$. After multiplication
by the denominators this is an approximate identity between polynomials at many points of a box, and
by §1.14 it extends to all points of a larger box (`NearQuotient.abs_step_sub_le`). Let $`U`$ be the
integer matrix with the columns $`u_1, \dots, u_d`$. It follows that

```math
R_i(O + U z) \approx R_i(O) + (A z)_i \qquad \text{for all } z \in \mathbb Z^d \text{ in a box.}
```

The matrix $`U`$ is invertible (`det_ne_zero_of_abs_walk_sub_le`). Otherwise there is a nonzero
integer vector $`z`$ of bounded size with $`U z = 0`$, so that $`A z \approx 0`$. But $`A^{-1}`$ is at most
$`e^{K S}`$, the error is about $`e^{-J S}`$, and $`K < J`$, so this would give $`\lvert z \rvert < 1`$.

**Step 5. The unknowns (`Reader.Accepts.abs_ratio_var_sub_le`,
`Reader.Accepts.exists_value_approx`).** By $`\ell(O, V_j) < \delta S`$ the label $`V_j`$ has distance
at most $`B S`$ from $`O`$. This can be far outside of the grid, but it is inside the box in which $`G_0`$
and $`G_v`$ are nearly polynomials. So the last relation extends to $`V_j`$:
$`R_i(V_j) \approx R_i(O) + (A\, U^{-1} (V_j - O))_i`$. Hence $`q_j`$ is close to the first coordinate
$`y_j`$ of $`U^{-1} (V_j - O)`$. The entries of $`U`$ are at most $`L`$, so $`D_0\, U^{-1} v`$ is an integer
vector for every $`v \in \mathbb Z^d`$ (§1.14), and $`D_0\, y_j \in \mathbb Z`$. It is not known that
$`\det U = \pm 1`$; this is the reason for the denominator $`D_0`$ and for the polynomial $`\widehat Q`$.
The rates in test 5 are chosen for this step. One divides by $`G_0(V_j - O)`$, which is at least
$`\tau_p(O, V_j)^2 > e^{-2 \delta S}`$, and multiplies by $`A^{-1}`$. So the error is at most a power of
$`Z`$ times $`e^{-(J - K - 2\delta) S}`$, and $`J - K - 2\delta = \tfrac{7}{4 (d - 1)}`$ is positive.

**Step 6. Arithmetic (`exists_pos_zero_of_abs_eval_zeroTest_lt_one`).** Let
$`\widehat g = 2g\, D_0^{4b}`$ bound the degree of $`\widehat Q`$, and let $`H`$ exceed the sum of the
absolute values of its coefficients. By Step 2 the error in Step 5 is at most some $`\varepsilon`$,
and all $`\lvert q_j \rvert`$ and $`\lvert y_j \rvert`$ are at most some $`T`$, with
$`H\, \widehat g\, T^{\widehat g - 1} \varepsilon \le \tfrac12`$. So
$`\lvert \widehat Q(q) - \widehat Q(y) \rvert \le \tfrac12`$, and the argument of §10.12 applies.

Several constants of different kinds are involved, and their order matters: first $`s`$ and $`C_1`$,
then $`k`$, then $`l`$ and $`D_0`$, which depend on $`L`$, and last $`M`$, which depends also on $`\widehat g`$
(`Undecidability/Lattice/Soundness/Constants`). The coefficients of $`P`$ enter only through $`H`$ and
the last residual. So neither $`M`$ nor the degree of $`G_P`$ depends on them.

### 10.14 Completeness: the witnesses

Modules `Defs`, `Clock`, and `Reader` in `Undecidability/Lattice/Witnesses`, and `Placement` and
`Complete` in `Undecidability/Lattice/Tests`.

Let $`d \ge 2`$ and $`0 < p < p_c`$, both fixed, and let $`k_0, \dots, k_{4b - 1}`$ be integers. The
placement of the table in §10.12 consists of the chain with the step length $`n`$, the anchor
$`0, e_1, 2 e_1`$, and the reader `Reader.ofSpacing k h₁ h` with the clocks `Clock.ofSpacing`. This
section shows that all residuals become small. Everything rests on the asymptotics of $`\tau_p`$ near
the coordinate axes (§12.14). Constants may depend on $`p`$ here, because they do not enter $`G_P`$.

1. *The chain (`vanishes_phaseTests`).* By §12.15 its residuals tend to $`0`$ as $`n \to \infty`$. Fix a
   suitable $`n`$; this fixes $`w > 0`$.
2. *The anchor and the short pairs (`acceptsWithin_anchorTests`, `acceptsWithin_shortTests`).* By
   §12.10 $`R(0, e_1, 2 e_1) \le \tfrac18`$. All pairs that are tested for short steps are pairs of
   neighbours, so their connection probability is $`\tau_p(0, e_1)`$, and the ratio
   $`\tau_p(a_0, a_1) / (2 \tau_p(V, W))`$ is $`\tfrac12`$. The residual is a power of this ratio with
   an exponent larger than the number of these pairs, so the sum of the squares is at most
   $`\tfrac1{32} + \tfrac1{16}`$.
3. *A clock with a large spacing $`h`$ (`Clock.tendsto_unit_sub_ofSpacing`,
   `Clock.tendsto_logDist_sensor_ofSpacing`, `Clock.tendsto_time_ofSpacing`).* The site $`X_z = hz`$
   lies near the axis $`i`$ as seen from $`T_i^{\pm} = \mp h^3 e_i`$: the distance along the axis is
   $`h^3 \pm h z_i`$, and the transverse displacement has the order $`h`$, much less than the square
   root of $`h^3`$. So the logarithmic asymptotics of §12.14 apply, with a vanishing transverse term.
   They give

   $$u = \lambda h + o(1), \qquad S = \tfrac{d - 1}{2} \ln h + c + o(1), \qquad \ell(T_i^{\pm}, X_z) - \ell(T_i^{\pm}, X_0) \mp u z_i = o(1) .$$

   Moreover $`\ell(X_0, X_z) / h`$ tends to $`\xi_p(z) \le d s \lambda`$, which is half of the limit of
   $`2 d s u / h`$. Hence the clock tests hold for large $`h`$, and $`S \to \infty`$. Choose $`h_1`$ such
   that the time of the first clock exceeds $`M \ln(2/w)`$, and fix it. Then the distances in the
   first clock are fixed, and $`S \to \infty`$ is larger than all of them if $`h`$ is large. The probes
   have distance $`h^4`$ from $`O`$, much more than the distances of order $`h^3`$ in the second clock
   (`Reader.tendsto_time_sub_ofSpacing`, `Reader.tendsto_logDist_probe_sub_ofSpacing`).
4. *The readings (`Reader.exists_isBigO_ratio_ofSpacing`).* By the asymptotics of quotients in
   §12.14 there is $`\kappa > 0`$ such that for every fixed site $`v`$

   $$R_i(v) = 1 + \frac{\kappa\thinspace (v_i - \tfrac12)}{h^4} + O(h^{-8}) .$$

   So the matrix $`A`$ is $`\kappa h^{-4} (\mathrm{Id} + o(1))`$, and the errors of the affine
   approximation have the order $`h^{-8}`$. By item 3 $`e^{K S}`$ has the order $`h^5`$ and $`e^{-J S}`$ the
   order $`h^{-6}`$. This is how the rates $`J`$ and $`K`$ are chosen: $`A^{-1}`$ has the order $`h^4`$, less
   than $`h^5`$, and $`h^{-8}`$ is less than $`h^{-6}`$ (`Reader.tendsto_exp_mul_inv_slope_ofSpacing`,
   `Reader.tendsto_exp_mul_ratio_sub_ofSpacing`).
5. *The values (`Reader.tendsto_value_ofSpacing`).* The sites $`V_j = k_j e_1`$ do not depend on $`h`$,
   so $`\ell(O, V_j) < \delta S`$ for large $`h`$. By item 4 $`q_j \to k_j`$. If $`\widehat Q(k) = 0`$, the
   last residual $`2 \widehat Q(q)`$ tends to $`0`$.

The number of residuals is fixed, so the sum of their squares is less than $`1`$ for suitable $`n`$,
$`h_1`$, and $`h`$. The shares are $`\tfrac18`$ for the chain, $`\tfrac3{32}`$ for item 2, $`\tfrac18`$ for
the first clock, and $`\tfrac18`$ for the rest (`exists_accepts_testList`).

### 10.15 The syntax of the tests

All modules of the folder `Undecidability/Syntax`, and `Undecidability/Lattice/Labels` and
`Undecidability/Lattice/Tests/Variables`.

The algorithm of §10.12 has to be a computable function of $`d`$, $`b`$, $`g`$, and $`P`$, and one has to
control its divisors, its degree, and its variables. For this the residuals are written once, as
formal expressions, and the four properties are read off from their structure. The test for hub laws
in §10.6 uses the same expressions.

- *Polynomials (`PolyList`, module `PosetLaws/Syntax/PolyList` of `PosetLaws`).* A polynomial is a
  list of monomials that are never merged.
  Constants, variables, products, powers, and substitution have bounds for the degree that do not
  involve coefficients (`PolyList.degree_mul_le`, `PolyList.degree_subst_le`).
- *Rational expressions (`RatForm`).* These are formal fractions $`N / M`$ of polynomials that are
  never cancelled. The inverse of $`N/M`$ is written as $`M^2 / (N M)`$. Therefore the denominator of an
  expression vanishes exactly when some divisor in it vanishes, at any depth (`RatForm.defined_inv`,
  `RatForm.defined_add`, `RatForm.defined_mul`), and no condition on a divisor is lost. The
  condition $`a \ne 0`$ alone is the residual $`0/a`$ (`RatForm.neZero`).
- *Logarithms (`LogForm`).* For a formal combination $`E = \sum_i c_i \ln a_i`$ with rational $`c_i`$
  let $`k`$ be a common denominator of the $`c_i`$. Then $`e^{kE} = \prod_i a_i^{k c_i}`$ is a rational
  expression. Three kinds of conditions become residuals:

| Condition | Residual | Value | Tends to $`0`$ if |
|---|---|---|---|
| $`E > 0`$ | `LogForm.testPos` | $`e^{-kE}`$ | $`E \to \infty`$ |
| $`\lvert E \rvert < 1`$ | `LogForm.testBounded` | $`e^{kE} - e^{-kE}`$ | $`E \to 0`$ |
| $`\lvert r \rvert < e^{-E}`$ | `LogForm.testExpMul` | $`(e^E r)^k`$ | $`e^E r \to 0`$ |

  Let the arguments $`a_i`$ be nonnegative at the given point, as they are in all tests. If a residual
  is defined and its absolute value is less than $`1`$, the condition holds, and all $`a_i`$ are
  positive.
- *Matrices of variable size (`detForm`, `invForm`).* The determinant is the Leibniz sum over all
  functions $`\{0, \dots, n - 1\} \to \{0, \dots, n - 1\}`$, with the sign $`0`$ for those that are not
  injective. This formula needs no recursion on $`n`$. Points of a grid are numbered by their digits
  (`digit`).
- *Substitution into $`\widehat Q`$ (`PolyList.comp`).* All monomials are written over one common
  denominator. So the degree is at most $`(\deg \widehat Q + 1) \sum_j \deg q_j`$
  (`PolyList.degree_comp_le`). A sum of separate fractions would have a degree that depends on the
  number of monomials of $`P`$.
- *Positive integral zeros (`PolyList.zeroPoly`, `PolyList.exists_eval_zeroPoly_eq_zero_iff`).* The
  polynomial $`\widehat Q`$ of §10.12 as syntax, with the equivalence used there. Its degree is at
  most $`D_0^{4b} \cdot 2 \deg P`$ (`PolyList.degree_zeroPoly_le`).
- *The polynomial of a list of residuals (`testPoly`).* It is negative exactly at the accepted
  points (`eval_testPoly_neg_iff`), and its degree is at most twice the sum of the degrees of the
  residuals (`degree_testPoly_le`).
- *Computability.* A tactic proves that functions built from arithmetic, lists, and the operations
  above are primitive recursive (module `ComputableAnalysis/Computability/Primrec/Tactic` of
  `ComputableAnalysis`).
- *Labels (`pairVar`, `pairLog`).* These are $`T(i, j)`$ and $`-\ln T(i, j)`$ for labels in any order,
  with $`T(i, i) = 1`$. The lemmas of `Tests/Variables` show that only pairs of the $`N`$ labels occur
  (`usesLabels_pairPolynomial`).

### 10.16 Polynomial inequalities on the line

Modules of `Undecidability/Line`.

**The line.** On $`\mathbb Z`$ two sites are joined exactly if all bonds between them are open, so
$`\tau_p(x, y) = p^{\lvert y - x \rvert}`$ (`twoPoint_line`).

**Theorem (`lineValidityDecidable`).** One algorithm receives a number $`n`$ and an integer polynomial
$`Q`$ in the masses of the partitions of $`n`$ points, and decides whether $`Q \ge 0`$ at the laws of $`n`$
marked points of $`\mathbb Z`$ for all biases $`p \in [0, 1]`$ and all positions.

*Proof.* Neighbouring marked points are joined independently, with the probabilities $`p^k`$ for the
distances $`k`$. So the law is that of a path network that visits the points from left to right
(`partitionLaw_line`). The powers $`1, p, p^2, \dots`$ come close to every number in $`[0, 1]`$ as
$`p \to 1`$. Hence $`Q \ge 0`$ at all these laws exactly if $`Q \ge 0`$ at the laws of all path networks
with any probabilities (`Line.forall_partitionLaw_nonneg_iff`). There are finitely many orders of the
points, and each of the networks is decidable (§10.8). $`\square`$

If the polynomial may contain the bias $`p`$ itself, this is no longer true.

**Theorem (`lineEquationReduction`, `lineValidityUndecidable`; `LineEquationReduction`,
`LineValidityUndecidable`).** Let $`P`$ be an integer polynomial of degree at most $`g`$, $`g \ge 1`$, in
$`b \le n`$ unknowns. For the polynomial `Line.equation n b g P` of degree at most $`2g + 2`$ in $`p`$ and
the connection probabilities of a site $`a_0`$ of $`\mathbb Z`$ with $`a_1, \dots, a_n`$ the following are
equivalent: $`P`$ has a zero in positive integers; it is negative for some bias and some positions;
for every $`p < 1`$ close enough to $`1`$ it is negative for some positions. So the polynomials that are
nonnegative for all biases and all positions are not computably enumerable and not decidable, for ten
sites and some fixed degree, and for $`59`$ sites and the degree $`10`$. The same holds for every set of
biases that contains numbers $`p < 1`$ arbitrarily close to $`1`$.

*Proof.* Now $`[k] = (1 - p^k) / (1 - p)`$ can be computed, and it tends to $`k`$ as $`p \to 1`$. Let
$`q = 1 - p`$ and $`d_i = 1 - p^{k_i} = q\, [k_i]`$, where $`k_i`$ is the distance of $`a_0`$ and
$`a_{i + 1}`$. The polynomial is

```math
\Bigl(\Lambda \bigl(q + \textstyle\sum_i d_i\bigr)^{g + 1}\Bigr)^2 + \Bigl(2\, q^g\, P\bigl(\tfrac{d_0}q + 1, \tfrac{d_1}q + 1, \dots\bigr)\Bigr)^2 - q^{2g}
```

for an explicit integer $`\Lambda`$ (`Line.eval_polynomial`). If it is negative, then $`q`$ is tiny
compared with the numbers $`[k_i]`$, so these are close to the integers $`k_i`$, and the integer
$`P(k_0 + 1, \dots)`$ vanishes (`Line.eval_eq_zero_of_eval_neg`, with
`PolyList.UsesOnly.eval_natCast_eq_zero`). Conversely, for a zero $`k_i + 1`$ it is negative for all
$`p < 1`$ close to $`1`$ (`Line.exists_forall_eval_polynomial_neg`). $`\square`$

The polynomials that are negative for some bias in $`[0, 1]`$ and some positions form a computably
enumerable set (`Line.rePred_exists_not_valid`), so this violation is c.e.-complete
(`Line.complete`), and every program becomes such a polynomial of degree at most $`10`$ for $`59`$ sites
(`Line.exists_inequality_of_program`).

### 10.17 Lattice inequalities at a fixed bias

The statement is `fixedBiasPairReduction` (`FixedBiasPairReduction`). Write $`T(X,Y)=\tau_p(X,Y)`$ on $`\mathbb Z^d`$, where $`d\ge 2`$ and $`0<p<p_c(d)`$.
A pair polynomial is valid if it is nonnegative on **every** placement of its labels. Distinct
labels may name the same site. The reduction maps an equation in positive integers to an
inequality that fails at some placement exactly when the equation has a solution.

#### Four reference labels and one label per unknown

The mixed ruler uses four reference sites $`A,B,Y,Z`$ and a mark $`X_i`$ for each unknown.
With one denominator for all the readings, set

```math
s=T(A,Y)+T(B,Z)-T(A,Z)-T(B,Y),\qquad
w_i=T(X_i,Z)-T(X_i,Y)-T(A,Z)+T(A,Y).
```

The ratios $`w_i/s`$ read a coordinate of each mark. The compiler chooses pairwise coprime
odd moduli and uses one cofactor identity to test all the congruences. Homogenizing the
equation in $`s`$ keeps control of the degree; the polynomial is nonnegative when $`s=0`$.
For $`b\ge1`$ unknowns and degree at most $`g`$, including $`g=0`$, the output uses $`b+4`$
labels and has degree at most $`b+2\max(g,3)+4`$. The construction is proved for any kernel
with a `KernelExpansion` and specialized to the bond kernel by `bondKernelExpansion`.

A single degree bound works with thirteen labels for every dimension and every positive
subcritical bias: first reduce to nine unknowns by `PolyList.exists_computable_nine_unknowns`.
For a numerical bound on the degree, reduce positive solvability to halting and use the
universal pair with 58 unknowns and degree four. This gives **62 labels and degree at most 70**.

#### Several unknowns at one mark

In the packed construction each station reads one coordinate. Its basic response and
normalized reading are

```math
q_i(X)=1-\frac{T(X,Z_i)}{T(X,Y_{\pi(i)})},\qquad
z_i(X)=\frac12\left(1-\frac{q_i(X)}{q_i(A)}\right).
```

On the witnessing placements, the stations recede along coordinate axes. Conversely, if
arbitrarily precise tests accepted spurious readings, extraction of a subsequence would fix
the signed steps and limiting directions. The first and mixed differences of the logarithm
of the kernel then force the station directions and calibrate the readings. When the rank is
less than the dimension, two more sites control alignment; `KernelExpansion.kernel_add_step_lt`
provides the strict comparison for outward steps. The sign tests and rounding recover a
positive integer solution.

Take rank three in dimension three and rank two otherwise. For nine unknowns the label
counts are **10 in the plane, 11 in dimension three, 12 in every higher dimension**. Here the
degree bound may depend on both the dimension and the bias. The rational parameters can be
fixed for each real bias; there is no claim that they can be computed from that bias.

### 10.18 One lattice inequality for a whole set of biases

For $`d\ge2`$ and $`b,g\ge1`$, `uniformPairReduction` (`UniformPairReduction`) treats equations
of degree at most $`g`$ in $`b`$ unknowns. The uniform construction uses no bias as input. It first bounds the full subcritical scale
by the reciprocal of a positive reading. It uses the three-label planar test in the plane and
a short chain in other dimensions. These are estimates *assuming subcriticality*. They are not
tests that characterize the phase.

Two flag clocks sharing the origin force a separation between the distances to probes and to
marks. Short frame vectors form a nonsingular integer matrix. The first ratios determine signs,
and the mixed ratios read coordinates in this frame. The determinant bounds a common denominator.
One weighted power sum forces integrality, one cofactor identity checks divisibility, and the
last equation is the input polynomial after clearing denominators. Axial placements give the
converse. With $`b`$ unknowns the label budget is

```math
N(d,b)=\begin{cases}
18+\lfloor(b+4)/2\rfloor & d=2,\\
8d(d-1)+7d+4+\lfloor(b+d+2)/d\rfloor & d\ge3.
\end{cases}
```

After the nine-variable reduction this gives **24 in the plane and 77 in dimension three**.
The degree bound and the compiler are computable uniformly in the dimension. The same map
works for every set $`I\subseteq[0,p_c(d)]`$ containing a positive subcritical bias. A root gives
a violation at every positive subcritical bias. At zero both scale tests reject every placement;
at the critical bias, left continuity extends validity for equations without a root. Thus

```math
\bigl(\forall p\in I,\ \mathrm{Valid}(d,p,G)\bigr)
\quad\Longleftrightarrow\quad P\text{ has no positive integer root}.
```

The theorem asserts neither a converse at the critical point alone nor a criterion above
criticality. For a result that also tests the phase on the whole unit interval, use
`pairPolynomialReduction` in §10.12.

#### Arithmetic checks and the endpoints

For pairwise coprime moduli in a commutative ring the congruences $`m_i\mid a_i`$ are equivalent to

```math
\prod_i m_i \mid \sum_i a_i\prod_{j\ne i}m_j.
```

The reverse implication isolates the summand with index $`i`$ and cancels its cofactor.
For a separate integrality check, suppose that the rational coordinates $`y_0,\ldots,y_b`$ have
a common positive denominator $`D\le B`$. Write $`W`$ for the product of the primes at most
$`B`$. For $`a\ge b+B`$, the identity

```math
y_b=\sum_{i=0}^{b-1} W^i y_i^a
```

forces all the first $`b`$ coordinates to be integers: for every prime factor of the denominator,
the nonzero summands after clearing denominators have distinct valuations modulo $`a`$.

`Network.tendsto_connProb_left` allows all edge biases of a countable network to vary jointly
in the product topology, subject to the pointwise upper bound given by their limit. The lower
estimate follows from finite subnetworks and the upper estimate from monotonicity. Continuity
of polynomial evaluation passes validity from all positive biases below a positive endpoint
to that endpoint. This includes the critical bias; it uses no right-continuity assertion. The zero-bias assertion is `valid_zero_uniformFlagPoly`;
the equivalence for a set of biases is `uniform_forall_valid_iff`.

#### Computability consequences

`EncodesEquations.complete` gives c.e.-hardness of the bounded violation problem, not a
semi-decision procedure for violations at an arbitrary real bias. In the same bounds the valid
polynomials are not computably enumerable and validity is undecidable. The theorem also gives
a computable translation of programs into bounded polynomials, with violation equivalent to
halting at input zero.

### 10.19 Bond networks: the serial face and unrestricted bond laws

Write $`\mathcal P_n`$ for the bond laws on $`n`$ terminals and $`K_n`$ for their closure. On the
eight-terminal anchor face, a face of these laws, violation of polynomials is undecidable; from nine
terminals on the same holds for the unrestricted laws. The proofs use three tools, which are treated
first: step profiles with their moments, a serial representation of the laws on the face, and a
three-colour word code that decodes integers. Then the reductions on the face are stated, and last
the unrestricted laws.

#### Step profiles and midpoint moments

A step profile is nondecreasing on the unit interval and constant on the open cells of a finite grid.
Its values at the knots do not affect its moments. `stepProfileOfDiscrete_spec` transfers a finite
weighted order to this setting even when some weights vanish. `exists_common_profile_of_four` gives a
common grid, the four arrays of cell values, and a fifth profile whose primitive dominates the
original four; it retains the endpoint error and the jump-weighted error of this envelope. Only the
first input profile needs an upper bound on its first ordered increment, and `weightedInc_empty` gives
precisely that bound from an empty weight product.

For a discrete probability distribution on the unit interval the midpoint energy is nonnegative. For
strictly positive atom masses and a mesh in $`(0,1]`$, equality holds exactly at a uniform midpoint
law: the mesh is $`1/k`$ for a positive integer $`k`$, and the support consists of $`(i+1/2)/k`$ for
$`0 \le i < k`$. `MomentData` stores four raw moments and two ordered increments. The common polynomial
`midpointMoment` supplies degrees zero through five. `midpoint_four_stability` uses one integer for
all four profiles; under its small-error condition the reciprocal-mesh error plus each integral
distance is at most $`C \varepsilon^{1/6}/s^3`$.

#### The serial face

For two nonadjacent connected vertices the vertex form of Menger's theorem yields a separating vertex
or two paths meeting only at their ends. The serial-face theorem uses this alternative after deleting
the probes. Assume positive masses at the discrete partition and at the partition with just the anchor
block. If there is zero probability that the anchors form an exact block while two other terminals are
connected, the law is the law of a chain of independent stages. Each stage is parallel or has at most
two incident probes. On a broken parallel stage the three possible states of each probe obey the
product rule `SerialStage.IsParallel.bernProb_forall_probeState`; the reference mass is the
probability of a break with no hits. `SerialChain.chainLaw_reverse` exchanges the two anchors, while
`SerialChain.compLayer_reverse` preserves the comparison weight after reversing the records.

#### Three-colour word code

The three-colour code uses eight Thue–Morse switches per block of length $`76`$. The length and eight
weighted colour moments recover a positive nine-tuple by a triangular polynomial map.
`WordCode.eval_wordCodeDecodeIntPoly` clears the inverse map with one denominator,

```math
D = 2^{16}\,3^{8}\cdot 19 .
```

Its factorization and positivity are stated as separate facts.

#### Equations on the eight-terminal anchor face

Write $`V`$ for any class between the bond laws and their closure. On eight terminals let $`Z`$ be the
event that the anchors $`0,1`$ form a block by themselves and that some two other terminals are
connected. Its zero face consists of the vectors whose coordinates on $`Z`$ vanish.
`bondFaceEquationReduction` gives a computable map from integer polynomials to integer polynomials in
the partition masses, with one degree bound for all inputs. An equation has a positive integral solution
exactly when the output takes a strictly negative value on the intersection of $`V`$ with this face.
The map does not depend on the choice of $`V`$.

The two reference masses are $`O`$, the probability of the discrete partition, and $`A`$, the
probability of the partition whose only nonsingleton block is the anchor pair. When both are positive,
the serial representation of the previous subsection applies on the face. Set $`\rho=O/A`$ and
$`h=\rho^4`$. Four probes record weak incidences; the other two are screens. The estimate
`sum_freePairProb_le` bounds the sum of the local free-pair probabilities for probes $`i,j`$ by the
probability of the exact block $`\{i,j\}`$ divided by $`A`$. For two weak probes under the neutral
hypotheses, `sum_weak_freePair_le` replaces the factor $`1/A`$ by two.

The comparison law has independent probe hits at intact stages. The norm of a record weights each weak
incidence by $`1/h`$. Under the stage hypotheses, `stage_layers` bounds the error on the layers with
zero, one and two breaks respectively by constant multiples of $`\rho`$, $`\rho^{7/4}`$ and
$`\rho^{11/4}`$. `StageNormBounds.layers` also bounds the combined tail of both laws from order $`k`$
by a constant times $`\rho^k`$. The coefficients of the one-break row, including the signed pair
corrections, are in `OneBreakRuleBound`. Reversal exchanges the two screen arms and preserves the
comparison weights.

The common break distribution gives four nondecreasing step profiles. For sufficiently small $`y>0`$,
if the base residuals are at most $`y^2`$ in absolute value, their mixed moments, triple increments,
contrasts and weighted increments match the network readings to within $`C\sqrt y`$
(`extract_weighted_increments`). The first ordered increment is bounded above by the loss reading plus
this error. Conversely, `exists_stepProfile_witness` realizes the readings of any four equal-grid
profiles in $`[0,1]`$ of mean $`1/2`$ to arbitrary accuracy on the face. A path with spokes achieves
this simultaneously with nine independently prescribed auxiliary targets, including the endpoints of
the unit interval. The base tests are calibrated directly on this path before the neutral and screened
estimates are applied, and those estimates already assume that calibration.

The colour test uses a common midpoint profile and a bound on each cell's contribution to an ordered
increment. For $`0<s\le 1/4`$, $`0<y`$ and $`y^{1/36}\le c s^{20}`$, residuals of size at most $`y^2`$
yield a three-colour word $`w`$ of length $`k\ge 2`$ with

```math
\left|s^{-1}-k\right|\le C y^{1/36}s^{-3},\qquad
\max_i\left|\widehat z_i-z_i(w)\right|\le C y^{1/72}s^{-9}.
```

Here the nine coordinates are the length and eight weighted colour moments. Extraction needs only a
colour word; the converse uses a *proper* word of length at least four and six subcells per letter
(`colourWord_network_extract`, `colourWord_network_witness`). The integer decoder has the denominator
$`D`$ of the three-colour code. The product of the equations at all downward residue shifts has degree
at most $`D^9`$ times the input degree. An integer gap gives soundness. For the converse, a positive
root supplies a shifted word and a choice of the auxiliary targets. The compiler uses `RatForm` and
clears the strict sign test by multiplying numerator and denominator. The factor $`AO`$ ensures
vanishing when either reference mass vanishes.

#### Unrestricted bond laws

`bondEquationReduction` removes the face restriction with the anchor monitor of §10.9, which needs one
extra terminal. A face degree bound $`d`$ becomes $`\max(d,1)+4`$; taking a marginal does not raise it
further. Thus a single bound works at every arity $`n\ge 9`$. The degree bound is existential and is not
intended as a practical size estimate.

`bondFacePolynomialComplete` on the eight-terminal face and `bondPolynomialComplete` on the unrestricted
laws from nine terminals on give `IsViolationComplete`: within the bounded-degree class, strict violation
is c.e.-complete, and validity is neither c.e. nor decidable. `bondInequalityOfProgram` gives a
nine-terminal inequality that is valid on all finite bond laws exactly when a given program does not halt
on input zero. The unrestricted eight-terminal problem is not settled by the face reduction, so for
$`3 \le n \le 8`$ the unrestricted question remains open.

For any finite terminal type of cardinality at least eight, `forall_exists_exactFace_iff` on the
eight-label marginal identifies the meshes in $`(0,1]`$ that pass the register test at every positive
tolerance: precisely $`1/k`$ for positive integers $`k`$. This defines the reciprocals, hence the
integers, without parameters. Separately, the face reduction produces a positive primitive formula by
quantifying a vector of masses in $`V`$, testing that the forbidden event has probability zero, and
imposing one strict inequality. `bondIntegersDefinable` shows that every c.e. set reduces to
satisfiability of positive primitive formulas (there is an assignment $`\mathrm{env}:\mathbb N\to\mathbb R`$ for which `φ.Holds V env` holds). Here
`bondIntegersDefinable.{u}` assumes $`8\le\lvert T\rvert`$ (`Nat.card T` is the cardinality of $`T`$) in any universe. It does not assert that
this fragment is c.e. Validity of formulas for all
assignments is undecidable (`not_computablePred_setFormula_holds_bond`).

### 10.20 Pair connection probabilities

For a finite terminal set $`T`$ let $`\mathcal B_T`$ (`bondPairLaws T`) be the set of matrices
$`P_{ij}=\Pr(i\leftrightarrow j)`$ of finite bond networks on $`T`$, the image of the bond laws under
`connMatrix`, and let $`\mathcal S^{\mathrm{pair}}_T`$ (`sitePairLaws T`) be the same set for site
networks. For bond results take $`\mathcal B_T\subseteq X\subseteq\overline{\mathcal B_T}`$;
for site results use the corresponding site classes. The statements are in `Undecidability/Pair/Statements`, and the proofs
are in `Undecidability/Pair/BondMain` and `Undecidability/Pair/SiteMain`. The affine and homogeneous
decision procedures for these matrices are in §10.8.

The predicate `IsPairQuadratic` combines strict upper-triangle support with the reduced
quadratic syntax: degree at most two, no constant terms and no negative linear terms.

#### Four terminals

If $`\lvert T\rvert\ge 4`$, then $`X`$ is not semialgebraic over the reals (`bondPairLawsNotSemialgebraic`).
The same conclusion holds for the strict upper triangle on numbered terminals
(`not_isSemialgebraicSet_offDiag_bondPairLaws`). To see the scale of the boundary, fix the following
slice on the terminals $`0,1,2,3`$:

```math
P_{10}=\frac{7}{16},\quad P_{20}=P_{30}=\frac14,\quad
P_{21}-P_{10}P_{20}=P_{31}-P_{10}P_{30}=x,\quad P_{23}=\frac1{16}+y.
```

For all sufficiently small $`x>0`$, the slice is nonempty and the infimum $`b_X(x)`$ of its
$`y`$-coordinates satisfies

```math
\frac{x^2}{12(1+\log(1/x))}\le b_X(x)\le \frac{200x^2}{1+\log(1/x)}.
```

The same interval of $`x`$ works for every $`X`$ (`BondPair.pairSlice_inf_bounds`). The entropy bound
applies throughout the closure. A continuous family of finite fans supplies witnesses for the upper
estimate.

#### Equations become inequalities for bond networks

On $`n\ge 6451`$ terminals there is a computable map from integer polynomials $`P`$ to integer
polynomials $`Q_P`$ in the matrix entries such that

```math
P\text{ has a zero in positive integers}\quad\Longleftrightarrow\quad
\exists M\in X,\ Q_P(M)<0.
```

One degree bound works for every input and every such $`n`$. At fixed $`n`$ the same map works for all
$`X`$ (`bondPairEquationReduction`). At a uniform degree bound strict violation is computably enumerable
and complete under many-one reductions. Validity is neither computably enumerable nor decidable
(`bondPairPolynomialComplete`). A program can be sent computably to an inequality that is valid exactly
when it does not halt on zero (`bondPairInequalityOfProgram`).

The reduction starts on the eight-terminal anchor face (`bondFaceEquationReduction`). Two monitors on three
terminals each share a root with the eight original terminals, giving twelve labels. Each elimination
step replaces a marginal on $`m+1`$ labels by two smaller marginals, on $`m`$ and $`c+1`$ labels, while
preserving the existence of a strict witness (`BondPair.exists_arityStep`). The three eliminations use
$`6373`$, $`33`$ and $`33`$ extra labels, so the final pair matrix has
$`12+6373+2\cdot 33=6451`$ labels (`BondPair.eight_three_three_total_labels`). Unused terminals extend the
reduction to larger matrices. Continuity preserves strict violation when passing from finite networks to
any intermediate set.

#### Reduced quadratics

For all sufficiently large $`n`$, the reduction can use just the coordinates $`P_{ij}`$ with $`i<j`$, and
polynomials of degree at most two with no constant terms and nonnegative coefficients on the linear terms
(`bondPairQuadraticReduction`). Strict violation in this class is again computably enumerable and
complete, and validity is neither computably enumerable nor decidable (`bondPairQuadraticUndecidable`).
The quadratic threshold is existential; the bound $`6451`$ is for the bounded-degree result.

The compiler behind these reductions is uniform in the number of terminals. `compilePairQuadratic`
accepts polynomials on the whole pair matrix, including diagonal and reversed entries. `normalizePairPoly`
replaces diagonal entries by one and orders the indices without raising the degree. The output uses only
strictly increasing pairs and the shared `PosetLaws.PolyList.IsReducedQuadratic` predicate: no constant
monomials, degree at most two, and no negative linear terms. For $`n,D\ge 1`$ the number of labels is

```math
n+3+2\sum_{j=2}^{D}\binom{\binom{n}{2}+j-1}{j}.
```

The table indexes monomials by sorting their factors with `List.insertionSort`. Soundness uses Harris's
inequality to control the slack at each multiplication gate. Completeness attaches independently biased
leaves to realize the products exactly. `IsPairLawFamily.exists_eval_pairQuadraticMatrix_neg_iff` transfers
strict violation in both directions, allowing the source and target matrix classes to be enlarged
independently inside their closures. It is instantiated with `isPairLawFamily_bondLaws`,
`isPairLawFamily_siteLaws`, or `isPairLawFamily_rankLaws`. The compiler is primitive recursive at fixed arity
and degree; `primrec_pairQuadraticPoly` also treats the arity and degree as inputs in natural-number syntax.
`IsPairLawFamily.exists_mem_relabel_castLE` pads the target to any larger size.

#### Pair matrices of site networks

`Undecidability/Pair/SiteMain` works with the full matrix of pair connection probabilities of site
networks. For $`b\ge 1`$ unknowns and an input polynomial $`P`$ of degree at most $`g`$, the natural-label
compiler `SiteMain.sitePairEquationPoly` takes only the triple $`(b,g,P)`$. Once $`n\ge b+276000`$,
relabelling gives a polynomial $`Q`$ on `Fin n × Fin n` such that

```math
\deg Q\le\max(8,2g+2),\qquad
\left(\exists x\in X,\ Q(x)<0\right)\quad\Longleftrightarrow\quad
\left(\exists z\in\mathbb Z_{>0}^{b},\ P(z)=0\right).
```

Here $`X`$ is any set between the site pair matrices and their closure. The same polynomial works for all
such sets (`sitePairEquationReduction`). Strict negativity is essential for passing to the closure.

The pair tests in `SiteTrigger` control the leakage and the covariance of the guards. The two selectable
stars in `SiteStars` recover different readings of one common background law. `SignedCut` extrapolates
these readings from $`55`$ equally spaced nodes to one. `CutBounds` compares each weighted row with its
ruler residual, and the same estimates are used in both directions. Under the complementary-output and
covariance hypotheses, `ruler_output_dist_le` puts the single-port output divided by $`s`$ within
$`a^{1/2048}`$ of a nonnegative integer. The arithmetic row uses one plus that reading to encode a positive
unknown. `Sound/Rounding` turns a strict violation into a root. For the converse, `BaseNet` and `Complete`
use a common denominator and attach the star probes; neither imports the soundness argument.

`exists_sitePair_reduction` combines the compiler with the computable transformation to nine unknowns.
Thus `sitePairPolynomialComplete` gives one degree bound for every $`n\ge 276009`$: strict violation is
c.e.-complete, and validity in that class is neither c.e. nor decidable. `sitePairQuadraticUndecidable`
gives the analogous conclusion for reduced quadratics for all sufficiently large $`n`$; this second
threshold is existential. The quadratic tests use strictly increasing pairs only, have no constant terms,
and have nonnegative linear coefficients. They are obtained from the general matrix compiler and padding,
not by reducing the degree bound at $`276009`$ terminals.

## 11. Influences and the Four-Point Inequality

This chapter bounds the sum of the influences of the hyperedges on the connection of two vertices.
The trivial bound for $`m`$ fair hyperedges is $`\sqrt m`$. An explicit bound saves logarithms,
$`3000 \sqrt{m / \log m} / \log\log m`$, and it gives the computable compactness of the law spaces
(§10.3). Two power bounds with exponents below $`\tfrac12`$ come from operational clocks (§11.5), which
explore the two arms of a pivotal hyperedge in continuous time. For the bias weights of §11.6 applied to hyperedge
influences there is an exponent $`49975/100000`$, and for fair bonds the exponent is $`499/1000`$ with
prefactor $`2`$ (§11.6). By the transfer of §9.7 the bond bound gives the four-point inequality on the
closed law space $`K_4`$, that is, $`v \le 1018\, \varepsilon^{1/1001}`$ for the covariance $`v`$ and the
crossing probability $`\varepsilon`$. A construction shows that every admissible bond exponent is at
least $`851/2500`$, so the bond influence exponent, the infimum of the admissible exponents, lies in $`[851/2500, 499/1000]`$. For series-parallel
networks the exponent is $`\tfrac13`$ (§11.7). Background and sources are in
the companion monograph *Monotone Functions of Independent Bits* (Chapter 21).

**Setting.** $`G`$ is a finite network of hyperedges, $`x`$ and $`y`$ are two vertices, and $`f`$ is the
indicator of $`\{x \leftrightarrow y\}`$. The influence $`I_i`$ of the hyperedge $`i`$ is the probability
that $`i`$ is pivotal: that $`x`$ and $`y`$ are joined if $`i`$ is open, and not joined if $`i`$ is closed. A
hyperedge is *random* if its probability lies strictly between $`0`$ and $`1`$, and *fair* if it is
$`\tfrac12`$. The number $`m`$ bounds the number of random hyperedges; hyperedges of probability $`0`$ or
$`1`$ are allowed in any number. Bond networks and site networks (`Network.ofSites`) are special
cases. The *level* of a configuration is the common probability with which its hyperedges are open.

### 11.1 The statements, and how they follow from each other

`Influence/Statements` defines the explicit bound, the bond norm and the bond lower bound.
`FourPoint/Statements` defines the weighted power saving and the four-point rate. The
proofs are in `Influence/Main` except for `bondInfluenceLowerBound` in `Influence/LowerBound/Main`.
The infimum of admissible bond exponents is treated in `Influence/BondExponent/Main`.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `InfluencePowerSaving` | $`\sum_{e\in S}w_e I_e\le e^{60}(\sum_{e\in S}w_e)^{49975/100000}`$ for $`w_e=2\min(p_e,1-p_e)`$ | `Network.sum_two_mul_min_mul_influence_le_mul_rpow` | §11.6 |
| `BondInfluenceNorm` | $`\lVert I_S\rVert_{1000/501}\le 2\max(P,1-P)`$ for every fair bond subset | `Network.IsBond.sum_influence_rpow_le_two_mul_max` | §11.6 |
| `ExplicitInfluenceBound` | $`\sum_i I_i \le 3000 \sqrt{m / \log m} / \log\log m`$ for at most $`m \ge 3`$ random hyperedges, all fair | `Network.sum_influence_le_three_thousand` | §11.4 |
| `FourPointPowerRate` | $`0 \le v \le 1018\, \varepsilon^{1/1001}`$ on `bondClosure (Fin 4)` | `fourCov_le_mul_rpow_of_mem_bondClosure` | §9.7, §11.6 |
| `BondInfluenceLowerBound` | for every $`m \ge 1`$, a connected fair bond network with at most $`m`$ edges and total influence $`\sum_e I_e \ge 10^{-8} m^{851/2500}`$ | `bondInfluenceLowerBound` | §11.6 |
| `LawSpacesComputablyCompact` | computable nets of rational laws, uniformly in $`n`$ and $`k`$, for the closures of $`\mathcal S^{(k)}_n`$ and of $`\mathcal S_n`$ | `Network.sum_min_mul_influence_le_explicitInfluence`, `lawSpacesComputablyCompact_of_le_div_log` | §10.3, §11.4 |

**The order of the proofs.** Sections 11.2 and 11.3 contain the tools of the explicit bound: the
exploration of a cluster, the bound for the number of hyperedges that touch two large clusters, and
the survival of a cluster when the level is lowered a little. The operational clocks of §11.5 are
built separately, and they supply the power bounds of §11.6.

```text
§11.2 size test, contact bound ─┬─ §11.4 explicit bound ─── computable compactness (§10.3)
§11.3 survival of a cluster ────┘

§11.5 operational clocks ─── §11.6 power bounds ─── §9.7 four-point rate
Ten-copy construction ────── §11.6 lower bound
```

**What the constants mean.** For $`m>0`$ fair bonds, $`2m^{499/1000}`$ is smaller than
$`\sqrt m`$ precisely when $`\log m>1000\log 2`$. The norm bound also records the connection
probability: at $`P=1/2`$ it gives $`m^{499/1000}`$ without a factor of two. For hyperedges
of arbitrary size the weighted estimate improves on $`\sqrt m`$ for $`\log m>240000`$ when
all the edges counted are fair. For $`\varepsilon>0`$ the power rate improves on $`1/4`$
exactly when $`\log(1/\varepsilon)>1001\log 4072`$.

**The idea common to both influence bounds.** Write $`I = \sum_i I_i`$ for a fair network. The bound
$`I \le \sqrt m`$ is the Cauchy–Schwarz inequality: $`I`$ is the covariance of $`f`$ with a sum of $`m`$
orthogonal scores. It uses nothing about networks. What a network adds is this. If $`i`$ is pivotal,
then two *arms* start at $`i`$, one to $`x`$ and one to $`y`$. They lie in different clusters once $`i`$ is
closed. If the level is lowered a little, each of these clusters usually still has a large mass. So
a pivotal hyperedge usually carries a *marker* at the lower level: two distinct clusters of mass at
least $`s`$ meet it. Markers are rare, because a hyperedge that joins two large clusters produces a
much larger one, and this cannot happen often. The size test of §11.2 bounds their expected number
by $`O(m / \sqrt s)`$ at one level.

- *Explicit bound.* Use many scales $`s`$, their number of the order $`\log m`$, with disjoint windows
  of levels. The scores of the windows are orthogonal, and $`f`$ pays for all of them with one
  variance. This gives $`\sqrt{m / \log m}`$. The factor $`1 / \log\log m`$ comes from a good choice of
  the level inside every window.
- *Power bounds.* The clocks of §11.5 follow the two arms of a pivotal hyperedge as one labelled
  exploration in continuous time, and the volumes of the hidden histories of the arms are bounded by a
  Mellin comparison. This gives a power bound with a finite prefactor, and substitution removes the
  prefactor (§11.6).

### 11.2 Cluster explorations, excess mass, and the size test

Modules `Influence/Defs`, `Influence/Transcript`, `Influence/ClusterExploration`,
`Influence/ClusterMass`, `Influence/Excess`, `Influence/ExcessVariance`, `Influence/SizeTest`, and
`Influence/Reduction`, with `Network/Residual` and `Tools/Analysis/ExcessIntegral`. The probe rules
of the cube, on which the explorations are built, are in section 20 of the guide of
`BernoulliCube`.

**Masses and contacts.** Give the vertices masses $`w \ge 0`$ and the hyperedges masses $`\nu \ge 0`$.
The mass of a cluster is the sum of the masses of its vertices and of its open hyperedges
(`Network.clusterMass`). For a hyperedge $`i`$ and a threshold $`s`$ let $`k_{i,s}(\omega)`$ be the number
of clusters of mass at least $`s`$ that meet $`i`$ once $`i`$ is closed (`Network.contacts`). It does not
read the state of $`i`$ (`Network.dependsOn_contacts`). The masses `terminalMass x y m` are $`m`$ at $`x`$
and $`y`$ and $`0`$ at the other vertices.

**Cluster explorations.** An exploration finds the cluster of a root set $`U`$ one hyperedge at a
time. The rule `Network.exploreNext` chooses the next hyperedge from the answers read so far: first
an optional *seed* hyperedge $`z`$; then, unless a stopping condition holds for the vertices reached
and the hyperedges found open, some unread hyperedge that meets the vertices reached. No hyperedge
is read twice (`Network.exploreNext_fresh`), so this is a probe rule (`Network.exploreRule`), and
the tools for probe rules apply: Chernoff's bound for the number of open answers, Azuma's
inequality, change of measure, and the bound of the derivative of a probability by the number of
probes. Along the run:

- the vertices reached lie in the cluster of the roots, and the hyperedges found open are open
  hyperedges of this cluster (`Network.reached_exploreRule_history_subset`,
  `Network.openEdges_exploreRule_history_subset`); for $`\nu \ge 1`$ their number is at most the mass
  of the cluster (`Network.card_openEdges_exploreRule_history_le_clusterMass`);
- if the run ends without the stopping condition, it has found the whole cluster
  (`Network.reached_exploreRule_history_card_of_not_stop`,
  `Network.openEdges_exploreRule_history_card_of_not_stop`);
- a stopping condition that persists when the reached set grows holds at the end of the run exactly
  when it holds for the cluster (`Network.stop_exploreRule_history_card_iff`). So the run decides
  whether the mass of the cluster is at least $`t`$ (`Network.le_clusterMass_iff_le_reachedMass`);
- a run that stops at the mass $`t \ge 0`$ finds at most $`t + 1`$ open hyperedges if $`\nu \ge 1`$
  (`Network.card_openEdges_exploreRule_history_massStop_le`).

After the cluster $`W`$ of some roots has been explored, the *residual network* `Network.residual G W`
empties all hyperedges that meet $`W`$. Its clusters are those of $`\omega - W`$
(`Network.conn_residual`), and it is fresh given $`W`$ (`Network.bernExp_residual_fresh`).

**The excess mass.** For $`s \ge 0`$ let $`G_s = \sum_C (\mathop{\mathrm{mass}} C - s)_+`$, the sum over
the clusters (`Network.excessMass`). It is at most the total mass (`Network.excessMass_le`) and
grows with the configuration (`Network.excessMass_mono`). Opening a hyperedge $`i`$ merges the
clusters that meet it into one cluster (`Network.clusterMass_update_true_members`). If $`k_{i,s}`$ of
them have mass at least $`s`$, the excess grows by at least $`s (k_{i,s} - 1)`$
(`Network.mul_contacts_sub_one_le_coordDeriv`):

```math
D_i G_s \ge s\, (k_{i,s} - 1)_+ .
```

The *atoms* are the vertices and the hyperedges, with their masses $`m_z`$. Let $`Y_z`$ be the mass of
the cluster of the atom $`z`$, and $`0`$ for a closed hyperedge (`Network.atomMass`). For every function
$`h`$ with $`h(0) = 0`$ one has $`\sum_C m_C\, h(m_C) = \sum_z m_z\, h(Y_z)`$
(`Network.sum_clusterMass_mul_eq_sum_atomMass`), where $`m_C`$ is the mass of $`C`$. In particular
$`G_s = \sum_z m_z (Y_z - s)_+ / Y_z`$ (`Network.excessMass_eq_sum_atomMass`). So a statement about
all clusters becomes a statement about the cluster of one atom, which an exploration can find.

**Theorem (variance of the excess, `Network.bernExp_sq_excessMass_sub_le`).** For $`w, \nu \ge 0`$,
$`s \ge 0`$ and all $`p \in [0, 1]^E`$

```math
\mathop{\mathrm{Var}} G_s \le E \sum_C (\mathop{\mathrm{mass}} C)^2.
```

*Proof.* Let $`f_z = (Y_z - s)_+ / Y_z \in [0, 1]`$, so $`G_s = \sum_z m_z f_z`$. Delete the cluster $`K`$
of the roots of $`z`$. What is left is fresh for $`f_z`$ and has a smaller excess than $`G_s`$, so
$`\mathop{\mathrm{Cov}}(f_z, G_s) \le E[f_z (G_s - G_s(\omega - K))]`$. The loss is at most the mass of
$`K`$, so the integrand is at most $`Y_z`$. Finally $`\sum_z m_z Y_z = \sum_C (\mathop{\mathrm{mass}} C)^2`$
(`Network.clusterSum_sq_eq_sum_atomMass`). $`\square`$

**Theorem (the size test, `Network.sum_influence_atomMass_le_sqrt`).** Let $`w \ge 0`$ and
$`\nu \ge 1`$. For $`0 < u < 1`$, $`t \ge 0`$ and every atom $`z`$, the influences on the event
$`\{Y_z \ge t\}`$ at the level $`u`$ satisfy

```math
\sum_i I_i(Y_z \ge t) \le \sqrt{\frac{t + 1}{u^2 (1 - u)}}.
```

*Proof.* The left side is the derivative of $`P_u(Y_z \ge t)`$ in $`u`$. The exploration of the cluster
of $`z`$ that stops at the mass $`t`$ decides the event. It finds at most $`t + 1`$ open hyperedges, so
its number $`J`$ of probes has $`u\, E_u J \le t + 1`$. An event that a probe rule decides has a
derivative of at most $`\sqrt{E_u J / (u (1 - u))}`$. $`\square`$

The point is that the bound depends on $`t`$ and not on the number of hyperedges. For
$`\tfrac38 \le u \le \tfrac12`$ the right side is at most $`4 \sqrt{t + 1}`$
(`Network.sum_influence_atomMass_le_of_three_eighths_le`), so between two levels $`l \le h`$ in this
interval the probability of $`\{Y_z \ge t\}`$ grows by at most $`4 \sqrt{t + 1}\, (h - l)`$
(`Network.bernProb_atomMass_sub_le_of_three_eighths_le`).

**Theorem (the contact bound, `Network.sum_bernExp_contacts_sub_one_le_of_three_eighths_le`,
`Network.sum_bernProb_two_le_contacts_le_sum_mass`).** Let $`w \ge 0`$, $`\nu \ge 1`$, and let $`M`$ be
the total mass. For $`\tfrac38 \le u \le \tfrac12`$ and $`s \ge 1`$

```math
\sum_i P_u(k_{i,s} \ge 2) \le \sum_i E_u (k_{i,s} - 1)_+ \le \frac{12\, M}{\sqrt s}.
```

*Proof.* By insertion $`s \sum_i E_u (k_{i,s} - 1)_+ \le \sum_i E_u D_i G_s`$, the total influence on
$`G_s`$. Write $`(y - s)_+ / y = \int_s^\infty s\, t^{-2}\, \mathbf 1\{t \le y\}\, dt`$
(`max_sub_div_eq_integral`). The size test bounds the total influence on $`(Y_z - s)_+ / Y_z`$ by
$`\int_s^\infty s\, t^{-2} \cdot 4 \sqrt{t + 1}\, dt \le 8 \sqrt2\, \sqrt s`$
(`integral_mul_sqrt_le`). Summing over the atoms with their masses gives $`12 M \sqrt s`$
(`Network.sum_influence_excessMass_le_of_three_eighths_le`). $`\square`$

**Reduction to core networks.** The estimates below are proved for networks in which every hyperedge
is random, with one common level, and in which hyperedges do not have too many members. Three steps
lead there.

- *Pins.* If the hyperedges outside a set $`F`$ are deterministic, the means and the influences of the
  hyperedges in $`F`$ are those of the cube on $`F`$ (`BernoulliCube.bernExp_eq_bernExp_pinWord`,
  `BernoulliCube.influence_eq_influence_pinWord`).
- *Contraction.* Let $`\sigma`$ be a configuration that closes the hyperedges of $`F`$. The network
  `Network.contract G σ F` moves every member to a representative of its cluster in $`\sigma`$ and
  keeps the hyperedges of $`F`$. Its clusters are the images of those of $`G`$ (`Network.conn_pinWord`),
  and if the representatives carry the masses of the clusters of $`\sigma`$, all cluster masses and
  all contacts are preserved (`Network.clusterMass_pinWord`, `Network.contacts_pinWord`). So the
  hyperedges of probability $`1`$ can be contracted (`Network.sum_influence_conn_eq_contract`).
- *Bounded members.* The network `Network.boundedMembers G x y` has two slots for the terminals, one
  vertex for every hyperedge, and one for every pair of hyperedges that meet. Its hyperedges have at
  most $`\lvert E \rvert + 2`$ members (`Network.card_members_boundedMembers_le`), and for $`x \ne y`$
  it joins the two slots exactly when $`G`$ joins $`x`$ and $`y`$ (`Network.conn_boundedMembers_iff`).

**Theorem (`Network.sum_influence_conn_le_of_core`).** Let all probabilities be $`0`$, $`q`$ or $`1`$,
with $`0 \ne q \ne 1`$, and let $`m`$ be the number of random hyperedges. Let $`M \ge 0`$ bound the sum of
the influences on the connection of two distinct vertices in every network with $`m`$ hyperedges, all
of probability $`q`$ and with between $`1`$ and $`m + 2`$ members each. Then $`M`$ bounds the sum of the
influences of the random hyperedges of $`G`$ on $`\{x \leftrightarrow y\}`$.

### 11.3 Coupled levels, survival of a cluster, and sequential trials

Modules `Influence/Survival`, `Influence/SurvivalScales`, `Influence/Scan`, and `Influence/Trials`.
The coupling of the levels, the scores of windows and the theorem on sequential trials on a cube are
in section 20 of the guide of `BernoulliCube`.

**The quantity to estimate.** Let a cluster be large, or let it reach a given vertex, at a level
$`q`$. Lower the level a little, to $`u < q`$, by closing some open hyperedges. How likely is it that
the cluster now has a small mass? The answer has to be small on average over many scales, with a
constant that depends neither on the number of hyperedges nor on their sizes.

**Coupled levels.** For levels $`0 = \ell_0 \le \ell_1 \le \dots \le \ell_M < 1`$ the library builds
random configurations $`x^{(0)} \le \dots \le x^{(M)}`$ on one finite cube such that $`x^{(k)}`$ has the
level $`\ell_k`$ (`BernoulliCube.levelConfig`, `BernoulliCube.bernExp_levelConfig`). For two levels
$`u \le q`$ this is the pair $`(x, x \vee y)`$ of a configuration $`x`$ of level $`u`$ and an independent
$`y`$ of level $`(q - u)/(1 - u)`$.

**Tests.** A *seed* $`(U, z)`$ is a set $`U`$ of vertices with an optional hyperedge $`z`$; its cluster
starts from $`U`$ and, if $`z`$ is open, from the members of $`z`$. The seed *passes* the test
$`(S, \rho)`$, with $`S \in \mathbb R \cup \{\infty\}`$ and a vertex set $`\rho`$, if the mass of its
cluster is at least $`S`$ or if its cluster meets $`\rho`$ (`Network.SeedSucceeds`). It *fails* at the
scale $`r`$ if the mass of its cluster is less than $`r`$ and its cluster misses $`\rho`$
(`Network.SeedFails`). Hyperedges of a set $`D`$ of *dead* hyperedges are closed at all levels.

**Theorem (survival, `Network.sum_survivalLoss_le`).** Let $`w \ge 0`$, and $`\nu \ge 1`$ off $`D`$. Let
$`0 < q < 1`$ and $`K \ge \max(1/q, 1/(1 - q))`$. For every $`j`$ in a finite set $`J`$ let $`r_j \le S`$ be a
natural number, the scale, and $`u_j = q - \eta_j`$ a level with $`\eta_j \ge 0`$ and
$`K \eta_j \le \tfrac12`$. Let $`L`$ be a natural number, and let $`a_k`$ be the sum of the $`\eta_j`$ over
all $`j`$ with $`k < L r_j`$ (`Network.probeWeight`). If $`P`$ is the probability that the seed passes at
the level $`q`$, then

```math
\sum_{j \in J} P(\text{pass at } q, \text{ fail at } r_j \text{ at } u_j) \le P \Bigl(\sqrt{2 K^2 \log(1/P) \textstyle\sum_k a_k^2} + K^2 L \sum_j r_j \eta_j^2\Bigr) + \sum_j e^{r_j} \Bigl(1 - u_j + \frac{u_j}{e}\Bigr)^{L r_j}.
```

*Proof.* Explore the cluster of the seed in the lower configuration until the test is passed. For
the scale $`j`$ consider the *hybrid* configuration, which is the lower one on the first $`L r_j`$
probes of this exploration and the upper one elsewhere. If the hybrid passes the test but the lower
configuration fails at the scale $`r_j`$, then the exploration makes all $`L r_j`$ probes with fewer
than $`r_j`$ open answers. Chernoff's bound for this gives the last sum. What remains is the event
that the upper configuration passes and the hybrid does not. The hybrid lies below the upper
configuration, and its law has the density $`\Lambda_j`$ with respect to the level $`q`$, where
$`\Lambda_j`$ is the likelihood ratio of the first $`L r_j`$ answers between the levels $`u_j`$ and $`q`$.
So the rest of the loss is $`E_q[(1 - \Lambda_j)\, \mathbf 1\{\text{pass}\}]`$. The ratio satisfies
$`1 - \Lambda_j \le \eta_j \sum_{k < L r_j} Z_k + L r_j \eta_j^2 K^2`$ with the scores $`Z_k`$ of the
answers. All scales use the same exploration, so the linear terms add up to one sum $`\sum_k a_k Z_k`$
of bounded martingale differences. Its mean on an event of probability $`P`$ is at most
$`P \sqrt{2 K^2 \log(1/P) \sum_k a_k^2}`$. $`\square`$

If $`P \ge \theta > 0`$, one may put $`\theta`$ for $`P`$ under the logarithm
(`Network.sum_survivalLoss_le_of_le`). The first factor is then a constant $`c_\theta`$: *up to the
last sum, the loss, added over the scales, is at most $`c_\theta`$ times the probability of a
success.* For the scales $`r_j = 16^j`$ and $`\eta_j \le C / 4^j`$ one has
$`\sum_k a_k^2 \le 2 L C^2 \lvert J \rvert`$ (`Network.sum_sq_probeWeight_le`), and hence
$`c_\theta \le (\delta + L K^2 C^2) N`$ for at most $`N`$ scales whenever
$`4 L K^2 C^2 \log(1/\theta) \le \delta^2 N`$ (`Network.survivalConst_le`). So if the number of scales
is of the order $`\log(1/\theta)`$ and $`C`$ is small, only a small part of the scales is lost. For
$`L = 4`$ and levels $`u_j \ge 0.498`$ the last sum is at most $`\lvert J \rvert e^{-R/4}`$ if all scales
are at least $`R`$ (`Network.sum_exp_mul_pow_four_mul_le`).

**Scans.** Several clusters have to be followed one after another, for instance those of all
hyperedges that meet $`i`$. A *scan* runs through seeds $`\sigma_0, \sigma_1, \dots`$. A seed is *live*
if it is not touched by what was explored before (`Network.SeedLive`). The cluster of a live seed is
explored at the upper level in the network that the earlier trials left; then it is deleted, and all
hyperedges that meet it are revealed (`Network.scanState`). A scan reads only what it reveals
(`Network.scanState_eq_of_eqOn`), and a live seed has the same cluster as in the whole network, at
the upper level and at every lower configuration (`Network.cluster_scanState_of_seedLive`,
`Network.clusterMass_scanState_of_seedLive`).

**Theorem (sequential trials, `Network.sum_scan_le_selected`).** Under the hypotheses of the
survival theorem, for every $`\theta > 0`$ and for selectors $`\chi_k \ge 0`$ that are known after $`k`$
trials (`Network.IsScanHistory`),

```math
\sum_{k < n} E\Bigl[\mathbf 1\{\text{trial } k \text{ passes}\}\; \#\{j : \text{it fails at } r_j\}\; \chi_k\Bigr] \le c_\theta \sum_{k < n} E\bigl[\mathbf 1\{\text{trial } k \text{ passes}\}\, \chi_k\bigr] + \Bigl(\lvert J \rvert \theta + \sum_j e^{r_j} \bigl(1 - u_j + \tfrac{u_j}{e}\bigr)^{L r_j}\Bigr) \sum_{k < n} E \chi_k.
```

*Proof.* The bits revealed by the first $`k`$ trials form a stopping set
(`Network.isStoppingSet_scanRevealed`), so the trial $`k`$ is a fresh trial in the residual network,
to which the survival theorem applies. A trial whose probability of passing is below $`\theta`$ costs
at most $`\theta`$ for each scale. $`\square`$

There is a variant in which the trial $`0`$ exposes a cluster, the scan goes on only on an event
decided by this exposure, and only the first later success counts (`Network.sum_scan_first_le`). A
live seed hyperedge is fresh, so it is open with the probability of the upper level, also given a
selector (`Network.bernExp_seedLive_mul_open`). In every configuration at most one trial is the
first success, and $`(N - 1)_+`$ of $`N`$ successes come after the first
(`Network.sum_indicator_scanSuccess_first`, `Network.sum_indicator_scanSuccess_after_first`).

### 11.4 The explicit influence bound

Modules `Influence/Explicit/*`, with `Tools/Analysis/LogLogTail`.

**Theorem (`Network.sum_influence_le_three_thousand`; `ExplicitInfluenceBound`).** Let $`I`$ be the
sum of the influences of the random hyperedges on $`\{x \leftrightarrow y\}`$ in a network with at
most $`m \ge 3`$ random hyperedges, all fair. Then

```math
I \le \frac{3000}{\log\log m} \sqrt{\frac{m}{\log m}}.
```

**Plan of the proof.** The quantity to estimate is the *density of the markers*: the expected number
of hyperedges $`i`$ with $`k_{i,s} \ge 2`$ at a level slightly below $`\tfrac12`$, multiplied by $`\sqrt s`$
and averaged over many scales $`s`$, their number of the order $`\log m`$.

1. *From influences to markers.* If $`i`$ is pivotal at the level $`\tfrac12`$, it usually has a marker
   at the lower level (step 1). The scores of the windows of levels turn this into
   $`I^2 \le \text{const} \cdot \tfrac{m}{\log m} \cdot (\text{density}/m)`$ (step 2).
2. *One logarithm.* The contact bound of §11.2 says that the density is $`O(m)`$ at any level. This
   gives $`I = O(\sqrt{m / \log m})`$.
3. *Two logarithms.* At a well chosen level in every window the density is only
   $`O(m / (\log\log m)^2)`$ (step 3). Such a level exists because each marker is a possible merger of
   two large clusters, and potentials that every merger raises are bounded. Mergers that create a
   cluster of moderate mass need a separate argument (steps 4 and 5).
4. *Constants.* Step 3 has three free parameters, the *cuts* $`D`$, $`\rho`$ and $`\beta`$. They are
   chosen at the end.

**The core network.** By §11.2 all hyperedges may be taken fair and random, at most $`m`$ of them,
with at most $`m + 2`$ members each. Give the terminals $`x`$ and $`y`$ the mass $`m`$ and every hyperedge
the mass $`1`$, so a cluster without a terminal has as mass the number of its open hyperedges. Put
$`b = \lfloor \log_{2^{32}} m \rfloor`$. Then $`16^{8b} \le m`$ (`sixteen_pow_log_le`), and
$`\log m \le 22.268\, b`$ for $`b \ge 2^8`$ (`log_le_mul_natLog`). For $`b < 2^8`$ the trivial bound
$`\sqrt m`$ is smaller than $`100 \sqrt{m / \log m}`$, so let $`b \ge 2^8`$.

**Scales and windows** (module `Explicit/Scales`). The *main* scales are $`s = 16^j`$ with
$`2b \le j < 7b`$, so there are $`5b`$ of them. The *auxiliary* scales are $`r = 16^j`$ with
$`b \le j < 2b`$. Let $`c = \tfrac1{400}`$. The window of the scale $`16^j`$ below a level $`q`$ is
$`[\,q - c\, 4^{-j},\ q - c\, 4^{-j-1}]`$ (`scaleLow`, `scaleHigh`), with the middle `scaleMid`; its
length is of the order $`1 / \sqrt{16^j}`$. The windows of consecutive scales touch
(`scaleHigh_eq_scaleLow_succ`). The marker of $`i`$ at a main scale $`s = 16^j`$ is the event
$`k_{i,s} \ge 2`$ at a level $`u_j`$ in the lower half of the window below $`\tfrac12`$.

**Step 1: arms** (modules `Explicit/ArmScan`, `Explicit/Arms`). Let $`i`$ be pivotal at the level
$`\tfrac12`$. The cluster of $`x`$ and the cluster of $`y`$ meet $`i`$ and are distinct once $`i`$ is closed,
and both have mass at least $`m`$. If each of them contains a member of $`i`$ whose cluster still has
mass at least $`s`$ at the lower level $`u_j`$, then $`k_{i,s} \ge 2`$ there
(`Network.two_le_contacts_of_not_armFails`). To bound the probability that this fails for $`x`$, close
$`i`$, expose the cluster of $`y`$, and scan the members of $`i`$ until one of them is joined to $`x`$. This
is a scan in the sense of §11.3, in the variant with a first exposure, with the test "the cluster
contains $`x`$", prefixes of $`4s`$ probes, and the threshold $`\theta = m^{-2}`$. A cluster of mass below
$`s \le m`$ misses $`x`$, so a failure of the arm is a failure of the trial. Since the number of scales
is of the order $`\log m`$, only a small part of them is lost: the probabilities that $`i`$ is pivotal
and the arm of $`x`$ fails, summed over the main scales, are at most
$`5b\, \bigl(\tfrac3{50} I_i + \tfrac{21}{20 m}\bigr)`$
(`Network.sum_bernExp_coordDeriv_mul_armFails_le_mainScales`). The same holds for $`y`$. Hence
(`Network.mul_sum_influence_sub_le_sum_bernExp_twoContacts`)

```math
\sum_j \sum_i E\bigl[\mathbf 1\{k_{i,s} \ge 2 \text{ at } u_j\}\, D_i f\bigr] \ge 5b\, \Bigl(\frac{22}{25}\, I - \frac{21}{10}\Bigr).
```

**Step 2: scores** (module `Explicit/Scores`). The score of the hyperedge $`i`$ in a window $`[u, v]`$
compares opening $`i`$ inside the window with not opening it. The marker of $`i`$ is read at $`u`$ and
does not read $`i`$. So the sums of scores over the marked hyperedges are orthogonal for different
windows, and each sum pairs with $`f`$ to give $`\sum_i E[\mathbf 1\{\text{marked}\}\, D_i f]`$, up to
the factor $`(1 - \tfrac12)/(1 - v)`$, which is at least $`1 - 10^{-6}`$ here. The function $`f`$ has
values in $`[0, 1]`$, so its variance is at most $`\tfrac14`$. By the Cauchy–Schwarz inequality
(`BernoulliCube.mul_sum_bernExp_mul_coordDeriv_le_sqrt`, `Network.arms_le_half_sqrt`)

```math
(1 - 10^{-6})\, 5b\, \Bigl(\frac{22}{25}\, I - \frac{21}{10}\Bigr) \le \frac12 \sqrt{\sum_j \Bigl(\frac1{v_j - u_j} + 2\Bigr) \sum_i P_{u_j}(k_{i,s} \ge 2)},
```

where $`v_j`$ is the upper end of the window and $`s = 16^j`$. One window with the marker $`1`$ gives
$`I \le \sqrt m`$ (`BernoulliCube.sum_influence_le_sqrt_card`, `Network.sum_influence_le_sqrt`).

**One logarithm** (module `Explicit/OneLog`). The contacts $`k_{i,s}`$ do not change if the terminals
get the mass $`s`$ in place of $`m`$ (`Network.contacts_terminalMass_congr`), and then the total mass is
at most $`m + 2s`$. So the contact bound gives, at every level in $`[\tfrac38, \tfrac12]`$,
$`\sum_i P_u(k_{i,s} \ge 2) \le 12\, (m + 2s) / \sqrt s`$
(`Network.sum_bernProb_two_le_contacts_terminalMass_le`). Take $`u_j`$ at the lower end of the window.
Then $`1/(v_j - u_j) = \tfrac{1600}3 \sqrt s`$, every main scale contributes about $`6400\, m`$ to the
sum under the root, and there are $`5b`$ of them. So $`I \le \text{const} \cdot \sqrt{m / b}`$, and with
$`\log m \le 22.268\, b`$ this gives the bound with one logarithm
(`Network.sum_influence_le_hundred_mul_sqrt`)

```math
I \le 100 \sqrt{\frac{m}{\log m}} \qquad (m \ge 2).
```

As long as $`\log\log m \le 30`$, this is stronger than the claim with $`3000 = 30 \cdot 100`$
(`Network.sum_influence_le_of_log_log_le`).

**Step 3: a good level in every window** (modules `Explicit/Potentials`, `Explicit/Births`,
`Explicit/SmallSide`, `Explicit/Markers`). The cuts are real numbers with $`D \ge 1`$,
$`\rho \ge D + 1`$, $`\beta > 1`$ and $`\rho \beta \le b`$. At a main scale $`s`$ they cut the masses of the
clusters at $`Ds`$, $`\rho s`$ and $`\rho \beta s`$. The *cut density* (`cutDensity`) has four terms: for
the excess over $`\rho s`$, for the doublings of a mass between $`s`$ and $`Ds`$, for the jumps of a mass
by the factor $`\beta`$, and for the clusters of mass at most $`\rho \beta s`$. It is

```math
B = \frac3\rho + \log_2\bigl(4(D + 1)\bigr) \Bigl( e^{(D + 1)/10^4} \sqrt{\frac{\log_{16}\bigl(2 (D + 1) b^4\bigr) + 1}{5b}} + \frac1{b^2} \Bigr) + \frac{\log 3 + (6b + 8) \log 16}{10\, b\, D \log \beta} + \frac12 \sqrt{\frac{\rho\beta}{b}}.
```

**Theorem (`Network.exists_levels_sum_bernProb_contacts_le`).** For $`b \ge 2^8`$ and all such cuts
there are levels $`u_j`$ in the lower halves of the windows with

```math
\sum_j 4^j \sum_i P_{u_j}(k_{i,16^j} \ge 2) \le \frac{3200}3 \cdot 5b\, m\, B.
```

With step 2, where now $`1/(v_j - u_j) \le \tfrac{3200}3\, 4^j`$, this gives the *parametric bound*
(`Network.sq_sum_influence_le_cutDensity`, and `Network.sq_sum_influence_randomEdges_le_cutDensity`
for every network with at most $`m`$ random hyperedges, all fair)

```math
I^2 \le 73500\, \frac{m}{b}\, B.
```

The number $`73500`$ is
$`\tfrac14 \bigl(\tfrac{3200}3\bigr)^2 / \bigl(5 \cdot (\tfrac{22}{25})^2\bigr) \approx 73462`$,
enlarged a little to absorb the small terms of step 2.

*Proof of the theorem.* Fix a main scale $`s`$ and put $`d = \lceil Ds \rceil`$, $`R = \rho s`$ and
$`T = \rho \beta s`$. If $`k_{i,s} \ge 2`$, then $`i`$ joins two clusters of mass at least $`s`$ when it
opens. Call this a *birth*, and sort the births by the mass of the new cluster.

*Births above $`T`$.* Let $`Y_e`$ be the mass of the cluster of an open hyperedge $`e`$, and

```math
\Phi = \frac{G_R}{R} + \frac{\Psi}{s} + \frac{\Theta}{d}, \qquad \Psi = \sum_{e \text{ open}} \Bigl\lfloor \log_2 \frac{\min(Y_e, 2d)}{s/2} \Bigr\rfloor_+, \qquad \Theta = \sum_{e \text{ open}} \Bigl\lfloor \log_\beta \frac{Y_e}{16^{2b}} \Bigr\rfloor_+
```

(`Network.birthPotential`), where $`\lfloor \cdot \rfloor_+`$ is the integer part, and $`0`$ for
negative numbers. A birth above $`T`$ raises $`\Phi`$ by at least $`1`$
(`Network.one_le_coordDeriv_birthPotential`):

- if two of the merged clusters have mass at least $`R`$, the excess $`G_R`$ grows by at least $`R`$;
- if at most one has mass at least $`d`$, take the lightest of the clusters of mass at least $`s`$: each
  of its at least $`s`$ hyperedges at least doubles the mass of its cluster, so $`\Psi`$ grows by at
  least $`s`$ (`Network.le_coordDeriv_doubling`);
- otherwise some cluster has a mass in $`[d, R)`$ and is merged into one of mass above $`T = \beta R`$:
  each of its at least $`d`$ hyperedges gains a factor $`\beta`$, so $`\Theta`$ grows by at least $`d`$
  (`Network.le_coordDeriv_jump`).

By Russo's formula and the mean value theorem some level $`u`$ in the lower half of the window has at
most (increment of $`E \Phi`$ over the lower half) / (length of the lower half) births above $`T`$ on
average. Here the length is $`\tfrac{3}{3200} / \sqrt s`$. So the level $`u`$ satisfies

```math
\sqrt s \sum_i P_u(k_{i,s} \ge 2) \le \sqrt s\, A + \frac{3200}3\, s\, \Delta(E \Phi)
```

(`Network.exists_level_sum_bernProb_contacts_le`), where $`\Delta`$ is the increment over the lower
half of the window and $`A`$ bounds the births of mass at most $`T`$ at all levels of the window.

It remains to add this up over the main scales. The four terms of $`B`$ come from the following four
bounds, up to the common factor $`\tfrac{3200}3 \cdot 5b\, m`$.

- *The excess* is at most the total mass $`3m`$ (`Network.excessMass_terminalMass_le`), so each scale
  contributes at most $`\tfrac{3200}3 \cdot 3m/\rho`$.
- *The jumps.* The potential $`\Theta`$ is the same for all scales, and the windows are ordered. So
  its increments add up to at most
  $`E_{1/2} \Theta \le m\, \bigl(\log 3 + (6b + 8) \log 16\bigr) / (2 \log \beta)`$
  (`Network.bernExp_half_mainJump_le`): each mass passes at most $`\log_\beta (3m/16^{2b})`$
  thresholds.
- *The doublings.* Let $`N_e = Y_e`$ for an open and $`N_e = 0`$ for a closed hyperedge. The term of $`e`$
  in $`\Psi`$ grows between two levels only if $`N_e`$ passes the value $`s / b^4`$, or if
  $`s/b^4 \le N_e < 2d`$ at the lower level (`Network.doublingTerm_increment`). The size test bounds
  the probability of the first event by $`1/(2b^2)`$ (`Network.bernProb_mainSize_sub_le`). The second
  event is decided by the exploration of the cluster of $`e`$ up to the mass $`2d`$. A change of measure
  compares its probability with that at the level $`\tfrac12`$, at the price of the factor
  $`e^{(D+1)/10^4}`$, a square root, and an error of at most $`1/(2b^2)`$
  (`Network.bernProb_atomMass_mem_Ico_le`, `Network.bernProb_mainWindow_le`). At the level
  $`\tfrac12`$ a given value of $`N_e`$ lies in $`[s/b^4, 2d)`$ for at most $`\log_{16}(2(D + 1) b^4) + 1`$
  scales (`card_filter_scales_le`). The Cauchy–Schwarz inequality over the $`5b`$ scales gives the
  second term of $`B`$ (`Network.sum_bernExp_doubling_sub_le`).
- *Births of mass at most $`T`$.* By steps 4 and 5 one may take $`A = 525\, m \sqrt{T / b} / s + 23`$,
  at all levels in $`[0.4985, \tfrac12]`$ (`Network.sum_bernProb_contacts_le_seedDeletion`), and
  $`\sqrt s\, A \le \tfrac{1600}3 m \sqrt{\rho\beta / b}`$. $`\square`$

**Step 4: contacts in a network with small clusters** (modules `Explicit/Multiplicity`,
`Explicit/Contacts`). The births of mass at most $`T`$ remain. Step 5 reduces them to a network from
which most large clusters are deleted, and this step bounds the contacts in such a network. Here the
vertices have mass $`0`$ and the hyperedges mass $`1`$, without terminals, and
$`Q = \sum_C (\mathop{\mathrm{mass}} C)^2`$ (`Network.clusterSum`).

**Theorem (`Network.sum_bernExp_contacts_sub_one_le_sqrt`).** Let $`b \ge 2^8`$, $`s = 16^j`$ with
$`j \ge 2b`$, and $`0.4985 \le q \le \tfrac12`$. In a network with at most $`m`$ hyperedges, all of level
$`q`$,

```math
\sum_i E_q (k_{i,s} - 1)_+ \le \frac{158}s \sqrt{\frac{m\, E_q Q}b} + 4.2.
```

*Proof.* This is steps 1 and 2 again, with the excess $`G_s`$ in place of $`f`$ and with the auxiliary
scales. Mark $`i`$ at the auxiliary scale $`r`$ if $`k_{i,r} \ge 2`$ at the lower end of the window of $`r`$
below $`q`$. Pair $`G_s`$ with the scores of these windows. From above, the pairing is at most
$`\sqrt{\mathop{\mathrm{Var}} G_s} \le \sqrt{E_q Q}`$ (§11.2) times the norm of the scores, and the
square of this norm is at most $`6401\, m b`$ (`Network.sum_window_le`). From below,
$`D_i G_s \ge s\, (k_{i,s} - 1)_+`$, and more than half of the auxiliary scales see the large clusters
at $`i`$: the scales that miss their marker lose, summed over $`i`$, at most
$`0.4935\, b \sum_i E_q (k_{i,s} - 1)_+ + 2.1\, b`$
(`Network.sum_bernExp_one_sub_twoContacts_mul_le`). For this the hyperedges that meet $`i`$ are
scanned as in §11.3, with the threshold $`\theta = m^{-3}`$; a scan loses at most $`0.1645\, b`$ scales
for each success (`Network.scanBound_auxLevels`). The lost clusters are counted by reversed scans, the
variant of §11.3 that counts the successes after the first. The errors may grow with $`m`$, so no
cut-off of the count is needed, and a sharper count gives the factor $`3`$ in place of $`4`$
(`Network.contacts_sub_one_mul_le_add_lostOther`, `Network.ScanBound.bernExp_sum_contacts_le_of_card_le`).
$`\square`$

**Step 5: deleting the clusters of random seeds** (module `Explicit/Seeds`). Select every hyperedge
as a seed with probability $`1 - e^{-1/T}`$, independently, and delete the clusters of the open seeds
and of the two terminals. Let $`J_i`$ be the event of a birth of mass at most $`T`$ at $`i`$. On $`J_i`$ the
merged cluster contains no terminal, because $`T < m`$, and has at most $`T`$ open hyperedges. So with
probability at least $`e^{-1}`$ none of them is a seed, and with probability at least $`\tfrac12`$ the
hyperedge $`i`$ is closed. Then $`i`$ keeps two clusters of mass at least $`s`$ in the residual network
(`Network.two_le_contacts_residual_attach`).
So $`\sum_i P(J_i)`$ is at most $`2e`$ times the expected excess contacts in the residual network
(`Network.sum_bernProb_le_two_mul_exp_mul`). Large clusters rarely survive the deletion: a cluster
of $`y`$ hyperedges contains no seed with probability $`e^{-y/T}`$, and $`y e^{-y/T} \le T/e`$, so the
residual network has $`E Q \le m T / e`$ (`Network.bernExp_clusterSum_sq_residual_attach_le`). It is fresh
given the deleted clusters. Step 4 and Jensen's inequality for the square root give the bound
$`525\, m \sqrt{T / b} / s + 23`$. For $`T = \rho \beta s`$ its main term is
$`525 \sqrt{\rho \beta / b}\; m / \sqrt s`$: it has the order of the contact bound of §11.2 with the
gain $`\sqrt{\rho \beta / b}`$.

**The cuts** (module `Explicit/Cuts`). For $`\log\log m \ge 30`$ choose $`D = 40 \log b`$,
$`\rho = b^{3/8}`$ and $`\beta = b^{1/8}`$ (`cuts_admissible`). The jumps are at most
$`\tfrac13 / \log^2 b`$. All other terms of $`B`$ are at most a negative power of $`b`$, up to
logarithms; for the doublings this holds because the factor $`e^{(D+1)/10^4}`$, which is about
$`b^{1/250}`$, is smaller than $`\sqrt b`$. The jumps are the source of the second logarithm,
squared: $`\log\log m \le \log b + 5 \log 2`$ (`log_log_le_log_natLog_add`), and
$`B\, (\log b + 5 \log 2)^2 \le 5`$ (`cutDensity_mul_sq_le`). So

```math
I \le \sqrt{73500 \cdot 22.268 \cdot 5}\; \frac1{\log\log m} \sqrt{\frac m{\log m}} \le \frac{3000}{\log\log m} \sqrt{\frac m{\log m}}
```

(`le_of_forall_cuts`). Together with the bound with one logarithm for $`\log\log m \le 30`$ this
proves the theorem (module `Explicit/Bound`). $`\square`$

**All $`m`$ and all probabilities.** Let $`\mathtt{explicitInfluence}(m)`$ be the right side of the
first theorem for $`m \ge 3`$, and $`m`$ for $`m < 3`$. Then $`I \le \mathtt{explicitInfluence}(m)`$ for
every $`m`$ (`Network.sum_influence_le_explicitInfluence`). By the fair restriction of §9.7, in every
network with at most $`m`$ random hyperedges and any probabilities
(`Network.sum_min_mul_influence_le_explicitInfluence`)

```math
\sum_i \min(p_i, 1 - p_i)\, I_i \le \tfrac12\, \mathtt{explicitInfluence}(m).
```

**The tail (`summable_sq_div_sq`, `tsum_ite_sq_div_sq_le`).** The nets of §10.3 need the
convergence of $`\sum_m M(m)^2 / m^2`$; a bound of the order $`\sqrt{m / \log m}`$ alone would not give
it. Let $`N \ge 3`$ and $`M \ge 0`$ with $`M(m) \le C \sqrt{m / \log m} / \log\log m`$ for $`m > N`$. Then
the series converges, and $`\sum_{m > N} M(m)^2 / m^2 \le C^2 / \log\log N`$. Indeed the terms are at
most $`C^2 / (m \log m\, (\log\log m)^2)`$, and for $`x \ge 3`$ (`inv_mul_log_mul_log_log_sq_le_sub`)

```math
\frac1{(x + 1) \log(x + 1)\, (\log\log(x + 1))^2} \le \frac1{\log\log x} - \frac1{\log\log(x + 1)}.
```

### 11.5 Operational clocks for the two connection models

The common construction is in `Influence/Clock`, the two models in `Influence/HyperedgeClock`
and `Influence/BondExponent`. The Poisson laws and marked placements are in `Tools/Probability`;
`Network/CrossingRate` defines the rates used in the bond estimate.

A clock is a continuous-time exploration of the connection event. Its state carries residual Poisson
rates for the hyperedges, and a constant rate $`\log 2`$ corresponds to a fair bit
(`rateBias_const_log_two`). The two models use one construction. Only the way the clock reads a
merger differs.

**Poisson placements.** The laws and expectations are in `ProbabilityTheory`. The count at horizon $`L`$ includes
arrivals exactly at the horizon. At positive rate the residual wait is independent of the
count; the result also holds with independent uniform marks. Rescaling coordinates beyond
a prefix gives `lintegral_expSeqLaw_eq_hybridExpLaw` for every nonnegative prefix functional,
without a measurability assumption on that functional. For events determined by the first
$`m`$ waits on good sequences the probability derivative is bounded by $`\sqrt{m}/(2v)`$
at rate $`v>0`$.

`poissonExp v r` integrates over count vectors; `markedPoissonExp r` integrates over ordered
placements with two continuous marks. Their common projection to occupied coordinates has
Bernoulli biases $`1-\exp(-v r_e)`$. `markedPoissonExp_occupied_eq_poissonExp` compares the
two expectations on this projection, not on arbitrary marked functionals. `poissonLIntegral`
handles nonnegative functions of marked words. The insertion, split, superposition, minimum
and maximum formulas retain their symmetry and integrability hypotheses.

**The public state and the labels.** The public state of a clock consists of a partition of the
original vertices and the residual Poisson rates (`ClockState`). A label specifies an edge and two
ports in different terminal components (`PortLabel`, `PortLabel.port`), and the label event of a
label is `ClockModel.labelEvent`, with probability `ClockModel.labelProb` and intensity
`ClockModel.intensity`. An exposure is admissible in a clock state if `Exposure.Valid` holds, and
`Exposure.child` gives the state after it. The derivative of a connection probability in the rates is
a weighted sum of influences (`rateDeriv_eq_sum_mul_influence`), which is how the clock transfers the
influence to the exploration.

**Hidden histories of the two arms.** The two arms disintegrate the same labelled law. A history
records the revealed edges, the positive and negative requirements on them, and the port from which
the exterior connection is tested (`ArmState`, `Interior`, `Success`). The stored coefficients are
densities relative to the unconditioned completion, not normalized probabilities
(`successProb`, `interiorProb`, `armWeight`). Their masses are obtained by multiplying by the
corresponding event probabilities. So a coefficient gives zero mass to impossible events, without
division by their probability. Updating a history discharges the positive requirements already met,
and the new coefficients are summed over the histories with the same update.

A completed configuration is admissible only if it closes every zero-rate edge. This is exactly the
support of the ordinary completion law (`Exposure.Valid.support`). The restriction matters after an
exposure that leaves some rates zero. The child-node proof, the integrated log-density comparison and
the delay estimate (modules `Clock/Step/ChildNode`, `Clock/Step/Integration`, `Clock/Step/Delay`) are
independent of which clock chose the exposure.

**Exterior searches and promoted prefixes.** A stopped exterior search counts every atom in the
hyperedge model and counts only mergers in the bond model (module `Clock/Step/ExteriorSearch`). It
ignores the revealed names without removing them from the probability space. The scan reads one
wait per arrival, not one per edge (`Clock/Scan/Prefix`). A promoted prefix adds low marks only on
inspected lengths, so no new mark can contradict the required state of a revealed edge
(`poissonLIntegral_promote_append`, module `Clock/Scan/PrefixTransfer`). A statistic of the first $`k`$
waits has the same joint expectation with a completed-word test after extending the search to any
$`K \ge k`$. So all earlier ages can use the same observed sequence at a fixed endpoint. The expectation
comparison under a change of the tail law needs no measurability assumption on the promoted integrand.

**Volume estimates.** The ordinary volume bound of the censored hyperedge clock is $`0.318`$
(`Influence/HyperedgeClock/Ordinary/StepBill`). The ordinary volume bound of the bond clock is
$`0.218`$ (`Influence/BondExponent/Scalar/Constants`). Both proofs use one parameterized Mellin
comparison (`Influence/BondExponent/Scalar/Mellin`). In the bond case the volume at short ages is the
expected number of mergers, and at a long stop it is the squared residual derivative. For a fixed
initial partition the open rank is the drop in the cluster count after mapping to the quotient
(`Influence/BondExponent/OpenRank`). Only the long-step second moment needs the all-pairs crossing
estimate
(`Influence.BondExponent.CrossingRateSecondMomentZero`):

```math
\mathbb E \sum_{P \in \mathrm{classPairs}(\pi)} \mathrm{crossingRate}(r, \pi, P)^2 \le 32 \sum_e r_e,
```

where `Network.crossingRate` counts each hyperedge with representatives in both classes once, and
`Setoid.classPairs` lists the pairs of distinct classes. The clocks give the fair bond bound with
prefactor $`e^{58}`$. Substitution reduces this to two. In the bond model ordinary activation
uses a strict threshold, while exposure at the freeze time includes equality.

### 11.6 Influence exponents: power bounds and a lower bound

Modules `Influence/HyperedgeClock/Main`, `Influence/BondExponent/Main`, `Influence/LowerBound/*`
(with `Main`), `Influence/Norm`, and `FourPoint/PowerRate`.

**Weighted influence of hyperedges** (`influencePowerSaving`, `Network.sum_two_mul_min_mul_influence_le_mul_rpow`). In every
finite network of hyperedges, for every set $`S`$ of hyperedges and all $`p \in [0, 1]^E`$, with
$`I_e`$ the influence of $`e`$ on $`\{x \leftrightarrow y\}`$,

```math
\sum_{e \in S} w_e\, I_e \le e^{60}\Bigl(\sum_{e \in S} w_e\Bigr)^{49975/100000}, \qquad w_e = 2\min(p_e, 1 - p_e).
```

There is no bound on the number of members of a hyperedge, and the other coordinates may have
arbitrary biases, including $`0`$ and $`1`$. Since $`w_e \le 1`$ and $`w_e = 0`$ for the hyperedges of
probability $`0`$ or $`1`$, one has $`\sum_e w_e \le m`$ for $`m`$ random hyperedges, so
$`\sum_e \min(p_e, 1 - p_e)\, I_e \le \tfrac12 e^{60}\, m^{49975/100000}`$. The proof pins the other
hyperedges, contracts the sure ones, and applies the hyperedge clock of §11.5 to the resulting fair
network.

**Fair hyperedges** (`Network.sum_influence_le_three_halves_mul_rpow`). For a set $`S`$ of
fair hyperedges, with any biases elsewhere,

```math
\sum_{e \in S} I_e \le \tfrac32\, \lvert S \rvert^{1/2 - 10^{-6}}.
```

The proof interpolates the weighted bound with the square-root bound (`Network.sum_influence_le_sqrt`).

**Fair bonds** (`fairInfluenceBound_two_bond`). In a bond network with at most $`m`$ random
bonds, all fair, the sum over the random bonds is at most $`2m^{499/1000}`$. Substitution
removes the initial prefactor (`FairInfluenceBound.with_two`). This gives §9.7.

**Norm bound for bonds** (`bondInfluenceNorm`, `Network.IsBond.sum_influence_rpow_le_two_mul_max`). Let $`S`$ be a set of fair
edges of a bond network whose other edges have any probabilities, and let $`P`$ be the probability of
$`\{x \leftrightarrow y\}`$. Then

```math
\Bigl(\sum_{e \in S} I_e^{1000/501}\Bigr)^{501/1000} \le 2 \max(P, 1 - P).
```

The theorem holds for vertex and edge types in arbitrary finite universes
(relabelling by `Network.influence_relabel`).

**The bond exponent** (`bondInfluenceExponent`, `bondInfluenceExponent_mem_Icc`). Let
`bondInfluenceExponent` be the infimum of the exponents $`\gamma`$ for which some prefactor $`C`$ gives
the fair bond bound $`C m^\gamma`$. Then

```math
\frac{851}{2500} \le \mathtt{bondInfluenceExponent} \le \frac{499}{1000}.
```

The upper endpoint is the bound of the previous paragraph. The lower endpoint is the construction below
(`FairInfluenceBound.le_exponent`). Neither endpoint is asserted to be optimal.

**The lower bound** (`bondInfluenceLowerBound`, `BondInfluenceLowerBound`). For every $`m \ge 1`$ there
is a connected network of at most $`m`$ fair bonds, in which every pair of vertices is joined when all
bonds are open, and whose total influence on the connection of two of its vertices is at least
$`10^{-8} m^{851/2500}`$. Every power-law bound for fair bonds therefore has an exponent at least
$`851/2500`$.

The construction takes a symmetric fixed point of a ten-copy three-outlet junction (module
`Influence/LowerBound/FixedPoint`, with the junction in `Influence/LowerBound/TenCopy`). A greedy
substitution tree controls the response at every leaf (`Influence/LowerBound/GreedyTree`). Each copy of
the starter contributes one fair spoke (`Influence/LowerBound/SplitStarter`). Pinning the other
coordinates and restricting to a connected component gives the finite witness
(`Influence/LowerBound/Main`, `exists_connected_fair_bondNetwork_of_pinning`). The statement is
proved for arbitrary finite types by relabelling (`Influence.LowerBound.exists_bondNetwork_sum_influence_ge`).

### 11.7 Series-parallel networks

Module `Influence/SeriesParallel`.

A *series-parallel* network with the ends $`a`$ and $`b`$ is a single edge between $`a`$ and $`b`$, or
consists of two smaller series-parallel networks in series or in parallel that have no other vertex
in common (`Network.IsSeriesParallel`).

**Theorem (`Network.IsSeriesParallel.sum_influence_le`,
`Network.IsSeriesParallel.sum_influence_le_rpow`).** In a series-parallel network with $`m`$ fair edges
and any other probabilities let $`P = P(a \leftrightarrow b)`$. The influences of the fair edges on
$`\{a \leftrightarrow b\}`$ satisfy

```math
\sum_i I_i \le \bigl(4 P (1 - P)\bigr)^{2/3}\, m^{1/3} \le m^{1/3}.
```

*Proof.* By induction over the construction. In series the connection probabilities $`x`$ and $`y`$ of
the two parts are multiplied, and their sums $`\Sigma_1`$ and $`\Sigma_2`$ of influences give
$`y \Sigma_1 + x \Sigma_2`$. Hölder's inequality with the exponents $`\tfrac32`$ and $`3`$ reduces the
claim to $`y^{3/2} x (1 - x) + x^{3/2} y (1 - y) \le x y (1 - x y)`$. With $`x = \xi^2`$ and
$`y = \eta^2`$ this is

```math
1 - \xi^2 \eta^2 - \eta (1 - \xi^2) - \xi (1 - \eta^2) = (1 - \xi)(1 - \eta)(1 - \xi \eta) \ge 0 .
```

In parallel the same holds for the probabilities of no connection. $`\square`$

## 12. Percolation on the Lattice $`\mathbb Z^d`$

This chapter leaves finite networks. Every bond of the lattice $`\mathbb Z^d`$ is open with
probability $`p`$, independently of the others. The questions are those of the classical theory: for
which $`p`$ there is an infinite cluster, how fast the probability of a connection decays with the
distance when there is none, at which points this probability is largest, and what happens at the
critical bias.

The main theorems of §12.2–§12.5 and the inequality $`p_c < 1`$ of §12.9 are classical; a general
reference is G. Grimmett, *Percolation*, 2nd edition, Springer, 1999 (`Gri99`). The decay near an
axis in §12.14 is known as well. The estimates of §12.6, §12.12, and §12.13, the inequalities of
§12.7, §12.8, and §12.10, and the test of §12.15, which uses ideas of Y. Feng, are proved in the
sources that the catalog names; no claim is made that they are new. That there is no infinite
cluster at $`p_c`$, also in §12.15, is a theorem of other authors, for $`3 \le d \le 10`$ from 2026.
The companion monograph *Monotone Functions of Independent Bits* (Chapters 26–31) gives the sources.

Section 12.16 lists the lattice headline statements, including the expansion in every direction.
The arithmetic applications are in §§10.12–10.18.

**Notation.** The dimension $`d`$ is any natural number unless a theorem restricts it.

| Symbol | Meaning | Lean |
|---|---|---|
| $`e_1, \dots, e_d`$ | the coordinate steps | `step` |
| $`\lVert x \rVert`$, $`\lVert x \rVert_1`$ | $`\max_i \lvert x_i \rvert`$ and $`\sum_i \lvert x_i \rvert`$ | `supNorm`, `oneNorm` |
| $`\Lambda_n`$, $`\partial\Lambda_n`$ | the box $`\{\lVert x \rVert \le n\}`$ and the sphere $`\{\lVert x \rVert = n\}`$ | `box`, `sphere` |
| $`P_p`$ | the law of bond percolation with the bias $`p \in [0, 1]`$ | `law` |
| $`\tau_p(x, y)`$ | the two-point function $`P_p(x \leftrightarrow y)`$ | `twoPoint` |
| $`C(x)`$ | the open cluster of $`x`$ | `cluster` |
| $`\theta(p)`$ | the percolation probability $`P_p(\lvert C(0) \rvert = \infty)`$ | `percProb` |
| $`p_c`$ | the critical bias $`\inf \{p : \theta(p) > 0\}`$, with $`\inf \varnothing = 1`$ | `criticalBias` |
| $`\pi_p(n)`$ | the one-arm probability $`P_p(0 \leftrightarrow \partial\Lambda_n)`$ | `armProb` |
| $`\xi_p(x)`$ | the rate of decay of $`\tau_p(0, nx)`$ in $`n`$ (§12.5) | `decayRate` |
| $`\lambda(p)`$ | the inverse correlation length $`\xi_p(e_1)`$ | `invCorrLength` |
| $`\chi(p)`$ | the mean cluster size $`E_p \lvert C(0) \rvert`$ | `meanClusterSize` |

The names of this chapter are in the namespace `Percolation.Lattice`, and the prefix `Lattice.` is
omitted. Names with the prefix `Network.` hold for networks that need not be lattices. Names with
the prefix `BernoulliCube.` are in `BernoulliCube`.

**The main theorems.**

| Theorem | Statement | Section |
|---|---|---|
| critical bias | $`\tfrac{1}{2d - 1} \le p_c \le \tfrac{39}{40}`$ for $`d \ge 2`$ | §12.3, §12.9 |
| sharpness | for $`p < p_c`$ there is $`c > 0`$ with $`\pi_p(n) \le e^{-cn}`$ for all $`n`$ | §12.4 |
| mean-field bound | $`\theta(p) \ge \tfrac{p - p_c}{p (1 - p_c)}`$ for $`p \ge p_c`$, if $`p_c < 1`$ | §12.4 |
| correlation length | for $`d \ge 1`$: $`\lambda(p) > 0`$ exactly for $`0 < p < p_c`$ | §12.5 |
| mean cluster size | for $`d \ge 1`$: $`\chi(p) < \infty`$ exactly for $`p < p_c`$ | §12.5 |
| logarithmic correction | $`0 \le -\ln \tau_p(0, x) - \xi_p(x) \le 12 d^3 \ln\bigl(B (1 + \lVert x \rVert)\bigr)`$ for $`0 < p < p_c`$, with $`B = 2 + \tfrac1p + \tfrac1{\lambda}`$ | §12.6 |
| convexity | the mean number of clusters of a finite bond network is convex in the rates $`-\ln(1 - p_e)`$ | §12.7 |
| nearest neighbours | $`\tau_p(0, e_i) \ge \tau_p(0, x) + p (1 - p)^{4d - 1}`$ for $`\lVert x \rVert_1 \ge 2`$ | §12.8 |
| detour inequality | $`\bigl(1 + \tfrac{p^2 (1 - p)^{2d}}{4 d^2}\bigr)\, \tau_p(x, z)\, \tau_p(z, y) \le \tau_p(x, y)`$ for $`d \ge 2`$, $`z \ne x, y`$ | §12.10 |
| ruler | for $`2dap < 1`$ and $`i \ne j`$: $`\tau_p(e_j, a e_i) / \bigl(\tau_p(0, e_i)\, \tau_p(0, a e_i)\bigr)`$ differs from $`a + 1`$ by at most $`8 d^3 9^d\, (a + 1)\, a^2 p^2`$ | §12.10 |
| renewal structure | for $`0 < p < p_c`$ and $`v_1 > 0`$: $`e^{\lambda v_1} \tau_p(0, v) = D(v) + \sum_{k \ge 0} (g * f^{*k} * g)(v)`$ with nonnegative $`D, g, f`$ that decay exponentially and $`\sum f = 1`$ | §12.11 |
| renewal estimate | for $`0 < p < p_c`$, a supporting tilt $`t`$ (§12.5), and $`t \cdot v > 0`$: the part of $`e^{t \cdot v}\, \tau_p(0, v)`$ from the clusters that cannot be cut at a site between $`0`$ and $`v`$ decays exponentially in $`\lVert v \rVert`$, on the scale $`\exp(B^{C_d})`$ with an explicit $`C_d`$ | §12.12 |
| smoothness | for $`0 < p < p_c`$ and the differences $`\Delta_i g(y) = g(y + e_i) - g(y)`$: $`\lvert \Delta_i^k (e^{t \cdot y} \tau_p(0, y)) \rvert \le \lVert x \rVert^{-k/5}`$ if $`t`$ is a supporting tilt at $`x`$, $`\lVert y - x \rVert \le \lVert x \rVert^{1/2}`$, and $`\lVert x \rVert \ge \exp(B^{C_{d, k}})`$ | §12.13 |
| decay near an axis | $`n^{(d - 1)/2} e^{\lambda n}\, \tau_p(0, n e_i + y) = A e^{-\lvert y \rvert^2 / (2Vn)} + O(\tfrac1n)`$ for $`d \ge 2`$, $`0 < p < p_c`$, $`y_i = 0`$, with the Euclidean norm $`\lvert y \rvert`$ | §12.14 |
| all directions | expansion of $`\log\tau_p(0,x)`$ through the homogeneous term of degree $`-1`$, with error $`\le E/\lVert x\rVert_\infty^2`$ | §12.14a |
| finite-scale alternative | for $`d \ge 2`$ and $`0 < p < p_c`$: $`\tau_p(x, y) \ge t`$ implies $`\lVert y - x \rVert \le C t^{-A}`$, with $`A`$ and $`C`$ that depend only on $`d`$ | §12.15 |
| test of the phase | for $`d \ge 2`$: $`m = m(d)`$ explicit inequalities between pair probabilities hold simultaneously at some placement of the sites exactly when $`0 < p < p_c`$ | §12.15 |
| computability | one algorithm computes $`p_c(\mathbb Z^d)`$ with any precision, for all $`d \ge 2`$ | §12.15 |

### 12.1 The model and its symmetries

Modules `Network/Relabel`, `Lattice/Defs`, `Lattice/Norms`, `Lattice/Basic`, and
`Lattice/PartitionLaw`.

**Cayley networks.** Let $`\Gamma`$ be a group, written additively but not necessarily commutative,
and let $`s_i \in \Gamma`$, $`i \in \iota`$, be a family of *steps*. The *Cayley network* has the vertex
set $`\Gamma`$ and the bonds $`(g, i)`$, $`g \in \Gamma`$, $`i \in \iota`$, where $`(g, i)`$ joins $`g`$ and
$`g + s_i`$ (`Network.cayley`). Translations carry clusters to clusters: $`a + x`$ and $`a + y`$ are
joined in $`\omega`$ exactly when $`x`$ and $`y`$ are joined in the translated configuration
(`Network.conn_cayley_add_left`). More generally this holds for every relabelling of vertices and
hyperedges that respects membership (`Network.conn_relabel`).

**The lattice** is the Cayley network of the steps $`e_1, \dots, e_d`$ in $`\mathbb Z^d`$ (`network`).
So the bond $`(x, i)`$ joins $`x`$ and $`x + e_i`$, and every site is an end of $`2d`$ bonds
(`card_incidentBonds`). The law $`P_p`$ is the product measure of §12.2 with the same bias $`p`$ for
every bond. Two norms measure distances, and
$`\lVert x \rVert \le \lVert x \rVert_1 \le d \lVert x \rVert`$ (`supNorm_le_oneNorm`,
`oneNorm_le_mul_supNorm`). A shortest path from $`0`$ to $`x`$ has $`\lVert x \rVert_1`$ steps
(`exists_geodesic`, `oneNorm_le_add_one_of_mem`). The box $`\Lambda_n`$ has $`(2n + 1)^d`$ sites
(`card_box`), and $`\lvert \partial\Lambda_n \rvert \le 2d (2n + 1)^{d - 1}`$ for $`d \ge 1`$
(`card_sphere_le_mul`).

**Symmetries.** The law $`P_p`$ is invariant under translations and under *signed permutations*, which
permute the coordinates and change the signs of some of them (`measurePreserving_add_left`,
`signedPerm`, `measurePreserving_signedPerm`). Hence

- $`\tau_p(a + x, a + y) = \tau_p(x, y)`$, so $`\tau_p(x, y) = \tau_p(0, y - x)`$ (`twoPoint_add_left`,
  `twoPoint_eq_zero_sub`);
- $`\tau_p(0, x)`$ depends only on the numbers $`\lvert x_i \rvert`$ and not on their order
  (`twoPoint_zero_abs`, `twoPoint_perm`), and it has the same value at all $`2d`$ neighbours of $`0`$
  (`twoPoint_step_eq`, `twoPoint_zero_neg`);
- $`\theta(p)`$ is the probability that the cluster of any given site is infinite
  (`measureReal_cluster_infinite`).

**First bounds.** A shortest path from $`0`$ to $`x`$ is open with probability $`p^{\lVert x \rVert_1}`$,
so $`\tau_p(0, x) \ge p^{\lVert x \rVert_1}`$ (`pow_oneNorm_le_twoPoint`). For $`x \ne y`$ the site $`x`$
is isolated with probability $`(1 - p)^{2d}`$, and it has an open bond with probability at most $`2dp`$.
So $`(1 - p)^{2d} \le 1 - \tau_p(x, y)`$ and $`\tau_p(x, y) \le 2dp`$
(`one_sub_pow_le_one_sub_twoPoint`, `twoPoint_le_two_mul`).

**Marked sites.** The open clusters divide finitely many marked sites into blocks. The law of this
random partition is `partitionLaw`. Every probability that speaks only about connections between
marked sites is a sum of its masses (`lawProb_partitionLaw`, `connProb_partitionLaw`).

### 12.2 Countable networks: Harris, van den Berg–Kesten, and local modification

Modules `Network/Countable`, `Network/Inside`, `Network/Retraction`, `Network/GluedGraph`, and
`Network/GluedPeaks`, and the modules `CountableMeasure`, `CountableHarris`,
`CountableIndependence`, and `LocalModification` of `BernoulliCube` (section 21 of its
`GUIDE.md`).

Let $`G`$ be a network with any set $`V`$ of vertices and a countable set $`E`$ of hyperedges, and let
$`p_e \in [0, 1]`$. The law $`P`$ of the configuration is the product measure on $`\{0, 1\}^E`$
(`BernoulliCube.bernMeasure`), and $`P(x \leftrightarrow y)`$ is `Network.connProb G p x y`. On a
finite network this is the finite sum of §1.2 (`Network.connProb_eq_bernProb`).

**Finite certificates.** A connection uses finitely many hyperedges (`Network.exists_finset_conn`).
Three facts follow.

- The event $`\{x \leftrightarrow y\}`$ is open in the product topology, hence measurable
  (`Network.isOpen_setOf_conn`, `Network.measurableSet_setOf_conn`). If $`V`$ is countable, the event
  that the cluster of $`x`$ is infinite is measurable
  (`Network.measurableSet_setOf_cluster_infinite`).
- $`P(x \leftrightarrow y)`$ is the limit of the connection probabilities in the finite subnetworks,
  along the finite sets of hyperedges ordered by inclusion (`Network.tendsto_connProb_comp`).
- $`P(x \leftrightarrow y)`$ increases with the biases (`Network.connProb_mono`), and it does not
  decrease under a homomorphism of networks that is injective on hyperedges, in particular when
  hyperedges are added (`Network.connProb_le_connProb_of_hom`).

**Percolation inside a set.** For $`W \subseteq V`$ the configuration *inside* $`W`$ closes every
hyperedge with a member outside $`W`$ (`Network.inside`). A connection inside $`W`$ depends only on the
hyperedges contained in $`W`$ (`Network.dependsOn_conn_inside`). Measurable events that depend on
disjoint sets of hyperedges are independent (`BernoulliCube.bernMeasure_inter_eq_mul_of_dependsOn`).

**Theorem (Harris' inequality, `BernoulliCube.mul_le_bernMeasure_inter`).** For increasing
measurable events $`A, B \subseteq \{0, 1\}^E`$

```math
P(A)\, P(B) \le P(A \cap B).
```

Increasing measurable functions on $`\{0, 1\}^E`$ are bounded, and any two of them have a nonnegative
covariance (`BernoulliCube.covariance_bernMeasure_nonneg`).

*Proof.* If every point of $`A`$ and of $`B`$ has a finite certificate, the probabilities are limits of
probabilities on finite cubes, where the inequality is known (§1.2). For a general increasing
measurable $`A`$ and $`\varepsilon > 0`$ take a compact set $`K`$ in the complement of $`A`$ with
$`P(K) > 1 - P(A) - \varepsilon`$. The set of the points below some point of $`K`$ is closed, and it
does not meet $`A`$, because $`A`$ is increasing. Its complement $`U`$ is open and increasing, contains
$`A`$, and has $`P(U \setminus A) < \varepsilon`$ (`IsUpperSet.exists_isOpen_bernMeasure_sdiff_lt`).
Points of open sets have finite certificates (`BernoulliCube.isOpen_iff_exists_certifies`), so the
inequality holds for such sets $`U`$, and $`\varepsilon \to 0`$ gives it for $`A`$ and $`B`$. For functions
one integrates over the level sets. The same approximation shows that $`P(A)`$ increases with the
biases (`BernoulliCube.bernMeasure_mono_bias`). $`\square`$

For connections this gives
$`P(x \leftrightarrow y)\, P(y \leftrightarrow z) \le P(x \leftrightarrow z)`$
(`Network.connProb_mul_connProb_le`). On the lattice, by translation, the two-point function is
supermultiplicative (`twoPoint_mul_le`):

```math
\tau_p(0, x)\, \tau_p(0, y) \le \tau_p(0, x + y).
```

**The van den Berg–Kesten inequality (`Network.bernMeasure_boxAll_conn_le_prod`).** For finitely
many pairs $`x_j, y_j`$

```math
P\Bigl(\mathop{\square}_j \{x_j \leftrightarrow y_j\}\Bigr) \le \prod_j P(x_j \leftrightarrow y_j),
```

where $`\square`$ is disjoint occurrence (§6). This is a case of Reimer's inequality on countable
products (§6.1; `BernoulliCube.bernMeasure_boxAll_le_prod`).

**Local modification (`BernoulliCube.prod_min_mul_bernMeasure_le`).** Let $`F \subseteq E`$ be finite
and $`D \subseteq \{0, 1\}^E`$ measurable. If every configuration of an event $`A`$ can be changed on
$`F`$ into a configuration of $`D`$, then

```math
\Bigl(\prod_{e \in F} \min(p_e, 1 - p_e)\Bigr) P(A) \le P(D).
```

Indeed $`P(D) = \sum_y \mu(y)\, P(D_y)`$, where $`y`$ runs over the states of $`F`$, $`\mu(y)`$ is the
probability of $`y`$, and $`D_y`$ is the event that the configuration with the state $`y`$ on $`F`$ lies in
$`D`$ (`BernoulliCube.sum_bernWeight_mul_bernMeasure`). The events $`D_y`$ cover $`A`$, and every $`\mu(y)`$
is at least the product on the left. In percolation this principle is known as finite energy. The
proofs below do not need it; the surgery of §12.12 compares the weights of clusters directly.

**Retracts (`Network.conn_iff_of_retraction`, `Network.connProb_eq_of_retraction`).** Let a map $`r`$
of the vertices of a network $`G'`$ to a part $`G`$ of it fix the vertices of $`G`$ and contract every
hyperedge outside $`G`$ to one vertex. Then two vertices of $`G`$ are joined in $`G'`$ exactly if they
are joined in $`G`$ alone. This is so if whoever leaves $`G`$ has to come back through the same vertex.

**Homogeneity is not enough (`eventually_gluedPeaks_neighbour_loses`).** On $`\mathbb Z^d`$ no site is
joined to $`0`$ with a larger probability than a neighbour (§12.8). This does not follow from the fact
that all sites look alike. Let a *piece* have two peaks and $`n + 1`$ middle vertices, each joined to
both peaks, and glue infinitely many pieces together like a tree, so that every vertex is a peak of
one piece and a middle vertex of another one (`gluedGraph`, `gluedPeaks`). The graph is connected and
vertex-transitive, and every vertex has $`n + 3`$ neighbours (`gluedGraph_connected`,
`gluedPeaks_exists_iso`, `ncard_neighborSet_gluedPeaks`). For every $`\beta \in (0, 1)`$, all large
$`n`$, and all $`p \in [\beta, 1)`$ every vertex is joined to some vertex at distance $`2`$ with a larger
probability than to each of its neighbours. Every piece is a retract, so this is a comparison in one
piece, the other peak against a middle vertex (`connProb_gluedPeaks`, `Network.bernProb_peaks_sub`).

*Literature.* T. E. Harris, *A lower bound for the critical probability in a certain percolation
process*, Proc. Cambridge Philos. Soc. 56 (1960), 13–20; J. van den Berg and H. Kesten, J. Appl.
Probab. 22 (1985), 556–569.

### 12.3 Path counting and the critical bias

Modules `Network/OpenPath`, `Lattice/PathCounting`, `Lattice/DirectedWalks`, and `Lattice/Arm`.

**Open paths (`Network.HasOpenPath`).** A long connection contains a long open path without repeated
vertices, and the mean number of such paths is easy to bound. Let $`N : V \to \mathbb N`$ be a
function that changes by at most one along every hyperedge of a network. If $`x \leftrightarrow y`$,
then for every $`n \le N(y) - N(x)`$ an open path of $`n`$ steps without repeated vertices starts at $`x`$
(`Network.hasOpenPath_of_conn`). In a bond network the first bond of such a path is independent of
the rest, because the rest does not return to the starting point
(`Network.IsBond.measureReal_hasOpenPath_succ_le`). On $`\mathbb Z^d`$ there are $`2d`$ choices for the
first step and $`2d - 1`$ for every further one. So an open path of $`n + 1`$ steps starts at a given
site with probability at most

```math
2dp\, \bigl((2d - 1) p\bigr)^n
```

(`measureReal_hasOpenPath_le_mul_pow`). With $`N = \lVert \cdot \rVert_1`$ and
$`N = \lVert \cdot \rVert`$ this gives, for every $`p \in [0, 1]`$,

```math
\tau_p(x, y) \le (2dp)^{\lVert y - x \rVert_1}, \qquad \pi_p(n) \le (2dp)^n
```

(`twoPoint_le_pow_oneNorm`, `armProb_le_pow`), and sharper forms with $`2d - 1`$ in place of $`2d`$
after the first step (`twoPoint_le_mul_pow`, `armProb_succ_le_mul_pow`).

*Few steps in a wrong direction.* If the $`i`$-th coordinate of $`y - x`$ is $`a \ge 0`$, then at most
$`\binom{a + m}a (2d)^m \le (2d (a + 1))^m`$ walks with $`a + m`$ steps lead from $`x`$ to $`y`$
(`card_walk_le_choose_mul_pow`, `card_walk_le_pow`), much fewer than $`(2d)^{a + m}`$. §12.10 has a
bound for $`\tau_p`$ of this kind.

**Arms.** The norm $`\lVert \cdot \rVert`$ changes by at most one along a bond. So a connection from
$`0`$ to a site $`x`$ with $`\lVert x \rVert \ge n`$ meets $`\partial\Lambda_n`$, and it reaches
$`\partial\Lambda_n`$ inside $`\Lambda_n`$ (`exists_mem_sphere_conn_inside`; for general networks
`Network.exists_conn_inside_of_le`). Hence:

- The event $`\{0 \leftrightarrow \partial\Lambda_n\}`$ depends only on the bonds inside $`\Lambda_n`$
  (`dependsOn_arm`). Its probability $`\pi_p(n)`$ is continuous and nondecreasing in $`p`$ and
  nonincreasing in $`n`$ (`continuous_armProb`, `armProb_mono`, `armProb_antitone`).
- $`\tau_p(0, x) \le \pi_p(\lVert x \rVert)`$, and
  $`\pi_p(n) \le \sum_{x \in \partial\Lambda_n} \tau_p(0, x)`$ (`twoPoint_le_armProb`,
  `armProb_le_sum_twoPoint`).
- The cluster of $`0`$ is infinite exactly when it meets every sphere $`\partial\Lambda_n`$
  (`cluster_infinite_iff`), so $`\pi_p(n) \to \theta(p)`$ as $`n \to \infty`$ (`tendsto_armProb`).

**Theorem (the critical bias).** $`\theta(p) = 0`$ for $`p < p_c`$ and $`\theta(p) > 0`$ for $`p > p_c`$
(`percProb_eq_zero_of_lt`, `percProb_pos_of_lt`). Moreover

- $`p_c(\mathbb Z^d) \ge \tfrac{1}{2d - 1}`$ for $`d \ge 1`$ (`one_div_le_criticalBias`);
- $`p_c(\mathbb Z) = 1`$ (`criticalBias_one`);
- $`p_c(\mathbb Z^d) \le \tfrac{39}{40}`$ for $`d \ge 2`$ (`criticalBias_le`, §12.9).

*Proof.* The first sentence is the definition of $`p_c`$ and the monotonicity of $`\theta`$
(`percProb_mono`). If $`(2d - 1) p < 1`$, then
$`\theta(p) \le \pi_p(n + 1) \le 2dp ((2d - 1)p)^n \to 0`$ (`percProb_eq_zero_of_mul_lt_one`). This is
the lower bound, and for $`d = 1`$ it says $`p_c = 1`$. $`\square`$

*Literature.* That $`0 < p_c < 1`$ for $`d \ge 2`$ is `Gri99`, Theorem 1.10. It goes back to S. R.
Broadbent and J. M. Hammersley, *Percolation processes. I. Crystals and mazes*, and J. M.
Hammersley, *Percolation processes. II. The connective constant*, Proc. Cambridge Philos. Soc. 53
(1957), 629–641 and 642–645; for $`p_c < 1`$ see J. M. Hammersley, *Bornes supérieures de la
probabilité critique dans un processus de filtration*, in: Le calcul des probabilités et ses
applications, CNRS, Paris, 1959, 17–37. The two bounds are simple, not sharp. In particular the
theorem of Harris and Kesten, $`p_c(\mathbb Z^2) = \tfrac12`$, is not in the library.

### 12.4 Sharpness of the phase transition

Modules `Exploration`, `SimonLieb`, `Differential`, `MeanField`, and `Cayley` in `Sharpness`, and
`Sharpness`, `Boxes`, `ArmLower`, and `Derivative` in `Lattice/Subcritical`.

For a finite set $`S \ni 0`$ of sites let

```math
\varphi_p(S) = p \sum_{x \in S} \#\{\text{bonds from } x \text{ to sites outside } S\}\; P_p(0 \leftrightarrow x \text{ inside } S)
```

(`exitMean`). This is the mean number of the open bonds through which the cluster of $`0`$ inside $`S`$
leaves $`S`$.

**Theorem.**

1. *Exponential decay (`exists_armProb_le_exp`).* For every $`p < p_c`$ there is $`c > 0`$ such that
   $`\pi_p(n) \le e^{-cn}`$ for all $`n \ge 0`$.
2. *Mean-field lower bound (`div_le_percProb`).* If $`p_c < 1`$, then for $`p \ge p_c`$

   $$\theta(p) \ge \frac{p - p_c}{p\thinspace (1 - p_c)}.$$

3. *A criterion in finite volume (`lt_criticalBias_iff_exists_exitMean_lt_one`).* For $`d \ge 1`$,
   $`p < p_c`$ holds exactly when $`\varphi_p(S) < 1`$ for some finite set $`S \ni 0`$.

The proof has four steps. The first holds for all bond networks with countably many bonds, the
second for all finite networks of hyperedges, and the third for Cayley networks.

**Step 1: the Simon–Lieb inequality (`Network.IsBond.measureReal_hitEvent_le_sum`).** Let $`S`$ be a
finite set of vertices of a bond network, $`o \in S`$, and let $`T`$ be a set of vertices outside $`S`$.
Then

```math
P(o \leftrightarrow T) \le \sum_{x \in S} P(o \leftrightarrow x \text{ inside } S)\; P(D_x),
```

where $`D_x`$ is the event that $`x`$ has an open bond to some $`z \notin S`$ and that $`z`$ is joined to
$`T`$ without the bonds at $`x`$ (`Network.stepEvent`). In particular
$`P(D_x) \le P(x \leftrightarrow T)`$, and a step through a given bond $`e`$ from $`x`$ to $`z`$ contributes
at most $`p_e\, P(z \leftrightarrow T)`$ (`Network.measureReal_stepEvent_le`,
`Network.measureReal_step_le_mul`).

*Proof.* Let $`A`$ be the cluster of $`o`$ inside $`S`$ (`Network.clusterIn`). On
$`\{o \leftrightarrow T\}`$ take an open path from $`o`$ to $`T`$ and its last vertex $`x`$ in $`A`$. The next
bond of the path leads to a vertex $`z \notin S`$: if $`z`$ were in $`S`$, the bond would lie inside $`S`$,
and $`z`$ would belong to $`A`$. The rest of the path does not use the bonds that meet $`A`$
(`Network.IsBond.exists_exit`). Whether the cluster inside $`S`$ is a given set $`A`$ is decided by the
bonds inside $`S`$ that meet $`A`$ (`Network.dependsOn_clusterIn_eq`), and the exit through $`x`$ with the
rest of the path reads only other bonds. So the two events are independent for fixed $`A`$. Deleting
only the bonds at $`x`$ instead of those that meet $`A`$ enlarges the second event, and the sum over
$`A \ni x`$ gives the claim. $`\square`$

**Step 2: the differential inequality (`Network.mul_one_sub_le_sum_influence_hitEvent`).** Let a
network have finitely many hyperedges, let $`\Lambda \ni o`$ be a finite set of vertices, and let
$`\mathcal A`$ be the event that $`o`$ is joined to a vertex outside $`\Lambda`$. Suppose that for every
$`S`$ with $`o \in S \subseteq \Lambda`$ the mean number of the hyperedges $`e \not\subseteq S`$ that have
a member $`x \in S`$ with $`o \leftrightarrow x`$ inside $`S`$ is at least $`c`$. The influence $`I_e`$ of $`e`$
is the difference of the probabilities of $`\mathcal A`$ with $`e`$ open and with $`e`$ closed. Then

```math
\sum_e (1 - p_e)\, I_e \ge c\, \bigl(1 - P(\mathcal A)\bigr).
```

*Proof.* Let $`\mathcal S`$ be the random set of the vertices of $`\Lambda`$ that are *not* joined to
the outside of $`\Lambda`$. The event $`\{\mathcal S = S\}`$ is decided by the hyperedges that are not
contained in $`S`$. Let $`\mathcal S = S \ni o`$. If a hyperedge $`e \not\subseteq S`$ has a member
$`x \in S`$ with $`o \leftrightarrow x`$ inside $`S`$, then $`\mathcal A`$ fails, and it occurs once $`e`$ is
opened. The probability that $`\mathcal A`$ fails and occurs once $`e`$ is opened is $`(1 - p_e) I_e`$
(`BernoulliCube.one_sub_mul_influence_indicator`). Connections inside $`S`$ read only the hyperedges
contained in $`S`$, so they are independent of $`\{\mathcal S = S\}`$. Summing over $`S`$ gives at least
$`c \sum_{S \ni o} P(\mathcal S = S) = c\, (1 - P(\mathcal A))`$. $`\square`$

Now let all hyperedges have the same bias $`t`$, let $`f(t) = P_t(\mathcal A)`$, and suppose that at the
bias $`p`$ and for every $`S`$ the mean number of the *open* hyperedges with the property above is at
least $`1`$. The probabilities of the property increase with the bias, so for $`t \ge p`$ one may take
$`c = 1/t`$. By Russo's formula $`f' = \sum_e I_e`$, and hence $`1 - f(t) \le t (1 - t) f'(t)`$. So
$`(1 - f(t))\, t / (1 - t)`$ does not increase on $`[p, 1)`$, and

```math
f(q) \ge \frac{q - p}{q\, (1 - p)} \qquad (p \le q \le 1,\ p < 1)
```

(`Network.div_le_bernProb_hitEvent`). The bound passes to infinite networks in which finitely many
hyperedges meet $`\Lambda`$ (`Network.div_le_measureReal_hitEvent_compl`).

**Step 3: two phases on a Cayley network.** Consider the Cayley network of finitely many steps in a
countable group, with one bias $`p`$. The number $`\varphi_p(S)`$ is defined as above
(`Network.exitMean`); it is continuous and nondecreasing in $`p`$ (`Network.continuous_exitMean`,
`Network.exitMean_mono`).

- Let $`\varphi = \varphi_p(S) < 1`$ for a finite set $`S \ni 0`$, and let $`T`$ be a set that does not
  meet $`S`$. If every point outside $`S`$ that is one step away from $`S`$ is joined to $`T`$ with
  probability at most $`C`$, then $`P_p(0 \leftrightarrow T) \le \varphi\, C`$ by Step 1
  (`Network.measureReal_hitEvent_le_exitMean_mul`). The same inequality for single points
  $`y \notin S`$, summed over a finite set $`W`$ of points and iterated $`n`$ times, gives

  $$\sum_{y \in W} P_p(0 \leftrightarrow y) \le \lvert S \rvert\thinspace (1 + \varphi + \dots + \varphi^{n - 1}) + \varphi^n \lvert W \rvert .$$

  So the mean cluster size is at most $`\lvert S \rvert / (1 - \varphi)`$, and there is almost surely
  no infinite cluster (`Network.sum_connProb_le`, `Network.tsum_connProb_le`,
  `Network.measureReal_infinite_eq_zero`).
- If $`p < 1`$ and $`\varphi_p(S) \ge 1`$ for every finite set $`S \ni 0`$, then for every $`q \ge p`$ the
  cluster of $`0`$ is infinite with probability at least $`\tfrac{q - p}{q (1 - p)}`$, by Step 2 for
  larger and larger sets $`\Lambda`$ (`Network.div_le_measureReal_infinite`).

**Step 4: the lattice.** If $`\varphi_p(S) \ge 1`$ for all $`S`$, then $`\theta(q) > 0`$ for all $`q > p`$,
so $`p \ge p_c`$. This is one half of the criterion (`exists_exitMean_lt_one`). For the other half let
$`p \ge p_c`$. If $`p_c < 1`$, then $`\varphi_{p_c}(S) \ge 1`$: otherwise $`\varphi_q(S) < 1`$ for some
$`q > p_c`$ by continuity, and $`\theta(q) = 0`$. Then also $`\varphi_p(S) \ge 1`$. If $`p_c = 1`$, then
$`p = 1`$ and $`\theta(1) = 1`$ (`percProb_one`), so again $`\varphi_p(S) \ge 1`$ (`one_le_exitMean`). The
mean-field bound is Step 3 at $`p_c`$. For the exponential decay let $`\varphi_p(S) < 1`$ and
$`S \subseteq \Lambda_L`$. The first part of Step 3, applied $`\lfloor n / (L + 1) \rfloor`$ times,
gives

```math
\pi_p(n) \le \varphi_p(S)^{\lfloor n / (L + 1) \rfloor}, \qquad \tau_p(0, x) \le \varphi_p(S)^{\lfloor \lVert x \rVert / (L + 1) \rfloor}
```

(`armProb_le_exitMean_pow`, `twoPoint_le_exitMean_pow`). An explicit rate in part 1 is
$`c = -\ln r / (2 (L + 1))`$ for any $`r \in (0, 1)`$ with $`r \ge \varphi_p(S)`$ and
$`r \ge 1 - (1 - p)^{2d}`$ (`armProb_le_exp`). $`\square`$

**Further consequences.**

- *Boxes (`tendsto_exitMean_box`, `lt_criticalBias_iff_exists_exitMean_box_lt_one`,
  `lt_criticalBias_iff_exists_mul_armProb_lt_one`).* For $`p < p_c`$ even
  $`\varphi_p(\Lambda_n) \to 0`$. So $`p < p_c`$ holds exactly when $`\varphi_p(\Lambda_n) < 1`$ for some
  $`n`$, and exactly when $`2d (2n + 1)^d\, \pi_p(n) < 1`$ for some $`n`$. The last condition is a
  certificate that can be checked by a finite computation for rational $`p`$ (§12.15).
- *The derivative of the one-arm probability (`mul_one_sub_armProb_le_deriv`; for general networks
  `Network.exists_hasDerivAt_measureReal_hitEvent_compl`).* If $`m \le \varphi_p(S)`$ for all $`S`$ with
  $`0 \in S \subseteq \Lambda_{n - 1}`$, then
  $`p (1 - p)\, \pi_p'(n) \ge m\, (1 - \pi_p(n))`$ for $`0 < p < 1`$ and $`n \ge 1`$, the derivative being
  taken in $`p`$.
- *A lower bound for arms from $`p_c`$ on (`le_armProb_of_criticalBias_le`).* For $`p \ge p_c`$ and
  $`n \ge 1`$ one has $`\pi_p(n) \ge (2d)^{-1/2} (7n)^{-(d - 1)/2}`$. For the values
  $`\tau_p(0, x)`$ add up to at least $`1`$ over $`\partial\Lambda_{2n + 1}`$ (§12.5,
  `one_le_sphereMean`), and a connection over a distance greater than $`2n`$ contains an arm of length
  $`n`$ at each of its ends, in disjoint sets of bonds, so $`\tau_p(0, x) \le \pi_p(n)^2`$ there
  (`twoPoint_le_armProb_sq`).

*Literature.* The exponential decay is due to M. V. Menshikov, *Coincidence of critical points in
percolation problems*, Soviet Math. Dokl. 33 (1986), 856–859, and to M. Aizenman and D. J. Barsky,
*Sharpness of the phase transition in percolation models*, Comm. Math. Phys. 108 (1987), 489–526.
The proof above, with the number $`\varphi_p(S)`$ and the constant in the mean-field bound, is that of
H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation on* $`\mathbb Z^d`$, Enseign. Math. 62 (2016), 199–206. The inequality of Step 1 is named
after the inequalities of B. Simon and of E. H. Lieb for the Ising model, Comm. Math. Phys. 77
(1980), 111–126 and 127–135. The library follows the paper of Duminil-Copin and Tassion closely.
That paper treats $`\mathbb Z^d`$, $`d \ge 2`$; here Steps 1–3 are stated for the larger classes of
networks named above, and Step 3 also bounds the mean cluster size.

### 12.5 The rate of decay, the correlation length, and the mean cluster size

Modules `Lattice/DecayRate`, `Lattice/SupportingTilt`, `Lattice/ExponentialSum`,
`Tools/Analysis/ExpSum`, and, in `Lattice/Subcritical`, `CorrelationLength`, `SharpnessClusterSize`,
and `DecayNorm`.

**The rate of decay.** By Harris' inequality $`-\ln \tau_p(0, x)`$ is subadditive in $`x`$. For $`p > 0`$
let

```math
\xi_p(x) = \inf_{n \ge 1} \frac{-\ln \tau_p(0, nx)}{n} = \lim_{n \to \infty} \frac{-\ln \tau_p(0, nx)}{n}
```

(`decayRate`, `tendsto_decayRate`); the limit exists by Fekete's lemma. The infimum gives a bound
without a constant (`twoPoint_le_exp_neg_decayRate`):

```math
\tau_p(0, x) \le e^{-\xi_p(x)}.
```

- $`\xi_p(x + y) \le \xi_p(x) + \xi_p(y)`$, and $`\xi_p(mx) = \lvert m \rvert\, \xi_p(x)`$ for
  $`m \in \mathbb Z`$ (`decayRate_add_le`, `decayRate_zsmul`).
- $`\xi_p`$ is invariant under signed permutations (`decayRate_signedPerm`), so it has the same value
  $`\lambda = \lambda(p)`$ on all coordinate axes (`decayRate_step`).
- $`\lambda \lVert x \rVert \le \xi_p(x) \le \lambda \lVert x \rVert_1`$
  (`invCorrLength_mul_supNorm_le`, `decayRate_le_invCorrLength_mul_oneNorm`). For the lower bound
  add to $`x`$ its reflection $`x'`$ in all coordinates but a maximal one $`x_j`$: then
  $`x + x' = 2 x_j e_j`$, and $`2 \lVert x \rVert \lambda \le \xi_p(x) + \xi_p(x') = 2 \xi_p(x)`$.
- $`-\ln(2dp) \le \lambda \le -\ln p`$ (`neg_log_le_invCorrLength`, `invCorrLength_le_neg_log`), and
  $`\xi_p`$ does not increase with $`p`$ (`decayRate_anti`).

In Lean $`\ln 0 = 0`$, so all rates are $`0`$ at $`p = 0`$. This is why some theorems below assume
$`p > 0`$.

**Sums over spheres.** Let
$`g_n = g_n(p) = \sum_{x \in \partial\Lambda_n} P_p(0 \leftrightarrow x \text{ inside } \Lambda_n)`$
(`sphereMean`), the mean number of the sites of $`\partial\Lambda_n`$ that are joined to $`0`$ inside
$`\Lambda_n`$. Only the sites of $`\partial\Lambda_n`$ have bonds that leave $`\Lambda_n`$, so the
Simon–Lieb inequality for $`S = \Lambda_n`$ gives

```math
\pi_p(m + n) \le g_n\, \pi_p(m)
```

(`armProb_add_le`).

**Theorem (`exp_neg_le_sphereMean`, `sphereMean_le`).** For $`d \ge 1`$, $`p > 0`$, and all $`n`$

```math
e^{-\lambda n} \le g_n(p) \le \lvert \partial\Lambda_n \rvert\, e^{-\lambda n}.
```

*Proof.* By Harris' inequality and the bound above,
$`\tau_p(0, m e_1)^n \le \tau_p(0, mn e_1) \le \pi_p(mn) \le g_n^m`$. So
$`-\ln \tau_p(0, m e_1) / m \ge -\ln g_n / n`$ for all $`m \ge 1`$, and hence
$`\lambda \ge -\ln g_n / n`$. The upper bound is $`\tau_p(0, x) \le e^{-\lambda \lVert x \rVert}`$
(`twoPoint_le_exp_neg_mul_supNorm`). $`\square`$

**Theorem (`invCorrLength_pos_iff`).** For $`d \ge 1`$, $`\lambda(p) > 0`$ holds exactly when
$`0 < p < p_c`$.

*Proof.* If $`\varphi_p(S) < 1`$ for a finite set $`S \ni 0`$ in $`\Lambda_L`$, then
$`\lambda \ge -\ln \varphi_p(S) / (L + 1)`$ by §12.4 (`neg_log_exitMean_div_le_invCorrLength`). For
$`p \ge p_c`$ all sets $`\Lambda_n`$ have
$`1 \le \varphi_p(\Lambda_n) \le 2dp\, g_n \le 2d\, \lvert \partial\Lambda_n \rvert\, e^{-\lambda n}`$
(`exitMean_box_le`), and this forces $`\lambda = 0`$ (`invCorrLength_eq_zero`). $`\square`$

**Theorem (`mul_exp_neg_div_le_twoPoint`).** For $`p > 0`$ and all $`x \in \mathbb Z^d`$

```math
\frac{p^d\, e^{-\lambda \lVert x \rVert_1}}{(1 + \lVert x \rVert)^{2 d^2}} \le \tau_p(0, x) \le e^{-\lambda \lVert x \rVert}.
```

*Proof of the lower bound.* Some $`y \in \partial\Lambda_n`$ has
$`\tau_p(0, y) \ge g_n / \lvert \partial\Lambda_n \rvert \ge e^{-\lambda n} / (2n + 1)^d`$. The sum of
$`y`$ and its reflection in all coordinates but a maximal one lies on an axis, so
$`\tau_p(0, 2n e_i) \ge \tau_p(0, y)^2`$ (`twoPoint_sq_le`). One more bond covers the odd multiples of
$`e_i`$, and $`\tau_p(0, k e_i) \ge p\, e^{-\lambda k} / (1 + k)^{2d}`$ for all $`k \ge 0`$
(`mul_exp_neg_div_le_twoPoint_nsmul_step`). The product over the $`d`$ coordinates of $`x`$ gives the
claim. $`\square`$

In particular, within the correlation length the two-point function decays at most polynomially: if
$`\lambda \lVert x \rVert \le 1`$, then $`\tau_p(0, x) \ge 3^{-d} p^d (1 + \lVert x \rVert)^{-2 d^2}`$
(`div_le_twoPoint_of_mul_le_one`). At $`p = p_c`$ this holds for all $`x`$, since $`\lambda(p_c) = 0`$.
The lower bound of §12.6 has the exact rate $`\xi_p(x)`$ in place of $`\lambda \lVert x \rVert_1`$, for
$`p < p_c`$.

**Theorem (the mean cluster size; `meanClusterSize_lt_top_iff`, `meanClusterSize_le`).** Let
$`\chi(p) = E_p \lvert C(0) \rvert = \sum_x \tau_p(0, x) \in [1, \infty]`$
(`meanClusterSize_eq_tsum`). For $`d \ge 1`$, $`\chi(p) < \infty`$ holds exactly when $`p < p_c`$, and for
$`0 < p < p_c`$

```math
\chi(p) \le \Bigl(1 + \frac{2d}{\lambda}\Bigr)^d.
```

*Proof.* For $`p < p_c`$ the sum is finite by Step 3 of §12.4. For $`p \ge p_c`$ every sphere
contributes at least $`g_n \ge 1`$, since $`\lambda = 0`$ (`one_le_sphereMean`). For the bound use
$`\lambda \lVert x \rVert \ge \tfrac{\lambda}{d} \sum_i \lvert x_i \rvert`$ and
$`\sum_{k \in \mathbb Z} e^{-a \lvert k \rvert} \le 1 + \tfrac2a`$ with $`a = \lambda / d`$
(`Real.tsum_exp_neg_mul_natAbs_le`, `tsum_exp_neg_mul_supNorm_le`). $`\square`$

**The norm of exponential decay.** The rate $`\xi_p`$ is a seminorm on $`\mathbb Z^d`$, so by §1.13 it
extends to a unique seminorm $`N_p`$ on $`\mathbb R^d`$ (`decayNorm`, `decayNorm_intCast`). It is
invariant under signed permutations (`decayNorm_signedPerm`), and
$`\lambda \lVert y \rVert \le N_p(y) \le \lambda \sum_i \lvert y_i \rvert`$
(`invCorrLength_mul_norm_le_decayNorm`, `decayNorm_le_mul_sum_abs`). So it is a norm for
$`0 < p < p_c`$ (`decayNorm_pos`).

A *supporting tilt* at a site $`x`$ is a vector $`t \in \mathbb R^d`$ with $`t \cdot y \le \xi_p(y)`$ for
all sites $`y`$ and $`t \cdot x = \xi_p(x)`$ (`IsSupportingTilt`). By the Hahn–Banach theorem every site
has one (`exists_isSupportingTilt`). If $`x \ne 0`$, then
$`\lambda / d \le \lVert t \rVert \le \lambda`$ for the maximum norm
(`IsSupportingTilt.invCorrLength_le_mul_norm`, `IsSupportingTilt.norm_le`). The tilted two-point
function $`e^{t \cdot y}\, \tau_p(0, y)`$ is at most $`1`$
(`IsSupportingTilt.exp_sum_mul_twoPoint_le_one`).

*Literature.* The correlation length and bounds of this kind belong to the classical theory of the
subcritical phase; see `Gri99`. The proofs here use only §12.2–§12.4 and, for the norm, §1.13. The
paper of Duminil-Copin and Tassion cited in §12.4 also derives $`\chi(p) = \infty`$ from
$`\varphi_p(\Lambda_n) \ge 1`$ (Remark 3 of the version arXiv:1502.03051).

### 12.6 The exact rate up to a power of the distance

Modules `Lattice/Subcritical/Scale`, `Lattice/Subcritical/HalvingPath`, and
`Lattice/Subcritical/Halving`.

Let $`B = B(p) = 2 + \tfrac1p + \tfrac1{\lambda(p)}`$ (`subcriticalScale`). For $`0 < p < p_c`$ this
number measures the distance of $`p`$ from both ends of the subcritical phase: $`p`$, $`\lambda`$, and
$`1 - p`$ are at least $`1/B`$ (`one_div_subcriticalScale_le`,
`one_div_subcriticalScale_le_invCorrLength`, `one_div_subcriticalScale_le_one_sub`).

**Theorem (`decayRate_le_neg_log`, `neg_log_twoPoint_sub_decayRate_le`).** Let $`d \ge 1`$ and
$`0 < p < p_c`$. Then for all $`x \in \mathbb Z^d`$

```math
0 \le -\ln \tau_p(0, x) - \xi_p(x) \le 12 d^3 \ln\bigl(B\, (1 + \lVert x \rVert)\bigr).
```

Equivalently
$`e^{-\xi_p(x)} \bigl(B (1 + \lVert x \rVert)\bigr)^{-12 d^3} \le \tau_p(0, x) \le e^{-\xi_p(x)}`$
(`exp_neg_decayRate_div_le_twoPoint`). The bias enters the correction only through $`B`$, so the
estimate is uniform on compact subsets of $`(0, p_c)`$ and shows how it degenerates at the ends. In
Lean the hypothesis is $`\lambda(p) > 0`$, which is the same by §12.5.

*Proof.*

1. *Halving a path (`exists_halving_of_conn`).* Let $`0 \leftrightarrow 2x`$. Take an open path from
   $`0`$ to $`2x`$ that does not repeat a bond. By the theorem on equal division (§1.12,
   `exists_halving_lattice_path`) it can be cut at $`d`$ of its sites into $`d + 1`$ consecutive pieces
   such that the pieces with even numbers have the total increment $`x`$ up to an error of $`\ell^1`$
   norm at most $`d/2`$, and the pieces with odd numbers as well. The pieces are disjoint connections
   (`Network.mem_boxAll_conn_of_path`).
2. *The halving inequality (`pow_mul_twoPoint_two_nsmul_le`).* Fix the cut sites. By the van den
   Berg–Kesten inequality the pieces occur disjointly with at most the product of their
   probabilities. By Harris' inequality the product over the even pieces is at most $`\tau_p(0, y)`$,
   where $`y`$ is their total increment (`prod_twoPoint_le`), and
   $`p^{\lVert y - x \rVert_1}\, \tau_p(0, y) \le \tau_p(0, x)`$ (`pow_oneNorm_sub_mul_twoPoint_le`).
   The same holds for the odd pieces, and the two errors together cost at most a factor $`p^{-d}`$. If
   all cut sites lie in $`\Lambda_n`$, there are at most $`(2n + 1)^{d^2}`$ choices for them; otherwise
   $`0 \leftrightarrow \partial\Lambda_n`$. Hence for all $`p \in [0, 1]`$, all $`n`$, and all $`x`$

   $$p^d\thinspace \tau_p(0, 2x) \le \pi_p(n) + (2n + 1)^{d^2}\thinspace \tau_p(0, x)^2 .$$

3. *The choice of $`n`$.* Since $`\pi_p(n) \le (2n + 1)^d e^{-\lambda n}`$ (`armProb_le_mul_exp`) and
   $`\tau_p(0, 2x) \ge p^{2 \lVert x \rVert_1}`$, the radius
   $`n = \lceil 10\, (d B (1 + \lVert x \rVert))^2 \rceil`$ makes $`\pi_p(n)`$ at most half of the left
   side. So $`g(x) = -\ln \tau_p(0, x)`$ satisfies (`two_mul_neg_log_twoPoint_le`)

   $$2 g(x) \le g(2x) + (2d^3 + 3d^2 + 1) \ln 2 + (2d^2 + d) \ln\bigl(B (1 + \lVert x \rVert)\bigr).$$

4. *Iteration.* Subtract from $`g(x)`$ a suitable constant and
   $`(2d^2 + d) \ln(B (1 + \lVert x \rVert))`$. The new function $`\phi`$ satisfies
   $`2 \phi(x) \le \phi(2x)`$ for all $`x`$. So
   $`\phi(x) \le 2^{-j} \phi(2^j x) \le 2^{-j} g(2^j x) \to \xi_p(x)`$ as $`j \to \infty`$, and
   collecting the terms gives the constant $`12 d^3`$. $`\square`$

For fixed $`0<p<p_c`$ and $`d\ge2`$, the correction factor $`\tau_p(0,x)e^{\xi_p(x)}`$ has
order $`\lVert x\rVert^{-(d-1)/2}`$ by §12.14a. The logarithmic bound above is useful also
below the scale of that expansion. See Theorem 9.4 of the catalog.

### 12.7 The mean number of clusters

Modules `ClusterCount/Basic`, `ClusterCount/Convexity`, `ClusterCount/HyperedgeExample`, and
`Tools/Order/ClassSum`, and the module `Rates` of `BernoulliCube` (section 7 of its
`GUIDE.md`).

This section is about finite bond networks with arbitrary biases. Open the bond $`e`$ with probability
$`p_e = 1 - e^{-r_e}`$, $`r_e \ge 0`$, and let $`F(r)`$ be the mean number of open clusters, isolated
vertices included (`Network.numClusters`, `Network.meanClusters`, `BernoulliCube.rateBias`).

The *rates* $`r_e`$ are convenient because the derivative of a mean is again a mean of a function that
does not depend on the rates: $`\partial_{r_e} E[H(\omega)] = E[H(\omega \cup e) - H(\omega)]`$, where
$`\omega \cup e`$ is $`\omega`$ with $`e`$ opened (`BernoulliCube.hasDerivAt_bernExp_rateBias`). So the
formula can be iterated.

- *First derivative (`Network.IsBond.hasDerivAt_meanClusters_update`).* Opening $`e`$ lowers the
  number of clusters by one if its ends are not joined, and does not change it otherwise. So
  $`\partial_{r_e} F = P(\text{the ends of } e \text{ are joined}) - 1`$.
- *Second derivative (`Network.IsBond.iteratedDeriv_two_meanClusters`).* Opening $`f`$ joins the ends
  of $`e`$, which were not joined, exactly when $`e`$ and $`f`$ lie between the same two clusters
  (`Network.IsBond.not_linked_and_linked_update_true_iff`). So for every direction
  $`a \in \mathbb R^E`$

  $$\frac{d^2}{dt^2} F(r + t a) = E \sum_{\lbrace C, C'\rbrace} \Bigl(\sum_{e \text{ between } C \text{ and } C'} a_e\Bigr)^2,$$

  where the outer sum runs over the pairs of different open clusters (`Network.pairForm`).

**Theorem (`Network.IsBond.convexOn_meanClusters`).** The mean number of open clusters of a finite
bond network is a convex function of the rates $`r \in [0, \infty)^E`$.

For hyperedges with three members this is false (`Network.exists_not_convexOn_meanClusters`). Take
three vertices, the three pairs, and the triple. Then $`F`$ is not convex on the segment on which the
rates of the pairs grow from $`0`$ to $`c`$ and the rate of the triple falls from $`c`$ to $`0`$, with
$`c = 2 \ln \tfrac54`$.

**Strong convexity.** The pairs of isolated vertices alone give a lower bound for the second
derivative. If $`a_e a_f \ge 0`$ for parallel bonds $`e, f`$, and $`R_v`$ is the sum of the rates at the
vertex $`v`$, then

```math
\frac{d^2}{dt^2} F(r + t a) \Big|_{t = 0} \ge \sum_{e = \{u, v\},\, u \ne v} a_e^2\, e^{r_e - R_u - R_v}
```

(`Network.sum_sq_mul_exp_le_pairForm`). Indeed the two ends of $`e`$ are both isolated with
probability at least $`e^{r_e - R_u - R_v}`$, and the square of the sum of $`a_f`$ over the bonds $`f`$
parallel to $`e`$ is at least the sum of the squares. Now let $`r_0, r_1 \ge 0`$ be two vectors of
rates such that all sums $`R_v`$ are at most $`R`$ for both, and let $`a = r_1 - r_0`$ not have opposite
signs on parallel bonds. Then (`Network.IsBond.sum_mul_linked_add_le_meanClusters_sub`)

```math
F(r_1) - F(r_0) \ge \sum_e a_e\, \bigl(P_{r_0}(\text{the ends of } e \text{ are joined}) - 1\bigr) + e^{-2R} \sum_e \bigl(e^{r_{1,e}} - e^{r_{0,e}} - a_e e^{r_{0,e}}\bigr).
```

The first sum is the first-order approximation, and every term of the second sum, which runs over
the bonds with two different ends, is nonnegative. The proof compares $`F(r_0 + ta)`$ with
$`e^{-2R} \sum_e e^{r_{0,e} + t a_e}`$: the difference is convex on $`[0, 1]`$, so it lies above its
tangent at $`t = 0`$.

*Source:* Theorem 9.6 of the catalog.

### 12.8 Nearest neighbours maximize the two-point function

Modules `ClusterCount/Cayley`, `ClusterCount/FiniteGroup`, `ClusterCount/Torus`,
`ClusterCount/Amenable`, and `ClusterCount/Lattice`.

**Theorem (`twoPoint_add_le_twoPoint_step`).** For every $`p \in [0, 1]`$, every coordinate step
$`e_i`$, and every $`x \in \mathbb Z^d`$ with $`\lVert x \rVert_1 \ge 2`$

```math
\tau_p(0, e_i) \ge \tau_p(0, x) + p\, (1 - p)^{4d - 1}.
```

In particular $`\tau_p(0, x) < \tau_p(0, e_i)`$ for $`0 < p < 1`$ (`twoPoint_lt_twoPoint_step`). The
theorem holds below, at, and above $`p_c`$. If the bonds in the direction $`j`$ have the bias $`q_j < 1`$,
and $`q_i > 0`$, then for $`x_i \ne 0`$ and $`x \ne \pm e_i`$

```math
P(0 \leftrightarrow e_i) \ge P(0 \leftrightarrow x) + \frac{q_i}{1 - q_i} \prod_{j = 1}^d (1 - q_j)^4
```

(`connProb_add_le_connProb_step`). This compares $`e_i`$ only with sites that have a nonzero
coordinate in the direction $`i`$. The theorem does not say that $`\tau_p(0, \cdot)`$ decreases along
other directions or with a norm of $`x`$. For general vertex-transitive graphs it is false (§12.2).

**Finite groups (`Network.bernProb_conn_cayley_add_le`).** Let $`\Gamma`$ be a finite group with
finitely many steps $`s_j`$, and let the bonds of the step $`s_j`$ have the bias $`q_j \in [0, 1]`$. Let
an automorphism $`\varphi`$ of $`\Gamma`$ fix every step except $`s_i`$, and let
$`y = \varphi(s_i) \ne \pm s_i`$. Then

```math
P(0 \leftrightarrow s_i) \ge P(0 \leftrightarrow y) + \frac{q_i}{1 - q_i} \prod_j (1 - q_j)^4,
```

where for $`q_i = 1`$ the last term is read as $`0`$.

*Proof.* Let $`0 < q_j < 1`$ for all $`j`$. Add $`y`$ to the steps, and move the rate
$`\rho = -\ln(1 - q_i)`$ from the bonds of $`s_i`$ to the bonds of $`y`$ (§12.7). At the start the bonds
of $`y`$ are closed, and at the end those of $`s_i`$. The automorphism carries the network at the start
to the network at the end, so the mean number of clusters $`F`$ has the same value at both. Apply the
last inequality of §12.7; no bond of $`y`$ is parallel to a bond of $`s_i`$, because $`y \ne \pm s_i`$.
Its first sum is at most $`-e^{-2R}`$ times its second sum, where $`R = 2 \sum_j \rho_j`$ with
$`\rho_j = -\ln(1 - q_j)`$, since every vertex lies on at most two bonds of each step. Divided by
$`\lvert \Gamma \rvert`$, the first sum is
$`\rho\, (P(0 \leftrightarrow y) - P(0 \leftrightarrow s_i))`$, and the second is
$`\rho\, (e^\rho - 1)`$. Since $`e^{-2R} = \prod_j (1 - q_j)^4`$ and $`e^\rho - 1 = q_i / (1 - q_i)`$,
this is the claim. The cases $`q_j \in \{0, 1\}`$ follow by continuity. $`\square`$

On the torus $`(\mathbb Z / N)^d`$ this applies to every integer vector $`x`$ with a coordinate $`x_i`$
coprime to $`N`$ and $`x \not\equiv \pm e_i`$ modulo $`N`$ (`Network.bernProb_conn_torus_add_le`).

**Infinite groups (`Network.connProb_cayley_add_le`).** Let $`\Gamma`$ be a countable group with
*almost invariant finite sets*: for every finite $`K \subseteq \Gamma`$ and $`\varepsilon > 0`$ there is
a finite set $`\Lambda \ne \varnothing`$ with $`v + K \subseteq \Lambda`$ for all but at most
$`\varepsilon \lvert \Lambda \rvert`$ points $`v \in \Lambda`$. (This is Følner's condition: $`\Gamma`$ is
amenable.) Let there be finitely many steps, $`q_j < 1`$ for all $`j`$, and $`q_i > 0`$. Then the same
inequality holds, and it suffices that $`\varphi`$ is an injective endomorphism.

*Proof.* Compare the steps $`s_j`$ with the steps $`\varphi(s_j)`$ inside a finite set $`\Lambda`$, and
let $`\Delta F`$ be the increase of the mean number of clusters in $`\Lambda`$ when $`s_i`$ is replaced by
$`y`$. The two networks need not be isomorphic now, but strong convexity gives as before
(`Network.log_mul_meanSeparated_sub_add_le`), up to an error that is as small as desired if
$`\Lambda`$ is sufficiently invariant,

```math
\rho \Bigl(P(0 \leftrightarrow y) - P(0 \leftrightarrow s_i) + \frac{q_i}{1 - q_i} \prod_j (1 - q_j)^4\Bigr) \le \frac{\Delta F}{\lvert \Lambda \rvert}.
```

It remains to show that the right side is small. The number of clusters in $`\Lambda`$ is
$`\sum_{v \in \Lambda} 1 / \lvert C_\Lambda(v) \rvert`$, where $`C_\Lambda(v)`$ is the cluster of $`v`$
inside $`\Lambda`$ (`Network.meanClusters_eq_sum_meanInvCard`). The mean of
$`1 / \lvert C_\Lambda(v) \rvert`$ does not increase when $`\Lambda`$ grows
(`Network.meanInvCard_le_of_hom`). Let $`\kappa`$ be the infimum over all finite sets $`K \ni 0`$ of the
mean of $`1 / \lvert C_K(0) \rvert`$. For the steps $`s_j`$ every term is at least $`\kappa`$. For the
steps $`\varphi(s_j)`$ all but $`\varepsilon \lvert \Lambda \rvert`$ terms are at most the mean of
$`1 / \lvert C_K(0) \rvert`$ for the steps $`s_j`$, where $`K`$ is a fixed finite set for which this mean
is close to $`\kappa`$. So $`\Delta F`$ is at most of the order $`\varepsilon \lvert \Lambda \rvert`$, and
$`\varepsilon \to 0`$ gives the claim. $`\square`$

On $`\mathbb Z^d`$ the boxes $`\Lambda_n`$ are almost invariant (`exists_box_almost_invariant`), and for
$`x_i \ne 0`$ the map $`v \mapsto v + v_i\, (x - e_i)`$ is injective, carries $`e_i`$ to $`x`$, and fixes
the other steps (`exists_injective_step`).

*Source:* Theorem 9.7 of the catalog. The usual limit of the mean number of clusters per vertex,
$`E[1 / \lvert C(0) \rvert]`$ on the infinite graph, is not needed.

### 12.9 Percolation at high density: the Peierls argument

Modules `Cycles`, `Square`, `Plane`, and `Main` in `Lattice/Peierls`, and
`Tools/Probability/ChainUnionBound` and `Tools/Combinatorics/MinimalCutset` (§1.11).

**Theorem (`half_le_twoPoint`, `half_le_percProb`, `criticalBias_le`).** Let $`d \ge 2`$ and
$`p \ge \tfrac{39}{40}`$. Then $`\tau_p(x, y) \ge \tfrac12`$ for all sites $`x, y`$, and
$`\theta(p) \ge \tfrac12`$. Hence $`p_c(\mathbb Z^d) \le \tfrac{39}{40}`$.

The bound does not depend on $`d`$ and could be improved with more work. For *site* percolation, where
every site is open independently with probability at least $`\tfrac{19}{20}`$, any two sites are
joined by an open path with probability at least $`\tfrac12`$
(`half_le_measureReal_exists_open_walk`). Both follow from one estimate that needs no independence.

**Theorem (`one_sub_le_measureReal_exists_walk`).** Let $`d \ge 2`$ and $`0 \le \delta < \tfrac18`$. Let
some sites of $`\mathbb Z^d`$ be *bad*, at random, such that for every finite set $`T`$ of sites all
sites of $`T`$ are bad with probability at most $`\delta^{\lvert T \rvert}`$. Then for any two sites
$`x, y`$, with probability at least

```math
1 - \frac{3\delta}{(1 - 8\delta)^2},
```

some path of neighbours from $`x`$ to $`y`$ avoids the bad sites. The path can be found in the box
around $`x`$ of radius $`\lVert y - x \rVert_1`$.

*Proof.*

1. *The square (`one_sub_le_measureReal_exists_walk_square`).* Consider first the square $`[0, a]^2`$
   and the sites $`(0, 0)`$ and $`(a, b)`$ with $`0 \le b \le a`$. The boundary of the square consists of
   two arcs between them. The unit cells generate the cycles of the square modulo $`2`$. So if the bad
   sites separate the two points, they contain a chain from the lower to the upper arc in which
   consecutive sites lie on a common cell, by §1.11 (`exists_surround_chain`). Every step of the
   chain goes to one of the at most $`8`$ surrounding sites. A chain with $`j`$ steps starts within
   distance $`j`$ of $`(0, 0)`$, of $`(a, 0)`$, or of $`(a, b)`$, so there are at most $`3 (j + 1)`$ possible
   starts (`mem_starts`). It may be taken without repetitions, and then it has $`j + 1`$ different bad
   sites. So the bad sites separate the two points with probability at most

   $$\sum_{j \ge 0} 3 (j + 1)\thinspace 8^j\thinspace \delta^{j + 1} = \frac{3\delta}{(1 - 8\delta)^2}.$$

2. *A square through two sites of $`\mathbb Z^d`$ (`exists_square_through`).* Let $`k`$ be a direction
   in which $`\lvert y_k - x_k \rvert`$ is smallest. Take a shortest path from $`x`$ to the projection
   of $`y`$ along $`e_k`$; it does not move the coordinate $`k`$. This path and the direction $`e_k`$ span
   an injective image of a square $`[0, a]^2`$ in $`\mathbb Z^d`$, in which $`x`$ is the image of $`(0, 0)`$
   and $`y`$ that of $`(a, b)`$ with $`b = \lvert y_k - x_k \rvert \le a`$. Neighbours are mapped to
   neighbours. $`\square`$

For bonds that are closed with probability at most $`q`$, independently, call a site of the square bad
if one of its at most two bonds in the positive directions of the square is closed. Different sites
have different bonds, so $`\delta = 2q`$, and $`P(x \leftrightarrow y) \ge 1 - 6q / (1 - 16q)^2`$ if
$`16q < 1`$ (`one_sub_le_connProb`). For $`q = \tfrac1{40}`$ this is $`1 - \tfrac{5}{12}`$, which is more
than $`\tfrac12`$. Then $`\pi_p(n) \ge \tau_p(0, n e_1) \ge \tfrac12`$ for all $`n`$, and
$`\theta(p) \ge \tfrac12`$ by §12.3.

**Minimal cutsets** of $`\mathbb Z^d`$ (not needed for the bound above). The unit squares generate the
cycles of $`\mathbb Z^d`$ modulo
$`2`$ (`cyclesSpannedBy_unitSquare`). By the theorem of Timár (§1.11), a minimal set of bonds, or of
sites, that separates two sites of $`\mathbb Z^d`$ is connected by steps inside unit squares
(`reflTransGen_of_minimal_edges`, `reflTransGen_of_minimal_vertices`). The generation follows from a
statement on closed functions (`exists_potential`): let $`h_i(z)`$ be elements of an abelian group $`A`$
with $`h_i(z) + h_j(z + e_i) = h_j(z) + h_i(z + e_j)`$ for $`i \ne j`$; then
$`h_i(z) = g(z + e_i) - g(z)`$ for a function $`g : \mathbb Z^d \to A`$. The permutations
$`(z, a) \mapsto (z + e_i, a + h_i(z))`$ of $`\mathbb Z^d \times A`$ commute, so they define an action
of $`\mathbb Z^d`$, and the orbit of $`(0, 0)`$ is the graph of $`g`$.

*Literature.* That $`p_c < 1`$ for $`d \ge 2`$ is classical (§12.3), and so is the method, which goes
back to R. Peierls. The usual proof counts contours in the dual of a coordinate plane. The proof
here uses no planar duality, and the square through $`x`$ and $`y`$ makes the bound for $`\tau_p(x, y)`$
uniform in the two sites with constants that do not depend on $`d`$.

### 12.10 The detour inequality and short steps

Modules `Network/Detour`, `Lattice/Detour`, `Lattice/ShortSteps`, and
`Lattice/ShortStepsSubcritical`; and for the ruler `Lattice/WalkCount`, `Lattice/LadderPath`,
`Lattice/Ruler`, `Lattice/LeaveRay`, and `Network/LastVisit`, with
`Tools/Probability/Bonferroni`.

**Theorem (`one_add_mul_twoPoint_mul_twoPoint_le`).** Let $`d \ge 2`$, $`p \in [0, 1]`$, and let $`z`$ be
a site different from the sites $`x`$ and $`y`$. Then

```math
\Bigl(1 + \frac{p^2 (1 - p)^{2d}}{4 d^2}\Bigr)\, \tau_p(x, z)\, \tau_p(z, y) \le \tau_p(x, y).
```

Harris' inequality is this statement without the second term in the bracket. The surplus comes from
the configurations in which $`x`$ and $`y`$ are joined although $`z`$ is isolated.

*Proof.* Let $`D = \{x \leftrightarrow z,\, z \leftrightarrow y\}`$, and for sites $`u, v \ne z`$ let
$`C(u, v)`$ be the event that $`u`$ and $`v`$ are joined without the bonds at $`z`$.

- *Detours (`pow_four_le_connProbIn_compl`).* Any two neighbours $`u, v`$ of $`z`$ satisfy
  $`P(C(u, v)) \ge p^4`$: use the other two sides of one unit square at $`z`$, or of two such squares if
  $`u`$ and $`v`$ are opposite. Two different bonds at $`z`$ are both open with probability $`p^2`$. So for
  all bonds $`e = \{z, u\}`$ and $`f = \{z, v\}`$, equal or not,
  $`p^2\, P(e, f \text{ open}) \le P(C(u, v))`$.
- *$`D`$ is not much more probable than $`C(x, y)`$ (`Network.mul_measureReal_conn_le_sq_mul`).* On $`D`$
  there are open bonds $`e = \{z, u\}`$ and $`f = \{z, v\}`$ such that $`C(x, u)`$ and $`C(v, y)`$ occur.
  The states of $`e`$ and $`f`$ are independent of these two events. So by Harris' inequality

  $$p^2\thinspace P\bigl(e, f \text{ open},\thinspace C(x, u),\thinspace C(v, y)\bigr) \le P\bigl(C(u, v)\bigr)\thinspace P\bigl(C(x, u) \cap C(v, y)\bigr) \le P\bigl(C(x, y)\bigr),$$

  and the sum over the $`(2d)^2`$ pairs $`(e, f)`$ gives $`p^2\, P(D) \le 4 d^2\, P(C(x, y))`$.
- *Two disjoint events (`Network.measureReal_conn_add_prod_mul_le`).* The event $`D`$ and the event
  that $`z`$ is isolated and $`C(x, y)`$ occurs are disjoint, and both imply $`x \leftrightarrow y`$. So
  $`P(D) + (1 - p)^{2d}\, P(C(x, y)) \le \tau_p(x, y)`$.

Finally $`P(D) \ge \tau_p(x, z)\, \tau_p(z, y)`$ by Harris' inequality. $`\square`$

The same argument gives a strict form of Harris' inequality at a vertex $`z`$ of any network with
countably many hyperedges, if $`z`$ lies in finitely many hyperedges and there are detours around it
(`Network.add_mul_connProb_mul_connProb_le`). On an axis every intermediate site costs the factor in
the bracket: $`\tau_p(0, (n + 1) e_i)`$ is at least its $`n`$-th power times
$`\tau_p(0, e_i)^{n + 1}`$ (`pow_mul_twoPoint_step_pow_le`).

**Short steps.** At a small bias the values of $`\tau_p`$ show which sites are neighbours: a neighbour
$`x`$ of $`0`$ has $`\tau_p(0, x) \ge p`$, and every other site $`x \ne 0`$ has $`\tau_p(0, x) \le (2dp)^2`$
(`twoPoint_le_sq`). The following test needs only values of $`\tau_p`$, and not $`p`$ itself. For three
sites $`a, b, c`$ let

```math
R(a, b, c) = \frac{\bigl(\tau_p(a, c) - \tau_p(a, b)\, \tau_p(b, c)\bigr)^2}{8 (2d)^7\, \tau_p(a, b)^5\, \tau_p(b, c)^2}
```

(`shortStepResidual`).

1. *Two equal steps pass (`shortStepResidual_step_le`).* $`R(0, e_i, 2 e_i) \le \tfrac18`$ for every
   $`p \in (0, 1]`$. Indeed the connections from $`0`$ to $`2 e_i`$ that do not use the two bonds between
   them have probability at most $`(2dp)^4`$, so
   $`0 \le \tau_p(0, 2 e_i) - \tau_p(0, e_i)^2 \le (2dp)^4`$ (`twoPoint_two_nsmul_step_sub_sq_le`).
   The difference is also at most $`1`$, and the denominator is at least $`8 (2dp)^7`$, because
   $`\tau_p(0, e_i) \ge p`$. So the quotient is at most $`\tfrac18 \min(2dp, (2dp)^{-7}) \le \tfrac18`$.
2. *Passing forces a short step (`mul_pow_four_lt_of_shortStepResidual_lt_one`).* Let $`d \ge 2`$,
   $`0 < p \le q_0 < 1`$ with $`q_0`$ rational, $`a \ne b`$, $`b \ne c`$, and $`R(a, b, c) < 1`$. Then the
   detour inequality gives

   $$\tau_p(a, b)^3 > c\thinspace p^4, \qquad c = \frac{(1 - q_0)^{4d}}{2^{14} d^{11}}.$$

3. *Recognition of neighbours (`oneNorm_sub_eq_one_of_shortStepResidual`).* Let moreover $`p \le p_0`$
   with $`p_0 = (1 - q_0)^{4d} / (2^{23} d^{17})`$. Then any two different sites $`x, y`$ with
   $`\tau_p(x, y) > \tfrac12 \tau_p(a, b)`$ are neighbours. Otherwise $`\tau_p(a, b) < 2 (2dp)^2`$,
   which contradicts item 2.
4. *Other biases (`sq_shortStepBias_lt`).* If instead $`p_0 \le p \le q_0`$, then
   $`\tau_p(a, b) > p_0^2`$.

By $`p_c \le \tfrac{39}{40}`$ (§12.9) the choice $`q_0 = \tfrac{39}{40}`$ covers all biases
$`0 < p < p_c`$. The constants then depend only on $`d`$: $`c = 1 / (2^{14} d^{11}\, 40^{4d})`$ and
$`p_0 = 1 / (2^{23} d^{17}\, 40^{4d})`$ (`subcriticalStepRate`, `subcriticalStepBias`;
`subcriticalStepRate_mul_pow_four_lt`, `oneNorm_sub_eq_one_of_le_subcriticalStepBias`,
`sq_subcriticalStepBias_lt`).

The algorithm of §10.12 uses this test to recognize short steps.

**A ruler made of shortest paths.** For small $`p`$ the two-point function also counts shortest paths:
one leads from $`0`$ to $`a e_i`$, and $`a + 1`$ lead from $`e_j`$ to $`a e_i`$, $`j \ne i`$.

**Theorem (`pow_le_twoPoint_nsmul_step`, `twoPoint_nsmul_step_le_rulerConst`,
`le_twoPoint_step_nsmul_step`, `twoPoint_step_nsmul_step_le`, `abs_ruler_sub_le`).** Let
$`C = 8 d^3 9^d`$ (`rulerConst`), $`a \ge 1`$, $`i \ne j`$, and $`0 < 2dap < 1`$. Then

```math
p^a \le \tau_p(0, a e_i) \le p^a (1 + C a^2 p^2), \qquad (a + 1)\, p^{a + 1} (1 - a p^2) \le \tau_p(e_j, a e_i) \le (a + 1)\, p^{a + 1} (1 + C a^2 p^2),
```

and the quotient of $`\tau_p(e_j, a e_i)`$ by $`\tau_p(0, e_i)\, \tau_p(0, a e_i)`$ differs from
$`a + 1`$ by at most $`C (a + 1)\, a^2 p^2`$.

*Proof.* The lower bounds come from the straight path, and from Bonferroni's inequality for the
$`a + 1`$ shortest paths, two of which have at least $`a + 3`$ bonds together. The upper bounds follow by
induction on $`a`$ from the first step of a path, $`\tau_p(x, y) \le p \sum_u \tau_p(u, y)`$ over the
neighbours $`u`$ of $`x \ne y`$ (`twoPoint_le_sum_step`). A first step that does not lead closer to the
end costs a factor $`p^2`$, and the remaining paths are bounded uniformly in $`a`$ by giving a weight
$`s = 1/a`$ to the steps that do not go in the direction $`e_i`$: for $`0 < s \le 1`$ and
$`q = p\, (\tfrac1s + 2d - 1) < 1`$

```math
\tau_p(x, y) \le s^{(y - x)_i}\, q^{\lVert y - x \rVert_1}
```

(`twoPoint_le_zpow_mul_pow`): the right side, as a function of $`x`$, is at least $`p`$ times the sum of
its values at the neighbours. $`\square`$

**Leaving a ray (`twoPoint_le_mul_connProbIn_compl`).** Let $`d \ge 2`$, $`0 < p < 1`$, $`L \ge 3`$, and
$`\tau_p(0, T e_i) \le 2 p^T`$ for $`T \le L`$. If $`x`$ is none of the sites
$`0, e_i, \dots, L e_i`$, then

```math
\tau_p(0, x) \le \Bigl(4 (d - 1) L + 2 + \frac2{(L - 2)\, p^2 (1 - p)^L}\Bigr)\, P_p(0 \leftrightarrow x \text{ without } e_i).
```

So only at the sites of the ray that are not too far from $`0`$ it is improbable to avoid $`e_i`$.
*Proof.* Let $`T e_i`$ be the last visit of an open path from $`0`$ to $`x`$ to the sites
$`0, \dots, L e_i`$. The parts of the path before and after it are disjoint connections, and the second
one avoids the other sites (`Network.IsBond.connProb_le_sum_lastVisit`). If $`T < L`$, a shift of the
first part to a neighbouring line avoids $`e_i`$; if $`T = L`$, a detour over $`e_j`$ with one of
$`L - 2`$ steps down does. $`\square`$

**A test for the ray (`exists_eq_nsmul_step_of_sq_lt`).** Let $`d \ge 2`$, $`p > 0`$, and
$`(10 C)^2 p \le 1`$. If

```math
\bigl(\tau_p(0, x) - \tau_p(0, e_i)\, \tau_p(e_i, x)\bigr)^2 < \tau_p(0, e_i)^3\, \tau_p(0, x)^2,
```

then $`x = a e_i`$ with an integer $`a \ge 1`$ and $`a^2 p \le 100`$. Conversely on the axis
the difference on the left is small (`twoPoint_nsmul_step_sub_mul_le`).

*Source:* Theorem 9.9 of the catalog for the detour inequality and the short steps.

### 12.11 Cutting a cluster: the renewal equations

Modules `ClusterWeight`, `Height`, `Gluing`, `Cutting`, `Mass`, `Turn`, and `Structure`, all in
`Lattice/Subcritical/Renewal`, with `Tools/Renewal/HeightSeries`.

§12.11–§12.14 study the two-point function without its exponential decay. Let $`0 < p < p_c`$, let $`t`$
be a supporting tilt at a site $`x \ne 0`$ (§12.5), and consider $`e^{t \cdot y}\, \tau_p(0, y)`$. This
function of $`y`$ is at most $`1`$, and by §12.6 it decays at most polynomially along the multiples of
$`x`$. The plan is that of the Ornstein–Zernike theory. A long cluster can be cut into pieces that are
almost independent, and this gives a renewal equation (§12.11). Clusters that cannot be cut are
rare, with an explicit bound (§12.12). It follows that the function is smooth at large distances
(§12.13), and that it has a precise asymptotic form near the coordinate axes (§12.14).

**Finite clusters.** A finite open cluster of $`0`$ is recorded by the finite set $`\gamma`$ of its open
bonds; its sites are $`0`$ and the ends of the bonds of $`\gamma`$ (`IsCluster`, `clusterSites`). Let
$`\partial\gamma`$ be the set of the other bonds with an end at one of these sites. The cluster of $`0`$
has exactly the open bonds $`\gamma`$ with probability

```math
W(\gamma) = p^{\lvert \gamma \rvert}\, (1 - p)^{\lvert \partial\gamma \rvert}
```

(`clusterWeight`, `law_clusterCylinder`, `clusterWeight_eq_pow_mul_pow`). If the cluster of $`0`$ is
almost surely finite, $`\tau_p(0, v)`$ is the sum of $`W(\gamma)`$ over the clusters $`\gamma`$ of $`0`$
that contain $`v`$ (`clusterMass_mem_clusterSites`).

**Heights and clean sites.** A *height* is an additive function $`r : \mathbb Z^d \to \mathbb R`$ with
$`\lvert r(e_i) \rvert \le 1`$ for all $`i`$ (`Height`). So $`r`$ changes by at most one along a bond. The
height of a tilt $`t \ne 0`$ is $`r(v) = t \cdot v / \lVert t \rVert`$ (`tiltHeight`), and $`r(s) = 1`$
for some signed unit vector $`s`$ (`exists_hasAxis_tiltHeight`). A site $`z`$ of a cluster is *clean* if
no other site of the cluster has a height at distance less than one from $`r(z)`$ (`Height.IsClean`).
A site $`z`$ lies *strictly between* $`0`$ and $`v`$ if $`0 < r(z) < r(v)`$.

**Six kernels.** For a site $`v`$ with $`r(v) > 0`$ sum $`e^{t \cdot v}\, W(\gamma)`$ over the clusters
$`\gamma`$ of $`0`$ that contain $`v`$ and have the property in the table. For $`r(v) \le 0`$ all six
functions are $`0`$.

| Kernel | Property of the cluster | Lean |
|---|---|---|
| $`F`$ | none | `Height.reach` |
| $`H`$ | all sites except $`0`$ have height at least $`1`$ | `Height.reach` |
| $`D`$ | as $`F`$, without a clean site strictly between $`0`$ and $`v`$ | `Height.direct` |
| $`P`$ | as $`H`$, without a clean site strictly between $`0`$ and $`v`$ | `Height.direct` |
| $`E`$ | as $`D`$, and all sites except $`v`$ have height at most $`r(v) - 1`$ | `renewalStep` |
| $`f`$ | as $`P`$, and all sites except $`v`$ have height at most $`r(v) - 1`$ | `renewalStep` |

The sums for $`E`$ and $`f`$ are divided by $`(1 - p)^{2d}`$. In Lean a Boolean flag distinguishes the two
kernels with the same name, and `tilted` adds the factor $`e^{t \cdot v}`$. For $`p < p_c`$ and
$`r(v) > 0`$ we have $`F(v) = e^{t \cdot v}\, \tau_p(0, v)`$ (`Height.reach_false_of_pos`,
`clusterMass_mem_clusterSites`).

**Theorem (the renewal equations; `Height.reach_eq`, `tilted_reach_eq`).** For $`p < 1`$ and every
vector $`t \ne 0`$ in $`\mathbb R^d`$

```math
F = D + E * H, \qquad H = P + f * H,
```

where $`*`$ is the convolution on $`\mathbb Z^d`$.

*Proof.* Let $`\gamma`$ be a cluster of $`0`$ that contains $`v`$ and has a clean site strictly between
$`0`$ and $`v`$, and let $`z`$ be the lowest such site; two clean sites have different heights, so it is
unique. All other sites of $`\gamma`$ are at least one below or at least one above $`z`$. So no bond of
$`\gamma`$ joins the two sides, and $`\gamma`$ is the union of a cluster $`\gamma_-`$ of $`0`$ with the
highest site $`z`$ and a cluster $`\gamma_+`$ of $`z`$ with the lowest site $`z`$. The part $`\gamma_-`$ is
counted in $`E(z)`$, and the translate of $`\gamma_+`$ by $`-z`$ in $`H(v - z)`$. Conversely two such
clusters can be glued at $`z`$ (`Height.IsClean.isGluing`, `Height.IsGluing.isClean`). Only the $`2d`$
bonds at $`z`$ touch both parts, and none of them is open in both. In $`W(\gamma_-)\, W(\gamma_+)`$ each
of them contributes one factor $`1 - p`$ more than in $`W(\gamma)`$. Hence

```math
(1 - p)^{2d}\, W(\gamma) = W(\gamma_-)\, W(\gamma_+)
```

(`clusterWeight_union`), and the sum over $`z`$ and over the two parts is the first equation. If all
sites of $`\gamma`$ except $`0`$ have height at least $`1`$, the same holds for $`\gamma_-`$, and
conversely. This is the second equation. $`\square`$

**Theorem (`tsum_renewalStep_le_one`).** For $`0 < p < p_c`$ and a supporting tilt at a site
$`x \ne 0`$, $`\sum_v f(v) \le 1`$.

*Proof.* Let $`0 < \varepsilon < 1`$. Multiply the second equation by $`e^{-\varepsilon t \cdot v}`$ and
sum over $`v`$. This factor is multiplicative, so the sums satisfy
$`\widehat H = \widehat P + \widehat f\, \widehat H`$ (`tsum_mul_reach_eq`). Here $`\widehat H > 0`$,
because of a single bond, and $`\widehat H`$ is finite, because
$`e^{(1 - \varepsilon) t \cdot v}\, \tau_p(0, v) \le \tau_p(0, v)^\varepsilon`$ and
$`\tau_p(0, v) \le e^{-\lambda \lVert v \rVert}`$ (`exp_mul_twoPoint_le`). So $`\widehat f \le 1`$. Let
$`\varepsilon \to 0`$. $`\square`$

The Lean theorem assumes only what the proof uses: $`0 < p < 1`$, $`t \ne 0`$,
$`e^{t \cdot v}\, \tau_p(0, v) \le 1`$ for all $`v`$, and some exponential decay of $`\tau_p`$.

**Cutting at all clean sites.** The two equations cut a cluster at its lowest clean site. One can also
cut it at all of them. Let $`g`$ be the part of $`D`$ from the clusters in which all sites except $`v`$
have height at most $`r(v) - 1`$, divided by $`(1 - p)^d`$ (`endPiece`).

**Theorem (`hasSum_endPiece_conv`).** For $`0 < p < p_c`$ and a supporting tilt at a site $`x \ne 0`$

```math
F = D + \sum_{k \ge 0} g * f^{*k} * g .
```

*Proof.* The first piece is counted in $`g`$, the middle pieces in $`f`$. The last piece has $`0`$ as its
lowest site; the symmetry $`x \mapsto v - x`$ of the lattice turns it into a first piece, so the same
function $`g`$ stands at both ends (`Height.direct_true_eq_segment_false`). The series is a solution of
the two equations, because every step increases the height
(`Renewal.hasSum_conv_convPow_conv`). $`\square`$

**Theorem (the structure of a connection along an axis; `exp_mul_twoPoint_eq_add_tsum`,
`exists_summable_exp_mul_pieces`, `tsum_renewalStep_axisTilt`).** Let $`d \ge 1`$, $`0 < p < p_c`$, and
let the tilt be $`t = \lambda e_1`$, so that the height of a site is its first coordinate and a clean
site is the only site of the cluster on its level. For every $`v`$ with $`v_1 > 0`$

```math
e^{\lambda v_1}\, \tau_p(0, v) = D(v) + \sum_{k \ge 0} (g * f^{*k} * g)(v),
```

$`\sum_v e^{c \lVert v \rVert} (D(v) + g(v) + f(v)) < \infty`$ for some $`c > 0`$, and $`\sum_v f(v) = 1`$.
So $`f`$ is the law of the steps of a random walk. The decay is proved in §12.12, and the last
equation in §12.14.

*Source:* Theorem 9.11 of the catalog. The idea of cutting clusters in this way comes from the
Ornstein–Zernike theory; see §12.14.

### 12.12 Clusters that cannot be cut are rare

Modules `Constants`, `Travel`, `Marks`, `Volume`, `Slabs`, `Axial`, `Surgery`, `SurgeryCost`,
`Insertion`, `DoubleCrossing`, `Estimates`, `NoCut`, and `TiltedDirect`, all in
`Lattice/Subcritical/Renewal`, and `Lattice/ExponentialSum`, `Lattice/Subcritical/ClusterTail`, and
`Tools/Analysis/TsumFiber`.

Let $`B = 2 + \tfrac1p + \tfrac1\lambda`$ as in §12.6, and let

```math
M = \exp\bigl(B^{(d + 9)(4 d^2 + 12 d + 10)}\bigr)
```

(`cutLength`, `cutExponent`).

**Theorem (the renewal estimate; `tsum_exp_mul_tilted_direct_le`).** Let $`0 < p < p_c`$, and let $`t`$
be a supporting tilt at a site $`x \ne 0`$. Then

```math
\sum_{v \in \mathbb Z^d} e^{\lVert v \rVert / M}\, D(v) \le M.
```

So $`D(v) \le M e^{-\lVert v \rVert / M}`$ (`tilted_direct_le`), while $`F`$ has no exponential decay
along the multiples of $`x`$. The other kernels without a cut have similar bounds, since $`P \le D`$ and
$`E, f \le (1 - p)^{-2d} D \le B^{2d} D`$ (`summable_renewalStep_mul_cutWeight`). The bias enters only
through $`B`$, so the estimate is uniform on compact subsets of $`(0, p_c)`$. The constant is not meant
to be sharp; for $`d = 2`$ the exponent of $`B`$ is $`550`$.

The proof has two general parts, a union bound and a bound for the size of a cluster, and then a
comparison of clusters with and without clean sites.

**Lists of marks.** The *travel* of a list $`z_1, \dots, z_m`$ of sites is
$`\lVert z_1 \rVert_1 + \lVert z_2 - z_1 \rVert_1 + \dots + \lVert z_m - z_{m - 1} \rVert_1`$
(`travel`). A connected set of $`n + 1`$ sites that contains $`0`$ can be visited by a walk from $`0`$
with $`2n`$ steps. So any $`m`$ of its sites, in the order of the visit, have a travel of at most $`2n`$
(`exists_list_covering`, `exists_list_marks`).

**Lemma (`law_iUnion_boxAll_le`).** To each site attach countably many events with total probability
at most $`\varepsilon`$. The probability that there are $`m`$ sites with travel at most $`n`$ and one
event for each of them such that these events occur disjointly is at most

```math
e^{sn} \Bigl(\varepsilon \sum_{\delta \in \mathbb Z^d} e^{-s \lVert \delta \rVert_1}\Bigr)^m \qquad \text{for every } s \ge 0.
```

*Proof.* Use the union bound, the van den Berg–Kesten inequality, and the factor
$`e^{s(n - \text{travel})} \ge 1`$, and sum over the successive differences of the sites. $`\square`$
For $`s > 0`$ the sum over $`\delta`$ is at most $`(1 + \tfrac2s)^d`$ (`stepSum_le`).

In the same way few marks have a small entropy (`exists_encard_marks_le`): for every $`K`$ and
$`\varepsilon > 0`$, if $`L`$ is large, at most $`e^{\varepsilon n}`$ sets of at most $`2n/L`$ sites lie in
some connected set of at most $`Kn`$ sites that contains $`0`$.

**Theorem (the size of a cluster; `law_le_encard_cluster_le`).** Let
$`\tau_p(0, y) \le e^{-\kappa \lVert y \rVert}`$ for all $`y`$, and let $`R \in \mathbb N`$ be so large
that $`e^2 \bigl(1 + 4 (4R + 1)^d\bigr)^d (2R + 1)^d \le e^{\kappa R}`$. Then for all $`n \ge 0`$

```math
P_p\bigl(\lvert C(0) \rvert \ge n\bigr) \le \exp\Bigl(1 - \frac{n}{(4R + 1)^d}\Bigr).
```

For $`0 < p < p_c`$ one can take $`\kappa = \lambda`$ (§12.5), and such $`R`$ exist.

*Proof.* For $`n \le (4R + 1)^d`$ the bound is at least $`1`$. For larger $`n`$ take $`n`$ sites of the
cluster that are visited by a walk as above. They contain $`m \ge n / (4R + 1)^d`$ sites at mutual
distances greater than $`2R`$ (`exists_separated_subset`). Since $`m \ge 2`$, each of these is joined to
the sphere of radius $`R`$ around it inside its own box. The boxes are disjoint, so these $`m`$ events
occur disjointly, and each has probability at most $`(2R + 1)^d e^{-\kappa R}`$. The travel of the $`m`$
sites is at most $`2n`$. Apply the lemma with $`s = \tfrac12 (4R + 1)^{-d}`$. By the hypothesis on $`R`$
the number in the brackets is at most $`e^{-2}`$, so the probability is at most
$`e^{2sn - 2m} \le e^{-n / (4R + 1)^d}`$. $`\square`$

That the size of a subcritical cluster has an exponential tail is classical (`Gri99`, Section 6.3).
The proof here gives an explicit rate and does not use the tree-graph inequality. In particular
$`E_p\, e^{s \lvert C(0) \rvert} \le 2`$ for some $`s > 0`$
(`exists_lintegral_exp_ncard_cluster_le_two`).

**Slabs.** Let $`r`$ be the height of $`t`$, and let $`L \ge 9`$ and $`Q`$ be integers. The *layer* of a
site $`y`$ is $`\lfloor r(y) \rfloor`$, and the slab number $`i`$ consists of the layers
$`iL, \dots, (i + 1)L - 1`$. A cluster of $`0`$ with a site above a slab crosses it: some component of
the cluster inside the slab meets the lowest and the highest layer, since the layer changes by at
most one along a bond (`Height.exists_isThrough`). The slab is *double* if two different components
do so. It is *available* if exactly one does and the slab contains at most $`Q`$ sites of the cluster.
It is *cut* if the cluster has a clean site in the layer $`iL + 4`$.

**Theorem (surgery; `Height.clusterMass_forall_not_isCutSlab_le`).** Let $`p`$ and $`1 - p`$ be at least
$`1 / \beta`$, $`\beta \in \mathbb N`$, and let $`r(v) \ge mL`$. The clusters of $`0`$ that contain $`v`$ and
have at least $`a`$ available slabs among the slabs $`0, \dots, m - 1`$, but no cut slab among them,
have a total weight $`\sum W(\gamma)`$ of at most

```math
\Bigl(1 + \frac1K\Bigr)^{-a}\, \tau_p(0, v), \qquad K = (2 \beta)^b, \qquad b = 2dQ\, \bigl(2(L + dQ) + 1\bigr)^d
```

(`surgeryCost`, `surgeryBonds`). So every available slab without a cut costs a constant factor
(`Height.exists_clusterMass_forall_not_isCutSlab_le`).

*Proof.*

1. *Surgery in one available slab (`Height.HasAxis.exists_surgery`).* The *contacts* are the sites
   of the cluster in the lowest and in the highest layer of the slab. Let $`s`$ be a signed unit
   vector with $`r(s) = 1`$, let $`e_{i_0} = \pm s`$, and let $`u`$ be a site of the lowest layer from
   which the cluster crosses the slab. Keep the cluster outside the interior of the slab. In the
   interior replace it by the sites of the line $`u + s, u + 2s, \dots`$ and, for each contact $`y`$, by
   the sites in the two layers next to $`y`$ whose coordinates outside the direction $`i_0`$ differ from
   those of $`y`$ by at most $`Q`$. Open all bonds between new sites, and between new sites and
   contacts, and close the other bonds of the old cluster in the interior. This changes at most $`b`$
   bonds, and the contacts determine which bonds may change.
2. *The result is a cluster that contains $`v`$ and is cut in the slab.* Two contacts that were joined
   inside the slab have distance at most $`Q`$, because the slab contains at most $`Q`$ sites of the
   cluster, and they are still joined. If they lie in the same layer, they are joined through the
   two layers next to them (`Height.HasAxis.rel_of_mem_thickLayer`). If not, they belong to the only
   component that crosses the slab, and the line joins the new sites near its lowest layer to those
   near its highest layer (`Height.HasAxis.conn_surgered_contacts`). So the cluster keeps its sites
   outside the interior of the slab, and nothing changes in the other slabs. In the layers $`iL + 3`$,
   $`iL + 4`$, and $`iL + 5`$ there are only sites of the line, so $`u + 4s`$ is clean. The weight
   decreases at most by the factor $`\beta^b`$.
3. *One cut at a time (`Height.HasAxis.mul_cutMass_le`).* Let $`\sigma_j`$ be the total weight of the
   clusters that contain $`v`$, have exactly $`j`$ cut slabs, and have at least $`a - j`$ slabs that are
   available and not cut. Apply the surgery to all pairs of such a cluster and such a slab. The new
   cluster and the number of the slab determine the at most $`b`$ bonds that may have changed, so at
   most $`2^b`$ pairs have the same image (counted by
   `ENNReal.tsum_le_mul_tsum_of_encard_preimage_le`). A cluster with $`j + 1`$ cut slabs occurs with
   at most $`j + 1`$ marked slabs. Hence

   $$(a - j)\thinspace \sigma_j \le K\thinspace (j + 1)\thinspace \sigma_{j + 1}.$$

4. So $`\binom aj \sigma_0 \le K^j \sigma_j`$, and
   $`(1 + \tfrac1K)^a \sigma_0 = \sum_{j \le a} \binom aj K^{-j} \sigma_0 \le \sum_j \sigma_j \le \tau_p(0, v)`$.
   $`\square`$

**Clusters with many double slabs (`Height.clusterMass_isDouble_le`).** Since
$`e^{t \cdot y}\, \tau_p(0, y) \le 1`$, a given site of the lowest layer of a slab is joined to a
given site of the highest layer with probability at most $`e^{-\lVert t \rVert (L - 2)}`$. If a
cluster crosses $`j`$ slabs twice, $`2j`$ such connections occur disjointly. If it has at most $`Q`$ sites
in a slab, the two ends of a connection inside the slab have distance at most $`Q`$. By the lemma on
marks the total weight of the clusters with at most $`n`$ sites that cross at least $`j`$ slabs twice,
with at most $`Q`$ sites in each of these slabs, is at most

```math
e^{2sn} \Bigl((2Q + 1)^d\, e^{-\lVert t \rVert (L - 2)} \sum_{\delta \in \mathbb Z^d} e^{-s \lVert \delta \rVert_1}\Bigr)^{2j} \qquad \text{for every } s \ge 0.
```

*Proof of the renewal estimate (`exp_mul_direct_le`, `tilted_direct_le_exp`).* Let
$`\beta = \lceil B \rceil`$ and $`X = 100 d \beta`$. The slabs have the thickness $`L = X^4`$, and
$`Q = X^{4d + 6}`$. We have $`\lambda / d \le \lVert t \rVert \le \lambda`$, because
$`\lvert t \cdot e_i \rvert \le \lambda`$ and
$`\lambda \lVert x \rVert \le \xi_p(x) = t \cdot x \le d\, \lVert t \rVert\, \lVert x \rVert`$. Let
$`h = r(v)`$. If $`\lVert t \rVert\, h \le \tfrac12 \lambda \lVert v \rVert`$, then
$`D(v) \le e^{\lVert t \rVert h}\, \tau_p(0, v) \le e^{-\lambda \lVert v \rVert / 2}`$. Otherwise
$`\lVert v \rVert \le 2h`$, because $`\lVert t \rVert \le \lambda`$. For $`h < 20 L`$ the bound
$`D(v) \le 1`$ is enough. For $`h \ge 20 L`$ there are $`m = \lfloor h / L \rfloor`$ slabs between $`0`$ and
$`v`$. A cluster that contains $`v`$ and has no clean site strictly between $`0`$ and $`v`$ belongs to one
of three classes (`Height.direct_le_add_add`). Their contributions to $`D(v)`$, which include the
factor $`e^{t \cdot v} = e^{\lVert t \rVert h}`$, are bounded as follows.

- *More than $`X^{4d + 1} h`$ sites.* By the theorem on the size of a cluster with $`R = X^3`$ the
  contribution is at most $`e^{1 - h}`$.
- *At most $`X^{4d + 1} h`$ sites, and at least $`0.8\, m`$ double slabs with at most $`Q`$ sites.* About
  $`1.6\, m`$ crossings cost $`e^{-1.6 \lVert t \rVert h}`$, up to a small part of the exponent. This is
  more than the factor $`e^{\lVert t \rVert h}`$, and the contribution is at most
  $`e^{-\lVert t \rVert h / 4}`$.
- *At least $`0.1\, m`$ available slabs.* This holds for all other clusters: with so few sites at most
  $`0.1\, m`$ slabs contain more than $`Q`$ of them. No slab is cut, because the cluster has no clean
  site strictly between $`0`$ and $`v`$. By the theorem on surgery and
  $`e^{\lVert t \rVert h}\, \tau_p(0, v) \le 1`$ the contribution is at most $`e^{-h / (100 K L)}`$.

The third term is the largest. In all cases $`D(v) \le 6\, e^{-\lVert v \rVert / (200 K L)}`$. The
numbers $`K`$ and $`L`$ are explicit in $`d`$ and $`\lceil B \rceil`$, and $`200 K L \le M / 2`$. The sum over
$`v`$ gives the theorem. The surgery needs lower bounds for $`p`$ and $`1 - p`$; both are at least $`1/B`$
(§12.6), so no upper bound for $`p_c`$ is used. $`\square`$

*Source:* Theorem 9.11 of the catalog.

### 12.13 The tilted two-point function is smooth

Modules `LazyStep`, `TiltedEquation`, and `Smoothness` in `Lattice/Subcritical/Renewal`.

For a function $`g`$ on $`\mathbb Z^d`$ let $`\Delta_i g(y) = g(y + e_i) - g(y)`$.

**Theorem (`abs_fwdDiff_iter_tilted_twoPoint_le_of_lt_criticalBias`).** Let $`0 < p < p_c`$, let $`t`$
be a supporting tilt at a site $`x \ne 0`$, and let $`k \ge 0`$. Let

```math
n = \lVert x \rVert \ge \exp\bigl(B^{(d + 9)(4 d^2 + 12 d + 12 + k)}\bigr) \qquad \text{and} \qquad \lVert y - x \rVert \le \sqrt n.
```

Then for every direction $`i`$ the function $`g(z) = e^{t \cdot z}\, \tau_p(0, z)`$ satisfies

```math
\lvert \Delta_i^k g(y) \rvert \le n^{-k/5}.
```

In Lean the first exponent is `smoothExponent`. The threshold depends on $`p`$ only through $`B`$, and
it does not depend on $`x`$ or $`t`$.

*Proof.*

1. *One equation.* The function $`F`$ of §12.11 equals $`g`$ at all sites of positive height. The two
   renewal equations give $`F = w + f * F`$ with $`w = D - f * D + E * P`$ (§1.16,
   `tilted_reach_eq_add_conv`). By §12.11 $`\sum f \le 1`$. By §12.12, with $`M_1 = B^{2d} M`$,

   $$\sum_v e^{\lVert v \rVert / M} f(v) \le M_1, \qquad e^{\lVert v \rVert / M}\thinspace \lvert w(v) \rvert \le 3 M_1^2$$

   (`summable_renewalStep_mul_cutWeight`, `abs_renewalSource_mul_cutWeight_le`).
2. *The lazy walk moves in every direction (`exists_le_lazyKernel_conv`).* Let
   $`\psi = \tfrac12 (\delta_0 + f)`$ and $`c = \tfrac14 \lceil B \rceil^{-(12d + 6)}`$. For every $`i`$
   there is a site $`u`$ such that $`\psi * \psi`$ is at least $`c`$ at $`u`$ and at $`u + e_i`$. Indeed a
   single bond of height one is a cluster that $`f`$ counts. If $`e_i`$ or $`-e_i`$ has height one, take
   $`u = 0`$ or $`u = -e_i`$. Otherwise let $`s`$ be a signed unit vector of height one, and let
   $`s' = \pm e_i`$ have its height in $`[0, 1)`$. The path from $`0`$ through $`s`$ and $`s + s'`$ to
   $`2s + s'`$ has no clean site in its interior, so $`f(2s + s') > 0`$. The walk reaches $`2s`$ by two
   steps $`s`$, and $`2s + s'`$ by one step and a stay.
3. *Smoothing.* For $`k = 0`$ the claim is $`g \le 1`$. Let $`k \ge 1`$. All sites
   $`y, y + e_i, \dots, y + k e_i`$ have positive height and norm at least $`n - \sqrt n - k`$
   (`stencil_bounds`). Apply the theorem of §1.16 to $`F`$ with the weight $`e^{\lVert v \rVert / M}`$
   and $`J = \lfloor \sqrt n \rfloor`$. The first term of the bound is $`n^{-k/4}`$ up to a factor that
   depends only on $`k`$, $`d`$, and $`B`$, and the second is $`e^{-n/M}`$ up to a factor
   $`M_1^{O(\sqrt n)}`$. For $`n`$ above the threshold each of them is at most
   $`\tfrac12 n^{-k/5}`$ (`binomial_error_le`, `tail_error_le`). $`\square`$

*Source:* Theorem 9.11 of the catalog.

### 12.14 Ornstein–Zernike decay near an axis

Modules `Lattice/Subcritical/Renewal/Axis` and `Lattice/Subcritical/AxisAsymptotics`.

In this section $`\lvert y \rvert`$ is the Euclidean norm.

**Theorem (`exists_abs_twoPoint_sub_le`).** Let $`d \ge 2`$ and $`0 < p < p_c`$. There are numbers
$`A, V > 0`$ and $`C`$, which depend on $`p`$ and $`d`$, such that for every axis $`i`$, every $`n \ge 1`$, and
every $`y \in \mathbb Z^d`$ with $`y_i = 0`$

```math
\Bigl\lvert n^{(d - 1)/2}\, e^{\lambda n}\, \tau_p(0, n e_i + y) - A\, e^{-\lvert y \rvert^2 / (2 V n)} \Bigr\rvert \le \frac Cn,
```

```math
\Bigl\lvert n^{(d + 1)/2}\, e^{\lambda n}\, \bigl(\tau_p(0, n e_i) - \tau_p(0, n e_i + y)\bigr) - \frac{A \lvert y \rvert^2}{2V} \Bigr\rvert \le \frac{C\, (1 + \lvert y \rvert^2)^2}{n}.
```

In particular $`\tau_p(0, n e_i)`$ is asymptotic to $`A\, n^{-(d - 1)/2} e^{-\lambda n}`$. The numbers
$`A`$, $`V`$, and $`C`$ are not computed.

**Corollaries.** The first estimate determines $`A`$ and $`V`$, so they are the same numbers below; in
Lean every statement has its own existential quantifiers.

- For every $`R`$, uniformly for $`\lvert y \rvert^2 \le R n`$ (`exists_abs_log_twoPoint_sub_le`),

  $$-\ln \tau_p(0, n e_i + y) = \lambda n + \frac{d - 1}{2} \ln n - \ln A + \frac{\lvert y \rvert^2}{2 V n} + O\Bigl(\frac1n\Bigr).$$

  So if $`n_k \to \infty`$ and $`\lvert y_k \rvert^2 / n_k \to 0`$, then
  $`-\ln \tau_p(0, n_k e_i + y_k) - \lambda n_k - \tfrac{d - 1}{2} \ln n_k`$ converges, and the limit
  does not depend on the sequences (`exists_tendsto_neg_log_twoPoint_sub`).
- For fixed sites $`x`$ and $`y`$ with $`x_i = y_i`$ (`exists_isBigO_twoPoint_div_sub`)

  $$\frac{\tau_p(0, n e_i + y)}{\tau_p(0, n e_i + x)} = 1 + \frac{\lvert x \rvert^2 - \lvert y \rvert^2}{2 V n} + O(n^{-2}).$$

- The sum over a whole layer has no power of $`n`$ (`exists_abs_exp_mul_tsum_layer_sub_le`): for some
  $`a > 0`$ and $`R > 1`$

  $$e^{\lambda n} \sum_{y \in \mathbb Z^{d - 1}} \tau_p\bigl(0, (n, y)\bigr) = a + O(R^{-n}).$$

*Proof.*

1. *The equations on the axis (`exists_axis_renewal`).* By symmetry let $`i = 1`$. The vector
   $`t = \lambda e_1`$ is a supporting tilt at $`e_1`$, because
   $`\lambda \lvert y_1 \rvert \le \lambda \lVert y \rVert \le \xi_p(y)`$
   (`isSupportingTilt_axisTilt`). The height of a site is its first coordinate. So all heights are
   integers, and the six kernels of §12.11 are functions on $`\mathbb N \times \mathbb Z^{d - 1}`$. By
   §12.12 $`D`$, $`E`$, $`P`$, and $`f`$ have the moments of §1.15. They are invariant under the signed
   permutations of the last $`d - 1`$ coordinates. A single bond gives $`f(1, 0) > 0`$, and the path
   $`0, e_1, e_1 + e_j, 2 e_1 + e_j`$ gives $`f(2, e_j) > 0`$.
2. *The total mass of $`f`$ is one.* By §12.11 it is at most one. If it were smaller,
   $`F(n, 0) = e^{\lambda n}\, \tau_p(0, n e_1)`$ would decay exponentially (§1.15). But
   $`\lambda = \lim_n -\tfrac1n \ln \tau_p(0, n e_1)`$, so it does not
   (`not_bddAbove_pow_mul_axisProfile`, `tsum_renewalStep_axis`).
3. So $`f`$ is a renewal kernel, and $`F = w + f * F`$ with $`\sum w = \sum E \sum P > 0`$
   (`exists_isRenewalKernel_axisProfile`). The theorem of §1.15 with $`m = d - 1`$ gives the claim.
   $`\square`$

*Literature.* This form of decay is named after Ornstein and Zernike. For subcritical percolation in
the directions of the axes it was proved by M. Campanino, J. T. Chayes, and L. Chayes, *Gaussian
fluctuations of connectivities in the subcritical regime of percolation*, Probab. Theory Related
Fields 88 (1991), 269–341. M. Campanino and D. Ioffe, *Ornstein–Zernike theory for the Bernoulli
bond percolation on* $`\mathbb Z^d`$, Ann. Probab. 30 (2002), 652–682, treat all directions:
$`\tau_p(0, x)\, e^{\xi_p(x)} \lVert x \rVert^{(d - 1)/2}`$ is asymptotic to a positive function of
the direction of $`x`$ as $`\lVert x\rVert\to\infty`$. The axis proof above uses the estimate of
§12.12 and the renewal theorem of §1.15. The expansion below gives a quantitative remainder.

### 12.14a Ornstein–Zernike decay in all directions

**Theorem (`ornsteinZernikeAllDirections`; `OrnsteinZernikeAllDirections`).** Let $`d\ge 2`$ and
$`0<p<p_c(d)`$. The estimate below holds in every direction with one scale $`E`$.
The norm is `wulffDecayNorm`; see `Lattice/Subcritical/Expansion/Main` for
`ornsteinZernike_allDirections`, `analyticOnNhd_decayNorm` and `strictConvex_wulffDecayNorm`.

For positive subcritical bond percolation on the integer lattice, write
$`B=2+1/p+1/\lambda`$. The linear forms dominated on integer sites by the decay rate form the
Wulff shape. Its support function $`\xi`$ is the continuous seminorm already constructed from
integer dilation. Indeed, a tilt belongs to this set precisely when it supports the rate at zero,
and Hahn–Banach supplies a maximizer in every real direction. This proof includes the degenerate
biases. The definitions in `Lattice/WulffShape` import only `Lattice/Defs`.

A signed permutation sends a dominant coordinate to the positive first axis. The implicit
surface of the renewal transform is written as a graph over the transverse coordinates; the
negative gradient of this graph is inverted to prescribe the slope. Fourier inversion on the
subcritical side and the periodic contour shift isolate the simple pole. Its residue gives a
Gaussian integral over the transverse frequencies. The first two terms of that integral give
the two logarithmic amplitudes on a smaller ball of slopes.

Dilating an integer ray identifies the rate first, then the constant and inverse-distance
terms. Continuity gives agreement on overlaps, including rays with more than one dominant
coordinate. To pass from a coordinate chart to intrinsic coefficients, put $`q=v/v_i`$ and use

```math
a_0(v)=b_0(i,q)+\frac{d-1}{2}\log\frac{\xi(v)}{|v_i|},
\qquad a_1(v)=\frac{b_1(i,q)}{|v_i|}.
```

The open cones are $`\|v\|_\infty<2|v_i|`$. On a cone both functions are twice continuously
differentiable. The first has degree zero and the second degree minus one under positive
dilations. The derivative estimate on the sup unit sphere is $`4000 A^5`$ for both coefficients
through order two, where $`A=\exp(B^{\mathtt{expansionExponent}(d)})`$. Three extra powers of
$`B`$ in the exponent absorb that cost. With $`C=\mathtt{expansionExponent}(d)+3`$ and
$`E=\exp(B^C)`$, the bound for $`\|x\|_\infty\ge E`$ is

```math
\left|\log\tau_p(0,x)+\xi(x)+\frac{d-1}{2}\log\xi(x)-a_0(x)-a_1(x)\right|
\le \frac{E}{\|x\|_\infty^2}.
```

The local tilt is real analytic, so the same is true of the rate off the origin. The Hessian
has a quantitative transverse lower bound. There is also a direct proof of strict convexity:
if a chord touches the unit sphere at an interior point, a supporting linear form is one on
the whole line through the chord. That line avoids zero. Analytic continuation makes the norm
one on the entire line, contradicting unbounded growth along any nonzero direction.

### 12.15 A finite-scale alternative, the critical point, and a test of the phase

Modules `Lattice/ArmEvent`, `Network/ExplorationComparison`, `Tools/Analysis/FlatScale`, and, in
`Lattice/Phase`, `Constants`, `QuarterFaces`, `PathStep`, `GoodScale`, `BlockGeometry`,
`BlockExploration`, `BlockLattice`, `Propagation`, `Alternative`, `Continuity`, and `Test`; the
modules `BoxCode` and `CriticalBias` of `Undecidability/Lattice`; and the module `Replicas` of
`BernoulliCube` (section 21 of its `GUIDE.md`).

**Theorem (the finite-scale alternative; `mul_pow_le_or_forall_le_twoPoint`).** There are explicit
natural numbers $`A, a, b, C`$, which depend only on $`d`$, with the following property. Let $`d \ge 2`$,
$`p > 0`$, $`0 < t \le 1`$, and $`\pi_p(n) \ge t`$. Then

```math
n\, t^A \le C \qquad \text{or} \qquad \lambda(p) = 0 \ \text{ and } \ p^a\, t^b \le C\, \tau_p(0, y) \ \text{ for all } y \in \mathbb Z^d.
```

For $`0 < p < p_c`$ only the first case is possible, because $`\lambda(p) > 0`$. So $`\tau_p(x, y) \ge t`$
implies $`\lVert y - x \rVert \le C\, t^{-A}`$, uniformly in $`p < p_c`$
(`supNorm_mul_pow_le_of_le_twoPoint`): a pair probability bounds a distance, although nothing is
known about the correlation length. In Lean the constants are `armExp`, `biasExp`, `valueExp`, and
`armConst`. They are not small: $`A = 2^{e + d + 9}`$ with $`e = 4d + 6 (d + 16)\, d\, 2^d`$, $`a = d^2`$,
and $`b = 2 d^2 (d + 1) A`$.

**Theorem (the phase transition is continuous; `ContinuousPhaseTransition`).** Let $`d \ge 2`$, and
let $`A, a, b, C`$ be the constants of the finite-scale alternative.

1. *An alternative at one scale (`mul_armProb_pow_le_or_armProb_pow_le`).* For all $`p \in [0, 1]`$
   and all $`n`$

   $$n\thinspace \pi_p(n)^A \le C \qquad \text{or} \qquad \pi_p(n)^{a + b} \le (2d)^a\thinspace C\ \theta(p).$$

2. *A certificate of the supercritical phase (`criticalBias_lt_iff_exists_armConst_lt`).*
   $`p > p_c`$ holds exactly when $`n\, \pi_p(n)^A > C`$ for some $`n`$.
3. *Polynomial decay at $`p_c`$ (`mul_armProb_criticalBias_pow_le`).* At $`p = p_c`$,
   $`n\, \pi_p(n)^A \le C`$ for all $`n`$, that is, $`\pi_p(n) \le (C / n)^{1/A}`$ for $`n \ge 1`$.
4. *The critical point (`percProb_criticalBias_eq_zero`, `continuousAt_percProb_criticalBias`).*
   $`\theta(p_c) = 0`$, and the function $`\theta`$ is continuous at $`p_c`$.

So a one-arm probability that is not polynomially small at *one* distance $`n`$ forces an infinite
cluster. The headline statement has the same two constants in all parts. Let
$`A' = d + 2d (d + 1) A`$ and $`C' = (2d)^{d^2}\, C`$. Then $`d A' = a + b`$, and
$`n\, \pi_p(n)^{A'} \le n\, \pi_p(n)^A`$. So either $`n\, \pi_p(n)^{A'} \le C'`$ or
$`\pi_p(n)^{d A'} \le C'\, \theta(p)`$ (`exists_mul_armProb_pow_le_or_armProb_pow_le`), and Parts 2
and 3 hold with $`A'`$ and $`C'`$ in place of $`A`$ and $`C`$. The library does not contain the
continuity of $`\theta`$ at $`p > p_c`$; its usual proof uses that the infinite cluster is unique.

**The test.** Let $`m = b + 1`$ (`phaseLength`). For sites $`x, y`$ and $`U_0, \dots, U_m`$ put

```math
T_j = \tau_p(U_j, U_{j + 1}), \qquad z = \tau_p(x, y), \qquad \rho = \frac{z (1 - z)}{2d}.
```

The test consists of the $`m`$ inequalities $`\tau_p(U_0, U_m) < c\, \rho^a\, T_j^b`$, $`0 \le j < m`$,
with an explicit $`c = c(d) > 0`$ (`chainBound`, `phaseConst`).

**Theorem.** Let $`d \ge 2`$ and $`p \in [0, 1]`$.

1. *Soundness (`lt_criticalBias_of_forall_lt_chainBound`).* If the test holds for some sites, then
   $`0 < p < p_c`$. Moreover the number $`w = \rho \prod_j T_j^A / C_0`$, with an explicit
   $`C_0 = C_0(d)`$, satisfies $`0 < w < \tfrac12`$ and
   $`B = 2 + \tfrac1p + \tfrac1\lambda \le \tfrac1w`$.
2. *Completeness (`tendsto_twoPoint_div_chainBound`).* If $`0 < p < p_c`$, the test holds for $`x = 0`$,
   $`y = e_1`$, and $`U_j = j n e_1`$, as soon as $`n`$ is large.
3. *Hence (`forall_exists_chainBound_le_iff`)* $`p = 0`$ or $`p \ge p_c`$ holds exactly when the test
   fails at every placement of the sites, that is, when at every placement at least one of the $`m`$
   inequalities is false. Which one is false may depend on the placement.

So finitely many polynomial inequalities between pair probabilities, whose coefficients do not
depend on $`p`$, recognize the subcritical phase, and when they hold they also bound the distance of
$`p`$ from both ends of it. Nothing is assumed about the positions of the sites. §10.12 uses this
test.

*Proof of the alternative.* The plan is to find a scale $`h`$ at which cubes of side of order $`h`$
behave like the sites of a supercritical site percolation, if $`\pi_p(n) \ge t`$ holds for an $`n`$ much
larger than a power of $`1/t`$.

1. *A flat scale (`exists_flat_scale`, `sum_sum_le_of_flat`).* Let $`\theta = 1 + \tfrac1K`$ with
   $`K = A/4`$. Suppose that $`L`$ is at least an explicit $`L_0 = L_0(d)`$ (`flatStart`) and that
   $`\pi_p(4^L)^2\, \theta^L \ge 1`$. Let $`i = m_0`$ maximize $`\pi_p(2^i)^2\, \theta^i`$ for
   $`0 \le i \le 2L`$. Then $`m_0 \ge L`$, and $`\pi_p(2^i)^2 \le \theta^{m_0 - i}\, \pi_p(2^{m_0})^2`$
   for $`i \le m_0`$: the one-arm probability is almost constant over many scales below
   $`h = 2^{m_0} - 1`$. Now take $`N = 2^{m_0 - d - 5}`$ sites $`x_0, \dots, x_{N - 1}`$ with
   $`\lVert x_i - x_j \rVert \ge \lvert i - j \rvert`$, and let $`Y`$ be the number of those that are
   joined to distance $`h`$. For $`\lvert i - j \rvert \ge 3`$ two such arms use disjoint sets of bonds
   up to the radius $`q = \lfloor (\lvert i - j \rvert - 1) / 2 \rfloor`$, so both occur with
   probability at most $`\pi_p(q)^2`$ (`measureReal_armEvent_inter_le`), and on average over the pairs
   this is hardly more than $`\pi_p(h)^2`$. The other pairs contribute at most $`5\, E Y`$ to $`E[Y^2]`$,
   and $`E Y`$ is large because $`L \ge L_0`$. So the variance of $`Y`$ is at most $`v\, (E Y)^2`$ with
   $`v = 2^{-e}`$.
2. *Prescribed quarter-faces (`exists_faceBound`).* The surface of a cube of radius $`h`$ is covered
   by $`M = d\, 2^d`$ *quarter-faces*: one coordinate has the absolute value $`h`$, and all coordinates
   have prescribed signs. An arm from $`x_i`$ ends in some quarter-face of the cube around $`x_i`$, but
   one cannot say in which. Prescribe an arbitrary quarter-face for every $`x_i`$, and let
   $`\mathcal D`$ be the event that no $`x_i`$ is joined to its own quarter-face inside its cube. Then
   $`P(\mathcal D) \le \kappa = 2^{-3 (d + 16)}`$. *Reason.* Let $`W_i`$ be the event of the arm from
   $`x_i`$, and for a decreasing event $`\mathcal E`$ let
   $`c_i(\mathcal E) = P(W_i)\, P(\mathcal E) - P(W_i \cap \mathcal E)`$. By Harris' inequality
   $`c_i \ge 0`$. So $`c_i`$ is subadditive on intersections of decreasing events, because its values at
   $`\mathcal E \cap \mathcal E'`$ and $`\mathcal E \cup \mathcal E'`$ have the same sum as those at
   $`\mathcal E`$ and $`\mathcal E'`$. For each quarter-face take a symmetry of the cube around $`x_i`$
   that carries the prescribed one to it. These symmetries preserve $`P`$ and $`W_i`$, and the $`M`$
   images of $`\mathcal D`$ do not all occur if $`W_i`$ does. For their intersection $`\mathcal E_i`$ this
   gives $`P(W_i)\, P(\mathcal D)^M \le P(W_i)\, P(\mathcal E_i) = c_i(\mathcal E_i)`$ and
   $`c_i(\mathcal E_i) \le M\, c_i(\mathcal D)`$. The sum of $`c_i(\mathcal D)`$ over $`i`$ is
   $`-\mathop{\mathrm{Cov}}(\mathbf 1_{\mathcal D}, Y) \le \sqrt v\, E Y`$. So
   $`P(\mathcal D)^M \le M \sqrt v`$ (`BernoulliCube.measureReal_pow_le_of_replicas`).
3. *One step, by path comparison (`FaceBound.bernProb_hitEvent_sdiff_le`).* Let $`S`$ and $`S'`$ be
   finite sets such that every site at distance less than $`N`$ from $`S`$ has a quarter-face, of the
   cube around it, inside $`S'`$. Let $`o`$ be a site at distance at least $`N - 1`$ from $`S`$. An open path
   from $`o`$ to $`S`$ passes a site at every distance $`0, \dots, N - 1`$ from $`S`$, and by Step 2 one
   would like to conclude that it is joined to $`S'`$. But the open path is random, and Step 2 is
   about sites that are fixed in advance. This is the point where the theorem of Feng (§5.6) is
   used. It bounds the probability that $`o`$ is joined to $`S`$ and not to $`S'`$ by the cube root of the
   largest probability that a *fixed* path from $`o`$ to $`S`$, open or not, is not joined to $`S'`$. For
   a fixed path Step 2 applies to its sites at the distances $`0, \dots, N - 1`$, which are separated
   as required. Hence

   $$P(o \leftrightarrow S,\ o \nleftrightarrow S') \le \kappa^{1/3} = 2^{-(d + 16)}.$$

   This holds for percolation on any finite set of bonds that contains all bonds near $`S`$. The
   probabilities near $`S`$ have to be at least $`p`$, and the others are arbitrary; Step 5 needs this.
4. *Adjoining blocks (`bernProb_core_sdiff_core_le`).* The *blocks* are disjoint cubes of side $`5h`$,
   one for each $`v \in \mathbb Z^2`$, placed side by side in two directions of $`\mathbb Z^d`$. The
   *core* of a block is the cube with the same centre and a radius slightly larger than $`h`$. In
   $`d + 5`$ steps as in Step 3 the core of a block is moved to the core of a neighbouring block: the
   first $`d`$ steps shrink the coordinates one after another, and the last $`5`$ steps move the box by
   $`h`$ each. So a site outside the two blocks that is joined to the first core is joined to the
   second one, except with probability at most $`(d + 5)\, 2^{-(d + 16)} \le \eta = \tfrac1{6400}`$.
   The same holds for the centre of the first block, if all bonds of this block are open.
5. *The exploration (`half_le_bernProb_hitEvent_core`).* Open all bonds of the block around $`0`$.
   Then $`0`$ is joined to the core of every block with probability at least $`\tfrac12`$. Usually one
   explores the blocks one after another and couples the exploration with an independent site
   percolation of high density. Here the comparison is a statement about finite sets, without a
   process and without a coupling.

   *Lemma (`bernProb_openPath_le_of_exploration`).* Let $`\mathcal A`$ be a finite graph with two
   sites $`r`$ and $`y`$, and let $`0 \le s \le 1`$. For disjoint sets $`G \ni r`$ and $`F`$ of sites, those
   found good and those found bad, let $`\mathcal P(G, F)`$ be a set of nonnegative numbers, the
   possible conditional probabilities of the target in this state. Assume that all numbers in
   $`\mathcal P(G, F)`$ are at least $`1`$ if $`y \in G`$. Assume also that for every site
   $`v \notin G \cup F`$ next to $`G`$ and all $`\alpha \ge \beta`$ the following holds: if $`\alpha`$ is a
   lower bound of $`\mathcal P(G \cup \{v\}, F)`$ and $`\beta`$ one of $`\mathcal P(G, F \cup \{v\})`$,
   then $`s \alpha + (1 - s) \beta`$ is a lower bound of $`\mathcal P(G, F)`$. Then every number in
   $`\mathcal P(\{r\}, \varnothing)`$ is at least the probability that $`r`$ and $`y`$ are joined by open
   sites in site percolation of density $`s`$ on $`\mathcal A`$. *Proof:* the probability of this
   connection, given that the sites of $`G`$ are open and those of $`F`$ closed, satisfies the same
   recursion with equality, and it is $`0`$ if $`y \notin G`$ and no such $`v`$ exists; use induction on
   the number of the other sites. In Lean $`s`$ may depend on the site.

   *Application (`Network.bernProb_openPath_le_hitEvent`).* The sites are the blocks. The set
   $`\mathcal P(G, F)`$ consists of the conditional probabilities, given a configuration inside the
   blocks of $`G`$, that $`0`$ is joined to the core of $`y`$ without using the blocks of $`F`$. The
   configuration must join $`0`$ to the cores of all blocks of $`G`$ inside these blocks. Moreover the
   core of each block $`v \notin G \cup F`$ next to $`G`$ must be reached inside the blocks of
   $`G \cup \{v\}`$ with conditional probability at least $`1 - \zeta`$, $`\zeta = \tfrac1{40}`$. Reveal a
   next block $`v`$, and call it good if its core is reached and the condition still holds with
   $`G \cup \{v\}`$. By Step 4 and Markov's inequality, for the at most $`4`$ neighbours of $`v`$, it is
   bad with probability at most $`\zeta + 4 \eta / \zeta = \tfrac1{20}`$. If it is bad, forget what
   has been seen in it: from now on the target avoids this block, so its conditional probability has
   not changed. This is the hypothesis of the lemma with $`s = \tfrac{19}{20}`$. By the Peierls
   argument (§12.9) site percolation of this density on $`\mathbb Z^2`$ joins any two sites with
   probability at least $`\tfrac12`$.
6. *Back to the two-point function (`exists_one_le_mul_twoPoint`,
   `pow_le_mul_twoPoint_of_faceBound`).* Close the bonds of the first block again. A connection from
   $`0`$ to a core leaves a connection from some site of the first block to a site of this core. By
   the union bound over these pairs of sites and by translation invariance there is, at distance at
   most $`4h`$ from the centre of every block, a site $`y`$ with
   $`\tau_p(0, y) \ge 1 / (2 \cdot 20^d\, h^{2d})`$. This bound does not depend on the distance, so
   $`\lambda(p) = 0`$. For $`\lambda = 0`$ the polynomial lower bound of §12.5
   (`div_le_twoPoint_of_mul_le_one`) holds at all distances. With Harris' inequality it leads from
   these sites to all sites of the axes and then to all $`x`$, with
   $`\tau_p(0, x) \ge p^{d^2} / (C'\, h^{2 d^2 (d + 1)})`$.
7. *Conclusion.* Given $`t`$, take the smallest $`L \ge L_0`$ with $`t^2\, \theta^L \ge 1`$; then $`4^L`$ is
   at most a constant times $`t^{-A}`$. If $`n \le 4^L`$, the first case holds. Otherwise
   $`\pi_p(4^L) \ge \pi_p(n) \ge t`$, Step 1 applies with some $`h \le 4^L`$, and Step 6 is the second
   case. $`\square`$

*Proof of the theorem on the phase transition.*

1. Let $`t = \pi_p(n)`$. If $`n = 0`$ or $`t = 0`$, the first case holds. An arm of positive length
   needs an open bond at $`0`$, so $`t \le 2dp`$ (`armProb_le_two_mul`); in particular $`p > 0`$ if
   $`t > 0`$. If the first case fails, the finite-scale alternative gives
   $`p^a t^b \le C\, \tau_p(0, y) \le C\, \pi_p(\lVert y \rVert)`$ for all $`y`$. Since
   $`\pi_p(k) \to \theta(p)`$ for $`k \to \infty`$, it follows that $`p^a t^b \le C\, \theta(p)`$
   (`le_percProb_of_forall_le_twoPoint`). Hence
   $`t^{a + b} \le (2dp)^a\, t^b \le (2d)^a\, C\, \theta(p)`$.
2. If $`p > p_c`$, then $`\theta(p) > 0`$, and $`n\, \pi_p(n)^A \ge n\, \theta(p)^A`$ exceeds $`C`$ for
   large $`n`$ (`exists_lt_mul_armProb_pow`). Conversely let $`n\, \pi_p(n)^A > C`$. By Part 1
   $`\theta(p) > 0`$ (`percProb_pos_of_armConst_lt`), so $`p \ge p_c`$. The function
   $`q \mapsto \pi_q(n)`$ is continuous, because finitely many bonds decide whether there is an arm of
   length $`n`$. If $`p = p_c`$, the inequality would also hold at some $`q < p_c`$, where
   $`\theta(q) = 0`$; this contradicts Part 1 (`criticalBias_lt_of_armConst_lt`).
3. This is Part 2 for $`p = p_c`$.
4. By Part 3 $`\pi_p(n) \to 0`$ at $`p = p_c`$, and the limit is $`\theta(p_c)`$. For all $`q`$ and
   $`n`$ we have $`0 \le \theta(q) \le \pi_q(n)`$, and $`\pi_q(n)`$ is continuous in $`q`$. So
   $`\theta`$ is continuous at every point where it vanishes (`continuousAt_percProb_of_eq_zero`).
   $`\square`$

*Proof of the theorem on the test.*

1. *Soundness.* The right sides of the inequalities are positive, so $`\rho > 0`$ and all $`T_j > 0`$,
   and hence $`0 < p < 1`$. Let $`t = \min_j T_j`$. Since
   $`T_j \le \pi_p(\lVert U_{j + 1} - U_j \rVert)`$, the alternative applies to every $`T_j`$. Suppose
   that some $`T_j`$ falls into the second case. Since $`\rho \le p`$, then
   $`\tau_p(U_0, U_m) \ge p^a T_j^b / C \ge c\, \rho^a T_j^b`$, which contradicts the test. So
   $`\lVert U_{j + 1} - U_j \rVert \le C t^{-A}`$ for all $`j`$, and
   $`\lVert U_m - U_0 \rVert \le m\, C\, t^{-A}`$. If $`\lambda \lVert U_m - U_0 \rVert \le 1`$, in
   particular if $`p \ge p_c`$, the same lower bound of §12.5 gives
   $`\tau_p(U_0, U_m) \ge c\, \rho^a t^b`$ and a contradiction. Hence
   $`\tfrac1\lambda < m\, C\, t^{-A}`$. This proves $`p < p_c`$ and the bound for $`B`$.
2. *Completeness.* We have $`\tau_p(U_0, U_m) \le e^{-\lambda m n}`$, and
   $`T_j = \tau_p(0, n e_1) = e^{-\lambda n + o(n)}`$. So the ratio of the two sides is at most
   $`e^{-\lambda n (m - b) + o(n)}`$, and $`m - b = 1`$. $`\square`$

**Good scales (`IsGoodScale`, `exists_isGoodScale`, `IsGoodScale.bernProb_hitEvent_sdiff_le`).** Steps
1–3 can be stated for one scale. A scale $`h \ge 6d`$ is *good* for $`p`$ if for all sites
$`u_0, \dots, u_R`$, $`R = \lfloor h / (6d) \rfloor`$, with
$`\lVert u_i - u_j \rVert \ge \lvert i - j \rvert`$ and all choices of quarter-faces of the cubes of
radius $`h`$ around them, with probability at most $`\kappa = (6400 (d + 6))^{-3}`$ no $`u_i`$ is joined to
its quarter-face inside its cube. If $`n\, \pi_p(n)^A`$ exceeds an explicit constant, there is a good
scale $`h \le n`$. On a good scale the probability in Step 3 is at most $`\kappa^{1/3}`$.

**The critical bias is computable (`computableRealOn_criticalBias`, `isComputable_criticalBias`).** One
algorithm computes $`p_c(\mathbb Z^d)`$ with any given precision, for all $`d \ge 2`$.

*Proof.* At a rational bias $`\pi_p(n)`$ is a finite sum over the configurations of a box, and an
algorithm computes it (`BoxCode.armProb_eq`, `BoxCode.primrec_numer`). Both phases have finite
certificates: $`p < p_c`$ holds exactly when $`2d (2n + 1)^d\, \pi_p(n) < 1`$ for some $`n`$ (§12.4), and
$`p > p_c`$ exactly when $`n\, \pi_p(n)^A > C`$ for some $`n`$ (Part 2 of the theorem on the phase
transition). So the rational numbers on each side of $`p_c`$ can be enumerated, and a search through
both lists gives approximations of $`p_c`$ (`ComputableRealOn.of_rePred` of
`ComputableAnalysis`). $`\square`$

This is a statement of principle: the second certificate can hold only for $`n > C`$.

*Source:* Theorems 9.13 and 9.15 of the catalog. The choice of a flat scale and the use of
quarter-faces and blocks follow Y. Feng, *Polynomial decay of the one-arm probability for critical
percolation in dimensions three and higher*, arXiv:2612.24674, Sections 3 and 4; there they are
applied near $`p_c`$ and for another purpose.

*Literature on the critical point.* That $`\theta(p_c) = 0`$ was proved for $`d = 2`$ by Harris (1960)
and Kesten (1980), for large $`d`$ by Hara and Slade (1990), for all $`d \ge 11`$ by Fitzner and van
der Hofstad (2017), and for $`3 \le d \le 10`$ first in 2026. The polynomial decay in Part 3, with an
unspecified exponent, is Theorem 1 of Feng's paper for $`d \ge 3`$; for $`d = 2`$ it is classical.
Independently, Theorem 1.1 of D. Demin, *Polynomial one-arm decay and the correlation length in
Bernoulli percolation*, preprint, 2026, doi:10.5281/zenodo.25143777, treats all $`p`$ at once for
$`d \ge 3`$: it contains Part 3 and a certificate as in Part 2, with a better bound than Part 1. The
deduction of Parts 2–4 from Part 1 is short, and no novelty is claimed for it. The companion monograph *Monotone Functions of Independent Bits* (Chapters 26–31) gives the references and the history.

### 12.16 The headline statements

Modules `Lattice/Statements` and `Lattice/Main`. As in §5.5, each proposition is defined in the
module `Statements` and proved in the module `Main` under the same name with a lower-case first
letter.

| Proposition | Content | Proved from | Section |
|---|---|---|---|
| `SharpPhaseTransition` | for $`d \ge 1`$: $`\pi_p(n) \le e^{-cn}`$ with some $`c = c(p) > 0`$ for $`p < p_c`$, and $`\theta(p) \ge \tfrac{p - p_c}{p (1 - p_c)}`$ for $`p \ge p_c`$ if $`p_c < 1`$; $`\tfrac{1}{2d - 1} \le p_c \le \tfrac{39}{40}`$ for $`d \ge 2`$ | `exists_armProb_le_exp`, `div_le_percProb`, `one_div_le_criticalBias`, `criticalBias_le` | §12.3, §12.4, §12.9 |
| `ContinuousPhaseTransition` | for $`d \ge 2`$ there are natural numbers $`A \ge 1`$ and $`C`$ such that $`n\, \pi_p(n)^A \le C`$ or $`\pi_p(n)^{dA} \le C\, \theta(p)`$ for all $`p \in [0, 1]`$ and all $`n`$; $`p > p_c`$ holds exactly when $`n\, \pi_p(n)^A > C`$ for some $`n`$; $`\pi_{p_c}(n) \le (C / n)^{1/A}`$ for $`n \ge 1`$; $`\theta(p_c) = 0`$, and $`\theta`$ is continuous at $`p_c`$ | `exists_mul_armProb_pow_le_or_armProb_pow_le`, `exists_lt_mul_armProb_pow`, `criticalBias_lt_of_armConst_lt`, `percProb_criticalBias_eq_zero`, `continuousAt_percProb_criticalBias` | §12.15 |
| `NearestNeighbourMaximum` | bonds in the direction $`j`$ with the bias $`q_j < 1`$, and $`q_i > 0`$: $`P(0 \leftrightarrow e_i) \ge P(0 \leftrightarrow x) + \tfrac{q_i}{1 - q_i} \prod_j (1 - q_j)^4`$ if $`x_i \ne 0`$ and $`x \ne \pm e_i`$ | `connProb_add_le_connProb_step` | §12.8 |
| `UniformSubcriticalEstimates` | for $`0 < p < p_c`$, with constants that depend on $`p`$ only through $`B`$: the logarithmic correction to the rate of decay, and the smoothness of the tilted two-point function | `neg_log_twoPoint_sub_decayRate_le`, `abs_fwdDiff_iter_tilted_twoPoint_le` | §12.6, §12.13 |
| `OrnsteinZernikeAxis` | for $`d \ge 2`$ and $`0 < p < p_c`$ there are $`A, V > 0`$ and $`C`$ such that $`n^{(d - 1)/2} e^{\lambda n}\, \tau_p(0, n e_i + y)`$ differs from $`A\, e^{-\lvert y \rvert^2 / (2Vn)}`$ by at most $`\tfrac Cn`$, for all $`i`$, all $`n \ge 1`$, and all $`y`$ with $`y_i = 0`$ | `exists_abs_twoPoint_sub_le` | §12.14 |
| `OrnsteinZernikeAllDirections` | all directions, analytic decay norm, strict convexity and two homogeneous amplitudes | `ornsteinZernike_allDirections` | §12.14a |
| `Lattice.computableRealOn_criticalBias` | computability of $`p_c(d)`$ | finite-scale phase tests | §12.15 |
| `PhaseByPairInequalities` | for $`d \ge 2`$: $`p = 0`$ or $`p \ge p_c`$ holds exactly when at every placement of the sites $`x, y, U_0, \dots, U_m`$ there is some $`j < m`$, which may depend on the placement, with $`c\, \rho^a\, T_j^b \le \tau_p(U_0, U_m)`$ | `forall_exists_chainBound_le_iff` | §12.15 |

For $`d = 1`$ we have $`p_c = 1`$, and the bound for $`\theta(p)`$ in `SharpPhaseTransition` has no
content: the quotient is $`0/0`$, which is $`0`$ in Lean. `NearestNeighbourMaximum` compares $`e_i`$ only
with sites $`x`$ that have $`x_i \ne 0`$. The gap is positive, because $`0 < q_i`$ and all $`q_j < 1`$; for
equal biases this means $`0 < p < 1`$. The headline statements on undecidability on the lattice are in
§§10.12–10.18. The bounded-rank path comparison is in §5.6.
