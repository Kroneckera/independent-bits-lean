# Reading Guide: Tarski

Suppose a point $`x`$ belongs to a set precisely when some $`y`$ satisfies a finite Boolean
combination of polynomial equations and inequalities in $`x,y`$. Can we describe the set by
polynomial tests on $`x`$ alone, with the same coefficients? Tarski proves that we can, over
any real closed ordered field. One algorithm eliminates quantifiers in all these fields.

Two further questions concern witnesses. A nonempty semialgebraic set over the rationals in
real space contains a point with algebraic coordinates. For an inconsistent system, the
Positivstellensatz gives a polynomial identity that certifies inconsistency.

## 1. Where to start

| Section | Subject | Main theorems |
|---|---|---|
| 1 | Statements and checks | — |
| 2 | From one unknown to projection | `Tarski.TermPoly.spec_solvable` |
| 3 | Boolean operations and basic sets | `IsSemialgebraicIn.exists_eq_biUnion_basicSet` |
| 4 | Division without changing Sturm signs | `Polynomial.mod_eq_of_pseudoDivision`, `Polynomial.sturmSignVariations_C_mul_C_mul` |
| 5 | Counting roots subject to inequalities | `Polynomial.sum_tarskiQueryOn_subsetProducts` |
| 6 | Where to sample strict inequalities | `Polynomial.exists_forall_pos_iff` |
| 7 | Projections and polynomial images | `Tarski.tarskiSeidenbergRealClosed`, `Tarski.tarskiSeidenberg` |
| 8 | Algebraic witnesses | `Tarski.existsAlgebraicPoint` |
| 9 | Intermediate values, Rolle and Sturm–Tarski | `IsRealClosed.exists_mem_Ioo_isRoot_derivative`, `IsRealClosed.tarskiQueryOn_univ_eq_sturmSignVariations_sub` |
| 10 | Elimination, decidability and transfer | `Tarski.effectiveQE`, `Tarski.realTheoryDecidable`, `Tarski.realClosedTransfer` |
| 11 | Infeasibility certificates | `Tarski.positivstellensatz` |
| 12 | Mathematical sources | — |

**How to read.** For geometry, read §§3, 7 and 8 and take elimination in §10.1 as given.
For the algorithm, follow §§4–6 and §10. Section 9 supplies the field theory independently
of the algorithm. Section 11 uses §10 for transfer with parameters, not the algebraic-point
theorem. Paths are relative to `src/Tarski/`.

**Trust base.** `RealAlgebraicGeometry/Semialgebraic/Defs.lean` defines the sets;
`ModelTheory/Formula/Defs.lean` fixes syntax, truth and the natural-number coding.
`Statements.lean` and `StatementsRealClosed.lean` state the two real and five general or
logical results. `TarskiChallenge.lean` imports just these two statement modules and gives
Comparator the seven targets without their proofs. `scripts/PrintAxioms.lean` checks the
proved declarations; `comparator.json` specifies the comparison with the targets and the
allowed axioms: propositional extensionality, classical choice and quotient soundness.

## 2. The route from one unknown to projection

Projection asks whether a fibre is nonempty. After the other coordinates have been fixed,
the question is about one polynomial variable. For instance, the projection of
$`y^2=x`$ is given by $`x\ge 0`$: in a real closed ordered field the nonnegative elements
are exactly the squares.

**One-variable test (`Tarski.TermPoly.spec_solvable`).** Let $`K`$ be a real closed ordered
field. Fix values in $`K`$ for the parameters of two finite lists of univariate polynomials
with term coefficients (§10.2). At least one case of the test applies, and every applicable
case answers yes exactly when

```math
\exists y\in K,\qquad e_i(y)=0\ \text{for all }i,\qquad q_j(y)>0\ \text{for all }j.
```

*Proof.* Replace the equations by $`E=\sum_i e_i^2=0`$
(`Tarski.TermPoly.eval_sumSq_eval_eq_zero_iff`). The next question is whether $`E`$ is the
zero **polynomial**, not whether it has a zero.

1. If $`E\ne 0`$, count its distinct roots at which all the inequalities hold (§5). The
   count requires only sign variations of polynomial remainder sequences (§§4 and 9).
2. If $`E=0`$, the equations impose no condition. Test the two ends of the line and the
   roots of the derivative of the product of the $`q_j`$ (§6). This includes an empty list
   of equations.
3. Leave the parameters free. Each decision about a leading coefficient becomes a formula
   in the parameters. The disjunction of the successful cases answers the original question
   without $`y`$ (`Tarski.Branch.holds_toFormula`).

Only the all-positive sign pattern is needed. The algorithm neither reconstructs a matrix
of sign counts nor computes subresultants. The primitive recursion proof in §10 gives no
size estimate for the resulting formula.

## 3. Semialgebraic sets and their normal form

What polynomial tests are allowed, and how many equations must be kept at once? Let
$`R,K`$ be commutative rings with a ring map $`R\to K`$. Evaluate coefficients through this
map. For now $`K`$ needs only a relation $`<`$.

An $`R`$-semialgebraic set (`IsSemialgebraicIn`) in $`K^n`$ is built by complements and
finite intersections from sets of the forms

```math
\{x:p(x)=0\},\qquad \{x:0<p(x)\},\qquad p\in R[X_1,\ldots,X_n].
```

For $`K=\mathbb R`$ the predicate is `IsSemialgebraic`. Finite unions follow by De Morgan's
law (`IsSemialgebraicIn.iUnion`). Polynomial substitution preserves both kinds of atom,
hence preserves semialgebraicity under inverse images (`IsSemialgebraicIn.preimage_aeval`).
Coordinate substitutions are a special case (`IsSemialgebraicIn.preimage_comp`). If the
coefficient map factors through a commutative ring $`S`$, we may use coefficients in $`S`$
(`IsSemialgebraicIn.of_isScalarTower`).

**Normal form (`IsSemialgebraicIn.exists_eq_biUnion_basicSet`).** Suppose now that $`K`$ is
a linearly ordered commutative ring with strict order compatible with ring operations.
Every $`R`$-semialgebraic set is a finite union of *basic sets* (`MvPolynomial.basicSet`):

```math
S=\bigcup_{i=1}^m B(e_i,Q_i),\qquad
B(e,Q)=\{x\in K^n:e(x)=0,\ \forall q\in Q,\ q(x)>0\}.
```

All polynomials have coefficients in $`R`$. Each $`Q_i`$ is a finite list. The zero equation
allows a list of inequalities alone; an empty union represents the empty set.

*Proof.* Each basic set is semialgebraic (`MvPolynomial.isSemialgebraicIn_basicSet`).
For the converse, start with the two atoms. Intersect two basic sets by concatenating the
lists and replacing the equations by $`e^2+(e')^2=0`$ (`MvPolynomial.basicSet_inter_basicSet`).
To complement one basic set, either $`e`$ or $`-e`$ is positive, or some $`q`$ vanishes or is
negative (`MvPolynomial.exists_compl_basicSet_eq_biUnion`). Distribute intersections over
unions (`MvPolynomial.exists_inter_biUnion_basicSet`) and apply De Morgan's law
(`MvPolynomial.exists_compl_biUnion_basicSet`). These are the two induction steps in
`RealAlgebraicGeometry/Semialgebraic/Basic.lean`.

## 4. Pseudo-remainders and Sturm sequences

Division by a leading coefficient is inconvenient when the coefficient still contains
parameters. Multiplication by an even power of it will suffice.

**Pseudo-division (`Polynomial.mod_eq_of_pseudoDivision`).** Over a field, take
$`A,B,q,r\in K[X]`$, $`c\in K\setminus\{0\}`$ and $`k\in\mathbb N`$. Then

```math
c^kA=qB+r,\quad \deg r<\deg B
\quad\Longrightarrow\quad A\bmod B=c^{-k}r.
```

*Proof.* Divide the identity by $`c^k`$. The degree bound still holds, so uniqueness of the
remainder identifies the last term. For an ordered field and even $`k`$, the multiplier is
positive. An odd power of a negative coefficient would reverse signs.

**Sturm variations (`Polynomial.sturmSignVariations_eq_add`).** Over an ordered field let
$`V_\sigma(p,q)`$ count sign changes in the Sturm sequence starting with $`p,q`$ under a
sign function $`\sigma`$ that vanishes exactly on the zero polynomial. For $`p,q\ne 0`$,

```math
V_\sigma(p,q)=\mathbf 1_{\sigma(p)\ne\sigma(q)}+V_\sigma(q,-(p\bmod q)).
```

Either zero argument gives zero variations (`Polynomial.sturmSignVariations_zero_left`,
`Polynomial.sturmSignVariations_zero_right`).

*Proof.* Separate the first comparison from the rest of the sequence. If positive scaling
preserves $`\sigma`$, it preserves the entire sign list: for $`a,b>0`$ the next remainder is
$`(ap)\bmod(bq)=a(p\bmod q)`$ (`Polynomial.C_mul_mod_C_mul`). Induction gives
`Polynomial.sturmSeq_map_C_mul_C_mul`, hence `Polynomial.sturmSignVariations_C_mul_C_mul`.
The two signs used below are zero on the zero polynomial and otherwise are

```math
\sigma_+(p)=\mathrm{sgn}(\mathrm{lc}(p)),\qquad
\sigma_-(p)=\mathrm{sgn}((-1)^{\deg p}\mathrm{lc}(p)).
```

They are the signs far to the right and left. Positive factors preserve both
(`Polynomial.sign_leadingCoeff_C_mul`, `Polynomial.sign_neg_one_pow_mul_leadingCoeff_C_mul`).

## 5. Sign determination at roots

We want the number of roots at which *every* inequality holds. One linear combination of
Tarski queries isolates that number.

For $`E,Q\in K[X]`$ over an ordered field, let $`Z(E)`$ be the finite set of distinct roots,
with $`Z(0)=\varnothing`$ by the polynomial root-list convention. The *Tarski query* on the
whole field is $`\mathrm{TaQ}(E,Q)=\sum_{z\in Z(E)}\mathrm{sgn}(Q(z))`$. For a list
$`q_1,\dots,q_m`$, put $`I=\{1,\dots,m\}`$. The list `Polynomial.subsetProducts` has one
entry $`Q_S=\prod_{i\in S}q_i\prod_{i\in I\setminus S}q_i^2`$ per subset of positions.
Repeated polynomials keep their separate positions.

**Theorem (`Polynomial.sum_tarskiQueryOn_subsetProducts`).** For all such polynomials,

```math
\sum_{S\subseteq I}\mathrm{TaQ}(E,Q_S)
=2^m\,\#\{z\in Z(E):\forall i\in I,\ q_i(z)>0\}.
```

*Proof.* At a fixed $`z`$ write $`s_i=\mathrm{sgn}(q_i(z))`$. The sum over subsets expands
$`\prod_i(s_i+s_i^2)`$. Each factor is $`2`$ for a positive value and $`0`$ otherwise
(`Polynomial.sum_sign_eval_subsetProducts`). Sum over the roots and exchange the finite
sums. With no inequalities the only product is $`1`$ and the query counts distinct roots.

Thus the sum is positive exactly when $`E\ne 0`$ and there is a root satisfying the tests
(`Polynomial.exists_isRoot_forall_pos_iff`). For an identically zero equation this count
cannot answer the feasibility question. That is the reason for §6.

## 6. Sample points by Rolle's theorem

Where should we test strict inequalities if there is no equation? Between successive roots
of the product, the signs cannot change. Its derivative supplies a point in each bounded gap.

**Theorem (`Polynomial.exists_forall_pos_iff`).** Let $`(q_i)_{i\in I}`$ be a finite family
over a real closed ordered field $`K`$. Put $`P=\prod_i q_i`$ and $`D=P'`$. With §4's signs,

```math
\begin{aligned}
\exists y\in K,\ \forall i,\ q_i(y)>0
\quad\Longleftrightarrow\quad & (D\ne 0\ \land\ \exists z\in K,\ D(z)=0\ \land\ \forall i,\ q_i(z)>0)\\
&{}\lor (\forall i,\ \sigma_+(q_i)=1)\ \lor (\forall i,\ \sigma_-(q_i)=1).
\end{aligned}
```

*Proof.* At a solution $`y`$, the product is nonzero. Take the nearest roots on either side
if they exist (`Polynomial.exists_greatest_root_below`, `Polynomial.exists_least_root_above`).
Between two such roots Rolle gives a zero of $`D`$ (`IsRealClosed.exists_mem_Ioo_isRoot_derivative`);
the product is nonconstant and the field has characteristic zero. No factor vanishes in
the gap, so its sign at the new point is its sign at $`y`$
(`IsRealClosed.sign_eval_eq_of_forall_ne_zero`).

If there is no root to the right, each leading coefficient is positive
(`Polynomial.leadingCoeff_pos_of_eval_pos_of_roots_le`). On the left the degree parity
enters (`Polynomial.neg_one_pow_mul_leadingCoeff_pos_of_eval_pos_of_roots_ge`). Conversely,
one can choose a common point beyond all roots on the indicated side
(`Polynomial.exists_eval_pos_of_forall_leadingCoeff_pos` and
`Polynomial.exists_eval_pos_of_forall_neg_one_pow_mul_leadingCoeff_pos`).

The two end tests still work for constant polynomials and for the empty family. A zero
factor defeats all three alternatives. The list version used by the algorithm is
`Polynomial.exists_forall_mem_pos_iff`.

## 7. The projection theorem

The coefficient ring must survive projection. The key is to treat its finitely many
coefficients as free parameters, not as new constants in the language.

### 7.1 Formulas with parameters

Terms (`Tarski.Term`) are built from numbered variables, integers, sums and products.
Formulas (`Tarski.Formula`) use $`t=0`$, $`0<t`$, negation, conjunction and existential
quantification. An environment $`u:\mathbb N\to K`$ supplies values for variables
(`Tarski.Term.eval`, `Tarski.Formula.Holds`). A quantifier binds variable zero and shifts
the old variables up one place (`Tarski.consEnv`). A quantifier-free formula
(`Tarski.Formula.IsQF`) has no such binder.

**Theorem (`isSemialgebraicIn_iff_exists_isQF`).** Let $`\iota:R\to K`$ be as in §3. Write
$`x\mathbin{\|}u`$ for the environment with the $`n`$ coordinates of $`x`$ first and $`u`$
after them (`Tarski.joinEnv`). Then $`S\subseteq K^n`$ is $`R`$-semialgebraic exactly when
there are a quantifier-free $`\varphi`$ and a sequence $`c:\mathbb N\to R`$ such that

```math
S=\{x\in K^n:K\models\varphi[x\mathbin{\|}(\iota\circ c)]\}.
```

*Proof.* Evaluate a term first at indeterminates and constant polynomials. Evaluation at
$`x`$ recovers its value in $`K`$ (`Tarski.Term.eval_joinEnv_algebraMap`), so induction on
formulas gives `IsSemialgebraicIn.setOf_holds`. Conversely, number the finitely many
coefficients in a description of $`S`$. Replace each coefficient by its parameter variable
(`Tarski.Term.ofMvPolynomial`). Substitution recovers the polynomial value
(`Tarski.Term.eval_ofMvPolynomial_algebraMap`). Complements and intersections become
negations and conjunctions (`IsSemialgebraicIn.exists_isQF_eq_setOf_holds`).

### 7.2 Forgetting coordinates

**Tarski–Seidenberg (`Tarski.tarskiSeidenbergRealClosed`).** For any real closed ordered
field $`K`$, commutative ring $`R`$ with a ring map to $`K`$, and $`n\ge 0`$, if
$`S\subseteq K^{n+1}`$ is $`R`$-semialgebraic, then so is

```math
\pi(S)=\{x\in K^n:\exists y\in K,\ (x,y)\in S\}.
```

*Proof.* First forget the **first** coordinate. Prepending its value to the environment
leaves the coefficient sequence in place (`Tarski.consEnv_joinEnv`). The projected set
therefore satisfies the existential formula of §7.1. Eliminate its quantifier by
`Tarski.Formula.isQF_qe` and `Tarski.Formula.holds_qe` (§10) and apply §7.1 in reverse
(`IsSemialgebraicIn.image_tail`). A cyclic permutation reduces the last coordinate to the
first (`IsSemialgebraicIn.image_init_eq_image_tail_preimage`); §3 handles its inverse image.
This proves `IsSemialgebraicIn.image_init`. The map $`R\to K`$ need not be injective.

**Real projection (`Tarski.tarskiSeidenberg`).** For a commutative ring $`R`$ with a map to
$`\mathbb R`$, every $`n\ge 0`$ and every $`R`$-semialgebraic $`S\subseteq\mathbb R^{n+1}`$,

```math
\{x\in\mathbb R^n:\exists y\in\mathbb R,\ (x,y)\in S\}
\quad\text{is }R\text{-semialgebraic}.
```

*Proof.* Apply `IsSemialgebraicIn.image_init` to the real closed field $`\mathbb R`$.
When $`n=0`$, the image of a nonempty set consists of the empty tuple. The empty set
projects to the empty set.

Iteration forgets any final block (`IsSemialgebraicIn.image_castAdd`). For a polynomial
map $`F:K^n\to K^m`$ over $`R`$, project the graph $`\{(F(x),x):x\in S\}`$ onto its first
$`m`$ coordinates (`IsSemialgebraicIn.image_aeval`).

### 7.3 Frontiers and finite coordinate sets

**Theorem (`IsSemialgebraic.exists_frontier_subset`).** For every $`R`$-semialgebraic
$`S\subseteq\mathbb R^n`$ as above, some real polynomial satisfies

```math
P\ne 0,\qquad \partial S\subseteq\{x:P(x)=0\}.
```

*Proof.* Pass to real coefficients first: a nonzero polynomial over $`R`$ could map to
zero. Ignore identically zero tests. Off each remaining zero set the sign is locally
constant. Complements keep the same polynomial and intersections multiply the two
polynomials (`IsSemialgebraic.exists_eventually_mem_iff`). Local constancy of membership
excludes a frontier point.

For a finite coordinate set $`I`$, `IsSemialgebraicSet` asks for a numbering that makes the
set semialgebraic. Any numbering works (`isSemialgebraicSet_iff_of_equiv`). Projection of
a block gives `IsSemialgebraicSet.setOf_exists_sumElim`. Two projections and complements
express $`\forall\varepsilon>0,\ \exists t\in(0,\varepsilon),\ (x,t)\in A`$ for a
semialgebraic $`A\subseteq\mathbb R^I\times\mathbb R`$
(`IsSemialgebraicSet.setOf_frequently_nhdsGT_zero`).

On the line an infinite semialgebraic set has nonempty interior: otherwise the frontier
polynomial would have infinitely many roots (`IsSemialgebraicSet.nonempty_interior_of_infinite`).
Thus countable semialgebraic sets are finite (`IsSemialgebraicSet.finite_of_countable`);
$`\{1/k:k\in\mathbb N,\ k>0\}`$ is not semialgebraic even over the reals
(`not_isSemialgebraicSet_inv_natCast`).

## 8. Algebraic points

Projection also lets us choose the coordinates of a witness one at a time. After the
first choice the coefficients need no longer be rational.

**Theorem (`Tarski.existsAlgebraicPoint`).** For every $`n\ge 0`$ and every nonempty
$`\mathbb Q`$-semialgebraic $`S\subseteq\mathbb R^n`$,

```math
\exists x\in S,\qquad \forall i,\ x_i\text{ is algebraic over }\mathbb Q.
```

*Proof.* Induct on $`n`$ (`IsSemialgebraic.exists_mem_forall_isAlgebraic`). In dimension
zero there are no coordinates to check. Otherwise project away the last coordinate by §7.2
and choose an algebraic tuple $`a`$ in the nonempty projection by induction.

The fibre $`\{y:(a,y)\in S\}`$ is semialgebraic over the field of real algebraic numbers
(`IsSemialgebraicIn.fibre_snoc`). Choose a nonempty basic set in the fibre by §3. If its
equation is a nonzero polynomial, each root is algebraic over the coefficient field and
hence over $`\mathbb Q`$. If it vanishes identically, only strict inequalities remain;
the resulting nonempty open set contains a rational point
(`IsSemialgebraicIn.exists_mem_isAlgebraic_of_fin_one`). Append the chosen coordinate.
The equation $`x^2=2`$ illustrates why a rational point need not suffice.

## 9. Polynomials over a real closed field

The arguments in §§5–6 use signs between roots, not completeness of the real line. Here
$`K`$ is an ordered field in which nonnegative elements are squares and every polynomial
of odd degree has a root. The proofs are in `FieldTheory/IsRealClosed/`.

### 9.1 Factorization and intermediate values

**Theorem (`IsRealClosed.natDegree_le_two_of_irreducible`).** For $`p\in K[X]`$,

```math
p\text{ irreducible}\quad\Longrightarrow\quad \deg p\le 2.
```

*Proof.* A finite extension of odd degree is trivial: a primitive element's minimal
polynomial has a root in $`K`$ (`IsRealClosed.finrank_eq_one_of_odd`). The fixed field of
a Sylow $`2`$-subgroup therefore shows that a finite Galois extension has degree a power of
$`2`$ (`IsRealClosed.exists_finrank_eq_two_pow`).

Adjoin $`i`$ with $`i^2=-1`$. Every $`a+bi`$ is a square: solve $`c^2-d^2=a`$ and
$`2cd=b`$ (`IsRealClosed.exists_sq_sub_sq_eq_and_two_mul_mul_eq`,
`IsRealClosed.isSquare_of_mem_adjoin`). Thus $`K(i)`$ has no quadratic extension
(`finrank_ne_two_of_forall_isSquare`). A nontrivial finite Galois extension of $`K(i)`$
inside a finite Galois extension of $`K`$ would give one by an index-two subgroup.
Consequently the splitting field of $`p(X)(X^2+1)`$ has degree two over $`K`$
(`IsRealClosed.finrank_eq_two_of_isGalois`), which bounds the degree of a root of $`p`$.

**Intermediate values (`IsRealClosed.exists_mem_Icc_isRoot`).** For $`a\le b`$ in $`K`$
and $`p\in K[X]`$,

```math
p(a)\le 0\le p(b)\quad\Longrightarrow\quad \exists c\in[a,b],\ p(c)=0.
```

*Proof.* For nonzero $`p`$ the monic irreducible quadratics are positive everywhere.
Thus $`\mathrm{sgn}(p(x))=\mathrm{sgn}(\mathrm{lc}(p))\prod_r\mathrm{sgn}(x-r)`$,
now with **multiplicities** (`IsRealClosed.sign_eval_eq_sign_leadingCoeff_mul`). Without
a root on the interval the two endpoint signs agree (`IsRealClosed.sign_eval_eq_of_forall_ne_zero`).
A zero endpoint value already gives the desired root.

### 9.2 Rolle without limits

**Rolle's theorem (`IsRealClosed.exists_mem_Ioo_isRoot_derivative`).** For $`p\in K[X]`$,

```math
a<b,\quad p(a)=p(b)=0\quad\Longrightarrow\quad \exists c\in(a,b),\ p'(c)=0.
```

*Proof.* The zero polynomial needs only a midpoint. Otherwise pass to consecutive roots
and write $`p=(X-a)^m(X-b)^nq`$ with $`m,n>0`$ and $`q`$ nonvanishing on $`[a,b]`$.
After removing $`(X-a)^{m-1}(X-b)^{n-1}`$ from the derivative, the remaining factor is

```math
m(X-b)q+n(X-a)q+(X-a)(X-b)q'.
```

Its values at the endpoints have opposite signs since $`q(a),q(b)`$ have the same sign.
Apply §9.1 to this factor or its negative. The strict signs put the root in the interior.

### 9.3 The Sturm–Tarski identity

**Theorem (`IsRealClosed.tarskiQueryOn_univ_eq_sturmSignVariations_sub`).** For all
$`p,q\in K[X]`$, with the conventions of §§4–5,

```math
\mathrm{TaQ}(p,q)=V_{\sigma_-}(p,p'q)-V_{\sigma_+}(p,p'q).
```

*Proof.* The Cauchy index counts signed jumps across poles. For $`a\le b`$ with
$`p(a)p(b)\ne0`$, twice the index of $`1/p`$ is $`\mathrm{sgn}(p(b))-\mathrm{sgn}(p(a))`$:
split at a root and induct on the degree (`IsRealClosed.two_mul_cauchyIndex_inv_toRatFunc`).
Reciprocity for a quotient and its inverse
(`IsRealClosed.two_mul_cauchyIndex_div_add_cauchyIndex_div`) turns Euclidean division into
the variation recurrence. For $`a<b`$ the drop in variations is the index of $`q/p`$
(`IsRealClosed.signVariations_sturmSeq_sub_eq_cauchyIndex`).

Replace the numerator by $`p'q`$. Each distinct root contributes the sign of $`q`$ there,
even at a multiple root (`IsRealClosed.tarskiQueryOn_Ioo_eq_sturmSignVariations_sub`).
Move the endpoints beyond the roots to obtain the displayed identity. With $`q=1`$ this
counts roots (`IsRealClosed.card_roots_univ_eq_sturmSignVariations_sub`).

## 10. Effective quantifier elimination and decidability

How can the univariate test of §2 run before the parameters have values? Its output records
which sign assumptions led to each answer. The assumptions themselves are quantifier-free.

### 10.1 One algorithm for all fields

**Effective quantifier elimination (`Tarski.effectiveQE`).** There exists a computable map
$`Q`$ on the formulas of §7.1 such that for every formula $`\varphi`$, every real closed
ordered field $`K`$ and every environment $`u:\mathbb N\to K`$,

```math
Q(\varphi)\text{ is quantifier-free},\qquad
K\models Q(\varphi)[u]\quad\Longleftrightarrow\quad K\models\varphi[u].
```

*Proof.* Work from the innermost quantifier out. For a quantifier-free body compute
disjunctive normal forms for both it and its negation (`Tarski.Formula.holds_iff_dnf`).
For example, $`t\ne0`$ becomes $`t>0\lor -t>0`$, while $`\neg(t>0)`$ becomes
$`t=0\lor -t>0`$. This leaves a finite disjunction of systems as in §2. Existential
quantification distributes over this disjunction. Replace each system by the formula of
its successful cases (§§10.2–10.3). This eliminates one binder (`Tarski.Formula.holds_elimEx`).

Structural recursion gives `Tarski.Formula.qe`; `Tarski.Formula.isQF_qe` and
`Tarski.Formula.holds_qe` prove the two conclusions. The construction is even primitive
recursive (`Tarski.Formula.primrec_qe`). The code residues modulo $`4`$ for terms and $`5`$
for formulas specify the constructor; the quotients encode its arguments. Recursive
subexpressions have smaller codes. Strong recursion on codes therefore implements the two
folds (`Tarski.Term.primrec_fold`, `Tarski.Formula.primrec_fold`) with the integer and list
operations of ComputableAnalysis.

### 10.2 Parameters and guards

A list $`[t_0,\dots,t_d]`$ of terms (`Tarski.TermPoly`) denotes
$`\sum_{j=0}^d t_j(u)X^j`$ (`Tarski.TermPoly.eval`). Read variable zero as $`X`$ and lower
all other indices by one (`Tarski.Term.toTermPoly`). Evaluation at $`y`$ then agrees with
the original term under the environment obtained by prepending $`y`$
(`Tarski.Term.eval_toTermPoly`). Products and derivatives commute with evaluation
(`Tarski.TermPoly.eval_mul`, `Tarski.TermPoly.eval_derivative`).

A *branch* (`Tarski.Branch`) is a list of pairs $`(\gamma,v)`$ of a guard and a result.
For a fixed environment its specification (`Tarski.Branch.Spec`) is

```math
(\exists (\gamma,v)\text{ in the list},\ K\models\gamma[u])\quad\land\quad
(\forall (\gamma,v)\text{ in the list},\ K\models\gamma[u]\Rightarrow P(v)).
```

It requires coverage and correctness, not uniqueness. Nested cases conjoin their guards
(`Tarski.Branch.Spec.bind`). For Boolean results, `Tarski.Branch.toFormula` keeps the
disjunction of the successful guards. The sign test (`Tarski.Branch.sign`) splits into
$`t=0`$, $`t>0`$ and $`-t>0`$. The zero test alone suffices to discard vanishing high
coefficients (`Tarski.TermPoly.spec_normalize`). The result is empty or its last entry
really is the leading coefficient (`Tarski.TermPoly.leadingCoeff_eval`).

### 10.3 A bounded Sturm computation

**Theorem (`Tarski.TermPoly.spec_taq`).** For any two term lists and any environment in a
real closed ordered field, write $`p,q`$ for their evaluated polynomials. The symbolic query
has an applicable case, and every applicable case returns

```math
v_--v_+=\mathrm{TaQ}(p,q),\qquad v_\pm=V_{\sigma_\pm}(p,p'q).
```

*Proof.* Start the two counters at zero with the lists for $`p,p'q`$.

1. Normalize the current pair $`A,B`$. If either list is empty, stop. Otherwise compare the
   leading signs at both ends (§4), with the degree parity supplied by `Tarski.TermPoly.negInfSign_eq`.
2. For list lengths $`a,b`$, perform $`\max(0,a+1-b)`$ pseudo-division steps. Each step
   cancels the highest entry (`Tarski.TermPoly.premStep`). If the number of steps is odd,
   multiply once more by the leading coefficient of $`B`$. The result is a positive multiple
   of the remainder (`Tarski.TermPoly.eval_premEven`).
3. Continue with $`B`$ and the negative of that result. By §4 each counter plus the variations
   still to come is invariant (`Tarski.TermPoly.spec_sturmStep`). The new second list has
   length less than $`b`$ (`Tarski.TermPoly.length_premEven`), so $`\max(a,b+1)`$ decreases.
   The initial bound suffices (`Tarski.TermPoly.spec_sturmVariations`). Subtract as in §9.3.

The subset products commute with evaluation (`Tarski.TermPoly.map_eval_subsetProducts`),
so `Tarski.TermPoly.spec_taqSum` gives the integer in §5. When the equation vanishes,
`Tarski.TermPoly.spec_infSigns` supplies the other two alternatives of §6. This proves the
test in §2; `Tarski.TermPoly.isQF_solvable` ensures that all its guards are quantifier-free.

### 10.4 Truth and transfer

**Decidability (`Tarski.realTheoryDecidable`).** There is a total algorithm $`D`$ on
ordered-ring formulas with or without free variables such that

```math
D(\varphi)=1\quad\Longleftrightarrow\quad
\forall u:\mathbb N\to\mathbb R,\ \mathbb R\models\varphi[u].
```

*Proof.* Universally quantify all indices below `Tarski.Formula.varBound`. Truth of this
closure at any environment is validity of the original formula (`Tarski.Formula.holds_closure`).
Eliminate its quantifiers and use the zero environment. There each term is the image of
its integer value (`Tarski.Term.eval_zero_eq_intCast`), so integer comparisons suffice
(`Tarski.Formula.holds_zero_iff_decideAtZero`). The test `Tarski.Formula.decideAtZero` is
primitive recursive (`Tarski.Formula.primrec_decideAtZero`). No real input is compared.

**Transfer (`Tarski.realClosedTransfer`).** For every real closed ordered field $`K`$ and
every ordered-ring formula $`\varphi`$,

```math
(\forall u:\mathbb N\to K,\ K\models\varphi[u])\quad\Longleftrightarrow\quad
(\forall v:\mathbb N\to\mathbb R,\ \mathbb R\models\varphi[v]).
```

*Proof.* `Tarski.Formula.forall_holds_iff_decideAtZero` identifies each side with the
same integer test. This compares validity, not arbitrary assignments in two fields.
For corresponding parameters under an ordered embedding, §11.4 uses a different statement.

## 11. The Positivstellensatz

An inconsistent polynomial system has a certificate that can be checked by a polynomial
identity. The proof of existence goes in the other direction: without an identity it
constructs a solution, first in an extension and then in the original field.

### 11.1 The certificate

Let $`K`$ be a real closed ordered field, $`n\ge 0`$, $`A=K[X_1,\dots,X_n]`$, and
$`F,G,H\subseteq A`$ finite. Let $`T(F)`$ be the subsemiring generated by all squares and
$`F`$, and $`(H)`$ the ideal generated by $`H`$. Write $`d=\prod_{g\in G}g`$. The solution set is

```math
S=\{x\in K^n:\forall f\in F,\ f(x)\ge0;\quad
\forall g\in G,\ g(x)\ne0;\quad \forall h\in H,\ h(x)=0\}.
```

**Krivine–Stengle Positivstellensatz (`Tarski.positivstellensatz`).** With these hypotheses,

```math
S=\varnothing\quad\Longleftrightarrow\quad
\exists p\in T(F),\ \exists e\in\mathbb N,\ \exists h\in(H),\qquad
p+\Bigl(\prod_{g\in G}g\Bigr)^{2e}+h=0\quad\text{in }A.
```

The exponent parameter may be zero. In that case, or if $`G=\varnothing`$, the middle
term is $`1`$. The ideal term need not be one of the original equations.

*Proof of sufficiency.* At a solution, polynomials nonnegative there form a subsemiring
containing all squares and $`F`$. Thus $`p(x)\ge0`$, $`d(x)^{2e}>0`$ and $`h(x)=0`$, a
contradiction (`Tarski.not_exists_of_certificate`). This direction needs only a linearly
ordered commutative ring with strict order compatible with ring operations.

### 11.2 From failure of the identity to an ordering

A *cone* is a subsemiring containing all squares. An *ordering* is a cone $`P`$ with
$`P\cup(-P)=A`$ and prime support $`\mathfrak p=P\cap(-P)`$. Start with
$`T(F)+(H)`$ (`Tarski.certCone`). Failure of the certificate says that this cone avoids
$`-d^{2e}`$ for every $`e\ge0`$ (`Tarski.IsConeAvoiding`).

**Theorem (`Tarski.exists_isOrdering_of_not_certificate`).** In any commutative ring,
for finite $`F,G,H`$ with no such certificate, an ordering exists with

```math
F\subseteq P,\qquad G\cap\mathfrak p=\varnothing,\qquad H\subseteq\mathfrak p.
```

*Proof.* Extend the initial cone to a maximal avoiding cone by Zorn's lemma
(`Tarski.exists_le_maximal_isConeAvoiding`). If $`a\notin P`$, the larger cone
$`P+aP`$ (`Tarski.coneAdjoin`) contains some $`-d^{2e}=p+aq`$ with $`p,q\in P`$
(`Tarski.exists_neg_pow_eq_of_notMem`). For $`b\notin P`$ take a second such relation
$`-d^{2j}=r+bs`$ with $`r,s\in P`$. Multiply to get $`(d^{2e}+p)(d^{2j}+r)=abqs`$.
If $`-ab\in P`$, the expanded identity puts $`-d^{2(e+j)}`$ in $`P`$,
a contradiction (`Tarski.neg_mul_notMem_of_maximal`). This gives totality and primality
(`Tarski.isOrdering_of_maximal`). The support excludes $`d`$ (`Tarski.notMem_support_of_maximal`),
hence every factor. It contains both signs of each equation by construction.

### 11.3 Realizing the ordering in a field

**Theorem (`Subsemiring.IsOrdering.exists_ringHom_nonneg_iff`).** For an ordering $`P`$ of
a commutative ring $`A`$, there are an ordered field $`k`$ and a ring map $`\phi:A\to k`$ with

```math
0\le\phi(a)\quad\Longleftrightarrow\quad a\in P.
```

*Proof.* Take $`k=\mathrm{Frac}(A/\mathfrak p)`$. Declare the fractions
$`\phi(a)/\phi(b)`$ with $`\phi(b)\ne0`$ and $`ab\in P`$ nonnegative (`Tarski.residueCone`).
The cone meets its negative only at zero (`Tarski.residueCone_isPointed`) and covers the
field together with its negative (`Tarski.residueCone_isSpanning`). It therefore defines
a linear order (`Subsemiring.toLinearOrder`). For the inverse image, cancel a square:
$`ab^2\in P`$ and $`b\notin\mathfrak p`$ imply $`a\in P`$
(`Subsemiring.IsOrdering.mem_of_mul_mul_self_mem`, `Tarski.map_mem_residueCone_iff`).

**Real closed extension (`Tarski.exists_isRealClosed_extension`).** Every ordered field
$`k`$ admits a strictly increasing ring map into a real closed ordered field $`L`$:

```math
\iota:k\hookrightarrow L,\qquad a<b\ \Longrightarrow\ \iota(a)<\iota(b).
```

*Proof.* Inside an algebraic closure of $`k`$, let $`C(E)`$ consist of finite sums
$`\sum_i c_i z_i^2`$ with $`0\le c_i\in k`$ and $`z_i\in E`$ (`Tarski.RealClosure.cone`).
Choose a maximal intermediate field $`E`$ with $`-1\notin C(E)`$
(`Tarski.RealClosure.exists_maximal_isReal`). Two consequences give real closedness.

1. If $`-a\notin C(E)`$ for $`a\in E`$, then $`a`$ is a square in $`E`$. Otherwise adjoin
   $`\beta`$ with $`\beta^2=a`$. Maximality expresses $`-1`$ as a weighted sum of squares of
   $`u_i+v_i\beta`$. Compare coefficients to get $`-1=s+at`$ with $`s,t\in C(E)`$ and
   $`t\ne0`$. Since $`t^{-1}=t(t^{-1})^2\in C(E)`$, this puts $`-a`$ in the cone
   (`Tarski.RealClosure.exists_sq_eq_of_neg_notMem_cone`). The cone defines the order.
2. If an odd-degree polynomial has no root, adjoin a root of an odd-degree irreducible
   factor. Maximality now makes its minimal polynomial divide $`1+\sum_i c_i r_i^2`$
   (`Tarski.RealClosure.minpoly_dvd_oneAddSumSq`). Reduce the $`r_i`$ modulo the divisor.
   The dividend is nonzero of even degree, so the quotient would be an odd-degree divisor
   of smaller degree. Descent rules this out (`Tarski.not_dvd_oneAddSumSq`).

Thus $`E`$ is real closed (`Tarski.RealClosure.isRealClosed`) and its order extends that
of $`k`$ (`Tarski.RealClosure.strictMono_algebraMap`).

### 11.4 Bringing the solution back

**Transfer with parameters (`Tarski.Formula.holds_comp_ringHom`).** For a strictly increasing
ring map $`\kappa:K\to L`$ between real closed ordered fields, any environment
$`u:\mathbb N\to K`$ and any formula $`\varphi`$,

```math
L\models\varphi[\kappa\circ u]\quad\Longleftrightarrow\quad K\models\varphi[u].
```

*Proof.* Injectivity and preservation and reflection of positivity give the quantifier-free
case (`Tarski.Formula.holds_comp_ringHom_of_isQF`). Apply §10.1 on both sides to the same
formula. Encode the system of §11.1 by `Tarski.systemFormula`, leave its coefficients as
parameters and quantify the coordinates (`Tarski.holds_exN_systemFormula`). Thus solvability
after applying $`\kappa`$ implies solvability over $`K`$ (`Tarski.exists_point_of_exists_point_map`).

*Necessity in §11.1.* Without a certificate, compose the maps of §11.3 to get
$`\psi:A\to L`$. Its kernel is the support of §11.2. The restriction to constants is
strictly increasing: a positive difference in $`K`$ is a nonzero square and the field map
is injective. The tuple $`(\psi(X_1),\dots,\psi(X_n))`$ solves the transported system by
§11.2. Transfer gives a point of $`S`$, contrary to emptiness
(`Tarski.exists_certificate_of_not_exists`).

## 12. Sources

The two main references follow different parts of the argument. The first explains how to
eliminate an unknown; the second explains how an ordering supplies a witness.

- S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §§2.1–2.2
  (field theory and Sturm–Tarski, especially Theorems 2.11, 2.17, 2.31 and 2.58), §2.4
  (Lemmas 2.90–2.91 and Theorem 2.92), §2.5.1 (Theorems 2.94, 2.98–2.99) and §10.3
  (general sign determination). Section 5 needs only one sign pattern.
- J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Theorem 1.3.2 (real closure),
  Proposition 4.1.1 (transfer), Proposition 4.3.4 and Theorem 4.3.7 (orderings), Proposition
  4.4.1 and Theorem 4.4.2 (formal and geometric certificates).
- S. Lang, *Algebra*, V §1 and VI §2, Example 5, for simple extensions and Artin's argument
  in §9.1. E. Artin and O. Schreier, *Algebraische Konstruktion reeller Körper* (1926),
  for the field theory behind §11.3.
- A. Tarski, *A Decision Method for Elementary Algebra and Geometry* (1951); J.-L. Krivine,
  *Anneaux préordonnés* (1964); G. Stengle, *A Nullstellensatz and a Positivstellensatz in
  semialgebraic geometry* (1974).
- C. Cohen and A. Mahboubi, *Formal proofs in real algebraic geometry: from ordered fields
  to quantifier elimination* (2012), §§4 and 5.2–5.3, on branching and pseudo-remainders;
  W. Li, *The Sturm–Tarski Theorem*, Archive of Formal Proofs. The formula coding follows
  the real closed field quantifier-elimination problem in Lean Eval.
- Mathlib supplies the Sturm sequences, the ordered-field Cauchy index and the real closed
  field structure on the reals. Section 9 proves the required polynomial theorems over
  arbitrary real closed ordered fields rather than invoking their real-analytic versions.
