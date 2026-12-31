# Reading Guide: Mrdp

Which relations on natural numbers can we describe by asking whether a polynomial equation has a solution? The Davis–Putnam–Robinson–Matiyasevich theorem (DPRM) answers: exactly the recursively enumerable relations. The first part of Mrdp derives the negative answer to Hilbert's tenth problem and proves Hatami–Norine Lemma 5.1 on negative values of polynomials on a rational grid.

How many unknowns does such an equation need, and how low can its degree be? The second part follows Jones's universal Diophantine equations. Nine positive unknowns suffice. If we also prescribe the degree, one choice is a quartic in the input and at most $`58`$ unknowns. Two further constructions trade degree for fewer unknowns.

## 1. Where to start

| Section | Subject | Main theorems |
|---|---|---|
| §1 | Reading routes and trust base | The ten statements in `MrdpChallenge.lean` |
| §2.1 | Enumerable and Diophantine relations | `Mrdp.rePredImpliesDioph`, `Mrdp.diophImpliesREPred` |
| §2.1 | Hilbert's tenth problem: a fixed set and two uniform problems | `Mrdp.hilbertTenth`, `Mrdp.hilbertTenthUniform`, `Mrdp.hilbertTenthUniformNat` |
| §2.1 | Negativity on the Hatami–Norine grid | `Mrdp.hatamiNorineLemma51` |
| §§2.2–2.3 | Universal pairs and the domains of the variables | `Mrdp.isUniversalPair_iff_pos`, `Mrdp.isUniversalPair_iff_forall` |
| §3 | From a computation to an equation and back | `Dioph.forall_lt_dioph`, `Nat.Partrec'.diophPFun`, `Dioph.of_rePred`, `Dioph.rePred` |
| §4 | Where the proofs of Jones's results meet | `Dioph.exists_degree_four_of_rePred` |
| §5 | Nine positive unknowns, Jones (3.14) | `Mrdp.Jones.jonesNineUnknowns` |
| §§6.1–6.5 | The universal pair $`(58,4)`$ | `Mrdp.Jones.jonesUniversalPair` |
| §6.6 | The universal pair $`(14,226572)`$ | `Mrdp.Jones.fourteenUnknownsPair` |
| §§6.7–6.8 | The universal pair $`(9,306000\cdot5^{58}+29196)`$ and the degree bounds | `Mrdp.Jones.jonesNineUnknownsPair` |
| §7 | Digits, Pell equations, polynomials and relation combining | `Nat.land_eq_zero_iff_sq_dvd_centralBinom`, `Pell.eq_pow_iff_dvd`, `Dioph.exists_eval_relationCombiningPoly_eq_zero_iff` |
| §8 | Corrections and changes from the printed proofs | `Pell.yn_eq_iff`, `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq` |
| §9 | What the ten statements do not cover | — |
| §10 | Sources and printed page references | — |

**How to read.** For undecidability, read §2.1 and §3. For the number of unknowns, start with §2.2 and §4. Both constructions use the quartic of §5.1. Follow §5 for nine unknowns or §6 for a degree bound; §7 gives the arithmetic behind both. Module paths are relative to `src/Mrdp/` unless marked otherwise. `CONTENTS.md` indexes the modules and `src/Mrdp.lean` imports them all.

**Trust base.** `Statements.lean` states the first six propositions. Its only other Mrdp dependency is `Computability/PolyExpr.lean`, which defines polynomial expressions, their evaluation and their coding. `Jones/Statements.lean` states the other four propositions and imports only Mathlib. `MrdpChallenge.lean` imports these two statement files and gives the ten statements with `sorry` in place of proofs. Comparator compares them with the proofs in Mrdp under `comparator.json`. `scripts/PrintAxioms.lean` lists the axioms of each proof; the permitted ones are propositional extensionality, classical choice and soundness of quotients.

## 2. The statements

### 2.1 DPRM and Hilbert's tenth problem

A predicate is *recursively enumerable* (`REPred`) if an algorithm halts exactly on its yes-instances. It is *decidable* (`ComputablePred`) if an algorithm always halts and answers correctly. We take $`0\in\mathbb N`$.

A relation $`S\subseteq\mathbb N^n`$ is *Diophantine* (`Dioph`) if some $`m\in\mathbb N`$ and some integer polynomial $`P`$ satisfy

```math
\forall x\in\mathbb N^n,\qquad x\in S\iff\exists y\in\mathbb N^m,\quad P(x,y)=0.
```

The finite list of witnesses is justified by `Dioph.exists_poly_fin`. The two directions have quite different proofs.

**Theorem (`Mrdp.rePredImpliesDioph`).** For every $`n\in\mathbb N`$ and $`S\subseteq\mathbb N^n`$,

```math
S\text{ recursively enumerable}\quad\Longrightarrow\quad S\text{ Diophantine}.
```

*Proof.* Describe the graph of a partial recursive function by a polynomial equation and quantify out its value (`Dioph.of_rePred`, §§3.1–3.2).

**Theorem (`Mrdp.diophImpliesREPred`).** For every $`n\in\mathbb N`$ and $`S\subseteq\mathbb N^n`$,

```math
S\text{ Diophantine}\quad\Longrightarrow\quad S\text{ recursively enumerable}.
```

*Proof.* Search the tuples $`y`$ for a zero (`Dioph.rePred`, §3.3). If none exists, this search need not stop.

**Theorem (`Mrdp.hilbertTenth`).** There is a set $`S\subseteq\mathbb N`$ such that

```math
\{v\in\mathbb N^1:v_0\in S\}\text{ is Diophantine},\qquad S\text{ is not decidable}.
```

*Proof.* Take the set of program codes that halt on input $`0`$ and apply DPRM (`Dioph.exists_not_computablePred`). Here the equation is fixed and the input varies.

In the *uniform* problems the input is the equation itself. A polynomial expression (`Mrdp.PolyExpr`) is a finite tree of integer constants, variables $`X_i`$ for $`i\in\mathbb N`$, sums and products. Write $`p(x)`$ for its value (`Mrdp.PolyExpr.eval`) and $`V(p)`$ for its finite set of variable indices (`Mrdp.PolyExpr.vars`). Assignments are sequences; only the entries in $`V(p)`$ affect the value (`Mrdp.PolyExpr.eval_congr`).

**Theorem (`Mrdp.hilbertTenthUniform`).** The following set of integer polynomial expressions is not decidable:

```math
\bigl\{p:\exists x\in\mathbb Z^{\mathbb N},\ p(x)=0\bigr\}.
```

**Theorem (`Mrdp.hilbertTenthUniformNat`).** The following set of integer polynomial expressions is not decidable either:

```math
\bigl\{p:\exists x\in\mathbb N^{\mathbb N},\ p(x)=0\bigr\}.
```

*Proof of both statements.* Insert the input into a fixed equation for the undecidable set. This first gives the natural-number problem (`Mrdp.PolyExpr.not_computablePred_exists_nat_root`). Replace each natural unknown by a sum of four integer squares for the integer problem (`Mrdp.PolyExpr.not_computablePred_exists_int_root`, §3.4).

Can a restriction to a bounded rational grid restore decidability? Put

```math
D=\{1-1/n:n\in\mathbb N,\ n>0\}=\{0,1/2,2/3,\ldots\}\subseteq\mathbb Q.
```

**Theorem (`Mrdp.hatamiNorineLemma51`).** For $`k\in\mathbb N`$ and an integer polynomial expression $`p`$, the predicate `Mrdp.PolyExpr.Lemma51Question` is undecidable:

```math
k\ge6\quad\land\quad V(p)\subseteq\{0,\ldots,k-1\}
\quad\land\quad\exists x\in D^{\mathbb N},\ p(x)<0.
```

The predicate is false on invalid pairs. The dimension is part of the input, not a fixed constant.

*Proof.* Encode $`y\in\mathbb N`$ by $`1-1/(y+1)`$. Clearing denominators preserves the sign on this grid (`Mrdp.PolyExpr.hatamiNorine_lemma51`, §3.5).

### 2.2 Jones's universal Diophantine equations

The number of witnesses in DPRM can depend on the set. Jones's question is whether one bound works for all sets. Write $`\mathbb N_{>0}`$ for the positive integers.

**Theorem (`Mrdp.Jones.jonesNineUnknowns`).** For every recursively enumerable $`W\subseteq\mathbb N`$ there is a polynomial $`M\in\mathbb Z[X,U_1,\ldots,U_9]`$ such that

```math
\forall x\in\mathbb N_{>0},\qquad x\in W\iff\exists u\in\mathbb N_{>0}^9,\ M(x,u)=0.
```

*Proof.* Encode a whole tuple of witnesses by one integer. Pell equations reduce the tests on this code to four conditions in eight positive unknowns. One more unknown combines the conditions into a single equation (§5). Jones's equation (3.14) imposes no degree bound.

**Definition (`Mrdp.IsUniversalPair`).** A pair $`(\nu,\delta)\in\mathbb N^2`$ is *universal* if for every recursively enumerable $`W\subseteq\mathbb N`$ there is a polynomial $`P\in\mathbb Z[X,Z_1,\ldots,Z_\nu]`$ such that

```math
\deg P\le\delta,\qquad
\forall x\in\mathbb N_{>0},\quad x\in W\iff\exists z\in\mathbb N^\nu,\ P(x,z)=0.
```

The total degree counts $`X`$, but the number of unknowns does not. The polynomial may depend on $`W`$; the two bounds may not.

**Theorem (`Mrdp.Jones.jonesUniversalPair`).** The following pair is universal:

```math
(\nu,\delta)=(58,4).
```

*Proof.* Express the code and the Pell conditions by quadratic equations in $`36+22`$ unknowns and sum their squares (§§6.1–6.5).

**Theorem (`Mrdp.Jones.fourteenUnknownsPair`).** The following pair is universal:

```math
(\nu,\delta)=(14,226572).
```

*Proof.* Keep five more unknowns than in (3.14) to avoid a large explicit power. Combine the four remaining conditions as in §5.5 (§6.6).

**Theorem (`Mrdp.Jones.jonesNineUnknownsPair`).** The following pair is universal:

```math
(\nu,\delta)=(9,306000\cdot5^{58}+29196).
```

*Proof.* Apply the nine-unknown construction to the particular quartic with $`58`$ unknowns. Count degrees before the final translation to natural unknowns (§§6.7–6.8). The last two bounds differ from the numbers announced by Jones (§8.5).

### 2.3 Which conventions affect the bounds?

The distinction between natural and positive values matters for a specific polynomial. It does not change the class of universal pairs.

**Theorem (`Mrdp.isUniversalPair_iff_pos`).** For all $`\nu,\delta\in\mathbb N`$, the definition in §2.2 is equivalent to the same assertion with positive witnesses:

```math
\forall x>0,\qquad x\in W\iff\exists u\in\mathbb N_{>0}^{\nu},\ P(x,u)=0.
```

*Proof.* Substitute $`u_i-1`$ for a natural variable or $`z_i+1`$ for a positive one. Translation does not increase total degree (`MvPolynomial.totalDegree_aeval_X_add_C_le`).

**Theorem (`Mrdp.isUniversalPair_iff_forall`).** For all $`\nu,\delta\in\mathbb N`$, the definition in §2.2 is also equivalent to the same assertion for all natural inputs:

```math
\forall x\in\mathbb N,\qquad x\in W\iff\exists z\in\mathbb N^\nu,\ P(x,z)=0.
```

*Proof.* Represent $`\{t\in\mathbb N:\max(t-1,0)\in W\}`$ on positive inputs and substitute $`x+1`$. The converse just restricts the inputs. Unused variables are allowed, so either bound can be increased (`Mrdp.IsUniversalPair.mono`).

## 3. From computations to polynomials

Davis's proof has to express a run of arbitrary finite length with a fixed number of witnesses. The crucial step is to check every position of the run without introducing one witness per position.

### 3.1 A bounded universal quantifier

A function is Diophantine if its graph is. Mathlib proves this for exponentiation by Pell equations (`Dioph.pow_dioph`). Davis first uses powers to describe products of variable length.

For $`n,k\in\mathbb N`$ and $`u>2^n`$, the $`k`$-th base-$`u`$ digit of $`(u+1)^n`$ is $`\binom nk`$ (`Nat.choose_eq_add_one_pow_div_pow_mod`). For $`r>n^2(n!+1)`$ one also has

```math
n!=\left\lfloor\frac{r^n}{\binom rn}\right\rfloor.
```

`Nat.factorial_eq_pow_div_choose` proves the identity; `Nat.sq_mul_factorial_add_one_lt` permits $`r=(n+1)^{n+2}`$. Thus binomial coefficients, factorials and falling factorials are Diophantine (`Dioph.choose_dioph`, `Dioph.factorial_dioph`, `Dioph.descFactorial_dioph`). A congruence with a falling factorial gives the same conclusion for $`\prod_{k<y}(a+b(k+1))`$ (`Nat.prod_range_add_mul_eq_iff` for $`b>0`$, `Dioph.prod_range_dioph` in general).

**Theorem (`Dioph.forall_lt_dioph`).** For an index type $`I`$, let $`S\subseteq\mathbb N\times\mathbb N^I`$ and $`f:\mathbb N^I\to\mathbb N`$ be Diophantine. Then the following set is Diophantine:

```math
\{v\in\mathbb N^I:\forall k<f(v),\ (k,v)\in S\}.
```

*Proof.* Fix $`v`$, write $`y=f(v)`$ and describe membership by $`\exists t\in\mathbb N^m,\ P(k,v,t)=0`$ (`Dioph.exists_poly_fin`). The case $`y=0`$ is vacuous.

1. **Bound the witnesses.** One bound $`u`$ suffices for every coordinate of every chosen tuple with $`k<y`$ (`Dioph.forall_lt_exists_iff_exists_bound`). A monotone polynomial majorant (`Poly.exists_monotone_majorant`) gives $`Q\ge y`$ with $`\lvert P(k,v,t)\rvert\le Q`$ throughout the box $`k<y,\ t_i\le u`$.
2. **Pack the tuples.** Put $`m_k=1+Q!(k+1)`$ and $`L=\prod_{k<y}m_k`$. The moduli are pairwise coprime (`Nat.coprime_one_add_factorial_mul`). The Chinese remainder theorem gives a vector $`a`$ congruent to the chosen tuple modulo each $`m_k`$ (`Nat.exists_modEq_of_pairwise_coprime`). Write $`L=1+Q!(c+1)`$; then $`c\equiv k\pmod{m_k}`$. Consequently $`L\mid P(c,v,a)`$ and $`L\mid\prod_{j=0}^u(a_i-j)`$ for each $`i`$ (`Dioph.exists_of_forall_lt_exists`).
3. **Recover a zero.** For each $`k`$ take a prime divisor of $`m_k`$. It exceeds $`Q`$ (`Nat.lt_of_prime_dvd_one_add_factorial_mul`). The falling factorial gives a representative $`t_i\le u`$ modulo that prime (`Nat.exists_le_modEq_of_prime_dvd_descFactorial`). Now $`P(k,v,t)`$ is divisible by the prime and has absolute value at most $`Q`$, so it is zero (`Dioph.forall_lt_exists_of_exists`).
4. **Eliminate the bound.** `Dioph.forall_lt_exists_poly_iff` gives the resulting existential test. Its products are Diophantine by the formulas above (`Dioph.forall_lt_exists_poly_dioph`). Substitute $`f(v)`$ for $`y`$.

### 3.2 Describing the run

**Theorem (`Nat.Partrec'.diophPFun`).** Let $`n\in\mathbb N`$ and let $`g:\mathbb N^n\rightharpoonup\mathbb N`$ be partial recursive in Mathlib's vector formulation. Its graph is Diophantine:

```math
\{(z,v):g(v)\text{ is defined and equals }z\}.
```

*Proof.* Induct on the construction of the function.

1. **Primitive recursion.** For initial value $`F`$ and step $`G`$, encode the successive values by $`b_i=c\bmod((i+1)d+1)`$. Gödel's coding lemma gives the equivalence in `Nat.rec_eq_iff_exists_mod`: the value at $`x`$ is $`z`$ precisely when some $`c,d\in\mathbb N`$ satisfy $`b_0=F`$, $`b_x=z`$ and $`b_{i+1}=G(i,b_i)`$ for every $`i<x`$. The theorem of §3.1 handles the last condition (`Dioph.diophFn_nat_rec`, `Nat.Primrec'.diophFn`).
2. **Composition.** Quantify the intermediate values and require all their graph equations. The finite conjunction and the substitution are `Dioph.iInter` and `Dioph.diophPFun_comp_finite`.
3. **Minimization.** The first zero of a total Diophantine function $`f(\cdot,v)`$ is $`z`$ exactly when $`f(z,v)=0`$ and $`f(k,v)\ne0`$ for all $`k<z`$ (`Dioph.dioph_rfind`).

Every recursively enumerable relation is the domain of such a function (`REPred.exists_partrec'`). Project out $`z`$ to obtain `Dioph.of_rePred` in `NumberTheory/Dioph/Partrec.lean`.

### 3.3 Search and the halting problem

For the converse, take the finite polynomial of §2.1. `Poly.exists_primrec_sub` expresses its value on the input and witnesses as a difference of primitive recursive natural numbers. Their equality is decidable. Existential projection preserves recursive enumerability (`ComputablePred.exists_re`), which proves `Dioph.rePred`.

The set of codes of programs that halt on input $`0`$ is recursively enumerable but not decidable (`ComputablePred.halting_problem_re`, `ComputablePred.halting_problem`). `REPred.exists_not_computablePred` transfers this statement to natural numbers. Applying §3.2 to the one-coordinate predicate proves `Dioph.exists_not_computablePred`.

### 3.4 Making the equation the input

The maps `Mrdp.PolyExpr.encodeExpr` and `Mrdp.PolyExpr.ofNatExpr` are inverse (`Mrdp.PolyExpr.ofNatExpr_encodeExpr`, `Mrdp.PolyExpr.encodeExpr_ofNatExpr`). Structural recursion with primitive recursive operations is primitive recursive on these codes (`Mrdp.PolyExpr.primrec_fold`).

**Theorem (`Mrdp.PolyExpr.exists_not_computablePred_reduction`).** There are a recursively enumerable undecidable set $`S\subseteq\mathbb N`$ and one fixed expression $`e`$ such that

```math
\forall a\in\mathbb N,\qquad a\in S\iff\exists x\in\mathbb N^{\mathbb N},\ e(x)^2+(x_0-a)^2=0.
```

*Proof.* Write the defining polynomial of §3.3 as an expression with the parameter at index $`0`$ (`Mrdp.PolyExpr.exists_eval_eq_poly`). The second square fixes this coordinate (`Mrdp.PolyExpr.eval_eqParam_eq_zero_iff`). The map from $`a`$ to the expression is primitive recursive (`Mrdp.PolyExpr.primrec_eqParam`). This proves the natural-number case.

For the integer case substitute $`X_i=\sum_{j=0}^3Y_{4i+j}^2`$ (`Mrdp.PolyExpr.fourSquares`). The four-square theorem gives every natural value, and the blocks are disjoint (`Mrdp.PolyExpr.exists_nat_root_iff_exists_int_root_subst`). The substitution commutes with the parameter construction (`Mrdp.PolyExpr.subst_eqParam`).

### 3.5 Hatami–Norine Lemma 5.1

A sign test can detect an integer zero: the only integer strictly between $`-1`$ and $`1`$ is $`0`$. The reduction `Mrdp.PolyExpr.toLemma51` applies this observation before it clears denominators.

**Theorem (`Mrdp.PolyExpr.lemma51Question_toLemma51`).** For any integer polynomial expression $`q`$, let $`(k,p)`$ be its image under this reduction. Then $`k\ge6`$, $`V(p)\subseteq\{0,\ldots,k-1\}`$ (`Mrdp.PolyExpr.toLemma51_instance`), and

```math
\exists x\in D^{\mathbb N},\ p(x)<0\quad\iff\quad
\exists y\in\mathbb N^{\mathbb N},\ q(y)=0.
```

*Proof.* Take $`k`$ to be the maximum of $`6`$ and the least bound strictly above the indices of $`q`$ (`Mrdp.PolyExpr.varBound`). Set $`r(n)=q(n-1)^2-1`$, with the shift coordinatewise (`Mrdp.PolyExpr.eval_sqShiftSubOne`). For $`x_j\ne1`$ below $`k`$, `Mrdp.PolyExpr.clear` produces an integer expression and an exponent $`d`$ with

```math
p(x)=\left(\prod_{j<k}(1-x_j)\right)^d r\left(\left(\frac1{1-x_i}\right)_i\right)
```

(`Mrdp.PolyExpr.toLemma51_eval`). On the grid, $`x_i=1-1/n_i`$ with $`n_i\ge1`$. The prefactor is positive, so $`p(x)<0`$ exactly when $`q(n-1)=0`$. Conversely choose $`n_i=y_i+1`$ for a root $`y`$. The map is primitive recursive (`Mrdp.PolyExpr.primrec_toLemma51`), so a decision procedure would contradict §3.4.

Validity of the input is decidable (`Mrdp.PolyExpr.computablePred_lemma51Instance`). Thus no total computable Boolean function is correct even if we require correctness only on valid inputs (`Mrdp.PolyExpr.hatamiNorine_lemma51_on_instances`). The valid no-instances are not recursively enumerable: their preimage is the set of equations without a natural root (`Mrdp.PolyExpr.not_rePred_not_exists_nat_root`, `Mrdp.PolyExpr.not_rePred_lemma51_no`).

## 4. How the Jones proofs fit together

### 4.1 Two ways to spend unknowns

The quartic of §5.1 can have arbitrarily many witnesses. Both constructions put their values into the digits of one integer. They differ in how they describe the places where the digits sit.

- **Few unknowns.** Use explicit powers of the base (§5.2). The exponents can be large, but they cost no unknowns. Two square tests, a divisibility and a strict inequality then cost just one more unknown by the relation-combining theorem of Matijasevič and Robinson (MR75, §7.4).
- **Low degree.** Describe a large power by Pell equations (§6.3). Keep intermediate products as unknowns so that every equation is quadratic (§6.5).
- **Intermediate choice.** Keep the low-degree code but use relation combining instead of a full quadratic system (§6.6). Conversely, the low-degree equation itself can serve as the input to the first construction (§6.7).

### 4.2 A concordance with Jones (1982)

Write $`a\perp_2 b`$ when the binary expansions of $`a,b\in\mathbb N`$ have no common one-bit. For $`A>1`$, write $`\chi_A(n),\psi_A(n)`$ for the Pell coordinates defined in §7.2. Equation labels in parentheses are Jones's; section references point to this guide.

| Jones | Mathematical step | Lean theorem |
|---|---|---|
| Lemmas 2.7–2.11 | Read, mask and concatenate digits (§§5.2, 6.2) | `Nat.land_mask_eq_zero_iff`, `Nat.eq_sum_mul_pow_iff`, `Nat.land_add_two_pow_mul_eq_zero_iff` |
| Theorem 2.14 and Lemmas 2.15–2.16 | Replace a carry test by divisibility (§7.1) | `Nat.odd_choose_add_iff`, `Nat.two_pow_dvd_centralBinom_iff`, `Nat.land_eq_zero_iff_sq_dvd_centralBinom` |
| (3.5), (3.10), (4.6) | Read the value of a polynomial as a coefficient | `MvPolynomial.factorial_mul_eval_eq_sum_piAntidiag`, `Mrdp.Jones.coeff_codePoly_pow_mul_sum`, `Mrdp.Jones.coeff_codePoly_pow_mul_geom` |
| (3.11)–(3.12), (4.9)–(4.11) | Test that coefficient for zero | `Mrdp.Jones.abs_coeff_codePoly_pow_mul_le`, `Polynomial.land_eq_zero_iff_coeff_eq_zero` |
| Lemmas 2.19, 2.22–2.23 | Growth, powers and the Pell index (§7.2) | `Pell.pow_le_yn_succ`, `Pell.yn_succ_le_pow`, `Pell.eq_pow_iff_dvd`, `Pell.eq_pow_iff_exists_xn_eq`, `Pell.yn_eq_iff` |
| Lemmas 2.24–2.25 | Approximate the central binomial coefficient (§5.3) | `Nat.exists_add_one_pow_two_mul_eq`, `Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_iff` |
| Lemma 2.26 | Enforce the large power (§6.4) | `Mrdp.Jones.eq_pow_of_pell_data`, `Mrdp.Jones.exists_pell_data_of_eq_pow` |
| Lemmas 2.27–2.28 | Specify a Pell index with or without a given first coordinate | `Mrdp.Jones.yn_eq_iff_exists_isSquare_and_dvd`, `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq` |

## 5. Nine positive unknowns

Jones's equation (3.14) describes a set by one polynomial, even when the original description uses many variables. The key is to put the value of the original polynomial at a known position in a product. The data for this construction (`Mrdp.Jones.NineUnknowns.Setup`) are in `Jones/NineUnknowns/Quantities.lean`.

### 5.1 A quartic and a code for its arguments

**Theorem (`Dioph.exists_degree_four_of_rePred`).** For every recursively enumerable $`W\subseteq\mathbb N`$ there are $`\nu\in\mathbb N`$ and $`P\in\mathbb Z[X,Z_1,\ldots,Z_\nu]`$ of total degree at most $`4`$ such that

```math
P(v)\ge0\quad(v\in\mathbb Z^{\nu+1}),\qquad P(x,0)\ge1\quad(x\in\mathbb N),
```

```math
\forall x\in\mathbb N,\qquad x\in W\iff\exists z\in\mathbb N^\nu,\ P(x,z)=0.
```

*Proof.* Apply `Dioph.of_rePred`. Introduce variables for monomials and sum the squares of the resulting quadratic equations (`Dioph.exists_degree_two_system`, §7.3). Add a fresh variable $`u`$ and the summand $`(u-1)^2`$ (`Dioph.exists_degree_four`). A solution can take $`u=1`$, but the all-zero tuple cannot be a solution.

**The code.** Set $`v=(x,z_1,\ldots,z_\nu)`$. Use a homogenizing index $`\alpha_*`$ and indices $`\alpha_0,\ldots,\alpha_\nu`$ with nonnegative entries and total $`4`$. Multiplying the coefficient of $`v_0^{\alpha_0}\cdots v_\nu^{\alpha_\nu}`$ by $`\alpha_*!\prod_i\alpha_i!`$ gives an integer $`P_\alpha`$. Then `MvPolynomial.factorial_mul_eval_eq_sum_piAntidiag` gives

```math
4!P(v)=\sum_{|\alpha|=4}\binom{4}{\alpha}P_\alpha\prod_{i=0}^\nu v_i^{\alpha_i}.
```

Put $`e(\alpha)=\sum_{i=0}^\nu\alpha_i5^i`$ and $`B_1=5^{\nu+1}`$. The code polynomial (`Mrdp.Jones.codePoly`) and its multiplier are

```math
c_v(X)=1+\sum_{i=0}^\nu v_iX^{5^i},\qquad
D_0(X)=\sum_{|\alpha|=4}P_\alpha X^{B_1-e(\alpha)}.
```

The constant term in $`c_v`$ accounts for $`\alpha_*`$. Each other multiplicity is a base-five digit, so different multi-indices give different exponents (`Nat.injOn_sum_mul_succ_pow`). The multinomial theorem now yields

```math
[X^{B_1}]\,c_v(X)^4D_0(X)=4!P(v)
```

(`Mrdp.Jones.coeff_codePoly_pow_mul_sum`, `Mrdp.Jones.NineUnknowns.Setup.coeff_top`). The coefficient is enough; we need not recover the other coefficients.

Choose $`\beta=2^t\ge2^8(\nu+2)^4(m+1)`$, where $`m=\sum_{|\alpha|=4}|P_\alpha|`$ (`Mrdp.Jones.NineUnknowns.Setup.ofPoly`). For a power of two $`b`$ larger than all coordinates of $`v`$, set

```math
B=\beta b^4,\qquad g=\sum_{i=1}^\nu z_i B^{5^i},\qquad c=1+xB+g=c_v(B).
```

Only $`b`$ and $`g`$ need to be chosen once $`x`$ is given. The next question is how to reject an arbitrary $`g`$ that does not encode a solution.

### 5.2 From digits to one divisibility

Let $`L=9\cdot5^\nu+1`$. The two tests concern the allowed places of $`g`$ and the coefficient at $`B_1`$. Their masks are

```math
M_1=B^{5^\nu+1}-1-(b-1)\sum_{i=1}^\nu B^{5^i},\qquad T_1=(B-2)B^{B_1}.
```

Put $`S_1=2c^4D_0(B)+\sum_{i<L}B^{i+1}`$, $`N_1=2B^L`$, $`N_2=B^{B_1}`$ and concatenate the two tests:

```math
S=S_1+gN_1,\qquad T=T_1+M_1N_1,\qquad N=N_1N_2,
```

```math
R=S(N^2-N)+(T+1)(N^2-1).
```

These are polynomial expressions in $`x,b,g`$ (`Mrdp.Jones.NineUnknowns.Setup.S`, `Mrdp.Jones.NineUnknowns.Setup.T`, `Mrdp.Jones.NineUnknowns.Setup.N`, `Mrdp.Jones.NineUnknowns.Setup.R`).

**Theorem (`Mrdp.Jones.NineUnknowns.Setup.rep_of_dvd`, `Mrdp.Jones.NineUnknowns.Setup.exists_of_rep`).** For the data of §5.1 and $`x\in\mathbb N`$, the following are equivalent. In the second line take $`b=2^r`$ and $`B=\beta b^4`$:

```math
\begin{aligned}
&\exists z\in\mathbb N^\nu,\quad P(x,z)=0;\\
&\exists r,g\in\mathbb N,\quad b>x,\quad g<2bB^{5^\nu},\quad N^2\mid\binom{2R}{R}.
\end{aligned}
```

In the forward direction one can require $`0<g<bB^{5^\nu}`$.

*Proof.* Read the divisibility backwards to recover the witnesses.

1. **Split the blocks.** Under the displayed bounds, $`S_1,T_1`$ lie in $`[0,N_1)`$ and $`g,M_1`$ in $`[0,N_2)`$. Since the block sizes are powers of two, §7.1 and `Nat.land_add_two_pow_mul_eq_zero_iff` turn divisibility into $`g\perp_2 M_1`$ and $`S_1\perp_2 T_1`$ (`Mrdp.Jones.NineUnknowns.Setup.dvd_iff_land`).
2. **Read the witnesses.** The first mask leaves just the low bits for digits below $`b`$ at positions $`5^i`$, $`1\le i\le\nu`$ (`Nat.land_mask_eq_zero_iff`). Hence $`g`$ has the required form and $`c=c_v(B)`$ (`Mrdp.Jones.NineUnknowns.Setup.eval_codePoly_codeOf`).
3. **Read the coefficient.** The product $`c_v^4D_0`$ has degree below $`L`$ (`Mrdp.Jones.NineUnknowns.Setup.natDegree_lt_len`). Every coefficient has absolute value below $`B/2`$ (`Mrdp.Jones.NineUnknowns.Setup.two_mul_abs_coeff_lt`). The offset in $`S_1`$ permits signed coefficients. The second test is equivalent to vanishing of the coefficient at $`B_1`$ (`Polynomial.land_eq_zero_iff_coeff_eq_zero`, `Mrdp.Jones.NineUnknowns.Setup.code_spec`), hence to $`P(v)=0`$.
4. **Build a code.** Conversely take $`b`$ large and form $`g`$ from the solution. Both tests hold. The stronger upper bound follows from `Mrdp.Jones.NineUnknowns.Setup.two_mul_code_lt_cap`; positivity follows from $`P(x,0)\ge1`$ and `Mrdp.Jones.NineUnknowns.Setup.code_pos`.

### 5.3 A Pell test for the central binomial coefficient

The divisibility still involves a binomial coefficient and a power of two. Jones's Lemma 2.25 tests both with the same Pell sequence. To avoid confusion with the quartic, write $`P_*`$ for the second Pell parameter and $`W_*`$ for a multiple of $`b`$.

For natural $`R,N,b`$ and positive $`h,s,w,\varphi`$ define

```math
U=N^2w,\quad Y=N^2s,\quad M=RY,\quad P_*=2M^2U,\quad A=M(U+1),
```

```math
B'=2R+1,\quad W_*=bw,\quad C=B'+W_*+\varphi,\quad K=R+1+h(P_*-1).
```

Write $`\mathrm{Sq}(a)`$ for $`\exists d\in\mathbb Z,\ a=d^2`$, and put $`J=4A-5`$ and $`T_*=3W_*C-2(W_*^2-1)`$. All signed tests are over $`\mathbb Z`$.

**Theorem (`Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_iff`).** Let $`R,N,b,q\in\mathbb N`$, with $`R,N\ge8`$, $`b\le\min(R,N)`$ and $`4\le q\le16`$. Then

```math
N^2\mid\binom{2R}{R}\quad\land\quad\exists r\in\mathbb N,\ b=2^r
```

holds if and only if there are positive integers $`h,s,w,\varphi`$ for which

```math
A>1,\qquad C=\psi_A(B'),\qquad J\mid T_*,\qquad
\mathrm{Sq}((P_*^2-1)K^2+1),\qquad q(C-KY)^2<K^2.
```

*Proof.* First suppose these tests hold. The square and the approximation force $`K=\psi_{P_*}(R+1)`$ (`Pell.yn_eq_of_isSquare_of_sq_lt`). The bounds in `Mrdp.Jones.sq_dvd_centralBinom_of_pell_data` give $`2^{3B'}<A`$ and $`W_*^3<A`$. Thus $`J\mid T_*`$ says $`W_*=2^{B'}`$ by `Pell.eq_pow_iff_dvd`. In particular $`b`$ is a power of two.

To see where the binomial coefficient enters, expand the numerator in

```math
\frac{(U+1)^{2R}}{U^R}=I+\frac{F}{U^R},\qquad
I\equiv\binom{2R}{R}\pmod U,\qquad 0\le FU<4^R U^R
```

(`Nat.exists_add_one_pow_two_mul_eq`). The ratio $`C/K`$ approximates the left side from bounds on the two Pell sequences (`Pell.le_yn_div_yn`, `Pell.yn_div_yn_le`). The inequality with $`q\ge4`$ places $`Y`$ within half a unit of $`C/K`$. The resulting congruence is $`Y\equiv\binom{2R}{R}\pmod U`$ (`Pell.modEq_centralBinom_of_sq_lt`). Both $`Y`$ and $`U`$ are multiples of $`N^2`$.

Conversely take $`w=2^{B'}/b`$ and $`Y=I`$. The assumed divisibility makes $`s=Y/N^2`$ integral. `Mrdp.Jones.exists_pell_data_of_sq_dvd_centralBinom` constructs the remaining data. The stronger estimate $`16(C-KY)^2<K^2`$ (`Pell.sixteen_mul_sq_lt`) leaves room for the code bound in §5.4.

### 5.4 Four conditions in eight unknowns

We still have to replace $`C=\psi_A(B')`$ by polynomial conditions. Jones's Lemma 2.27 does so with two more positive integers $`i,j`$. Put

```math
D=(A^2-1)C^2+1,\qquad E=iJDC^2,\qquad F=(A^2-1)E^2+1,
```

```math
G=A+F(CD+1-A),\qquad H=B'+jC,\qquad I=(G^2-1)H^2+1.
```

**Theorem (`Mrdp.Jones.yn_eq_iff_exists_isSquare_and_dvd`).** For natural $`A,B',C,J`$ with $`A>1`$, $`1<B'\le C`$, $`J>0`$ and either $`2B'\le C`$ or $`B'`$ odd,

```math
\psi_A(B')=C\iff\exists i,j\in\mathbb N_{>0},\quad \mathrm{Sq}(DFI)\ \land\ F\mid H-C.
```

*Proof.* The product test recovers the three Pell squares. The congruences then determine the original index (`Pell.eq_of_yn_modEq_of_modEq`, §7.2). For the converse one chooses a later Pell index with the required divisibility (`Pell.exists_pos_dvd_yn`). Here $`B'=2R+1`$ is odd.

**Combining the tests.** Take $`b=x+\varepsilon`$ and $`Z=2bB^{5^\nu}`$. Use the quantities of §§5.2–5.3 and set

```math
T'=FT_*+J(H-C),\qquad \Gamma(Z,X)=(Z-X)K^2-4Z(C-KY)^2.
```

The four conditions (`Mrdp.Jones.NineUnknowns.Holds`) are

```math
\mathrm{Sq}((P_*^2-1)K^2+1),\qquad \mathrm{Sq}(DFI),\qquad JF\mid T',\qquad \Gamma(Z,g)>0.
```

**Theorem (`Mrdp.Jones.NineUnknowns.Setup.rep_iff`).** For the data of §5.1 and every $`x\in\mathbb N`$,

```math
\exists z\in\mathbb N^\nu,\ P(x,z)=0\iff
\exists g,h,i,j,s,w,\varepsilon,\varphi\in\mathbb N_{>0},\quad\text{all four conditions hold}.
```

*Proof.* `Mrdp.Jones.NineUnknowns.Setup.size_conditions` gives the bounds on $`R,N`$ for every $`b\ge1`$ and all natural $`x,g`$. Together with positivity of the six Pell witnesses these are the hypotheses of `Mrdp.Jones.PellVars.Admissible`. They ensure that natural subtraction agrees with the integer formulas, for instance in `Mrdp.Jones.PellVars.Admissible.cast_G`.

1. Since $`J,F`$ are coprime, $`JF\mid T'`$ is equivalent to $`J\mid T_*`$ and $`F\mid H-C`$ (`Mrdp.Jones.PellVars.isCoprime_J_F`, `Mrdp.Jones.PellVars.divisor_dvd_dividend_iff`).
2. For $`Z>0`$ and $`X\ge0`$, positivity of $`\Gamma`$ implies $`X<Z`$ and $`4(C-KY)^2<K^2`$ (`Mrdp.Jones.PellVars.lt_and_lt_of_gap_pos`). Recover the Pell value and divisibility by `Mrdp.Jones.PellVars.Admissible.yn_eq` and `Mrdp.Jones.PellVars.Admissible.sq_dvd`, then use §5.2.
3. Conversely §5.2 gives $`2g<Z`$. The witnesses of `Mrdp.Jones.PellVars.exists_admissible` satisfy the stronger estimate with $`16`$. Together with $`4g<3Z`$ it gives $`\Gamma(Z,g)>0`$ (`Mrdp.Jones.PellVars.gap_pos`).

### 5.5 What the ninth unknown does

The polynomial $`M_2`$ of MR75 (§7.4) tests two squares, one divisibility and one positive integer. The divisor $`JF`$ never vanishes (`Mrdp.Jones.PellVars.divisor_ne_zero`). Substitute the four conditions of §5.4 into $`M_2`$ and use $`n-1`$ for its last argument (`Mrdp.Jones.NineUnknowns.substRC`). This defines $`M`$ (`Mrdp.Jones.NineUnknowns.nineUnknownsPoly`).

**Theorem (`Mrdp.Jones.NineUnknowns.Setup.rep_iff_exists_eval_nineUnknownsPoly`).** For the data of §5.1 and each $`x\in\mathbb N`$,

```math
\exists z\in\mathbb N^\nu,\ P(x,z)=0\iff
\exists u\in\mathbb N_{>0}^9,\ M(x,u)=0.
```

*Proof.* Evaluate the substitution (`Mrdp.Jones.NineUnknowns.eval_nineUnknownsPoly`). By `Dioph.exists_eval_relationCombiningPoly_eq_zero_iff`, the four conditions hold exactly when some natural last argument makes $`M_2`$ vanish. The translation $`n\mapsto n-1`$ takes positive integers bijectively to natural numbers. Apply §5.4 and then §5.1 to obtain `Mrdp.Jones.jonesNineUnknowns`.

## 6. Universal pairs and their degrees

Explicit powers in §5.2 make the degree depend on the number of original witnesses. Jones's second code replaces the largest power by a new quantity $`Q`$. The proof must force its value without writing that power in an equation. The definitions for §§6.1–6.5 are in `Jones/UniversalPair/Basic.lean`.

### 6.1 The constants for one set

Start from §5.1, now with witnesses $`f_1,\ldots,f_\nu`$. Add an unused variable so that $`\nu\ge1`$. The coefficients $`P_\alpha`$, the positions $`e(\alpha)`$ and $`B_1=5^{\nu+1}`$ are as before. Choose $`z=2^p`$ with $`4(|P_\alpha|+1)<z`$ for every index (`Mrdp.Jones.UniversalPair.exists_setup`). The extra factor $`4`$ is needed only in §6.6.

Store the positions and the shifted coefficients in two integers (`Mrdp.Jones.UniversalPair.Setup.u`, `Mrdp.Jones.UniversalPair.Setup.y`):

```math
u=\sum_{i=1}^\nu(2z)^{5^i},\qquad
y=\sum_{|\alpha|=4}(z+P_\alpha)(2z)^{B_1-e(\alpha)}.
```

Thus $`z,u,y`$ are constants for the chosen set, not unknowns. Jones eliminates $`17`$ of the original $`53`$ variables by substitution. The remaining $`36`$ natural values form a candidate solution (`Mrdp.Jones.UniversalPair.Sol`). The system (`Mrdp.Jones.UniversalPair.Setup.Holds`) consists of the code conditions (`Mrdp.Jones.UniversalPair.Setup.CodePart`) and the Pell conditions (`Mrdp.Jones.UniversalPair.Setup.PellPart`).

### 6.2 Reading the code in a new base

The code conditions (D1)–(D18) use positive $`\varepsilon,\lambda`$ and natural $`g,t,m`$. Put

```math
b=x+\varepsilon,\qquad B=2b^4(2z)^{B_1+1},\qquad Q=1+\lambda(B-1),\qquad c=1+xB+g,
```

```math
\ell=u+t(B-2z),\qquad e=y+m(B-2z),\qquad X_1=e+2zb\ell+2zBc^4<2zQ.
```

The last inequality is (D8). The intended $`\ell,e`$ are the sums for $`u,y`$ in §6.1 with base $`B`$ in place of $`2z`$; denote them by $`\ell(B),e(B)`$ (`Mrdp.Jones.UniversalPair.Setup.lSum`, `Mrdp.Jones.UniversalPair.Setup.eSum`). Put $`g_B(f)=\sum_{i=1}^\nu f_iB^{5^i}`$ (`Mrdp.Jones.UniversalPair.Setup.gSum`).

**Theorem (`Mrdp.Jones.UniversalPair.Setup.CodePart.sq_dvd_iff`).** Suppose the code conditions hold for $`x\in\mathbb N`$ and a candidate solution, $`b=2^r`$ for some $`r\in\mathbb N`$, and $`Q=B^{B_1}`$. Then

```math
\begin{aligned}
N^2\mid\binom{2R}{R}\iff{}&\ell=\ell(B)\ \land\ e=e(B)\\
&{}\land\exists f\in\mathbb N^\nu,\quad (\forall i,\ f_i<b)\ \land\ g=g_B(f)\ \land\ P(x,f)=0.
\end{aligned}
```

*Proof.* Use three blocks now, of sizes $`Q,2zQ^2,8Q^2`$. Set $`N_2=2zQ^2`$, $`N=8Q^3N_2`$, $`M_1=Q-1-(b-1)\ell`$ and $`D_0=z(\lambda+Q)-e`$. The two numbers to add without carries are

```math
\begin{aligned}
S&=g+(\ell+eQ)Q+S_3QN_2, & S_3&=-2c^4D_0+B\lambda(1+Q),\\
T&=M_1+(B-2z)\lambda(1+Q)Q+(B-2)Q^2N_2.
\end{aligned}
```

Form $`R`$ from $`S,T,N`$ as in §5.2. `Mrdp.Jones.UniversalPair.Setup.CodePart.sq_dvd_iff_land` splits the divisibility into the following tests.

1. **Base change.** Both $`\ell`$ and $`e`$ must have no common one-bit with $`(B-2z)\lambda`$. Since $`\lambda=\sum_{j<B_1}B^j`$, the mask bounds the digits. The two congruences modulo $`B-2z`$ and (D8) then force the intended readings (`Nat.eq_sum_mul_pow_iff`, `Mrdp.Jones.UniversalPair.Setup.eq_lSum_of`, `Mrdp.Jones.UniversalPair.Setup.eq_eSum_of`).
2. **Witnesses.** The test $`g\perp_2(Q-1-(b-1)\ell)`$ forces $`g=g_B(f)`$ with $`f_i<b`$ (`Mrdp.Jones.UniversalPair.Setup.exists_eq_gSum_of`).
3. **Polynomial value.** The last test is $`S_3\perp_2 (B-2)Q`$. In the polynomial for $`-c^4D_0`$ the geometric sum cancels the coefficient shift by $`z`$. Its coefficient at $`B_1`$ is $`24P(x,f)`$ (`Mrdp.Jones.UniversalPair.Setup.coeff_codeTimesPoly`). The coefficients have absolute value below $`B/2`$ (`Mrdp.Jones.UniversalPair.Setup.two_mul_abs_coeff_codeTimesPoly_lt`), so the test says $`P(x,f)=0`$ (`Mrdp.Jones.UniversalPair.Setup.land_eq_zero_iff_eval_eq_zero`).

`Jones/UniversalPair/CodeBounds.lean` supplies the block bounds even when $`D_0`$ is negative. Conversely, for a given solution choose $`b`$ to exceed all its digits and $`x`$. The intended readings satisfy (D8) (`Mrdp.Jones.UniversalPair.Setup.D8_of_code`). Thus existence of a zero is equivalent to existence of a code with the three arithmetic requirements above (`Mrdp.Jones.UniversalPair.Setup.exists_eval_eq_zero_iff`).

### 6.3 Enforcing the three arithmetic requirements

**Theorem (`Mrdp.Jones.UniversalPair.Setup.exists_eval_eq_zero_iff_exists_holds`).** For any data of `Mrdp.Jones.UniversalPair.Setup` and every $`x\in\mathbb N`$,

```math
\exists f\in\mathbb N^\nu,\ P(x,f)=0\iff
\exists v\in\mathbb N^{36},\quad v\text{ satisfies (D1)–(D37) at }x.
```

*Proof.* The code gives $`R,N\ge8`$, $`0<b\le\min(R,N)`$ and $`3<3B_1\le B\le Q\le N\le R`$ (`Mrdp.Jones.UniversalPair.Setup.CodePart.pell_bounds`). Under these bounds §6.4 replaces

```math
N^2\mid\binom{2R}{R},\qquad b=2^r\text{ for some }r\in\mathbb N,\qquad Q=B^{B_1}
```

by the Pell conditions. `Mrdp.Jones.UniversalPair.Setup.PellPart.sq_dvd` recovers the three requirements from the two parts of the system. Conversely `Mrdp.Jones.UniversalPair.Setup.CodePart.exists_holds` extends a code with these requirements to a full solution. Apply §6.2 in both directions.

### 6.4 Two powers from one Pell sequence

The construction of §5.3 also bounds $`U^R`$ by $`A`$. This leaves room for a second power test at the same Pell parameter.

**Theorem (`Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff`).** Under the natural-number bounds in §6.3, let $`q\in\mathbb N`$ with $`4\le q\le16`$. The three requirements there are equivalent to the following system. Use the formulas for $`U,Y,M,P_*,A,B',W_*,K`$ of §5.3, but now take $`C=B'+C_1+\varphi`$. There must exist positive $`h,s,w,\varphi,\Delta,\alpha,\gamma`$ and natural $`C_1,D,D_1`$ with $`A>1`$ and

```math
\begin{aligned}
C&=\psi_A(B'),& C_1&=B_1+\Delta(A-1),\\
D&=W_*+C(A-2)+\gamma(4A-5),& D^2&=(A^2-1)C^2+1,\\
D_1&=Q+C_1(A-B)+\alpha(2AB-B^2-1),& D_1^2&=(A^2-1)C_1^2+1,
\end{aligned}
```

```math
\mathrm{Sq}((P_*^2-1)K^2+1),\qquad q(C-KY)^2<K^2.
```

*Proof.* The corrected index test `Pell.yn_eq_iff` identifies $`C_1=\psi_A(B_1)`$. The first coordinates $`D,D_1`$ then give $`W_*=2^{B'}`$ and $`Q=B^{B_1}`$ by `Pell.eq_pow_iff_exists_xn_eq` (`Mrdp.Jones.eq_pow_of_pell_data`). In the other direction `Pell.exists_xn_eq_pow_add` supplies positive multipliers for exponents at least two (`Mrdp.Jones.exists_pell_data_of_eq_pow`). The binomial estimate is the one in §5.3.

The system of §6.3 uses $`q=4`$. To remove the last occurrence of $`\psi_A`$, it already has $`D^2=(A^2-1)C^2+1`$. For $`A>1`$, $`1<B'\le C`$ and either $`2B'\le C`$ or $`B'`$ odd, `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq` replaces $`C=\psi_A(B')`$ by existence of positive $`i,j,o`$ and natural $`E,F,G,H,I`$ with

```math
E=iC^2,\quad F^2=(A^2-1)E^2+1,\quad G=A+F^2(F^2-A),
```

```math
H=B'+jC,\quad I=D+oF,\quad I^2=(G^2-1)H^2+1.
```

Here $`D,F,I`$ are first coordinates, not their squares as in §5.4. This is why the step-down lemma is `Pell.eq_of_xn_modEq_of_modEq`.

### 6.5 Why the count is fifty-eight

The system still contains products of degree greater than two. `Jones/UniversalPair/DegreeTwo.lean` introduces $`22`$ more natural unknowns: $`19`$ intermediate values, two slacks for (D8) and (D21), and one square root for (D20). The intermediate values are

```math
\lambda B,\ b^2,\ c^2,\ c^4,\ Q^2,\ Q^3,\ Q^4,\ c^4Q^3,\ N^2,\ MU,
```

```math
2AB-B^2-1,\ AC_1,\ P_*K,\ YK,\ AC,\ C^2,\ AE,\ F^2,\ GH.
```

Each positive variable $`\varepsilon,\lambda,h,s,w,\varphi,\Delta,\alpha,\gamma,i,j,o`$ is stored as its value minus one. The input $`x`$ has a separate place. Thus the number of unknowns is $`36+22=58`$ (`Mrdp.Jones.UniversalPair.Var.card`).

**Theorem (`Mrdp.Jones.UniversalPair.exists_rep_fiftyEight`).** For each recursively enumerable $`W\subseteq\mathbb N`$ there is an integer polynomial $`P_{58}`$ in the input and $`58`$ unknowns of total degree at most $`4`$ such that, for all $`x\in\mathbb N`$,

```math
P_{58}(x,0)\ge1,\qquad x\in W\iff\exists a\in\mathbb N^{58},\ P_{58}(x,a)=0.
```

*Proof.* `Mrdp.Jones.UniversalPair.Setup.eqns` lists $`46`$ polynomials $`E_j`$ of degree at most two. The corresponding equations (`Mrdp.Jones.UniversalPair.Setup.Eqs`) have a solution exactly when the original system does (`Mrdp.Jones.UniversalPair.Setup.exists_holds_iff_exists_eqs`). In one direction read off the original variables (`Mrdp.Jones.UniversalPair.toSol`); in the other fill the products, slacks and root (`Mrdp.Jones.UniversalPair.Setup.ofSol`). In particular $`1\le B\le A`$ makes $`2AB-B^2-1`$ nonnegative (`Mrdp.Jones.UniversalPair.Setup.Holds.one_le_B`, `Mrdp.Jones.UniversalPair.Setup.Holds.B_le_A`).

After a renaming that puts $`x`$ first, the polynomial is

```math
P_{58}=\sum_{j=1}^{46} E_j^2.
```

Its degree and zero set follow from `Mrdp.Jones.UniversalPair.Setup.totalDegree_jonesPoly_le` and `Mrdp.Jones.UniversalPair.Setup.eval_jonesPoly_eq_zero_iff`. At zero witnesses the equation for the register $`b^2`$ contributes $`(1+x)^4`$. This proves the extra normalization needed in §6.7. Restricting to positive inputs proves `Mrdp.Jones.jonesUniversalPair`.

### 6.6 The pair $`(14,226572)`$

Keep $`g,h,i,j,s,w,\varepsilon,\varphi`$ from §5, add $`\lambda,t,m,\Delta,\alpha`$ from §6 and reserve one unknown for MR75. Of the first thirteen, precisely $`\varepsilon,\lambda,h,s,w,\varphi,i,j`$ must be positive (`Mrdp.Jones.FourteenUnknowns.Vars.Pos`). The others may be zero.

**Theorem (`Mrdp.Jones.FourteenUnknowns.exists_eval_eq_zero_iff_exists_holds`).** For the data of §6.1 with $`4(|P_\alpha|+1)<z`$ for every index and any $`x\in\mathbb N`$, existence of a natural zero of $`P(x,\cdot)`$ is equivalent to existence of these thirteen values with the stated signs and four tests:

```math
\mathrm{Sq}(A_0-E_4^2(A_0^2+1)),\quad \mathrm{Sq}(DFI),\quad JF\mid T',\quad \Gamma(2zQ,X_1)>0.
```

Here $`A_0=(P_*^2-1)K^2+1`$, $`E_4=D_1^2-(A^2-1)C_1^2-1`$ and $`C_1,D_1`$ are given by §6.4. Use the code of §6.2 and the Pell expressions of §5.4 with $`C=B'+W_*+C_1+\varphi`$ (`Mrdp.Jones.FourteenUnknowns.Vars.pell`).

*Proof.* Three choices keep the number of tests at four.

1. **Absorb one equation.** If $`E_4\ne0`$, the first argument is negative. Thus the first square test says exactly that $`A_0`$ is a square and $`E_4=0`$ (`Int.isSquare_sub_sq_mul_iff`).
2. **Use the spare margin.** The gap gives (D8) and the approximation with $`q=4`$. The code can therefore be completed (`Mrdp.Jones.UniversalPair.Setup.Sizes.codePart_fill`). Conversely the stronger coefficient bound gives $`4X_1<3(2zQ)`$ for the intended readings (`Mrdp.Jones.FourteenUnknowns.four_mul_codeTerms_lt`). Together with $`q=16`$ this gives a positive gap.
3. **Share the Pell parameter.** The tests of §5.4 give the binomial divisibility and power of two. They also give $`U^R<A`$ (`Mrdp.Jones.PellVars.Admissible.U_pow_lt_A`), so `Mrdp.Jones.eq_pow_of_pell_data` recovers $`Q=B^{B_1}`$. Conversely choose both sets of Pell data at the same $`A`$. The estimate $`\psi_A(B_1)+2A-2\le\psi_A(B')`$ for $`0<B_1<B'`$ (`Pell.yn_add_two_mul_sub_two_le`) leaves $`\varphi>0`$.

Translate the eight positive variables by one. Substitution into $`M_2`$ gives `Mrdp.Jones.FourteenUnknowns.fourteenPoly`; the last variable is already natural (`Mrdp.Jones.FourteenUnknowns.exists_eval_fourteenPoly_eq_zero_iff`). The degree calculation in §6.8 finishes `Mrdp.Jones.fourteenUnknownsPair`.

### 6.7 The pair $`(9,306000\cdot5^{58}+29196)`$

The normalization $`P_{58}(x,0)\ge1`$ in §6.5 is exactly what §5.1 needs. Apply `Mrdp.Jones.NineUnknowns.Setup.ofPoly` to this quartic and use §5.5. For the resulting polynomial $`M`$ take

```math
P_9(x,z)=M(x,z_1+1,\ldots,z_9+1).
```

`MvPolynomial.eval_aeval_X_add_C` gives the intended evaluation, and `MvPolynomial.totalDegree_aeval_X_add_C_le` shows that the shift cannot increase the degree. The estimate below at $`\nu=58`$ proves `Mrdp.Jones.jonesNineUnknownsPair`.

### 6.8 Counting degrees after substitution

The same estimate controls both small systems. It concerns the polynomial $`M_q`$ of §7.4, not the numerical values of its arguments.

**Theorem (`Dioph.totalDegree_aeval_relationCombiningPoly_le`).** Let $`q,a,s,t,r,e\in\mathbb N`$. Substitute integer polynomials in any common set of variables for the $`q`$ square arguments and for $`S,T,R,n`$ of $`M_q`$. If the former have total degree at most $`2a`$ and the latter degrees at most $`s,t,r,e`$, respectively, then

```math
\deg M_q(A,S,T,R,n)\le 2^q\max\{2s+e,\ 2s+r+\max(2t,4qa)\}.
```

*Proof.* Give each formal square root weight $`a`$. Bound each factor in the sign product of §7.4 and add the weights of its $`2^q`$ factors. Passing from roots to squares and then substituting uses `MvPolynomial.weightedTotalDegree_le_weightedTotalDegree_squareVars` and `MvPolynomial.totalDegree_aeval_le_weightedTotalDegree`.

For the shared Pell expressions suppose $`\deg R\le r_0`$, $`\deg N\le n_0`$, $`\deg\varphi\le c_0`$, $`c_0\ge\max(2,r_0)`$ and $`b,h,i,j,s,w`$ have degree at most one (`Mrdp.Jones.PellVars.DegreeLE`). Put $`d=r_0+4n_0+2`$. The bounds in `Jones/Pell/Degree.lean` are

```math
\begin{aligned}
\deg A_0&\le8r_0+24n_0+14,& \deg(DFI)&\le30d+34c_0+8,\\
\deg(JF)&\le9d+8c_0+2,& \deg T'&\le8d+9c_0+4.
\end{aligned}
```

**Fourteen unknowns.** `Mrdp.Jones.FourteenUnknowns.degreeLE_pell` gives $`(r_0,n_0,c_0)=(90,25,193)`$. The modified first square argument has degree at most $`4208`$ and the second at most $`12330`$. The gap has degree at most $`775`$ (`Mrdp.Jones.FourteenUnknowns.totalDegree_gap`). Thus $`(q,a,s,t,r,e)=(2,6165,3274,3277,775,1)`$ gives

```math
4(2\cdot3274+775+8\cdot6165)=226572
```

(`Mrdp.Jones.FourteenUnknowns.totalDegree_fourteenPoly_le`).

**Nine unknowns.** Put $`v=5^\nu`$. Here $`\deg N\le56v+4`$ and $`\deg R\le152v+16`$ (`Mrdp.Jones.NineUnknowns.totalDegree_N`, `Mrdp.Jones.NineUnknowns.totalDegree_R`). For $`q=2`$ and $`e=1`$ the remaining bounds are

```math
a=8224v+786,\qquad s=4600v+436,\qquad t=4376v+420,\qquad r=1508v+139.
```

They give $`\deg M\le306000v+29196`$ (`Mrdp.Jones.NineUnknowns.totalDegree_nineUnknownsPoly_le`). Both conclusions are upper bounds.

## 7. General tools and where they enter

### 7.1 Digits, carries and pairing

Why does a divisibility test detect a binary carry? Write $`s_2(a)`$ for the sum of the binary digits of $`a`$. Kummer's theorem at two gives

```math
v_2\binom{a+b}{a}=s_2(a)+s_2(b)-s_2(a+b),\qquad v_2\binom{2R}{R}=s_2(R)
```

(`Nat.multiplicity_two_choose_add`, `Nat.multiplicity_two_centralBinom`). In particular $`a\perp_2 b`$ exactly when $`\binom{a+b}{a}`$ is odd (`Nat.odd_choose_add_iff`).

**Theorem (`Nat.land_eq_zero_iff_sq_dvd_centralBinom`).** For $`n,S,T\in\mathbb N`$, let $`N=2^n`$, $`S,T<N`$ and $`R=S(N^2-N)+(T+1)(N^2-1)`$. Then

```math
S\perp_2 T\iff N^2\mid\binom{2R}{R}.
```

*Proof.* By `Nat.two_pow_dvd_centralBinom_iff`, the right side asks whether $`s_2(R)\ge2n`$. Write $`R=(N-1-T)+N(N-1-S)+N^2(S+T)`$. Digit sums add across disjoint blocks (`Nat.digits_sum_add_pow_mul`), and the digit sums of $`a`$ and $`N-1-a`$ add to $`n`$ for $`a<N`$ (`Nat.digits_sum_pow_sub_one_sub_add`). The resulting comparison is $`s_2(S)+s_2(T)\le s_2(S+T)`$, exactly the no-carry condition (`Nat.land_eq_zero_iff_digits_sum_le`).

**Changing the base.** Let $`z=2^p`$, $`B=2^q`$, $`m\le k`$ and $`z^{m+1}+z\le B`$, with all indices natural. Suppose $`e_i\le m`$ are distinct positions in a finite family and $`0\le d_i<z`$ are natural digits. For $`Y\in\mathbb N`$, `Nat.eq_sum_mul_pow_iff` gives

```math
\begin{aligned}
Y=\sum_i d_i B^{e_i}\iff{}&Y\equiv\sum_i d_i z^{e_i}\pmod{B-z},\quad Y<zB^m,\\
&Y\perp_2\sum_{j<k}(B-z)B^j.
\end{aligned}
```

The mask bounds the low digits (`Nat.land_sum_range_mask_eq_zero_iff`); the size bound controls the top one. The congruence then identifies the old reading. The finite-sum expansion and uniqueness lemmas are in `Data/Nat/Digits/FinsetSum.lean`, the block tests in `Data/Nat/Bitwise/NoCarry.lean`, and the two results above in `Data/Nat/Choose/Kummer.lean` and `Data/Nat/Digits/BaseChange.lean`.

**Pairing.** A separate way to store two natural numbers is Cantor's bijection (`Nat.cantorPairEquiv`):

```math
2\pi(a,b)=(a+b)(a+b+1)+2b.
```

`Nat.two_mul_cantorPair` gives the polynomial identity. The map and its inverse are primitive recursive (`Data/Nat/CantorPair.lean`); `Dioph.cantorPair_dioph` gives its Diophantine graph. PosetLaws uses this convention. The Jones constructions use digit codes instead.

### 7.2 Pell equations and the index of a solution

For $`A\in\mathbb N`$, $`A>1`$, define $`\chi_A(n),\psi_A(n)`$ for $`n\in\mathbb N`$ by

```math
\chi_A(n)+\psi_A(n)\sqrt{A^2-1}=(A+\sqrt{A^2-1})^n.
```

These are Mathlib's `Pell.xn` and `Pell.yn`. They satisfy $`\chi_A(n)^2=(A^2-1)\psi_A(n)^2+1`$ (`Pell.xn_sq_eq`). A natural $`C`$ is some $`\psi_A(n)`$ exactly when $`(A^2-1)C^2+1`$ is a square (`Pell.isSquare_yn`, `Pell.exists_yn_eq_of_isSquare`). The bounds `Pell.pow_le_yn_succ` and `Pell.yn_succ_le_pow` read

```math
(2A-1)^n\le\psi_A(n+1)\le(2A)^n.
```

**Theorem (`Pell.eq_pow_iff_dvd`).** For $`A>1`$ and natural $`v,n,w`$ with $`v,n>0`$, $`v^{3n}<A`$ and $`w^3<A`$,

```math
w=v^n\iff 2Av-v^2-1\mid(v^2-1)w\psi_A(n)-v(w^2-1).
```

*Proof.* The congruence at $`v^n`$ is `Pell.dvd_y_mul_pow_sub`. Eliminate the Pell coordinate between the two congruences. The modulus divides $`(wv^n+1)(w-v^n)`$ and is at least $`A`$ (`Pell.le_two_mul_mul_sub`). The two cube bounds force the product to vanish.

**Theorem (`Pell.eq_pow_iff_exists_xn_eq`).** For natural $`A,v,n,w`$ with $`A>1`$, $`0<v<A`$, $`v^n<A`$ and $`w<A`$,

```math
w=v^n\iff\exists\gamma\in\mathbb N,\quad
\chi_A(n)=w+(A-v)\psi_A(n)+\gamma(2Av-v^2-1).
```

*Proof.* The Pell congruence determines $`w`$ modulo a number at least $`A`$. To obtain a natural quotient one needs the sign of the difference. For $`v>0`$ and $`v^n<A`$, `Pell.pow_le_xn_sub_mul_yn` gives $`v^n\le\chi_A(n)-(A-v)\psi_A(n)`$. The inequality is strict for $`n\ge2`$ (`Pell.pow_lt_xn_sub_mul_yn`), hence the quotient in `Pell.exists_xn_eq_pow_add` can then be taken positive.

**Theorem (`Pell.yn_eq_iff`).** Let $`A,B,B_1,C_1\in\mathbb N`$, $`A>1`$ and $`0<B_1\le B<A`$. Then

```math
\psi_A(B_1)=C_1\iff
\mathrm{Sq}((A^2-1)C_1^2+1)\ \land\ C_1\equiv B_1\pmod{A-1}
\ \land\ 0<C_1\le\psi_A(B).
```

*Proof.* The square gives $`C_1=\psi_A(n)`$ for some index. Positivity and growth give $`1\le n\le B`$. The congruence $`\psi_A(n)\equiv n\pmod{A-1}`$ then determines $`n`$ uniquely in this range. The endpoint $`B=A-1`$ explains the strict lower bound (§8.1).

**Step-down.** When the index itself is large, §§5.4 and 6.4 use a second Pell equation. For $`0<p\le q`$, a congruence $`\psi_A(r)\equiv\psi_A(p)\pmod{\chi_A(q)}`$ forces $`r\equiv\pm p\pmod{2q}`$ (`Pell.modEq_of_yn_modEq`). The corresponding first-coordinate lemma is `Pell.modEq_of_xn_modEq`. The auxiliary congruences reduce the alternatives to $`B'\equiv\pm p\pmod{\psi_A(p)}`$. If $`1<B'\le\psi_A(p)`$ and either $`2B'\le\psi_A(p)`$ or $`B'`$ is odd, then $`p=B'`$ (`Pell.eq_of_modEq_or_add_modEq`). The two complete arguments are `Pell.eq_of_yn_modEq_of_modEq` and `Pell.eq_of_xn_modEq_of_modEq` in `NumberTheory/PellMatiyasevic/StepDown.lean`.

### 7.3 From a polynomial to a quadratic system

A Diophantine representation initially gives a polynomial *function*. `Poly.mvPolynomialEquiv` identifies these functions with formal integer polynomials. We can now speak of individual monomials and their total degree.

For $`n`$ variables and a bound $`\delta`$, give each monomial of degree from $`2`$ through $`\delta`$ a register $`w_\alpha`$ (`MvPolynomial.MonomialRegister`). There are

```math
\sum_{t=2}^{\delta}\binom{n+t-1}{t}
```

such registers (`MvPolynomial.MonomialRegister.card_eq_sum_choose`). Remove one factor $`y_i`$ from each monomial and call the remainder its parent. Impose $`w_\alpha=w_{\mathrm{parent}(\alpha)}y_i`$, with degree-one parents read directly from $`y`$. The equations force $`w_\alpha=y^\alpha`$ (`MvPolynomial.MonomialRegister.forall_eq_parent_mul_iff`).

**Theorem (`Dioph.exists_degree_four`).** For finite $`I`$ and a Diophantine $`S\subseteq\mathbb N^I`$, there are $`m\in\mathbb N`$ and an integer polynomial $`P`$ in $`I`$ and $`m`$ further variables, of degree at most four, nonnegative at every integer point, such that for each $`x\in\mathbb N^I`$,

```math
P(x,0)\ge1,\qquad x\in S\iff\exists z\in\mathbb N^m,\ P(x,z)=0.
```

*Proof.* Choose $`\delta`$ at least the degree of a defining polynomial. Replace its nonlinear monomials by their registers (`MvPolynomial.linearize`). The result is affine and agrees with the polynomial at the prescribed register values (`MvPolynomial.totalDegree_linearize_le`, `MvPolynomial.eval_linearize`). Natural inputs give natural register values (`MvPolynomial.exists_natCast_registerSystem_iff`). Sum the squares of the quadratic register equations and the affine equation, then add the normalization of §5.1. `MvPolynomial.totalDegree_sum_sq_le` bounds the degree. More generally, universal systems of degree at most $`d`$ in $`\nu`$ unknowns give the universal pair $`(\nu,2d)`$ (`Mrdp.IsUniversalPair.of_system`).

**Extracting a coefficient.** `NumberTheory/Dioph/Coding.lean` uses the multinomial expansion `Polynomial.sum_C_mul_X_pow_pow`. If the exponent sums distinguish the multi-indices, multiplying by a sum with complementary exponents selects a prescribed linear combination of coefficients (`Polynomial.coeff_sum_C_mul_X_pow_pow_mul_sum`). The powers of five in §5.1 ensure this injectivity.

**Theorem (`Polynomial.land_eq_zero_iff_coeff_eq_zero`).** Let $`B=2^k`$ with $`k>0`$. Let $`f\in\mathbb Z[X]`$ have natural degree less than $`L`$ and $`2|[X^i]f|<B`$ for every $`i`$. If $`E\in\mathbb N`$ satisfies $`E=2f(B)+B\sum_{i<L}B^i`$, then for every $`K\in\mathbb N`$,

```math
E\perp_2 (B-2)B^K\iff [X^K]f=0.
```

*Proof.* For $`K<L`$, divide $`E`$ by two. The digit at $`K`$ is $`B/2+[X^K]f`$, strictly between $`0`$ and $`B`$. The mask tests whether all bits below its leading place vanish. The only such digit is $`B/2`$ (`Nat.land_two_pow_sub_one_eq_zero_iff`). Above the last coefficient both tests hold automatically.

### 7.4 MR75: one unknown for several relations

How can one polynomial check several square conditions without a new unknown for each root? Multiply over every choice of signs. The product forgets the signs, but its vanishing still forces one signed sum to be rational.

**Theorem (`Dioph.exists_eval_relationCombiningPoly_eq_zero_iff`).** For every $`q\in\mathbb N`$ there is an integer polynomial $`M_q`$ (`Dioph.relationCombiningPoly`) such that for all $`A_0,\ldots,A_{q-1},S,T,R\in\mathbb Z`$ with $`S\ne0`$,

```math
\exists n\in\mathbb N,\ M_q(A,S,T,R,n)=0
\iff S\mid T\ \land\ R>0\ \land\ \forall i<q,\ \mathrm{Sq}(A_i).
```

*Proof.* Put $`a_i^2=A_i`$ and $`W=1+\sum_{i<q}a_i^4`$. For a sign vector $`\varepsilon\in\{-1,1\}^q`$ put $`K_\varepsilon=T^2+W^q+\sum_{i<q}\varepsilon_i a_i W^i`$. The defining identity is

```math
M_q(a^2,S,T,R,n)=\prod_{\varepsilon\in\{-1,1\}^q}
\bigl(S^2n+T^2-S^2(2R-1)K_\varepsilon\bigr).
```

1. **Remove the formal roots.** Negating any $`a_i`$ permutes the factors (`Dioph.negVar_relationCombiningProdPoly`). Over the integers this leaves only even powers in that variable (`MvPolynomial.mem_range_squareVars_of_negVar_eq`). This gives the polynomial and its evaluation identity (`Dioph.aeval_relationCombiningPoly`).
2. **Force the roots to be integers.** At a zero choose complex square roots. Some factor vanishes. Since $`S\ne0`$ and $`2R-1\ne0`$, the signed sum is rational. Also $`|A_i|<W`$. Thus `Int.isSquare_of_sum_mul_pow_eq_ratCast` gives every square condition (`Dioph.isSquare_of_eval_relationCombiningPoly_eq_zero`). The argument for this implication is below.
3. **Recover divisibility and sign.** Now take integer roots. The absolute value of the signed sum is at most $`W^q-1`$ (`Int.abs_sum_mul_pow_le`), so $`K_\varepsilon\ge T^2+1`$. The vanishing factor implies $`S^2\mid T^2`$ and $`2R-1>0`$, hence $`S\mid T`$ and $`R>0`$ (`Dioph.dvd_and_pos_of_relationCombiningProd_eq_zero`).
4. **Construct a zero.** Conversely write $`T=St`$ and take nonnegative roots and all positive signs. Then $`n=(2R-1)K_\varepsilon-t^2\ge0`$, and the corresponding factor vanishes.

**Why a rational sum detects every nonsquare.** For any nonzero rational nonsquare there is a homomorphism $`\eta:\mathbb Q^\times\to\{\pm1\}`$ that sends it to $`-1`$: use the sign or the parity of a prime valuation (`Rat.exists_monoidHom_eq_neg_one_of_not_isSquare`). A square root from the negative class does not lie in the field generated by roots from the positive class (`IntermediateField.notMem_adjoin_of_sq_eq`). Hence in a rational sum the terms with $`\eta(A_i)=-1`$ must sum to zero (`IntermediateField.sum_mul_eq_zero_of_sum_mem_bot`). But the largest nonzero term in that class dominates all earlier terms: its root has modulus at least one and every root has modulus at most $`W-1`$ (`RCLike.sum_mul_pow_ne_zero`). This contradiction excludes every nonsquare.

## 8. Corrections and differences from the sources

The printed formulas and the Lean statements differ at a few points that affect the proofs. The most consequential difference is a missing positivity hypothesis.

### 8.1 The Pell index and the step-down equations

**Jones, Lemma 2.23.** Drop $`C_1>0`$ from `Pell.yn_eq_iff` (§7.2) and take $`A>1`$, $`B_1=B=A-1`$, $`C_1=0`$. The square is $`1`$, the congruence holds and $`C_1\le\psi_A(B)`$, yet $`\psi_A(A-1)>0`$. In §6.4 the required positivity follows from $`C_1=B_1+\Delta(A-1)`$.

**Jones, (D33), (D35), (D37).** The equations used in `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq` are

```math
E=iC^2,\qquad G=A+F^2(F^2-A),\qquad I^2=(G^2-1)H^2+1.
```

The extra $`1`$ printed in (D33) would obstruct $`C\mid E`$. The initial $`A^2`$ in the remark after Lemma 2.28 would not in general give $`G\equiv A\pmod{F^2}`$; (D35) has $`A`$. The coefficient in (D37) must be $`G^2-1`$, not $`G-1`$, for the Pell equation at $`G`$.

**Jones, (M5).** The formula is clipped in the scan. The complementary exponents $`B_1-e(\alpha)`$ of §5.1 reconstruct it from (3.10) and (4.6). The coefficient identity `Mrdp.Jones.NineUnknowns.Setup.coeff_top` checks this choice.

### 8.2 Bounds in the nine-unknown construction

The proof must control the code before it knows that its digits are valid. Jones uses $`m^*=\max_\alpha|P_\alpha|`$ and $`2(2+\nu)^\delta m^*<\beta`$. The construction of §5.1 instead uses

```math
m=\sum_{|\alpha|=4}|P_\alpha|,\qquad 2^8(\nu+2)^4(m+1)\le\beta.
```

This suffices for $`S_1<N_1`$ under just $`x<b`$ and $`g<2bB^{5^\nu}`$ (`Jones/NineUnknowns/Quantities.lean`). Doubling Jones's offset expression avoids division by two. The hypotheses $`R,N\ge\max(8,b)`$ hold even without the digit bounds, for $`b\ge1`$ (`Mrdp.Jones.NineUnknowns.Setup.size_conditions`).

The distinction between $`q=4`$ and $`q=16`$ in §5.3 matters. The former recovers Jones's (B3), while the latter lets §5.4 combine the approximation with a strict bound on the code. No nonnegativity hypothesis on the dividend is needed in MR75. Positivity of $`g`$ comes from the normalization of the quartic; positivity of the ninth unknown comes from the shift in §5.5.

### 8.3 Different forms of the arithmetic lemmas

**Davis.** The bounded quantifier runs over $`0\le k<y`$, not $`1,\ldots,y`$. Witnesses may equal $`u`$. A monotone majorant replaces the polynomial made from absolute coefficients (`Poly.exists_monotone_majorant`). For undecidability §3.3 uses the halting problem rather than diagonalization over a universal Diophantine set.

**Jones, Lemmas 2.8–2.10.** The mask in §7.1 covers $`j<k`$ with $`k\ge m`$, under $`z^{m+1}+z\le B`$. This includes the shorter mask needed in §6.2. In a concatenation with low block size $`2^n`$ only the low blocks have to be smaller than $`2^n`$ (`Nat.land_add_two_pow_mul_eq_zero_iff`). This matters for $`\ell+eQ`$, where $`e`$ need not be below $`Q`$. The single-digit test of §7.3 requires a strictly positive digit.

**Jones, Lemma 2.22 and the system (D1)–(D37).** Both power tests in §7.2 fix $`A`$ rather than quantify it away. The second one provides natural multipliers, positive when the exponent is at least two. In the full system the twelve variables listed in §6.5 must be positive; $`c,e,g,\ell,m,t`$ need only be natural. In particular the code $`g`$ may vanish. The inequality (D21) is written without denominators as $`4(C-KY)^2<K^2`$.

### 8.4 Relation combining in MR75

MR75 uses conjugation over a quadratic field in the irrationality argument of Theorem 1. The proof in §7.4 uses a multiplicative character instead. The field argument in `FieldTheory/Multiquadratic.lean` works over a field of characteristic different from two; `NumberTheory/SqrtSum.lean` supplies the characters for rational numbers.

In Theorem 3 of MR75 the divisor, dividend and positive number are called $`B,C,D`$. Here they are $`S,T,R`$. The first radicand has index $`0`$, so its root has weight $`W^0=1`$. The sign product determines the polynomial by substitution of squares (`Dioph.exists_squareVars_eq_relationCombiningProdPoly`); the degree estimate of §6.8 does not require its expansion.

### 8.5 Which degree bounds belong to which construction?

Jones's Theorem 4 announces two pairs whose calculations are omitted on p. 570. The proved bounds in Mrdp refer to the specific polynomials of §§6.6–6.7.

| Unknowns | Jones's announced bound | Bound proved in Mrdp |
|---|---|---|
| $`9`$ | $`1.6\cdot10^{45}`$ | $`306000\cdot5^{58}+29196`$ |
| $`14`$ | $`2.0\cdot10^5`$ | $`226572<2^{18}`$ |

For nine unknowns Jones gives $`47216\cdot5^\nu+9728`$ on p. 563 for his variant. The proof in §6.8 counts the degrees of the actual substitutions into the polynomial of §7.4. For fourteen unknowns the stronger choice of $`z`$ gives the margin for (D8) in §6.6; the inequality (D8) itself is unchanged.

## 9. What is not formalized

A universal pair gives a polynomial for each recursively enumerable set. Jones's universal *equation* in §4 of the paper would give a single polynomial with additional parameters to select the set. In §6.1 the values $`z,u,y`$ are constants of the chosen representation. The statements here do not assert that stronger uniformity.

The remaining pairs of Jones's Theorem 4 are outside these proofs. They include

```math
(38,8),\ (32,12),\ (29,16),\ (28,20),\ (26,24),\ (25,28),\ (24,36),\ (21,96),\ (19,2668)
```

and the pairs with $`10`$ through $`13`$ unknowns. The count $`(57,4)`$ ignores the degree of the input and is not the convention of §2.2. Jones's Corollary 2.29 and Theorems 1–3 and 5, and the reduction to thirteen unknowns in MR75, are also outside the scope of Mrdp.

## 10. Sources

Page numbers in the guide refer to the printed articles. The following references identify the parts used in the proofs.

- **DPRM and Hilbert's tenth problem (§3).** M. Davis, *Hilbert's tenth problem is unsolvable*, American Mathematical Monthly 80 (1973), 233–269, §§4–8, especially Theorems 4.1, 5.1 and 7.4.
- **Negativity on a rational grid (§3.5).** H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism densities*, Journal of the American Mathematical Society 24 (2011), Lemma 5.1.
- **Universal equations (§§4–6).** J. P. Jones, *Universal Diophantine equation*, Journal of Symbolic Logic 47 (1982), 549–571. Section 2 gives the arithmetic lemmas, §3 gives (3.14), and §§4–5 give the construction for $`(58,4)`$ and Theorem 4.
- **Relation combining and step-down (§§7.2, 7.4).** Yu. Matijasevič and J. Robinson, *Reduction of an arbitrary diophantine equation to one in 13 unknowns*, Acta Arithmetica 27 (1975), 521–553. See §1, Theorems 1 and 3, pp. 525–527, and the step-down lemmas of §2.
- **Mathlib.** `Mathlib/NumberTheory/Dioph.lean` supplies Diophantine sets and exponentiation; `Mathlib/NumberTheory/PellMatiyasevic.lean` supplies the Pell sequences. `Mathlib/Computability/Halting.lean` supplies the halting problem used in §3.3.
