# Reading Guide: ComputableAnalysis

A program can name a real number by returning a rational approximation at each requested
precision. What can we decide from such names? Strict inequality has a finite witness.
Equality can fail even to be computably enumerable.

For a function on a relatively open subset of $`[0,1]`$, a name returns a rational polygon
on each closed interval certified to lie in the domain. ComputableAnalysis shows how to
obtain these certificates, how to construct names from Lipschitz bounds, and how to compute
a quotient when the denominator is positive.

## 1. Where to start

| Section | Subject | Main theorems |
|---|---|---|
| 1 | Representations and checks | — |
| 2 | Which searches must terminate? | `REPred.exists_partrec_choice`, `REPred.exists_computable_choice` |
| 3 | Primitive recursive arithmetic and finite tables | `Primrec.nat_subtype_ofNat`, `Primrec.int_mul`, `Primrec.rat_divInt`, `Primrec.mvPolynomial_eval` |
| 4 | Witnesses, program parameters and halting | `rePred_iff_exists_computablePred`, `Nat.Partrec.Code.exists_computable_evalDecode_eq`, `REPred.manyOneReducible_haltSet` |
| 5 | Real numbers, bounds and comparison | `computableRealOn_iff_exists_bounds`, `Real.exists_partrec_lt`, `exists_computableRealOn_not_rePred_eq_zero` |
| 6 | Computation from finite prefixes | `Partrec.evalPrefix` |
| 7 | Open sets, finite covers and compactness | `effectivelyOpenUnit_iff`, `rePred_isCertifiedInterval`, `IsUnitOpenName.exists_isCertifiedInterval_iff` |
| 8 | Polygon comparison and interpolation | `RatPolygon.forall_le_add_iff`, `RatPolygon.exists_computable_approx` |
| 9 | Continuous functions and quotients | `IsComputableContinuousFor.continuousOn`, `exists_computable_isComputableContinuousFor_of_lipschitz`, `IsComputableContinuousFor.exists_computable₂_div` |
| 10 | Scope of the representations | — |

**How to read.** For real numbers, start at §5 and refer to §§2–4 for the searches. Section 6
stands alone. Sections 7 and 8 are independent of each other; §9 combines their results with
the uniform program construction of §4.2. Paths beginning with `Real/`, `Primrec/` or `Rat/`
are relative to `src/ComputableAnalysis/Computability/`.

**Trust base.** Read `PartrecCode/Enum.lean` for program inputs and outputs, `Real/Name.lean`
for real names, and `Oracle/Prefix.lean` for prefix machines. For functions, read
`Real/Open.lean`, `Real/Certified.lean`, `Real/Polygon.lean` and `Real/ContinuousOn.lean`.
The statements are in the modules with their proofs. ComputableAnalysis has no separate
challenge or Comparator suite and no `scripts/PrintAxioms.lean`. After importing
`src/ComputableAnalysis.lean`, Lean's axiom inspection command checks each declaration
individually. The expected axioms are propositional extensionality, classical choice and
quotient soundness.

## 2. Which searches must terminate?

A test that eventually confirms every true instance need not reject a false one. The
difference matters when a search is used to produce a name that must answer every request.

Throughout, discrete input and output types such as $`A,B`$ carry natural-number encodings
(`Primcodable`): decoding a number and re-encoding the optional result is primitive
recursive. A *decidable* predicate (`ComputablePred`)
has a total computable truth test. A *computably enumerable* predicate, or c.e. predicate
(`REPred`), has a program that halts exactly on the true instances. A uniform assertion about
$`R(a,b)`$ means a single algorithm on pairs, not a choice of algorithm for each $`a`$.

**Search (`REPred.exists_partrec_choice`).** For a c.e. relation $`R\subseteq A\times B`$
there is a partial computable map $`s:A\rightharpoonup B`$ such that

```math
a\in\mathop{\mathrm{dom}}(s)\quad\Longleftrightarrow\quad \exists b,\ R(a,b),
\qquad s(a)=b\quad\Longrightarrow\quad R(a,b).
```

*Proof.* Give the relation a program (`REPred.exists_code`). Search pairs of a candidate
code and a time bound. Decode the candidate and test whether the program confirms it within
the bound. This interleaves searches: one unsuccessful candidate cannot block a later one.
Projection therefore preserves computable enumerability (`REPred.exists`). If every $`a`$
has a witness, the selector is total (`REPred.exists_computable_choice`). It need not choose
the least witness.

In §5 the approximation program is total even where its accuracy is not specified. In §9
a polygon program need only answer on certified inputs. The same search principle serves
both, but the termination hypotheses are different.

## 3. Primitive recursive arithmetic

A rational inequality is a finite test only after the representation of rationals has been
fixed. The key step is to recover a reduced fraction from its rank among valid codes.

### 3.1 Natural numbers and bounded search

A primitive recursive function (`Primrec`, or `Primrec₂` for two arguments) is built on
codes by composition and primitive recursion. Bounded search suffices for the arithmetic
below. In particular $`(a,k)\mapsto a^k`$ is primitive recursive (`Primrec.nat_pow`). The
$`k`$-th bit tests whether $`\lfloor a/2^k\rfloor`$ is odd (`Primrec.nat_testBit`), and the
binary length counts $`k\le a`$ with $`2^k\le a`$ (`Primrec.nat_size`). It is zero at zero.
The greatest common divisor is the largest common divisor at most $`a+b`$
(`Primrec.nat_gcd`); the bound also gives $`\gcd(0,0)=0`$.

**Bounded enumeration (`Primrec.nat_subtype_ofNat`).** Let $`S\subseteq\mathbb N`$ be
infinite with primitive recursive membership. Put $`C(x)=\#\{j<x:j\in S\}`$. If a primitive
recursive $`b:\mathbb N\to\mathbb N`$ satisfies $`n<C(b(n))`$ for every $`n`$, then the
increasing enumeration $`s_0,s_1,\ldots`$ is primitive recursive:

```math
s_n=\max\{x\le b(n): C(x)\le n\}.
```

*Proof.* The count is primitive recursive (`Primrec.nat_count`) and $`C(s_n)=n`$
(`Nat.Subtype.count_ofNat`). Every larger $`x`$ counts $`s_n`$ as well. Thus a bounded
maximum finds precisely the desired element. The bound, not just infinitude, is the
hypothesis used for primitive recursion.

### 3.2 Integers and finite tables

**Integer arithmetic (`Primrec.int_add`, `Primrec.int_mul`).** Addition and multiplication
on $`\mathbb Z`$ are primitive recursive for the coding

```math
m\longmapsto 2m,\qquad -(m+1)\longmapsto 2m+1\qquad(m\in\mathbb N).
```

*Proof.* Parity and halving recover $`z^+=\max(z,0)`$ and $`z^-=\max(-z,0)`$
(`Primrec.int_toNat`, `Primrec.int_neg_toNat`). Form the difference of two naturals in
$`\mathbb Z`$ (`Primrec.int_natCast_sub`). For a product use

```math
xy=(x^+y^++x^-y^-)-(x^+y^-+x^-y^+).
```

Exchanging the parts negates the integer (`Primrec.int_neg`); adding them gives its
absolute value (`Primrec.int_natAbs`). Comparing parts gives order (`Primrec.int_le`), and
`Primrec.int_div` handles Euclidean division. `Primrec.int_sign` returns the sign.

For finite lists, membership (`PrimrecRel.list_mem`) and counting with decidable equality
(`Primrec.list_count`) reduce to bounded tests. Folding primitive recursive operations gives
sums and products (`Primrec.list_sum_of_add`, `Primrec.list_prod_of_mul`) and an optional
minimum (`Primrec.list_min?`). Mapping a computable family over a computable list is
computable even without a primitive recursion hypothesis (`Computable.list_map`).

**Finite tables (`List.mem_listsOver`, `Primrec.list_listsOver`).** Given a list $`C`$ and
$`m\in\mathbb N`$, `List.listsOver` computes by primitive recursion a list $`T(C,m)`$ with

```math
t\in T(C,m)\quad\Longleftrightarrow\quad
\lvert t\rvert=m\ \land\ \forall x\in t,\ x\in C.
```

*Proof.* At length zero list just the empty table. At the next length prepend every member
of $`C`$ to every previous table. For reading two positions encoded by one natural number,
`List.lookupPair` unpairs the number and looks up both entries (`Primrec.list_lookupPair`).

### 3.3 Rationals and polynomials

There are two codes to distinguish. The raw code of the reduced fraction $`z/d`$ pairs the
integer code of $`z`$ with $`d`$. The code used for computation is its rank among valid raw
codes, not the raw code itself. This is the `Denumerable` representation used by the
`Primcodable` instance. The distinction applies to all rational inputs to programs in §4.

**Rational coding (`Primrec.rat_num`, `Primrec.rat_den`, `Primrec.rat_divInt`).** The reduced
numerator and positive denominator are primitive recursive in the rank. Conversely the map
from two integers to their rational quotient is primitive recursive, with value zero for
zero denominator. For a reduced fraction the rank is

```math
\#\{r<\langle\mathrm{code}(z),d\rangle:
 r=\langle\mathrm{code}(u),v\rangle\text{ for some }u\in\mathbb Z,\ v>0,\ \gcd(\lvert u\rvert,v)=1\}.
```

*Proof.* `Nat.Subtype.denumerable_encode` identifies the rank with this count;
`Nat.Subtype.denumerable_ofNat` identifies decoding with increasing enumeration. These are
the two representation lemmas of `Rat/Bridge.lean`. Validity is primitive recursive by
§§3.1–3.2. The raw codes with denominator $`1`$ and numerator codes $`0,\dots,n`$ all lie
below $`\langle n,1\rangle+1`$. Apply §3.1 to recover the raw code and unpair it. In the
other direction normalize the fraction and count valid codes below its raw code.

`Rat/Arith.lean` now works with fractions. Addition uses a common denominator
(`Primrec.rat_add`); multiplication and inversion use integer products and exchange of
numerator and denominator (`Primrec.rat_mul`, `Primrec.rat_inv`). Positive denominators
permit cross-multiplication (`Primrec.rat_le`, `Primrec.rat_lt`). Integer division gives
floor and ceiling (`Primrec.rat_floor`, `Primrec.rat_ceil`). The precision $`2^{-k}`$ is
primitive recursive in $`k`$ (`Primrec.rat_inv_two_pow`). The least entry of a nonempty
rational list belongs to it and bounds all entries below (`Rat.listMin_mem`, `Rat.listMin_le`);
the default on the empty list is zero (`Rat.listMin_nil`).

**Polynomial evaluation (`Primrec.mvPolynomial_eval`).** Fix any index set $`I`$ and
$`p\in\mathbb Q[X_i:i\in I]`$. If $`v_i:A\to\mathbb Q`$ is primitive recursive for each
$`i`$, then so is

```math
a\longmapsto p((v_i(a))_{i\in I}).
```

*Proof.* Constants, sums and products preserve primitive recursiveness. Only the variables
of the fixed polynomial enter the induction. No uniform coding of $`I`$ is assumed.
`Primrec/Tactic.lean` automates such composition proofs; for example `Primrec.fun_listMap`
handles a list map whose entries depend on the input parameter.

## 4. Codes and computably enumerable predicates

A witness, an enumeration and a halting test describe the same kind of set. The uniform
version also produces program codes from parameters.

### 4.1 Witnesses and enumerations

**Theorem (`rePred_iff_exists_computablePred`, `rePred_iff_exists_computable_enumeration`).**
For $`p\subseteq A`$, the following conditions are equivalent. Here $`\bot`$ means that a
stage prints nothing; the enumeration itself is total.

```math
\begin{aligned}
&p\text{ is c.e.}\\
\Longleftrightarrow\quad &\exists\text{ decidable }R\subseteq A\times\mathbb N,\quad
  \forall a,\ p(a)\leftrightarrow\exists t,\ R(a,t)\\
\Longleftrightarrow\quad &\exists\text{ computable }v:\mathbb N\to A\sqcup\{\bot\},\quad
  \forall a,\ p(a)\leftrightarrow\exists n,\ v(n)=a.
\end{aligned}
```

*Proof.* Take $`t`$ to bound the computation confirming $`p(a)`$. The bounded test is even
primitive recursive (`REPred.exists_primrecPred`). At stage $`n`$, try to decode $`(a,t)`$;
print $`a`$ if the test succeeds and nothing otherwise. Conversely, search for a witnessing
stage by §2. The empty set has a silent enumeration. For a nonempty decidable set the image
under a computable map is the range of a computable sequence without silent stages
(`ComputablePred.exists_computable_range_eq_image`): use one fixed image point as default.

For c.e. predicates, computable substitution preserves the halting test (`REPred.preimage`).
Wait for both confirmations for conjunction (`REPred.and`), or interleave them and accept
the first for disjunction (`REPred.or`). On a computable finite list one common time bound
suffices for all confirmations (`REPred.forall_mem_list`). For decidable predicates,
finite existential search is decidable (`ComputablePred.exists_mem_list`).

One consequence is a useful incompleteness test (`REPred.exists_and_not_of_not_rePred`).
If $`q`$ is c.e. but $`q\cap V`$ is not, every c.e. $`S\subseteq V`$ misses some member of
$`q\cap V`$. Otherwise $`q\cap S=q\cap V`$ would be c.e.

### 4.2 Fixing a parameter in a program

Write $`U_c(b)`$ for the partial value `Nat.Partrec.Code.evalDecode`: run program $`c`$ on
the code of $`b`$ and decode the output. Failure to decode gives no value. The set it lists
(`Nat.Partrec.Code.enum`) is $`\mathrm{enum}(c)=\{y:\exists n\in\mathbb N,\ U_c(n)=y\}`$.
Evaluation is partial computable jointly in code and input (`Nat.Partrec.Code.evalDecode_part`).
Its graph is c.e. (`Nat.Partrec.Code.rePred_mem_evalDecode`), hence so is membership in the
enumerated set (`Nat.Partrec.Code.rePred_mem_enum`).

**The s-m-n theorem (`Nat.Partrec.Code.exists_computable_evalDecode_eq`).** For every partial
computable $`f:A\times B\rightharpoonup C`$ there is a total computable map $`g`$ from
$`A`$ to program codes such that

```math
\forall a\in A,\ \forall b\in B,\qquad U_{g(a)}(b)\simeq f(a,b).
```

Here $`\simeq`$ includes simultaneous undefinedness. Producing the code does not require
running it to completion.

*Proof.* First construct a program on a pair of natural numbers. Fix the encoded first
argument by currying (`Nat.Partrec.Code.exists_computable_eval_eq_of_partrec`). For general
$`B,C`$, decode the second argument before running $`f`$ and encode each defined result.
The outer decoding recovers the result. A dummy parameter gives a single code for each
partial computable map (`Nat.Partrec.Code.exists_evalDecode_eq`).

**Uniform enumeration (`Nat.Partrec.Code.exists_computable_enum_eq`).** For any c.e.
$`R\subseteq A\times B`$ a computable map $`a\mapsto c_a`$ satisfies

```math
\mathrm{enum}(c_a)=\{b\in B:R(a,b)\}.
```

*Proof.* Decode a candidate, wait for confirmation and return that candidate. Apply s-m-n.
Returning a fixed value instead yields codes whose raw computations halt on the code of
$`b`$ exactly when $`R(a,b)`$ holds (`Nat.Partrec.Code.exists_computable_eval_dom_iff`).

### 4.3 Two complete halting sets

Let $`\Phi_e`$ denote the natural-number program numbered $`e`$. Define
$`H_0=\{e:\Phi_e(0)\downarrow\}`$ (`Nat.Partrec.Code.haltSet`) and
$`H_\Delta=\{e:\Phi_e(e)\downarrow\}`$ (`Nat.Partrec.Code.diagonalHaltSet`).

**Completeness (`REPred.manyOneReducible_haltSet`, `REPred.manyOneReducible_diagonalHaltSet`).**
Both sets are c.e., neither is decidable, and neither complement is c.e. For every c.e.
$`p\subseteq A`$ there is a total computable $`h:A\to\mathbb N`$ with

```math
p(a)\quad\Longleftrightarrow\quad h(a)\in H_0
\quad\Longleftrightarrow\quad h(a)\in H_\Delta.
```

*Proof.* Simulate the specified input (`Nat.Partrec.Code.rePred_haltSet`,
`Nat.Partrec.Code.rePred_diagonalHaltSet`). For the reductions, construct a program that
ignores its input and waits for $`p(a)`$ (`Nat.Partrec.Code.exists_computable_eval_dom_iff_forall`).
Its number works for both tests. A recognizer of the diagonal complement would contradict
its own behaviour at its own number (`Nat.Partrec.Code.not_rePred_not_diagonalHaltSet`).
The fixed-input complement is also not c.e. (`Nat.Partrec.Code.not_rePred_not_haltSet`).
A decision algorithm would recognize the complement. Computable preimages carry these
obstructions to any target of the respective reductions
(`Nat.Partrec.Code.not_rePred_of_manyOneReducible`, `Nat.Partrec.Code.not_computablePred_of_manyOneReducible`).

## 5. Computable reals

A real name supplies an error bound, not just convergence. This makes a strict comparison
recognizable at a finite stage.

### 5.1 Names and bounds

A *Cauchy name* of $`x\in\mathbb R`$ (`Real.IsCauchyName`) is a sequence
$`q:\mathbb N\to\mathbb Q`$ such that

```math
\forall n\in\mathbb N,\qquad \lvert q_n-x\rvert\le 2^{-n}.
```

The sequence converges to $`x`$ (`Real.IsCauchyName.tendsto`), so the value is unique
(`Real.IsCauchyName.unique`). Replacing $`n`$ by any $`m(n)\ge n`$ preserves the estimate
(`Real.IsCauchyName.comp_of_le`). A real is computable (`Real.IsComputable`) if it has a
computable name. A family $`f:A\to\mathbb R`$ is computable on $`S\subseteq A`$
(`ComputableRealOn`) if one total computable $`q(a,n)`$ names $`f(a)`$ for all $`a\in S`$.

**Theorem (`computableRealOn_iff_exists_bounds`).** Such a family is computable on $`S`$
if and only if there are total computable rational functions $`l,u`$ on $`A\times\mathbb N`$
with

```math
\begin{aligned}
&\forall a\in S,\ \forall n,\qquad l(a,n)\le f(a)\le u(a,n),\\
&\forall a\in A,\ \forall k,\ \exists n,\qquad u(a,n)-l(a,n)\le 2^{-k}.
\end{aligned}
```

*Proof.* From a name take $`q(a,n)\mp 2^{-n}`$ as bounds (`ComputableRealOn.exists_bounds`).
Conversely, search for a sufficiently small gap by `REPred.exists_computable_choice` and
return the lower bound (`ComputableRealOn.of_bounds`). The bounds need not be monotone.
The second line applies even outside $`S`$ so that the search is total. A one-point
parameter type gives `Real.isComputable_iff_exists_bounds`.

**Theorem (`ComputableRealOn.of_rePred`).** Suppose $`A\setminus S`$ is c.e. and two c.e.
relations $`L,U\subseteq A\times\mathbb Q`$ satisfy, for each $`a\in S`$,

```math
\{r:r<f(a)\}\subseteq L_a\subseteq\{r:r\le f(a)\},\qquad
\{r:f(a)<r\}\subseteq U_a\subseteq\{r:f(a)\le r\}.
```

Then $`f`$ is computable on $`S`$. Neither relation has to settle equality.

*Proof.* Search simultaneously for evidence that $`a\notin S`$ or a pair of listed bounds
with gap at most $`2^{-k}`$. Outside $`S`$ the first test suffices; inside, density supplies
strict rational bounds close enough. Conversely a computable family gives c.e. tests for
both strict cuts on $`S`$ (`ComputableRealOn.rePred_ratCast_lt`, `ComputableRealOn.rePred_lt_ratCast`).
For example $`r<x`$ iff $`r+2^{-n}<q_n`$ for some $`n`$ (`Real.IsCauchyName.ratCast_lt_iff`).

### 5.2 Arithmetic with an error budget

**Theorem (`ComputableRealOn.mul`, `ComputableRealOn.div`).** If $`f,g`$ are computable on
$`S`$, so are their sum, difference and product. For the quotient it suffices to have a
total computable $`m:A\to\mathbb N`$ with

```math
\forall a\in S,\qquad 2^{-m(a)}\le\lvert g(a)\rvert.
```

*Proof.* Addition uses precision $`n+1`$ for both inputs (`ComputableRealOn.add`);
negation preserves the error (`ComputableRealOn.neg`), hence subtraction follows
(`ComputableRealOn.sub`). For multiplication compute
$`B=\lceil\lvert q_f(a,0)\rvert\rceil+\lceil\lvert q_g(a,0)\rvert\rceil+2`$.
This bounds both true magnitudes. Use precision $`n+B+1`$ for each factor; with input error
$`\delta`$ the product error is at most $`2B\delta+\delta^2`$. For inversion take precision
$`n+2m(a)+1`$. The approximate denominator has magnitude at least $`2^{-m(a)-1}`$, so the
reciprocal error is at most $`2^{-n}`$ (`ComputableRealOn.inv`). Multiply by the numerator.

### 5.3 Strict order and equality

A program names $`x`$ (`Nat.Partrec.Code.IsNameOf`) if its decoded outputs form a total
Cauchy name. Existence of such a code is equivalent to computability of $`x`$
(`Real.isComputable_iff_exists_isNameOf`).

**Comparison (`Real.exists_partrec_lt`).** One partial computable Boolean function of two
codes $`c,d`$ naming $`x,y`$ respectively satisfies

```math
D(c,d)=\begin{cases}1&x<y,\\0&y<x,\\\text{undefined}&x=y.\end{cases}
```

*Proof.* With names $`q,p`$, search for $`q_n+2\cdot 2^{-n}<p_n`$ or the reverse. The first
condition occurs exactly when $`x<y`$ (`Real.IsCauchyName.lt_iff`). At equality neither
condition occurs. For a family, comparison with zero determines the sign at every nonzero
member of $`S`$ (`ComputableRealOn.exists_partrec_decide_nonneg`).

**Positivity (`REPred.exists_computableRealOn_pos`).** Every c.e. $`p\subseteq A`$ admits a
uniformly computable family of nonnegative reals on all of $`A`$ with

```math
p(a)\quad\Longleftrightarrow\quad 0<f(a).
```

*Proof.* For the primitive recursive witness relation of §4.1 take
$`f(a)=\sum_{n\ge0}2^{-(n+1)}\mathbf 1_{R(a,n)}`$. The first $`k`$ terms leave a tail at
most $`2^{-k}`$. Conversely positivity is c.e. (`ComputableRealOn.rePred_pos`).

**Failure of equality testing (`exists_computableRealOn_not_rePred_eq_zero`).** There is a
uniformly computable sequence $`f:\mathbb N\to\mathbb R`$ such that

```math
\forall e,\ f(e)\ge0,\qquad \{e:f(e)=0\}\text{ is not c.e.}
```

*Proof.* Apply the positivity construction to $`H_0`$. Its zero set is the complement of
$`H_0`$ (§4.3). Thus the failure at equality is not just a defect of the comparison search.

## 6. Prefix machines

A prefix machine sees a sequence a finite portion at a time. Which answer counts if the
machine would answer differently on a longer prefix?

For $`\varphi:\mathbb N\to\Sigma`$ write $`\varphi_{<n}=[\varphi(0),\dots,\varphi(n-1)]`$
(`seqPrefix`). A machine $`M:A\times\Sigma^{<\mathbb N}\to B\sqcup\{\bot\}`$ either answers
or requests more data. The run (`evalPrefix`) takes the **first** answer:

```math
\mathrm{run}(M,\varphi,a)=b\quad\Longleftrightarrow\quad
\exists n,\ M(a,\varphi_{<n})=b\ \land\ \forall m<n,\ M(a,\varphi_{<m})=\bot.
```

This is `mem_evalPrefix_iff`. The empty prefix can answer. No consistency between answers
on longer prefixes is assumed. The run halts iff some prefix answers (`evalPrefix_dom_iff`).

**Theorem (`Partrec.evalPrefix`).** For coded types $`A,B,\Sigma,C`$, a computable machine
$`M`$, a jointly computable family $`\varphi:C\times\mathbb N\to\Sigma`$ and a computable
input $`a:C\to A`$, the following map is partial computable:

```math
c\longmapsto\mathrm{run}(M,\varphi(c,\cdot),a(c)).
```

*Proof.* Map the sequence over the first $`n`$ indices (`Computable.seqPrefix`); primitive
recursive data also give primitive recursive prefixes (`Primrec.seqPrefix`). Apply the
machine and search increasing lengths for the first answer. Without a promise that such a
length exists, the resulting map need not be total.

## 7. Effectively open sets and certified intervals

A program may list intervals forever. To work on a closed subinterval we want finite
evidence that the part already listed covers it.

### 7.1 Names of open sets

A rational pair $`I=(I_1,I_2)`$ represents the real open interval $`(I_1,I_2)`$ (`ratIoo`).
A code $`c`$ names $`O`$ (`IsUnitOpenName`) when

```math
O=[0,1]\cap\bigcup_{I\in\mathrm{enum}(c)}(I_1,I_2).
```

Existence of a name is `EffectivelyOpenUnit`. The listed intervals may extend past the
endpoints, so relative openness allows $`0`$ and $`1`$ to belong to $`O`$.

**Theorem (`effectivelyOpenUnit_iff`).** A set $`O\subseteq\mathbb R`$ is effectively open
in the unit interval exactly when, for some c.e. $`E\subseteq\mathbb Q^2`$,

```math
O=[0,1]\cap\bigcup_{(u,v)\in E}(u,v).
```

*Proof.* Membership in the enumeration is c.e. by §4.2. Conversely, uniform enumeration
produces a name. In fact for any c.e. relation on $`A\times\mathbb Q^2`$, the names of the
sets defined by its sections are computable in $`a`$ (`exists_computable_isUnitOpenName`).

### 7.2 A finite cover test

**Theorem (`Set.Icc_subset_biUnion_Ioo_iff`).** In any linear order let $`a\le b`$ and let
$`L`$ be a finite list of endpoint pairs. Put $`U=\bigcup_{(u,v)\in L}(u,v)`$. Then

```math
[a,b]\subseteq U\quad\Longleftrightarrow\quad
a\in U\ \land\ \forall (u,v)\in L,\ v\in[a,b]\Rightarrow v\in U.
```

*Proof.* Necessity follows by inclusion. For $`x\in[a,b]`$, some interval starts below
$`x`$ because one covers $`a`$. Among those starting below $`x`$, take one with largest
right endpoint $`r`$. Then $`r>a`$. If $`r\le x`$, the interval covering $`r`$ starts below
$`x`$ and ends farther right, a contradiction. Thus $`x`$ is covered.

For rational endpoints this reduces real inclusion to rational comparisons
(`Icc_subset_biUnion_ratIoo_iff`). The predicate on the endpoint pair and list is primitive
recursive (`primrecPred_Icc_subset_biUnion_ratIoo`). For $`a>b`$ the interval is empty and
inclusion holds without the endpoint test. For $`a=b`$ coverage of the point is essential.

### 7.3 Certificates and compactness

For a rational endpoint pair $`J=(a,b)`$ write $`[J]=[a,b]`$. A finite list of indices $`F`$
certifies $`J`$ for $`c`$ (`IsCertifiedInterval`) if $`0\le a\le b\le1`$, the raw computation
of $`c`$ halts on **every** $`n\in F`$, and

```math
[J]\subseteq\bigcup_{n\in F}\ \bigcup_{I:\,U_c(n)=I}(I_1,I_2).
```

**Enumeration (`rePred_isCertifiedInterval`, `rePred_exists_isCertifiedInterval`).** Both
relations below are c.e. uniformly in the code:

```math
\{(c,J,F):F\text{ certifies }J\},\qquad \{(c,J):\exists F,\ F\text{ certifies }J\}.
```

*Proof.* Check the rational order constraints and wait for all listed computations
(`REPred.forall_mem_list`). Search for a finite list of decoded intervals that pass §7.2,
each from some index in $`F`$ (`Nat.Partrec.Code.rePred_mem_evalDecode`). Each index has at
most one decoded value, so this finite test suffices. Project out the list, then $`F`$,
by `REPred.exists`.

**Compactness (`IsUnitOpenName.exists_isCertifiedInterval_iff`).** If $`c`$ names $`O`$ and
$`0\le a\le b\le1`$ are rational, then

```math
\exists F,\ F\text{ certifies }(a,b)\quad\Longleftrightarrow\quad [a,b]\subseteq O.
```

*Proof.* A certificate supplies the inclusion (`IsCertifiedInterval.subset`). Conversely,
compactness gives a finite subcover by listed intervals. Take a producing index for each;
these computations halt. The same list certifies every closed rational subinterval
(`IsCertifiedInterval.mono`).

**Local form (`IsUnitOpenName.exists_isCertifiedInterval_mem_nhdsWithin`).** If $`c`$ names
$`O`$ and $`y\in O`$, some certified $`J`$ satisfies

```math
y\in\mathrm{int}_{[0,1]}[J].
```

*Proof.* Choose one listed interval containing $`y`$ (`IsUnitOpenName.mem_iff`), then
rationals $`u<y<v`$ inside it. Clip to $`[\max(u,0),\min(v,1)]`$. The single producing
index certifies this relative neighbourhood (`IsCertifiedInterval.singleton`), even at
$`y=0`$ or $`y=1`$.

## 8. Rational polygons

A polygon can approximate a real function uniformly yet still admit exact comparisons.
The two facts needed in §9 are a finite test for inequalities and an explicit mesh size.

### 8.1 Values and slopes

A rational polygon (`RatPolygon`) is a list of vertices $`(x_i,y_i)\in\mathbb Q^2`$. It is
valid (`RatPolygon.IsValid`) if nonempty with strictly increasing abscissas. Its value
(`RatPolygon.eval`) is constant beyond the extreme vertices and between successive vertices is

```math
P(x)=y_i+(y_{i+1}-y_i)\frac{x-x_i}{x_{i+1}-x_i}.
```

A single vertex gives a constant function. The empty list has value zero but is invalid.
At a rational argument, `RatPolygon.evalRat` gives the same value in rational arithmetic
(`RatPolygon.cast_evalRat`). Evaluation and validity are primitive recursive
(`RatPolygon.primrec₂_evalRat`, `RatPolygon.primrecPred_isValid`).

**Theorem (`RatPolygon.abs_eval_sub_eval_le`).** For each valid polygon and all real $`x,y`$,

```math
\lvert P(x)-P(y)\rvert\le L_P\lvert x-y\rvert,\qquad
L_P=\sum_i\left\lceil\frac{\lvert y_{i+1}-y_i\rvert}{x_{i+1}-x_i}\right\rceil.
```

*Proof.* Each summand bounds the absolute slope on one segment. Split at vertices between
the arguments and add the bounds. The sum (`RatPolygon.lipschitzBound`) is primitive
recursive (`RatPolygon.primrec_lipschitzBound`) and gives continuity (`RatPolygon.continuous_eval`).

### 8.2 Testing an inequality on a whole interval

**Theorem (`RatPolygon.forall_le_add_iff`).** For valid polygons $`P,Q`$, rational
$`a,b,c`$ and a rational interval $`[J]=[u,v]`$ with $`u\le v`$, let $`T`$ consist of both
endpoints and all vertex abscissas of either polygon in $`[J]`$ (`RatPolygon.testPoints`). Then

```math
(\forall x\in[J],\ c\le aP(x)+bQ(x))\quad\Longleftrightarrow\quad
(\forall t\in T,\ c\le aP(t)+bQ(t)).
```

*Proof.* Between consecutive test points both polygons are affine
(`RatPolygon.eval_eq_of_forall_notMem_Ioo`). Each intermediate value of the linear combination
is a convex combination of the endpoint values. The test uses only rational arithmetic.
`RatPolygon.primrecPred_forall_le_add` decides validity of **both** polygons together with
the inequality by primitive recursion. On a reversed interval only validity remains to check.

### 8.3 Interpolation from approximate values

**Theorem (`RatPolygon.abs_eval_ofSamples_sub_le`).** Let $`u<v`$ be rational, $`N\ge1`$,
$`x_i=u+i(v-u)/N`$ for $`0\le i\le N`$, and $`f`$ be $`L`$-Lipschitz on $`[u,v]`$. If rational
samples satisfy $`\lvert y_i-f(x_i)\rvert\le\eta`$, their interpolant (`RatPolygon.ofSamples`)
satisfies

```math
\forall x\in[u,v],\qquad \lvert P(x)-f(x)\rvert\le\eta+L\frac{v-u}{N}.
```

*Proof.* The positive mesh gives a valid polygon (`RatPolygon.isValid_ofSamples`). On the
segment containing $`x`$, each endpoint sample differs from $`f(x)`$ by at most the sample
error plus the Lipschitz variation over one mesh. Interpolation preserves that bound.

**Uniform approximation (`RatPolygon.exists_computable_approx`).** Let $`S_a\subseteq\mathbb R`$
for $`a\in A`$. Suppose $`f_a`$ is $`L(a)`$-Lipschitz there with computable $`L:A\to\mathbb N`$.
Suppose a total computable rational $`g(a,x,k)`$ approximates $`f_a(x)`$ to $`2^{-k}`$ for
rational $`x\in S_a`$. One total computable map produces polygons $`P(a,J,k)`$ which, for
$`u\le v`$ and $`[J]=[u,v]\subseteq S_a`$, are valid and satisfy

```math
\forall x\in[J],\qquad \lvert P(a,J,k)(x)-f_a(x)\rvert\le 2^{-k}.
```

*Proof.* For $`u<v`$, use $`N=(L(a)\lceil v-u\rceil+1)2^{k+1}`$ and samples at precision
$`k+1`$. Each term of the interpolation error is at most $`2^{-(k+1)}`$. For $`u=v`$ use the
single vertex $`(u,g(a,u,k))`$. The algorithm need not test membership in $`S_a`$.

## 9. Computable continuous functions

A function name must work on every certified interval, but the domain need not be compact.
All bounds used to divide functions will be found on the requested interval alone.

### 9.1 Why a name implies continuity

Fix a domain code $`c_O`$. A code $`c_r`$ computes $`r:\mathbb R\to\mathbb R`$ relative to
it (`IsComputableContinuousFor`) if for every certified pair $`(J,F)`$ and $`k\in\mathbb N`$
it returns a valid polygon $`P=U_{c_r}(J,F,k)`$ such that

```math
\forall x\in[J],\qquad \lvert P(x)-r(x)\rvert\le 2^{-k}.
```

Nothing is required on uncertified inputs. If $`c_O`$ names $`O`$, the same code works for
any function equal to $`r`$ on $`O`$ (`IsComputableContinuousFor.congr`).

**Continuity (`IsComputableContinuousFor.continuousOn_Icc`, `IsComputableContinuousFor.continuousOn`).**
For such a code, $`r`$ is continuous on every certified $`[J]`$. If $`c_O`$ names $`O`$, then

```math
r\big|_O:O\longrightarrow\mathbb R\quad\text{is continuous}.
```

*Proof.* Fix the interval and certificate. The returned polygons are continuous by §8.1
and converge uniformly there. By §7.3 every point of $`O`$ has a certified neighbourhood
relative to $`[0,1]`$, hence also relative to $`O`$. Continuity on these neighbourhoods gives
the conclusion, with no extension across the boundary required.

The same error estimate gives effective limits (`exists_isComputableContinuousFor_of_approx`).
If codes computable in $`j`$ name $`f_j`$ for this same domain name and
$`\lvert f_j(x)-r(x)\rvert\le2^{-j}`$ on $`O`$, use the code for $`j=k+1`$ at precision
$`k+1`$. The two errors sum to at most $`2^{-k}`$.

### 9.2 Constructing codes from local Lipschitz bounds

**Theorem (`exists_computable_isComputableContinuousFor_of_lipschitz`).** Fix any name
$`c_O`$ of $`O`$. For $`a\in A`$, let $`f_a:\mathbb R\to\mathbb R`$. Suppose total computable
maps $`g(a,x,k)\in\mathbb Q`$ and $`L(a,J)\in\mathbb N`$ satisfy

```math
\begin{aligned}
\lvert g(a,x,k)-f_a(x)\rvert&\le 2^{-k}&& (x\in O\cap\mathbb Q),\\
\lvert f_a(x)-f_a(y)\rvert&\le L(a,J)\lvert x-y\rvert&& (x,y\in[J]\subseteq O)
\end{aligned}
```

for every parameter, precision and rational endpoint pair as applicable. There is a total
computable map $`a\mapsto c_a`$ such that $`c_a`$ computes $`f_a`$ relative to $`c_O`$.

*Proof.* Use §8.3 with parameter $`(a,J)`$ and set $`[J]`$ if $`[J]\subseteq O`$, empty
otherwise. The interval certificate guarantees the first case. This gives a uniform
polygon algorithm on all required inputs. `exists_computable_isComputableContinuousFor_of_partrec`
turns any such partial computable family into codes by §4.2. There is no requirement of
one Lipschitz constant for all of $`O`$.

### 9.3 Finding bounds on a certified interval

**Theorem (`IsComputableContinuousFor.exists_partrec_lowerBound`, `IsComputableContinuousFor.exists_partrec_upperBound`).**
Given a function code and a certified pair $`(J,F)`$ for its domain code, two uniform partial
computable searches give the following guarantees. The lower search assumes $`g>0`$ on
$`[J]`$; the upper search needs no sign assumption on $`f`$:

```math
\forall x\in[J],\qquad 2^{-n}\le g(x),\qquad \lvert f(x)\rvert\le2^B.
```

*Proof.* For the lower search, request the polygon for $`g`$ at precision $`n+2`$ and test
$`2^{-n}+2^{-(n+2)}\le P`$ throughout $`[J]`$ by §8.2. Acceptance leaves the claimed lower
bound after subtracting the error. The continuous positive function has positive minimum
on the compact interval, so some test succeeds.

For the upper search, take the polygon for $`f`$ at precision zero. Search for $`B`$ with
$`\lvert P\rvert\le2^B-1`$ by two applications of §8.2. Boundedness of the polygon ensures
termination; its error is at most one. Neither search needs the domain code as an input.

### 9.4 Division by a positive function

**Quotients (`IsComputableContinuousFor.exists_computable₂_div`).** There is a total
computable operation $`D`$ on pairs of program codes. For any common domain code $`c_O`$,
if $`c_f,c_g`$ compute $`f,g`$ relative to it and $`g(x)>0`$ on every certified interval, then

```math
D(c_f,c_g)\quad\text{computes}\quad x\longmapsto f(x)/g(x)\quad\text{relative to }c_O.
```

*Proof.* The output program receives $`(J,F,k)`$. It must produce a polygon, whereas a
quotient of polygons need not be piecewise linear.

1. Find $`n,B`$ as in §9.3. Request polygons $`P,Q`$ for $`f,g`$ at precision
   $`j=k+B+2n+4`$. Then $`Q\ge2^{-(n+1)}`$ and $`\lvert P\rvert\le2^{B+1}`$ on $`[J]`$.
2. Split the quotient error into the change in numerator and the change in reciprocal.
   The bound $`2^{-j}(2^n+2^{B+1}2^n2^{n+1})\le2^{-(k+1)}`$ leaves half the error budget.
3. Put $`T=2^{n+1}`$. The slope bounds of §8.1 give a Lipschitz constant
   $`T L_P+2^{B+1}T^2 L_Q`$ for $`P/Q`$ on this interval. Its rational values are exact
   by `RatPolygon.cast_evalRat`.
4. Approximate that quotient by a polygon to precision $`k+1`$ (`RatPolygon.exists_computable_approx`).
   The errors add to at most $`2^{-k}`$. Fix the two input codes in this algorithm by
   `Nat.Partrec.Code.exists_computable_evalDecode_eq`.

The operation producing the code is total. Termination of the resulting program uses the
certificate and positivity. Unlike §5.2, no lower bound is supplied as input.

## 10. Scope of the representations

The prefix model of §6 and the polygon representation of §9 answer different questions.
The former specifies what an algorithm can read before it answers; the latter specifies
what approximation a program must produce on a certified interval.

The library does not identify prefix machines with general oracle computation or polygon
names with type-2 realizers. It does not develop composition of type-2 functionals, general
closure operations for effectively open sets, or boxes in $`\mathbb R^n`$. The rational
minimum, maximum and absolute-value operations of §3 should not be read as corresponding
closure theorems for the real families of §5.
