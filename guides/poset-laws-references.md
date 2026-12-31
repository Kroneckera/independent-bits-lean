# References

For background, the history of the subject and further references, see the book

- A. Zimin, *Monotone Functions of Independent Bits*.

Docstrings refer to its chapters by their subjects. The library proves all theorems that it uses, directly or through Mathlib and the four sibling libraries. The works below are the sources of theorems and notions that carry a name in the documents or in the docstrings.

| work | what is taken from it | where |
|---|---|---|
| T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proceedings of the Cambridge Philosophical Society 56 (1960), 13–20. DOI: 10.1017/s0305004100034241 | Harris' inequality: increasing functions of independent bits are positively correlated | `BernoulliCube.bernCov_nonneg` of BernoulliCube; `Laws.isAssociated_of_mem_closure` (`GUIDE.md` §4.2) |
| N. Gladkov, *A strong FKG inequality for multiple events*, Bulletin of the London Mathematical Society 56 (2024), 2794–2801. DOI: 10.1112/blms.13101 | Theorem 2.1, inequality (2.1): $`H\ge0`$ | `Mk.H_nonneg_of_mem_closure` (`GUIDE.md` §3.15); the docstring of `Mk.H` |
| S. Sahi, *Higher correlation inequalities*, Combinatorica 28 (2008), 209–227. DOI: 10.1007/s00493-008-2249-5 | the functionals $`E_n`$, the conjecture $`E_n\ge0`$, the theorem on polynomials with nonnegative coefficients, and the removal of a bit by a geometric mean | `Sahi/Functional`, `Sahi/Orders/Functional`, `PositivePolynomials`, `PowerMeans`, `RemoveBit` (`GUIDE.md` §12, §13) |
| E. H. Lieb, S. Sahi, *On the extension of the FKG inequality to $`n`$ functions*, Journal of Mathematical Physics 63 (2022), 043301. DOI: 10.1063/5.0065285 | the form of $`E_n`$ with permutations, and the theorem on products of chains | `Sahi/Orders/Permutations`, `ChainProducts` (`GUIDE.md` §13.1, §13.2) |
| H. Hatami, S. Norine, *Undecidability of linear inequalities in graph homomorphism densities*, Journal of the American Mathematical Society 24 (2011), 547–565. DOI: 10.1090/s0894-0347-2010-00687-x | the idea of a bounded number of registers (Lemma 5.1) | `Undecidability/Registers` (`GUIDE.md` §6.3) |
| J. P. Jones, *Universal diophantine equation*, The Journal of Symbolic Logic 47 (1982), 549–571. DOI: 10.2307/2273588 | equations with nine unknowns, and the universal pair $`(58,4)`$; proved in Mrdp | `Syntax/Equation`, `Undecidability/NineUnknowns`, `Undecidability/HilbertTenth`, `Undecidability/Wildness/FiftyFive` (`GUIDE.md` §6.2, §11.14) |
| S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition, Springer, 2006. DOI: 10.1007/3-540-33099-2 | the decidability of the theory of the real numbers (Tarski); proved in Tarski | `Undecidability/Decision` (`GUIDE.md` §9) |

**Gladkov's theorem and the stars.** Theorem 2.1 takes a product probability measure $`\mu`$ on the cube $`\lbrace0,1\rbrace^n`$ and a partition of the cube into $`A,C_1,\dots,C_k,B`$, $`k\ge2`$, with $`A`$ closed upward, $`B`$ closed downward and the $`C_i`$ pairwise incomparable. It states $`\mu(A)\mu(B)\ge e_2(\mu(C_1),\dots,\mu(C_k))`$. For a monotone $`f:\lbrace0,1\rbrace^n\to M_k`$ the fibres $`A=f^{-1}(\top)`$, $`B=f^{-1}(\bot)`$ and $`C_i=f^{-1}(\mathsf a_i)`$ satisfy these hypotheses, so $`H=sw-e_2\ge0`$ on every finite image law. The proof in the library reveals one bit at a time and gives the exact remainder.

**Names without a citation.** Zeta and Möbius inversion on Boolean lattices (`GUIDE.md` §3.6–§3.7), Lucas's theorem modulo $`2`$ (§6.3), Matiyasevich's certificate for powers (§6.3, Mathlib's `Pell.eq_pow_of_pell`) and Newman's inequality for functions with comparable increments (§6.7, `BernoulliCube.IncrementLE.abs_bernCov_le`) are standard; all are proved in the library or in its dependencies.

**Scope of the references.** Gladkov's result above is quadratic. The sharp cubic on stars,
its rank split and its equality cases are proved in `Mk/Cubic` and `Mk/Equality` (`GUIDE.md` §3).
The bound for the double diamond is proved in `Laws/DoubleDiamond` (§4). The one-pair estimate,
the four-function bound at $`q=1/3`$ and the enlargement theorem are proved in `Sahi/Payment`
and `Sahi/Orders` (§§12–13). These statements are not attributed to the cited papers.
