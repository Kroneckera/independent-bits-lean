# independent-bits-lean

Unified Lean 4 formalization accompanying the living research monograph
*Monotone Functions of Independent Bits: Correlation inequalities, percolation, and the limits of computation*
by Aleksandr Zimin.

This repository merges six Lean 4 libraries (`BernoulliCube`, `ComputableAnalysis`, `Mrdp`,
`Tarski`, `PosetLaws`, and `Percolation`) into a single Lake package pinned to
**Lean `v4.37.0`** and **Mathlib `b19a33db`** (`v4.37.0`), with no cross-repository git pins.
Across `src/`, it contains **1,979 library modules (507,714 lines)** plus
`src/Book.lean`, with zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero
`set_option` overrides.

> **Status:** Ongoing research snapshot. Both this repository and the companion monograph are
> actively revised; each monograph PDF links directly to the exact snapshot commit against which
> its `\lean` marks were verified.

## Libraries

| `lean_lib` | Modules | Lines | Guide | Scope |
| --- | ---: | ---: | --- | --- |
| `BernoulliCube` | 107 | 20,535 | [`guides/bernoulli-cube.md`](guides/bernoulli-cube.md) | Finite products of Bernoulli laws on the Boolean cube (Harris, Efron–Stein, Russo, hypercontractivity, variance & threshold transfer, rare-bit lemmas). |
| `ComputableAnalysis` | 29 | 5,398 | [`guides/computable-analysis.md`](guides/computable-analysis.md) | Computable real numbers, certified intervals, continuous functions, polygons, and prefix-machine encodings on Mathlib. |
| `Mrdp` | 61 | 15,659 | [`guides/mrdp.md`](guides/mrdp.md) | Davis–Putnam–Robinson–Matiyasevich (DPRM) theorem, Hatami–Norine register Lemma 5.1, and Jones's universal Diophantine equations (9 unknowns and universal pairs). |
| `Tarski` | 38 | 7,249 | [`guides/tarski.md`](guides/tarski.md) | Tarski–Seidenberg quantifier elimination, decidability of the real field, real-closed transfer, algebraic sample points, and Positivstellensatz. |
| `PosetLaws` | 345 | 73,458 | [`guides/poset-laws.md`](guides/poset-laws.md) | Image laws and associated laws on finite posets and stars, sharp cubic bounds and equality classification, double-diamond bounds, Sahi's functionals, and cube/partition undecidability. |
| `Percolation` | 1399 | 385,415 | [`guides/percolation.md`](guides/percolation.md) | Finite-network Bernoulli percolation (bond, site, hyperedge), Reimer/Gladkov, bunkbed disproof, three- and four-point bounds, influences, giant clusters, lattice phase transition and Ornstein–Zernike asymptotics, and constructive undecidability. |
| **`Book`** | 1 | umbrella | [CONTENTS.md](CONTENTS.md) | Imports all six libraries and the Mathlib KL data-processing lemma cited in Appendix A. |
| **Total (`src/`, excluding `Book.lean`)** | **1,979** | **507,714** | | |

Additionally, `PosetLaws` includes [bibliographic references](guides/poset-laws-references.md).

## Dependency Order

All six libraries depend only on Mathlib `b19a33db` and lower layers in this package:

```text
BernoulliCube, ComputableAnalysis, Mrdp  ->  Mathlib
Tarski                                   ->  ComputableAnalysis
PosetLaws                               ->  BernoulliCube, ComputableAnalysis, Mrdp, Tarski
Percolation                              ->  all five above
Book                                     ->  all six above + Mathlib KL data processing
```

## Verification

Requirements: `git`, [`elan`](https://github.com/leanprover/elan), network access to fetch the
Mathlib cache, and Lean `v4.37.0` (installed automatically from `lean-toolchain`).

```sh
git clone https://github.com/Kroneckera/independent-bits-lean
cd independent-bits-lean
./verify.sh
```

`./verify.sh` performs four checks:

1. Downloads the Mathlib prebuilt cache (if `.lake/packages/mathlib` is absent) and runs
   `lake build` across all seven default targets (`weak.linter.mathlibStandardSet = true` across
   the package, disabled on `PosetLaws`).
2. Checks that `src/` contains no `sorry`, custom `axiom`, `native_decide`, or `set_option`.
3. Runs `scripts/PrintAxioms.lean` on all **160 headline theorems** and verifies
   each uses only subsets of `[propext, Classical.choice, Quot.sound]`.
4. Runs `scripts/CheckBook.lean` on all **1,014 declarations** marked with
   `\lean{...}` or `\formalresult{...}` in the companion monograph and verifies each
   resolves and uses only subsets of `[propext, Classical.choice, Quot.sound]`.

## Independent Kernel Replay (Comparator)

Five Comparator configurations are included at the repository root:

- `comparator.json` — unified challenge (`IndependentBitsChallenge` vs `Book`, **160** headline theorems)
- `comparator-mrdp.json` — `MrdpChallenge` vs `Mrdp` (10 theorems)
- `comparator-tarski.json` — `TarskiChallenge` vs `Tarski.Main` (7 theorems)
- `comparator-poset-laws.json` — `PosetLawsChallenge` vs `PosetLaws` (59 theorems)
- `comparator-percolation.json` — `PercolationChallenge` vs `Percolation` (84 theorems)

Each configuration permits only `["propext", "Quot.sound", "Classical.choice"]`. The challenge
files restate the headline theorems with `sorry` and import only statement and definition modules.

## Authorship and License

- **Author:** Aleksandr Zimin.
- **AI assistance:** The Lean code and documentation in this project were prepared with the help
  of AI models: Claude (Anthropic), GPT (OpenAI), and Gemini (Google).
- **License:** Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).
  For citation metadata, see [CITATION.cff](CITATION.cff).
