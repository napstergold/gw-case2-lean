# Groeneboom–Wellner case-2 interval censoring: formal verification in Lean 4

This repository contains a complete Lean 4 / Mathlib formalization of the main theorem of

> **B. Rubtsov**, *The Groeneboom–Wellner limit for nonseparated interval censoring under compact smooth designs*, preprint (2026). Zenodo, [doi:10.5281/zenodo.24858658](https://doi.org/10.5281/zenodo.24858658) (all versions; v1: [10.5281/zenodo.24858659](https://doi.org/10.5281/zenodo.24858659)).

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24858658.svg)](https://doi.org/10.5281/zenodo.24858658)

## The theorem

In the case-2 interval-censoring model, an event time `X ~ F₀` with density `f₀` is observed only through two ordered inspection times `U < V`, which have joint density `k`. Each observation records whether `X ≤ U`, `U < X ≤ V` or `X > V`. Let `F̂ₙ` be the nonparametric maximum likelihood estimator (NPMLE). Groeneboom (1991) and Groeneboom and Wellner (1992) conjectured that, when inspection times may be arbitrarily close (the *nonseparated* case),

```
(n log n)^{1/3} (F̂ₙ(t₀) − F₀(t₀))  ⇒  (6 f₀(t₀)² / k(t₀,t₀))^{1/3} · argmax_s { W(s) − s² },
```

where `W` is a two-sided Brownian motion.

`GW.LEANWHIT.compact_design_limit` proves this weak convergence for the compact smooth design class of the paper. That class assumes:

- `f₀` is C² and bounded below on a compact interval;
- `k` is C² on the closed ordered triangle, with `k(t₀,t₀) > 0`.

The convergence holds for **every measurable maximizing selection** of the NPMLE, with any monotone interpolation, under the original iid sample law. `GW.LEANEXIST.compact_design_limit_exists` shows that such a measurable selection exists, so the theorem is not vacuous.

## Trust base

```
#print axioms GW.LEANWHIT.compact_design_limit
-- [propext, Classical.choice, Quot.sound]
```

- There are no `sorry`s and no project axioms anywhere in the import closure.
- There is no `native_decide`, `implemented_by` or `unsafe` code.
- Two-sided Brownian motion is constructed in the development itself, and the Chernoff law is defined as the law of the leftmost argmax.

## Build

The project requires the toolchain `leanprover/lean4:v4.19.0` and Mathlib `v4.19.0` (both pinned).

```bash
lake exe cache get      # download prebuilt Mathlib
lake build              # builds the 254 GW modules
lake env lean Check.lean  # prints the axiom audit
```

## Layout

- `GW/LEANWHIT/Main.lean`: the final theorem, with closed-set C² hypotheses.
- `GW/LEANINT10/`: the theorem under global C² hypotheses, plus the transport from the original scale to the quantile scale.
- `GW/LEANEXIST/Existence.lean`: existence of a measurable maximizer.
- The other directories hold the components of the proof: Brownian motion and the Chernoff law, the switching relation, the annular likelihood scores, the anchor, the level-set peeling estimate, the fitting balls, the halving induction, and the argmax transfer.

## R package `ic2lr`

The directory [`ic2lr/`](ic2lr) contains the R package used in the paper. It fits the NPMLE for case-2 and mixed inspection schedules and computes pointwise profile likelihood-ratio confidence intervals for `F(t0)`, calibrated by the Banerjee–Wellner limit law. No density estimate is needed.

```r
# install.packages("remotes")
remotes::install_github("napstergold/gw-case2-lean", subdir = "ic2lr")
library(ic2lr)
?ic2_ci
```

The package passes `R CMD check` with no errors, warnings or notes (R 4.5.3). It is released under the MIT license; the Lean development keeps the Apache 2.0 license below.

## AI assistance

This formalization was produced with substantial assistance from generative AI tools (Anthropic Claude and OpenAI Codex). The author directed the work and takes responsibility for it. The Lean kernel checks every proof independently of how it was produced.

## License

Lean development: Apache License 2.0, the same license as Mathlib. R package `ic2lr`: MIT.
