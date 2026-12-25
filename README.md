# Groeneboom–Wellner case-2 interval censoring: formal verification in Lean 4

This repository contains a Lean 4 / Mathlib formalization of the theorems of

> **B. Rubtsov**, *The Groeneboom–Wellner limit for nonseparated interval censoring under compact smooth designs*, preprint (2026). Zenodo, [doi:10.5281/zenodo.24858658](https://doi.org/10.5281/zenodo.24858658) (all versions). This is version 2.0 of the Lean sources, matching version 12.2 of the paper ([10.5281/zenodo.25430831](https://doi.org/10.5281/zenodo.25430831)).

Version 1.0 covered Theorem 1. Version 2.0 covers all nine numbered theorems and propositions of the main text: Theorems 1–6, Proposition 7 and Theorems 8–9.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24858658.svg)](https://doi.org/10.5281/zenodo.24858658)

## The main theorem

In the case-2 interval-censoring model, an event time `X ~ F₀` with density `f₀` is observed only through two ordered inspection times `U < V`, which have joint density `k`. Each observation records whether `X ≤ U`, `U < X ≤ V` or `X > V`. Let `F̂ₙ` be the nonparametric maximum likelihood estimator (NPMLE). Groeneboom (1991) and Groeneboom and Wellner (1992) conjectured that, when inspection times may be arbitrarily close (the *nonseparated* case),

```
(n log n)^{1/3} (F̂ₙ(t₀) − F₀(t₀))  ⇒  (6 f₀(t₀)² / k(t₀,t₀))^{1/3} · argmax_s { W(s) − s² },
```

where `W` is a two-sided Brownian motion.

`GW.LEANWHIT.compact_design_limit` proves this weak convergence for the compact smooth design class of the paper. That class assumes:

- `f₀` is C² and bounded below on a compact interval;
- `k` is C² on the closed ordered triangle, with `k(t₀,t₀) > 0`.

The convergence holds for **every measurable maximizing selection** of the NPMLE, with any monotone interpolation, under the original iid sample law. `GW.LEANEXIST.compact_design_limit_exists` shows that such a measurable selection exists, so the theorem is not vacuous.

## What is checked

| Paper | Lean declaration | Content |
|---|---|---|
| Theorem 1 | `GW.LEANWHIT.compact_design_limit` | Chernoff limit for two visits, compact smooth designs |
| Theorem 2 | `GW.LEANFULLA.mixed_inspection_limit` | the limit for mixed inspection schedules |
| Theorem 3 | `GW.LEANFULLB.fixed_truth_iff` | the scaled error is tight exactly when the diagonal density at the target is positive |
| Theorem 4 | `GW.LEANFULLA.joint_chernoff_limit` | joint limit at finitely many times |
| Theorem 5 | `GW.LEANFULLB.supnorm` | order of the supremum error on an interior interval |
| Theorem 6 | `GW.LEANFULLA.mixed_profile_limit` | limit of the profile likelihood ratio and coverage of its intervals |
| Proposition 7 | `GW.LEANFULLB.stripes` | a design, smooth near the diagonal, whose scaled error tends to zero instead |
| Theorem 8 | `GW.LEANFULLC.comb_threshold` | exact threshold for the limit in a family of bounded designs |
| Theorem 9 | `GW.LEANFULLC.rough_visits` | the limit under weaker smoothness of the visit density |

The types of Theorems 2, 4 and 6 are in `GW/LEANFULLA/Statement.lean`, those of 3, 5 and 7 in `GW/LEANFULLB/Statement.lean`, and those of 8 and 9 in `GW/LEANFULLC/Statement.lean`. Section S16 of the paper's supplement compares each with the printed statement, including where measurability and outer probability enter. `GW/LEANFULLD/` shows that the hypotheses can be satisfied, for example by uniform designs.

Corollaries, remarks, other results of the supplement, simulations and the data analysis are not formalized.

## Trust base

```
-- the same for each of the nine declarations above
#print axioms GW.LEANWHIT.compact_design_limit
-- [propext, Classical.choice, Quot.sound]
```

- There are no `sorry`s.
- None of the nine results uses a project axiom. One file in the import closure, `GW/LEANPRE/Axioms.lean`, still declares an axiom, `vanDeGeer_5_11` (a maximal inequality from the literature). The axiom reports above show that no result depends on it. The README of version 1.0 said that the import closure contained no project axioms; that was inaccurate, although the axiom report for Theorem 1 was correct.
- There is no `native_decide`, `implemented_by` or `unsafe` code.
- Two-sided Brownian motion is constructed in the development itself, and the Chernoff law is defined as the law of the leftmost argmax.

## Build

The project requires the toolchain `leanprover/lean4:v4.19.0` and Mathlib `v4.19.0` (both pinned).

```bash
lake exe cache get      # download prebuilt Mathlib
lake build              # builds the 1,037 GW modules
lake env lean Check.lean  # prints the axiom audit
```

To rebuild every project module from source into a new directory, with 5 workers:

```bash
python3 rebuild.py .fresh-build 5
```

On 17 December 2026 this script built all 1,037 modules without errors in 2 hours 41 minutes. Mathlib was taken precompiled.

## Layout

- `GW/LEANWHIT/Main.lean`: the final theorem, with closed-set C² hypotheses.
- `GW/LEANINT10/`: the theorem under global C² hypotheses, plus the transport from the original scale to the quantile scale.
- `GW/LEANEXIST/Existence.lean`: existence of a measurable maximizer.
- `GW/LEANFULLA/`, `GW/LEANFULLB/`, `GW/LEANFULLC/`: Theorems 2–6, Proposition 7 and Theorems 8–9.
- `GW/LEANFULLD/`: designs that satisfy the hypotheses.
- `GW/LEANFULL_AUDIT/Final.lean`: all nine results in one file, with their axiom reports.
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
