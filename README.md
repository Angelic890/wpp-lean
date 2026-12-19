# The windy postman problem in Lean 4

This project verifies the mathematical approximation bound for the windy postman problem over finite connected multigraphs with a nonempty vertex set and nonnegative rational directional costs. Its main statement is `WPP.Paper.guarantee` in [WPP/Manuscript.lean](WPP/Manuscript.lean).

**Scope of the verification**

Lean proves that the required optimization data exist and that the rounding procedure satisfies the stated cost bound. The manuscript gives a separate argument for deterministic polynomial running time. The end-to-end running time has not been formalized. A [Chinese summary](STATUS.zh-CN.md) lists the precise scope of the results.

## What the theorem says

For one trace, one returned walk, one optimal LP solution and one optimal tour, Lean checks

$$
w(W) \leq \frac{20923}{14011} L \leq \frac{20923}{14011} \operatorname{OPT},
\qquad \frac{20923}{14011}=\frac{3}{2}-\frac{187}{28022} < \frac{3}{2}.
$$

The theorem includes the stronger inequality with the nonnegative correction terms. It also bounds tour length, the number of perturbations and the multiplicities of auxiliary edges. The theorem `WPP.Trace.correct` applies to every trace satisfying its explicit specifications. The existence theorem `WPP.Paper.short_trace` supplies all trace data and a common denominator bound.

The graph uses an index set for edges. Reversing the reference direction changes the sign of the net flow and interchanges the two prices. The definition of a tour requires a list of adjacent directed traversals returning to its start and covering every edge. Parallel edges retain their indices. Directional LP variables are rational. The equality of the LP with the signed-flow formulation is proved in `WPP.Paper.model_iff` and `WPP.Paper.objective`.

## Reproduction

Use Lean 4.27.0 and the pinned Mathlib revision in `lake-manifest.json`. With elan, Bash, Git and network access for the dependencies, run the following from the project root.

```sh
lake exe cache get
bash check.sh
```

The script builds the library, checks [review/MainClaim.lean](review/MainClaim.lean), checks the displayed axiom list for the headline theorem and runs [review/Replay.lean](review/Replay.lean). To repeat the build with no project outputs first run `lake clean wpp` or unpack the source in a fresh directory. Fresh logs go to `logs/`. The logs in `verification/` came from the development environment, which used local dependency sources with Lake. The distributed manifest uses Git. The corresponding source-kind warning in the recorded logs is explained in [verification/NOTES.md](verification/NOTES.md).

The replay starts with the external imports of `WPP.Base`. It reads the compiled WPP import graph and replays its safe declarations into that environment. It rejects project axioms and direct placeholder references. Evaluation-only helpers ending in `._unsafe_rec` are listed and skipped. Mathlib, the Lean distribution, the operating system and the compiler are outside this replay. The axiom audit for the main proof allows propositional extensionality, classical choice and quotient soundness.

## Reading guide

| Mathematical step | Lean declarations |
| --- | --- |
| Cost, feasibility and recovery | `Paper.nodes`, `Paper.model_iff`, `recover`, `tour_to_plan`, `tour_attained` |
| Rational optima | `lp_attained`, `small_lp`, `Grid.encoded_optimum` |
| Circulation decomposition and exact box minimum | `split_flow`, `integral_flow_decomposition`, `box_min` |
| Minimum join comparison and exact augmentation | `J.join_property`, `exact_run`, `integral_aug` |
| Odd cuts and eleven joins | `auxiliary_cut`, `DS.paint`, `DS.pack_property`, `projected`, `incidence` |
| Signs and averaging | `sign_gain`, `avg_third`, `weighted`, `gap` |
| Three candidates and exact selection | `Exact.first_min`, `Exact.pair_min`, `Exact.best`, `Exact.strong` |
| Final theorem | `Trace.correct`, `Paper.short_trace`, `Paper.guarantee` |
| Other results | `eulerian_exact`, `mixed`, `Example.lp_four`, `Example.optimum`, `Parameters.optimal` |

All names in the table have the prefix `WPP.`. The files support more than one route to the cost bound. `Run.output` uses comparison solutions from two decompositions. `Exact.output` uses the exact augmented optimum and the exact box minimizer specified in the paper. The latter is used by the headline theorem. The hypotheses of the earlier modular reductions are retained to make dependencies inspectable. Both `JoinProperty` and `PackProperty` are proved in the project.

## Provenance

The target is *A (3/2 − ε)-approximation for the windy postman problem*, source snapshot `WPP-revised.tex`, SHA-256 `64f13d55446d1e9dd2bdb51436bf3ab1b366eb9d732495896ca113071972bad4`. The manuscript is separate from this code archive. The Lean sources and accompanying documentation were developed with OpenAI's ChatGPT. The main proof uses a direct cut-based proof of the required eleven-join packing statement. The forest-exchange argument is a different mathematical route from the tree-packing implementation in the appendix. No efficiency result for this alternative proof is asserted.

## Integer search

[WPP/IntegerSearch.lean](WPP/IntegerSearch.lean) supplies a concrete integer score and a left-to-right scan with a cached incumbent. Its score is a positive multiple of the rational score. The implementation agrees with the original selection rule even on ties. [review/Smoke.lean](review/Smoke.lean) runs the ten-edge example using the given LP flow and orientations. This executable test is separate from the kernel proofs. The score counter measures evaluations only.
