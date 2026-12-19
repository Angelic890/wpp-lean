# Reproduction record

The final build used Lean 4.27.0 and the Mathlib commit listed in revisions.txt. For every dependency, the Git commit stored in the source archive was compared with the revision in the distributed manifest. All nine revisions matched. The build environment used a temporary Lake manifest with local paths to the corresponding dependency trees. This is why Lake warns that the dependency source kind changed. The archive contains the portable Git manifest. A fresh network fetch using that manifest has not been tested here.

- clean-math-build.txt, clean-math-claims.txt and clean-math-replay.txt document a fresh project build of the 54-module mathematical proof through WPP.Manuscript, including the root import. External dependency caches were retained.
- build.txt, claims.txt, replay.txt, version.txt and smoke.txt are the check.sh run for the final 55-module version. This incremental build added WPP.IntegerSearch. The axiom checks and the kernel replay cover the entire final import graph. The smoke test runs separately after replay.
- The counts include generated declarations. The 877 theorem declarations are not 877 distinct mathematical results.
- The script reports evaluation-only helpers that were left out of the safe-declaration replay. The smoke test checks an example at runtime and is never used as a proof.
- SHA256SUMS at the project root covers all distributed files other than itself.

The proof does not invoke a runtime assumption, a matching oracle, a packing oracle or an assumed LP optimizer as a premise of WPP.Paper.guarantee. Its conclusions concern mathematical optimization data, a recovered walk, costs and explicit sizes. The theorem has no conclusion bounding the total bit complexity of computing those data.
