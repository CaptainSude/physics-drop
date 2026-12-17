# The OpenAI source and the Lean port

The source is [openai/math at `d8a83e95f278`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), distributed under [Apache 2.0](licenses/OpenAI-lean-LICENSE). The [repository license](licenses/OpenAI-LICENSE) and the license in its Lean directory are both included.

The upstream [scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/269.md) distinguishes several results. This project uses the squared-operator inequality for **all** occupation numbers. Its [comparator configuration](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/LaughlinFock.json) names `OAI.Analysis.LaughlinFock.Main` as the solution module and `OAI.LaughlinFock.thm_fock` as the theorem.

## What is checked

1. [Main.lean](OAI/Analysis/LaughlinFock/Main.lean) supplies the proof. Its transitive OpenAI imports are included. This includes the analytic estimates, the three-particle certificate and the 23 four-particle certificates. Numerical decisions are checked in the kernel.
2. [Challenge.lean](OAI/Analysis/LaughlinFock/Challenge.lean) independently restates the [comparator definitions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/LaughlinFock.lean) in a new namespace. The two matrices agree by `rfl`. The proved theorem supplies the term for the comparator statement directly. The comparator's command to reset an elaborator cache is omitted.
3. [LinkOperator.lean](Laughlin/LinkOperator.lean) identifies that matrix action with the occupation operator in the exchange proof. This step requires a mathematical proof, including the sign of each pair row. [LinkGap.lean](Laughlin/LinkGap.lean) then applies the upstream theorem.

## Version changes

The upstream project pins Lean v4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The combined proof uses Lean v4.24.0 and mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, the versions of the exchange library. It builds the adapted sources locally. No upstream compiled objects or separate OpenAI checkout are required.

The common edit adds an attribution line and replaces the umbrella mathlib import with [Compat.lean](OAI/Analysis/LaughlinFock/Compat.lean). That file provides the mathlib imports and proves the finite-matrix positivity lemmas needed by the earlier API. The two original model files and the proof in `Main.lean` have only the common edit.

The [remaining diff](checks/port.diff) affects 53 of the 293 upstream proof files. It covers tactic elaboration, names of lemmas, explicit scalar fields, imports and a few proofs. In particular, [TensorIdentity](OAI/Analysis/LaughlinFock/TensorIdentity.lean) proves positivity after tensoring with the identity. [GramCompression](OAI/Analysis/LaughlinFock/GramCompression.lean), [Rotations](OAI/Analysis/LaughlinFock/Rotations.lean) and [RationalWedge](OAI/Analysis/LaughlinFock/RationalWedge.lean) use proofs adapted to the available APIs. Some expensive certificate proofs run sequentially to bound memory.

Three unused declarations at the end of `AveragedOperators.lean` use a later representation-theory API and are omitted. They are `matrixRepresentation`, `matrix_scalar_of_commutes` and `schur_matrix_average`. The spin argument used in the gap theorem is in [SpinSchur.lean](OAI/Analysis/LaughlinFock/SpinSchur.lean).

## Optional source comparison

With an unmodified checkout of the pinned revision, run

```sh
python3 checks/compare.py /path/to/openai/math
```

The comparison checks the [SHA-256 hashes](checks/upstream.sha256) of the original files and reproduces the diff after the common edit. It covers all 293 upstream proof files. The three new files in the OAI library are `Compat.lean`, `TensorIdentity.lean` and `Challenge.lean`. The comparison is for provenance. Neither the Lean proof nor the kernel replay calls Python.

## Comparison with the earlier conditional proofs

The standalone proof above can be checked without any earlier project. For a separate test, [Previous.lean](checks/Previous.lean) imports a previously built Laughlin library together with the upstream Fock proof. It replays the missing declarations of the gap proof in that environment. Lean then checks an application to every non-internal theorem with the explicit `Source.unperturbed` argument.

In the earlier core library this covers 41 theorems, including 40 in `Statistics`. In the larger library it covers 64. All 41 shared conclusions are unchanged after supplying the missing argument. The comparison follows 50,668 transitive dependencies of those statements. Two theorem proofs have different terms. Both have identical types, and the kernel accepted each proof in the other environment. [Comparison output](checks/previous.txt)

To repeat this check with the earlier builds available, run each comparison in its own process.

```sh
lake env lean --run checks/Previous.lean ../laughlin-core
lake env lean --run checks/Previous.lean ../laughlin-lean
```

The larger library contains additional physical models. The comparison supplies the unpinned gap wherever requested. Any further model hypotheses in those extensions remain part of their statements.
