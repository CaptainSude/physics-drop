[Physics Drop](https://github.com/CaptainSude/physics-drop) &nbsp; / &nbsp; 01 &nbsp; / &nbsp; Mathematical physics

# Laughlin quasiholes on the sphere have exchange angle π/3 at filling 1/3

[**Paper · PDF**](laughlin-exchange-angle.pdf) &nbsp; · &nbsp; [LaTeX](laughlin-exchange-angle.tex) &nbsp; · &nbsp; [Lean library](lean/) &nbsp; · &nbsp; [Release](https://github.com/CaptainSude/physics-drop/releases/tag/laughlin-v1.0.0)

The electron polynomial is symmetric in the two hole positions. Interchanging them leaves the polynomial unchanged. Where, then, does the exchange phase come from?

## Two ways to trace a circle

Take $N$ electrons in the lowest Landau level on the sphere, with Haldane’s $V_1$ pair interaction and two unit point potentials. Each potential pins one quasihole. Start from the normalized Laughlin state and evolve the electrons for time $T$ in each of two experiments.

| Path | Motion of the pins | Return amplitude |
| :--- | :--- | :---: |
| Exchange | Both travel along opposite positive semicircles and trade places. | $x$ |
| Control | One traces the full circle while the other stays outside it. | $y$ |

Together the two semicircles trace the same circle as the control. Taking the ratio cancels the ordinary geometric phase and isolates the effect of exchanging the holes.

For fixed radii $0<r<R$, there are positive constants $c,C$ such that for all sufficiently large $N$ and $T\ge CN$,

```math
|y|\ge \tfrac12,\qquad
\left|\frac{x}{y}-e^{i\pi/3}\right|\le C\left(\frac{N}{T}+e^{-c\sqrt{N}}\right).
```

The first error term comes from moving the pins at finite speed. The second shrinks as the holes separate in magnetic lengths. Taking $T=N^2$ gives the limiting angle **π/3**.

## Follow the argument in Lean

| Start here | What to look for |
| :--- | :--- |
| [Main theorems](lean/Laughlin/FockExchange.lean) | The [finite estimate](lean/Laughlin/FockExchange.lean#L26) and the [concrete limit](lean/Laughlin/FockExchange.lean#L73) with radii 1 and 2. |
| [From the electron polynomial to the phase](lean/INPUT.md) | The pinned ground state, locality, missing charge and dynamics. |
| [Spectral gap](lean/Laughlin/LinkGap.lean) | The [operator identity](lean/Laughlin/LinkOperator.lean) connects the Hamiltonian to [OpenAI’s gap proof](lean/OAI/Analysis/LaughlinFock/Main.lean). The gap is proved within the library. |
| [Proof dependencies](lean/checks/axioms.txt) | The audit finds only `propext`, `Classical.choice` and `Quot.sound`. See also the [kernel replay](lean/checks/replay.txt). |

## Reproduce the checks

Follow the [local build instructions](lean/README.md#check-it) for Lean and Mathlib 4.24.0. The [GitHub workflow](https://github.com/CaptainSude/physics-drop/actions/workflows/lean.yml) compiles the library, including all 23 four-particle certificates, inspects the statements and runs the axiom audit. A manual run can also replay the dependencies in an empty kernel.

The [port notes](lean/PORT.md) identify the exact [OpenAI source revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), the changes made for this toolchain and the [upstream licenses](lean/licenses/). The [paper source](laughlin-exchange-angle.tex) is self-contained. Run `pdflatex laughlin-exchange-angle.tex` twice to build it.
