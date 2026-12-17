# The exchange phase of Laughlin quasiholes is π/3

[The main theorems](Laughlin/FockExchange.lean) start with the Laughlin electron polynomial and give a finite-size error bound and a limit for the ratio of two Schrödinger return amplitudes. The proof includes [OpenAI’s Fock-space gap theorem](OAI/Analysis/LaughlinFock/Main.lean) and the [identification of the two Hamiltonians](Laughlin/LinkOperator.lean). **No spectral gap is assumed.**

The shortest statement is [`Laughlin.Fock.unit_exchange`](Laughlin/FockExchange.lean#L73). With radii $1$ and $2$ and duration $T=N^2$, it proves the existence of both measurements for all sufficiently large $N$ and convergence of their ratio to $e^{i\pi/3}$. It has no hypotheses.

## What is measured

Work in the lowest Landau level on the sphere at filling $1/3$. Use $N$ electrons, flux $3(N-1)+2$, the fermionic relative-angular-momentum-one pair interaction with coefficient one, and two positive point pins of unit strength. For $0<r<R$ in stereographic coordinates, compare two paths over the same duration $T$.

* In the exchange, the pins travel from $r$ and $-r$ along positive semicircles, exchanging places.
* In the control, one pin travels once around the circle of radius $r$ and the other stays at $R$.

At the initial pin positions $a,b$, prepare a normalized vector whose polynomial in affine coordinates is proportional to

```math
\Phi_{a,b}(z_1,\ldots,z_N)
= \prod_{i<j}(z_j-z_i)^3\prod_i(z_i-a)(z_i-b).
```

[FockWave](Laughlin/FockWave.lean) evaluates this polynomial by applying OpenAI’s annihilation matrices at the electron coordinates and reading the coefficient of the empty occupation. It proves that this preparation gives the pinned zero mode and proves the converse when the zero line is unique. [FockMeasurements](Laughlin/FockMeasurements.lean) defines the matrix used for time evolution. [FockConservation](Laughlin/FockConservation.lean) proves that every solution starting at unit norm in the $N$-electron sector stays there with unit norm. [Braid](Laughlin/Braid.lean) defines the paths. The readout is the complex inner product of the initial and final vectors, with the initial vector in the first slot.

Write $x,y$ for the exchange and control amplitudes. [`Fock.estimate`](Laughlin/FockExchange.lean#L26) proves that there are $c,C>0$ such that for all sufficiently large $N$ and every $T\ge CN$ both amplitudes exist, are unique, and satisfy

$$
|y|\ge \tfrac12,\qquad
\left|\frac{x}{y}-e^{i\pi/3}\right|
\le C\left(\frac NT+e^{-c\sqrt N}\right).
$$

[`Fock.exchange`](Laughlin/FockExchange.lean#L42) supplies such sequences of measurements for every allowed choice of radii and durations. [`Fock.exchange_limit`](Laughlin/FockExchange.lean#L58) proves convergence of the ratio to $e^{i\pi/3}$ for any such sequence of measurements with $N/T\to0$ and eventually positive durations. The ordinary geometric phases cancel in the ratio. The [zero-mode formulation](Laughlin/Recorded.lean) gives the same result. [`winding`](Laughlin/FullWinding.lean) gives $e^{2\pi i/3}$ for a full positive circuit around a second pin.

## Where the gap is proved

Start at [LinkGap.lean](Laughlin/LinkGap.lean). It applies [`OAI.LaughlinFock.thm_fock`](OAI/Analysis/LaughlinFock/Main.lean#L70) to obtain the gap for the unpinned Hamiltonian used here. The key identity is exact at every flux. The pair-annihilation rows in the two conventions differ by a minus sign, which cancels in the Hamiltonian. The project derives the pinned gap, screening and time evolution from there.

* [The mathematical argument](INPUT.md) follows the proof from the two matrix conventions to the measured phase.
* [Source and version details](PORT.md) document the port from OpenAI's Lean version to Lean and mathlib v4.24.0. The required sources and certificates are included.

## Check it

Install [elan](https://github.com/leanprover/elan) and open the directory containing `lean-toolchain`. On a POSIX shell, run

```sh
lake exe cache get $(cat checks/mathlib.txt)
export LEAN_NUM_THREADS=1
lake build
lake env lean Inspect.lean
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The first command fetches just the required mathlib cache. A full `lake exe cache get` works too. Use one build job on a machine with limited memory. The numerical certificates involve large exact computations and can take much longer than the rest of the proof. To build only the exchange result, including the gap proof, use `lake build Laughlin.FockExchange`. The inspection and checks above use the full build.

The [two builds](checks/build.txt) produced byte-identical `.olean` and `.ilean` files for all 1,471 modules. The [comparison with earlier versions](PORT.md#comparison-with-the-earlier-conditional-proofs) also checks that supplying the gap proof preserves the earlier conclusions.

[Inspect.lean](Inspect.lean) displays the [definitions and theorem statements](checks/statements.txt). [Audit.lean](Audit.lean) checks the logical dependencies of both libraries, including private helpers. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. It also checks that seven exchange results depend on the operator identity, OpenAI’s theorem, the three-particle certificate, all 23 four-particle certificates and all 636 trace entries. [Audit output](checks/axioms.txt)

[Replay.lean](Replay.lean) starts with an **empty kernel environment**. It extracts the terms from the build and asks Lean’s kernel to recheck both libraries, the numerical certificates and the Lean and mathlib declarations they use. It excludes compiler-generated unsafe recursion helpers and rejects any proof that depends on one. In the [recorded replay](checks/replay.txt), all 80,919 declarations matched the build. The final environment contained only the three standard axioms listed above.

## Further results

* [General braids](Laughlin/ClosedBraid.lean) allow any fixed number of separated pins on twice continuously differentiable paths that close up to permutation. The [integer exponent](Laughlin/WindingClass.lean) is the total change of pair arguments divided by $\pi$. [Removing the geometric phase](Laughlin/BraidIndex.lean) gives $e^{ik\pi/3}$ for exponent $k$.
* [Screening](Laughlin/FractionalCharge.lean) gives a deficit of $1/3$ per separated pin. [Collisions](Laughlin/Collisions.lean) treats multiplicity by imposing the required zeros with derivative orbitals. Repeating an ordinary point potential would impose only a single zero.
* [Mobile tracers](Laughlin/MobileStatistics.lean) have a unique ground line at positive coupling in the matched magnetic model for flux at least two. [The diameter law](Laughlin/MobileDiameter.lean) changes at six tracers. For six, $-2\log D/\log N$ tends in distribution to the uniform law on $[0,1]$, where $D$ is the maximum pairwise half chord. In probability $D\to0$ and $\sqrt N D\to\infty$.
* At fixed magnetic separation, [the sphere](Laughlin/MagneticEvolution.lean) and [the plane](Laughlin/PlanarStatistics.lean) yield the [same limiting exchange curve](Laughlin/MagneticStatistics.lean) for arbitrarily slowly diverging durations. The [overshoot result](Laughlin/PolarPeaks.lean) covers exchange of two triples. Overshoot for two elementary holes remains open here.

This package concerns the specified projected interactions and initial states. It makes no claim about unrestricted Coulomb dynamics, disorder or experimental data.
