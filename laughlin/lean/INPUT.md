# From the Fock-space gap to the exchange measurement

The unpinned gap estimate is equation (2.9) of Theorem 2.2 in OpenAI, [*Uniform stability of the spherical Laughlin gap*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Stability-of-the-Spherical-Laughlin-Gap-October-5-2026/uniform-stability-spherical-laughlin-gap.pdf). The preprint cites Theorem 1.1 and Corollary 1.2 of [*A Fock-space inequality and the Laughlin spectral gap*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf). See also [the authors' account of their Lean work](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/269.md).

## One Hamiltonian in two conventions

Let $q$ be the flux, $c_i$ the annihilator of orbital $i$ for $0\le i\le q$, and $1\le b\le 2q-1$. In the normalization of (2.5) and (2.6), put

$$
Z_{q,b}=\frac{b(2q-b)}{2(2q-1)}\binom{2q}{b},\qquad
B_b=Z_{q,b}^{-1/2}
\sum_{\substack{0\le i<j\le q\\i+j=b}}
(j-i)\sqrt{\binom qi\binom qj}\,c_j c_i,\qquad H_q=\sum_b B_b^\ast B_b.
$$

The occupation basis is indexed by subsets of $\{0,\ldots,q\}$. [The annihilation sign](Laughlin/OccupationParity.lean) counts occupied orbitals strictly below $i$. The [row index](Laughlin/RowIndex.lean) runs over $i$ with $j=b-i$, $i<j$ and $j\le q$. The Lean index $b$ corresponds to $b-1$ on the pair basis in the preprint. [`Source.unperturbed`](Laughlin/SourceStatement.lean) says that for each $0<\gamma<4616733319001/10^{14}$ and all sufficiently large $q$,

$$
\langle u,H_q^2u\rangle\ge\gamma\langle u,H_q u\rangle
$$

for every $u$ in the **full fermionic occupation space**. Only $\gamma=1/25$ is used. The proof needs access to different particle numbers and adjacent fluxes.

## Proof of the identification

The [upstream theorem](OAI/Analysis/LaughlinFock/Main.lean) uses matrices on exactly the same subsets. To see how the two expressions agree, set $p=b-1$. If $i+j=b$, the square-root factor in OpenAI's expression satisfies

$$
\frac{q^{\underline i}q^{\underline j}p!}
     {q(2q-2)^{\underline p}i!j!}
= \frac{\binom qi\binom qj}{q\binom{2q-2}p}
= \frac{\binom qi\binom qj}{Z_{q,b}}.
$$

Here $a^{\underline n}$ denotes a falling factorial. The remaining factor in OpenAI's row is $i-j$, whereas our row uses $j-i$. Thus the two rows are negatives of one another. In $B_b^\ast B_b$ the signs cancel.

| Lean file | What it proves |
| --- | --- |
| [LinkMatrices](Laughlin/LinkMatrices.lean) | Matrix action respects products and adjoints. Matrix positivity implies the real quadratic-form inequality. |
| [LinkAnnihilation](Laughlin/LinkAnnihilation.lean) | The matrix of a single annihilator has the same occupation signs as deletion of an orbital. |
| [LinkCoefficients](Laughlin/LinkCoefficients.lean) and [SourceCoefficient](Laughlin/SourceCoefficient.lean) | The coefficient identity above, including its sign. |
| [LinkRows](Laughlin/LinkRows.lean) | The supported pairs in each row correspond bijectively to the allowed deletion indices. |
| [LinkOperator](Laughlin/LinkOperator.lean) | The Hamiltonians coincide at every flux. The integer threshold gives the required eventual bound on natural fluxes. |
| [LinkGap](Laughlin/LinkGap.lean) | Applies the proved Fock inequality to discharge the full unpinned gap statement, then uses [the distance estimate](Laughlin/SourceDistance.lean) at $\gamma=1/25$. |

The Fock theorem concerns the unpinned operator. All pins, paths and time evolutions enter in the steps below.

## How the exchange phase follows

1. [Delete one orbital](Laughlin/HoleOld.lean) and use the gap at the adjacent flux to control a [single pin](Laughlin/OnePin.lean). Pass to [several pins](Laughlin/Pins.lean) and [the physical spectrum](Laughlin/PinnedSpectrum.lean). The polynomial [ground-state calculation](Laughlin/ExactGround.lean) supplies the zero line.
2. Construct [the round sphere](Laughlin/BallSphere.lean). Derive [screening](Laughlin/FractionalCharge.lean), the [normalization derivative](Laughlin/CotangentLaw.lean) and the [Berry estimate](Laughlin/BerryEstimate.lean).
3. Construct [the parallel lift](Laughlin/LiftPath.lean), [the reduced inverse](Laughlin/ReducedVector.lean) and [the time evolution](Laughlin/DriveSolution.lean). Identify them with the [physical matrix Hamiltonian](Laughlin/LabIdentification.lean) and prove [uniqueness of the readout](Laughlin/BareSample.lean).
4. [Compare the paths](Laughlin/PaceLimit.lean) and [apply the bound to every pair of actual solutions](Laughlin/Recorded.lean).
5. [Transport the matrix plus pins](Laughlin/FockMeasurements.lean) to these same operators. The matrix action is identified pointwise in time. Coordinates vanish on sets of size different from $N$. [Conservation](Laughlin/FockConservation.lean) holds for the entire experiment. The upstream interaction preserves particle number, and each point field removes exactly one electron, so each pin preserves particle number too. For the number operator $Q$, the vector $(Q-N)u$ solves the same Schrödinger equation and starts at zero. Its norm stays zero.
6. [Specify the initial wave directly](Laughlin/FockWave.lean). In OpenAI's basis the affine field is $A_q(z)=\sum_{j=0}^q\sqrt{\binom qj}z^j c_j$. Apply $A_q(z_1)$ first, continue through $A_q(z_N)$ and read the coefficient of the empty occupation. The theorem `evaluate_eq` identifies this value with `Cut.chart`. For a pin the field is normalized by $(1+|z|^2)^{-q/2}$.
7. The two linear quasihole factors kill the two pin fields and the cubic pair zeros give zero bulk energy. Conversely, the explicit polynomial gives a normalized member of the unique ground line after rescaling. The [final equivalence](Laughlin/FockExchange.lean) identifies the measured quantities for all sufficiently large $N$, for every duration.

The theorem with the two radii fixes the orientation and the order of the quotient. The time-dependent equation is written with physical duration $T$ and parameter $s\in[0,1]$, so it reads $u'(s)=-iT H(s)u(s)$. The inner product is linear in the second slot. These choices determine the sign of the answer.

## Inspect in Lean

After the full build, run `lake env lean Inspect.lean`. Some of the declarations it displays are

```lean
import Laughlin
#check OAI.LaughlinFock.thm_fock
#check Laughlin.Occupied.Link.hamiltonian_eq
#check Laughlin.Occupied.Source.verified
#print Laughlin.Occupied.Source.unperturbed
#print Laughlin.Occupied.Source.bound
#print Laughlin.Occupied.Source.operator
#print Laughlin.Occupied.Lab.hamiltonian
#print Laughlin.Occupied.Lab.records
#check Laughlin.Fock.conservation
#check Laughlin.Fock.unit_exchange
#check Laughlin.Statistics.recorded
#check Laughlin.Statistics.recorded_limit
#check Laughlin.Statistics.realized_exchange
#check Laughlin.Statistics.closed
#check Laughlin.Statistics.six
#check Laughlin.Statistics.agree
```
