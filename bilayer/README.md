[Physics Drop](https://github.com/CaptainSude/physics-drop) &nbsp; / &nbsp; 02 &nbsp; / &nbsp; Theoretical physics

# One layer-exchange bit unlocks a Bell pair at every finite temperature

[**Paper · PDF**](one-exchange-bit.pdf) &nbsp; · &nbsp; [LaTeX](research/bilayer.tex) &nbsp; · &nbsp; [Figures](research/figures/) &nbsp; · &nbsp; [Data and code](research/) &nbsp; · &nbsp; [Release](https://github.com/CaptainSude/physics-drop/releases/tag/bilayer-v1.0.0)

Imagine swapping the two layers of an electron gas for the up spins alone. In a repulsive gas, up and down spins tend to avoid one another. The swap puts more of them together. Even at high temperature, a count over many sites can reveal the change.

## What the bit does

Prepare a thermal Fermi–Hubbard bilayer with a known sign, **+1 or −1**, under simultaneous exchange of the layers. The system must retain coherence within that exchange sector. A symmetric Hamiltonian alone allows a mixture of both signs.

1. Alice controls both layers of up spins. Bob controls both layers of down spins. Each uses a local qubit to control a layer swap.
2. The occupation counts reveal whether the controls disagree, while the exchange symmetry conceals which control flipped.
3. The count and the known sign tell Alice and Bob how to correct their qubits to obtain a Bell pair.

For any fixed positive finite temperature, nonzero interaction and spin densities bounded away from empty and full filling, the proposed protocol’s error falls exponentially with the number of rungs. A rung is one site and its partner in the other layer.

## How large a sample?

At half filling in the high-temperature limit, **doubling the temperature requires four times as many rungs** to maintain the same fidelity. For $M$ rungs, interaction energy $U$ and temperature $T$, the optimal fidelity tends to $\Phi(x)$ as $M$ and $T$ grow with $x$ fixed, where

```math
x=\frac{|U|\sqrt{M}}{4 k_{\mathrm B}T}.
```

Here $\Phi$ is the standard normal cumulative distribution function. The [chain calculations](research/data/chains.csv) cover up to 1,024 sites per layer.

## What the data can tell us

| Question | Where to look |
| :--- | :--- |
| How is the Bell pair extracted? | [Circuit](research/figures/decoder.pdf) and §§1–3 of the paper |
| How does the signal scale? | [Scaling figure](research/figures/scaling.pdf) and §§5–6 |
| What can published measurements constrain? | [Microscope image analysis](research/figures/snapshots.pdf), [data provenance](research/README.md#published-data-and-provenance) and §§8–9 |
| What would a new experiment need to measure? | [Two-setting test](research/figures/witness.pdf) and §§10–11 |

The 10,944 published microscope images constrain the counting signal under the assumptions in the paper. The experiments did not measure the layer-exchange sign or demonstrate Bell-pair extraction.

[Reproduce the calculations](research/README.md#recompute-the-figures-tables-and-checks) or [inspect the GitHub run](https://github.com/CaptainSude/physics-drop/actions/workflows/papers.yml). The workflow reruns the numerical checks and rebuilds the manuscript. The analytical arguments are in the paper, with methods and proofs beginning on page 16.
