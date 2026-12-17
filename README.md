![Physics Drop • Quasiholes and thermal entanglement](.github/art/exchange.svg)

[![Lean verification](https://github.com/CaptainSude/physics-drop/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/CaptainSude/physics-drop/actions/workflows/lean.yml)
[![Papers and numerics](https://github.com/CaptainSude/physics-drop/actions/workflows/papers.yml/badge.svg?branch=main)](https://github.com/CaptainSude/physics-drop/actions/workflows/papers.yml)

Two papers about exchange in quantum systems. In one, exchanging two quasiholes reveals a phase. In the other, knowing how an entire bilayer responds to exchange makes entanglement accessible.

## 01  ·  Fractional statistics of Laughlin quasiholes

**Mathematical physics** &nbsp; / &nbsp; [Read the paper](laughlin/laughlin-exchange-angle.pdf) &nbsp; · &nbsp; [Explore the proof](laughlin/) &nbsp; · &nbsp; [Download the release](https://github.com/CaptainSude/physics-drop/releases/tag/laughlin-v1.0.0)

What phase do two quasiholes acquire when they trade places? For the Laughlin model on the sphere at filling 1/3, the exchange angle tends to **π/3**. The proof starts from the microscopic electron wavefunction and bounds the error for a finite number of electrons moving over a finite time.

The [Lean theorem](laughlin/lean/Laughlin/FockExchange.lean#L73) includes the spectral gap proof. The [axiom audit](laughlin/lean/checks/axioms.txt) records exactly what the result depends on.

## 02  ·  A Bell pair at every finite temperature

**Theoretical physics** &nbsp; / &nbsp; [Read the paper](bilayer/one-exchange-bit.pdf) &nbsp; · &nbsp; [Explore the protocol](bilayer/) &nbsp; · &nbsp; [Download the release](https://github.com/CaptainSude/physics-drop/releases/tag/bilayer-v1.0.0)

Can useful entanglement survive arbitrarily high temperatures? In an interacting Fermi–Hubbard bilayer, **one bit** identifies the sign under exchange of the two layers. With that sign preserved and known, the proposed protocol recovers a Bell pair between the two spin species with fidelity approaching one as the sample grows.

The [calculations and data](bilayer/research/) include an analysis of 10,944 published microscope images. They test the counting signal used in the proposal. The Bell experiment remains to be performed.

---

**Checking the results** &nbsp; · &nbsp; [Build the Lean proof](laughlin/lean/README.md#check-it) &nbsp; · &nbsp; [Reproduce the figures and tables](bilayer/research/README.md#recompute-the-figures-tables-and-checks) &nbsp; · &nbsp; [View all releases](https://github.com/CaptainSude/physics-drop/releases)
