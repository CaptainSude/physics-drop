# One layer-exchange bit unlocks a Bell pair at every finite temperature

This is the editable source and reproducibility package for the theoretical paper. The main text occupies pages 1–15. The methods and proofs start on page 16. The PDF has a linked outline and linked references.

## What is being tested?

The Fermi–Hubbard gas has two layers. One laboratory holds both layers of up spins. The second holds both layers of down spins. The source specifies the eigenvalue of the simultaneous fermionic exchange of the layers. A state that merely commutes with that exchange may contain both signs. The theorem uses a known sign in each preparation.

The paper gives an ideal local extraction procedure, an asymptotic optimality argument and a proposed test. Figure 4 uses measured single occupancy to calibrate a proposed Bell test. Figure 5 uses archived images to bound the counting signal under specified assumptions. Neither experiment reported an exchange sign or a Bell violation for this procedure. The other figures use theory or numerical calculations. The proofs are analytical arguments. The software checks finite cases and the numerical tables.

## Build the paper

The vector figures are included. With pdfLaTeX, Palatino and Latin Modern installed, these commands build the paper without running the calculations.

```sh
pdflatex -interaction=nonstopmode -halt-on-error bilayer.tex
pdflatex -interaction=nonstopmode -halt-on-error bilayer.tex
```

Alternatively, `python reproduce.py --paper` places the PDF and logs in `build/`. All bibliography entries are in the source. There is no BibTeX step.

## Recompute the figures, tables and checks

The tested environment was Python 3.12 on Linux with the versions in `requirements.txt`, the DejaVu Sans regular and bold TrueType fonts, and TeX Live. Set `BELL_FONTS` to the directory containing `DejaVuSans.ttf` and `DejaVuSans-Bold.ttf` if it differs from `/usr/share/fonts/truetype/dejavu`.

```sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py
```

Once dependencies are installed the default run is offline. It regenerates the output CSVs and vector figures in place. It builds `build/bilayer.pdf`, tests both printed tables, checks the experimental image analysis and runs a synthetic example of the source witness. Add `--verify-source` to download and compare all five external data files. The longest steps are the sector diagonalizations and the second computation of Table 1. Use `python reproduce.py --numbers` to skip typesetting. The script sets common numerical libraries to one thread. Keep Python assertions enabled.

The pinned libraries support the reported calculation. Tiny differences in the least significant digits can arise from the eigensolver, platform and the precision of `numpy.longdouble`. The supplied SHA-256 inventory describes files as shipped, before regeneration.

## Map from claims to calculations

| Paper location | Inputs and outputs |
| --- | --- |
| Figures 1 and 2 | `numerics/draw.py` draws the explanatory schematic and the quantum circuit. |
| Figure 3 and Table 1 | `numerics/common.py` and `chains.py` produce `gaussian.csv`, `chains.csv` and `score_distributions.csv`. The plotted chains use U/t = 4. The data also include U/t = 8. |
| Table 2 | `plaquette.py` produces `sectors.csv` for one to four rungs. The printed case uses four rungs, a four-edge cycle in each layer, four fermions of each spin, unit hopping along and across the layers, and U/t = 8. |
| Figure 4 | `calibration.py` propagates published measurements into `replica_forecast.csv`. The pairs of copies in the proposal are independent. Sites inside each copy may be correlated. |
| Figure 5 and Appendix H | `images.py` reads `inputs/chiu_d0.csv` and generates the four `image_*.csv` tables described below. |
| Figure 6 and the proposed experiment | `witness.py` processes two kinds of readings. `draw.py` draws analytical sufficient conditions. The dot is an illustration. |
| Figure 7 | `dimers.py` computes the two bounds in `spin_dimers.csv`. The left panel shows ideal means and single-axis standard deviations. The right panel uses beta times J equal to 0.8. |
| Finite-size verification | `checks.py`, `quantum_checks.py` and `positive.py` write `verification.csv`, `quantum_checks.csv` and `positive_check.csv`. |

All Python modules listed in the table live in `numerics/`. All output CSV files live in `data/`. All seven figures are vector PDFs in `figures/`.

### Reading the numerical columns

- Energies use t = 1 for the fermionic calculations. `beta` is the inverse temperature in these units. The spin-dimer parameter is `beta_J`. Log partition functions use natural logarithms and entanglement rates use bits.
- `F_count` is the deterministic counting fidelity. `I_score` is an achievable hashing rate using the magnitude of the vote. `Phi` and `I_Gauss` are the corresponding limiting optima. `tie` and `wrong` give the probabilities of zero and strictly negative votes in the original orientation.
- The long-chain distribution averages both signs with their physical probabilities and uses the phase correction in every shot. `TV_bound` controls truncation in total variation. `sector_bound` bounds the change of a probability when selecting one sign instead. Neither includes floating-point error. `chain_checks.csv` records the change from the previous cutoff and the total negative roundoff removed from short interval coefficients.
- `sectors.csv` gives each sign separately. `p` is the heralding probability and `g` the average rung imbalance product. `S_all` and `S_heralded` refer to the single-rung Bell test. `S_collective` uses the two output qubits. `sector_weight` is the probability of the indicated sector before conditioning.
- `positive_check.csv` uses a separate nonnegative series for the short-chain thermal operators and direct polynomial arithmetic. The interval cutoff is shared with Table 1. The entrywise Taylor remainder estimate concerns a single short chain. The analytic bound for discarded intervals is given separately in the paper.
- In verification tables, inequality tests report the positive part of a violation. Zero indicates agreement with the asserted bound.

## Published data and provenance

### Magnetic moments

M. Gall, N. Wurz, J. Samland, C. F. Chan and M. Köhl, [Competing magnetic orders in a bilayer Hubbard model with ultracold atoms](https://doi.org/10.1038/s41586-020-03058-x), Nature 589, 40–43 (2021). See the [data project](https://osf.io/u9wj6/) and [Figure 2 data file](https://osf.io/download/nvjwy/).

The calculation uses the eight rows of `NewSpinCorrDataForFigure2.csv`, dated 30 July 2020. The three used columns are `tperp_t`, `C00` and `C00_Err`. The reported numerical values are transcribed with attribution in `calibration.py`. The older combined file is not merged into the calculation. The bars are one reported standard error propagated through the ideal bound.

To download and verify the original file, run `python numerics/calibration.py --fetch`. To check a local copy, use `python numerics/calibration.py --file PATH`. The expected SHA-256 is

```text
8674b8e009854c51405174e4e867470fed1f7f138787973f459a9b4c7f5849b8
```

### Microscope images

C. S. Chiu et al., [String patterns in the doped Hubbard model](https://doi.org/10.1126/science.aav3587), Science 365, 251–256 (2019). The input is a lossless transcription of the 80 sites inside the disk in each of the 10,944 frames from two public files (CC0 1.0). See [Harvard Dataverse, version 4](https://doi.org/10.7910/DVN/1CSVBV).

| Archive file | File ID | Samples in the singles, up and down settings |
| --- | --- | --- |
| [cold_D0.pkl](https://doi.org/10.7910/DVN/1CSVBV/IL1VBO) | 3379380 | 3,109 / 2,983 / 3,032 |
| [hot_D0.pkl](https://doi.org/10.7910/DVN/1CSVBV/LOVMLL) | 3379337 | 630 / 569 / 621 |
| [cold_params.pkl](https://doi.org/10.7910/DVN/1CSVBV/EYO63F) | 3379413 | Temperature and uncertainty for the colder group |
| [hot_params.pkl](https://doi.org/10.7910/DVN/1CSVBV/ZYD2TH) | 3379408 | Temperature and uncertainty for the warmer group |

Each line of `inputs/chiu_d0.csv` holds the group, acquisition setting, 1-based index within its list, and an 80-character string of bits. Keep leading zeros. The mask uses zero-based row and column i,j in the original 12 by 12 matrix and satisfies (2i−11)² + (2j−11)² < 100. Bits use row-major order. In every file and setting +1 encodes a detection, −1 an absence and 0 a site outside the disk. The original README transposes the last two codes for singles. We verified the common mask against every frame. The CSV maps +1 to 1 and −1 to 0 and omits the exterior. Settings are separate series. Their row indices are unrelated.

`python numerics/images.py --fetch` downloads the four originals and verifies all checksums, temperatures and the complete bit table. With original files on disk, use `--originals DIR` in place of `--fetch`. Add `--convert` to regenerate the plain CSV. The script reads only the numeric byte strings in the checksum-pinned files without executing serialized objects. The default calculation uses the included transcription and requires no network. The two-copy target in Section 14 assumes a new source with a positive-count probability of at least 0.953 and a phase disagreement probability at most 0.05. These are input conditions for a forecast.

- `image_pairs.csv` gives the full histograms of R (singles setting) and D (up or down setting) over all distinct unordered pairs of images within each acquisition list. The program compares the histograms from array operations with an independent enumeration using bitwise operations.
- `image_thresholds.csv` gives both observed tails, simultaneous one-sided upper limits on those tails under independent sampling, their empirical difference of cumulative probabilities and the corresponding lower limit. Reused shots are accounted for as in Appendix H.
- `image_robustness.csv` repeats the threshold optimization with an allowance for up to k errors in the four potential readouts of a pair. Subtract an independently calibrated upper bound on the probability of exceeding k to use that sensitivity result.
- `image_order.csv` shows full-list, half-list and quarter-list diagnostics using stored order. Splits are contiguous, with spare rows assigned to the first groups. **The warmer data show substantial order dependence.** Treat their numbers as descriptive. The program reports the same model calculations for both groups to facilitate comparison. The manuscript quotes sampling limits only for the colder set, conditional on the assumptions in Appendix H.


## Using the two-setting witness

`python numerics/witness.py --illustration` uses software-generated frequencies for the example on page 11. It is clearly labelled and produces no experimental dataset. The script itself uses only Python's standard library.

For real readings use `python numerics/witness.py --file shots.csv --alpha 0.05`. The CSV header is `setting,value,tag`. Include every trial.

| Setting | Value | Tag |
| --- | --- | --- |
| `phase` | Measured simultaneous exchange eigenvalue, +1 or -1 | Source prediction +1 or -1, fixed before the setting is chosen |
| `count` | Signed integer vote b from the occupation image, including zeros | Empty field |

Readings must be calibrated and taken on independently repeated preparations from the same source. The confidence coverage uses one-sided Hoeffding inequalities and a union bound. The output concerns what an ideal decoder can attain. It cannot substitute for a Bell experiment. Systematic detector and calibration errors need a separate error model.
