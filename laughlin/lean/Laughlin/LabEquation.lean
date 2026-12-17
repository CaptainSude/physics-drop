import Laughlin.SourceStatement

/-!
# The clean experiment in complex occupation coordinates

Everything in the definition of a measurement uses finite sums,
finite-dimensional Hilbert spaces and a differential equation.
The initial vector is any normalized zero mode at the given particle count.
-/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}

/-- Normalized stereographic evaluation in the degree-q orbital space. -/
def column (q : ℕ) (z : ℂ) (i : Fin (q+1)) :=
  (scale i:ℂ) * z^i.val * (Chart.first z:ℂ)^q

def annihilator (q : ℕ) (z : ℂ) := lower (column q z)
def pin (q : ℕ) (z : ℂ) : End (q+1) :=
  ContinuousLinearMap.adjoint (annihilator q z) * annihilator q z

/-- The bulk projector sum with coefficient one on each point pin. -/
def hamiltonian (q : ℕ) (p : Config m) :=
  Source.operator q + ∑ i, pin q (p i)

abbrev States (N : ℕ) := Space (flux N 2+1)

/-- Time is rescaled to the interval [0,1]. The physical duration is T. -/
def records (N : ℕ) (z : ℝ → Config 2) (T : ℝ) (a : ℂ) : Prop :=
  ∃ u : ℝ → States N,
    ‖u 0‖ = 1 ∧ u 0 ∈ sector _ N ∧ hamiltonian (flux N 2) (z 0) (u 0) = 0 ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • hamiltonian (flux N 2) (z s) (u s)) s) ∧
    a = inner ℂ (u 0) (u 1)

open Classical in
/-- The unique readout, extended by zero where uniqueness or existence fails. -/
def amplitude (N : ℕ) (z : ℝ → Config 2) (T : ℝ) :=
  if h : ∃! a, records N z T a then h.exists.choose else 0

theorem value (h : ∃! a, records N z T a) (ha : records N z T a) :
    amplitude N z T = a := by
  rw [amplitude,dif_pos h]
  exact h.unique h.exists.choose_spec ha

def exchange (r : ℝ) (T : ℕ → ℝ) (N : ℕ) := amplitude N (Braid.exchange r) (T N)
def control (r b : ℝ) (T : ℕ → ℝ) (N : ℕ) := amplitude N (Braid.control r b) (T N)

end Laughlin.Occupied.Lab
