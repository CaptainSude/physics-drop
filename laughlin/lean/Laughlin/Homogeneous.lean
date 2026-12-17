import Laughlin.MagneticPanel
import Laughlin.Axes

/-!
# The spherical wavefunction in unit spinors

The electron variables can be evaluated at every point, including
chart infinity. We fix a gauge once, use the ordinary L² norm on
electron configurations, and leave the tracer coordinates free.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Tracer.Plasma Sphere Finset

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {m N : ℕ} {ℓ : ℝ} {o : X}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {Ω : Config X m → V}

def vacuum (B : Axes μ d R) (o : X) (x : Config X N) :=
  ∏ i, ∏ j, if i < j then (wedge d B.v o (x j) (x i))^3 else 1

def insertions (B : Axes μ d R) (o : X) (u : X) (x : Config X N) :=
  ∏ k, wedge d B.v o (x k) u

def amplitude (B : Axes μ d R) (o : X) (A : Config X m) (x : Config X N) :=
  vacuum B o x * ∏ i, insertions B o (A i) x

theorem homogeneous_sq (B : Axes μ d R) (o : X) (A : Config X m) (x : Config X N) :
    ‖amplitude B o A x‖^2 = kernel d A x := by
  rw [amplitude,norm_mul,mul_pow,Plasma.kernel,vacuum,norm_prod,← prod_pow,reservoir,
    norm_prod,← prod_pow]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [norm_prod,← prod_pow]
    apply prod_congr rfl
    intro j _
    split
    · rw [norm_pow,B.det,B.area.symm,← pow_mul]
    simp
  apply prod_congr rfl
  intro i _
  rw [insertions,norm_prod,← prod_pow,insertion]
  exact prod_congr rfl fun k _ ↦ by rw [B.det,B.area.symm]

theorem amplitude_fixed (B : Axes μ d R) (o : X) (A : Config X m) (x : Config X N)
    (e : Equiv.Perm (Fin m)) : amplitude B o (A ∘ e) x = amplitude B o A x := by
  unfold amplitude
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp e (fun i ↦ insertions B o (A i) x)]

/-- The isometric realization of the fixed-number electronic Hilbert
space in coherent coordinates. The scale of Ω is fixed by its explicit
wavefunction, with no assumption about its norm as a function of A. -/
structure Homogeneous (B : Axes μ d R) (o : X) (N : ℕ) (Ω : Config X m → V) where
  value : V →ₗ[ℂ] (Config X N → ℂ)
  faithful : Function.Injective value
  norm : ∀ u, ‖u‖^2 = ∫ x, ‖value u x‖^2 ∂configMeasure μ N
  formula : ∀ A x, value (Ω A) x = amplitude B o A x

namespace Homogeneous
variable (U : Homogeneous B o N Ω)
include U

theorem weight (A) : ‖Ω A‖^2 = Z μ d N A := by
  rw [U.norm,Z]
  simp_rw [U.formula,homogeneous_sq]

theorem symmetry (A : Config X m) (e : Equiv.Perm (Fin m)) : Ω (A ∘ e) = Ω A := by
  apply U.faithful
  funext x
  rw [U.formula,U.formula,amplitude_fixed]

end Homogeneous
end Laughlin.Motion
