import Laughlin.PolarNorth

/-! # Identifying the top-sector wave in a stationary experiment -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Assembly
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Regular B) (o : X) {N : ℕ}
  (h : 2 ≤ flux N m) (g : Gap (flux N m))

theorem affine_identity (k r t : ℕ) (e : k+2 = t) (x : Space (k+2+1)) (z : Config r) :
    Transport.Orbital.evaluate (realization (B := B) o k t e).val (north D o)
      (((congrArg (Vacuum (grading B o k r)) e) ▸ vac B o k r : Vacuum (grading B o k r) t)).f x z = Cut.chart _ r x z := by
  subst t
  exact (Cut.affine_read o D x z).symm

theorem stationary (p : Config m) :
    let A := Occupied.sample D o N m h g
    Cut.chart _ N ((A.medium.basis A.occupied).vector p) = wave p := by
  intro A
  funext z
  have he := (A.medium.basis A.occupied).section_eq p z
  apply Eq.trans _ he
  exact (affine_identity D o (spinIndex N m) N _ (flux_value h) ((A.medium.basis A.occupied).vector p) z).symm

theorem positive_reading (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m)) (p : Config m) :
    let A := Occupied.sample D o (n+2) m h g
    ∃ a : ℝ, 0 < a ∧ evaluation (spinIndex (n+2) m+2) (n+2) (a • A.medium.normal A.occupied p) = wave p := by
  intro A
  let x := (A.medium.basis A.occupied).vector p
  have hx : 0 < ‖x‖ := (A.medium.metric A.occupied).norm_pos B.area p
  refine ⟨count (n+2) * ‖x‖,mul_pos (count_pos _) hx,?_⟩
  change evaluation (spinIndex (n+2) m+2) (n+2) ((count (n+2) * ‖x‖) • (‖x‖⁻¹ • x)) = _
  rw [smul_smul,mul_inv_cancel_right₀ hx.ne',evaluation,LinearMap.smul_apply,map_smul,
    inv_smul_smul₀ (count_pos (n+2)).ne']
  exact stationary D o h g p

end Laughlin.Occupied.Polar
