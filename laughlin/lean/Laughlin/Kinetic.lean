import Laughlin.Tubes

/-! # Integrated kinetic inequalities on the smooth form core -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Real Finset

variable {m N : ℕ} {ε D ℓ : ℝ}

def kineticCost (m : ℕ) (D : ℝ) := m * lineCost m D^2
def gradientCost (m : ℕ) (D : ℝ) := kineticCost m D + m/2

theorem kinetic_nn (m D) : 0 ≤ kineticCost m D := by unfold kineticCost; positivity

theorem gradient_nn (m D) : 0 ≤ gradientCost m D :=
  add_nonneg (kinetic_nn ..) (by positivity)

theorem split_sq {x y z : ℝ} (he : 0 < ε) (hx : 0 ≤ x) (h : x ≤ y+z) :
    x^2 ≤ (1+ε)*y^2 + (1+1/ε)*z^2 := by
  apply (pow_le_pow_left₀ hx h 2).trans
  field_simp
  linarith only [sq_nonneg (ε*y-z)]

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {W : Config X m → ℝ}

def norms (v : Fin m → V) := ∑ i, ‖v i‖^2
omit [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem norms_nn (v : Fin m → V) : 0 ≤ norms v := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Data for a smooth state on configuration space. u is the covariant
plus derivative of the projected part, w that of the perpendicular part χ,
and g the full squared magnetic gradient of χ. The last field is the
integrated magnetic factorization identity for χ. -/
structure Field (μ : Measure X) (d : X → X → ℝ) (m N : ℕ) (ℓ : ℝ)
    (W : Config X m → ℝ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] where
  χ : Config X m → V
  u : Config X m → Fin m → V
  w : Config X m → Fin m → V
  g : Config X m → ℝ
  split : ∀ A i, Nonempty (Decomposition d A N ℓ W (χ A) (u A i) (w A i))
  nn : ∀ x, 0 ≤ g x
  mass_int : Integrable (fun x ↦ ‖χ x‖^2) (Tracer.configMeasure μ m)
  grad_int : Integrable g (Tracer.configMeasure μ m)
  line_int : Integrable (fun x ↦ norms (u x)) (Tracer.configMeasure μ m)
  chi_int : Integrable (fun x ↦ norms (w x)) (Tracer.configMeasure μ m)
  total_int : Integrable (fun x ↦ norms (u x+w x)) (Tracer.configMeasure μ m)
  magnetic : ∫ x, g x ∂Tracer.configMeasure μ m =
    (∫ x, norms (w x) ∂Tracer.configMeasure μ m) +
      m*N/2 * ∫ x, ‖χ x‖^2 ∂Tracer.configMeasure μ m

open Tracer
namespace Field
variable (F : Field μ d m N ℓ W V)

def mass := ∫ x, ‖F.χ x‖^2 ∂configMeasure μ m
def total := ∫ x, norms (F.u x + F.w x) ∂configMeasure μ m
def projected := ∫ x, norms (F.u x) ∂configMeasure μ m
def grad := ∫ x, F.g x ∂configMeasure μ m

theorem mass_nn : 0 ≤ F.mass := integral_nonneg fun _ ↦ sq_nonneg _
theorem total_nn : 0 ≤ F.total := integral_nonneg fun _ ↦ norms_nn _
theorem proj_nn : 0 ≤ F.projected := integral_nonneg fun _ ↦ norms_nn _
theorem grad_nn : 0 ≤ F.grad := integral_nonneg F.nn

variable (G : SphereArea μ d) (H : Weight d m N ℓ D W)
include H

private theorem cost (x) : (m:ℝ)*(lineCost m D / ℓ * ‖F.χ x‖)^2 =
    (kineticCost m D * N) * ‖F.χ x‖^2 := by
  have hl := H.positive
  rw [mul_pow,div_pow,kineticCost]
  field_simp
  linear_combination -((m:ℝ)*lineCost m D^2*‖F.χ x‖^2) * H.magnetic

include G

theorem grad_bound : F.grad ≤ F.total + gradientCost m D * N * F.mass := by
  have hi := F.mass_int.const_mul (kineticCost m D * N)
  have h : ∫ x, norms (F.w x) ∂configMeasure μ m ≤
      ∫ x, norms (F.u x+F.w x) + (kineticCost m D * N)*‖F.χ x‖^2 ∂configMeasure μ m := by
    apply integral_mono F.chi_int (F.total_int.add hi)
    intro x
    have hh := sum_le_sum (s := univ) (fun i _ ↦ (kinetic G H (F.split x i).some).1)
    rw [sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,F.cost H x] at hh
    exact hh
  rw [integral_add F.total_int hi,integral_const_mul] at h
  rw [grad,F.magnetic,total,gradientCost,mass]
  linarith only [h]

theorem line_bound (he : 0 < ε) :
    F.projected ≤ (1+ε)*F.total + (1+1/ε)*kineticCost m D*N * F.mass := by
  have hi := F.mass_int.const_mul ((1+1/ε)*kineticCost m D*N)
  have ht := F.total_int.const_mul (1+ε)
  unfold projected total mass
  rw [← integral_const_mul,← integral_const_mul,← integral_add ht hi]
  apply integral_mono F.line_int (ht.add hi)
  intro x
  have h := sum_le_sum (s := univ) (fun i _ ↦ split_sq he (norm_nonneg _)
    (kinetic G H (F.split x i).some).2)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_fin,nsmul_eq_mul,F.cost H x] at h
  apply h.trans
  apply add_le_add le_rfl
  exact le_of_eq (by ring)

end Field
end Laughlin.Motion

