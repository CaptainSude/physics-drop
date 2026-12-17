import Laughlin.NormalizationConstant
import Laughlin.FlatConnection

/-! # Both norm identities as identities of the polynomial line -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Chart.Group
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E} {S : Section V J n 2}
  {f : ℝ → ℝ}

def Identification (S : Section V J n 2) (t : ℝ) (f : ℝ → ℝ) :=
  ∀ s (z : ℂ), ‖z‖^2 = s*t → ‖S.vector (pair z)‖^2 / ‖S.vector 0‖^2 = f s

theorem flat_id (D : FlatNorm S) : Identification S (3/4) (curves gaussian n) := by
  have h p : ‖S.vector p‖^2 = D.c * planeNorm n p := by
    rw [Section.vector,D.norm,planeNorm]; simp_rw [S.section_eq]
  intro s z hz
  rw [h,h,mul_div_mul_left _ _ D.pos.ne']
  exact gaussian_ratio hz n

theorem spin_id [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (O : Pointed B C) (D : Chart.Isometry C S) :
    Identification S (length n) (curves round n) := by
  intro s z hz
  rw [D.norm_eq,D.norm_eq,mul_div_mul_left _ _ D.pos.ne']
  exact round_ratio O hz

theorem inward_pair (z : ℂ) :
    velocity (fun t ↦ pair (shrink z t)) (rotate (rotate (pair z))) 0 := by
  intro i
  fin_cases i
  · simpa [pair,Chart.rotate,← mul_assoc] using velocity_in z
  simpa [pair,Chart.rotate,← mul_assoc] using (velocity_in z).fun_neg

namespace Identification
variable (H : Identification S t f)
include H

theorem positive (hz : ‖z‖^2 = s*t) : 0 < f s := by
  rw [← H s z hz]
  exact div_pos (pow_pos (section_ne ..) _) (pow_pos (section_ne ..) _)

theorem inward_eq (hz : ‖z‖^2 = s*t) (u) :
    log (‖S.vector (pair (shrink z u))‖^2) =
      log (f (inwardArea s u)) + log (‖S.vector 0‖^2) := by
  have he : ‖shrink z u‖^2 = inwardArea s u*t := by
    rw [shrink,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,hz,inwardArea,mul_assoc]
  rw [← H _ _ he,log_div (pow_pos (section_ne ..) _).ne'
    (pow_pos (section_ne ..) _).ne',sub_add_cancel]

variable [FiniteDimensional ℝ E]

theorem angle (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    (hz : ‖z‖^2 = s*t) (hf : DifferentiableAt ℝ f s) :
    S.connection (pair z) (rotate (pair z)) = -correction f s := by
  have hr := S.derivative_identity skew (inward_pair z) (by rw [shrink_zero])
    (pow_pos (section_ne ..) 2)
  simp_rw [H.inward_eq hz] at hr
  have hd := hf.hasDerivAt.log (H.positive hz).ne'
  conv at hd => arg 3; rw [← inward_zero s]
  have he := hr.unique ((hd.comp 0 (inward_deriv s)).add_const _)
  unfold correction euler
  linear_combination he/2

end Identification
end Laughlin.Split
