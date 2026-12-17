import Laughlin.TripleAngle
import Laughlin.Braid

/-!
# Berry angle measured on normalized vectors

Angles are real integrals, with the orientation given by increasing
azimuth. The statistical angle subtracts only the smooth term.
-/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Angle ν} {B : Axes μ d P}
  {C : Affine μ d} (S : Section V J n (m+3)) (U : Isometry C S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

def turn (z : ℂ) (t : ℝ) := Braid.phase t*z
def orbit (m : ℕ) (z w : ℂ) (t : ℝ) := clusters m (turn z t) (turn w t)
def state (z w : ℂ) (t : ℝ) := S.vector (orbit m z w t)
def unit (z w : ℂ) (t : ℝ) := ‖state S z w t‖⁻¹ • state S z w t

def connection (z w : ℂ) (t : ℝ) :=
  -⟪J (unit S z w t),deriv (unit S z w) t⟫

def berry (z w : ℂ) (T : ℝ) := ∫ t in 0..T, connection S z w t
def angle (z w : ℂ) (T : ℝ) := berry S z w T - T*smooth n m z w

theorem turn_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (turn z) (Complex.I * turn z t) t := by
  have hd := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).mul_const z
  apply hd.congr_deriv
  rw [turn,Braid.phase,Complex.ofReal_one]
  ring

theorem tangent (m : ℕ) (z w : ℂ) (t : ℝ) :
    velocity (orbit m z w) (rotate (orbit m z w t)) t := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [orbit,clusters,poles,Fin.append_left,rotate]
    exact turn_deriv z t
  simp only [orbit,clusters,poles,Fin.append_right,rotate]
  exact turn_deriv w t

variable [FiniteDimensional ℝ E]

theorem state_deriv (z w : ℂ) (t : ℝ) :
    HasDerivAt (state S z w)
      (↑(S.rate (orbit m z w t) (rotate (orbit m z w t))) : E) t := by
  rw [S.rate_eq (tangent m z w t)]
  exact S.differentiate (tangent m z w t)

include U
omit [FiniteDimensional ℝ E] in
theorem length (G : SphereArea μ d) (z w : ℂ) (t : ℝ) : ‖unit S z w t‖ = 1 := by
  have hp : 0 < ‖state S z w t‖ := U.norm_pos G _
  rw [unit,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']

theorem scalar (G : SphereArea μ d) (z w : ℂ) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ ‖state S z w s‖⁻¹) t := by
  have hp : 0 < ‖state S z w t‖ := U.norm_pos G _
  exact ((state_deriv S z w t).differentiableAt.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne'

theorem regular (G : SphereArea μ d) (z w : ℂ) :
    Differentiable ℝ (unit S z w) :=
  fun t ↦ (scalar S U G z w t).smul (state_deriv S z w t).differentiableAt

include skew in
theorem connection_eq (G : SphereArea μ d) (z w : ℂ) (t : ℝ) :
    connection S z w t = raw S (turn z t) (turn w t) := by
  have hd := (scalar S U G z w t).hasDerivAt.fun_smul (state_deriv S z w t)
  have ho : ⟪J (state S z w t),state S z w t⟫ = 0 := by
    have he := skew (state S z w t) (state S z w t)
    rw [real_inner_comm (J (state S z w t))] at he
    linarith only [he]
  unfold connection unit
  rw [hd.deriv,map_smul,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,ho,mul_zero,add_zero]
  unfold state orbit raw Section.connection
  ring

end Laughlin.Chart.Group
