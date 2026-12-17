import Laughlin.RotationAngle

/-! # Closed lifts for a full turn and for exchange of two triples -/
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

@[simp] theorem metric_turn (z : ℂ) (t : ℝ) :
    metric (turn z t) = metric z := by
  simp [metric,turn,Complex.normSq_eq_norm_sq]

@[simp] theorem fraction_turn (z : ℂ) (t : ℝ) :
    R (turn z t) = R z := by
  simp [R,turn,metric,Complex.normSq_eq_norm_sq]

theorem chord_turn (z w : ℂ) (t : ℝ) :
    chord (turn z t) (turn w t) = chord z w := by
  rw [chord,metric_turn,metric_turn,turn,turn,← mul_sub,chord]
  simp [Complex.normSq_eq_norm_sq]

theorem winding_closed (z w : ℂ) : unit S z w (2*π) = unit S z w 0 := by
  simp [unit,state,orbit,turn]

theorem swap_zeros (z w : ℂ) : holes (clusters 3 z w) = holes (clusters 3 w z) := by
  rw [holes,holes,Fin.prod_univ_add,Fin.prod_univ_add]
  simp only [clusters,poles,Fin.append_left,Fin.append_right]
  rw [mul_comm]

theorem exchange_closed (S : Section V J n (3+3)) (z : ℂ) :
    unit S z (-z) π = unit S z (-z) 0 := by
  have he : S.f (clusters 3 (-z) z) = S.f (clusters 3 z (-z)) := by
    apply S.faithful
    intro x
    rw [S.section_eq,S.section_eq,wave,wave,swap_zeros]
  simp [unit,state,orbit,turn,Section.vector,he]

theorem contact : angle S 0 0 t = 0 := by
  have he : unit S 0 0 = fun _ ↦ unit S 0 0 0 := by
    funext x
    simp [unit,state,orbit,turn]
  unfold angle berry connection
  rw [he]
  simp [smooth,R]

variable [FiniteDimensional ℝ E]
include U skew

theorem evaluate (B : Axes μ d P) (a : X)
    (hu : u ∈ Set.Ioo (0:ℝ) ↑(n+1:ℕ)) (he : ↑(n+1:ℕ)*chord z w = u) (T : ℝ) :
    angle S z w T =
      T * (m - compression z w * u * Guest.slope (Guest.profile B 3 m a n) u) := by
  let D := Guest.slope (Guest.profile B 3 m a n) u
  have hi (s : ℝ) : connection S z w s = m - compression z w*u*D + smooth n m z w := by
    have hj := identity S U skew B a hu
      (show ↑(n+1:ℕ)*chord (turn z s) (turn w s) = u by rw [chord_turn,he])
    rw [connection_eq S U skew B.area]
    simp only [statistical,smooth,compression,fraction_turn] at hj
    exact sub_eq_iff_eq_add.mp hj
  unfold angle berry
  simp_rw [hi]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold D
  ring

end Laughlin.Chart.Group
