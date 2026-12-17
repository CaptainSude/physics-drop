import Laughlin.FockMeasured
import Laughlin.StereoSpin
import Laughlin.AxisComplete

/-! # Actual spherical charts and the invisible antipode -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}
open Filter Tracer
open scoped Topology
variable [IsProbabilityMeasure μ] {o : X} {n m : ℕ}

theorem off_pole (B : Axes μ d R) (o : X) : ∀ᵐ x ∂μ, d o x < 1 := by
  filter_upwards [Six.square_ae B.area o] with x hx
  have he : d o x ^2 < 1 := hx.2
  nlinarith only [he]

omit [IsProbabilityMeasure μ] in
theorem projective (D : Regular B) (o x : X) (hx : d o x < 1) :
    project B o (B.v o x / h d o x) = x := by
  have hn : h d o x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (height_pos ((B.area.area _).nn _) hx).ne'
  apply D.separate
  rw [← B.det o,wedge,(Stereo.coordinates ..).2,Stereo.first,div_mul_eq_mul_div,
    div_mul_cancel₀ _ hn,div_eq_mul_inv,mul_comm,sub_self,norm_zero]

def chart (D : Regular B) (o : X) : Chart.Affine μ d where
  point := project B o
  coord x := B.v o x / h d o x
  ae := by
    filter_upwards [off_pole B o] with x hx
    exact projective D o x hx
  dist z w := by
    rw [Stereo.dist B o z w,div_pow,mul_pow,Stereo.power,Stereo.power,Chart.chord,Chart.metric,Chart.metric,
      ← Complex.sq_norm,← Complex.sq_norm,← Complex.sq_norm]

theorem orientation (D : Regular B) (o : X) (z : ℂ) :
    represents B o ((chart D o).point z) (first z) (z * first z) := by
  have he : (first z:ℂ) = (↑(normFactor z):ℂ)⁻¹ := by
    rw [first,Complex.ofReal_inv,liftRadius,metric,← Complex.sq_norm,normFactor]
  refine ⟨1,norm_one,?_,?_⟩
  · change (first z:ℂ) = 1*h d o (project B o z)
    rw [one_mul,Stereo.first,he]
  change z * first z = 1*B.v o (project B o z)
  rw [one_mul,(Stereo.coordinates ..).2,he,div_eq_mul_inv]

end Laughlin.Transport.Orbital
