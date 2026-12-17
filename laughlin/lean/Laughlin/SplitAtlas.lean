import Laughlin.BothNorms
import Laughlin.CotangentLaw

/-! # Constructing the affine frame used in the magnetic-length comparison -/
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
open Tracer.Six

theorem lift_eq (z : ℂ) : liftRadius z = normFactor z := by
  rw [liftRadius,metric,Complex.normSq_eq_norm_sq,normFactor]

theorem at_chart (B : Axes μ d R) (a : X) (z) :
    represents B a (project B a z) (first z) (z*(first z:ℂ)) := by
  refine ⟨1,norm_one,?_,?_⟩
  · rw [one_mul,Stereo.first,first,lift_eq,Complex.ofReal_inv]
  rw [one_mul,(Stereo.coordinates ..).2,first,lift_eq,Complex.ofReal_inv,div_eq_mul_inv]

theorem exists_affine [IsProbabilityMeasure μ] (D : Regular B) (a : X) :
    ∃ C : Affine μ d, AtPole B C a := by
  have hd (z w) : d (project B a z) (project B a w)^2 = chord z w := by
    rw [Stereo.dist B a,div_pow,mul_pow,← lift_eq,← lift_eq,liftRadius_sq,liftRadius_sq,
      Complex.sq_norm,Chart.chord]
  have he : ∀ᵐ x ∂μ, project B a (B.v a x / h d a x) = x := by
    filter_upwards [square_ae B.area a] with x hx
    have hx' : d a x < 1 := by have := hx.2; unfold square at this; nlinarith
    have hp : h d a x ≠ 0 := Complex.ofReal_ne_zero.mpr
      (height_pos ((B.area.area a).nn _) hx').ne'
    apply D.separate
    rw [(at_chart B a _).det, mul_right_comm,div_mul_cancel₀ _ hp,mul_comm,sub_self,norm_zero]
  exact ⟨⟨_,fun x ↦ B.v a x / h d a x,he,hd⟩,at_chart B a⟩

theorem pointed [IsProbabilityMeasure μ] (D : Regular B) : ∃ C : Affine μ d, Pointed B C := by
  obtain ⟨a,_⟩ := (ae_of_all μ (fun _ ↦ True.intro)).exists
  obtain ⟨C,h⟩ := exists_affine D a
  exact ⟨_,a,h⟩

end Laughlin.Split
