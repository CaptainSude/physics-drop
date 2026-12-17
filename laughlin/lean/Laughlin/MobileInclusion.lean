import Laughlin.MobileFrame

/-! # The real isometry used by the point comparison -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

variable {F : Submodule ℝ (Space (q+1))}

def inclusion (S : Jets.NumberSector F n m) (x : Fiber q n)
    (hs : S.space = sector _ n)
    (hw : x.val = ‖x‖ • S.w) (hi : S.iw = Complex.I • S.w) :
    Motion.NumberMap S x where
  U := (carrier q n).subtype.restrictScalars ℝ
  sector v := by rw [hs]; exact number v
  inner u v := real_inner _ _
  normalized := hw
  imaginary := by
    change Complex.I • x.val = _
    rw [hw,hi,smul_comm]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B} (D : Regular B)

include D in
theorem positioned (he : k+2 = flux n m)
    (v : Fiber (k+2) n) (hv : Section B o A v)
    {F : Submodule ℝ (Space (k+2+1))} (hf : F = Cut.zero (rays B o A) (k+2)) :
    ∃ S : Jets.NumberSector F n m, S.space = sector _ n ∧
      v.val = ‖v‖ • S.w ∧ S.iw = Complex.I • S.w := by
  subst F
  have h : ‖v‖^2 = Tracer.Plasma.Z μ d n A := by
    rw [value_norm B o,Tracer.Plasma.Z]
    simp_rw [at_positions B o v hv,Motion.homogeneous_sq]
  have hp : ‖v‖ ≠ 0 := fun e ↦ by
    have ha := Tracer.Plasma.Z_pos B.area n A
    rw [← h,e] at ha
    norm_num at ha
  obtain ⟨S,hs,hw,hi⟩ := frame o D he
    ((Cut.zero _ _).smul_mem ‖v‖⁻¹ hv.1)
    ((sector _ _).smul_mem _ (number v)) (by rw [norm_smul,norm_inv,norm_norm]; exact inv_mul_cancel₀ hp)
  exact ⟨S,hs,by rw [hw,smul_inv_smul₀ hp],by rw [hw,hi]⟩

end Laughlin.Occupied.Mobile
