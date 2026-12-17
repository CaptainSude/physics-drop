import Laughlin.TensorCombine

/-! # Matrix elements from the chord and the spinor determinant -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}

theorem same (B : Axes μ d R) (a x y : X) :
    inner (ray B a x) (ray B a y) = dot d B.v a x y := by
  simp [ray,inner,dot,h]

theorem swapped (B : Axes μ d R) (a x y : X) :
    inner (mate (ray B a x)) (ray B a y) = -wedge d B.v a x y := by
  simp only [ray,inner,mate,Bool.false_eq_true,↓reduceIte,map_neg,starRingEnd_self_apply,wedge]
  ring

theorem other (B : Axes μ d R) (a x y : X) :
    inner (ray B a x) (mate (ray B a y)) = conj (wedge d B.v a x y) := by
  simp only [ray,inner,mate,Bool.false_eq_true,↓reduceIte,wedge,map_sub,map_mul]
  ring

theorem distance (B : Axes μ d R) (a x y : X) :
    ‖dot d B.v a x y‖ = height (d x y) := by
  obtain ⟨f,hf,_,hd⟩ := B.transition a x
  rw [hd,norm_mul,norm_mul,RCLike.norm_conj,hf,hf,one_mul,one_mul]
  simp only [dot,B.center_h,B.center,map_zero,zero_mul,one_mul,add_zero,Axes.h_norm]

theorem identity (B : Axes μ d R) (a x y : X) :
    ‖dot d B.v a x y‖^2 + d x y^2 = 1 := by
  rw [distance,height_sq ((B.area.area _).nn _) (B.area.unit _ _),sub_add_cancel]

theorem cross (B : Axes μ d R) (a x y : X) :
    wedge d B.v a x y * conj (wedge d B.v a x y) = ((d x y:ℂ)^2) := by
  rw [Complex.mul_conj,← Complex.sq_norm,B.det,Complex.ofReal_pow]

theorem parallel (B : Axes μ d R) (a x y : X) :
    conj (dot d B.v a x y) * dot d B.v a x y = 1 - (d x y:ℂ)^2 := by
  rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,distance,
    height_sq ((B.area.area _).nn _) (B.area.unit _ _)]
  push_cast
  rfl

end Laughlin.Transport.Orbital
