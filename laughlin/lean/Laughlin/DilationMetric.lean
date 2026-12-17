import Laughlin.Dilation

/-! # Two-point distortion under the conformal dilation -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Dilation
variable {t : ℝ}
variable (B : Axes μ d R) (ht : 0 < t)
include ht

theorem vertical (a x : X) :
    B.v a (move B a t x) = (↑(√t):ℂ)*B.v a x / ↑(√(J t (square d a x))) := by
  have hs := range B a x
  rw [move]
  split
  · rename_i hx
    have hn : d a x ≠ 0 := fun he ↦ by
      have ho := hx.1
      simp [square,he] at ho
    rw [(Regular.parameters B a (subunit ht hx) (norm_phase B hx)).2,
      fraction,sqrt_div (mul_nonneg ht.le hs.1),sqrt_mul ht.le,square,
      sqrt_sq ((B.area.area a).nn x),angle,Complex.ofReal_div,Complex.ofReal_mul,J]
    have hu := Complex.ofReal_ne_zero.mpr hn
    field_simp
  · rename_i hx
    rcases hs.1.eq_or_lt with he|he
    · have hz : B.v a x = 0 := norm_eq_zero.mp ((B.norm a x).trans
        (sq_eq_zero_iff.mp he.symm))
      simp [hz]
    rcases hs.2.eq_or_lt with e|e
    · rw [e,show J t 1 = t by unfold J; ring,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr ht).ne')]
    exact (hx ⟨he,e⟩).elim

theorem horizontal (a x : X) :
    h d a (move B a t x) = h d a x / ↑(√(J t (square d a x))) := by
  rw [h,h,← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (height_nn _) (div_nonneg (height_nn _) (sqrt_nonneg _))).mp
  have hp := pos ht (range B a x)
  rw [div_pow,sq_sqrt hp.le,height_sq ((B.area.area _).nn _) (B.area.unit ..),
    height_sq ((B.area.area _).nn _) (B.area.unit ..)]
  change 1-square d a (move B a t x) = (1-square d a x) / J t (square d a x)
  rw [radial B ht]
  unfold fraction
  change 1-t*square d a x/J t (square d a x) = _
  field_simp
  unfold J
  ring

theorem distortion (a x y : X) :
    d (move B a t x) (move B a t y) =
    √t / (√(J t (square d a x)) * √(J t (square d a y))) * d x y := by
  have he :
      wedge d B.v a (move B a t x) (move B a t y) =
      (↑(√t / (√(J t (square d a x)) * √(J t (square d a y)))):ℂ)*wedge d B.v a x y := by
    rw [wedge,wedge,vertical B ht,vertical B ht,horizontal B ht,horizontal B ht]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← B.det a,he,norm_mul,Complex.norm_of_nonneg (by positivity), B.det]

theorem two_point (a x y : X) :
    d (move B a t x) (move B a t y)^2 =
    t / (J t (square d a x)*J t (square d a y)) * (d x y)^2 := by
  rw [distortion B ht,mul_pow,div_pow,mul_pow,sq_sqrt ht.le,
    sq_sqrt (pos ht (range B a x)).le,sq_sqrt (pos ht (range B a y)).le]

end Dilation
end Laughlin.Sphere
