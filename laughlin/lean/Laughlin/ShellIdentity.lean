import Laughlin.GreenKernel

/-!
# The shell theorem on the sphere

The average of the directional field of a rotating source is exactly
the field of its center at every exterior point, and zero at the center.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Filter
open scoped ComplexConjugate
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν}
  {B : Axes μ d R} {w : ℝ} {z x a : X} {k : X → ℝ}

theorem Angle.surj (R : Angle ν) (c : ℂ) (hc : ‖c‖ = 1) : ∃ t, R.p t = c := by
  obtain ⟨t,_⟩ := (Eventually.of_forall (f := ae ν) fun _ ↦ trivial).exists
  obtain ⟨e,_,he⟩ := R.spin (c/R.p t) (by rw [norm_div,hc,R.unit,div_one])
  exact ⟨e t,(he t).trans (div_mul_cancel₀ _ (R.ne _))⟩

namespace Field
variable (H : Field B w z k)
include H

omit [IsProbabilityMeasure ν] in
theorem rotating (x : X) : ∃ b : ℂ, ∀ t, k (B.rot z t x) = 2 * (b*(R.p t)⁻¹).re := by
  obtain ⟨g,_,he⟩ := H.center
  refine ⟨g * h d z x / B.v z x,?_⟩
  intro t
  rw [he,h,B.dist]
  rcases lt_or_eq_of_le (B.area.unit z x) with hx|hx
  · rw [B.phase _ _ _ hx,h]
    simp only [div_eq_mul_inv,mul_inv]
    congr 2; ring
  simp [h,hx]

theorem central_mean (x) : (∫ t, k (B.rot z t x) ∂ν) = 0 := by
  obtain ⟨b,hb⟩ := H.rotating x
  simp_rw [hb]
  rw [integral_const_mul,R.inverse_linear,mul_zero]

theorem uniform : (∫ x, k x ∂μ) = 0 := by
  obtain ⟨t,ht⟩ := R.surj (-1) (by simp)
  obtain ⟨u,hu⟩ := R.surj 1 (by simp)
  have he x : k (B.rot z t x) = -k (B.rot z u x) := by
    obtain ⟨b,hb⟩ := H.rotating x
    simp [hb,ht,hu]
  have hi := (B.preserve z t).integral_comp' k
  simp_rw [he] at hi
  rw [integral_neg,(B.preserve z u).integral_comp' k] at hi
  linarith only [hi]

theorem shell (hx : d a x < d a z) : (∫ t, k (B.rot a t x) ∂ν) = k a := by
  obtain ⟨g,_,rfl⟩ := H.chart a
  let c := g*(h d a z*h d a x)
  let e := g*(conj (B.v a z)*B.v a x)
  let b := B.v a z * h d a x
  let f := -(h d a z * B.v a x)
  have hb : ‖f‖ < ‖b‖ := by
    unfold f
    rw [norm_neg,norm_mul,B.norm,Axes.h_norm]
    unfold b
    rw [norm_mul,B.norm,Axes.h_norm]
    exact inside ((B.area.area _).nn _) hx (B.area.unit _ _)
  have he (t : Θ) : kernel B a z g (B.rot a t x) =
      2 * ((c+e*R.p t)/(b+f*R.p t)).re := by
    have hh : h d a (B.rot a t x) = h d a x := by rw [h,h,B.dist]
    rw [kernel,dot,wedge,hh,B.phase _ _ _ (hx.trans_le (B.area.unit _ _))]
    unfold c e b f
    congr 3 <;> ring
  have h₀ : h d a x ≠ 0 := ofReal_ne_zero.mpr
    (height_pos ((B.area.area _).nn _) (hx.trans_le (B.area.unit _ _))).ne'
  simp_rw [he]
  rw [integral_const_mul,(R.real_ratio hb c e).2,kernel,dot,wedge,B.center,B.center_h]
  unfold c b
  rw [← mul_assoc,mul_div_mul_right _ _ h₀]
  simp

end Field
end Laughlin.Sphere
