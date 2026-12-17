import Laughlin.Axes

/-!
# The directional Green kernel of a source at x

A tangent at z is represented by a complex scalar in any spinor frame.
Its length in half-chord units is the modulus of that scalar. The value
of the kernel at its own pole is set to zero.
-/
noncomputable section
namespace Laughlin.Sphere
open Tracer Tracer.Plasma MeasureTheory Complex Filter
open scoped ComplexConjugate

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {w : ℝ} {z : X} {k : X → ℝ}

def kernel (B : Axes μ d R) (a z : X) (g : ℂ) (x : X) :=
  2 * (g * dot d B.v a z x / wedge d B.v a z x).re

def Field (B : Axes μ d R) (w : ℝ) (z : X) (k : X → ℝ) :=
  ∃ a g, ‖g‖ ≤ w ∧ k = kernel B a z g

theorem kernel_meas (B : Axes μ d R) (a z : X) (g : ℂ) : Measurable (kernel B a z g) := by
  have hv := B.meas a
  have hh := B.h_meas a
  unfold kernel dot wedge
  fun_prop

namespace Field
variable (H : Field B w z k)
include H

theorem chart (b : X) : ∃ g, ‖g‖ ≤ w ∧ k = kernel B b z g := by
  obtain ⟨a,g,hg,rfl⟩ := H
  obtain ⟨u,hu,he,hi⟩ := B.transition a b
  refine ⟨g * conj (u z) / u z,?_,?_⟩
  · simpa [norm_div,norm_mul,hu] using hg
  funext x
  have hx : u x ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  rw [kernel,kernel,hi,he]
  congr 2
  rw [show g * (conj (u z) * u x * dot d B.v b z x) =
    (g * conj (u z) * dot d B.v b z x)*u x by ring,
    show u z*u x*wedge d B.v b z x = (u z*wedge d B.v b z x)*u x by ring,
    mul_div_mul_right _ _ hx,div_mul_eq_mul_div,div_div]

theorem center : ∃ g : ℂ, ‖g‖ ≤ w ∧
    ∀ x, k x = 2*(g * h d z x / B.v z x).re := by
  obtain ⟨g,hg,rfl⟩ := H.chart z
  refine ⟨-g,by rwa [norm_neg],fun x ↦ ?_⟩
  simp only [kernel,dot,wedge,B.center_h,B.center,map_zero,zero_mul,one_mul,
    zero_sub,add_zero,div_neg,neg_mul,neg_div]

theorem meas : Measurable k := by
  obtain ⟨a,g,_,rfl⟩ := H
  exact kernel_meas B a z g

theorem nn : 0 ≤ w := by
  obtain ⟨_,g,hg,_⟩ := H
  exact (norm_nonneg g).trans hg

theorem self : k z = 0 := by
  obtain ⟨g,_,he⟩ := H.center
  simp [he]

theorem bound (x) : |k x| ≤ 2*w / d z x := by
  obtain ⟨g,hg,he⟩ := H.center
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by norm_num : (0:ℝ)≤2)).trans
  rw [norm_div,norm_mul,B.norm,Axes.h_norm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (norm_nonneg _) (height_le _)).trans hg) (by norm_num))
    ((B.area.area z).nn _)

theorem integrable [IsProbabilityMeasure μ] : Integrable k μ := by
  apply ((inv_int B.area z).const_mul (2*w)).mono' H.meas.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs,← div_eq_mul_inv]; exact H.bound x

end Field
end Laughlin.Sphere
