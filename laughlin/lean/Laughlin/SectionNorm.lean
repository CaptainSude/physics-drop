import Laughlin.Section

/-! # The exact normalization, including the metric of each pin -/
noncomputable section
open MeasureTheory Finset Complex Filter
namespace Laughlin.Chart
open Tracer Tracer.Plasma

variable {n m : ℕ} {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}
  [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {C : Affine μ d} {S : Section V J n m}

/-- The standard spinor-chart inner product. An overall positive constant
is allowed for conventions on normalization of exterior powers. -/
structure Isometry (C : Affine μ d) (S : Section V J n m) where
  c : ℝ
  pos : 0 < c
  norm : ∀ v : V, ‖(v : E)‖^2 = c * ∫ x,
    normSq (S.read (C.coord ∘ x) v) / metricProd (C.coord ∘ x) (flux n m) ∂configMeasure μ n

namespace Isometry
variable [IsProbabilityMeasure μ] (U : Isometry C S)

theorem norm_eq (a : Config m) :
    ‖S.vector a‖^2 = U.c * (metricProd a n * Z μ d n (C.point ∘ a)) := by
  rw [Section.vector,U.norm,Z]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  have he : ∀ᵐ x ∂configMeasure μ n, ∀ i, C.point (C.coord (x i)) = x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  filter_upwards [he] with x hx
  rw [S.section_eq,C.wave_norm,show C.point ∘ C.coord ∘ x = x from funext hx]

variable (G : SphereArea μ d)
include G U

theorem nonzero (a : Config m) : 0 < ‖S.vector a‖^2 :=
  (U.norm_eq a).symm ▸ mul_pos U.pos (mul_pos (metricProd_pos _ _) (Z_pos G _ _))

theorem norm_pos (a : Config m) : 0 < ‖S.vector a‖ := by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro h
  have he := U.nonzero G a
  rw [← h] at he; norm_num at he

theorem log_eq (a : Config m) :
    Real.log (‖S.vector a‖^2) = Real.log U.c +
      (n * ∑ i, Real.log (metric (a i)) + Real.log (Z μ d n (C.point ∘ a))) := by
  have hz := (Z_pos G n (C.point ∘ a)).ne'
  rw [U.norm_eq,Real.log_mul U.pos.ne' (mul_ne_zero (metricProd_pos _ _).ne' hz),
    Real.log_mul (metricProd_pos _ _).ne' hz,metricProd,
    Real.log_prod _ _ (fun i _ ↦ (pow_pos (metric_pos _) n).ne')]
  simp only [Real.log_pow,Finset.mul_sum]

end Isometry
end Laughlin.Chart
