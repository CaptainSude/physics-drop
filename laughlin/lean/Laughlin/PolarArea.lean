import Laughlin.PolarFrame

/-!
# Exact disintegration of spherical area

The two ingredients are area r² for a cap of half-chord radius r
and invariance under the axial rotations.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

namespace Regular
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Regular B)
  {f : X → ℝ≥0∞} (hf : Measurable f)

include D

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem latitude (a : X) (s : ℝ) :
    Measurable (fun z ↦ atRadius B a s z) :=
  (D.polar_meas a).comp (f := fun w : ℂ ↦ (s,w)) (measurable_const.prodMk measurable_id)

include hf in
theorem integrate (a : X) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ t, f (atRadius B a u (R.p t)) ∂ν := by
  have hm : Measurable (fun u ↦ ∫⁻ t, f (atRadius B a u (R.p t)) ∂ν) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp ((D.polar_meas a).comp (f := fun v : ℝ × Θ ↦ (v.1,R.p v.2)) (measurable_fst.prodMk (R.meas.comp measurable_snd)))
  have hg : Measurable (square d a) := (B.area.area a).meas.pow_const 2
  rw [← uniform_square B.area a,lintegral_map hm hg]
  calc
    _ = ∫⁻ t, ∫⁻ x, f (B.rot a t x) ∂μ ∂ν := by
      simp_rw [fun t ↦ (B.preserve a t).lintegral_comp hf]
      rw [lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ x, ∫⁻ t, f (B.rot a t x) ∂ν ∂μ :=
      lintegral_lintegral_swap (f := fun t x ↦ f (B.rot a t x)) (hf.comp (B.measurable a)).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [square_ae B.area a] with x hx
      obtain ⟨z,hz,he⟩ := D.lifted a hx
      simp_rw [he]
      exact R.translate (hf.comp (D.latitude a (square d a x))) hz

include hf in
theorem phase (a : X) (hz : ‖z‖ = 1) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ t, f (atRadius B a u (z*R.p t)) ∂ν := by
  rw [D.integrate hf a]
  exact lintegral_congr fun u ↦ (R.translate (hf.comp (D.latitude a u)) hz).symm

end Regular

theorem preserves_of_lintegral {Y : Type*} [MeasurableSpace Y]
    {σ : Measure Y} {g : Y → X} (hg : Measurable g)
    (h : ∀ f : X → ℝ≥0∞, Measurable f → (∫⁻ y, f (g y) ∂σ) = ∫⁻ x, f x ∂μ) :
    MeasurePreserving g σ μ := by
  refine ⟨hg,?_⟩
  ext s hs
  have hm : Measurable (s.indicator (fun _ ↦ (1:ℝ≥0∞))) := measurable_const.indicator hs
  have he := (lintegral_map hm hg).trans (h _ hm)
  simpa only [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ,one_mul] using he

end Laughlin.Sphere
