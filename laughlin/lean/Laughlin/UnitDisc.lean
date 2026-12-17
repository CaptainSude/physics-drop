import Laughlin.StereoSpin

/-! # Normalized area in the stereographic unit disc -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

def draw (R : Angle ν) (p : ℝ × Θ) := (√p.1:ℂ)*R.p p.2
def disk (R : Angle ν) : Measure ℂ :=
  ((volume.restrict (Ioo (0:ℝ) 1)).prod ν).map (draw R)
def separation (z w : ℂ) : ℝ := ‖z-w‖

theorem draw_meas (R : Angle ν) : Measurable (draw R) :=
  measurable_fst.sqrt.complex_ofReal.mul (R.meas.comp measurable_snd)
theorem draw_norm (R : Angle ν) (u t) : ‖draw R (u,t)‖ = √u := by
  simp [draw,R.unit]

variable [IsProbabilityMeasure ν]
instance disk_probability (R : Angle ν) : IsProbabilityMeasure (disk R) := by
  haveI : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map (draw_meas R).aemeasurable

theorem disk_formula (R : Angle ν) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂disk R) =
       ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ t, f (draw R (u,t)) ∂ν := by
  rw [disk,lintegral_map hf (draw_meas R)]
  exact lintegral_prod _ (hf.comp (draw_meas R)).aemeasurable

theorem in_disk (R : Angle ν) : ∀ᵐ z ∂disk R, ‖z‖ < 1 := by
  apply (ae_map_iff (draw_meas R).aemeasurable
    (measurableSet_lt measurable_id.norm measurable_const)).mpr
  have he : MeasurePreserving Prod.fst
      ((volume.restrict (Ioo (0:ℝ) 1)).prod ν) (volume.restrict (Ioo (0:ℝ) 1)) :=
    measurePreserving_fst
  filter_upwards [he.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
  rw [id_eq,show p = (p.1,p.2) by rfl,draw_norm]
  exact (Regular.range hp).2

omit [IsProbabilityMeasure ν]
namespace Stereo
def place (B : Axes μ d R) (a : X) (r : ℝ) (p z : ℂ) :=
  project B a ((r:ℂ)*p*z)

theorem scale (r : ℝ) (hz : ‖z‖ = 1) (w) :
    normFactor ((r:ℂ)*z*w) = √(metricFactor r ‖w‖) := by
  simp only [normFactor,norm_mul,hz,mul_one,Complex.norm_real,norm_eq_abs,mul_pow,
    sq_abs,metricFactor]

theorem place_meas (D : Regular B) (a : X) (r : ℝ) (p : ℂ) :
    Measurable (place B a r p) :=
  (measurable D a).comp (measurable_const.mul measurable_id)

theorem separated (B : Axes μ d R) (a : X) (hr : 0 < r) (hz : ‖z‖ = 1) (x y : ℂ) :
    d (place B a r z x) (place B a r z y) =
      r*separation x y / (√(metricFactor r ‖x‖) * √(metricFactor r ‖y‖)) := by
  rw [place,place,Stereo.dist B a,scale _ hz,scale _ hz,← mul_sub,norm_mul,norm_mul,
    hz,Complex.norm_of_nonneg hr.le,mul_one,separation]

theorem project_radius (B : Axes μ d R) (a : X) (hr : 0 < r) (hz : ‖z‖ = 1) :
    project B a ((r:ℂ)*z) = atRadius B a (r^2/(1+r^2)) z := by
  have hn : ‖(r:ℂ)*z‖ = r := by rw [norm_mul,hz,Complex.norm_of_nonneg hr.le,mul_one]
  rw [atRadius,sqrt_div (sq_nonneg _),sqrt_sq hr.le,project,if_neg (norm_ne_zero_iff.mp
    (hn.trans_ne hr.ne')),normFactor,hn,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

end Stereo
end Laughlin.Sphere
