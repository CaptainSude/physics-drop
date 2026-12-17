import Laughlin.DiscMetric

/-! # Construction of the six-point atlas from measured spherical coordinates -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

theorem Stereo.log_radius (hs : s ∈ Ioo (0:ℝ) 1) :
    (exp (Six.logRadius s))^2 / (1+(exp (Six.logRadius s))^2) = s := by
  have h := sub_pos.mpr hs.2
  rw [Six.logRadius,← exp_nat_mul,show ↑(2:ℕ)* (log (s/(1-s))/2) = log (s/(1-s)) by
    push_cast; ring,exp_log (div_pos hs.1 h)]
  rw [div_eq_iff (by have := hs.1; positivity)]
  field_simp
  ring

theorem Regular.place (D : Regular B) (a : X) (hx : square d a x ∈ Ioo (0:ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
    Stereo.place B a (exp (Six.logRadius (square d a x))) z 1 = x := by
  have h₁ : 0 < d a x :=
    ((B.area.area a).nn x).lt_of_ne (fun h ↦ by
      have ha := hx.1
      simp [square,← h] at ha)
  have h₂ : d a x < 1 := (B.area.unit a x).lt_of_ne (fun h ↦ by
    have ha := hx.2
    simp [square,h] at ha)
  let z := B.v a x / (d a x:ℂ)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div,B.norm,Complex.norm_of_nonneg h₁.le,div_self h₁.ne']
  refine ⟨z,hz,?_⟩
  rw [Stereo.place,mul_one,Stereo.project_radius B a (exp_pos _) hz,Stereo.log_radius hx,
    atRadius,square,sqrt_sq h₁.le]
  exact D.from_ring h₁ h₂ hz (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₁.ne')).symm

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def Regular.atlas (D : Regular B) (a : X) :
    Six.Atlas μ d (disk R) separation 0 1 4 where
  sphere := B.area
  disc := Stereo.geometry D
  endpoints := by simp [separation]
  chart := Stereo.atScale B a 1
  measurable := Stereo.chart_meas D a 1
  metric := Stereo.chart_distance B a (norm_one (α := ℂ))
  cap_map w v hs := by
    let l := Six.logRadius (square d w v)
    obtain ⟨z,hz,hp⟩ := D.place w hs
    refine ⟨Stereo.place B w (exp l) z,Stereo.place_meas D w _ _,fun b f hf ↦ ?_,fun x ↦ ?_⟩
    · have he := Stereo.area D hf w (exp_pos l) hz b
      have hr : √((exp l)^2 / (1+(exp l)^2)) = d w v := by
        rw [Stereo.log_radius hs,square,sqrt_sq ((B.area.area w).nn v)]
      rw [hr] at he
      refine he.trans (lintegral_congr fun x ↦ ?_)
      simp only [element,separation,zero_sub,norm_neg,l]
    · rw [Stereo.recover hp]
      exact Stereo.chart_distance B w hz _

end Laughlin.Sphere
