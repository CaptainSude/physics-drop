import Laughlin.PolarArea

/-! # Reflection in a meridian of the sphere -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

def mirror (B : Axes μ d R) (a x : X) :=
  if 0 < d a x ∧ d a x < 1 then B.ring a (d a x) (conj (B.v a x)/(d a x:ℂ)) else x

namespace Regular
variable (D : Regular B)

include D in
theorem measurable_mirror (a : X) : Measurable (mirror B a) := by
  have hm := (B.area.area a).meas
  have hz := (Complex.continuous_conj.measurable.comp (B.meas a)).div hm.complex_ofReal
  exact Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const)) ((D.ring a).comp (hm.prodMk hz)) measurable_id

theorem data (B : Axes μ d R) (a x : X) :
    d a (mirror B a x) = d a x ∧
    (d a x < 1 → B.v a (mirror B a x) = conj (B.v a x)) := by
  unfold mirror
  split
  next h =>
    have hz : ‖conj (B.v a x)/(d a x:ℂ)‖ = 1 := by
      rw [norm_div,Complex.norm_conj,B.norm,Complex.norm_of_nonneg h.1.le,div_self h.1.ne']
    exact ⟨B.level _ _ h.1 h.2 _ hz,fun _ ↦ (B.param _ _ h.1 h.2 _ hz).trans
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.1.ne'))⟩
  next h =>
    refine ⟨rfl,fun hx ↦ ?_⟩
    have he : d a x = 0 := le_antisymm (le_of_not_gt fun ht ↦ h ⟨ht,hx⟩) ((B.area.area a).nn x)
    rw [norm_eq_zero.mp ((B.norm a x).trans he),map_zero]

theorem reflection (B : Axes μ d R) (a x y : X) :
    d (mirror B a x) (mirror B a y) = d x y := by
  have hx := data B a x
  have hy := data B a y
  rcases (B.area.unit a x).eq_or_lt with e|h₁
  · rw [B.pole (hx.1.trans e),hy.1,B.pole e]
  rcases (B.area.unit a y).eq_or_lt with e|h₂
  · rw [B.area.symm,B.pole (hy.1.trans e),hx.1,B.area.symm x y,B.pole e]
  rw [← B.det a,← B.det a x y,← Complex.norm_conj (wedge d B.v a x y),wedge,wedge,
    h,h,h,h,hx.1,hy.1,hx.2 h₁,hy.2 h₂,map_sub,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal]

theorem mirror_radius (B : Axes μ d R) (a : X)
    (hs : s ∈ Ioo (0:ℝ) 1) (hz : ‖z‖ = 1) :
    mirror B a (atRadius B a s z) = atRadius B a s (conj z) := by
  obtain ⟨he,hp⟩ := parameters B a hs hz
  rw [mirror,he,hp,if_pos (range hs),map_mul,Complex.conj_ofReal,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (range hs).1.ne')]
  rfl

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
include D

theorem mirror_area (a : X) : MeasurePreserving (mirror B a) μ μ := by
  apply preserves_of_lintegral (D.measurable_mirror a)
  intro f hf
  rw [D.integrate (f := fun x ↦ f (mirror B a x)) (hf.comp (D.measurable_mirror a)) a,
    D.integrate hf a]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp_rw [fun t ↦ mirror_radius B a hu (R.unit t)]
  exact R.reflect (hf.comp (D.latitude a u))

end Regular
end Laughlin.Sphere
