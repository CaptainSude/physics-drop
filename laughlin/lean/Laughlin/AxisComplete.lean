import Laughlin.SphericalPair

/-! # Existence of the antipode and representatives for all spinors -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Axes
variable (B : Axes μ d R)

include B in
theorem opposite_pair (a : X) : ∃ x y, d x y = 1 := by
  let s := √(1/2 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 1/2 := sq_sqrt (by norm_num)
  have hu : s < 1 := by nlinarith
  have hv : height s = s := by unfold height; rw [he]; norm_num [s]
  have hn : ‖(-1:ℂ)‖ = 1 := by simp
  refine ⟨B.ring a s 1,B.ring a s (-1),?_⟩
  rw [B.diameter (B.level a s hs hu _ norm_one) (B.level a s hs hu _ hn),
    B.param a s hs hu _ norm_one,B.param a s hs hu _ hn,hv,mul_one,mul_neg_one,sub_neg_eq_add,
    ← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
  linarith only [he]

variable [IsProbabilityMeasure ν]
include B in
theorem antipode (a : X) : ∃ y, d a y = 1 := by
  obtain ⟨x,y,e⟩ := B.opposite_pair a
  obtain ⟨p,t,h⟩ := B.transitive x a
  exact ⟨B.rot p t y,by rw [← at_zero B.area h,B.turn,e]⟩

theorem full : Full B := by
  intro a z w h
  have hn : height ‖w‖ = ‖z‖ := by
    rw [height,show 1-‖w‖^2 = ‖z‖^2 by linarith only [h],sqrt_sq (norm_nonneg _)]
  have hu : ‖w‖ ≤ 1 := by nlinarith only [h,sq_nonneg ‖z‖]
  rcases hu.eq_or_lt with h₁|h₁
  · obtain ⟨y,hy⟩ := B.antipode a
    have hz : z = 0 := norm_eq_zero.mp (by rw [← hn,h₁,height_one])
    have hm : B.v a y ≠ 0 := norm_ne_zero_iff.mp (by rw [B.norm,hy]; norm_num)
    refine ⟨y,w/B.v a y,by rw [norm_div,h₁,B.norm,hy,div_one],?_,
      (div_mul_cancel₀ _ hm).symm⟩
    simp [Sphere.h,hy,hz]
  rcases (norm_nonneg w).eq_or_lt with h₀|h₀
  · have he : ‖z‖ = 1 := by rw [← hn,← h₀,height_zero]
    refine ⟨a,z,he,by simp [Sphere.h,B.area.self],?_⟩
    rw [B.center,mul_zero]
    exact norm_eq_zero.mp h₀.symm
  have hz : ‖z‖ ≠ 0 := by rw [← hn]; exact (height_pos h₀.le h₁).ne'
  let g := z / (‖z‖:ℂ)
  have hg : ‖g‖ = 1 := by
    rw [show g = _ from rfl,norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self hz]
  let p := w / (g*↑‖w‖)
  have hm : ‖g*↑‖w‖‖ = ‖w‖ := by rw [norm_mul,hg,Complex.norm_of_nonneg h₀.le,one_mul]
  have hp : ‖p‖ = 1 := by unfold p; rw [norm_div,hm,div_self h₀.ne']
  refine ⟨B.ring a ‖w‖ p,g,hg,?_,?_⟩
  · rw [Sphere.h,B.level _ _ h₀ h₁ _ hp,hn]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)).symm
  rw [B.param _ _ h₀ h₁ _ hp,← mul_assoc]
  exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mp (hm.trans_ne h₀.ne'))).symm

end Axes
end Laughlin.Sphere
