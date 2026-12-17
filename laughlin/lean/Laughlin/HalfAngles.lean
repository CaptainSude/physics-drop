import Laughlin.Axes
import Laughlin.Midpoint
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Midpoints, opposite spinors and continuation along meridians -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Jets

theorem bisect {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ r = 2*s*height s ∧ 2*(height s)^2 = 1 + height r := by
  let s := √((1-height r)/2)
  have h := height_sq hr.le hr'.le
  have hs := height_nn r
  have hl : 0 < (1-height r)/2 := by nlinarith
  have hp : 0 < s := sqrt_pos.mpr hl
  have he : s^2 = (1-height r)/2 := sq_sqrt hl.le
  have hu : s ≤ r := (sq_le_sq₀ hp.le hr.le).mp (by nlinarith [height_le r])
  have h' := height_sq hp.le (hu.trans hr'.le)
  refine ⟨s,hp,hu,?_,by linarith⟩
  apply (sq_eq_sq₀ hr.le (mul_nonneg (by positivity) (height_nn _))).mp
  rw [mul_pow,mul_pow, h',he]
  linarith only [h]

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  (B : Axes μ d R) {s : ℝ} {x y c : X}

theorem Axes.diameter (hx : d c x = s) (hy : d c y = s) :
    d x y = ‖B.v c x - B.v c y‖ * height s := by
  rw [← B.det c,wedge,h,h,hx,hy,mul_comm (height s : ℂ),← sub_mul,norm_mul,
    Complex.norm_of_nonneg (height_nn _)]

theorem Axes.opposite (h : Opposite d c x y s) (hs : s ≤ 1/2) :
    B.v c y = -B.v c x := by
  obtain ⟨hl,hx,hy,he⟩ := h
  have hp := height_pos hl (lt_of_le_of_lt hs (by norm_num))
  have hh : ‖B.v c x - B.v c y‖ = 2*s :=
    mul_right_cancel₀ hp.ne' ((B.diameter hx hy).symm.trans he)
  have hu := parallelogram_law_with_norm ℂ (B.v c x) (B.v c y)
  rw [hh,B.norm,B.norm,hx,hy] at hu
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hu]))

include B in
theorem Axes.meridians : Meridians d := by
  constructor
  · intro x y h
    obtain hz|hp := ((B.area.area x).nn y).eq_or_lt
    · exact ⟨x,0,⟨le_rfl,B.area.self _,hz.symm,by rw [← hz,mul_zero,zero_mul]⟩,hz.le⟩
    obtain ⟨s,hs,hu,he,hh⟩ := bisect hp h
    let z := B.v x y / (d x y:ℂ)
    have hz : ‖z‖ = 1 := by rw [show z = _ from rfl,norm_div,B.norm,
      Complex.norm_of_nonneg hp.le,div_self hp.ne']
    let c := B.ring x s z
    have h₁ : d x c = s := B.level _ _ hs (hu.trans_lt h) _ hz
    have h₂ : B.v x c = s*z := B.param _ _ hs (hu.trans_lt h) _ hz
    have he' : B.v x y = (2:ℂ)*height s * B.v x c := by
      have hv : B.v x y = (d x y:ℂ)*z := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')).symm
      rw [hv,h₂,he]
      push_cast
      ring
    have h₃ : d c y = s := by
      rw [← B.det x,wedge,Sphere.h,Sphere.h,h₁,he']
      have h₄ : (2:ℂ)*(height s:ℂ)^2 = 1 + height (d x y) := by exact_mod_cast hh
      rw [show B.v x c * (height (d x y):ℂ) - (height s:ℂ) * (2 * (height s:ℂ) * B.v x c) =
        -B.v x c by linear_combination -(B.v x c) * h₄,norm_neg,B.norm,h₁]
    exact ⟨c,s,⟨hs.le,(B.area.symm ..).trans h₁,h₃,he⟩,hu⟩
  intro c s hs he
  have hu : s < 1 := by linarith
  have h₁ := B.level c s hs hu 1 norm_one
  have h₂ := B.level c s hs hu (-1) (by simp)
  refine ⟨_,_,hs.le,h₁,h₂,?_⟩
  rw [B.diameter h₁ h₂,B.param _ _ hs hu _ norm_one,B.param _ _ hs hu _ (by simp)]
  simp only [mul_one,mul_neg,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_of_nonneg hs.le]
  norm_num [height]

end Laughlin.Sphere
