import Laughlin.RotorAffine

/-! # Exact transverse speed in the moving chart -/
noncomputable section
namespace Laughlin.Sphere.Rotor
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a x y : X} {u t : ℝ} {p z : ℂ} (Q : Rotor t)

theorem diff_cross (B : Axes μ d R) (a x : X) :
    DifferentiableAt ℝ (Q.cross B a x) t := by
  unfold cross last first
  have h₁ := Q.d₁
  have h₂ := Q.d₂
  have h₃ := Q.d₃
  have h₄ := Q.d₄
  fun_prop

theorem diff_along (B : Axes μ d R) (a x : X) :
    DifferentiableAt ℝ (Q.along B a x) t := by
  unfold along
  have h₁ := Q.d₁
  have h₂ := Q.d₂
  have h₃ := Q.d₃
  have h₄ := Q.d₄
  fun_prop

theorem velocity (B : Axes μ d R) (a x : X) :
    HasDerivAt (Q.ratio B a x) (-deriv (Q.cross B a x) t) t := by
  have hn : Q.along B a x t ≠ 0 := (Q.along_one B a x).trans_ne one_ne_zero
  have he := (Q.diff_cross B a x).hasDerivAt.neg.div (Q.diff_along B a x).hasDerivAt hn
  exact he.congr_deriv (by simp [Q.cross_zero,Q.along_one])

theorem speed_eq (B : Axes μ d R) (a x : X) :
    ‖deriv (Q.ratio B a x) t‖ = Q.speed B a x := by
  rw [(Q.velocity B a x).deriv,norm_neg]
  rfl

theorem local_back (hB : Full B) (a x : X) :
    ∀ᶠ u in 𝓝 t, wedge d B.v a (Q.back hB a u x) x =
      Q.ratio B a x u * dot d B.v a x (Q.back hB a u x) := by
  have hn := (Q.diff_along B a x).continuousAt.eventually_ne
    ((Q.along_one B a x).trans_ne one_ne_zero)
  exact hn.mono fun u hu ↦ Q.ratio_of_carries (Q.carries_back hB a u x) hu

end Laughlin.Sphere.Rotor
