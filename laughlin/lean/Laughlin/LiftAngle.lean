import Laughlin.ExactLine

/-! # Integrating the real connection in a twice differentiable frame -/
noncomputable section
namespace Laughlin.Transport
open Real MeasureTheory Dynamics
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {f : ℝ → E} {t : ℝ}

namespace Flow
variable (U : Flow S)

def velocity (f : ℝ → E) (t : ℝ) := -⟪U.J (f t),deriv f t⟫
def angle (f : ℝ → E) (t : ℝ) := ∫ s in (0:ℝ)..t, U.velocity f s
def lift (f : ℝ → E) (t : ℝ) := U.R (U.angle f t) (f t)

theorem vel_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (U.velocity f) := by
  have h : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  exact ((U.J.contDiff.comp h).inner ℝ ((contDiff_succ_iff_deriv (n:=1)).mp hf).2.2).neg

theorem angle_deriv (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (U.angle f) (U.velocity f t) t := by
  have h := (U.vel_smooth hf).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem angle_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (U.angle f) := by
  refine (contDiff_succ_iff_deriv (n:=1)).mpr ⟨fun t ↦
    (U.angle_deriv hf t).differentiableAt,by simp,?_⟩
  rw [show deriv (U.angle f) = U.velocity f from funext fun t ↦ (U.angle_deriv hf t).deriv]
  exact U.vel_smooth hf

theorem lift_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (U.lift f) := by
  have h := U.angle_smooth hf
  exact (h.cos.smul hf).add (h.sin.smul (U.J.contDiff.comp hf))

theorem lift_initial (f : ℝ → E) : U.lift f 0 = f 0 := by simp [lift,angle]

end Flow
end Laughlin.Transport
