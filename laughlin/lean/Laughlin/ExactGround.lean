import Laughlin.ExactZero

/-! # A canonical ground state for all configurations, including coincidences -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics
open scoped RealInnerProductSpace
variable {E α β X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {K t ℓ r : ℝ} {n m : ℕ} {z v : ℝ → Config 2}
  {A : Motion E} {V : Submodule ℝ E} {J : Op E}


namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) m)
variable (h : V ≠ ⊥) (x : Config m)

theorem ground : M.H x ((M.basis h).vector x) = 0 := by
  let w := (M.basis h).vector x
  have hw : M.Q.Q w = (↑(n+2:ℕ):ℝ) • w :=
    (M.Q.sector _).mp ((M.basis h).f x).property
  have he : ∀ y : Config (n+2), evaluate M.L (north M.D a) M.W.f w y = wave x y :=
    (M.basis h).section_eq x
  have hi := M.W.interaction M.D M.G.forget M.Z hw he
  change M.H x w = 0
  rw [H,ContinuousLinearMap.add_apply,hi,zero_add,ContinuousLinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  have hk : M.T.down (M.C.point (x i)) w = 0 := M.W.pin M.D M.G.forget M.Z hw he i
  rw [O,Fields.pin,ContinuousLinearMap.mul_apply,hk,map_zero]

def normal := ‖(M.basis h).vector x‖⁻¹ • (M.basis h).vector x

theorem unit : ‖M.normal h x‖ = 1 := by
  have h₀ := (M.metric h).norm_pos B.area x
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h₀.ne']

theorem at_zero : M.H x (M.normal h x) = 0 := by rw [normal,map_smul,M.ground,smul_zero]

theorem belongs : M.normal h x ∈ V := V.smul_mem _ ((M.basis h).f x).property

end Medium
end Laughlin.Transport.Assembly
