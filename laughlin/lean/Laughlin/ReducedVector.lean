import Laughlin.ReducedSystem

/-! # A genuine inverse on the ambient space supplies the unique reduced vector -/
noncomputable section
namespace Laughlin.Transport.Reduced
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {H : Op E} {u v w x y : E}
  {D : ℝ → Op E} {f g : ℝ → E} {t : ℝ}

def response (V : Submodule ℝ E) (H : Op E) (u v y : E) : E :=
  Ring.inverse (system V H u v) y

namespace Plane
variable (P : Plane V H u v)
include P

theorem trivial (he : system V H u v x = 0) : x = 0 := by
  obtain ⟨hx,h₁,h₂,hz⟩ := P.solve V.zero_mem (inner_zero_right _) (inner_zero_right _) he
  obtain ⟨a,b,ha⟩ := P.span _ hx hz
  refine inner_self_eq_zero.mp (show ⟪x,x⟫ = 0 from ?_)
  calc
    ⟪x,x⟫ = ⟪a • u + b • v,x⟫ := by rw [← ha]
    _ = 0 := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h₁,h₂]; ring

theorem invertible : IsUnit (system V H u v) := by
  have hi : Function.Injective (system V H u v) := by
    intro x y h
    exact sub_eq_zero.mp (P.trivial (by rw [map_sub,h,sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,
    (LinearMap.injective_iff_surjective (f := (system V H u v).toLinearMap)).mp hi⟩

theorem solution (hy : y ∈ V) (hu : ⟪u,y⟫ = 0) (hv : ⟪v,y⟫ = 0) :
    response V H u v y ∈ V ∧ ⟪u,response V H u v y⟫ = 0 ∧
    ⟪v,response V H u v y⟫ = 0 ∧ H (response V H u v y) = y := by
  apply P.solve hy hu hv
  exact congrArg (fun A : Op E ↦ A y) (Ring.mul_inverse_cancel _ P.invertible)

end Plane
end Laughlin.Transport.Reduced
