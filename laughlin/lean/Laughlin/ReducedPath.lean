import Laughlin.ReducedSmooth

/-! # The response along a twice differentiable parallel unit vector -/
noncomputable section
namespace Laughlin.Transport.Reduced
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {H : Op E} {u v w x y : E}
  {D : ℝ → Op E} {f g : ℝ → E} {t : ℝ}
variable {J : Op E}

structure Path (V : Submodule ℝ E) (J : Op E) (D : ℝ → Op E) (f : ℝ → E) : Prop where
  once : Differentiable ℝ D
  twice : Differentiable ℝ (deriv D)
  iso : ∀ w, ‖J w‖ = ‖w‖
  square : ∀ w, J (J w) = -w
  anti : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫
  comm : ∀ t x, D t (J x) = J (D t x)
  plane : ∀ t, Plane V (D t) (f t) (J (f t))
  frame : ContDiff ℝ 2 f
  real : ∀ t, ⟪f t,deriv f t⟫ = 0
  imag : ∀ t, ⟪J (f t),deriv f t⟫ = 0

namespace Path
variable (P : Path V J D f)

def vector (V : Submodule ℝ E) (J : Op E) (D : ℝ → Op E) (f : ℝ → E) (t : ℝ) :=
  response V (D t) (f t) (J (f t)) (deriv f t)

include P

omit [FiniteDimensional ℝ E] in
theorem first : Differentiable ℝ f := P.frame.differentiable (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem second : Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n:=1)).mp P.frame).2.2.differentiable le_rfl

theorem diff : Differentiable ℝ (vector V J D f) :=
  fun t ↦ smooth (P.plane t) (P.once t) (P.first t)
    (J.differentiableAt.comp t (P.first t)) (P.second t)

theorem velocity (t) : deriv f t ∈ V := mem_deriv (fun u ↦ (P.plane u).first) (P.first t)

theorem solution (t) :
    vector V J D f t ∈ V ∧ ⟪f t,vector V J D f t⟫ = 0 ∧
      ⟪J (f t),vector V J D f t⟫ = 0 ∧ D t (vector V J D f t) = deriv f t :=
  (P.plane t).solution (P.velocity t) (P.real t) (P.imag t)

omit [FiniteDimensional ℝ E] in
theorem skew (t : ℝ) (x : E) : ⟪x,J (D t x)⟫ = 0 := by
  have he := P.anti x (D t x)
  rw [(P.plane t).symmetric,P.comm,real_inner_comm x] at he
  linarith only [he]

end Path
end Laughlin.Transport.Reduced
