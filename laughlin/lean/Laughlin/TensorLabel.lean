import Laughlin.TensorScalar

/-! # Scalar coefficients of the canonical anticommutator -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}

structure Label (X : Type*) where
  point : X
  first : Bool
  create : Bool
  phase : ℂ
  unit : ‖phase‖ = 1

namespace Label
variable (r s : Label X)

def overlap (B : Axes μ d R) (a : X) (k : ℕ) (r s : Label X) : ℂ :=
  conj r.phase * s.phase *
    read (mode (k+2) (ray B a r.point) r.first) (mode (k+2) (ray B a s.point) s.first)

/-- In a holomorphic chart the annihilator is linear in the evaluation
column. Thus the contraction of c(u) with its adjoint b(v) is ⟨v,u⟩. -/
def car (B : Axes μ d R) (a : X) (k : ℕ) (r s : Label X) : ℂ :=
  if r.create = s.create then 0
  else if s.create then conj (overlap B a k r s) else overlap B a k r s

theorem overlap_spin (B : Axes μ d R) (a : X) (k : ℕ) :
    Spin k (d r.point s.point) ‖overlap B a k r s‖ := by
  rw [overlap,norm_mul,norm_mul,RCLike.norm_conj,r.unit,s.unit,one_mul,one_mul]
  exact spin ..

theorem zero_spin (B : Axes μ d R) (k : ℕ) :
    Spin k (d r.point s.point) 0 :=
  ⟨height _,height_nn _,by rw [height_sq ((B.area.area _).nn _)
    (B.area.unit _ _),sub_add_cancel],Or.inl rfl⟩

theorem car_spin (B : Axes μ d R) (a : X) (k : ℕ) :
    Spin k (d r.point s.point) ‖car B a k r s‖ := by
  unfold car
  split
  · rw [norm_zero]
    exact r.zero_spin s B k
  split
  · rw [RCLike.norm_conj]
    exact r.overlap_spin s B a k
  exact r.overlap_spin s B a k

theorem operator_spin (U : Flow S) (B : Axes μ d R) (a : X) (k : ℕ) :
    Spin k (d r.point s.point) ‖scalar U (car B a k r s)‖ := by
  rcases norm_scalar U (car B a k r s) with h|h
  · rw [h]; exact r.zero_spin s B k
  rw [h]
  exact r.car_spin s B a k

end Label
end Laughlin.Transport.Orbital
