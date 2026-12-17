import Laughlin.VacantShift

/-! # Removing the occupied component and controlling the cost pointwise -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy
variable (T : Fields E B a k) (L : Encoding T (k+2)) (G : Bulk T α)
  {u w : E}

def empty (x : X) (u : E) := u - T.up x (T.down x u)

omit [FiniteDimensional ℝ E] in
theorem kill (x : X) (u : E) : T.down x (empty T x u) = 0 := by
  have hn : T.down x (T.down x u) = 0 := (neg_eq_self ℝ E).mp (T.reverse _ _ _).symm
  have h := move T x x false (T.down x u)
  rw [← Fields.down,diagonal,Complex.one_re,Complex.one_im,one_smul,zero_smul,
    add_zero,hn,map_zero,sub_zero] at h
  rw [empty,map_sub,h,sub_self]

include G in
theorem distance (x : X) (u : E) : ‖u-empty T x u‖ ≤ ‖T.down x u‖ := by
  rw [empty,sub_sub_cancel]
  exact (T.up x).le_of_opNorm_le (T.bounded G.U G.hu (atPoint true false x))
    (T.down x u) |>.trans (one_mul _).le

include L in
omit [FiniteDimensional ℝ E] in
theorem local_bound (x y : X) (hu : T.lower y (T.down y u) = 0) :
    ⟪empty T x u,T.pair y (empty T x u)⟫ ≤ bill B k x y * ‖T.down x u‖^2 := by
  have hd : T.lower y (T.down y (T.down x u)) = 0 := by rw [T.commute,hu,map_zero]
  rw [T.pair_form,empty,map_sub,map_sub,hu,zero_sub,norm_neg]
  exact cost T L x y hd

end Vacancy
end Laughlin.Transport.Orbital
