import Laughlin.VacantNorm

/-! # Commuting the deleted orbital through the pair annihilator -/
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

omit [FiniteDimensional ℝ E] in
theorem move (x y : X) (j : Bool) (w : E) :
    T.f (atPoint false j y) (T.up x w) =
      (value B a k x y j).re • w + (value B a k x y j).im • T.J w -
        T.up x (T.f (atPoint false j y) w) := by
  apply eq_sub_of_add_eq
  exact congrArg (fun A : Op E ↦ A w) (T.car (atPoint false j y) (atPoint true false x))

omit [FiniteDimensional ℝ E] in
theorem reorder (x y : X) (hw : T.lower y (T.down y w) = 0) :
    T.lower y (T.down y (T.up x w)) =
      L.c (value B a k x y false • excited (k+2) (ray B a y) -
           value B a k x y true • ground (k+2) (ray B a y)) w := by
  have hj : T.lower y (T.J w) = T.J (T.lower y w) :=
    congrArg (fun A : Op E ↦ A w) (T.complex (atPoint false true y)).symm
  have hd : T.down y (T.up x w) = _ := move T x y false w
  rw [← Fields.down] at hd
  have he : T.lower y (T.up x (T.down y w)) = _ := move T x y true (T.down y w)
  change T.lower y (T.up x (T.down y w)) = _ - T.up x (T.lower y (T.down y w)) at he
  rw [hw,map_zero,sub_zero] at he
  rw [hd,map_sub,map_add,map_smul,map_smul,hj,he,map_sub,ContinuousLinearMap.sub_apply,
    L.scale,L.scale,L.down,L.lower]

include L in
omit [FiniteDimensional ℝ E] in
theorem cost (x y : X) (hw : T.lower y (T.down y w) = 0) :
    ‖T.lower y (T.down y (T.up x w))‖^2 ≤ bill B k x y * ‖w‖^2 := by
  rw [reorder T L x y hw,← sum B a,← combine B a y k]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (L.combined _ w)

end Vacancy
end Laughlin.Transport.Orbital
