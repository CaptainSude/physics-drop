import Laughlin.TensorInvariance

/-! # The spinor field at an arbitrary center in one common representation -/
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
variable {β : Type*} [Fintype β] [Zero β] {n m : ℕ} {p : Fin m → X} {K : ℝ}
variable {T : Fields E B a k} {s : ℂ} {e : Label X}
namespace Encoding
variable (L : Encoding T q)

theorem local_pin (U : Flow S) (hu : U.J = T.J) (x : X) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ y z, B.v x y = z*h d x y →
      Column.value q (adapted L.b (ray B a x) (w • mate (ray B a x))) z *
      Column.value q (adapted L.c (ray B a x) (w • mate (ray B a x))) z = T.pin y := by
  obtain ⟨w,hw,he⟩ := at_change B a x
  refine ⟨w,hw,?_⟩
  intro y z hz
  obtain ⟨u,h,hp⟩ := he y z hz
  have ht : ground q (ray B a y) = u^q • normalized q (ray B a x) (w • mate (ray B a x)) z := by
    rw [hp,rescale,mul_pow,normalized,smul_smul]
  have hn : ‖u^q‖ = 1 := by rw [norm_pow,h,one_pow]
  rw [column,column,Fields.pin,← L.up,← L.down,ht,L.invariant U hu hn]

omit [FiniteDimensional ℝ E] in
theorem excitedB (x : X) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    ∃ i : Label X, i.point = x ∧
      adapted L.b (ray B a x) (w • mate (ray B a x)) 1 z = T.f i := by
  let i : Label X := ⟨x,true,true,z*w,by rw [norm_mul,hz,hw,one_mul]⟩
  refine ⟨i,rfl,?_⟩
  rw [adapted,ContinuousLinearMap.comp_apply,component_one]
  exact L.create i rfl

omit [FiniteDimensional ℝ E] in
theorem excitedC (x : X) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    ∃ i : Label X, i.point = x ∧
      adapted L.c (ray B a x) (w • mate (ray B a x)) 1 z = T.f i := by
  let i : Label X := ⟨x,true,false,z*w,by rw [norm_mul,hz,hw,one_mul]⟩
  refine ⟨i,rfl,?_⟩
  rw [adapted,ContinuousLinearMap.comp_apply,component_one]
  exact L.act i rfl

end Encoding
end Laughlin.Transport.Orbital
