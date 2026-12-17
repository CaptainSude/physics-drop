import Laughlin.TensorLocal

/-! # One tensor representation for the moving pin and its local frames -/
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

theorem coherent_tensor (q : ℕ) {C : Chart.Affine μ d} (z : ℂ)
    (h : represents B a (C.point z) (Chart.first z) (z*Chart.first z)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Laughlin.Spin.tensor q z = u • ground q (ray B a (C.point z)) := by
  obtain ⟨g,hg,h₁,h₂⟩ := h
  refine ⟨g^q,by rw [norm_pow,hg,one_pow],?_⟩
  rw [← rescale]
  have he : Laughlin.Spin.spinor z = g • ray B a (C.point z) := by
    funext i
    cases i
    · exact h₁
    exact h₂
  funext σ
  rw [Laughlin.Spin.tensor,he]
  rfl

def Encoding.spin (L : Encoding T q) (U : Flow S) (hu : U.J = T.J)
    (C : Chart.Affine μ d)
    (h : ∀ z, represents B a (C.point z) (Chart.first z) (z*Chart.first z)) :
    Laughlin.Spin.TensorFields q (fun z ↦ T.pin (C.point z)) where
  b := L.b
  c := L.c
  up := L.first
  down := L.second
  occupation z p hp := by
    obtain ⟨w,hw,he⟩ := coherent_tensor q z (h z)
    change T.pin (C.point z) = L.b (p • Laughlin.Spin.tensor q z) *
      L.c (p • Laughlin.Spin.tensor q z)
    rw [he,smul_smul,L.invariant U hu (by rw [norm_mul,hp,hw,mul_one]),L.up,L.down]
    rfl

namespace Data
variable (G : Data E α β B a p n K)

theorem frame (L : Encoding G.T (Chart.flux n m)) (x : X) :
    Nonempty (Column.Frame G.apparatus B x) := by
  obtain ⟨w,hw,hg⟩ := L.local_pin G.U G.hu x
  refine ⟨{
    b := adapted L.b (ray B a x) (w • mate (ray B a x))
    c := adapted L.c (ray B a x) (w • mate (ray B a x))
    zeroB := ?_
    zeroC := ?_
    oneB := fun z hz ↦ L.excitedB x hw hz
    oneC := fun z hz ↦ L.excitedC x hw hz
    pin := hg }⟩
  · rw [adapted,ContinuousLinearMap.comp_apply,component_zero,L.up]; rfl
  rw [adapted,ContinuousLinearMap.comp_apply,component_zero,L.down]; rfl

theorem model (L : Encoding G.T (Chart.flux n m)) (h : Full B)
    (R : ∀ o (t : ℝ) (Q : Rotor t), Nonempty (Column.Representation G.apparatus B o Q)) :
    Column.Model G.apparatus B := ⟨h,G.frame L,R⟩

end Data
end Laughlin.Transport.Orbital
