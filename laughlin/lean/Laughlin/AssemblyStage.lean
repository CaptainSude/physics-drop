import Laughlin.AssemblySpectrum

/-! # Identifying the instantaneous number-sector line -/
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

variable [IsProbabilityMeasure μ] {M : Medium α B a A.V A.J (n+2) m}
  {h : Single M.T K} {x : Config m}

omit [FiniteDimensional ℝ E] in
theorem occupied (hw : A.w 0 ∈ A.V) : A.V ≠ ⊥ :=
  fun hv ↦ (norm_ne_zero_iff.mp ((A.unit 0).trans_ne one_ne_zero)) (by rwa [hv,Submodule.mem_bot] at hw)

structure Stage (A : Motion E) (M : Medium α B a A.V A.J (n+2) m)
    (_h : Single M.T K) (x : Config m) (t : ℝ) : Prop where
  large : 3 ≤ n+2
  count : m ≤ n+2+2
  distinct : Function.Injective x
  start : A.w 0 ∈ A.V
  energy : A.H t = M.H x

namespace Stage
variable (P : Stage A M h x t)

theorem ground (P : Stage A M h x t) : A.w t ∈ (M.electronic h x).survivors univ := by
  rw [← M.null,← P.energy,A.ground]

theorem zeros (M : Medium α B a A.V A.J (n+2) m)
    (h : Single M.T K) (x : Config m) (w : E) (hw : w ∈ A.V)
    (hz : w ∈ (M.electronic h x).survivors univ) (hu : A.V ≠ ⊥) :
    Ordinary x (Assembly.read (M.basis hu) 1 w) := by
  rw [M.raw hu w hw]
  exact M.Z.constraints M.columns M.G.forget rfl hz.1 (fun i ↦ hz.2 i (mem_univ _)) M.W.phase

theorem line : Line (M.basis (occupied P.start)) x t ((M.electronic h x).survivors univ) where
  distinct := P.distinct
  start := P.start
  ground := P.ground
  imaginary := by rw [← M.null,← P.energy,A.comm,A.ground,map_zero]
  number := M.conserved h x
  zeros w hw hz := zeros M h x w hw hz _

end Stage
end Laughlin.Transport.Assembly
