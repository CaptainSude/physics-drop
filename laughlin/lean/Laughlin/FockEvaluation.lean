import Laughlin.FockBorn

/-! # Constructing the spatial observation law from the same fields -/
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
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}
variable [IsProbabilityMeasure μ] {b : Config m}
namespace Vacuum
variable (W : Vacuum D₀ q) (Z : Exterior L) (G : Bulk T α)
variable {β : Type*} [Fintype β] [Zero β]
include W Z G

theorem measurement (D : Regular B) (hq : q = flux (r+2) m)
    (P : Apparatus E α β I μ d p (r+2) K) (hd : ∀ x, P.down x = T.down x)
    (hp : Function.Injective p) (hw : P.sector.w ∈ T.null)
    (hn : D₀.Q P.sector.w = (↑(r+2:ℕ):ℝ) • P.sector.w)
    (hc : ∀ i, T.down (p i) P.sector.w = 0) :
    Evaluation P := by
  intro x y
  obtain ⟨C,g,b,s,t,hb,hx,hy⟩ := cover D a p x y
  have hi : Function.Injective b := fun _ _ h ↦ hp (by rw [← hb]; exact congrArg C.point h)
  have hk (i) : T.down (C.point (b i)) P.sector.w = 0 := by
    rw [show C.point (b i) = p i from congrFun hb i,hc]
  obtain ⟨c,h₀,h₁,h₂⟩ := W.born Z G g hq hw hn P.sector.unit hi hk s t
  rw [hx] at h₁
  rw [hx,hy] at h₂
  simp_rw [hd]
  exact ⟨C,b,s,t,c,hb,hx,hy,h₀,h₁,h₂⟩

end Vacuum
end Laughlin.Transport.Orbital
