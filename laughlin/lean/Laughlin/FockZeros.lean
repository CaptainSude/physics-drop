import Laughlin.FockPolynomial

/-! # Electron pair and point zero conditions derived from the Hamiltonian -/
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
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}
open Function

def evaluate (L : Encoding T q) (g : Columns B a C) (f : E →L[ℝ] ℂ) (w : E) (y : Config n) :=
  f (contract (L.col g) y w)

namespace Exterior
variable (Z : Exterior L) (g : Columns B a C)
include Z

omit [FiniteDimensional ℝ E] in
theorem col_complex (z : ℂ) : T.J * L.col g z = L.col g z * T.J := Z.complex _

omit [FiniteDimensional ℝ E] in
theorem pin {w : E} {z : ℂ} (hz : T.down (C.point z) w = 0)
    (y : Config (n+1)) (i : Fin (n+1)) (f : E →L[ℝ] ℂ) :
    evaluate L g f w (update y i z) = 0 := by
  obtain ⟨D,_,hd⟩ := place_one (Z.swap g) (Z.col_complex g) y i
  rw [evaluate,hd,ContinuousLinearMap.mul_apply,L.killed g hz,map_zero,map_zero]

theorem constraints [IsFiniteMeasure μ] (G : FreeFlow T α)
    (hq : q = flux (n+2) m) {w : E} (hw : w ∈ T.null)
    {p : Config m} (hc : ∀ i, T.down (C.point (p i)) w = 0)
    {f : E →L[ℝ] ℂ} (hf : linearPhase T.J f) :
    Ordinary p (evaluate L g f w : Config (n+2) → ℂ) := by
  refine ⟨fun y i ↦ ?_,fun y i b ↦ Z.pin g (hc b) y i f⟩
  obtain ⟨D,hj,hd⟩ := place_one (Z.swap g) (Z.col_complex g) y i
  obtain ⟨P,hp,he⟩ := L.polynomial g w (hf.after hj)
  have hg (t) : evaluate L g f w (update y i t) = P.eval t := by
    rw [evaluate,hd]
    exact he t
  refine ⟨P,hp.trans_eq hq,fun j hji ↦ ?_,hg⟩
  obtain ⟨D',hd'⟩ := place_two (Z.swap g) (Z.col_complex g) y hji
  apply Z.cubic g G hw (f.comp D')
  intro t
  rw [← hg,evaluate,hd',ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]

end Exterior
end Laughlin.Transport.Orbital
