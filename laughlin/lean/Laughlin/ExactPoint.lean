import Laughlin.AssemblyLimit

/-! # A point zero of the polynomial really annihilates the state -/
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
variable [IsProbabilityMeasure μ] (D : Regular B)
namespace Vacuum
variable (W : Vacuum D₀ q) (G : FreeFlow T α) (Z : Exterior L)
open Function

include W G Z in
theorem inject (g : Columns B a C) {v : E} (hv : D₀.Q v = (r:ℝ) • v)
    (he : ∀ y : Config r, evaluate L g W.f v y = 0) : v = 0 := by
  have h := W.norm_sq Z g G hv
  simp [weight,he] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

include W G Z
theorem annihilate {w : E} (hw : D₀.Q w = (↑(r+1:ℕ):ℝ) • w)
    (z : ℂ) (h : ∀ y : Config r, evaluate L (north D a) W.f w (Fin.cons z y) = 0) :
    T.down (project B a z) w = 0 := by
  have he : L.col (north D a) z w = 0 := by
    apply W.inject G Z (north D a) (L.fewer D hw z)
    intro y
    have hh := h y
    rw [evaluate,front,ContinuousLinearMap.mul_apply] at hh
    exact hh
  rw [L.north_col D] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_pos (Stereo.positive z) _).ne'

end Vacuum
end Laughlin.Transport.Orbital
