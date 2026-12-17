import Laughlin.ExactTangent

/-! # The prescribed wave is annihilated by the interaction and all pin terms -/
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
variable {p : Config m} {w : E}
  (hw : D₀.Q w = (↑(r+2:ℕ):ℝ) • w)
  (h : ∀ y : Config (r+2), evaluate L (north D a) W.f w y = wave p y)
include W G Z hw h

theorem pin (i : Fin m) : T.down (project B a (p i)) w = 0 := by
  apply W.annihilate D G Z hw
  intro y
  rw [h]
  have hx := (ordinary_wave p).2 (Fin.cons 0 y) 0 i
  rwa [Fin.update_cons_zero] at hx

theorem pair (z : ℂ) : T.pair (project B a z) w = 0 := by
  have hd := W.slope_zero D G Z hw h z
  rw [L.north_col D,map_smul] at hd
  have hx : T.down (project B a z) (T.down (project B a z) w) = 0 :=
    (neg_eq_self ℝ E).mp (T.reverse _ _ _).symm
  have hl := L.first_zero D G z hx ((smul_eq_zero.mp hd).resolve_left
    (pow_pos (Stereo.positive z) _).ne')
  simp only [Fields.pair,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hl,map_zero]

theorem interaction : T.interaction w = 0 := by
  let φ := ContinuousLinearMap.apply ℝ E w
  have he : ∀ᵐ x ∂μ, φ (T.pair x) = 0 := by
    filter_upwards [(chart D a).ae] with x hx
    conv_lhs => rw [← hx]
    exact W.pair D G Z hw h _
  have hi := φ.integral_comp_comm (T.pair_int G.U G.hu)
  rw [integral_eq_zero_of_ae he] at hi
  rw [Fields.interaction,ContinuousLinearMap.smul_apply]
  exact (congrArg (fun x : E ↦ multiplicity k • x) hi.symm).trans (smul_zero _)

end Vacuum
end Laughlin.Transport.Orbital
