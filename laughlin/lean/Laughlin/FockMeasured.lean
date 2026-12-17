import Laughlin.FockMetric

/-! # Born density in an affine chart from vacuum evaluation -/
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
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}

def weight (L : Encoding T q) (g : Columns B a C) (f : E →L[ℝ] ℂ) (w : E) (y : Config r) :=
  Complex.normSq (evaluate L g f w y) / metricProd y q

theorem chart_ae [IsProbabilityMeasure μ] (C : Affine μ d) (r : ℕ) :
    ∀ᵐ x ∂configMeasure μ r, C.point ∘ C.coord ∘ x = x := by
  have he : ∀ᵐ x ∂configMeasure μ r, ∀ i, C.point (C.coord (x i)) = x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin r ↦ μ) i).quasiMeasurePreserving.ae C.ae
  filter_upwards [he] with y hy
  exact funext hy

namespace Vacuum
variable (W : Vacuum D₀ q) (Z : Exterior L) (g : Columns B a C)
include Z

omit [FiniteDimensional ℝ E] in
theorem position {w : E} (hw : D₀.Q w = (r:ℝ) • w) (y : Config r) :
    weight L g W.f w y = ‖contract T.down (C.point ∘ y) w‖^2 := by
  rw [weight,← Complex.sq_norm,Z.metric g W.phase,W.norm _ (D₀.last _ hw),
    mul_div_cancel_left₀ _ (metricProd_pos _ _).ne']

variable [IsProbabilityMeasure μ] (G : FreeFlow T α)
include G

theorem norm_sq {w : E} (hw : D₀.Q w = (r:ℝ) • w) :
    units q r * (∫ y, weight L g W.f w (C.coord ∘ y) ∂configMeasure μ r) = ‖w‖^2 := by
  refine Eq.trans ?_ (W.resolution G hw)
  congr 1
  apply integral_congr_ae
  filter_upwards [chart_ae C r] with y hy
  rw [W.position Z g hw,hy]

theorem one {w : E} (hw : D₀.Q w = (↑(r+1:ℕ):ℝ) • w) (z : ℂ) :
    units q r * (∫ y, weight L g W.f w (Fin.cons z (C.coord ∘ y)) ∂configMeasure μ r) =
      ‖T.down (C.point z) w‖^2 := by
  refine Eq.trans ?_ (W.resolution G (D₀.fewer hw (C.point z)))
  congr 1
  apply integral_congr_ae
  filter_upwards [chart_ae C r] with y hy
  rw [W.position Z g hw,comp_cons,hy,front,ContinuousLinearMap.mul_apply]

theorem two {w : E} (hw : D₀.Q w = (↑(r+2:ℕ):ℝ) • w) (z t : ℂ) :
    units q r * (∫ y, weight L g W.f w (Fin.cons z (Fin.cons t (C.coord ∘ y))) ∂configMeasure μ r) =
      ‖T.down (C.point t) (T.down (C.point z) w)‖^2 := by
  refine Eq.trans ?_ (W.resolution G (D₀.fewer (D₀.fewer hw (C.point z)) (C.point t)))
  congr 1
  apply integral_congr_ae
  filter_upwards [chart_ae C r] with y hy
  rw [W.position Z g hw,comp_cons,comp_cons,hy,front,front,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]

end Vacuum
end Laughlin.Transport.Orbital
