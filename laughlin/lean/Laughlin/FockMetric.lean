import Laughlin.FockResolution

/-! # The metric factor of each evaluation column -/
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

omit [FiniteDimensional ℝ E] in
theorem Encoding.test (L : Encoding T q) (g : Columns B a C) {f : E →L[ℝ] ℂ}
    (hf : linearPhase T.J f) (w : E) (z : ℂ) :
    ‖f (L.col g z w)‖^2 = metric z ^ q * ‖f (T.down (C.point z) w)‖^2 := by
  obtain ⟨s,hs,he⟩ := g.lift z
  rw [col,he,rescale,L.shifted,map_add,map_smul,map_smul,hf,Complex.real_smul,
    Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im,norm_mul,mul_pow,norm_pow,
    ← pow_mul,mul_comm q,pow_mul,hs]

omit [FiniteDimensional ℝ E] in
theorem Exterior.metric (Z : Exterior L) (g : Columns B a C) {f : E →L[ℝ] ℂ}
    (hf : linearPhase T.J f) (w : E) (y : Config r) :
    ‖evaluate L g f w y‖^2 =
      metricProd y q * ‖f (contract T.down (C.point ∘ y) w)‖^2 := by
  induction r generalizing w with
  | zero => simp [evaluate,contract,metricProd]
  | succ r ih =>
    let A := contract (L.col g) (Fin.tail y)
    have he := L.test g (hf.after (D := A) (complex_product (Z.col_complex g) _)) w (y 0)
    have hm : metricProd y q = Chart.metric (y 0)^q * metricProd (Fin.tail y) q :=
      Fin.prod_univ_succ _
    rw [evaluate,peel,ContinuousLinearMap.mul_apply,hm,peel T.down,ContinuousLinearMap.mul_apply]
    simp only [ContinuousLinearMap.comp_apply] at he
    rw [he,mul_assoc]
    exact congrArg (fun t : ℝ ↦ Chart.metric (y 0)^q * t)
      (ih (T.down (C.point (y 0)) w) (Fin.tail y))

end Laughlin.Transport.Orbital
