import Laughlin.FockNorth

/-! # The reproducing polynomial from the canonical relations -/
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

omit [IsProbabilityMeasure μ] in
theorem kernel (B : Axes μ d R) (a : X) (k : ℕ) (z t : ℂ) :
    (↑(normFactor z ^ (k+2)):ℂ) *
      Label.car B a k (atPoint false false (project B a z)) (atPoint true false (project B a t)) =
        ((normFactor t:ℂ)⁻¹)^(k+2) * (1 + conj t * z)^(k+2) := by
  simp only [Label.car,Label.overlap,atPoint,mode,Bool.false_eq_true,↓reduceIte,
    map_one,one_mul,ground_read,map_pow,Complex.ofReal_pow,← mul_pow]
  congr 1
  have hz := Complex.ofReal_ne_zero.mpr (Stereo.positive z).ne'
  have ht := Complex.ofReal_ne_zero.mpr (Stereo.positive t).ne'
  simp only [inner,ray,Bool.false_eq_true,↓reduceIte,Stereo.first,
    (Stereo.coordinates ..).2,map_div₀,map_mul,map_add,map_inv₀,
    Complex.conj_ofReal,starRingEnd_self_apply]
  field_simp

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem Fields.evaluate_car (T : Fields E B a k) (x y : X) {f : E →L[ℝ] ℂ}
    (hf : linearPhase T.J f) (w : E) :
    f (T.down x (T.up y w)) + f (T.up y (T.down x w)) =
      Label.car B a k (atPoint false false x) (atPoint true false y) * f w := by
  rw [← map_add]
  change f (plus (T.down x) (T.up y) w) = _
  rw [down,up,T.car,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul,map_smul,hf,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

end Laughlin.Transport.Orbital
