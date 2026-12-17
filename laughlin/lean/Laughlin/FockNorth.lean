import Laughlin.FockSpace

/-! # A common affine column at the chosen spin origin -/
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

def e₀ : Pair := fun b ↦ if b then 0 else 1
def e₁ : Pair := fun b ↦ if b then 1 else 0

omit [IsProbabilityMeasure μ] in
theorem scale_ray (B : Axes μ d R) (a : X) (z : ℂ) :
    change e₀ e₁ z = (normFactor z:ℂ) • ray B a (project B a z) := by
  have hn := Complex.ofReal_ne_zero.mpr (Stereo.positive z).ne'
  funext b
  cases b
  · simp only [change,e₀,e₁,ray,Pi.smul_apply,Bool.false_eq_true,↓reduceIte,mul_zero,
      zero_add,smul_eq_mul,Stereo.first,mul_inv_cancel₀ hn]
  simp only [change,e₀,e₁,ray,Pi.smul_apply,↓reduceIte,mul_one,add_zero,smul_eq_mul,
      (Stereo.coordinates ..).2,mul_div_cancel₀ _ hn]

def north (D : Regular B) (a : X) : Columns B a (chart D a) where
  u := e₀
  v := e₁
  lift z := ⟨(normFactor z:ℂ),by
    rw [Complex.norm_of_nonneg (Stereo.positive z).le,Stereo.power,Chart.metric,
      ← Complex.sq_norm],scale_ray B a z⟩

omit [FiniteDimensional ℝ E] in
theorem Encoding.north_col (L : Encoding T q) (z : ℂ) (w : E) :
    L.col (north D a) z w = normFactor z ^ q • T.down (project B a z) w := by
  change L.c (ground q (change e₀ e₁ z)) w = _
  rw [scale_ray B a z,rescale,L.shifted,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
    zero_smul,add_zero]

end Laughlin.Transport.Orbital
