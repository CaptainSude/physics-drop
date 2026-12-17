import Laughlin.ExactSlope

/-! # At a finite point the horizontal derivative detects the first excited orbital -/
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
theorem transverse (B : Axes μ d R) (a : X) (z : ℂ) :
    ∃ p t : ℂ, t ≠ 0 ∧ e₁ = p • ray B a (project B a z) +
      t • mate (ray B a (project B a z)) := by
  obtain ⟨p,t,ht⟩ := decompose B a (project B a z) e₁
  refine ⟨p,t,?_,ht⟩
  rintro rfl
  rw [zero_smul,add_zero] at ht
  have he := congrFun ht false
  simp only [e₁,Bool.false_eq_true,↓reduceIte,Pi.smul_apply,smul_eq_mul,ray,
    Stereo.first] at he
  have hp := (mul_eq_zero.mp he.symm).resolve_right
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Stereo.positive z).ne'))
  rw [hp,zero_smul] at ht
  simpa [e₁] using congrFun ht true

namespace Encoding
variable (L : Encoding T q) (G : FreeFlow T α)
include G

omit [IsProbabilityMeasure μ] in
theorem scale_zero {s : ℂ} (hs : s ≠ 0) (b : Block q) (w : E) :
    L.c (s • b) w = 0 ↔ L.c b w = 0 := by
  have hh := scalar_norm G.U s (L.c b w)
  rw [scalar_apply,G.hu,← L.scale] at hh
  rw [← norm_eq_zero,hh,mul_eq_zero,or_iff_right (norm_ne_zero_iff.mpr hs),norm_eq_zero]

theorem first_zero (z : ℂ) {w : E} (h : T.down (project B a z) w = 0)
    (hs : L.slope (north D a) z w = 0) : T.lower (project B a z) w = 0 := by
  have hq : 0 < q := by have := L.degree; omega
  obtain ⟨p,t,ht,hv⟩ := transverse B a z
  let x := project B a z
  have he : (∑ i : Fin q, word (slot (ray B a x) i)) =
      (↑(√q):ℂ) • excited q (ray B a x) := by
    funext σ
    rw [Pi.smul_apply,smul_eq_mul,excited,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
    rw [sum_apply]
  change L.c (coefficient q (change e₀ e₁ z) e₁ 1) w = 0 at hs
  rw [scale_ray B a z,hv,tangent_decomp,L.scale_zero G
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Stereo.positive z).ne')),map_add,
    ContinuousLinearMap.add_apply,L.shifted,h,map_zero,smul_zero,smul_zero,zero_add,
    zero_add,singleton,he,smul_smul,L.scale_zero G
    (mul_ne_zero ht (Complex.ofReal_ne_zero.mpr (by positivity))),L.lower] at hs
  exact hs

end Encoding
end Laughlin.Transport.Orbital
