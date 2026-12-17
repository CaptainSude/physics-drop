import Laughlin.FockSection

/-! # Two coherent modes detect multiplication by i -/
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
theorem nonreal (B : Axes μ d R) (a : X) (k : ℕ) :
    ∃ x y : X, (Label.car B a k (atPoint false false x) (atPoint true false y)).im ≠ 0 := by
  let r := Complex.I ^ ((↑(k+2:ℕ):ℂ)⁻¹)
  let t := conj (r-1)
  have hh : (1 + conj t * 1)^(k+2) = Complex.I := by
    have he : 1 + conj t * 1 = r := by
      rw [show conj t = r-1 from starRingEnd_self_apply _,mul_one,add_sub_cancel]
    rw [he,show r = _ from rfl,← Complex.cpow_nat_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),Complex.cpow_one]
  refine ⟨project B a 1,project B a t,fun h ↦ ?_⟩
  have he := congrArg Complex.im (kernel B a k 1 t)
  rw [Complex.mul_im,h,mul_zero,Complex.ofReal_im,zero_mul,zero_add,hh,Complex.mul_I_im,
    ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.ofReal_re] at he
  exact (pow_pos (inv_pos.mpr (Stereo.positive t)) (k+2)).ne he

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem Grading.balance (D₀ : Grading T V n) (x y : X) (w : E) :
    D₀.Q (plus (T.down x) (T.up y) w) = plus (T.down x) (T.up y) (D₀.Q w) := by
  simp only [plus,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    Fields.up,Fields.down,map_add,D₀.up,D₀.down,map_sub]
  abel

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem Grading.imag (D₀ : Grading T V n) (w : E) : D₀.Q (T.J w) = T.J (D₀.Q w) := by
  obtain ⟨x,y,he⟩ := nonreal B a k
  have h := D₀.balance x y w
  simp only [Fields.up,Fields.down,T.car,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul] at h
  exact (smul_right_injective _ he) (add_left_cancel h)

end Laughlin.Transport.Orbital
