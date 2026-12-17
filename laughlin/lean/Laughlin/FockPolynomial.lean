import Laughlin.FockPull

/-! # Holomorphic evaluation and the degree cap at one electron -/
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

def linearPhase (J : Op E) (f : E →L[ℝ] ℂ) := ∀ w, f (J w) = Complex.I * f w

omit [FiniteDimensional ℝ E] in
theorem linearPhase.after {f : E →L[ℝ] ℂ} {J D : Op E} (h : linearPhase J f)
    (he : J * D = D * J) : linearPhase J (f.comp D) := by
  intro w
  have hg : D (J w) = J (D w) := congrArg (fun H : Op E ↦ H w) he.symm
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hg,h]

omit [FiniteDimensional ℝ E] in
theorem Encoding.polynomial (L : Encoding T q) (g : Columns B a C) (w : E)
    {f : E →L[ℝ] ℂ} (hf : linearPhase T.J f) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ q ∧ ∀ t, f (L.col g t w) = P.eval t := by
  let a (j) := f (L.c (coefficient q g.u g.v j) w)
  refine ⟨∑ j ∈ range (q+1), Polynomial.C (a j) * Polynomial.X ^ j,?_,fun t ↦ ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  rw [col,expansion,map_sum,ContinuousLinearMap.sum_apply,map_sum,Polynomial.eval_finset_sum]
  apply sum_congr rfl
  intro i _
  rw [L.scale,map_add,map_smul,map_smul,hf,Complex.real_smul,Complex.real_smul,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← mul_assoc,← add_mul,Complex.re_add_im,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem Exterior.swap (Z : Exterior L) (g : Columns B a C) (z w : ℂ) :
    L.col g z * L.col g w = -(L.col g w * L.col g z) := by
  have he := Z.nil (ground q (change g.u g.v z) + ground q (change g.u g.v w))
  rw [map_add,add_mul,mul_add,mul_add,Z.nil,Z.nil,zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end Laughlin.Transport.Orbital
