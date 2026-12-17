import Laughlin.LabOperator

/-! # The pins and the complex phase of the measurement -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)

attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ

omit [IsProbabilityMeasure ν] in
theorem pin_eq (k : ℕ) (z : ℂ) (w : Space (k+2+1)) :
    (system B o k).pin ((Orbital.chart D o).point z) w = pin (k+2) z w := by
  apply ext_inner_left ℝ
  intro x
  obtain ⟨c,hn,he⟩ := Lab.phase D o k z
  rw [Orbital.Fields.adjoint,real_inner,real_inner,pin,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,he,he,inner_smul_left,inner_smul_right,
    ← mul_assoc,Turn.unit_conj hn,one_mul]

theorem H_eq (N : ℕ) (h : 2 ≤ flux N 2) (g : Gap (flux N 2))
    (p : Config 2) (w : States N) :
    (sample D o N 2 h g).medium.H p w = hamiltonian (flux N 2) p w := by
  let k := spinIndex N 2
  rw [Medium.H,hamiltonian,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  refine congrArg₂ (· + ·) (bulk_eq (B := B) o k w) (sum_congr rfl fun i _ ↦ ?_)
  exact pin_eq D o k (p i) w

theorem overlap (x y : Space n) : Dynamics.overlap x (J _ x) y = inner ℂ x y := by
  rw [Dynamics.overlap,real_inner,real_inner,J_apply,inner_smul_left,Complex.conj_I,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,Complex.re_add_im]

theorem generator (T : ℝ) (w : Space n) :
    -(T • J n w) = (-Complex.I * T) • w := by
  rw [J_apply,← Complex.coe_smul,smul_smul,← neg_smul,neg_mul,mul_comm]

end Laughlin.Occupied.Lab
