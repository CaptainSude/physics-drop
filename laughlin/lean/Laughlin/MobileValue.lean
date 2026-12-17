import Laughlin.MobileCarrier

/-! # Normalizing every vector in the electronic fiber -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

theorem chain (x : Fin n → X) (v : Space (k+2+1)) :
    sampleAt (k+2) (rays B o x) v =
      vacuum _ (contract (system B o k).down x v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [sample_succ,peel,ContinuousLinearMap.mul_apply,down_apply]
    exact ih (Fin.tail x) _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem value_norm (v : Fiber (k+2) n) :
    ‖v‖^2 = ∫ x, ‖value B o (k+2) n v x‖^2 ∂Tracer.configMeasure μ n := by
  have hn := (mem_sector _ n).mp (number v)
  have he (x : Fin n → X) :
      ‖value B o (k+2) n v x‖^2 =
        units (k+2) n * ‖contract (system B o k).down x v.val‖^2 := by
    rw [value_apply,norm_mul,mul_pow,chain,
      vacuum_norm _ ((grading B o k n).last x hn),coefficient,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq_sqrt (units_pos _ _).le]
  simp_rw [he]
  rw [integral_const_mul]
  exact ((vac B o k n).resolution (Cut.oriented B o k) hn).symm

theorem faithful (n : ℕ) : Function.Injective (value B o (k+2) n) := by
  intro x y he
  have h := value_norm B o (x-y)
  rw [map_sub,he,sub_self] at h
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa using h

end Laughlin.Occupied.Mobile
