import Laughlin.AffineIndependence
import Laughlin.TracerGauge

/-! # Collinearity at almost every configuration -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

theorem lift_zero (hm : m ≤ q) {p : Config m} (hp : Sphere.project B o ∘ p = A)
     (hd : Different d A)
    {v : Fiber q n} (hv : cost B o q A v = 0) : v.val ∈ Cut.zero (rays B o A) q := by
  subst A
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hne
    have h := hd i j hne
    rw [Function.comp_apply,Function.comp_apply,hij,B.area.self] at h
    exact lt_irrefl _ h
  change v.val ∈ Cut.zero (projective B o p) q
  rw [← site_zero B o]
  have he := (add_eq_zero_iff_of_nonneg
    (show 0 ≤ H q v.val from sum_nonneg fun _ _ ↦ sq_nonneg _)
    (show 0 ≤ pin (projective B o p) q v.val from sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hv
  refine ⟨(zero_energy _).mp he.1,(intersection hm (affine_basis B o hm p)
    (affine_independent hm hi) _).mpr ?_⟩
  intro i
  have hh : ‖lower (points (projective B o p) q i) v.val‖^2 ≤ 0 :=
    (single_le_sum (s := univ) (f := fun j ↦ ‖lower (points (projective B o p) q j) v.val‖^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans_eq he.2
  have hz : lower (points (projective B o p) q i) v.val = 0 := by
    simpa using (le_antisymm hh (sq_nonneg _))
  rw [lower_chart B o,hz,smul_zero]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B}
  (D : Regular B)

omit [IsProbabilityMeasure ν] in
include B in
theorem distinct (m) : ∀ᵐ A ∂Tracer.configMeasure μ m, Different d A := by
  cases m with
  | zero => exact .of_forall fun _ i ↦ Fin.elim0 i
  | succ m =>
    filter_upwards [B.area.toGeometry.ae_regular m] with A ha
    exact fun i j hij ↦ by simpa [Tracer.matrix,hij] using ha i j hij

include D in
theorem every (hn : 2 ≤ flux n m) (A : Fin m → X) :
    SphereLine n (flux n m) (rays B o A) :=
  global_line hn (line_at o D hn) (spin B o A)

include D in
theorem analytic_state (hn : 2 ≤ flux n m) : LowestSection o D n m (Ω B o n m) := by
  refine ⟨wave,wave_lowest,?_⟩
  filter_upwards [recovery D o m] with A hA
  exact chart_rule B o hA _ (exact B o (every o D hn A))

end Laughlin.Occupied.Mobile
