import Laughlin.BulkReference

/-! # Tests on one or two independent configurations -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

/-- L x y means that the configurations agree on the observation region. -/
def Reads (L : Ω → Ω → Prop) (f : Ω → ℝ) := ∀ x y, L x y → f x = f y

def twice (L : Ω → Ω → Prop) (x y : Ω × Ω) := L x.1 y.1 ∧ L x.2 y.2

structure Test (L : Ω → Ω → Prop) (a : ℝ) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  nn : 0 ≤ a
  bound : ∀ x, |f x| ≤ a
  localize : Reads L f

theorem expectation (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ∀ x, |f x| ≤ a) :
    |∫ x, f x ∂μ| ≤ a := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := f) (C := a) (Eventually.of_forall fun x ↦ by simpa using h x)

namespace Test
theorem mul (h : Test L a f) (l : Test L b g) : Test L (a*b) (fun x ↦ f x*g x) :=
  ⟨h.meas.mul l.meas,mul_nonneg h.nn l.nn,fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (h.bound x) (l.bound x) (abs_nonneg _) h.nn,
    fun x y hxy ↦ by rw [h.localize x y hxy,l.localize x y hxy]⟩

theorem scale (h : Test L a f) (c : ℝ) : Test L (|c| *a) (fun x ↦ c*f x) :=
  ⟨measurable_const.mul h.meas,mul_nonneg (abs_nonneg _) h.nn,fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _),
    fun x y hxy ↦ by rw [h.localize x y hxy]⟩

theorem integrable (h : Test L a f) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound h.meas.aestronglyMeasurable a
    (Eventually.of_forall fun x ↦ by simpa using h.bound x)

theorem slice (h : Test (twice L) a F) (hr : ∀ x, L x x) (x) :
    Test L a (fun y ↦ F (x,y)) :=
  ⟨h.meas.comp (measurable_const.prodMk measurable_id),h.nn,fun y ↦ h.bound (x,y),
    fun y z hy ↦ h.localize (x,y) (x,z) ⟨hr x,hy⟩⟩

theorem mean (h : Test (twice L) a F) (hr : ∀ x, L x x)
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Test L a (fun x ↦ ∫ y, F (x,y) ∂ν) := by
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,h.nn,
    fun x ↦ expectation ν (h.slice hr x).bound,fun x y hx ↦ ?_⟩
  exact integral_congr_ae (Eventually.of_forall fun z ↦ h.localize (x,z) (y,z) ⟨hx,hr z⟩)

end Test
end Laughlin.Swap

