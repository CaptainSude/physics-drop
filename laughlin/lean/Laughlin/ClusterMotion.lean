import Laughlin.GuestInsertion

/-! # Differentiating the insertion integral along a rotating triple -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]
open Transport

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem curve_meas {γ : ℝ → X} (F : Curve B a γ u) (t : ℝ) :
    Measurable (F.q t) := by
  have h₁ : Measurable (F.w t) :=
    (measurable_const.mul (B.h_meas a)).sub (measurable_const.mul (B.meas a))
  have h₂ : Measurable (F.dw t) :=
    (measurable_const.mul (B.h_meas a)).sub (measurable_const.mul (B.meas a))
  exact measurable_const.mul (Complex.continuous_re.measurable.comp (h₂.div h₁))

omit [MeasurableSpace X] in
theorem still (d : X → X → ℝ) (a : X) :
    Variation d (fun _ ↦ a) (fun _ _ ↦ 0) 0 := by
  constructor
  · intro t y
    rw [zero_mul]
    exact hasDerivAt_const ..
  · simp

omit [IsProbabilityMeasure ν] in
theorem moving_column {γ : ℝ → X} (h : moving B γ u) (a : X) (n m : ℕ) :
    Differentiable ℝ (fun t ↦ Z μ d n (poles m 3 a (γ t))) := by
  obtain ⟨b,⟨F⟩⟩ := h
  let A := fun t ↦ poles m 3 a (γ t)
  let p : Fin (m+3) → ℝ → X → ℝ :=
    Fin.append (fun _ : Fin m ↦ fun _ _ ↦ 0) (fun _ : Fin 3 ↦ F.q)
  let r : Fin (m+3) → ℝ := Fin.append (fun _ : Fin m ↦ 0) (fun _ : Fin 3 ↦ 2*u)
  have hv (i) : Variation d (fun t ↦ A t i) (p i) (r i) := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [A,poles,p,r,Fin.append_left]
      exact still d a
    simp only [A,poles,p,r,Fin.append_right]
    exact F.variation
  have hm t (i) : Measurable (p i t) := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [p,Fin.append_left]
      exact measurable_const
    simp only [p,Fin.append_right]
    exact curve_meas F t
  intro t
  exact (Z_flow (a := A) hv B.area n t (hm t)).differentiableAt

end Laughlin.Guest
