import Laughlin.Cutoff

/-!
# Uniform comparison through collisions

The reference state B used here is the *same* state for both inequalities.
For the upper estimate choose it by the finite mean-value argument. For
the lower estimate take its electron gas as the trial distribution in
the relative entropy inequality.
-/
noncomputable section
open MeasureTheory Real Filter
namespace Laughlin.Tracer.Plasma

variable {m N : ℕ} {R ℓ b : ℝ} {Q : DecayBudget R}

def moveCost (m : ℕ) {R : ℝ} (Q : DecayBudget R) :=
  let U := displacement m R
  m * (2*U^2) + 4*m*U*((8*(Q.B*R^2)+1)+16)

def logCost (m : ℕ) (b : ℝ) {R : ℝ} (Q : DecayBudget R) :=
  moveCost m Q + 2 * stepCost m b Q.coeff / R +
    m * (m * (2*displacement m R+1))

theorem logCost_nn (m : ℕ) (hb : 0 < b) (Q : DecayBudget R) : 0 ≤ logCost m b Q := by
  have hR := zero_lt_one.trans_le Q.onset
  have hB := Q.positive
  have hu := displacement_pos m Q.onset
  have hs := stepCost_nn m hb Q.coeff_nn
  unfold logCost moveCost
  dsimp only
  positivity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {ref : Fin m → X}
  (I : Input μ d N m ℓ b Q) (P : Scales d ref b R)
include I P

theorem Input.reference_list (A : Fin m → X) :
    ∃ B, Nearby d (displacement m R * ℓ) A B ∧ Apart d (2*(R*ℓ)) B ∧
      |log (Z μ d N A) - log (Z μ d N B)| ≤ moveCost m Q := by
  let U := displacement m R
  have hu : 0 < U := displacement_pos m Q.onset
  have hl := I.length
  have he : spanFactor (m+m) * (2*(R*ℓ)) = U*ℓ := by unfold U displacement; ring
  obtain ⟨B,hb,ha,_,h⟩ := spread I.geo I.rings N A A (mul_pos (by norm_num) I.scale_pos)
    he.le (displacement_small P I.below)
  refine ⟨B,hb,ha,?_⟩
  have hr := I.scale_pos
  obtain ⟨Y,_⟩ := I.cells (R*ℓ) le_rfl I.below B (ha.weaken (by linarith))
  have hl' : ℓ ≤ 1 := (le_mul_of_one_le_left hl.le Q.onset).trans
    (I.below.trans (P.half.trans (by norm_num)))
  have hh := Y.potential_change I.geo hb hu.le hl hl' I.magnetic
  rw [mul_div_cancel_right₀ _ hl.ne'] at hh
  rw [show 2*N*(U*ℓ)^2 = 2*U^2 by
    calc
      _ = 2*U^2*(N*ℓ^2) := by ring
      _ = _ := by rw [I.magnetic,mul_one]] at h
  have h₁ : (0:ℝ) ≤ m*(2*U^2) := by positivity
  have hB := Q.positive
  have h₂ : (0:ℝ) ≤ 4*m*U*((8*(Q.B*R^2)+1)+16) := by positivity
  unfold moveCost
  change |log (Z μ d N A) - log (Z μ d N B)| ≤
    m*(2*U^2) + 4*m*U*((8*(Q.B*R^2)+1)+16)
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [h₁,h₂,h,hh]

theorem Input.log_comparison (A : Fin m → X) :
    |log (anchoredZ μ d N ref A) - log (weight (soften (matrix d A) ℓ))| ≤
      logCost m b Q := by
  obtain ⟨B,hb,ha,h⟩ := I.reference_list P A
  have h₁ : |log (anchoredZ μ d N ref A) - log (anchoredZ μ d N ref B)| ≤ moveCost m Q := by
    have hp := (div_pos (weight_pos (matrix d ref)) (Z_pos I.geo N ref)).ne'
    rw [anchoredZ,anchoredZ,log_mul hp (Z_pos I.geo _ _).ne',
      log_mul hp (Z_pos I.geo _ _).ne',add_sub_add_left_eq_sub]
    exact h
  have h₂ := I.magnetic_distance P ha le_rfl I.below
  have hh := le_mul_of_one_le_left I.length.le Q.onset
  have h₃ := cut_error I.geo hb (ha.weaken (hh.trans (by linarith [I.scale_pos])))
    I.length (displacement_pos m Q.onset).le
  rw [abs_sub_comm] at h₃
  unfold discrepancy at h₂
  unfold logCost
  exact (abs_sub_le _ (log (weight (matrix d B))) _).trans
    (add_le_add ((abs_sub_le _ (log (anchoredZ μ d N ref B)) _).trans (add_le_add h₁ h₂)) h₃)

theorem Input.comparison (A : Fin m → X) :
    anchoredZ μ d N ref A ≤ exp (logCost m b Q) * weight (soften (matrix d A) ℓ) ∧
    weight (soften (matrix d A) ℓ) ≤ exp (logCost m b Q) * anchoredZ μ d N ref A := by
  have h := abs_sub_le_iff.mp (I.log_comparison P A)
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hh : log x - log y ≤ logCost m b Q) : x ≤ exp (logCost m b Q) * y := by
    rw [← div_le_iff₀ hy,← log_le_iff_le_exp (div_pos hx hy),log_div hx.ne' hy.ne']
    exact hh
  exact ⟨he _ _ (anchoredZ_pos I.geo _ _ _) (weight_pos _) h.1,
    he _ _ (weight_pos _) (anchoredZ_pos I.geo _ _ _) h.2⟩

end Laughlin.Tracer.Plasma

