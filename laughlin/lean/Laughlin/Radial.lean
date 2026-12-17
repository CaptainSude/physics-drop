import Laughlin.Weights

/-!
# One-point estimates from area growth

The only volume input needed for the upper bounds is quadratic growth of
balls. We work with shells whose radii are in geometric progression. The
same estimates therefore apply on a sphere and on a bounded planar disc.
-/

noncomputable section
open MeasureTheory Function Real Set
open scoped ENNReal
namespace Laughlin.Tracer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A covering argument that also proves integrability, so that an undefined
Bochner integral (which Lean assigns zero) cannot give a false upper bound. -/
theorem geometric_cover {f : X → ℝ} {U : ℕ → Set X} {b : ℕ → ℝ} {C q : ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hm : ∀ j, MeasurableSet (U j)) (hb : ∀ j, 0 ≤ b j)
    (cover : ∀ x, ∃ j, x ∈ U j ∧ f x ≤ b j) (hq : q < 0)
    (cost : ∀ j : ℕ, b j * μ.real (U j) ≤ C * exp (j * q)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C * ∑' j : ℕ, exp (j*q) := by
  have hnn : ∀ j : ℕ, 0 ≤ C * exp (j*q) := fun j ↦
    (mul_nonneg (hb j) measureReal_nonneg).trans (cost j)
  have hs := (Real.summable_exp_nat_mul_iff.mpr hq).mul_left C
  let g : ℕ → X → ℝ≥0∞ := fun j ↦ (U j).indicator (fun _ ↦ ENNReal.ofReal (b j))
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (∑' j : ℕ, C * exp (j*q)) := by
    calc
      _ ≤ ∫⁻ x, ∑' j, g j x ∂μ := by
        apply lintegral_mono
        intro x
        obtain ⟨j, hj, h⟩ := cover x
        refine le_trans ?_ (ENNReal.le_tsum (f := fun i ↦ g i x) j)
        simp only [g, indicator_of_mem hj]
        exact ENNReal.ofReal_le_ofReal h
      _ = ∑' j, ∫⁻ x, g j x ∂μ :=
        lintegral_tsum fun j ↦ (measurable_const.indicator (hm j)).aemeasurable
      _ ≤ _ := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        have hc := ENNReal.ofReal_le_ofReal (cost j)
        rw [ENNReal.ofReal_mul (hb j), ofReal_measureReal] at hc
        rw [show g j = _ from rfl, lintegral_indicator_const (hm j)]
        exact hc
  have hp : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall hn
  have hi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_le_ofReal_iff
    (tsum_nonneg hnn), tsum_mul_left] at hle
  exact ⟨hi, hle⟩

/-- Bare geometric hypotheses on distance to one center. -/
structure AreaGrowth (μ : Measure X) (d : X → ℝ) (C : ℝ) : Prop where
  meas : Measurable d
  nn : ∀ x, 0 ≤ d x
  total : μ.real univ ≤ C
  ball : ∀ r, 0 < r → μ.real {x | d x ≤ r} ≤ C*r^2

variable {a C : ℝ} {d : X → ℝ}

def innerCost (C a : ℝ) := C * exp a * ∑' j : ℕ, exp (j*(a-2))

/-- Integrable at a point precisely on the side a < 2 needed here. -/
theorem AreaGrowth.inner (hd : AreaGrowth μ d C) (ha : 0 ≤ a) (ha' : a < 2) :
    Integrable (fun x ↦ singular a (d x)) μ ∧
      (∫ x, singular a (d x) ∂μ) ≤ innerCost C a := by
  let U := fun j : ℕ ↦ if j = 0 then (univ : Set X) else {x | d x ≤ exp (-(j:ℝ))}
  let b := fun j : ℕ ↦ exp (a * (j+1))
  have hm : ∀ j, MeasurableSet (U j) := by
    intro j; unfold U; split
    · exact MeasurableSet.univ
    · exact measurableSet_le hd.meas measurable_const
  apply geometric_cover (U := U) (b := b) (measurable_singular hd.meas a)
    (fun _ ↦ (singular_pos _ _).le) hm (fun _ ↦ (exp_pos _).le) _ (by linarith : a-2 < 0)
  · intro j
    have hμ : μ.real (U j) ≤ C*(exp (-(j:ℝ)))^2 := by
      unfold U; split
      · next hj => simpa [hj] using hd.total
      · exact hd.ball _ (exp_pos _)
    calc
      _ ≤ b j * (C * exp (-(j:ℝ))^2) := mul_le_mul_of_nonneg_left hμ (exp_pos _).le
      _ = _ := by
        unfold b
        rw [mul_left_comm, sq, ← exp_add, ← exp_add, mul_assoc C, ← exp_add]
        ring_nf
  · intro x
    by_cases h : 0 < d x ∧ d x ≤ 1
    · let j := ⌊-log (d x)⌋₊
      have hj : (j:ℝ) ≤ -log (d x) := Nat.floor_le (neg_nonneg.mpr (log_nonpos h.1.le h.2))
      have hj' : -log (d x) < (j:ℝ)+1 := Nat.lt_floor_add_one _
      refine ⟨j, ?_, ?_⟩
      · unfold U; split
        · exact mem_univ _
        · exact (Real.log_le_iff_le_exp h.1).mp (by linarith)
      · apply exp_le_exp.mpr
        nlinarith only [ha, hj']
    · have hl : 0 ≤ log (d x) := by
        rcases (hd.nn x).eq_or_lt with he | he
        · rw [← he, log_zero]
        · exact log_nonneg (le_of_not_ge fun h' ↦ h ⟨he, h'⟩)
      refine ⟨0, by simp [U], exp_le_exp.mpr ?_⟩
      push_cast; nlinarith

def outerCost (C a : ℝ) := C * exp 2 * ∑' j : ℕ, exp (j*(2-a))

/-- The regularized one-point bound above the critical exponent. -/
theorem AreaGrowth.outer (hd : AreaGrowth μ d C) (ha : 2 < a) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x ↦ singular a (max (d x) u)) μ ∧
      (∫ x, singular a (max (d x) u) ∂μ) ≤ outerCost C a * singular (a-2) u := by
  let U := fun j : ℕ ↦ {x | d x ≤ exp (log u + j + 1)}
  let b := fun j : ℕ ↦ exp (-a * (log u + j))
  unfold outerCost
  rw [mul_right_comm]
  apply geometric_cover (U := U) (b := b)
    (measurable_singular (hd.meas.max measurable_const) a)
    (fun _ ↦ (singular_pos _ _).le)
    (fun _ ↦ measurableSet_le hd.meas measurable_const) (fun _ ↦ (exp_pos _).le)
    _ (by linarith : 2-a < 0)
  · intro j
    calc
      _ ≤ b j * (C * exp (log u + j + 1)^2) :=
        mul_le_mul_of_nonneg_left (hd.ball _ (exp_pos _)) (exp_pos _).le
      _ = _ := by
        unfold b singular
        rw [mul_left_comm, sq, ← exp_add, ← exp_add, mul_assoc C, mul_assoc C, ← exp_add, ← exp_add]
        ring_nf
  · intro x
    let w := max (d x) u
    have hw : 0 < w := hu.trans_le (le_max_right _ _)
    let j := ⌊log w - log u⌋₊
    have hj : (j:ℝ) ≤ log w - log u :=
      Nat.floor_le (sub_nonneg.mpr (log_le_log hu (le_max_right _ _)))
    have hj' : log w - log u < (j:ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨j, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) ((Real.log_le_iff_le_exp hw).mp (by linarith))
    · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (by linarith : log u + j ≤ log w) (by linarith))

end Laughlin.Tracer
