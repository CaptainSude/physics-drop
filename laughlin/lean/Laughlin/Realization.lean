import Laughlin.WeightedRellich
import Mathlib.MeasureTheory.Function.L2Space

/-! # Square-root transport into the fixed space L²(dν) -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W w : Y → ℝ} {F : ℕ → Y → ℝ}
  {c D K A : ℝ} {u v : Y → ℂ}

def liftFn (w : Y → ℝ) (u : Y → ℂ) (x : Y) := (√(w x) : ℂ) * u x

def vector (ν : Measure Y) (w : Y → ℝ) (u : Y → ℂ) : Lp ℂ 2 ν := by
  classical
  exact if h : MemLp (liftFn w u) 2 ν then h.toLp _ else 0

theorem l2_sq (a : Lp ℂ 2 ν) : ‖a‖^2 = ∫ x, ‖a x‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem l2_distance (a b : Lp ℂ 2 ν) :
    ‖a-b‖^2 = ∫ x, ‖a x-b x‖^2 ∂ν := by
  rw [l2_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  simp only [hx,Pi.sub_apply]

omit [MeasurableSpace Y] in
theorem lift_sq (hw : ∀ x, 0 < w x) (u : Y → ℂ) (x) :
    ‖liftFn w u x‖^2 = w x * ‖u x‖^2 := by
  rw [liftFn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt (hw _).le]

theorem lift_meas (hw : Measurable w) (hu : Measurable u) : Measurable (liftFn w u) :=
  (Complex.measurable_ofReal.comp hw.sqrt).mul hu

variable (H : Window ν ρ p W c D K w)
include H in
theorem as_function (hu : S.Domain w u) : ∀ᵐ x ∂ν, vector ν w u x = liftFn w u x := by
  classical
  have h : MemLp (liftFn w u) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm
      (lift_meas H.meas (S.meas hu.regular)).aestronglyMeasurable]
    simp_rw [lift_sq H.positive]
    exact hu.state
  rw [vector,dif_pos h]
  exact h.coeFn_toLp

include H in
theorem vector_sq (hu : S.Domain w u) : ‖vector ν w u‖^2 = Sobolev.mass (ν := ν) w u := by
  rw [l2_sq]
  apply integral_congr_ae
  filter_upwards [as_function H hu] with x hx
  rw [hx,lift_sq H.positive]

include H in
theorem vector_diff (hu : S.Domain w u) (hv : S.Domain w v) :
    ‖vector ν w u - vector ν w v‖^2 = ∫ x, w x * ‖u x - v x‖^2 ∂ν := by
  rw [l2_distance]
  apply integral_congr_ae
  filter_upwards [as_function H hu,as_function H hv] with x hx hy
  rw [hx,hy,liftFn,liftFn,← mul_sub]
  exact lift_sq H.positive (fun y ↦ u y-v y) x

variable (G : Chain ν ρ p W c D K F)
include G in
theorem fixed_vector (hv : S.Domain W v) :
    Tendsto (fun j ↦ vector ν (F j) v) atTop (𝓝 (vector ν W v)) := by
  let f := fun j x ↦ ‖liftFn (F j) v x - liftFn W v x‖^2
  have hm (j) : AEStronglyMeasurable (f j) ν :=
    (((lift_meas (G.terms j).meas (S.meas hv.regular)).sub
      (lift_meas G.reference.meas (S.meas hv.regular))).norm.pow_const 2).aestronglyMeasurable
  have hi := hv.state.const_mul (2*(D+1))
  have h (j) : ∀ᵐ x ∂ν, ‖f j x‖ ≤ 2*(D+1) * (W x * ‖v x‖^2) := by
    filter_upwards [(G.terms j).high] with x hx
    unfold f; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (diff_estimate _ _).trans
    rw [lift_sq (G.terms j).positive,lift_sq G.reference.positive]
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖v x‖)]
  have ht : ∀ᵐ x ∂ν, Tendsto (fun j ↦ f j x) atTop (𝓝 0) := by
    filter_upwards [G.conv] with x hx
    have hx' : Tendsto (fun j ↦ liftFn (F j) v x) atTop (𝓝 (liftFn W v x)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hx.sqrt).mul_const (v x)
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((hx'.sub_const (liftFn W v x)).norm.pow 2)
  have hl := tendsto_integral_of_dominated_convergence _ hm hi h (f := fun _ ↦ 0) ht
  rw [integral_zero] at hl
  have he (j) : ‖vector ν (F j) v - vector ν W v‖^2 = ∫ x, f j x ∂ν := by
    rw [l2_distance]
    apply integral_congr_ae
    filter_upwards [as_function (G.terms j) ((G.terms j).transportDomain hv),
      as_function G.reference hv] with x hx hy
    rw [hx,hy]
  simp_rw [← he] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using hl.sqrt

include G in
theorem strong_vector [IsFiniteMeasure ν] (P : S.Green ρ p)
    {a : ℕ → Y → ℂ} (hu : ∀ k, S.Domain (F k) (a k)) (hv : S.Domain W v)
    (hA : ∀ k, S.total (F k) (a k) ≤ A)
    (hl : Tendsto (fun k ↦ ∫ x, ‖a k x-v x‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ vector ν (F k) (a k)) atTop (𝓝 (vector ν W v)) := by
  have ht := strong P G hu hv hA hl
  have hd (j) := vector_diff (G.terms j) (hu j) ((G.terms j).transportDomain hv)
  simp_rw [← hd] at ht
  have h : Tendsto (fun j ↦ vector ν (F j) (a j) - vector ν (F j) v) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero,sqrt_sq (norm_nonneg _),sqrt_zero] using ht.sqrt
  simpa only [sub_add_cancel,zero_add] using h.add (fixed_vector G hv)

end Laughlin.Weighted
