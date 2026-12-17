import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Finite, quantitative error estimates

B dominates the fixed constants, number of pins, and area and circumference of
the local caps. It never has to dominate the area of the sphere. An error at
level k has absolute value at most B^k δ. All losses are displayed explicitly.
-/

noncomputable section
open MeasureTheory Set
namespace Laughlin

structure Scale where
  B : ℝ
  δ : ℝ
  large : 8 ≤ B
  nonneg : 0 ≤ δ

namespace Scale
variable (s : Scale)

def e (k : ℕ) := s.B ^ k * s.δ

theorem one : 1 ≤ s.B := by linarith [s.large]
theorem pos : 0 < s.B := by linarith [s.large]

@[simp] theorem base : s.e 0 = s.δ := by simp [e]

theorem succ (k : ℕ) : s.e (k+1) = s.B * s.e k := by
  unfold e; rw [pow_succ]; ring

theorem nn (k : ℕ) : 0 ≤ s.e k :=
  mul_nonneg (pow_nonneg s.pos.le _) s.nonneg

theorem mono {j k : ℕ} (h : j ≤ k) : s.e j ≤ s.e k :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.one h) s.nonneg

theorem twice (k : ℕ) : s.e k + s.e k ≤ s.e (k+1) := by
  rw [succ]
  nlinarith only [s.large, s.nn k]

def Err (k : ℕ) (x : ℝ) : Prop := |x| ≤ s.e k

variable {s} {i j k : ℕ} {x y : ℝ}

theorem Err.bound (hx : s.Err i x) : |x| ≤ s.e i := hx

theorem Err.weaken (hx : s.Err i x) (h : i ≤ k) : s.Err k x := hx.bound.trans (s.mono h)

theorem Err.neg (hx : s.Err i x) : s.Err i (-x) := by
  unfold Err; rw [abs_neg]; exact hx

theorem Err.sub (hx : s.Err i x) (hy : s.Err i y) : s.Err (i+1) (x-y) :=
  (abs_sub _ _).trans ((add_le_add hx.bound hy.bound).trans (s.twice _))

theorem Err.add (hx : s.Err i x) (hy : s.Err i y) : s.Err (i+1) (x+y) :=
  (abs_add_le _ _).trans ((add_le_add hx.bound hy.bound).trans (s.twice _))

theorem Err.smul (hx : s.Err i x) (hy : |y| ≤ s.B) : s.Err (i+1) (y*x) := by
  unfold Err
  rw [abs_mul, s.succ]
  exact mul_le_mul hy hx.bound (abs_nonneg _) s.pos.le

theorem Err.mul (hx : s.Err i x) (hy : |y| ≤ s.B) : s.Err (i+1) (x*y) := by
  rw [mul_comm]; exact hx.smul hy

theorem Err.cancel (hxy : s.Err i (y*x)) (hy : 1/2 ≤ y) : s.Err (i+1) x := by
  have h := hxy.bound
  rw [abs_mul, abs_of_pos (show 0 < y by linarith)] at h
  exact le_trans (by nlinarith only [h, hy, abs_nonneg x] : |x| ≤ s.e i + s.e i) (s.twice _)

theorem Err.sum {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ a, s.Err i (f a)) (hc : (Fintype.card ι : ℝ) ≤ s.B) :
    s.Err (i+1) (∑ a, f a) := by
  calc
    |∑ a, f a| ≤ ∑ a, |f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, s.e i := Finset.sum_le_sum fun a _ ↦ (hf a).bound
    _ = (Fintype.card ι : ℝ) * s.e i := by simp
    _ ≤ _ := by rw [s.succ]; exact mul_le_mul_of_nonneg_right hc (s.nn _)

theorem Err.congr (h : s.Err i x) (he : x = y) : s.Err i y := he ▸ h

theorem Err.zero : s.Err i 0 := by unfold Err; rw [abs_zero]; exact s.nn _

theorem Err.flip (h : s.Err i (x-y)) : s.Err i (y-x) := by
  unfold Err; rw [abs_sub_comm]; exact h

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X} {f g : X → ℝ}

/-- Weighted integral estimate. The majorant can have a singularity. -/
theorem Err.integral (hg : Integrable g μ) (mass : (∫ x, g x ∂μ) ≤ s.B)
    (h : ∀ x, |f x| ≤ g x * s.e i) : s.Err (i+1) (∫ x, f x ∂μ) := by
  have hm := norm_integral_le_of_norm_le (f := f) (hg.mul_const (s.e i))
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h x)
  rw [Real.norm_eq_abs, integral_mul_const] at hm
  unfold Err
  rw [succ]
  exact hm.trans (mul_le_mul_of_nonneg_right mass (s.nn _))

theorem Err.setIntegral (hU : MeasurableSet U) (hg : IntegrableOn g U μ)
    (mass : (∫ x in U, g x ∂μ) ≤ s.B)
    (h : ∀ x ∈ U, |f x| ≤ g x * s.e i) : s.Err (i+1) (∫ x in U, f x ∂μ) := by
  have hm := norm_integral_le_of_norm_le (f := f) (hg.mul_const (s.e i))
    ((ae_restrict_iff' hU).mpr (Filter.Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact h x hx))
  rw [Real.norm_eq_abs, integral_mul_const] at hm
  unfold Err
  rw [succ]
  exact hm.trans (mul_le_mul_of_nonneg_right mass (s.nn _))

theorem Err.avg [IsProbabilityMeasure μ] (h : ∀ x, s.Err i (f x)) :
    s.Err i (∫ x, f x ∂μ) := by
  have hm := norm_integral_le_of_norm_le (f := f)
    (integrable_const (μ := μ) (s.e i))
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (h x).bound)
  simpa [Real.norm_eq_abs] using hm

end Scale
end Laughlin
