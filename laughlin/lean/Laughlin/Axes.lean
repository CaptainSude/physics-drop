import Laughlin.RatioMean

/-!
# Unit spinor coordinates with an arbitrary pole

At pole a the first spinor coordinate is chosen nonnegative. At the
antipode the phase can be chosen arbitrarily. A change of frame is
special unitary followed by the phase fixing at each point, so that
the inner product and determinant transform by the indicated phases.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Tracer Tracer.Plasma Complex
open scoped ComplexConjugate

def height (s : ℝ) := Real.sqrt (1-s^2)

theorem height_nn (s) : 0 ≤ height s := Real.sqrt_nonneg _

theorem height_sq {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) : height s ^ 2 = 1-s^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hs hu))

theorem height_pos {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) : 0 < height s :=
  Real.sqrt_pos.2 (by nlinarith only [hu,mul_lt_mul_of_pos_left hu (by linarith : 0 < s+1)])

theorem height_le (s) : height s ≤ 1 := Real.sqrt_le_one.mpr
  (sub_le_self _ (sq_nonneg _))

@[simp] theorem height_zero : height 0 = 1 := by simp [height]
@[simp] theorem height_one : height 1 = 0 := by simp [height]

theorem inside {r s : ℝ} (hr : 0 ≤ r) (h : r < s) (hs : s ≤ 1) :
    height s * r < s * height r := by
  have ho : height s ≤ height r :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hr h.le 2) _)
  rw [mul_comm (height s)]
  exact (mul_le_mul_of_nonneg_left ho hr).trans_lt
    (mul_lt_mul_of_pos_right h (height_pos hr (h.trans_le hs)))

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}

def h (d : X → X → ℝ) (a x : X) : ℂ := height (d a x)
def wedge (d : X → X → ℝ) (v : X → X → ℂ) (a z y : X) :=
  v a z * h d a y - h d a z * v a y
def dot (d : X → X → ℝ) (v : X → X → ℂ) (a z y : X) :=
  h d a z * h d a y + conj (v a z) * v a y

structure Axes (μ : Measure X) (d : X → X → ℝ) (R : Angle ν) where
  area : SphereArea μ d
  v : X → X → ℂ
  meas : ∀ a, Measurable (v a)
  norm : ∀ a x, ‖v a x‖ = d a x
  det : ∀ a z x, ‖wedge d v a z x‖ = d z x
  transition : ∀ a b, ∃ u : X → ℂ, (∀ x, ‖u x‖ = 1) ∧
    (∀ z x, wedge d v a z x = (u z*u x) * wedge d v b z x) ∧
    (∀ z x, dot d v a z x = (conj (u z)*u x) * dot d v b z x)
  ring : X → ℝ → ℂ → X
  level : ∀ a r, 0 < r → r < 1 → ∀ z, ‖z‖ = 1 → d a (ring a r z) = r
  param : ∀ a r, 0 < r → r < 1 → ∀ z, ‖z‖ = 1 → v a (ring a r z) = r*z
  rot : X → Θ → X ≃ᵐ X
  measurable : ∀ a, Measurable (fun p : Θ × X ↦ rot a p.1 p.2)
  preserve : ∀ a t, MeasurePreserving (rot a t) μ μ
  dist : ∀ a t x, d a (rot a t x) = d a x
  phase : ∀ a t x, d a x < 1 → v a (rot a t x) = R.p t * v a x

namespace Axes
variable (B : Axes μ d R)

omit [MeasurableSpace X] in
theorem h_norm (d : X → X → ℝ) (a x : X) :
    ‖h d a x‖ = height (d a x) := by rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (height_nn _)]

@[simp] theorem center (a : X) : B.v a a = 0 := norm_eq_zero.mp ((B.norm ..).trans (B.area.self _))

include B in
theorem center_h (a : X) : h d a a = 1 := by rw [h,B.area.self,height_zero,ofReal_one]

include B in
theorem h_meas (a : X) : Measurable (h d a) := by
  unfold h height
  have := (B.area.area a).meas
  fun_prop

include B in
theorem rings : Rings d := by
  intro a r hr hu
  refine ⟨B.ring a r,fun x ↦ -B.v a x,fun x ↦ r * h d a x,B.level a r hr hu,
    fun x ↦ by rw [norm_neg,B.norm],?_⟩
  intro z hz x
  rw [← B.det a,wedge,B.param _ _ hr hu _ hz]
  have hh : h d a (B.ring a r z) = height r := by rw [h,B.level a r hr hu z hz]
  rw [hh]
  congr 1
  unfold height; ring

end Axes
end Laughlin.Sphere
