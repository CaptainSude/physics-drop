import Laughlin.Setup

/-!
# Differentiating a squared chord along a spinor curve

The normalized logarithmic kernel is defined by division in ℂ. Its
product with the squared distance has the right derivative also at a
zero of the determinant.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Tracer.Plasma
open scoped ComplexConjugate

theorem removable (z v : ℂ) :
    2*(v/z).re * normSq z = 2*(conj z * v).re := by
  by_cases h : z = 0
  · simp [h]
  have hn := (normSq_pos.mpr h).ne'
  rw [div_re,mul_re,conj_re,conj_im]
  field_simp; ring

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

structure Curve (B : Axes μ d R) (a : X) (γ : ℝ → X) (D : ℝ) where
  u : ℝ → ℂ
  v : ℝ → ℂ
  du : ℝ → ℂ
  dv : ℝ → ℂ
  point : ∀ t, represents B a (γ t) (u t) (v t)
  d₁ : ∀ t, HasDerivAt u (du t) t
  d₂ : ∀ t, HasDerivAt v (dv t) t
  bound : ∀ t, ‖du t‖+‖dv t‖ ≤ D

namespace Curve
variable {D : ℝ} {a : X} {γ : ℝ → X} (F : Curve B a γ D)

def w (t : ℝ) (x : X) := F.v t * h d a x - F.u t * B.v a x
def dw (t : ℝ) (x : X) := F.dv t * h d a x - F.du t * B.v a x
def q (t : ℝ) (x : X) := 2*(F.dw t x / F.w t x).re

theorem metric (t : ℝ) (x : X) : d (γ t) x ^ 2 = normSq (F.w t x) := by
  rw [(F.point t).det,Complex.sq_norm]; rfl

theorem derivative (t : ℝ) (x : X) :
    HasDerivAt (fun u ↦ F.w u x) (F.dw t x) t :=
  ((F.d₂ t).mul_const _).sub ((F.d₁ t).mul_const _)

theorem size (t : ℝ) (x : X) : ‖F.dw t x‖ ≤ D := by
  unfold dw
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Axes.h_norm,B.norm,add_comm]
  exact (add_le_add (mul_le_of_le_one_right (norm_nonneg _) (B.area.unit _ _))
    (mul_le_of_le_one_right (norm_nonneg _) (height_le _))).trans (F.bound t)

theorem variation : Variation d γ F.q (2*D) := by
  constructor
  · intro t x
    simp_rw [F.metric,q,removable]
    exact Chart.normSq_deriv (F.derivative t x)
  intro t x
  rw [F.metric,q,removable,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_re_le_norm _).trans
  rw [norm_mul,norm_conj,w,← (F.point t).det]
  exact (mul_le_of_le_one_left (norm_nonneg _) (B.area.unit _ _)).trans (F.size _ _)

end Curve
end Laughlin.Sphere
