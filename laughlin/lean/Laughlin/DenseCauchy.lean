import Laughlin.WardHolomorphic

/-! # Analytic continuation from a relatively dense set -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

open Metric
variable {H : ℂ → ℂ} {M : ℝ}

theorem cauchy_move (hh : 0 < h) (hm : 0 ≤ M) (hw : w ∈ closedBall z h)
    (hf : ∀ y ∈ closedBall z (3*h), DifferentiableAt ℂ H y)
    (hb : ∀ y ∈ closedBall z (3*h), ‖H y‖ ≤ M) :
    ‖H z-H w‖ ≤ M/2 := by
  have he (y) (hy : y ∈ closedBall z h) : closedBall y (2*h) ⊆ closedBall z (3*h) :=
    closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hy])
  have hd (y) (hy : y ∈ closedBall z h) : ‖deriv H y‖ ≤ M/(2*h) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · apply DifferentiableOn.diffContOnCl
      intro x hx
      exact (hf x (he y hy (closure_ball_subset_closedBall hx))).differentiableWithinAt
    exact fun x hx ↦ hb x (he y hy (sphere_subset_closedBall hx))
  have hs := closedBall_subset_closedBall (x := z) (show h ≤ 3*h by linarith)
  have hu := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ hf y (hs hy)) hd (convex_closedBall z h) hw (mem_closedBall_self hh.le)
  apply hu.trans
  rw [← dist_eq_norm,dist_comm]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw)
    (by positivity : 0 ≤ M/(2*h))).trans_eq (by field_simp)

def reach (h : ℝ) (j : ℕ) := 4*h*j

structure Mesh (H : ℂ → ℂ) (z : ℂ) (h M a : ℝ) (k : ℕ) : Prop where
  step : 0 < h
  pos : 0 ≤ a
  mass : 0 ≤ M
  regular : ∀ y ∈ closedBall z (reach h k), DifferentiableAt ℂ H y
  bound : ∀ y ∈ closedBall z (reach h k), ‖H y‖ ≤ M
  sample : ∀ y ∈ closedBall z (reach h k), ∃ w ∈ closedBall y h, ‖H w‖ ≤ a

namespace Mesh
variable (T : Mesh H z h M a k)
include T

theorem radial (hj : j ≤ k) : reach h j ≤ reach h k :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (mul_nonneg (by norm_num) T.step.le)

theorem iterate (e : i+j ≤ k) :
    ∀ y ∈ closedBall z (reach h i), ‖H y‖ ≤ 2*a + M/2^j := by
  have hh := T.step
  induction j generalizing i with
  | zero =>
    intro y hy
    simpa only [pow_zero,div_one] using
      (T.bound y (closedBall_subset_closedBall (T.radial e) hy)).trans
        (le_add_of_nonneg_left (show 0 ≤ 2*a from mul_nonneg (by norm_num) T.pos))
  | succ j ih =>
    intro y hy
    have he : closedBall y (3*h) ⊆ closedBall z (reach h (i+1)) := by
      apply closedBall_subset_closedBall'
      have hi := mem_closedBall.mp hy
      unfold reach at *
      push_cast; linarith only [hh,hi]
    have hu := T.radial (show i ≤ k by omega)
    obtain ⟨w,hw,hv⟩ := T.sample y (closedBall_subset_closedBall hu hy)
    have ha := T.pos
    have hm := T.mass
    have hd := cauchy_move hh (by positivity : 0 ≤ 2*a + M/2^j) hw
      (fun x hx ↦ T.regular x (closedBall_subset_closedBall
        (T.radial (show i+1 ≤ k by omega)) (he hx)))
      (fun x hx ↦ ih (i := i+1) (by omega) x (he hx))
    have h₁ := (norm_sub_norm_le (H y) (H w)).trans hd
    rw [pow_succ,div_mul_eq_div_div]
    linarith only [h₁,hv]

theorem center : ‖H z‖ ≤ 2*a + M/2^k :=
  T.iterate (show 0+k ≤ k by simp) z (mem_closedBall_self (by simp [reach]))

end Mesh
end Laughlin.Plane

