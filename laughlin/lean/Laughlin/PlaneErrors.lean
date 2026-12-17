import Laughlin.PlaneReadout

/-! # Error rules for complex fields and real densities -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

def Tiny {E : Type*} [NormedAddCommGroup E] (P : Precision) (k : ℕ) (x : E) :=
  ‖x‖ ≤ P.e k

namespace Tiny
variable {E : Type*} [NormedAddCommGroup E] {x y z : E}

theorem weaker (h : Tiny P k x) (e : j ≤ k) : Tiny P j x := h.trans (P.weaker e)
theorem bound (h : Tiny P k x) : ‖x‖ ≤ P.e k := h
theorem add (h : Tiny P (k+1) x) (e : Tiny P (k+1) y) : Tiny P k (x+y) :=
  (norm_add_le ..).trans ((add_le_add h.bound e.bound).trans (P.two k))
theorem sub (h : Tiny P (k+1) x) (e : Tiny P (k+1) y) : Tiny P k (x-y) :=
  (norm_sub_le ..).trans ((add_le_add h.bound e.bound).trans (P.two k))
theorem flip (h : Tiny P k (x-y)) : Tiny P k (y-x) := (norm_sub_rev ..).trans_le h.bound
theorem join (h : Tiny P (k+1) (x-y)) (e : Tiny P (k+1) (y-z)) : Tiny P k (x-z) := by
  simpa only [sub_add_sub_cancel] using h.add e
theorem congr (h : Tiny P k x) (e : x = y) : Tiny P k y := e ▸ h

section
variable {R : Type*} [NormedRing R] {x y : R}

theorem mul (h : Tiny P (k+1) x) (e : ‖y‖ ≤ P.B) : Tiny P k (x*y) :=
  (norm_mul_le ..).trans ((mul_le_mul h.bound e (norm_nonneg _)
    (P.positive _).le).trans_eq ((mul_comm ..).trans (P.pay k)))
theorem left (h : Tiny P (k+1) x) (e : ‖y‖ ≤ P.B) : Tiny P k (y*x) :=
  (norm_mul_le ..).trans ((mul_le_mul e h.bound (norm_nonneg _) P.pos.le).trans_eq (P.pay k))
theorem contract (h : Tiny P k x) (e : ‖y‖ ≤ 1) : Tiny P k (y*x) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) e).trans h.bound)

end

theorem cancel {v w : ℂ} (h : Tiny P (k+1) (v*w)) (he : 1 ≤ P.B*‖v‖) :
    Tiny P k w := by
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) he)
  rw [mul_assoc,← norm_mul]
  exact (mul_le_mul_of_nonneg_left h.bound P.pos.le).trans_eq (P.pay k)

theorem ofReal {r : ℝ} (h : |r| ≤ P.e k) : Tiny P k (r:ℂ) := by
  rwa [Tiny,Complex.norm_real,Real.norm_eq_abs]

theorem integral [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → E} {g : Ω → ℝ} (hg : Integrable g μ) (hm : (∫ z, g z ∂μ) ≤ P.B)
    (he : ∀ᵐ z ∂μ, ‖f z‖ ≤ g z * P.e (k+1)) : Tiny P k (∫ z, f z ∂μ) := by
  apply (norm_integral_le_of_norm_le (hg.mul_const _) he).trans
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hm (P.positive _).le).trans_eq (P.pay k)

end Tiny
end Laughlin.Plane

