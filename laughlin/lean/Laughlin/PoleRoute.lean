import Laughlin.RemotePoleForce

/-! # Two straight segments move every remote hole to the same point -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}

def clamp (r : ℝ) (z : ℂ) := if ‖z‖ < r then z else (r:ℂ)
def via (r : ℝ) (z : ℂ) :=
  if ‖z‖ < r then z else if 0 ≤ z.im then r*Complex.I else -(r*Complex.I)
def line (z w : ℂ) (t : ℝ) := (1-t) • z + t • w
def front (z w : ℂ) := z.re*w.re + z.im*w.im

theorem norm_clamp (hr : 0 ≤ r) (z : ℂ) : ‖clamp r z‖ ≤ r := by
  unfold clamp
  split
  · exact le_of_lt ‹_›
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem norm_via (hr : 0 ≤ r) (z : ℂ) : ‖via r z‖ ≤ r := by
  unfold via
  split
  · exact le_of_lt ‹_›
  split <;> simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem clamp_twice (hs : 0 ≤ s) (hr : r ≤ s) (z : ℂ) : clamp r (clamp s z) = clamp r z := by
  unfold clamp
  by_cases h : ‖z‖ < s
  · simp [h]
  simp [h,not_lt.mpr (hr.trans (not_lt.mp h)),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,not_lt.mpr hr]

theorem route (hr : 0 ≤ r) (hz : r ≤ ‖z‖) :
    r ≤ ‖via r z‖ ∧ 0 ≤ front z (via r z) ∧
    r ≤ ‖clamp r z‖ ∧ 0 ≤ front (via r z) (clamp r z) := by
  simp only [clamp,via,if_neg (not_lt.mpr hz)]
  split
  · simp [front,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_nonneg ‹0 ≤ z.im› hr]
  rename_i h
  have ht := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hr)
  simp [front,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at ht ⊢
  exact ht

@[simp] theorem start (z w : ℂ) : line z w 0 = z := by simp [line]
@[simp] theorem finish (z w : ℂ) : line z w 1 = w := by simp [line]

theorem avoid (hr : 0 ≤ r) (hz : r ≤ ‖z‖) (hw : r ≤ ‖w‖) (ha : 0 ≤ front z w)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : r/2 ≤ ‖line z w t‖ := by
  have he : ‖line z w t‖^2 = (1-t)^2*‖z‖^2+t^2*‖w‖^2+2*t*(1-t)*front z w := by
    simp [Complex.sq_norm,Complex.normSq_apply,line,front,Complex.real_smul]
    ring
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hi := ht.1
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hz 2) (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hw 2) (sq_nonneg t),
    show 0 ≤ 2*t*(1-t)*front z w by positivity,sq_nonneg ((2*t-1)*r),sq_nonneg r]

end Laughlin.Plane

