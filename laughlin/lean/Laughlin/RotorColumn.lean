import Laughlin.RotorSpeed
import Laughlin.AffineSpin

/-! # First two spin orbitals in a normalized binomial column -/
noncomputable section
namespace Laughlin.Transport.Column
open MeasureTheory Sphere Real Finset Filter
open scoped ComplexConjugate Topology
variable {q i j : ℕ} {w v : ℂ} {z : ℝ → ℂ} {t : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def row (q : ℕ) (F : ℕ → ℂ →L[ℝ] V) (w : ℂ) :=
  ∑ j ∈ range (q+1), √(q.choose j) • F j (w^j)

def value (q : ℕ) (F : ℕ → ℂ →L[ℝ] V) (w : ℂ) :=
  Chart.first w ^ q • row q F w

theorem origin (q : ℕ) (F : ℕ → ℂ →L[ℝ] V) : value q F 0 = F 0 1 := by
  rw [value,row,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ q))]
  · simp [Chart.first,Chart.liftRadius,Chart.metric]
  intro j _ hj
  rw [zero_pow hj,map_zero,smul_zero]

theorem power (hz : HasDerivAt z v t) (h : z t = 0) (j : ℕ) :
    HasDerivAt (fun u ↦ z u ^ j) (if j = 1 then v else 0) t := by
  apply (hz.fun_pow j).congr_deriv
  by_cases hj : j = 1
  · simp [hj]
  by_cases he : j = 0
  · simp [he]
  rw [h,zero_pow (by omega : j-1 ≠ 0),mul_zero,zero_mul,if_neg hj]

theorem row_deriv (F : ℕ → ℂ →L[ℝ] V) (hq : 0 < q) (hz : HasDerivAt z v t) (h : z t = 0) :
    HasDerivAt (fun u ↦ row q F (z u)) (√q • F 1 v) t := by
  have he := HasDerivAt.fun_sum (u := range (q+1))
    (A := fun j u ↦ √(q.choose j) • F j (z u ^ j))
    (A' := fun j ↦ √(q.choose j) • F j (if j = 1 then v else 0))
    (fun j _ ↦ ((F j).hasFDerivAt.comp_hasDerivAt t (power hz h j)).const_smul _)
  apply he.congr_deriv
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega : 1 < q+1))]
  · simp
  intro j _ hj
  simp only [if_neg hj,map_zero,smul_zero]

theorem derivative (F : ℕ → ℂ →L[ℝ] V) (hq : 0 < q) (hz : HasDerivAt z v t) (h : z t = 0) :
    HasDerivAt (fun u ↦ value q F (z u)) (√q • F 1 v) t := by
  have he := ((Chart.first_derivative hz).fun_pow q).fun_smul (row_deriv F hq hz h)
  apply he.congr_deriv
  simp [h,Chart.slope,Chart.first,Chart.liftRadius,Chart.metric]

theorem phase (v : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ v = ‖v‖ • z := by
  by_cases hv : v = 0
  · exact ⟨1,norm_one,by simp [hv]⟩
  exact ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)],
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm⟩

end Laughlin.Transport.Column
