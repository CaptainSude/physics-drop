import Laughlin.DegreeVariance

/-! # Strict variance in the thermodynamic limit -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

theorem analytic_euler {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (euler f) s :=
  analyticAt_id.mul h.deriv

theorem second_euler {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) :
    euler (euler f) s = s*(deriv f s + s * deriv (deriv f) s) := by
  have ht := (hasDerivAt_id' s).fun_mul h.deriv.differentiableAt.hasDerivAt
  rw [euler,show deriv (euler f) s = _ from ht.deriv,one_mul]

namespace Approach
variable (A : Approach L a) (P : Bounds L)
include A P

theorem value (s) : Tendsto (fun n ↦ curves a n s) atTop (𝓝 (G s)) := by
  simpa using A.derivatives P 0 s

theorem first (s) : Tendsto (fun n ↦ deriv (curves a n) s) atTop (𝓝 (deriv G s)) := by
  simpa using A.derivatives P 1 s

theorem second (s) : Tendsto (fun n ↦ deriv (deriv (curves a n)) s)
    atTop (𝓝 (deriv (deriv G) s)) := by
  simpa [iteratedDeriv_succ] using A.derivatives P 2 s

theorem var (s) : Tendsto (fun n ↦ variance (curves a n) s) atTop (𝓝 (variance G s)) := by
  have hv := A.value P s
  have hd := A.first P s
  have ht := A.second P s
  have he (n) : AnalyticAt ℝ (curves a n) s := radial_analytic .. 
  simp only [variance,second_euler (he _),second_euler (P.analytic s)]
  exact (((hd.add (ht.const_mul s)).const_mul s).mul hv).sub ((hd.const_mul s).pow 2)

end Approach

theorem radial_lower (n) (hb : ∀ i, 0 ≤ b i) (s) : b 0 ≤ radial n b s := by
  have he := single_le_sum (f := fun k ↦ b k*s^(2*k))
    (fun i _ ↦ mul_nonneg (hb i) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
    (mem_range.mpr (by omega : 0 < n+1))
  simpa only [mul_zero,pow_zero,mul_one] using he

namespace Bounds
variable (P : Bounds L)
include P

theorem lower (s) : 1 ≤ G s := by
  apply ge_of_tendsto (P.direct.value P s)
  exact Eventually.of_forall fun n ↦ P.start.symm.le.trans (radial_lower n P.nonnegative s)

theorem pos (s) : 0 < G s := zero_lt_one.trans_le (P.lower s)

theorem strict (hs : 0 < s) : 0 < variance G s := by
  have hu : 0 < 4*common 0*common 1*s^2 := by rw [P.start]; have := P.positive; positivity
  apply hu.trans_le
  apply ge_of_tendsto (P.direct.var P s)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact variance_lower P.nonnegative hn s

end Bounds
end Laughlin.Split
