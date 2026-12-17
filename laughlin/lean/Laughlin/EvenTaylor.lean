import Laughlin.EvenLimit

/-! # Taylor coefficients of G, including the first strictly positive correction -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

theorem radial_deriv (j n) (b : ℕ → ℝ) (s) :
    iteratedDeriv j (radial n b) s =
      ∑ k ∈ range (n+1), b k*(2*k).descFactorial j * s^(2*k-j) := by
  induction j generalizing s with
  | zero => simp [radial]
  | succ j ih =>
    rw [iteratedDeriv_succ,funext ih]
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro k _
    apply (power_derivative _ _ _).congr_deriv
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
    ring

theorem radial_contact (n) (b : ℕ → ℝ) (hk : k ≤ n) :
    iteratedDeriv (2*k) (radial n b) 0 = b k*(2*k).factorial := by
  rw [radial_deriv,sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one]
  intro i _ hi
  rcases hi.lt_or_gt with h|h
  · rw [Nat.descFactorial_of_lt (by omega),Nat.cast_zero,mul_zero,zero_mul]
  rw [zero_pow (by omega : 2*i-2*k ≠ 0),mul_zero]

theorem radial_odd (n k) (b : ℕ → ℝ) :
    iteratedDeriv (2*k+1) (radial n b) 0 = 0 := by
  rw [radial_deriv]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ≤ k
  · rw [Nat.descFactorial_of_lt (by omega),Nat.cast_zero,mul_zero,zero_mul]
  rw [zero_pow (by omega : 2*i-(2*k+1) ≠ 0),mul_zero]

theorem Approach.derivatives (A : Approach L a) (P : Bounds L) (j) (s) :
    Tendsto (fun n ↦ iteratedDeriv j (curves a n) s) atTop (𝓝 (iteratedDeriv j G s)) :=
  (A.real P j {s} isCompact_singleton).tendsto_at (Set.mem_singleton s)

namespace Bounds
variable (P : Bounds L)
include P

theorem analytic (s) : AnalyticAt ℝ G s :=
  (((P.direct.normal P).holomorphic.analyticAt (s:ℂ)).contDiffAt.real_of_complex).analyticAt

theorem taylor (k) : iteratedDeriv (2*k) G 0 = common k*(2*k).factorial := by
  apply tendsto_nhds_unique (P.direct.derivatives P (2*k) 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (radial_contact n common hn).symm

theorem odd (k) : iteratedDeriv (2*k+1) G 0 = 0 :=
  tendsto_nhds_unique (P.direct.derivatives P (2*k+1) 0)
    (tendsto_const_nhds.congr (fun n ↦ (radial_odd n k common).symm))

theorem at_zero : G 0 = 1 := by simpa [P.start] using P.taylor 0

theorem at_one : deriv G 0 = 0 := by simpa using P.odd 0

theorem at_two : deriv (deriv G) 0 = 2*common 1 := by
  simpa [iteratedDeriv_succ,Nat.factorial,mul_comm] using P.taylor 1

end Bounds
end Laughlin.Split
