import Laughlin.SplitFamilies

/-! # A geometric majorant on every complex disk -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def monomial (b : ℕ → ℝ) (z : ℂ) (k : ℕ) := (b k:ℂ)*z^(2*k)
def polynomial (n : ℕ) (b : ℕ → ℝ) (z : ℂ) :=
  ∑ k ∈ range (n+1), monomial b z k
def functionG (z : ℂ) := ∑' k, monomial common z k
def G (s : ℝ) := (functionG s).re

def major (L R : ℝ) (k : ℕ) := roof L (2*R)*(1/4)^k

theorem major_sum (L R) : Summable (major L R) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _

theorem dominates (hb : controlled L b) (hn : 0 ≤ b k) (hR : ‖z‖ ≤ R) :
    ‖monomial b z k‖ ≤ major L R k := by
  have hr := (norm_nonneg _).trans hR
  rw [monomial,norm_mul,Complex.norm_of_nonneg hn,norm_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR _) hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb (2*R) (by positivity) k)
    (by positivity : 0 ≤ (1/4:ℝ)^k))
  apply le_of_eq
  rw [mul_assoc,mul_pow (2:ℝ),mul_right_comm ((2:ℝ)^(2*k)),pow_mul (2:ℝ) 2 k,← mul_pow]
  norm_num

namespace Bounds
variable (P : Bounds L)
include P

theorem summable (z) : Summable (monomial common z) :=
  (major_sum L ‖z‖).of_norm_bounded (fun k ↦ dominates P.control (P.nonnegative k) le_rfl)

theorem continuous : Continuous functionG := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_tsum_of_dominated_convergence (f := monomial common) (major_sum L (‖z‖+1))
  · intro k
    exact (show Continuous (fun z ↦ monomial common z k) by unfold monomial; fun_prop).tendsto z
  filter_upwards [continuous_norm.continuousAt.eventually_le_const
    (show ‖z‖ < ‖z‖+1 by linarith)] with y hy
  exact fun k ↦ dominates P.control (P.nonnegative _) hy

end Bounds
end Laughlin.Split
