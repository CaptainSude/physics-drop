import Laughlin.EvenTaylor

/-! # Variance of the degrees of a polynomial with positive coefficients -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def raised (b : ℕ → ℝ) (k : ℕ) := b k * (2*k:ℕ)
def euler (f : ℝ → ℝ) (s : ℝ) := s * deriv f s

def variance (f : ℝ → ℝ) (s : ℝ) :=
  euler (euler f) s * f s - (euler f s)^2

theorem radial_analytic (n) (b : ℕ → ℝ) (s) : AnalyticAt ℝ (radial n b) s := by
  unfold radial
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _)

theorem euler_radial (n b) :
    euler (radial n b) = radial n (raised b) := by
  funext s
  have hd : HasDerivAt (radial n b)
      (∑ k ∈ range (n+1), b k*(2*k:ℕ)*s^(2*k-1)) s :=
    HasDerivAt.fun_sum (fun _ _ ↦ power_derivative _ _ _)
  rw [euler,hd.deriv,mul_sum]
  exact sum_congr rfl fun k _ ↦ power_euler _ _ _

theorem variance_radial (n b s) : variance (radial n b) s =
    radial n (raised (raised b)) s * radial n b s - (radial n (raised b) s)^2 := by
  rw [variance,euler_radial,euler_radial]

theorem increment (n b s) : variance (radial (n+1) b) s - variance (radial n b) s =
    (b (n+1)*s^(2*(n+1))) * ∑ j ∈ range (n+1),
      b j*s^(2*j)*((↑(2*(n+1):ℕ):ℝ)-(↑(2*j:ℕ):ℝ))^2 := by
  rw [variance_radial,variance_radial]
  have he : (∑ j ∈ range (n+1), b j*s^(2*j)*((↑(2*(n+1):ℕ):ℝ)-(↑(2*j:ℕ):ℝ))^2) =
      (↑(2*(n+1):ℕ):ℝ)^2*radial n b s - 2*(↑(2*(n+1):ℕ):ℝ)*radial n (raised b) s
        + radial n (raised (raised b)) s := by
    rw [radial,radial,radial,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold raised
    ring
  rw [he]
  simp only [radial,raised,sum_range_succ _ (n+1)]
  ring

theorem variance_lower (hb : ∀ i, 0 ≤ b i) (hn : 1 ≤ n) (s) :
    4*b 0*b 1*s^2 ≤ variance (radial n b) s := by
  induction hn with
  | refl =>
    simp [variance_radial,radial,raised,sum_range_succ]
    exact le_of_eq (by ring)
  | @step n hn ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [increment]
    have hs (k : ℕ) : 0 ≤ b k*s^(2*k) := by rw [pow_mul]; exact mul_nonneg (hb k) (pow_nonneg (sq_nonneg _) _)
    exact mul_nonneg (hs _) (sum_nonneg (fun i _ ↦ mul_nonneg (hs _) (sq_nonneg _)))

end Laughlin.Split
