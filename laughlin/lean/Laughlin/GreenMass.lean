import Laughlin.Window

/-!
# Integrating a Green derivative over a ball

A ball bound of order p suffices for the singularity of order p−1.
In particular the contribution inside radius r is of order r. All
integrability assertions accompany the bounds.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Filter Set
open scoped ENNReal
open Tracer

def order (p : ℕ) := (p:ℝ)-1
def kernelCost (p : ℕ) := exp (order p) * ∑' j : ℕ, exp (j*(-1:ℝ))

theorem kernelCost_nn (p) : 0 ≤ kernelCost p :=
  mul_nonneg (exp_pos _).le (tsum_nonneg fun _ ↦ (exp_pos _).le)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ} {r : ℝ}

private theorem shell_cost {C : ℝ} (hr : 0 < r) (p j : ℕ) :
    exp (order p * ((j:ℝ)+1-log r)) * (C * (r*exp (-(j:ℝ)))^p) =
    (C*r*exp (order p)) * exp (j*(-1:ℝ)) := by
  have h : (r*exp (-(j:ℝ)))^p = exp ((p:ℝ)*(log r - j)) := by
    rw [exp_nat_mul,exp_sub,exp_log hr,exp_neg,div_eq_mul_inv]
  rw [h,mul_left_comm,← exp_add,mul_assoc (C*r),mul_assoc C r,
    ← exp_add,show r * exp (order p + j * (-1:ℝ)) =
      exp (log r + (order p + j*(-1:ℝ))) by rw [exp_add (log r),exp_log hr]]
  unfold order; ring_nf

theorem ball_mass [IsFiniteMeasure ν] {f : Y → ℝ} {C : ℝ}
    (hp : 1 ≤ p) (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ t : ℝ, 0 < t → ν.real {y | f y ≤ t} ≤ C*t^p)
    (hr : 0 < r) (hr' : r ≤ 1) :
    IntegrableOn (fun y ↦ singular (order p) (f y)) {y | f y ≤ r} ν ∧
    (∫ y in {y | f y ≤ r}, singular (order p) (f y) ∂ν) ≤ kernelCost p*C*r := by
  let U := fun j : ℕ ↦ if j = 0 then (univ : Set Y) else {y | f y ≤ r*exp (-(j:ℝ))}
  let b := fun j : ℕ ↦ exp (order p * ((j:ℝ)+1-log r))
  have hm (j) : MeasurableSet (U j) := by
    unfold U; split
    · exact MeasurableSet.univ
    exact measurableSet_le mf measurable_const
  have ho : 0 ≤ order p := sub_nonneg.mpr (by exact_mod_cast hp)
  have hc (j : ℕ) : b j * (ν.restrict {y | f y ≤ r}).real (U j) ≤
      (C*r*exp (order p)) * exp (j*(-1:ℝ)) := by
    rw [← shell_cost hr,measureReal_restrict_apply (hm j)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_trans _ (h _ (by positivity))
    refine measureReal_mono ?_
    intro y hy
    by_cases hj : j = 0
    · simpa [hj] using hy.2
    simpa [U,hj] using hy.1
  have hcov (y : Y) : ∃ j, y ∈ U j ∧ singular (order p) (f y) ≤ b j := by
    by_cases hh : 0 < f y ∧ f y ≤ r
    · let j := ⌊log r - log (f y)⌋₊
      have hj : (j:ℝ) ≤ log r - log (f y) := Nat.floor_le
        (sub_nonneg.mpr (log_le_log hh.1 hh.2))
      have hj' : log r - log (f y) < (j:ℝ)+1 := Nat.lt_floor_add_one _
      refine ⟨j,?_,exp_le_exp.mpr (by nlinarith only [ho,hj'])⟩
      unfold U; split
      · exact mem_univ _
      change f y ≤ r*exp (-(j:ℝ))
      rw [← exp_log hr,← exp_add]
      exact (Real.log_le_iff_le_exp hh.1).mp (by linarith)
    have hl : log r ≤ log (f y) := by
      rcases (hf y).eq_or_lt with he | he
      · rw [← he,log_zero]; exact log_nonpos hr.le hr'
      exact log_le_log hr (le_of_not_ge fun h' ↦ hh ⟨he,h'⟩)
    refine ⟨0,by simp [U],exp_le_exp.mpr ?_⟩
    push_cast; nlinarith
  have hx := geometric_cover (measurable_singular mf (order p))
    (fun _ ↦ (singular_pos ..).le) hm (fun _ ↦ (exp_pos _).le) hcov
    (by norm_num : (-1:ℝ)<0) hc
  exact ⟨hx.1,hx.2.trans_eq (by unfold kernelCost; ring)⟩

end Laughlin.Weighted

