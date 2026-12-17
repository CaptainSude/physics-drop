import Laughlin.Series
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! # An entire-function version of the Poisson limit -/
noncomputable section
namespace Laughlin.Rim
open Finset Filter
open scoped Topology
variable {n m q j : ℕ} {pair : Bool}
  {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {c : ι → ℕ → ℝ} {p : ℕ → ℝ}
  {z : ι → ℂ} {u : ℂ}

def ratio (q j : ℕ) := (q.choose j : ℝ)/(q:ℝ)^j

theorem ratio_nonneg (q j) : 0 ≤ ratio q j := by unfold ratio; positivity

theorem ratio_bound (q j) : ratio q j ≤ (flat j)⁻¹ := by
  by_cases hp : q = 0
  · subst q
    cases j with
    | zero => simp [ratio,flat]
    | succ j =>
      simp only [ratio,Nat.cast_zero,zero_pow (Nat.succ_ne_zero _),div_zero]
      unfold flat; positivity
  have h := Nat.choose_le_pow_div (α := ℝ) j q
  rw [ratio,div_le_iff₀ (by positivity : 0 < (q:ℝ)^j),flat,inv_mul_eq_div]
  exact h

theorem ratio_limit (j : ℕ) : Tendsto (fun q ↦ ratio q j) atTop (𝓝 (flat j)⁻¹) := by
  have hh : flat j ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_pos.ne'
  apply ((weight_limit j).inv₀ hh).congr'
  filter_upwards [eventually_ge_atTop j] with q hq
  have hm : (q.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne'
  change (Jets.wt q q j)⁻¹ = _
  rw [ratio,← Jets.Axis.wt_choose hq,mul_comm,div_mul_eq_div_div,div_self hm,one_div]

theorem ratio_vanish (hj : q < j) : ratio q j = 0 := by
  simp [ratio,Nat.choose_eq_zero_of_lt hj]

def term (r : ℝ) (u : ℂ) (p : ℝ) (j : ℕ) := (r:ℂ)*u^j*(p:ℂ)
def entire (p : ℕ → ℝ) (u : ℂ) := ∑' j, term (flat j)⁻¹ u (p j) j

theorem majorant {r x R : ℝ} (hr : 0 ≤ r) (hh : r ≤ (flat j)⁻¹)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hu : ‖u‖ ≤ R) :
    ‖term r u x j‖ ≤ R^j/j.factorial := by
  rw [term,norm_mul,norm_mul,Complex.norm_of_nonneg hr,Complex.norm_of_nonneg hx.1,norm_pow]
  apply (mul_le_of_le_one_right (by positivity) hx.2).trans
  rw [div_eq_inv_mul]
  exact mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)

theorem summable_entire (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (u : ℂ) :
    Summable (fun j ↦ term (flat j)⁻¹ u (p j) j) :=
  (Real.summable_pow_div_factorial ‖u‖).of_norm_bounded
    (fun j ↦ majorant (by unfold flat; positivity) le_rfl (hp j) le_rfl)

theorem generator (hQ : Tendsto Q l atTop) (hc : ∀ᶠ i in l, ∀ j ≤ Q i, c i j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, Tendsto (fun i ↦ c i j) l (𝓝 (p j))) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun i ↦ ∑ j ∈ range (Q i+1), term (ratio (Q i) j) (z i) (c i j) j)
      l (𝓝 (entire p u)) := by
  let f := fun i j ↦ term (ratio (Q i) j) (z i) (c i j) j
  have H (j) : Tendsto (fun i ↦ f i j) l (𝓝 (term (flat j)⁻¹ u (p j) j)) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ((ratio_limit j).comp hQ)).mul
      (hz.pow j)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hp j))
  have R := hz.norm.eventually_le_const (show ‖u‖ < ‖u‖ + 1 by linarith)
  have hb : ∀ᶠ i in l, ∀ j, ‖f i j‖ ≤ (‖u‖+1)^j/j.factorial := by
    filter_upwards [hc,R] with i hi he
    intro j
    rcases le_or_gt j (Q i) with h|h
    · exact majorant (ratio_nonneg _ _) (ratio_bound _ _) (hi j h) he
    simp only [f,term,ratio_vanish h,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  apply (tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (‖u‖+1)) H hb).congr
  intro i
  apply tsum_eq_sum
  intro j hj
  have h : Q i < j := by rw [mem_range] at hj; omega
  simp [f,term,ratio_vanish h]

end Laughlin.Rim
