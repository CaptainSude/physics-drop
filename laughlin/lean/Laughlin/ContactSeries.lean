import Laughlin.ContactWeights

/-! # Removing an exact initial zero from a Poisson series -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

open Finset
variable {r : ℕ} {x : ℕ → ℝ}

/-- Occupation coefficients after division by the known monomial. -/
def shift (r : ℕ) (x : ℕ → ℝ) (i : ℕ) := flat i / flat (i+r) * x (i+r)

theorem shift_bounds (r : ℕ) (h : ∀ i, x i ∈ Icc (0:ℝ) 1) (i) :
    shift r x i ∈ Icc (0:ℝ) 1 := by
  have h₁ : 0 < flat i := Nat.cast_pos.mpr i.factorial_pos
  have h₂ : 0 < flat (i+r) := Nat.cast_pos.mpr (i+r).factorial_pos
  have h₃ : flat i ≤ flat (i+r) := Nat.cast_le.mpr (Nat.factorial_le (by omega))
  exact ⟨mul_nonneg (by positivity) (h _).1,
    mul_le_one₀ ((div_le_one h₂).mpr h₃) (h _).1 (h _).2⟩

theorem Contact.leading (H : Contact r x) : 0 < shift r x 0 := by
  rw [shift,zero_add]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr r.factorial_pos)) H.2

theorem Contact.divide (H : Contact r x) (h : ∀ i, x i ∈ Icc (0:ℝ) 1) (u : ℝ) :
    gaussian x u = u^r * gaussian (shift r x) u := by
  have hs : Summable (fun i ↦ (flat i)⁻¹ * u^i * x i) := by
    apply (Real.summable_pow_div_factorial |u|).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (h i).1,
      abs_of_nonneg (by unfold flat; positivity : 0 ≤ (flat i)⁻¹),div_eq_inv_mul]
    exact mul_le_of_le_one_right (by unfold flat; positivity) (h i).2
  have hz : ∑ i ∈ range r, (flat i)⁻¹ * u^i * x i = 0 :=
    sum_eq_zero fun i hi ↦ by rw [H.1 i (mem_range.mp hi),mul_zero]
  rw [gaussian,← hs.sum_add_tsum_nat_add r,hz,zero_add,gaussian,mul_left_comm]
  apply congrArg (exp (-u) * ·)
  rw [← tsum_mul_left]
  apply tsum_congr; intro i
  have hi : 0 < flat i := Nat.cast_pos.mpr i.factorial_pos
  rw [shift,pow_add]
  field_simp

theorem gaussian_zero (x : ℕ → ℝ) : gaussian x 0 = x 0 := by
  rw [gaussian,tsum_eq_single 0 (fun i hi ↦ by rw [zero_pow hi,mul_zero,zero_mul])]
  simp [flat]

theorem poisson_entire (h : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    Differentiable ℂ (poisson x) := by
  have H := rescale (Q := id) (c := fun _ ↦ x) (a := fun _ ↦ 1) (b := fun _ ↦ 1)
    tendsto_id (Eventually.of_forall fun _ j _ ↦ h j) (p := x)
    (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds tendsto_const_nhds
  simpa using H.holomorphic

end Laughlin.Rim
