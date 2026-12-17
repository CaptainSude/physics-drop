import Laughlin.Roots
import Laughlin.Hilbert
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-! # First coefficient of a vector polynomial by finite sampling -/
noncomputable section
open Finset Complex
namespace Laughlin.Motion
open Tracer

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {N : ℕ}

def poly (N : ℕ) (v : ℕ → H) (z : ℂ) := ∑ j ∈ range (N+1), z^j • v j

theorem centre (N) (v : ℕ → H) : poly N v 0 = v 0 := by
  simp [poly,sum_range_succ']

theorem remove_modes (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ N) (hn : j ≠ 1) :
    ∑ i ∈ range (N+1), (root N ^ i)^(N+j) = 0 := by
  by_cases h : j = 0
  · rw [h,add_zero]
    exact root_sum hN le_rfl
  have he (i : ℕ) : (root N ^ i)^(N+j) = (root N ^ i)^(j-1) := by
    rw [show N+j = N+1+(j-1) by omega,pow_add,← pow_mul,Nat.mul_comm i,
      pow_mul,root_power,one_pow,one_mul]
  simp_rw [he]
  exact root_sum (by omega) (by omega)

theorem first (hN : 1 ≤ N) (v : ℕ → H) :
    (∑ i ∈ range (N+1), (root N ^ i)^N • poly N v (root N^i)) = (N+1:ℂ) • v 1 := by
  simp only [poly,smul_sum,← mul_smul,← pow_add]
  rw [sum_comm]
  simp_rw [← sum_smul]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · have he (i : ℕ) : (root N ^ i)^(N+1) = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,root_power,one_pow]
    simp [he]
  intro j hj hj'
  rw [remove_modes hN (Nat.le_of_lt_succ (mem_range.mp hj)) hj',zero_smul]

theorem first_bound (hN : 1 ≤ N) {v : ℕ → H} {R : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖poly N v z‖ ≤ R) : ‖v 1‖ ≤ R := by
  have h := norm_sum_le (range (N+1)) (fun i ↦ (root N ^ i)^N • poly N v (root N^i))
  rw [first hN,norm_smul,show (N:ℂ)+1 = ((N+1:ℝ):ℂ) by push_cast; rfl,
    norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)+1)
  apply h.trans
  apply le_trans (b := ∑ _i ∈ range (N+1), R)
  · apply sum_le_sum
    intro i _
    have hi : ‖root N ^ i‖ = 1 := by rw [norm_pow,root_norm,one_pow]
    rw [norm_smul,norm_pow,hi,one_pow,one_mul]
    exact hb _ hi
  simp

section Derivative
variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

theorem derivative (hN : 1 ≤ N) (v : ℕ → H) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ poly N v (s*z)) (z • v 1) 0 := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s:ℂ)*z) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const z)
  have h := HasDerivAt.fun_sum (u := range (N+1))
    (fun j _ ↦ (hd.fun_pow j).smul_const (v j))
  have he : (∑ j ∈ range (N+1), ((j:ℂ) * ((0:ℝ) * z) ^ (j-1) * z) • v j) = z • v 1 := by
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp
    intro j _ hj
    by_cases hj' : j = 0
    · simp [hj']
    simp [zero_pow (show j-1 ≠ 0 by omega)]
  rw [he] at h
  exact h

end Derivative
end Laughlin.Motion

