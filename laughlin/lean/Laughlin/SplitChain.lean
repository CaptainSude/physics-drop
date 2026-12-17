import Laughlin.AllowedDegrees

/-! # The triangular system for the symmetric pair is exact -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}

namespace Components
variable (P : Components D B t x) (A : Angular D M)
include P A

theorem chain (h : Tests D c) (hq : flux n 2 ≤ q)
    (free : hamiltonian S = B + b 0*c 0 + b 1*c 1) :
    Chain S (driver q t b c) x :=
  ⟨by rw [P.at_zero]; exact D.ground hq,
    by rw [P.at_zero]; exact D.norm,A.off P,P.drive h (by unfold flux at hq; omega) free⟩

theorem degree (k) : M (x k) = (2*k:ℝ) • x k := by
  by_cases hk : n < k
  · rw [P.tail hk,map_zero,smul_zero]
  rw [A.diagonal _ (P.mem k) _ (P.pure k),excess,level_two,Nat.cast_sub (by omega)]
  push_cast
  congr 1; ring

theorem orthogonal (h : i ≠ j) : ⟪x i,x j⟫ = 0 :=
  distinct A.self (P.degree A i) (P.degree A j)
    (fun he ↦ h (Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)))

theorem extract (s k) (hk : k ≤ n) :
    ⟪state n x s,x k⟫ = s^k * ‖x k‖^2 := by
  rw [state,sum_inner,sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  intro i _ hi; rw [real_inner_smul_left,P.orthogonal A hi,mul_zero]

theorem radial (s) :
    ‖state n x s‖^2 = ∑ k ∈ range (n+1), ‖x k‖^2 * s^(2*k) := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; unfold state
  rw [inner_sum]
  apply sum_congr rfl
  intro k hk
  rw [real_inner_smul_right,P.extract A s k (Nat.le_of_lt_succ (mem_range.mp hk)),
    mul_comm 2 k,pow_mul]
  ring

theorem moment (s) :
    ⟪state n x s,M (state n x s)⟫ =
      ∑ k ∈ range (n+1), ‖x k‖^2 * (2*k:ℕ) * s^(2*k) := by
  conv_lhs => rhs; rhs; unfold state
  rw [map_sum,inner_sum]
  apply sum_congr rfl
  intro k hk
  rw [map_smul,P.degree A,real_inner_smul_right,real_inner_smul_right,
    P.extract A s k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_comm 2 k,pow_mul]
  push_cast; ring

end Components
end Laughlin.Split
