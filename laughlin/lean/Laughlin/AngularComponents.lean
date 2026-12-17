import Laughlin.SplitComponents

/-! # The section and its angular decomposition -/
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

def state (n : ℕ) (x : ℕ → E) (s : ℝ) := ∑ k ∈ range (n+1), s^k • x k

def Pure (j : ℕ) (V : Config n → ℂ) :=
  ∀ (u : ℂ) z, V (u • z) = u^j * V z

theorem pure_part (n k : ℕ) : Pure (level 2 n - 2*k) (part (n := n) k) := by
  obtain ⟨ι,u,a,e,_,h,hv⟩ := form_part n k
  intro t z
  rw [hv,hv,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← h i,total,power,power,← prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib]
  ring

namespace Components
variable (P : Components D B t x)
include P

theorem at_zero : x 0 = D.w := by
  apply D.faithful (P.mem _) D.mem
  funext z
  apply smul_right_injective ℂ D.pos.ne'
  dsimp only
  rw [P.read,pow_zero,one_smul,base,Complex.real_smul,D.value]

theorem tail (h : n < k) : x k = 0 := by
  apply D.faithful (P.mem _) D.space.zero_mem
  funext z
  have he := P.read k z
  rw [past h,smul_zero] at he
  rw [map_zero,Pi.zero_apply]
  exact (smul_eq_zero.mp he).resolve_left D.pos.ne'

theorem pure (k : ℕ) : Pure (level 2 n - 2*k) (D.eval (x k)) := by
  intro u z
  have h₁ := P.read k z
  have h₂ := P.read k (u • z)
  rw [pure_part n k] at h₂
  simp only [Complex.real_smul] at h₁ h₂
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.pos.ne')
  rw [h₂,mul_left_comm (D.R:ℂ),h₁,mul_left_comm]

theorem belongs (s) : state n x s ∈ D.space :=
  D.space.sum_mem fun k _ ↦ D.space.smul_mem _ (P.mem k)

theorem zero (s) : B (state n x s) = 0 := by simp [state,map_sum,P.bare]

theorem section_value (s) (z) :
    D.eval (D.R • state n x s) z = splitWave (s*t:ℝ) z := by
  rw [state,smul_sum,map_sum,Finset.sum_apply,split_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_comm _ (s^i),P.read,
    smul_smul,← mul_pow,Complex.real_smul,Complex.ofReal_pow]

end Components
end Laughlin.Split
