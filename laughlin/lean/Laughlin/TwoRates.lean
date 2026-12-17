import Laughlin.TensorFields

/-! # Second derivative bounds for an operator product -/
noncomputable section
namespace Laughlin.Spin
open Transport Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure TwoRates (f : ℝ → Op E) (a b : ℝ) : Prop where
  once : ∀ t, DifferentiableAt ℝ f t
  twice : ∀ t, DifferentiableAt ℝ (deriv f) t
  speed : ∀ t, ‖deriv f t‖ ≤ a
  accel : ∀ t, ‖deriv (deriv f) t‖ ≤ b

namespace TwoRates
variable {f g : ℝ → Op E} {a b : ℝ} (F : TwoRates f a b) (G : TwoRates g a b)
include F G

theorem mul (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    TwoRates (fun t ↦ f t * g t) (2*a) (2*b+2*a^2) := by
  have h₁ t := (F.once t).hasDerivAt.fun_mul (G.once t).hasDerivAt
  have he : deriv (fun t ↦ f t*g t) = fun t ↦ deriv f t * g t + f t * deriv g t :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ t := ((F.twice t).hasDerivAt.fun_mul (G.once t).hasDerivAt).fun_add
    ((F.once t).hasDerivAt.fun_mul (G.twice t).hasDerivAt)
  refine ⟨fun t ↦ (h₁ t).differentiableAt,fun t ↦ by rw [he]; exact (h₂ t).differentiableAt,?_,?_⟩
  · intro t
    rw [(h₁ t).deriv,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (F.speed t)))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (G.speed t))))
  intro t
  have h : ‖deriv f t * deriv g t‖ ≤ a^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (F.speed t) (G.speed t) (norm_nonneg _)
      ((norm_nonneg _).trans (F.speed t)))
  rw [he,(h₂ t).deriv,show 2*b+2*a^2 = (b+a^2)+(a^2+b) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (F.accel t))) h))
    ((norm_add_le _ _).trans (add_le_add h ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (G.accel t))))))

theorem plus (A : Op E) : TwoRates (fun t ↦ A+(f t+g t)) (2*a) (2*b) := by
  have h₁ t := ((F.once t).hasDerivAt.fun_add (G.once t).hasDerivAt).const_add A
  have he : deriv (fun t ↦ A+(f t+g t)) = fun t ↦ deriv f t + deriv g t :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ t := (F.twice t).hasDerivAt.fun_add (G.twice t).hasDerivAt
  refine ⟨fun t ↦ (h₁ t).differentiableAt,fun t ↦ by rw [he]; exact (h₂ t).differentiableAt,?_,?_⟩
  · intro t
    rw [(h₁ t).deriv,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (F.speed _) (G.speed _))
  intro t
  rw [he,(h₂ t).deriv,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (F.accel _) (G.accel _))

end TwoRates
end Laughlin.Spin
