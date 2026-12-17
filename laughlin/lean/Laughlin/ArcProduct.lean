import Laughlin.ArcField

/-! # Local differentiation bounds on a product of two contractions -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : ℝ → Op E} {a b : ℝ} (F : Rates f a b) (G : Rates g a b)
include F G

theorem Rates.mul (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    Rates (fun t ↦ f t * g t) (2*a) (2*b+2*a^2) := by
  have h₁ t := (F.once t).hasDerivAt.fun_mul (G.once t).hasDerivAt
  have he : deriv (fun t ↦ f t*g t) = fun t ↦ deriv f t * g t + f t * deriv g t :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ t := ((F.twice t).hasDerivAt.fun_mul (G.once t).hasDerivAt).fun_add
    ((F.once t).hasDerivAt.fun_mul (G.twice t).hasDerivAt)
  refine ⟨fun t ↦ (h₁ t).differentiableAt,fun t ↦ by rw [he]; exact (h₂ t).differentiableAt,?_,?_⟩
  · intro t ht
    rw [(h₁ t).deriv,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (F.speed t ht)))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (G.speed t ht))))
  intro t ht
  have h : ‖deriv f t * deriv g t‖ ≤ a^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (F.speed t ht) (G.speed t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (F.speed t ht)))
  rw [he,(h₂ t).deriv,show 2*b+2*a^2 = (b+a^2)+(a^2+b) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (F.accel t ht))) h))
    ((norm_add_le _ _).trans (add_le_add h ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (G.accel t ht))))))

end Laughlin.Spin.Arc
