import Laughlin.WardRemainder

/-! # Eliminating the external potential -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

namespace Ward
variable {A X B D E G H I K U : ℂ}

theorem eliminate (empty : D = U*X + 3*G)
    (insert : E = (U+3*K)*B + 3*H) :
    X^2*(A*K+I) =
      ((3:ℂ)⁻¹*(X*(E-A*D)) - ((3:ℂ)⁻¹*D + X*K)*(B-A*X)) -
      (X*H-B*G-X^2*I) := by
  rw [empty,insert]
  ring

theorem balance (empty : D = U*X + 3*G)
    (insert : E = (U+3*K)*B + 3*H)
    (h₁ : Tiny P 28 (E-A*D)) (h₂ : Tiny P 61 (B-A*X))
    (h₃ : Tiny P 13 (X*H-B*G-X^2*I))
    (hx : ‖X‖ ≤ 1) (hl : 1 ≤ P.B*‖X^2‖)
    (hd : ‖D‖ ≤ P.B) (hk : ‖K‖ ≤ P.B) :
    Tiny P 10 (A*K+I) := by
  have hi : ‖(3:ℂ)⁻¹‖ ≤ 1 := by norm_num
  have he : Tiny P 28 ((3:ℂ)⁻¹*(X*(E-A*D))) := (h₁.contract hx).contract hi
  have hh := (h₂.left hd).contract hi
  have hf := (h₂.left hk).contract hx
  have hj : Tiny P 59 (((3:ℂ)⁻¹*D+X*K)*(B-A*X)) := by
    rw [add_mul,mul_assoc,mul_assoc]
    exact hh.add hf
  apply Tiny.cancel (v := X^2) _ hl
  rw [eliminate empty insert]
  exact ((he.weaker (by decide : 13 ≤ 28)).sub (hj.weaker (by decide : 13 ≤ 59))).sub
    (h₃.weaker (by decide : 12 ≤ 13))

end Ward
end Laughlin.Plane

