import Laughlin.SourceDistance
import Laughlin.SourceOperator
import Laughlin.StandardExchange

/-! # The squared-operator inequality implies the bulk gap -/
noncomputable section
namespace Laughlin.Occupied.Source
open Finset Real
open scoped RealInnerProductSpace
variable {n q i b : ℕ}
open Filter

def bound (γ : ℝ) (q : ℕ) := ∀ x, γ * ⟪x,operator q x⟫ ≤ ⟪x,operator q (operator q x)⟫

/-- Theorem 2.2 of OpenAI, Uniform stability of the spherical Laughlin gap.
The only part used below is (2.9) with γ = 1/25. -/
def unperturbed : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 4616733319001 / 10^14 →
    ∀ᶠ q : ℕ in atTop, bound γ q

theorem transfer (h : bound (1/25) q) : Gap q := by
  intro x
  rw [← expectation]
  exact distance ((operator q).restrictScalars ℝ).toLinearMap (Z q) symmetric nonneg ker h x

theorem bulk_of_unperturbed (h : unperturbed) : BulkGap := by
  filter_upwards [h (1/25) (by norm_num) (by norm_num)] with q hq
  exact transfer hq

end Laughlin.Occupied.Source
