import Laughlin.PowerRows

/-! # Polarization turns row invariance into exact commutation with the interaction -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
namespace Turn
variable (A : Turn)

theorem polarization {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (D : G →L[ℝ] G) (h : ∀ x y, inner ℝ x (D y) = inner ℝ (D x) y)
    (e : G ≃ₗᵢ[ℝ] G) (he : ∀ x, inner ℝ (e x) (D (e x)) = inner ℝ x (D x)) (x : G) :
    e (D x) = D (e x) := by
  have h₁ (a b : G) : inner ℝ b (D a) = inner ℝ a (D b) := by
    rw [real_inner_comm,← h]
  apply ext_inner_left ℝ
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [e.inner_map_map]
  have ht := he (y+x)
  simp only [map_add,inner_add_left,inner_add_right] at ht
  linarith only [ht,he x,he y,h₁ x y,h₁ (e x) (e y)]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem bulk (x : Space (k+2+1)) :
    (A.power (k+2)).real ((system B o k).interaction x) =
      (system B o k).interaction ((A.power (k+2)).real x) := by
  refine polarization _ (system B o k).selfadjoint _ (fun y ↦ ?_) x
  change (system B o k).energy (A.Γ (k+2) y) = (system B o k).energy y
  rw [energy,energy,H_invariant]

end Turn
end Laughlin.Occupied
