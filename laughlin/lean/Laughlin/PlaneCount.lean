import Laughlin.WardSources

/-! # From regularized-potential data to a dense supply of good points -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

open Metric
variable {H : ℂ → ℂ} {M : ℝ}

open Swap

/-- The deterministic mass r comes from the constant background density.
The count f is allowed to be capped outside the particle-number sector. -/
structure BallData (ρ : ℂ → ℝ) (z : ℂ) (h s : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  M : ℝ
  X : Insertion ν M
  Y : Ω → ℝ
  Z : Ω → ℝ
  a : ℝ
  scale₁ : TwoSided ν 4 a Y
  scale₂ : TwoSided ν 4 a Z
  coeff : a+a ≤ M
  f : Ω → ℝ
  b : ℝ
  test : Test (· = ·) b f
  r : ℝ
  mollify : ∀ x, r-f x ≤ Y x-Z x
  c : ℝ
  moment : 2*M^4 ≤ exp c
  K : ℝ
  pos : 0 < K
  room : c+2*s*K*h^2 ≤ r
  area : Measure (closedBall z h)
  [finite : IsFiniteMeasure area]
  volume : area.real Set.univ ≤ K*h^2
  int : Integrable (fun w : closedBall z h ↦ ρ w) area
  density : X.read f ≤ ∫ w : closedBall z h, ρ w ∂area

attribute [local instance] BallData.space BallData.prob BallData.finite

theorem BallData.point (D : BallData ρ z h s) (hh : 0 < h) (hs : 0 < s) :
    ∃ w ∈ closedBall z h, s ≤ ρ w := by
  obtain ⟨w,hw⟩ := D.X.ball D.scale₁ D.scale₂ D.coeff D.test D.mollify
    D.moment hh D.pos D.room (fun w : closedBall z h ↦ ρ w) D.int hs D.volume D.density
  exact ⟨w,w.property,hw⟩

end Laughlin.Plane

