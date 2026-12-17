import Laughlin.NormalizedRotation

/-! # The Berry integral along the two semicircles -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Chart.Group
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E} {S : Section V J n 2}
  {f : ℝ → ℝ}
variable {r b : ℝ} {p v : ℝ → Config 2}
variable [FiniteDimensional ℝ E]

theorem linear_rate (S : Section V J n 2) (a v : Config 2) (r : ℝ) :
    S.connection a (r • v) = r * S.connection a v := by
  have he : S.rate a (r • v) = r • S.rate a v := by
    apply S.faithful
    intro x
    rw [Section.rate,Section.rate,map_smul,S.evaluate (straight_velocity _ _ _),
      S.evaluate (straight_velocity _ _ _),straight_zero,straight_zero]
    simp only [dwave,dhole,Pi.smul_apply,Complex.real_smul,← mul_neg,
      mul_left_comm _ (r:ℂ),← mul_sum]
  rw [Section.connection,he,Submodule.coe_smul_of_tower,real_inner_smul_right,
    Section.connection]
  ring

theorem pair_speed (r t : ℝ) :
    Braid.exchangeV r t = π • Chart.rotate (pair (Braid.circle r π t)) := by
  funext i
  fin_cases i <;> simp [Braid.exchangeV,Braid.velocity,Chart.rotate,pair,Complex.real_smul,
    mul_assoc]

theorem Identification.exchange (H : Identification S t f)
    (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (hr : 0 ≤ r) (hs : r^2 = s*t)
    (hf : DifferentiableAt ℝ f s) :
    rotation S (Braid.exchange r) = -π*correction f s := by
  have he (u) : rate S (Braid.exchange r) u = -π*correction f s := by
    rw [rate_eq S skew (Braid.exchange_deriv _ _),pair_speed,linear_rate]
    change π * S.connection (pair _) _ = _
    rw [H.angle skew (by rw [Braid.circle_norm hr,hs]) hf]
    ring
  simp [rotation,he]

theorem angle_round [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (O : Pointed B C) (D : Chart.Isometry C S)
    (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (hs : 0 ≤ s) :
    rotation S (Braid.exchange (radius n s)) / π + smoothTerm n (radius n s) =
      roundAngle n s := by
  rw [(spin_id O D).exchange (r := radius n s) skew (sqrt_nonneg _) (radius_sq n hs)
    (radial_analytic ..).differentiableAt,roundAngle]
  have := pi_pos
  field_simp
  ring

def flatRadius (s : ℝ) := √(s*(3/4))

theorem angle_flat (D : FlatNorm S) (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (hs : 0 ≤ s) :
    rotation S (Braid.exchange (flatRadius s)) / π + s/2 =
      s/2 - correction (curves gaussian n) s := by
  rw [flatRadius,(flat_id D).exchange skew (sqrt_nonneg _) (sq_sqrt (by positivity))
    (radial_analytic ..).differentiableAt]
  have := pi_pos
  field_simp
  ring

end Laughlin.Split
