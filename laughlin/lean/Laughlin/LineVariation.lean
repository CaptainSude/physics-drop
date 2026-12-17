import Laughlin.PolynomialJet
import Laughlin.Family

/-!
# A uniform first derivative from the weight comparison

Use the unnormalized holomorphic frame in the coordinate w = ℓ z
centered at a tracer. The spinor denominator is bounded on the unit
circle in z, and every softened pair distance changes by a bounded
factor there. This works through an exact collision.
-/
noncomputable section
open Real Finset MeasureTheory
namespace Laughlin.Motion
open Tracer

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ D : ℝ}
  {A B : Fin m → X} {W : (Fin m → X) → ℝ}

def lineCost (m : ℕ) (D : ℝ) := √(exp 1 * (D * exp (m*((m:ℝ)*2)) * D))

theorem lineCost_nn (m D) : 0 ≤ lineCost m D := sqrt_nonneg _

structure Weight (d : X → X → ℝ) (m N : ℕ) (ℓ D : ℝ) (W : (Fin m → X) → ℝ) : Prop where
  electrons : 1 ≤ N
  positive : 0 < ℓ
  magnetic : (N:ℝ)*ℓ^2 = 1
  constant : 1 ≤ D
  upper : ∀ A, W A ≤ D * weight (soften (matrix d A) ℓ)
  lower : ∀ A, weight (soften (matrix d A) ℓ) ≤ D * W A

namespace Weight
variable (H : Weight d m N ℓ D W)
include H

theorem pos (A) : 0 < W A :=
  pos_of_mul_pos_right ((weight_pos _).trans_le (H.lower A)) (zero_le_one.trans H.constant)

theorem metricFactor : (1+ℓ^2)^N ≤ exp 1 := by
  have hh := add_one_le_exp (ℓ^2)
  rw [add_comm] at hh
  exact (pow_le_pow_left₀ (by positivity) hh N).trans
    (le_of_eq (by rw [← exp_nat_mul,H.magnetic]))

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

omit H in
private theorem soft_ratio (hl : 0 < ℓ) (h : Nearby d ℓ A B) :
    weight (soften (matrix d B) ℓ) ≤ exp (m*((m:ℝ)*2)) * weight (soften (matrix d A) ℓ) := by
  have edge (i j) : |log (soften (matrix d A) ℓ i j) -
      log (soften (matrix d B) ℓ i j)| ≤ 2 := by
    by_cases hij : i = j
    · simp [hij,soften]
    rw [soften,if_neg hij,matrix,if_neg hij,soften,if_neg hij,matrix,if_neg hij]
    have hu : Nearby d (1*ℓ) A B := by rwa [one_mul]
    apply Plasma.log_bound (le_add_of_nonneg_left ((G.area _).nn _))
      (le_add_of_nonneg_left ((G.area _).nn _)) hl (by norm_num)
    rw [abs_le]
    constructor <;> linarith only [Plasma.distortion G hu i j,Plasma.distortion G (hu.symm G) i j]
  have hs := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ)
    (fun j _ ↦ (le_abs_self _).trans (edge i j)))
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [weight,weight,← exp_add]
  exact exp_le_exp.mpr (by linarith [show 0 ≤ (m:ℝ)*(m*2) by positivity])

theorem nearby (h : Nearby d ℓ A B) :
    (1+ℓ^2)^N * W B ≤ lineCost m D ^ 2 * W A := by
  have hd := zero_le_one.trans H.constant
  calc
    _ ≤ exp 1 * (D * (exp (m*((m:ℝ)*2)) * (D*W A))) := by
      apply mul_le_mul H.metricFactor _ (H.pos _).le (exp_pos _).le
      exact (H.upper _).trans (mul_le_mul_of_nonneg_left ((soft_ratio G H.positive h).trans
        (mul_le_mul_of_nonneg_left (H.lower _) (exp_pos _).le)) hd)
    _ = _ := by rw [lineCost,sq_sqrt (by positivity)]; ring

end Weight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A local section in a centered chart, rescaled by one magnetic length.
The two norm identities are just evaluation in unit spinors. -/
structure ChartAt (d : X → X → ℝ) (A : Fin m → X)
    (N : ℕ) (ℓ : ℝ) (W : (Fin m → X) → ℝ) (v : ℕ → V) where
  ring : ℂ → Fin m → X
  displacement : ∀ z, ‖z‖ = 1 → Nearby d ℓ A (ring z)
  center : ‖v 0‖^2 = W A
  radius : ∀ z, ‖z‖ = 1 → ‖poly N v z‖^2 = (1+ℓ^2)^N * W (ring z)

variable [MeasurableSpace X] {μ : Measure X} {v : ℕ → V}

theorem ChartAt.first (J : ChartAt d A N ℓ W v) (H : Weight d m N ℓ D W) (G : SphereArea μ d) :
    ‖v 1‖ ≤ lineCost m D * ‖v 0‖ := by
  apply first_bound H.electrons
  intro z hz
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (lineCost_nn ..) (norm_nonneg _))).mp
  rw [mul_pow,J.center,J.radius z hz]
  exact H.nearby G (J.displacement z hz)

theorem from_family [IsProbabilityMeasure μ] {n : ℕ → ℕ} (F : Plasma.Family μ d n m) (k) :
    Weight d m (n k) (exp (-F.L k)) F.constant (F.W k) :=
  ⟨Nat.one_le_iff_ne_zero.mpr (F.system k).electrons,(F.system k).length,(F.system k).magnetic,
    F.magnetic.constant,F.magnetic.upper k,F.magnetic.lower k⟩

end Laughlin.Motion

