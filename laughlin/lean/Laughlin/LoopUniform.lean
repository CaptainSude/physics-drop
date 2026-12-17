import Laughlin.LoopLaw

/-! # A common error for every instantaneous section on the path -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
open Transport Transport.Assembly
open scoped RealInnerProductSpace
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R} {C : Affine μ d}
  {K δ ε : ℝ}

theorem Loop.control [NeZero m] (P : Loop z) (S : Systems B m) (O : Pointed B C)
    (hk : 1 ≤ K) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop, Control C z N K (D*exp (-c*√N)) := by
  obtain ⟨δ,hδ,hs,hsep⟩ := P.common B C
  obtain ⟨u,hu⟩ := (activation hk zero_lt_one m).exists
  obtain ⟨A,hA,hz⟩ := P.bounded
  obtain ⟨U,c,M,hU,hc,hM,he⟩ := S.berry O
  let d₀ := c*(δ/100)
  have hd : 0 < d₀ := by unfold d₀; positivity
  refine ⟨d₀/2,M*A*powerCost d₀ 1,half_pos hd,mul_pos (mul_pos hM hA)
    (powerCost_pos hd _),?_⟩
  have hv := growing_radius.eventually (eventually_ge_atTop (u/δ))
  have hw := growing_radius.eventually (eventually_ge_atTop (U/(δ/100)))
  filter_upwards [he,hv,hw] with N hN h₁ h₂
  refine ⟨⟨u,hu,along hsep ((div_le_iff₀ hδ).mp h₁)⟩,?_⟩
  intro E _ _ _ V J F hF hj t ht
  have hr : U ≤ δ/100*√N := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < δ/100)).mp h₂
  have hv' : 100*(δ/100*√N) ≤ √N := by
    linarith only [mul_le_mul_of_nonneg_right hs (sqrt_nonneg (N:ℝ))]
  have hf := hN _ hr hv' (z t) (scaled B (hsep t ht) N) F hF hj (speed z t)
  apply hf.trans
  rw [show -c*(δ/100*√N) = -d₀*√N by unfold d₀; ring,
    mul_assoc (M * ∑ i, ‖speed z t i‖),mul_comm (√N),mul_assoc (M*A)]
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hz t ht) hM.le) _ (by positivity) (by positivity)
  simpa only [pow_one] using reserve hd (sqrt_nonneg (N:ℝ)) le_rfl 1

end Laughlin.Braid
