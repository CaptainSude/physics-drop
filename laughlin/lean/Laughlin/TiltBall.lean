import Laughlin.TiltLower

/-! # Finding a point of positive density on a magnetic ball -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

namespace Insertion
variable (P : Insertion μ M) (Q : Insertion ν M)

omit [IsProbabilityMeasure μ] in
theorem difference_bound {Y Z : Ω → ℝ} (hY : TwoSided μ 4 a Y) (hZ : TwoSided μ 4 a Z)
    (ha : a+a ≤ M) (hf : Measurable f) (h : ∀ x, r-f x ≤ Y x - Z x) :
    Envelope μ M (fun x ↦ 2*(r-f x)) := by
  have he : Envelope μ a (fun x ↦ 4*Y x) := ⟨measurable_const.mul hY.meas,hY.pos,hY.plus⟩
  have hi : Envelope μ a (fun x ↦ -(4*Z x)) := ⟨(measurable_const.mul hZ.meas).neg,hZ.neg,hZ.minus⟩
  have hh : Envelope μ (a+a) (fun x ↦ 2*(r-f x)) := by
    apply he.either hi (measurable_const.mul (measurable_const.sub hf))
    intro x
    rcases le_total (Y x) (-Z x) with h₁|h₁
    · exact Or.inr (by linarith only [h x,h₁])
    exact Or.inl (by linarith only [h x,h₁])
  exact ⟨hh.meas,hh.int,hh.bound.trans ha⟩

/-- Y and Z are the centered potentials at half radius and full radius,
with a common smooth background subtracted. The observed count dominates
their bounded compactly supported difference after adding back r. -/
theorem ball {Y Z : Ω → ℝ} (hY : TwoSided μ 4 a Y) (hZ : TwoSided μ 4 a Z)
    (ha : a+a ≤ M) (hf : Test L b f) (h : ∀ x, r-f x ≤ Y x-Z x)
    (hc : 2*M^4 ≤ exp c) (hd : 0 < d) (hk : 0 < K) (hr : c+2*s*K*d^2 ≤ r)
    {X : Type*} [MeasurableSpace X] {ζ : Measure X} [IsFiniteMeasure ζ]
    (ρ : X → ℝ) (hi : Integrable ρ ζ) (hs : 0 < s)
    (hv : ζ.real Set.univ ≤ K*d^2) (hh : P.read f ≤ ∫ x, ρ x ∂ζ) :
    ∃ x, s ≤ ρ x := by
  have he := (P.count (difference_bound hY hZ ha hf.meas h)
    (P.finite_test hf.meas hf.bound) hc).trans hh
  by_contra! hn
  have hu := he.trans (integral_mono hi (integrable_const s) (fun x ↦ (hn x).le))
  rw [integral_const,smul_eq_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hv hs.le,hr,
    show 0 < s*K*d^2 by positivity]

end Insertion
end Laughlin.Swap

