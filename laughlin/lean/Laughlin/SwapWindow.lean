import Laughlin.SwapTest

/-! # From reference readouts to bounds for arbitrary test sizes -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

theorem Test.unit (h : Test L a f) :
    ∃ g, Test L 1 g ∧ f = fun x ↦ a*g x := by
  by_cases ha : a = 0
  · refine ⟨fun _ ↦ 0,⟨measurable_const,zero_le_one,by simp,fun _ _ _ ↦ rfl⟩,?_⟩
    funext x; simpa [ha] using h.bound x
  have hp := lt_of_le_of_ne h.nn (Ne.symm ha)
  refine ⟨fun x ↦ a⁻¹*f x,?_,?_⟩
  · simpa only [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ ha] using h.scale a⁻¹
  funext x; rw [mul_inv_cancel_left₀ ha]

def Agrees (μ ν : Measure Ω) (L : Ω → Ω → Prop) (ε : ℝ) :=
  ∀ ⦃a f⦄, Test L a f → |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε*a

def Mix (μ : Measure Ω) (L R : Ω → Ω → Prop) (ε : ℝ) :=
  ∀ ⦃a b f g⦄, Test L a f → Test R b g →
    |(∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ)*(∫ x, g x ∂μ)| ≤ ε*a*b

structure Window (μ ν : Measure Ω) (L R : Ω → Ω → Prop) (ε : ℝ) : Prop where
  inside : ∀ x, L x x
  outside : ∀ x, R x x
  matchMean : Agrees μ ν L ε
  first : Mix μ L R ε
  second : Mix ν L R ε

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem agrees_of_unit (h : ∀ f, Test L 1 f → |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε) :
    Agrees μ ν L ε := by
  intro a f hf
  obtain ⟨g,hg,rfl⟩ := hf.unit
  rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg hf.nn,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h g hg) hf.nn

omit [IsProbabilityMeasure μ] in
theorem mix_of_unit (h : ∀ f g, Test L 1 f → Test R 1 g →
    |(∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ)*(∫ x, g x ∂μ)| ≤ ε) :
    Mix μ L R ε := by
  intro a b f g hf hg
  obtain ⟨u,hu,rfl⟩ := hf.unit
  obtain ⟨v,hv,rfl⟩ := hg.unit
  simp_rw [mul_mul_mul_comm a _ b,integral_const_mul]
  rw [mul_mul_mul_comm a _ b,← mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg hf.nn hg.nn)]
  rw [mul_assoc ε,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h u v hu hv) (mul_nonneg hf.nn hg.nn)

end Laughlin.Swap

