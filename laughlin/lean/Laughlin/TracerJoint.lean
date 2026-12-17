import Laughlin.TracerPhysical

/-! # Uniqueness of the joint zero mode without a regularity assumption on its scalar -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B}
  (D : Regular B)
open Tracer
variable {v : (Fin m → X) → Bath n m}

theorem rigid (hn : 2 ≤ flux n m)
    (hl : LowestSection o D n m v)
    (hv : ∀ᵐ a ∂configMeasure μ m, K B o n m a (v a) = 0) :
    ∃ c : ℂ, ∀ᵐ a ∂configMeasure μ m, v a = c • Ω B o n m a := by
  obtain ⟨U,hu,he⟩ := hl
  have hg : ∀ᵐ a ∂configMeasure μ m, ∀ x,
      factorAt (flux n m) n (coords D o a) * Cut.chart _ n (Ω B o n m a).val x =
        wave (coords D o a) x := by
    filter_upwards [recovery D o m] with a ha
    exact chart_rule B o ha _ (exact B o (every o D hn a))
  have ha : ∀ᵐ a ∂configMeasure μ m,
      ∃ c : ℂ, ∀ x, U (coords D o a) x = c * wave (coords D o a) x := by
    filter_upwards [distinct (B := B) m,hv,he,hg,recovery D o m] with a hd hv' he' hg' hp
    obtain ⟨c,hc⟩ := ray_at o D hn hp hd _ hv'
    refine ⟨c,fun x ↦ ?_⟩
    rw [← he',← hg',hc,Submodule.coe_smul_of_tower,Cut.chart_scale,mul_left_comm]
  obtain ⟨c,hc,_⟩ := global_scalar D o hu ha
  refine ⟨c,?_⟩
  filter_upwards [he,hg] with a he' hg'
  apply separates o D hn
  funext x
  apply mul_left_cancel₀ (factor_ne (q := flux n m) (n := n) (coords D o a))
  rw [he',hc,← hg',Submodule.coe_smul_of_tower,Cut.chart_scale,mul_left_comm]

end Laughlin.Occupied.Mobile
