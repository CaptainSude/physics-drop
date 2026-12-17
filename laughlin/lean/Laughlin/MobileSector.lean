import Laughlin.MobileRealization

/-! # Moving a fixed-charge coordinate into the laboratory frame -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)
variable {F : Submodule ℝ (Space (q+1))}
  {u : Fin m → Pair} {w : Space (q+1)} (S : Jets.NumberSector F n m)
  (e : S.space = sector _ n) (i : S.iw = Complex.I • S.w)
  (L : Space (q+1) →ₗ[ℂ] Space (q+1))
  (inj : Function.Injective L)
  (num : ∀ x ∈ sector _ n, L x ∈ sector _ n)
  (zeroes : ∀ x ∈ Cut.zero u q, L x ∈ F)

include S e i L inj num zeroes in
theorem transport (hw : w ∈ Cut.zero u q) (hn : w ∈ sector _ n)
    (hl : L w = S.w) (hu : ‖w‖ = 1) :
    ∃ T : Jets.NumberSector (Cut.zero u q) n m,
      T.space = sector _ n ∧ T.w = w ∧ T.iw = Complex.I • w := by
  have h (x) (hx : x ∈ sector _ n) : L x ∈ S.space := e.symm ▸ num x hx
  refine ⟨{
    space := sector _ n
    chart := S.chart.comp (L.restrictScalars ℝ)
    injective := fun _ hx _ hy he ↦ inj (S.injective (h _ hx) (h _ hy) he)
    a := S.a
    constraints := ?_
    number := fun _ ↦ number_projection _
    w := w
    iw := Complex.I • w
    mem := hn
    imem := Cut.charge hn _
    at_w := by rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,hl,S.at_w]
    at_iw := fun y ↦ by rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,
      map_smul,hl,← i,S.at_iw]
    unit := hu
    iunit := by rw [norm_smul,hu,Complex.norm_I,one_mul]
    ortho := Cut.perp _
    complex := fun a ↦ Cut.neutral a _
  },rfl,rfl,rfl⟩
  intro x hx
  rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,← S.constraints _ (h x hx)]
  refine ⟨zeroes x,fun hx' ↦ ?_⟩
  obtain ⟨a,b,he⟩ := S.unique (h x hx) hx'
  have he' : x = (a + b * Complex.I : ℂ) • w := by
    apply inj
    rw [map_smul,hl,he,i,add_smul,mul_smul]
    simp only [Complex.coe_smul]
  rw [he']
  exact Cut.neutral hw _

end Laughlin.Occupied.Mobile
