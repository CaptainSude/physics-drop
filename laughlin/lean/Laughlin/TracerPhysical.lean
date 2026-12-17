import Laughlin.TracerLines

/-! # Changing back to the physical unitary coordinates -/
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

include D in
theorem norm_state (hn : 2 ≤ flux n m) (A : Fin m → X) :
    ‖Ω B o n m A‖^2 = Plasma.Z μ d n A :=
  (section_at o D hn).some.weight A

include D in
theorem nonzero (hn : 2 ≤ flux n m) (A : Fin m → X) : Ω B o n m A ≠ 0 := by
  have hh := Plasma.Z_pos B.area n A
  rw [← norm_state o D hn A] at hh
  exact norm_ne_zero_iff.mp (fun e ↦ by simp [e] at hh)

include D in
theorem ray_at (hn : 2 ≤ flux n m) {p : Config m}
    (hp : Sphere.project B o ∘ p = A)
    (hd : Different d A) (v : Bath n m) (hv : K B o n m A v = 0) :
    ∃ c : ℂ, v = c • Ω B o n m A := by
  have he := every o D hn A
  have hx : Section B o A (Ω B o n m A) := exact B o he
  obtain ⟨w,_,_,_,_,_,_,hy⟩ := he
  have h₁ := hy _ (number v)
  have h₂ := hy _ (number (Ω B o n m A))
  rw [Submodule.starProjection_eq_self_iff.mpr
    (lift_zero B o (by unfold flux; omega) hp hd hv)] at h₁
  rw [Submodule.starProjection_eq_self_iff.mpr hx.1] at h₂
  let r := inner ℂ w (Ω B o n m A).val
  have hr : r ≠ 0 := fun e ↦ nonzero o D hn A (Subtype.ext
    (h₂.trans (by rw [show inner ℂ w _ = 0 from e,zero_smul]; rfl)))
  refine ⟨inner ℂ w v.val / r,Subtype.ext ?_⟩
  change v.val = _ • (Ω B o n m A).val
  change (Ω B o n m A).val = r • w at h₂
  rw [h₂,smul_smul,div_mul_cancel₀ _ hr]
  exact h₁

include o D in
theorem separates (hn : 2 ≤ flux n m)
    (x y : Bath n m) (h : Cut.chart _ n x.val = Cut.chart _ n y.val) : x = y := by
  suffices ∀ q, 2 ≤ q → ∀ x y : Fiber q n,
      Cut.chart _ n x.val = Cut.chart _ n y.val → x = y from
    this _ hn x y h
  intro q hq u v he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact Subtype.ext (Cut.injective o D (number u) (number v) he)

end Laughlin.Occupied.Mobile
