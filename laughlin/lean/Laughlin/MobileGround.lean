import Laughlin.MonopoleState

/-! # The bosonic ground line in the full spherical model -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
  (R : Sphere.Angle ν)
local notation "B" => round.axes R
local notation "D" => round.regular R
variable [IsProbabilityMeasure ν]
  {x : SectionSpace n m} {t : ℝ}

/-- No angular variables, chart, or selected ground vector in the statement. -/
def Result (n m : ℕ) (t : ℝ) :=
  (∀ x : SectionSpace n m, domain x → 0 ≤ energy t x) ∧
  (∃ w : SectionSpace n m, bosonic w ∧ ground t w ∧
    (∀ x, kernel t x ↔ ∃ c : ℂ, x = c • w)) ∧
  (∀ x : SectionSpace n m, ground t x → bosonic x ∧
    density x =ᵐ[configMeasure law m]
      Tracer.normalized (configMeasure law m) (Plasma.Z law Globe.chord n))

theorem normalize (hx : x ≠ 0) :
    ∃ c : ℂ, ‖c • x‖ = 1 ∧ ∀ y : SectionSpace n m,
      (∃ z : ℂ, y = z • x) ↔ ∃ z : ℂ, y = z • (c • x) := by
  let c := (‖x‖:ℂ)⁻¹
  have h : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  refine ⟨c,?_,fun y ↦ ?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z/c,by rw [smul_smul,div_mul_cancel₀ _ h]⟩
  rintro ⟨z,rfl⟩
  exact ⟨z*c,smul_smul z c x⟩

include R in
theorem result (hn : 2 ≤ flux n m)
    (ht : 0 < t) : Result n m t := by
  obtain ⟨c,hc,he⟩ := normalize (never_zero R hn)
  refine ⟨fun _ _ ↦ energy_nonnegative ht.le _,
    ⟨_,symmetric R hn c,⟨any_scalar R hn ht c,hc⟩,fun y ↦ ?_⟩,?_⟩
  · rw [← he y]
    refine ⟨unique R hn ht,?_⟩
    rintro ⟨z,rfl⟩
    exact any_scalar R hn ht z
  rintro y ⟨hy,hu⟩
  obtain ⟨z,hy'⟩ := unique R hn ht hy
  exact ⟨hy'.symm ▸ symmetric R hn z,measured R hn hy' hu⟩

end Laughlin.Occupied.Mobile
