import Laughlin.TracerEverywhere

/-! # Removing the unitary chart factor of the degree-N monopole -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

def factorAt (q n : ℕ) (p : Config m) :=
  (∏ i, (normFactor (p i) : ℂ))^n * coefficient q n

theorem factor_ne (p : Config m) : factorAt q n p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.mpr fun _ _ ↦
    Complex.ofReal_ne_zero.mpr (Stereo.positive _).ne')) (coefficient_ne _ _)

theorem scaled_factors (p : Config m) (r : Pair) :
    factors (sites p) r = (∏ i, (normFactor (p i) : ℂ)) * factors (Cut.projective B o p) r := by
  rw [factors,factors,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have ht : sites p i = (normFactor (p i) : ℂ) • Cut.projective B o p i := by
    rw [sites,site_val,scale_ray B o]
    rfl
  rw [ht]
  simpa using cross_scale (normFactor (p i) : ℂ) (1:ℂ) (Cut.projective B o p i) r

theorem scaled_pins (p : Config m) (x : Config n) :
    (∏ i, (normFactor (p i) : ℂ))^n *
      exteriorWave (Cut.projective B o p) (sites x) = wave p x := by
  rw [← affine_wave]
  simp_rw [exteriorWave,scaled_factors B o p,prod_mul_distrib,prod_const,card_fin]
  ring

theorem chart_rule {p : Config m} (h : Sphere.project B o ∘ p = A)
    (v : Fiber q n) (hv : Section B o A v) (x : Config n) :
    factorAt q n p * Cut.chart q n v.val x = wave p x := by
  subst A
  rw [factorAt,mul_assoc,← affine_sample,hv.2]
  exact scaled_pins B o p x

variable {B} [IsProbabilityMeasure μ] (D : Regular B)

def LowestSection (n m : ℕ) (v : (Fin m → X) → Bath n m) :=
  ∃ U : Config m → Config n → ℂ, Lowest U ∧
    ∀ᵐ a ∂Tracer.configMeasure μ m, ∀ x,
      factorAt (flux n m) n (coords D o a) * Cut.chart _ n (v a).val x = U (coords D o a) x

end Laughlin.Occupied.Mobile
