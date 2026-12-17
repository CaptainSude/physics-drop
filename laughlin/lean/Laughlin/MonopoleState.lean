import Laughlin.MonopoleKernel

/-! # The bosonic zero mode and its pointwise density -/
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

def density (x : SectionSpace n m) (a : Fin m → Point) := ‖x a‖^2

def ground (t : ℝ) (x : SectionSpace n m) := kernel t x ∧ ‖x‖ = 1

theorem norm_read {Y E : Type} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : Lp E 2 μ) :
    (∫ a, ‖x a‖^2 ∂μ) = ‖x‖^2 := by
  apply Complex.ofReal_injective
  have h : inner ℂ x x = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← h,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [Complex.ofReal_pow]
  exact (show inner ℂ (x a) (x a) = (‖x a‖:ℂ)^2 from inner_self_eq_norm_sq_to_K _).symm

theorem total (x : SectionSpace n m) :
    (∫ a, density x a ∂configMeasure law m) = ‖x‖^2 := norm_read x

theorem trial_readout (hn : 2 ≤ flux n m) (c : ℂ) :
    ∀ᵐ a ∂configMeasure law m, (c • trial R n m : SectionSpace n m) a =
      c • Ω B Globe.pole n m a := by
  filter_upwards [matched R hn,Lp.coeFn_smul c (trial R n m)] with a ha hb
  rw [hb,Pi.smul_apply,ha]

theorem symmetric (hn : 2 ≤ flux n m) (c : ℂ) :
    bosonic (c • trial R n m) := by
  intro e
  have h := trial_readout R hn c
  filter_upwards [h,(Six.equiv_reindex (ν := law) e).quasiMeasurePreserving.ae h] with a ha hb
  rw [ha,hb,(section_at Globe.pole D hn).some.symmetry a e]

theorem measured (hn : 2 ≤ flux n m) {c : ℂ} (he : x = c • trial R n m)
    (hx : ‖x‖ = 1) :
    density x =ᵐ[configMeasure law m]
      normalized (configMeasure law m) (Plasma.Z law Globe.chord n) := by
  subst x
  have h : ∀ᵐ a ∂configMeasure law m, density (c • trial R n m) a =
      ‖c‖^2 * Plasma.Z law Globe.chord n a := by
    filter_upwards [trial_readout R hn c] with a ha
    rw [density,ha,norm_smul,mul_pow,norm_state Globe.pole D hn]
  have hh := total (c • trial R n m)
  rw [integral_congr_ae h,integral_const_mul,hx,one_pow] at hh
  filter_upwards [h] with a ha
  rw [ha,Tracer.normalized,eq_div_iff (right_ne_zero_of_mul_eq_one hh),mul_right_comm,hh,one_mul]

end Laughlin.Occupied.Mobile
