import Laughlin.PairDerivative
import Laughlin.Doubling
import Laughlin.Microscope

/-!
# The microscopic data used in the tracer comparison

A cell is required only where the magnetic separation exceeds a fixed
onset R. The estimate for the filter transfers is needed with one fixed
large power. There is no input about the normalization at different lists,
and no pinning or spectral input at coincident positions.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped ENNReal
namespace Laughlin.Tracer.Plasma

/-- Numerical bounds for the bare geometry and the filter remainder.
The powers 48 and 30 are only bookkeeping choices. -/
structure DecayBudget (R : ℝ) where
  B : ℝ
  C : ℝ
  positive : 0 < B
  nonnegative : 0 ≤ C
  onset : 1 ≤ R
  small : B^9 * C / R^30 ≤ 1/16

def DecayBudget.coeff {R : ℝ} (Q : DecayBudget R) := Q.B^23 * Q.C

theorem DecayBudget.coeff_nn {R : ℝ} (Q : DecayBudget R) : 0 ≤ Q.coeff :=
  mul_nonneg (pow_nonneg Q.positive.le _) Q.nonnegative

structure Controlled (s : Scale) {R : ℝ} (Q : DecayBudget R) (u : ℝ) : Prop where
  active : R ≤ u
  geometry : s.B ≤ Q.B*u^2
  filters : s.δ ≤ Q.C/u^48

namespace Controlled
variable {s : Scale} {R u : ℝ} {Q : DecayBudget R} (H : Controlled s Q u)
include H

theorem small : s.e 9 ≤ 1/16 := by
  have hr := zero_lt_one.trans_le Q.onset
  have hu := hr.trans_le H.active
  calc
    _ ≤ (Q.B*u^2)^9 * (Q.C/u^48) :=
      mul_le_mul (pow_le_pow_left₀ s.pos.le H.geometry 9) H.filters s.nonneg
        (pow_nonneg (s.pos.le.trans H.geometry) _)
    _ = Q.B^9 * Q.C / u^30 := by field_simp
    _ ≤ Q.B^9 * Q.C / R^30 :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg Q.positive.le _) Q.nonnegative)
        (by positivity) (pow_le_pow_left₀ hr.le H.active _)
    _ ≤ _ := Q.small

theorem residual : s.e 23 ≤ Q.coeff / u^2 := by
  have hu := (zero_lt_one.trans_le Q.onset).trans_le H.active
  calc
    _ ≤ (Q.B*u^2)^23 * (Q.C/u^48) :=
      mul_le_mul (pow_le_pow_left₀ s.pos.le H.geometry 23) H.filters s.nonneg
        (pow_nonneg (s.pos.le.trans H.geometry) _)
    _ = _ := by unfold DecayBudget.coeff; field_simp

end Controlled

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m N : ℕ}
  {R ℓ r : ℝ} {Q : DecayBudget R} {A : Fin m → X}

structure Cell (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Fin m → X)
    {R : ℝ} (Q : DecayBudget R) (u : ℝ) where
  E : Type
  α : Type
  β : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [finA : Fintype α]
  [finB : Fintype β]
  [zeroA : Zero α]
  [zeroB : Zero β]
  K : ℝ
  L : Lab E α β N m K
  s : Scale
  bounds : Controlled s Q u
  loc : L.Locality s
  Θ : Type
  [measΘ : MeasurableSpace Θ]
  ν : Measure Θ
  [prob : IsProbabilityMeasure ν]
  surface : Surface (volumeN μ N) Θ s m
  cap_area : ∑ i, (volumeN μ N).real (surface.cap i) ≤ Q.B*u^2
  P : Gas surface L.tests
  density : Marginal μ d A N P.ρ
  circles : Circles P ν

attribute [local instance] Cell.measΘ Cell.normed Cell.inner Cell.finite Cell.finA Cell.finB
  Cell.zeroA Cell.zeroB Cell.prob

namespace Cell
variable {u : ℝ} (Y : Cell μ d N A Q u)

/-- The kinematic requirement on probes. The field of a uniform sphere
and the circular means are part of Probe. The equalities below are just
for derivatives of individual squared chord factors. -/
def Directions (paths : Routes d) (ℓ : ℝ) : Prop :=
  ∀ (i : Fin m) γ v, paths.motion γ v → ∀ t, γ t = A i →
    ∃ (p : Probe Y.surface Y.ν) (w D : ℝ) (q : ℝ → X → ℝ),
      Variation d γ q D ∧ |w| ≤ v/ℓ ∧ (∀ x, q t x = w*p.k x) ∧
        p.c i = 0 ∧ ∀ j, j ≠ i → p.c j = p.k (A j)

variable [IsProbabilityMeasure μ]

theorem screened : Screening Y.P Y.ν :=
  (Y.loc.microscopic Y.circles Y.bounds.small).2.2

theorem dev_mass :
    (∫ x, |Y.P.dev x| ∂volumeN μ N) ≤ 8*(Q.B*u^2)+1 :=
  deviation Y.P Y.loc.decay Y.bounds.small Y.cap_area

include Y in
theorem potential_change {V : ℝ} {B : Fin m → X} (geo : SphereArea μ d)
    (h : Nearby d (V*ℓ) B A) (hv : 0 ≤ V) (hl : 0 < ℓ) (hl' : ℓ ≤ 1)
    (hN : N*ℓ^2 = 1) :
    log (Z μ d N A) ≤ log (Z μ d N B) + 4*m*V*((8*(Q.B*u^2)+1)+16) :=
  compare_below geo Y.P Y.density h hv hl hl' hN Y.dev_mass

end Cell

/-- Data for one electron number. All spatial hypotheses are restricted to
well separated configurations. In particular the full law of the tracers
on the collision region has to be deduced separately. -/
structure Input (μ : Measure X) (d : X → X → ℝ) (N m : ℕ) (ℓ b : ℝ)
    {R : ℝ} (Q : DecayBudget R) where
  geo : SphereArea μ d
  rings : Rings d
  paths : Routes d
  magnetic : (N:ℝ)*ℓ^2 = 1
  length : 0 < ℓ
  below : R*ℓ ≤ b
  cells : ∀ r, R*ℓ ≤ r → r ≤ b → ∀ A : Fin m → X, Apart d r A →
    ∃ Y : Cell μ d N A Q (r/ℓ), Y.Directions paths ℓ

end Laughlin.Tracer.Plasma

