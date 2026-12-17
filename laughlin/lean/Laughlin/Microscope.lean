import Laughlin.Sector
import Laughlin.Screening

/-!
# Linking the spectrum to the plasma

The predicates for the allowed observations specify which local, number-
preserving observables enter the problem, including their density prefactors.
The locality data concern graded commutators of time-filtered local observables
and the normal-ordering correction. They do not bound densities, connected
correlations, or their response to moving holes.
-/

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory
namespace Laughlin
variable {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  {n m : ℕ} {K : ℝ} {s : Scale}

/-- Spectral resolutions for the two Hamiltonians. α and β are allowed to
have different cardinalities. The sector has exactly n electrons. -/
structure Lab (E α β : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
    (n m : ℕ) (K : ℝ) where
  M : Electronic E (Fin m) K
  free : Resolution α M.H M.Z
  pinned : Resolution β (M.energy Finset.univ) (M.survivors Finset.univ)
  sector : Sector (M.survivors Finset.univ) n m
  moving : ℝ → ℝ → (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop
  pairs : ℝ → (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → ℝ → Prop
  hermitian : ∀ d v O W, moving d v O W → ∀ x, ⟪sector.w, W x⟫ = ⟪W sector.w, x⟫
  number : ∀ d A B p, pairs d A B p → B sector.w ∈ sector.space
  real_obs : ∀ d A B p, pairs d A B p → ⟪sector.iw, B sector.w⟫ = 0

namespace Lab
variable (L : Lab E α β n m K)

/-- The measurements themselves, before any estimates. -/
def tests : Tests where
  response d v x := ∃ O W u, L.moving d v O W ∧ L.pinned.Variation L.sector.w W u ∧
    x = ⟪u, O L.sector.w⟫ + ⟪L.sector.w, O u⟫
  correlation d x := ∃ A B p, L.pairs d A B p ∧
    x = p - ⟪L.sector.w, A L.sector.w⟫ * ⟪L.sector.w, B L.sector.w⟫

/-- Matrix-element form of the three external smooth-filter estimates.
Only values of the frequency multipliers outside their open transition
intervals are prescribed. At a given separation, δ includes the tail of
the transfer estimates after reserving six powers of distance. -/
structure Locality (s : Scale) where
  lo : ℝ → ℝ
  lo₀ : lo 0 = 1
  loPos : ∀ t, (25:ℝ)⁻¹ ≤ t → lo t = 0
  graded : ∀ i j, i ≠ j → ∀ y ∈ L.M.Z,
    ‖L.M.C i (L.free.transfer lo (L.M.create j) y) +
      L.free.transfer lo (L.M.create j) (L.M.C i y)‖ ≤ Electronic.tolerance K m * ‖y‖
  odd : ℝ → ℝ
  odd₀ : odd 0 = 0
  oddPos : ∀ t, Electronic.threshold K m ≤ t → odd t = t⁻¹
  oddNeg : ∀ t, Electronic.threshold K m ≤ t → odd (-t) = -t⁻¹
  drive : ∀ d v O W, L.moving d v O W →
    |⟪L.sector.w, O (L.pinned.transfer odd W L.sector.w) -
      L.pinned.transfer odd W (O L.sector.w)⟫| * d^6 ≤ s.δ * v
  up : ℝ → ℝ
  upPos : ∀ t, Electronic.threshold K m ≤ t → up t * t = 1
  upNeg : ∀ t, Electronic.threshold K m ≤ t → up (-t) = 0
  density : ∀ d A B p, L.pairs d A B p →
    (|p - ⟪L.sector.w, A (B L.sector.w)⟫| +
      |⟪L.sector.w, A (L.pinned.transfer up (L.pinned.deriv B) L.sector.w) -
        L.pinned.transfer up (L.pinned.deriv B) (A L.sector.w)⟫|) * d^4 ≤ s.δ

variable {L}

namespace Locality
variable (loc : L.Locality s)
include loc

theorem mixed : L.M.Mixed Finset.univ (Electronic.tolerance K m) :=
  L.M.mixed_of_filter L.free loc.lo₀ loc.loPos (fun i _ j _ ↦ loc.graded i j)

theorem mixed' : L.M.Mixed Finset.univ
    (Electronic.tolerance K (Finset.univ : Finset (Fin m)).card) := by
  simpa using loc.mixed

theorem gap : L.pinned.band (Electronic.threshold K m) := by
  simpa using L.M.pinned_band L.pinned loc.mixed'

/-- This is where the one-pin gap, canonical relations, and the three
locality estimates are used together. -/
theorem decay : L.tests.Decay s := by
  constructor
  · rintro d v z ⟨O, W, u, hm, hu, rfl⟩
    rw [L.pinned.response loc.gap (Electronic.threshold_pos L.M.one_le) L.sector.ground
      O W (L.hermitian _ _ _ _ hm) hu loc.odd₀ loc.oddPos loc.oddNeg, abs_neg]
    exact loc.drive _ _ _ _ hm
  · rintro d x ⟨A, B, p, hp, rfl⟩
    have hl := L.sector.line (L.number _ _ _ _ hp) (L.real_obs _ _ _ _ hp)
    have he := L.pinned.factorial_bound loc.gap L.sector.ground A B hl loc.upPos loc.upNeg
      (pair := p) le_rfl le_rfl
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ d^4)).trans
      (loc.density _ _ _ _ hp)

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {V : Measure X}
  {ν : Measure Θ} [IsFiniteMeasure V] [IsProbabilityMeasure ν]
  {G : Surface V Θ s m} {P : Gas G L.tests}

/-- The microscopic screening implication, simultaneously with the form gap
and the unique complex ground line in the n-electron sector. -/
theorem microscopic (C : Circles P ν) (small : s.e 9 ≤ 1/16) :
    (∀ u, defect (L.M.survivors Finset.univ) u ^ 2 ≤
      25 * Electronic.cost K m ^ 2 * L.M.energy Finset.univ u) ∧
    (∀ u ∈ L.sector.space, L.M.energy Finset.univ u = 0 →
      ∃ r t : ℝ, u = r • L.sector.w + t • L.sector.iw) ∧ Screening P ν := by
  refine ⟨?_, ?_, C.screening loc.decay small⟩
  · simpa using L.M.gap loc.mixed'
  · exact fun u hu hz ↦ L.sector.unique hu ((L.M.energy_zero_iff _ _).mp hz)

end Locality
end Lab
end Laughlin
