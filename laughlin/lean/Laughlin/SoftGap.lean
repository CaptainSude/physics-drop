import Laughlin.Release
import Laughlin.PointPins

/-!
# The ordinary point-pin Hamiltonian away from a collision tube

Lift the one-body estimate by the reduced density matrix. The only
many-body input beyond the jet-gap data is the defining trace formula
for two observables in the same state.
-/
noncomputable section
namespace Laughlin.Jets
open MeasureTheory Real Finset Tracer

variable {X E Y H Z : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {m N : ℕ} {K R ℓ ε : ℝ} {d : X → X → ℝ} {A : Fin m → X}
  {T : E →ₗ[ℝ] Y} {D : (Fin m → X) → E →ₗ[ℝ] Y}

/-- The vectors v in the trace formula can be the columns of a square
root of the unnormalised one-electron reduced density matrix. -/
structure Ordinary (d : X → X → ℝ) (N : ℕ) (A : Fin m → X) (L : Lift μ m T H Z) where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  one : Evaluation V (Chart.flux N m) d A
  point : H → ℝ
  trace : ∀ x, ∃ k : ℕ, ∃ v : Fin k → V, L.occ.jet L.p x = ∑ i, one.projection (v i) ∧
    point x = ∑ i, one.pin (v i)

attribute [local instance] Ordinary.normed Ordinary.inner Ordinary.finite

def loss (m : ℕ) := 2*(m-1)
def comparisonCost (m : ℕ) := 1 + (m:ℝ)*interpCost m^2
def softCost (m : ℕ) (K R : ℝ) :=
  releaseCost m (uniformCost m K R) ^ 2 * comparisonCost m

theorem comparison_ge (m) : 1 ≤ comparisonCost m := by
  unfold comparisonCost; exact le_add_of_nonneg_right (by positivity)

theorem soft_nn (m K R) : 0 ≤ softCost m K R :=
  mul_nonneg (sq_nonneg _) (zero_le_one.trans (comparison_ge m))

theorem magnetic_scale (m : ℕ) (hn : 2 ≤ N) (hl : 0 < ℓ) (hN : (N:ℝ)*ℓ^2 = 1) :
    1 ≤ √(2*(Chart.flux N m:ℝ)) * ℓ := by
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  rw [one_pow,mul_pow,sq_sqrt (by positivity),← hN]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show N ≤ 2*Chart.flux N m by unfold Chart.flux; omega))
    (sq_nonneg _)

namespace Ordinary
variable {L : Lift μ m T H Z} (P : Ordinary d N A L)

def energy (x : H) := ‖L.D 1 x‖^2 + P.point x

theorem point_nn (x) : 0 ≤ P.point x := by
  obtain ⟨k,v,_,hv⟩ := P.trace x
  rw [hv]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_nn (x) : 0 ≤ P.energy x := add_nonneg (sq_nonneg _) (P.point_nn _)

theorem penalty (hn : 2 ≤ N) (hq : 2*m ≤ Chart.flux N m)
    (hl : 0 < ℓ) (hN : (N:ℝ)*ℓ^2 = 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Apart d (ε*ℓ) A) (x) :
    ε^loss m * L.occ.jet L.p x ≤ (m:ℝ) * interpCost m ^ 2 * P.point x := by
  obtain ⟨k,v,hv,hv'⟩ := P.trace x
  rw [hv,hv',mul_sum,mul_sum]
  exact sum_le_sum fun i _ ↦ P.one.inequality hq (magnetic_scale m hn hl hN) he he' h (v i)

theorem compare (hn : 2 ≤ N) (hq : 2*m ≤ Chart.flux N m)
    (hl : 0 < ℓ) (hN : (N:ℝ)*ℓ^2 = 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Apart d (ε*ℓ) A) (x) :
    ε^loss m * L.jetEnergy x ≤ comparisonCost m * P.energy x := by
  rw [Lift.jetEnergy,mul_add,comparisonCost,energy]
  have ht := mul_le_of_le_one_left (sq_nonneg ‖L.D 1 x‖) (pow_le_one₀ he.le he' (n := loss m))
  linarith only [ht,P.penalty hn hq hl hN he he' h x,P.point_nn x,
    mul_nonneg (show 0 ≤ (m:ℝ)*interpCost m^2 by positivity) (sq_nonneg ‖L.D 1 x‖)]

end Ordinary

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

theorem soft_gap (B : Bundle μ d N K R ℓ D) (hn : 2 ≤ N) (hq : 2*m ≤ Chart.flux N m)
    {L : Lift μ m (D A) H Z} (P : Ordinary d N A L)
    (he : 0 < ε) (he' : ε ≤ 1) (h : Apart d (ε*ℓ) A) (x) :
    ε^loss m * defect L.zeroSpace x ^ 2 ≤ softCost m K R * P.energy x := by
  apply (mul_le_mul_of_nonneg_left (uniform_jet_gap B A L x) (pow_pos he _).le).trans
  rw [mul_left_comm,softCost,mul_assoc _ (comparisonCost _)]
  exact mul_le_mul_of_nonneg_left (P.compare hn hq B.positive B.magnetic he he' h x) (sq_nonneg _)

end Laughlin.Jets

