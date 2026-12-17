import Laughlin.ArcUniform
import Laughlin.BerryEstimate
import Laughlin.StillGap

/-! # Smooth closed paths of unordered configurations -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}

/-- The smooth extension is useful for ambient derivatives at the endpoints. -/
structure Loop (z : ℝ → Config m) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (fun t ↦ z t i)
  distinct : ∀ t, Function.Injective (z t)
  closed : ∃ e : Equiv.Perm (Fin m), z 1 = z 0 ∘ e

def speed (z : ℝ → Config m) (t : ℝ) : Config m := fun i ↦ deriv (fun s ↦ z s i) t
def field (z : ℝ → Config m) (t : ℝ) := area (z t) (speed z t)
def turn (z : ℝ → Config m) (t : ℝ) := winding (z t) (speed z t)
def angleAt (N : ℕ) (z : ℝ → Config m) :=
  -(N + ((m:ℝ)-1)/3) * angle (field z) + angle (turn z)/3

namespace Loop
variable (P : Loop z)
include P

theorem velocity (t : ℝ) : Chart.velocity z (speed z t) t :=
  fun i ↦ ((P.smooth i).differentiable (by norm_num) t).hasDerivAt

theorem together : ContDiff ℝ 2 z := contDiff_pi.mpr P.smooth

theorem point (i : Fin m) : Continuous (fun t ↦ z t i) := (P.smooth i).continuous

theorem vector (i : Fin m) : Continuous (fun t ↦ speed z t i) :=
  (P.smooth i).continuous_deriv (by norm_num)

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, (∑ i, ‖speed z t i‖) ≤ C := by
  have hu : Continuous (fun t ↦ ∑ i, ‖speed z t i‖) :=
    continuous_finset_sum _ fun i _ ↦ (P.vector i).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),fun t ht ↦
    (Real.le_norm_self _).trans ((hC t ht).trans (le_max_right ..))⟩

end Loop
end Laughlin.Braid
