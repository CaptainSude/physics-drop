import Laughlin.CommonColumns

/-! # Majorants for the coefficients in the spherical and planar geometries -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}

def controlled (L : ℝ) (a : ℕ → ℝ) :=
  ∀ s, 0 ≤ s → ∀ k, a k*s^(2*k) ≤ roof L s

structure Approach (L : ℝ) (a : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ n k, 0 ≤ a n k
  bound : ∀ᶠ n in atTop, controlled L (a n)
  point : ∀ k, Tendsto (fun n ↦ a n k) atTop (𝓝 (common k))

theorem spin_control (h : ∀ s, 0 ≤ s → radial n (spin n N) s ≤ roof L s) :
    controlled L (spin n N) := by
  intro s hs k
  by_cases hk : n < k
  · rw [spin,coeff_past hk,zero_mul]
    exact (roof_pos L s).le
  apply le_trans _ (h s hs)
  exact single_le_sum (f := fun k ↦ spin n N k * s^(2*k))
    (fun i _ ↦ mul_nonneg (spin_nn ..) (pow_nonneg hs _)) (mem_range.mpr (by omega))

namespace Bounds
variable (P : Bounds L)
include P

theorem sphere : Approach L round where
  pos n k := spin_nn _ _ _
  bound := by
    filter_upwards [P.upper,eventually_ge_atTop 1] with n hu hn
    exact spin_control (hu n hn le_rfl)
  point k := (P.both k).1

theorem plane : Approach L gaussian where
  pos := gaussian_nn
  bound := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro s hs k
    apply le_of_tendsto ((fixed n k).mul_const (s^(2*k)))
    filter_upwards [P.upper,eventually_ge_atTop n] with N hu hN
    exact spin_control (hu _ hn hN) s hs k
  point k := (P.both k).2

theorem control : controlled L common := by
  intro s hs k
  apply le_of_tendsto ((P.both k).2.mul_const (s^(2*k)))
  filter_upwards [P.plane.bound] with n hn
  exact hn s hs k

theorem direct : Approach L (fun _ ↦ common) where
  pos _ := P.nonnegative
  bound := Eventually.of_forall fun _ ↦ P.control
  point _ := tendsto_const_nhds

end Bounds
end Laughlin.Split
