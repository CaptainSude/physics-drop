import Laughlin.DiagonalLimit

/-!
# The common thermodynamic occupation sequence

This is a purely scalar interface. Its hypotheses will be proved for
the droplet stack by applying locality at the two selected modes.
-/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}
open Filter Real
open scoped Topology

variable {j : ℕ} {pair : Bool}

structure Uniform (m : ℕ) (C g : ℝ) : Prop where
  large : 1 ≤ C
  gap : 0 < g
  samples : ∀ᶠ n in atTop, ∀ (p : Bool) j, j ≤ flux (n+2) m →
    ∀ k, k ≤ n → occupation m p k (flux (n+2) m) j ∈ Set.Icc (0:ℝ) 1 ∧
      (16*(j+1) ≤ k+2 → |filled m p n j - occupation m p k (flux (n+2) m) j| ≤ losses C g j k)

def limit (m : ℕ) (p : Bool) (j : ℕ) :=
  limUnder atTop (fun n ↦ planar m p n j)

variable {C g : ℝ}

namespace Uniform
variable (U : Uniform m C g)
include U

theorem planar_bounds (p : Bool) (k j : ℕ) : planar m p k j ∈ Set.Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (fixed m p k j)
  filter_upwards [U.samples,(flux_grows m).eventually (eventually_ge_atTop j),
    eventually_ge_atTop k] with n hn hj hk
  exact (hn _ _ hj _ hk).1

theorem filled_bounds :
    ∀ᶠ n in atTop, ∀ p j, j ≤ flux (n+2) m → filled m p n j ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [U.samples] with n hn
  exact fun p j hj ↦ (hn p j hj _ le_rfl).1

theorem both (p : Bool) (j : ℕ) :
    Tendsto (fun n ↦ filled m p n j) atTop (𝓝 (limit m p j)) ∧
    Tendsto (fun n ↦ planar m p n j) atTop (𝓝 (limit m p j)) ∧
    ∀ k, 16*(j+1) ≤ k+2 → |limit m p j - planar m p k j| ≤ losses C g j k := by
  let k₀ := 16*(j+1)-2
  have H (i : ℕ) (hi : k₀ ≤ i) : ∀ᶠ n in atTop,
      |filled m p n j - occupation m p i (flux (n+2) m) j| ≤ losses C g j i := by
    filter_upwards [U.samples,(flux_grows m).eventually (eventually_ge_atTop j),
      eventually_ge_atTop i] with n hn hj hk
    exact (hn p j hj i hk).2 (by unfold k₀ at hi; omega)
  obtain ⟨a,h₁,h₂,h₃⟩ := diagonal (fun i ↦ fixed m p i j) (losses_zero U.large U.gap j) H
  rw [limit,h₂.limUnder_eq]
  exact ⟨h₁,h₂,fun k hk ↦ h₃ k (by unfold k₀; omega)⟩

theorem interval (p : Bool) (j : ℕ) : limit m p j ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (U.both p j).2.1
    (Eventually.of_forall fun k ↦ U.planar_bounds p k j)

end Uniform
end Laughlin.Rim
