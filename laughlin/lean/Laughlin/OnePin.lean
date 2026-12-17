import Laughlin.SmoothTransfer

/-!
# The one-pin theorem from two unpinned gaps

The projector at flux q leaves q surviving orbitals. Its compression is
read in the Clebsch–Gordan basis on these orbitals. The only gap
estimate required on that smaller space is the unpinned one at q−1.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open MeasureTheory
variable {X H Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Submodule ℝ H} {C : H →ₗ[ℝ] H} {energy : H → ℝ}

def pinCost := releaseCost 1 compressed

theorem pin_ge : 1 ≤ pinCost :=
  le_add_of_nonneg_right (mul_nonneg compressed_pos.le (by positivity))

/-- The joint zero space is determined by the two nonnegative forms.
No identification of a preferred ground vector is needed here. -/
theorem joint (g : ∀ u, defect Z u ^ 2 ≤ 25 * energy u)
    (z : ∀ u ∈ Z, energy u = 0) (x) :
    energy x + ‖C x‖^2 = 0 ↔ x ∈ Z ⊓ LinearMap.ker C := by
  constructor
  · intro h
    have he : 0 ≤ energy x := by linarith only [sq_nonneg (defect Z x),g x]
    have hd : defect Z x = 0 := sq_eq_zero_iff.mp
      (by linarith only [g x,h,sq_nonneg ‖C x‖,sq_nonneg (defect Z x)])
    have hx : Z.starProjection x = x := (sub_eq_zero.mp (norm_eq_zero.mp hd)).symm
    exact ⟨Submodule.starProjection_eq_self_iff.mp hx,LinearMap.mem_ker.mpr
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,he,sq_nonneg ‖C x‖])))⟩
  intro hx
  rw [z x hx.1,LinearMap.mem_ker.mp hx.2]
  simp

theorem single [FiniteDimensional ℝ E] (F : Fock q E)
    (L : Lift μ 1 (F.col (cg q)) H Y)
    (form : ∀ x, L.jetEnergy x = energy x + ‖C x‖^2)
    (g : ∀ u, defect Z u ^ 2 ≤ 25 * energy u) (z : ∀ u ∈ Z, energy u = 0)
    (old_gap : Lower (F.col (old q)) 5) (u) (hu : u ∈ Z) :
    defect (Z ⊓ LinearMap.ker C) u ≤ pinCost * ‖C u‖ := by
  have he : L.zeroSpace = Z ⊓ LinearMap.ker C := by
    ext x; rw [← L.kernel,form,joint g z]
  have h := L.bound compressed_pos.le (F.gap old_gap) u
  rw [he,form,z _ hu,zero_add] at h
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans pin_ge) (norm_nonneg _))
  rw [mul_pow]
  exact h

end Laughlin.Deletion
