import Laughlin.Charge

/-! # Comparing area with a triangular reference profile -/
noncomputable section
namespace Laughlin.Guest
open Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
open intervalIntegral

theorem integral_primitive (hf : Continuous f) (M : ℝ) :
    (∫ u in 0..M, (∫ v in 0..u, f v)) =
      M * (∫ u in 0..M, f u) - ∫ u in 0..M, u*f u := by
  have he := integral_mul_deriv_eq_deriv_mul (a := 0) (b := M)
    (u := fun u ↦ u) (u' := fun _ ↦ 1) (v := fun u ↦ ∫ v in 0..u, f v) (v' := f)
    (fun u _ ↦ hasDerivAt_id' u) (fun u _ ↦ primitive_deriv hf u) intervalIntegral.intervalIntegrable_const
    (hf.intervalIntegrable ..)
  simp only [zero_mul,sub_zero,one_mul] at he
  linarith only [he]

theorem integral_deficit (hf : Continuous f) (b M : ℝ) :
    (∫ u in 0..M, deficit b f u) =
      b*M^2/2 - M*(∫ u in 0..M, f u) + ∫ u in 0..M, u*f u := by
  unfold deficit
  have hi : Continuous (fun u : ℝ ↦ b*u) := continuous_const.mul continuous_id'
  rw [integral_sub (hi.intervalIntegrable ..) ((primitive_cont hf).intervalIntegrable ..),
    integral_const_mul,integral_id,integral_primitive hf]
  ring

theorem integral_reference (hb : 0 < b) (h : c/b ∈ Ioo (0:ℝ) M) :
    (∫ u in 0..M, min (b*u) c) = c*M - c^2/(2*b) := by
  have hi : Continuous (fun u : ℝ ↦ min (b*u) c) :=
    (continuous_const.mul continuous_id').min continuous_const
  have h₁ : (∫ u in 0..c/b, min (b*u) c) = (∫ u in 0..c/b, b*u) := by
    refine integral_congr ?_
    rw [uIcc_of_le h.1.le]
    exact fun x hx ↦ min_eq_left ((le_div_iff₀' hb).mp hx.2)
  have h₂ : (∫ u in c/b..M, min (b*u) c) = (∫ _ in c/b..M, c) := by
    refine integral_congr ?_
    rw [uIcc_of_le h.2.le]
    exact fun x hx ↦ min_eq_right ((div_le_iff₀' hb).mp hx.1)
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable 0 (c/b))
    (hi.intervalIntegrable (c/b) M),h₁,h₂,integral_const,smul_eq_mul,integral_const_mul,
    integral_id]
  field_simp
  ring

theorem integrated (hf : Continuous f) (hb : 0 < b) (h : c/b ∈ Ioo (0:ℝ) M) :
    (∫ u in 0..M, excess b c f u) = b*M^2/2 - M*(∫ u in 0..M, f u) +
      (∫ u in 0..M, u*f u) - (c*M - c^2/(2*b)) := by
  have hi : Continuous (fun u : ℝ ↦ min (b*u) c) :=
    (continuous_const.mul continuous_id').min continuous_const
  unfold excess
  rw [← integral_deficit hf,← integral_reference hb h]
  exact integral_sub ((deficit_cont hf b).intervalIntegrable ..) (hi.intervalIntegrable ..)

end Laughlin.Guest
