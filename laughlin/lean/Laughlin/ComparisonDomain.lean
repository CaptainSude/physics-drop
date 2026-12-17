import Laughlin.Tight

/-! # Transport of a fixed function between weighted domains -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Filter Motion
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W w q : Y → ℝ} {F : ℕ → Y → ℝ}
  {c D K : ℝ} {u : Y → ℂ}

theorem Window.dom (H : Window ν ρ p W c D K w) (hn : ∀ x, 0 ≤ q x) :
    ∀ᵐ x ∂ν, ‖w x * q x‖ ≤ D * (W x * q x) := by
  filter_upwards [H.high] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (H.positive _).le (hn _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (hn _)

theorem Window.test (H : Window ν ρ p W c D K w) (hm : Measurable q)
    (hn : ∀ x, 0 ≤ q x) (hi : Integrable (fun x ↦ W x * q x) ν) :
    Integrable (fun x ↦ w x * q x) ν :=
  (hi.const_mul D).mono' (H.meas.mul hm).aestronglyMeasurable (H.dom hn)

theorem Window.transportDomain (H : Window ν ρ p W c D K w) (hv : S.Domain W u) :
    S.Domain w u :=
  ⟨hv.regular,H.test ((S.meas hv.regular).norm.pow_const 2) (fun _ ↦ sq_nonneg _) hv.state,
    H.test (S.dmeas' hv.regular) (fun _ ↦ norms_nn _) hv.grad⟩

theorem Window.graph (H : Window ν ρ p W c D K w) (hv : S.Domain W u) :
    S.total w u ≤ D * S.total W u := by
  rw [Sobolev.total,Sobolev.total,← integral_const_mul]
  apply integral_mono_ae (H.transportDomain hv).int (hv.int.const_mul _)
  filter_upwards [H.high] with x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (full_nn ..)

theorem Chain.fixed_integral (H : Chain ν ρ p W c D K F)
    (hm : Measurable q) (hn : ∀ x, 0 ≤ q x) (hi : Integrable (fun x ↦ W x * q x) ν) :
    Tendsto (fun j ↦ ∫ x, F j x * q x ∂ν) atTop (𝓝 (∫ x, W x * q x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence _ (fun j ↦
    ((H.terms j).meas.mul hm).aestronglyMeasurable) (hi.const_mul D) (fun j ↦ (H.terms j).dom hn)
  filter_upwards [H.conv] with x hx
  exact hx.mul_const _

theorem Chain.fixed_energy (H : Chain ν ρ p W c D K F) (hv : S.Domain W u) :
    Tendsto (fun j ↦ S.energy (F j) u) atTop (𝓝 (S.energy W u)) :=
  H.fixed_integral (S.dmeas' hv.regular) (fun _ ↦ norms_nn _) hv.grad

theorem Chain.fixed_mass (H : Chain ν ρ p W c D K F) (hv : S.Domain W u) :
    Tendsto (fun j ↦ Sobolev.mass (ν := ν) (F j) u) atTop (𝓝 (Sobolev.mass (ν := ν) W u)) :=
  H.fixed_integral ((S.meas hv.regular).norm.pow_const 2) (fun _ ↦ sq_nonneg _) hv.state

end Laughlin.Weighted
