import Laughlin.BargmannMetric
import Laughlin.PrintColumn

/-! # The Pauli bound passes to the flat weighted coefficients -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Occupied.Print

theorem truncated (p : L2 ℕ) (m : ℕ) : (∑ i : Fin m, ‖p i.val‖^2) ≤ ‖p‖^2 := by
  rw [← sum_range (fun i ↦ ‖p i‖^2)]
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num) p (range m)

theorem gain_limit (p : ℕ → ℂ) (e : Rim.Index (n+1)) :
    Tendsto (fun N ↦ gain (globe N).w p e) atTop (𝓝 (gain flat p e)) := by
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((orbital_limit (e 0)).const_mul ((n:ℝ)+1)).sqrt).const_mul (p (e 0))

theorem tail_limit (p : ℕ → ℂ) (A : Sheet (n+1)) :
    Tendsto (fun N ↦ tailMass (globe N).w p A) atTop (𝓝 (tailMass flat p A)) := by
  unfold tailMass bilinear
  refine tendsto_finset_sum _ fun i _ ↦ tendsto_finset_sum _ fun j _ ↦ ?_
  have hi := (gain_limit p i).const_mul (A.coeff i)
  have hj := (gain_limit p j).const_mul (A.coeff j)
  exact (Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.continuous_conj |>.continuousAt |>.tendsto |>.comp hi).mul hj)).mul
      (metric_limit (Rim.tail i) (Rim.tail j))

theorem test_bound (p : L2 ℕ) {A : Sheet (n+1)} (h : A ∈ (core (n+1)).sheets) :
    tailMass flat p A ≤ ‖p‖^2 * sheetPlane.mass A A := by
  apply le_of_tendsto_of_tendsto (tail_limit p A) ((mass_limit A A).const_mul (‖p‖^2))
  filter_upwards [Split.flux_limit.eventually A.large] with N hN
  obtain ⟨x,hx⟩ := Occupied.Print.bare h hN (by unfold flux; omega)
  apply (hx.contraction rfl p).trans
  exact mul_le_mul_of_nonneg_right (truncated p _) ((sq_nonneg _).trans_eq (hx.norm rfl))

end Laughlin.Bargmann
