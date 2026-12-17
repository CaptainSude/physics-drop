import Laughlin.LoopAgreement

/-! # Quantitative fractional statistics on the experimental time interval -/
noncomputable section
namespace Laughlin.Statistics
open Occupied Braid MeasureTheory Filter Real
open scoped Topology
variable {m : ℕ} [NeZero m]
  {z w : ℝ → Chart.Config m} (P : Closed z)
include P

theorem closed :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 0 < T →
      (∃! a, Lab.braid N z T a) ∧
      ‖Lab.result N z T - phase (angleAt N z)‖ ≤ C * (N/T + exp (-c*√N)) := by
  obtain ⟨w,Q,he⟩ := P.extend
  have G : Agree w z := he
  obtain ⟨c,C,hc,hC,hN⟩ := braid Q
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hN] with N hn
  intro T ht
  rw [← G.record,← G.result,← G.angleAt]
  exact hn T ht

omit [NeZero m] in
def compensated (z : ℝ → Chart.Config m) (T : ℕ → ℝ) (N : ℕ) :=
  Lab.result N z (T N) * phase ((N+((m:ℝ)-1)/3) * angle (field z))

omit P [NeZero m] in
theorem remainder (z : ℝ → Chart.Config m) (T : ℕ → ℝ) (N : ℕ) :
    ‖compensated z T N - phase (angle (turn z)/3)‖ =
    ‖Lab.result N z (T N) - phase (angleAt N z)‖ := by
  let x := ((N:ℝ)+((m:ℝ)-1)/3) * angle (field z)
  have he : angleAt N z + x = angle (turn z)/3 := by unfold angleAt x; ring
  rw [compensated,← he,phase_add,← sub_mul,norm_mul,phase_norm,mul_one]

theorem holonomy {T : ℕ → ℝ} (ht : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0)) :
    Tendsto (compensated z T) atTop (𝓝 (phase (angle (turn z)/3))) := by
  obtain ⟨c,C,hc,_,he⟩ := closed P
  have hu : Tendsto (fun n : ℕ ↦ C * ((n:ℝ)/T n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul clock
  have hv := hu.add ((exp_fall hc C).comp growing_radius)
  rw [add_zero] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [ht,he] with N hp hN
  rw [remainder]
  simpa only [mul_add,Function.comp_apply] using (hN _ hp).2

end Laughlin.Statistics
