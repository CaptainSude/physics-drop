import Laughlin.FockAffine

/-! # Every open disk of the affine chart has positive area -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}
open Filter Tracer
open scoped Topology

omit [MeasurableSpace X] in
theorem metric_growth (z w : ℂ) : metric w ≤ 2 * (metric z + ‖w-z‖^2) := by
  have h := norm_sub_norm_le w z
  have e : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := sub_le_iff_le_add.mp h
  simp only [metric,← Complex.sq_norm]
  nlinarith only [sq_nonneg (‖w-z‖-‖z‖),pow_le_pow_left₀ (norm_nonneg w) e 2]

theorem local_radius (G : SphereArea μ d) (C : Affine μ d) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ w, d (C.point z) (C.point w) ≤ r → dist w z < ε := by
  have h : Tendsto (fun r : ℝ ↦ r^2*metric z*2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((hi.pow 2).mul_const (metric z)).mul_const 2
  have he := (h.mul_const (metric z)).eventually (gt_mem_nhds
    (show 0*metric z < ε^2/2 by rw [zero_mul]; positivity))
  have hpos : ∀ᶠ (r : ℝ) in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hneg : ∀ᶠ (r : ℝ) in 𝓝[>] 0, r < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := (hpos.and (hneg.and
    ((h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and he))).exists
  refine ⟨r,hr,h₁.le,fun w hw ↦ ?_⟩
  have hg := C.distance z w
  rw [← Complex.sq_norm] at hg
  have hh : ‖w-z‖^2 ≤ r^2*metric z*2 * (metric z + ‖w-z‖^2) := calc
    _ = d (C.point z) (C.point w)^2 * (metric z * metric w) := hg
    _ ≤ r^2 * (metric z * (2*(metric z + ‖w-z‖^2))) := by
      have hz := metric_pos z
      have hw' := metric_pos w
      have hn := (G.area (C.point z)).nn (C.point w)
      gcongr
      exact metric_growth ..
    _ = _ := by ring
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by
    nlinarith only [hh,h₃,mul_le_mul_of_nonneg_right h₂.le (sq_nonneg ‖w-z‖)])

end Laughlin.Transport.Orbital
