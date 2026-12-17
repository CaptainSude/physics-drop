import Laughlin.ClosedRotations

/-! # Spherical corrections at the same pair separation -/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}
open Set

def axial (s : ℝ) : ℂ := √(s/(1-s))
def symmetric (s : ℝ) : ℂ := axial ((1-√(1-s))/2)

theorem axial_of_mem (hs : u ∈ Ico (0:ℝ) 1) : R (axial u) = u := by
  have h := sub_pos.mpr hs.2
  have hn : Complex.normSq (axial u) = u/(1-u) := by
    rw [axial,← Complex.sq_norm,Complex.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (div_nonneg hs.1 h.le)]
  rw [R,metric,hn,div_eq_iff (by have := hs.1; positivity)]
  field_simp
  ring

theorem axial_props (hs : u ∈ Ico (0:ℝ) 1) :
    chord 0 (axial u) = u ∧ compression 0 (axial u) = 1-u := by
  rw [compression,axial_of_mem hs,chord,zero_sub,Complex.normSq_neg,
    show metric 0 = 1 by simp [metric],one_mul]
  exact ⟨axial_of_mem hs, by simp [R]⟩

theorem symmetric_chord (z : ℂ) : chord z (-z) = 4*R z*(1-R z) := by
  rw [chord,sub_neg_eq_add,← two_mul,map_mul,show Complex.normSq 2 = 4 by norm_num,
    R,metric,metric,Complex.normSq_neg]
  have he : 0 < 1+Complex.normSq z := metric_pos z
  field_simp
  ring

theorem symmetric_props (hs : u ∈ Icc (0:ℝ) 1) :
    chord (symmetric u) (-symmetric u) = u ∧
    compression (symmetric u) (-symmetric u) = √(1-u) := by
  have hp := sqrt_nonneg (1-u)
  have hl := sqrt_le_one.mpr (sub_le_self 1 hs.1)
  have hr : (1-√(1-u))/2 ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) (by norm_num),by linarith only [hp]⟩
  have he (z) : R (-z) = R z := by rw [R,R,metric,metric,Complex.normSq_neg]
  rw [symmetric_chord,compression,he,symmetric,axial_of_mem hr]
  constructor
  · linarith only [sq_sqrt (sub_nonneg.mpr hs.2)]
  ring

@[simp] theorem axial_zero : axial 0 = 0 := by simp [axial]
@[simp] theorem symmetric_zero : symmetric 0 = 0 := by simp [symmetric]

end Laughlin.Chart.Group
