import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Keeping an extension of the time axis in the collision-free interval -/
noncomputable section
namespace Laughlin.Braid
open Set Real Filter
open scoped Topology

def mask (δ t : ℝ) := smoothTransition ((t+δ)/(δ/2)) * smoothTransition ((1+δ-t)/(δ/2))

def extendTime (δ t : ℝ) := mask δ t * t

variable {δ t : ℝ} (hδ : 0 < δ)
theorem extendTime_smooth : ContDiff ℝ 2 (extendTime δ) := by
  have h : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff (n := 2)
  exact ((h.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (h.comp ((contDiff_const.sub contDiff_id).div_const _))).mul contDiff_id

include hδ
theorem extendTime_eq (ht : t ∈ Icc (0:ℝ) 1) : extendTime δ =ᶠ[𝓝 t] id := by
  filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(δ/2) < t)
    (by linarith [ht.2] : t < 1+δ/2)] with x hx
  rw [extendTime,mask,smoothTransition.one_of_one_le
    ((le_div_iff₀ (half_pos hδ)).mpr (by linarith [hx.1])),
    smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos hδ)).mpr (by linarith [hx.2])),
    mul_one,one_mul,id_eq]

theorem extendTime_mem (s : ℝ) : extendTime δ s ∈ Ioo (-δ) (1+δ) := by
  have hz : (0:ℝ) ∈ Ioo (-δ) (1+δ) := ⟨by linarith,by linarith⟩
  rcases le_or_gt s (-δ) with h|h
  · rw [extendTime,mask,smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ).le),zero_mul,zero_mul]
    exact hz
  rcases le_or_gt (1+δ) s with hi|hi
  · rw [extendTime,mask,smoothTransition.zero_of_nonpos
      (x := (1+δ-s)/(δ/2)) (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ).le),
      mul_zero,zero_mul]
    exact hz
  have hp : 0 ≤ mask δ s := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hq : mask δ s ≤ 1 := mul_le_one₀ (smoothTransition.le_one _)
    (smoothTransition.nonneg _) (smoothTransition.le_one _)
  rw [extendTime,mem_Ioo]
  rcases le_total 0 s with hs|hs
  · exact ⟨hz.1.trans_le (mul_nonneg hp hs),(mul_le_of_le_one_left hs hq).trans_lt hi⟩
  exact ⟨h.trans_le (by nlinarith),(mul_nonpos_of_nonneg_of_nonpos hp hs).trans_lt hz.2⟩

end Laughlin.Braid
