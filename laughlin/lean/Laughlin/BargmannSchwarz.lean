import Laughlin.BargmannFiber

/-! # A bounded map from all particle coordinates to relative-degree-one channels -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
namespace Pair

def ratioNorm (v : L2 (Key n)) (e : Rim.Index (n+2)) :=
  ‖inner ℂ (basisRow e) v‖ / √(Rim.volume flat e)

theorem ratio_sq (v : L2 (Key n)) (e : Rim.Index (n+2)) :
    ratioNorm v e ^ 2 = entry e ^ 2 / Rim.volume flat e * ‖v (tag e)‖^2 := by
  rw [ratioNorm,basisRow,inner_smul_left,basis,lp.inner_single_left,RCLike.inner_apply,
    map_one,mul_one,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    div_pow,mul_pow,sq_abs,sq_sqrt (volume_pos _).le]
  ring

theorem summed (v : L2 (Key n)) (S : Finset (Rim.Index (n+2))) :
    (∑ e ∈ S, ratioNorm v e ^ 2) ≤ count n * ‖v‖^2 := by
  have ht : ∑ r ∈ S.image tag, ‖v r‖^2 ≤ ‖v‖^2 := by
    simpa using lp.sum_rpow_le_norm_rpow (by norm_num) v (S.image tag)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (count_pos n).le)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image tag)
    (g := tag) (fun e he ↦ mem_image_of_mem tag he),mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (fiber (S := S.filter (fun e ↦ tag e = r)) r (fun e he ↦ (mem_filter.mp he).2))
    (sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun e he ↦ le_of_eq (by rw [ratio_sq,(mem_filter.mp he).2])

def read (A : Sheet (n+2)) := Finsupp.linearCombination ℂ basisRow (raw A)

theorem test (A : Sheet (n+2)) (v : L2 (Key n)) :
    ‖inner ℂ (read A) v‖^2 ≤ sheetPlane.mass A A * (count n * ‖v‖^2) := by
  let f (e) := ‖A.coeff e‖*√(Rim.volume flat e)
  have hh : ‖inner ℂ (read A) v‖ ≤ ∑ e ∈ A.rows, f e * ratioNorm v e := by
    rw [read,display,sum_inner]
    refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ le_of_eq ?_)
    have he := (sqrt_pos.mpr (volume_pos e)).ne'
    rw [inner_smul_left,norm_mul,RCLike.norm_conj,ratioNorm]
    unfold f
    field_simp
  have he : (∑ e ∈ A.rows, f e ^ 2) = sheetPlane.mass A A := by
    rw [Scale.diagonal]
    exact sum_congr rfl fun e _ ↦ by unfold f; rw [mul_pow,sq_sqrt (volume_pos e).le]; rfl
  apply (pow_le_pow_left₀ (_root_.norm_nonneg _) hh 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul he.le (summed v _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (he ▸ sum_nonneg fun _ _ ↦ sq_nonneg _)

end Pair
end Laughlin.Bargmann
