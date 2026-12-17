import Laughlin.FockDiagonal

/-! # Uniform conditioning of the exterior scaling at every particle number -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def smooth (B : ℝ) (i : ℕ) := s B i
def rough (B : ℝ) (i : ℕ) := (profile B i)⁻¹

theorem smooth_pos (h : 0 < B) (q) : Positive q (smooth B) :=
  fun _ ↦ s_pos h (by positivity)
theorem rough_pos (h : 0 < B) (q) : Positive q (rough B) :=
  fun _ ↦ inv_pos.mpr (profile_pos h (by positivity))

theorem smooth_bound (h : 0 < B) (I : Occupation q) :
    extWeight (liftWeight q (smooth B)) I ≤ 1 :=
  prod_le_one (fun i _ ↦ (smooth_pos h q i).le) (fun i _ ↦ s_le h (by positivity))

theorem orbital_sum (I : Occupation q) (B : ℝ) :
    ∑ i ∈ I, B^2 / (↑(i.val+1:ℕ):ℝ)^2 ≤ 2 * B^2 := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ ↦ by positivity)).trans
  have he := grid (t := 1) le_rfl q
  rw [← Fin.sum_univ_eq_sum_range _,div_one] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add,Nat.cast_one,add_comm (i.val:ℝ),div_eq_mul_inv,inv_pow,mul_comm]

theorem smooth_lower (h : 0 < B) (I : Occupation q) :
    1 ≤ exp (2*B^2) * extWeight (liftWeight q (smooth B)) I := by
  have he : 0 < extWeight (liftWeight q (smooth B)) I :=
    prod_pos fun i _ ↦ smooth_pos h q i
  rw [← div_le_iff₀ he,one_div,extWeight,← prod_inv_distrib]
  apply le_trans _ (exp_le_exp.mpr (orbital_sum I B))
  rw [exp_sum]
  exact prod_le_prod (fun i _ ↦ (inv_pos.mpr (smooth_pos h q i)).le)
    (fun i _ ↦ s_inv h (by positivity))

theorem smooth_norm (F : Fock q E) (h : 0 < B) (x) :
    ‖F.gamma (smooth B) x‖ ≤ ‖x‖ :=
  F.upper (smooth_pos h q) (smooth_bound h) x

theorem smooth_loss (F : Fock q E) (h : 0 < B) (x) :
    ‖x‖ ≤ exp (2*B^2) * ‖F.gamma (smooth B) x‖ :=
  F.lower (exp_pos _).le (smooth_lower h) x

end Laughlin.Deletion
