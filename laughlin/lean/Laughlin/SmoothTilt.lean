import Laughlin.DeletedColumn

/-!
# From the old gap to the smoothed column

We need only injectivity on the old nullspace for the first scaling.
No uniform bound on the unsmoothed exterior map is used.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cutoff := (1 + 14400*toll)^2

theorem large : 1 ≤ cutoff :=
  one_le_pow₀ (by linarith only [toll_pos] : 1 ≤ 1 + 14400*toll)

theorem affordable : charge cutoff ≤ (1/10)^2 := by
  have hp := zero_lt_one.trans_le large
  have hh : 1 + 14400*toll ≤ √(2*cutoff) := le_sqrt_of_sq_le
    (show cutoff ≤ 2*cutoff by linarith only [hp])
  rw [charge,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem rough_shift (h : b ∈ rows q) (hi : i ∈ cells q b) (hp : 0 < B) :
    new q B b i * (rough B i * rough B (b-i)) = center B b * old q b i := by
  obtain ⟨h₁,h₂,_,_⟩ := read hi
  have hp₁ := profile_pos hp (by positivity : 0 < (i:ℝ))
  have hp₂ := profile_pos hp (Nat.cast_pos.mpr (by omega) : 0 < (↑(b-i:ℕ):ℝ))
  have hr := root_pos h
  rw [new,rowScale,s,s,rough,rough]
  field_simp
  linear_combination -center B b * shift h hi

namespace Fock
variable (F : Fock q E)

theorem perturb (h : 1 ≤ B) (he : charge B ≤ (1/10)^2) (x) :
    ‖F.col (old q) x - F.col (new q B) x‖ ≤ (1/10) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [disturbance,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((total h q).trans he) (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro b _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.row_diff ..) 2

theorem shifted (h : 0 < B) (x) (hx : F.col (old q) x = 0) :
    F.col (new q B) (F.gamma (rough B) x) = 0 := by
  rw [zero] at hx ⊢
  intro b hb
  rw [F.change_of_weight _ (old q) _ (center B b) (fun _ hi ↦ rough_shift hb hi h),
    hx b hb,map_zero,smul_zero]

theorem near [FiniteDimensional ℝ E] (h : Lower (F.col (old q)) 5) :
    Lower (F.col (new q cutoff)) 10 := by
  have hp := zero_lt_one.trans_le large
  rw [show (10:ℝ) = 2*5 by norm_num]
  exact h.tilt (by norm_num) (F.perturb large affordable) (by norm_num)
    (F.equiv (rough_pos hp q)) (F.shifted hp)

end Fock
end Laughlin.Deletion
