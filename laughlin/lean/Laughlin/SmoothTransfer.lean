import Laughlin.SmoothTilt

/-! # Recover the compressed physical gap, with constants independent of q -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rescaleCost (B : ℝ) := exp (2*B^2) * (6*(B+1))
def compressed := rescaleCost cutoff * 10 * rescaleCost cutoff

theorem rescaleCost_ge (hp : 0 < B) : 1 ≤ rescaleCost B :=
  one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (by linarith only [hp])

theorem compressed_pos : 0 < compressed := by
  have hp := zero_lt_one.trans_le (rescaleCost_ge (zero_lt_one.trans_le large))
  unfold compressed; positivity

theorem scale_pos (h : b ∈ rows q) (hp : 0 < B) : 0 < rowScale q B b :=
  div_pos (center_pos hp (Nat.cast_pos.mpr (by have := row_indices h; omega))) (root_pos h)

theorem scale_le (h : b ∈ rows q) (hp : 0 < B) : rowScale q B b ≤ 6*(B+1) := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (by have := row_indices h; omega : 1 ≤ b)
  rw [rowScale,div_le_iff₀ (root_pos h)]
  apply (center_le hp (zero_lt_one.trans_le hb)).trans
  linarith only [root_bound h,hb,mul_le_mul_of_nonneg_left
    (hb.trans (root_bound h)) hp.le]

namespace Fock
variable (F : Fock q E)

theorem scaled (B b x) :
    rowScale q B b • F.row (cg q) b (F.gamma (smooth B) x) =
    F.gamma (smooth B) (F.row (new q B) b x) := by
  rw [row_apply,row_apply,smul_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h₁,h₂,h₃,_⟩ := read hi
  rw [F.commute h₁ h₂ h₃,map_smul,smul_smul,smul_smul,new,smooth,smooth]
  ring_nf

theorem scaled_zero (hp : 0 < B) (x) (hx : F.col (new q B) x = 0) :
    F.col (cg q) (F.gamma (smooth B) x) = 0 := by
  rw [zero] at hx ⊢
  intro b hb
  apply (smul_eq_zero.mp _).resolve_left (scale_pos hb hp).ne'
  rw [scaled,hx b hb,map_zero]

theorem scaled_lower (hp : 0 < B) (x) :
    ‖F.col (new q B) x‖ ≤ rescaleCost B * ‖F.col (cg q) (F.gamma (smooth B) x)‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans (rescaleCost_ge hp)) (norm_nonneg _))
  rw [energy,mul_pow,energy,mul_sum]
  apply sum_le_sum
  intro b hb
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (smooth_loss F hp _).trans
  rw [← scaled,norm_smul,norm_of_nonneg (scale_pos hb hp).le,rescaleCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (scale_le hb hp) (norm_nonneg _)) (exp_pos _).le

theorem gap [FiniteDimensional ℝ E] (h : Lower (F.col (old q)) 5) :
    Lower (F.col (cg q)) compressed := by
  have hp := zero_lt_one.trans_le large
  have he := rescaleCost_ge hp
  exact (F.near h).transport (by norm_num) (zero_lt_one.trans_le he)
    (F.equiv (smooth_pos hp q)) (fun x ↦ (smooth_norm F hp x).trans
      (le_mul_of_one_le_left (norm_nonneg _) he)) (F.scaled_lower hp) (F.scaled_zero hp)

end Fock
end Laughlin.Deletion
