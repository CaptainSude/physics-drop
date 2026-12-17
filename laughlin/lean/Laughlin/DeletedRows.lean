import Laughlin.RowChange

/-!
# Matching the rows at flux q and q−1

After deletion only 3 ≤ b < 2q can contribute. The shifted coefficient
is exactly the normalized row of the old pair projector. In particular
the proof will not require a separate retained-mass estimate.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def rows (q : ℕ) := Ico 3 (2*q)
def root (q b : ℕ) := (q:ℝ) * √(flux (q-1) (b-2)/flux q b)

theorem row_indices (h : b ∈ rows q) : 2 ≤ q ∧ 3 ≤ b ∧ b < 2*q := by
  rw [rows,mem_Ico] at h; omega

theorem row_pos (h : b ∈ rows q) : 0 < flux q b ∧ 0 < flux (q-1) (b-2) := by
  obtain ⟨_,_,_⟩ := row_indices h
  constructor <;> apply flux_pos <;> omega

theorem root_pos (h : b ∈ rows q) : 0 < root q b := by
  have hq := (row_indices h).1
  exact mul_pos (by positivity) (sqrt_pos.mpr (div_pos (row_pos h).2 (row_pos h).1))

theorem norm_ratio (h : b ∈ rows q) :
    root q b ^ 2 * (2*(2*(q:ℝ)-3)) = (q:ℝ) * (b-1:ℝ) * (b-2:ℝ) := by
  obtain ⟨hq,hb,he⟩ := row_indices h
  have h₁ := down (q := 2*q-2) (i := b-1) (by omega) (by omega)
  have h₂ := down (q := 2*q-3) (i := b-2) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_sub (by omega : 2 ≤ 2*q)] at h₁
  rw [Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_sub (by omega : 3 ≤ 2*q)] at h₂
  push_cast at h₁ h₂
  have hh : bin (2*q-2) (b-1)*(b-1:ℝ)*(b-2:ℝ) =
      (2*(q:ℝ)-2)*(2*q-3)*bin (2*(q-1)-2) (b-2-1) := by
    rw [h₁,show 2*(q-1)-2 = 2*q-3-1 by omega,
      show 2*q-2-1 = 2*q-3 by omega,show b-1-1 = b-2 by omega,mul_assoc,h₂,mul_assoc]
  rw [root,mul_pow,sq_sqrt (div_pos (row_pos h).2 (row_pos h).1).le,← mul_div_assoc,
    div_mul_eq_mul_div,div_eq_iff (row_pos h).1.ne',flux,flux,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one]
  linear_combination -(q:ℝ)^2 * hh

theorem root_bound (h : b ∈ rows q) : b ≤ 6 * root q b := by
  obtain ⟨hq,hb,_⟩ := row_indices h
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (q:ℝ) := by positivity
  apply le_of_sq_le_sq _ (mul_pos (by norm_num) (root_pos h)).le
  have hh : (b:ℝ)^2 ≤ 6*((b:ℝ)-1)*(b-2) := by
    linarith only [sq_nonneg ((b:ℝ)-3),hb']
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [norm_ratio h,mul_le_mul_of_nonneg_left hh hp.le,
    sq_nonneg (root q b),mul_nonneg hp.le (sq_nonneg (root q b))]

end Laughlin.Deletion
