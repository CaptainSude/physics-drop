import Laughlin.RowNorm

/-!
# An algebraic regularization of the deleted-orbital weights

For a surviving index x≥1 the correction is
s(x)=√(x(x+2B))/(x+B). Its inverse square is 1+B²/(x(x+2B)).
The summable error at large x is essential on exterior powers.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

variable {x y a : ℝ}

def profile (B x : ℝ) := √(x+2*B)/(x+B)
def s (B x : ℝ) := √x * profile B x
def center (B a : ℝ) := (a+2*B)^2/(2*(a+4*B))
def change (B x y : ℝ) := center B (x+y) * profile B x * profile B y
def loss (B x y : ℝ) := (y-x)^2 / (x+y+2*B)^2

theorem profile_pos (hB : 0 < B) (hx : 0 < x) : 0 < profile B x := by
  unfold profile; positivity
theorem s_pos (hB : 0 < B) (hx : 0 < x) : 0 < s B x :=
  mul_pos (sqrt_pos.mpr hx) (profile_pos hB hx)
theorem center_pos (hB : 0 < B) (h : 0 < a) : 0 < center B a := by
  unfold center; positivity

theorem s_sq (hB : 0 < B) (hx : 0 < x) :
    s B x ^ 2 = x*(x+2*B)/(x+B)^2 := by
  rw [s,profile,mul_pow,div_pow,sq_sqrt hx.le,sq_sqrt (by positivity),mul_div_assoc]

theorem s_le (hB : 0 < B) (hx : 0 < x) : s B x ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [s_sq hB hx,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg B]

theorem s_inv (hB : 0 < B) (hx : 0 < x) :
    (s B x)⁻¹ ≤ exp (B^2 / x^2) := by
  have h : 1 ≤ (s B x)⁻¹ := one_le_inv₀ (s_pos hB hx) |>.mpr (s_le hB hx)
  apply (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)).trans
  rw [inv_pow,s_sq hB hx]
  apply le_trans _ (add_one_le_exp _)
  field_simp
  linarith only [show 0 ≤ 2 * B^3 by positivity]

theorem center_le (hB : 0 < B) (h : 0 < a) : center B a ≤ a/2+B := by
  rw [center,div_le_iff₀ (by positivity)]
  linarith only [mul_pos hB h,sq_nonneg B]

theorem change_pos (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) : 0 < change B x y :=
  mul_pos (mul_pos (center_pos hB (add_pos hx hy)) (profile_pos hB hx)) (profile_pos hB hy)

theorem retained (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    1-loss B x y = 4*(x+B)*(y+B)/(x+y+2*B)^2 := by
  unfold loss; field_simp; ring

theorem loss_lt (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) : loss B x y < 1 := by
  apply sub_pos.mp
  rw [retained hB hx hy]; positivity

theorem loss_dec (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    loss (2*B) x y ≤ loss B x y := by
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [hB]) _)

end Laughlin.Deletion
