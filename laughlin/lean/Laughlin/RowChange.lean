import Laughlin.SmoothWeights

/-! # Second-order cancellation within a row of fixed total index -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

variable {x y : ℝ} (hB : 0 < B) (hx : 0 < x) (hy : 0 < y)
include hB hx hy

theorem change_identity :
    (change B x y * (1-loss B x y))^2 = 1-loss (2*B) x y := by
  rw [retained hB hx hy,retained (by positivity : 0 < 2*B) hx hy,change,center,profile,profile,
    mul_pow,mul_pow,mul_pow,div_pow (√(x+2*B)),div_pow (√(y+2*B)),sq_sqrt (by positivity),
    sq_sqrt (by positivity),show 2*(2*B) = 4*B by ring]
  field_simp
  ring

theorem change_estimate : 1 ≤ change B x y ∧ change B x y - 1 ≤ change B x y * loss B x y := by
  let t := 1-loss B x y
  have ht : 0 < t := sub_pos.mpr (loss_lt hB hx hy)
  have hl : t ≤ 1 := sub_le_self _ (by unfold loss; positivity)
  have he : (change B x y * t)^2 = 1-loss (2*B) x y := change_identity hB hx hy
  have hu : change B x y*t ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [he,one_pow]; exact sub_le_self _ (by unfold loss; positivity)
  constructor
  · apply (mul_le_mul_iff_left₀ ht).mp
    rw [one_mul]
    apply le_of_sq_le_sq _ (mul_pos (change_pos hB hx hy) ht).le
    rw [he,sq]
    exact (mul_le_of_le_one_right ht.le hl).trans (sub_le_sub_left (loss_dec hB hx hy) _)
  unfold t at hu
  linarith only [hu]

theorem absolute_change : √x*√y * change B x y ≤ x+y := by
  rcases le_or_gt (x+y) (2*B) with h|h
  · have hd : loss B x y ≤ 1/2 := by
      rw [loss,div_le_iff₀ (by positivity)]
      have h₁ : (y-x)^2 ≤ (x+y)^2 := by linarith only [mul_pos hx hy]
      have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(x+y))
        (by linarith only [h] : 2*(x+y) ≤ x+y+2*B) 2
      linarith only [h₁,h₂,sq_nonneg (x+y)]
    have hh := mul_le_mul_of_nonneg_left hd (change_pos hB hx hy).le
    have he : change B x y ≤ 2 := by linarith only [hh,(change_estimate hB hx hy).2]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ √x*√y)).trans
    have ht := sq_nonneg (√x-√y)
    rw [sub_sq,sq_sqrt hx.le,sq_sqrt hy.le] at ht
    linarith only [ht]
  have he : √x*√y*change B x y = center B (x+y)*(s B x * s B y) := by
    unfold change s; ring
  rw [he]
  apply (mul_le_of_le_one_right (center_pos hB (add_pos hx hy)).le
    (mul_le_one₀ (s_le hB hx) (s_pos hB hy).le (s_le hB hy))).trans
  exact (center_le hB (add_pos hx hy)).trans (by linarith only [h])

theorem change_bound :
    |center B (x+y)*s B x*s B y - √x*√y| ≤ (x+y)*loss B x y := by
  rw [show center B (x+y)*s B x*s B y - √x*√y = √x*√y*(change B x y-1) by
    unfold change s; ring]
  have h := change_estimate hB hx hy
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h.1))]
  apply (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ √x*√y)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (absolute_change hB hx hy) (by unfold loss; positivity)

end Laughlin.Deletion
