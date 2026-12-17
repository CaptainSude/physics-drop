import Laughlin.Waypoint

/-!
# Transverse separation along a meridian

The elementary estimate below controls a change of azimuth by the
distance to the pin, even when the two spinors have very different
radial coordinates.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

theorem direction_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v*‖z-w‖ ≤ 2 * ‖(u:ℂ)*z-(v:ℂ)*w‖ := by
  have he := abs_norm_sub_norm_le ((u:ℂ)*z) ((v:ℂ)*w)
  rw [norm_mul,norm_mul,hz,hw,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
    norm_of_nonneg hu,norm_of_nonneg hv] at he
  have ht := norm_add_le ((u:ℂ)*z-(v:ℂ)*w) (((v-u:ℝ):ℂ)*z)
  rw [show (u:ℂ)*z-(v:ℂ)*w+((v-u:ℝ):ℂ)*z=(v:ℂ)*(z-w) by push_cast; ring,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_of_nonneg hv,hz,mul_one,
    Real.norm_eq_abs,abs_sub_comm v] at ht
  linarith only [he,ht]

variable {a x y : X} {p : ℂ} {t : ℝ} (hp : ‖p‖ = 1)
  (hx : 0 < d a x) (hs : ray B a p t y) (ht : 0 ≤ sin t) (hc : 1/4 ≤ cos t)
include hp hx hs ht hc

theorem ray.lateral :
    d a x * ‖p - direction B a x‖ ≤ 8*d x y := by
  have he := direction_bound hp (dir_norm B hx) (mul_nonneg ht (height_nn (d a x)))
    (mul_nonneg (show 0 ≤ cos t by linarith only [hc]) hx.le)
  have hh := represents.det hs x
  rw [B.area.symm x y,hh,h]
  simp only [Complex.ofReal_mul] at he
  rw [mul_assoc _ _ (direction B a x),dir_cancel B hx,mul_right_comm _ _ p] at he
  have hl := mul_le_mul_of_nonneg_right hc
    (mul_nonneg hx.le (norm_nonneg (p - direction B a x)))
  linarith only [he,hl]

theorem ray.clearance {ε : ℝ} (hε : ε ≤ 1) (ha : ε ≤ ‖p-direction B a x‖)
    (hl : 0 ≤ t) (hu : t ≤ π/2) : ε*(d a x+t) ≤ 26*d x y := by
  have he := (mul_le_mul_of_nonneg_left ha hx.le).trans (ray.lateral hp hx hs ht hc)
  have hd : d a y = sin t := by
    rw [represents.level hs,norm_mul,hp,mul_one,Complex.norm_real,norm_of_nonneg ht]
  have hq := B.area.triangle a x y
  rw [hd] at hq
  have hh := (mul_le_mul_of_nonneg_right
    (show 1/2 ≤ 2/π by rw [le_div_iff₀ Real.pi_pos]; linarith only [pi_le_four]) hl).trans
      (Real.mul_le_sin hl hu)
  have hk : t ≤ 2*(d a x+d x y) := by linarith only [hh,hq]
  by_cases h : 0 ≤ ε
  · linarith only [he,mul_le_mul_of_nonneg_left hk h,
      mul_le_mul_of_nonneg_right hε ((B.area.area x).nn y)]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (add_nonneg hx.le hl)).trans
    (mul_nonneg (by norm_num) ((B.area.area x).nn y))

end Laughlin.Sphere
