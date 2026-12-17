import Laughlin.PoleBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Removing the inverse from the sine response

Apply the inverse estimate with a nonnegative real shift. Its primitive
is a finite sum of arctangents. The first absolute spectral moment
controls the error in replacing these by π/2, even in large volumes.
-/
noncomputable section
namespace Laughlin.Pole
open Finset Real Set
variable {ι : Type*} {s : Finset ι} {w z : ι → ℝ} {v r g A M R : ℝ}

def sine (s : Finset ι) (w z : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ s, z i * sin (w i*t)
def cosine (s : Finset ι) (w z : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ s, z i * cos (w i*t)

open Complex in
theorem sine_eq (s : Finset ι) (w z : ι → ℝ) : sine s w z =
    signal s w (fun i ↦ -I*z i) := by
  funext t
  simp only [signal,sine,Braid.phase,mul_re,mul_im,neg_re,neg_im,I_re,I_im,ofReal_re,
    ofReal_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
  apply sum_congr rfl; intros; ring

theorem cosine_eq (s : Finset ι) (w z : ι → ℝ) : cosine s w z =
    signal s w (fun i ↦ (z i : ℂ)) := by
  funext t
  simp only [signal,cosine,Braid.phase,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def J (s : Finset ι) (w z : ι → ℝ) (r : ℝ) :=
  ∑ i ∈ s, z i * w i / (r^2 + (w i)^2)

open Complex in
theorem cauchy (z r ω : ℝ) :
    (-I*z / den r ω).re = z * ω / (r^2 + ω^2) := by
  simp only [den,div_re,normSq_apply,neg_re,neg_im,sub_re,sub_im,mul_re,mul_im,
    ofReal_re,ofReal_im,I_re,I_im]
  ring

theorem derivative {ω : ℝ} (hp : 0 < ω) (a r : ℝ) :
    HasDerivAt (fun x ↦ a * arctan (x/ω)) (a*ω/(r^2 + ω^2)) r := by
  refine (((hasDerivAt_id' r).div_const ω).arctan.const_mul a).congr_deriv ?_
  field_simp
  ring

theorem arctan_error {ω : ℝ} (hp : 0 < ω) (hr : 0 < R) :
    |π/2 - arctan (R/ω)| ≤ ω/R := by
  rw [← arctan_inv_of_pos (div_pos hr hp),inv_div,
    abs_of_nonneg (arctan_nonneg.mpr (by positivity))]
  simpa using le_tan (arctan_nonneg.mpr (div_pos hp hr).le) (arctan_lt_pi_div_two _)

variable (hv : 0 < v) (hg : 0 < g) (ha : 0 ≤ A)
  (gap : ∀ i ∈ s, g ≤ w i) (mass : ∑ i ∈ s, |z i| ≤ M)
  (lr : ∀ t, 0 ≤ t → |sine s w z t| ≤ A * exp (v*t))
include hv hg ha gap mass lr

theorem shifted (hr : 0 ≤ r) (k : ℕ) :
    |J s w z r| ≤ 2^k*A/v + M/g * θ v g^k := by
  rw [sine_eq] at lr
  have hb := inverse hv hr hg ha gap (M := M) (by
    simpa [Complex.norm_real] using mass) lr k
  simpa only [cauchy] using hb

theorem response (k : ℕ) :
    |∑ i ∈ s, z i / w i| ≤ 2^k*A/v + M/g * θ v g^k := by
  have he : ∑ i ∈ s, z i / w i = J s w z 0 := by
    apply sum_congr rfl
    intro i hi
    have h := hg.trans_le (gap i hi)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
    field_simp
  rw [he]
  exact shifted hv hg ha gap mass lr le_rfl k

theorem primitive (hr : 0 < R) (k : ℕ) :
    |∑ i ∈ s, z i * arctan (R/w i)| ≤ (2^k*A/v + M/g * θ v g^k)*R := by
  let f := fun x ↦ ∑ i ∈ s, z i * arctan (x/w i)
  have h (t : ℝ) : HasDerivAt f (J s w z t) t :=
    HasDerivAt.fun_sum (fun i hi ↦ derivative (hg.trans_le (gap i hi)) (z i) t)
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := J s w z) (s := Icc (0:ℝ) R)
    (fun t _ ↦ (h t).hasDerivWithinAt)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact shifted hv hg ha gap mass lr ht.1 k)
    (convex_Icc _ _) (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  simpa [f,Real.norm_eq_abs,abs_of_pos hr] using hd

theorem cluster (first : ∑ i ∈ s, |z i| * w i ≤ M) (hr : 0 < R) (k : ℕ) :
    |∑ i ∈ s, z i| ≤ (2^k*A/v + M/g * θ v g^k)*R + M/R := by
  let a := ∑ i ∈ s, z i * arctan (R/w i)
  have ht : |π/2 * ∑ i ∈ s, z i - a| ≤ M/R := by
    unfold a
    rw [Finset.mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (div_le_div_of_nonneg_right first hr.le))
    rw [Finset.sum_div]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (π/2),← mul_sub,abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (arctan_error (hg.trans_le (gap i hi)) hr) (abs_nonneg _)
  have hn : 1 ≤ π/2 := by simpa using sin_le (show 0 ≤ π/2 by positivity)
  apply (le_mul_of_one_le_left (abs_nonneg _) hn).trans
  rw [← abs_of_pos (show 0 < π/2 by positivity),← abs_mul]
  have h := abs_add_le a (π/2 * ∑ i ∈ s, z i - a)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add (primitive hv hg ha gap mass lr hr k) ht)

end Laughlin.Pole
