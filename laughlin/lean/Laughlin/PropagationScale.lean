import Laughlin.CompressedCAR

/-! # Reserving powers of distance in a propagation estimate -/
noncomputable section
namespace Laughlin
open Real Filter
open scoped Topology

def powerCost (r : ℝ) (k : ℕ) := (k.factorial:ℝ) / (r/2)^k

theorem powerCost_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < powerCost r k := by
  unfold powerCost
  exact div_pos (by exact_mod_cast k.factorial_pos) (by positivity)

theorem reserve {r d D : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hD : D ≤ d) (k : ℕ) :
    exp (-r*d)*d^k ≤ powerCost r k * exp (-(r/2)*D) := by
  have hp : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hx := (div_le_iff₀ hp).mp (pow_div_factorial_le_exp ((r/2)*d) (by positivity) k)
  have hh : d^k ≤ powerCost r k * exp ((r/2)*d) := by
    rw [powerCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (d^k),← mul_pow,
      mul_comm (k.factorial:ℝ)]
    exact hx
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (powerCost_pos hr k).le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hD hr.le]

theorem exp_fall {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Tendsto (fun d : ℝ ↦ C*exp (-r*d)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,id_eq,neg_mul,mul_zero] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul C

namespace Cone
variable (b : Cone) {g d D : ℝ}

/-- Use the slower of the exponential rates from coherent overlaps
and from the spectral filtering step. -/
def rate (g : ℝ) := min b.κ (Pole.rate b.v g b.κ)
def prefactor (g : ℝ) := (1 + 2*Pole.cost b.v g)*b.C
def loss (g : ℝ) := b.prefactor g * powerCost (b.rate g) 6
def error (g D : ℝ) := b.loss g * exp (-(b.rate g / 2)*D)

theorem positive (hg : 0 < g) : 0 < b.rate g :=
  lt_min b.decay (Pole.rate_pos b.velocity hg b.decay)

theorem pref_pos (hg : 0 < g) : 0 < b.prefactor g := by
  have := Pole.cost_pos b.velocity hg
  exact mul_pos (by positivity) b.pos

theorem err_pos (hg : 0 < g) (D) : 0 < b.error g D :=
  mul_pos (mul_pos (b.pref_pos hg) (powerCost_pos (b.positive hg) 6)) (exp_pos _)

theorem err_zero (hg : 0 < g) : Tendsto (b.error g) atTop (𝓝 0) :=
  exp_fall (half_pos (b.positive hg)) _

theorem compress : Tendsto (Electronic.mixing b) atTop (𝓝 0) := by
  unfold Electronic.mixing Pole.attenuation
  simpa only [zero_mul] using
    (exp_fall (Pole.rate_pos b.velocity (by norm_num : 0 < (25:ℝ)⁻¹) b.decay)
      (Pole.cost b.v (25:ℝ)⁻¹)).mul_const b.C

theorem absorb (hg : 0 < g) (hd : 0 ≤ d) (hD : D ≤ d) :
    (b.C*exp (-b.κ*d) + 2*Pole.attenuation b.v g b.κ d*b.C)*d^6 ≤ b.error g D := by
  have h₁ : exp (-b.κ*d) ≤ exp (-(b.rate g)*d) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hd)
  have h₂ : exp (-(Pole.rate b.v g b.κ)*d) ≤ exp (-(b.rate g)*d) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) hd)
  have h := reserve (b.positive hg) hd hD 6
  rw [error,loss,mul_assoc (b.prefactor g)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (b.pref_pos hg).le)
  rw [← mul_assoc (b.prefactor g),prefactor,Pole.attenuation]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd _)
  linarith only [mul_le_mul_of_nonneg_left h₁ b.pos.le,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (Pole.cost_pos b.velocity hg).le b.pos.le)]

end Cone
end Laughlin
