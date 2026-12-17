import Laughlin.Kinetic
import Laughlin.ElectronicSlice

/-! # Absorption with explicit losses and strong-coupling threshold -/
noncomputable section
namespace Laughlin.Motion
open Jets

def portion (m : ℕ) := 1/(4*((m:ℝ)^2+1))
def gradientFactor (m : ℕ) := (m:ℝ)^2 * (4/portion m)
def threshold (m : ℕ) (D : ℝ) := 4*(m:ℝ)^2 + gradientFactor m * gradientCost m D
def massCost (m : ℕ) (K R : ℝ) := 2*(softCost m K R + gradientFactor m)
def trialCost (m : ℕ) (K R D : ℝ) := 1 + 2*kineticCost m D*massCost m K R

theorem portion_pos (m) : 0 < portion m := by unfold portion; positivity
theorem portion_le (m : ℕ) : (m:ℝ)^2 * portion m ≤ 1/4 := by
  unfold portion
  field_simp; linarith

theorem factor_nn (m) : 0 ≤ gradientFactor m := by
  have := portion_pos m; unfold gradientFactor; positivity

theorem massCost_nn (m K R) : 0 ≤ massCost m K R :=
  mul_nonneg (by norm_num) (add_nonneg (soft_nn ..) (factor_nn _))
theorem trialCost_nn (m K R D) : 0 ≤ trialCost m K R D :=
  add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (kinetic_nn ..)) (massCost_nn ..))

structure Regime (m : ℕ) (D N g ε : ℝ) : Prop where
  positive : 0 < ε
  unit : ε ≤ 1
  small : threshold m D * ε^2 ≤ 1/4
  coupling : N ≤ g * ε^(loss m + 2)

variable {m : ℕ} {K R D ℓ N g ε P S E T U G : ℝ}

/-- T and P are the plus kinetic and unscaled electronic energy.
U is the kinetic energy on the line, S the squared off-line norm and
G its full gradient energy. -/
structure Balance (m : ℕ) (K R D ℓ N g ε T P E S U G : ℝ) : Prop where
  large : 1 ≤ N
  magnetic : N*ℓ^2 = 1
  coupling : 0 < g
  kinetic : 0 ≤ T
  electronic : 0 ≤ P
  sum : E = T + g*P
  mass : 0 ≤ S
  gradient : G ≤ T + gradientCost m D*N*S
  line : U ≤ (1+ε)*T + (1+1/ε)*kineticCost m D*N*S
  tubes : S ≤ softCost m K R / ε^loss m * P +
    (m:ℝ)^2 * allowance (portion m) ((ε*ℓ)^2) S G

namespace Balance
variable (H : Balance m K R D ℓ N g ε T P E S U G) (h : Regime m D N g ε)
include H

theorem kinetic_le : T ≤ E := H.sum.symm ▸ le_add_of_nonneg_right (mul_nonneg H.coupling.le H.electronic)

theorem positive : 0 ≤ E := H.kinetic.trans H.kinetic_le

include h

theorem far :
    N * (softCost m K R / ε^loss m * P) ≤ softCost m K R * ε^2 * E := by
  have he := h.positive
  have hp := soft_nn m K R
  calc
    _ ≤ g*ε^(loss m+2)*(softCost m K R / ε^loss m * P) :=
      mul_le_mul_of_nonneg_right h.coupling (mul_nonneg (by positivity) H.electronic)
    _ = softCost m K R * ε^2 * (g*P) := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [H.sum]; exact le_add_of_nonneg_left H.kinetic)
      (by positivity)

theorem near :
    N * ((m:ℝ)^2 * allowance (portion m) ((ε*ℓ)^2) S G) ≤
      (N*S)/2 + gradientFactor m * ε^2 * E := by
  have hf := factor_nn m
  have hh := mul_le_mul_of_nonneg_left H.gradient (mul_nonneg hf (sq_nonneg ε))
  have hn := H.large
  have ht := mul_le_mul_of_nonneg_left H.kinetic_le (mul_nonneg hf (sq_nonneg ε))
  have h₁ := mul_le_mul_of_nonneg_right (portion_le m)
    (mul_nonneg (zero_le_one.trans hn) H.mass)
  have h₂ := mul_le_mul_of_nonneg_right h.small (mul_nonneg (zero_le_one.trans hn) H.mass)
  have h₃ := mul_le_mul_of_nonneg_right hn (mul_nonneg
    (by positivity : 0 ≤ 4*(m:ℝ)^2*ε^2) H.mass)
  have he : N * ((m:ℝ)^2 * allowance (portion m) ((ε*ℓ)^2) S G) =
      (m:ℝ)^2 * portion m * (N*S) + 4*(m:ℝ)^2*ε^2*S + gradientFactor m*ε^2*G := by
    unfold allowance gradientFactor
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linear_combination ((m:ℝ)^2*ε^2*(4*S+4*(portion m)⁻¹*G)) * H.magnetic
  rw [he]
  unfold threshold at h₂
  linarith only [h₁,h₂,h₃,hh,ht]

theorem off : N*S ≤ massCost m K R * ε^2 * E := by
  have hu := mul_le_mul_of_nonneg_left H.tubes (zero_le_one.trans H.large)
  rw [mul_add] at hu
  unfold massCost
  linarith only [hu,H.near h,H.far h]

theorem projected : U ≤ (1 + trialCost m K R D*ε)*E := by
  have he := h.positive
  have hp := kinetic_nn m D
  have h₁ := mul_le_mul_of_nonneg_left (H.off h)
    (by positivity : 0 ≤ (1+1/ε)*kineticCost m D)
  have h₂ := mul_le_mul_of_nonneg_left H.kinetic_le (by positivity : 0 ≤ 1+ε)
  have h₃ : (1+1/ε)*ε^2 ≤ 2*ε := by
    field_simp
    linarith [h.unit]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg (mul_nonneg hp (massCost_nn m K R)) H.positive)
  unfold trialCost
  linarith only [H.line,h₁,h₂,h₄]

end Balance
end Laughlin.Motion

