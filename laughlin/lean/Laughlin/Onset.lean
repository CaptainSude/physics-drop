import Laughlin.SpinModel
import Laughlin.SeparatedInput

/-!
# A uniform onset of screening

The normalization arc length, the cap areas and all other bare
geometric bounds are allowed to grow quadratically with u.
For a fixed angular experiment take u=√n. For a mobile cluster
take u to be the minimum separation in magnetic lengths.
-/
noncomputable section
namespace Laughlin.Transport
open Filter Real
open scoped Topology

def active (K a : ℝ) (m : ℕ) (u : ℝ) : Prop :=
  1 ≤ a*u ∧ Electronic.mixing (light m) (a*u) ≤ Electronic.tolerance K m

def exponent (K a : ℝ) (m : ℕ) :=
  ((light m).rate (Electronic.threshold K m) / 2) * a

def pref (K : ℝ) (m : ℕ) := (light m).loss (Electronic.threshold K m)

def remainder (K a : ℝ) (m : ℕ) (u : ℝ) :=
  (light m).error (Electronic.threshold K m) (a*u)

def residual (K a : ℝ) (m j : ℕ) := pref K m * powerCost (exponent K a m) j

variable {K a A u : ℝ} {m : ℕ} (hK : 1 ≤ K) (ha : 0 < a)

theorem remainder_eq : remainder K a m u = pref K m * exp (-exponent K a m*u) := by
  unfold remainder Cone.error pref exponent
  congr 2
  ring

include hK in
theorem pref_positive (m : ℕ) : 0 < pref K m :=
  mul_pos ((light m).pref_pos (Electronic.threshold_pos hK))
    (powerCost_pos ((light m).positive (Electronic.threshold_pos hK)) _)

include hK ha

theorem activation (m : ℕ) : ∀ᶠ u in atTop, active K a m u := by
  have h : Tendsto (fun u : ℝ ↦ a*u) atTop atTop := tendsto_id.const_mul_atTop ha
  exact (h.eventually (eventually_ge_atTop 1)).and
    (((light m).compress.comp h).eventually_le_const (Electronic.tolerance_pos hK))

theorem exponent_positive (m : ℕ) : 0 < exponent K a m :=
  mul_pos (half_pos ((light m).positive (Electronic.threshold_pos hK))) ha

theorem residual_pos (m j : ℕ) : 0 < residual K a m j :=
  mul_pos (pref_positive hK m) (powerCost_pos (exponent_positive hK ha m) j)

theorem decay (hu : 0 ≤ u) (m j : ℕ) :
    remainder K a m u * u^j ≤ residual K a m j * exp (-(exponent K a m/2)*u) := by
  rw [remainder_eq,residual,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (reserve (exponent_positive hK ha m) hu le_rfl j)
    (pref_positive hK m).le

theorem rapid (hu : 0 < u) (m j : ℕ) :
    remainder K a m u ≤ residual K a m j / u^j := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply (decay hK ha hu.le m j).trans
  apply mul_le_of_le_one_right (residual_pos hK ha m j).le
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (exponent_positive hK ha m)).le) hu.le

omit ha in
def scale (hK : 1 ≤ K) (a A : ℝ) (m : ℕ) (u : ℝ) : Scale where
  B := max 8 (A*u^2)
  δ := remainder K a m u
  large := le_max_left _ _
  nonneg := ((light m).err_pos (Electronic.threshold_pos hK) _).le

omit ha in
theorem geometry (hA : 8 ≤ A) (hu : 1 ≤ u) :
    (scale hK a A m u).B = A*u^2 := by
  exact max_eq_right (hA.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hu)))

theorem cost_bound (hA : 8 ≤ A) (hu : 1 ≤ u) (m j : ℕ) :
    (scale hK a A m u).e j ≤
    A^j * residual K a m (2*j) * exp (-(exponent K a m/2)*u) := by
  rw [Scale.e,geometry hK hA hu,mul_pow,← pow_mul,mul_assoc,mul_assoc]
  rw [mul_comm (u^(2*j))]
  exact mul_le_mul_of_nonneg_left (decay hK ha (zero_le_one.trans hu) m (2*j))
    (pow_nonneg (by linarith only [hA]) _)

end Laughlin.Transport
