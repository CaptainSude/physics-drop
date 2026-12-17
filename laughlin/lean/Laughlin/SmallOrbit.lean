import Laughlin.TrackBounds
import Laughlin.FixedPairScale

/-!
# A size-independent speed for a shrinking circular path

The centered binomial variable has variance O(qp) and fourth moment
O(qp + (qp)²). The product qp stays bounded on magnetic-length circles.
-/
noncomputable section
namespace Laughlin.Spin
open Chart Transport Finset Braid Real
variable {q n : ℕ} {p s t ω : ℝ} {z : ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : Fields q E} {O : ℂ → Op E}

theorem variance_local (hp : 0 ≤ p) (q : ℕ) :
    expectation p q (fun x ↦ x^2) ≤ q*p := by
  rw [variance,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [hp])

theorem fourth_local (hp : 0 ≤ p) (hp' : p ≤ 1) (q : ℕ) :
    expectation p q (fun x ↦ x^4) ≤ 2*(q*p)+3*(q*p)^2 := by
  have ht := sub_nonneg.mpr hp'
  have hs := sub_le_self (1:ℝ) hp
  have hc : p*(1-p)^4+(1-p)*p^4 ≤ 2*p :=
    (add_le_add (mul_le_of_le_one_right hp (pow_le_one₀ ht hs))
      ((mul_le_of_le_one_left (by positivity) hs).trans
        (pow_le_of_le_one hp hp' (by decide : 4 ≠ 0)))).trans_eq (two_mul p).symm
  induction q with
  | zero => rw [expectation_zero]; simp
  | succ q ih =>
    have hv : 6*p*(1-p) * expectation p q (fun x ↦ x^2) ≤ 6*p*(q*p) :=
      mul_le_mul (mul_le_of_le_one_right (by positivity) hs) (variance_local hp q)
        (by rw [variance]; positivity) (by positivity)
    rw [fourth_step]
    push_cast
    linarith only [hv,hc,ih,sq_nonneg p]

theorem radial_probability (z : ℂ) : prob z ≤ ‖z‖^2 := by
  apply div_le_self (by positivity)
  simp only [metric,← Complex.sq_norm]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem tight (hn : 1 ≤ n) (hs : 0 ≤ s) (hz : ‖z‖ = Split.radius n s) :
    flux n 2 * prob z ≤ s := by
  have hq : (flux n 2:ℝ) ≤ 4*n := by
    exact_mod_cast (show flux n 2 ≤ 4*n by unfold flux; omega)
  apply (mul_le_mul hq (radial_probability z) (prob_nn _) (by positivity)).trans
  rw [hz,Split.radius_sq _ hs,Split.length]
  apply le_of_eq
  field_simp

theorem first_local (hq : q * prob z ≤ s) (hw : |ω| ≤ 8) (t) :
    lengthSq q (tangent q z ω t) ≤ (8*√s)^2 := by
  have h := (variance_local (prob_nn z) q).trans hq
  have hs := (mul_nonneg (Nat.cast_nonneg _) (prob_nn z)).trans hq
  have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hw'
  rw [mul_pow,sq_sqrt hs,mul_comm]
  simp only [lengthSq,tangent,norm_mul,mul_pow,tensor_mass,multiplier_norm,
    ← mul_assoc,← sum_mul]
  exact mul_le_mul h hw' (sq_nonneg _) hs

def accelCost (s : ℝ) := 64 * √(2*s + 3*s^2)

theorem second_local (hq : q * prob z ≤ s) (hw : |ω| ≤ 8) (t) :
    lengthSq q (second q z ω t) ≤ accelCost s ^ 2 := by
  have hn := mul_nonneg (Nat.cast_nonneg q) (prob_nn z)
  have hs := hn.trans hq
  have hv : expectation (prob z) q (fun x ↦ x^4) ≤ 2*s + 3*s^2 :=
    (fourth_local (prob_nn z) (prob_le z) q).trans
      (by linarith only [hq,pow_le_pow_left₀ hn hq 2])
  have hw' : ω^4 ≤ 64^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hw 4
    rw [Even.pow_abs (by decide : Even 4)] at he
    exact he.trans_eq (by norm_num)
  rw [accelCost,mul_pow,sq_sqrt (by positivity),mul_comm]
  apply le_trans _ (mul_le_mul hv hw' (by positivity) (by positivity))
  rw [lengthSq,expectation,sum_mul]
  apply sum_le_sum
  intro σ _
  simp only [second,tangent,norm_mul,mul_pow,tensor_mass,multiplier_norm]
  exact le_of_eq (by ring)

end Laughlin.Spin
