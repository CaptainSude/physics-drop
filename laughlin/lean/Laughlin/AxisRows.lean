import Laughlin.Wronskian

/-!
# Normalizations of orbital and pair rows

We use the normalized axial pair vectors of *Uniform stability of the
spherical Laughlin gap*, (2.5). Index k=0 corresponds to the vector
e₀ ∧ e₁. The chart coordinate is ζ=√S w throughout.
-/

noncomputable section
open Finset Real Polynomial
namespace Laughlin.Jets.Axis

variable {q i k : ℕ} {P : ℂ[X]} {S : ℝ}

theorem wt_choose (hi : i ≤ q) : wt q S i * (q.choose i : ℝ) = S^i := by
  induction i with
  | zero => simp [wt]
  | succ i ih =>
    have ht : i < q := Nat.lt_of_succ_le hi
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq q i)
    push_cast [Nat.cast_sub ht.le] at he
    have hq : (i:ℝ) < q := by exact_mod_cast ht
    rw [wt,ratio,Nat.cast_succ,show (q:ℝ) + 1 - (i+1) = q-i by ring,
      pow_succ,← ih ht.le]
    field_simp [(sub_pos.mpr hq).ne']
    linear_combination (wt q S i * S) * he

def orbital (q : ℕ) (S : ℝ) (P : ℂ[X]) (i : ℕ) : ℂ :=
  ((√S^i / √(q.choose i : ℝ) : ℝ) : ℂ) * P.coeff i

theorem orbital_eq (hP : P.natDegree ≤ q) (S : ℝ) (i : ℕ) :
    (√(q.choose i : ℝ) : ℂ) * orbital q S P i = (√S : ℂ)^i * P.coeff i := by
  by_cases hi : i ≤ q
  · have hp : 0 < (q.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    rw [orbital,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne',
      Complex.ofReal_pow]
  simp [orbital,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (lt_of_not_ge hi))]

theorem orbital_sq (hS : 0 ≤ S) (P : ℂ[X]) (hi : i ≤ q) :
    ‖orbital q S P i‖^2 = mass q S P i := by
  have hp : 0 < (q.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  rw [orbital,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    div_pow,← pow_mul,mul_comm i,pow_mul,Real.sq_sqrt hS,Real.sq_sqrt hp.le,
    ← wt_choose hi,mul_div_cancel_right₀ _ hp.ne',mass]

/-- Z in (2.5), with the index shifted down by one. -/
def Z (q k : ℕ) : ℝ :=
  (k+1:ℝ)*(2*q-(k+1))/(2*(2*q-1))*((2*q).choose (k+1) : ℝ)

theorem Z_eq (hq : 1 ≤ q) (hk : k ≤ 2*q-2) :
    Z q k = (q:ℝ) * (2*q-2).choose k := by
  have hz : (2*q).choose (k+1) * (k+1) =
      (2*q) * (2*q-1).choose k := by
    simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 2*q by omega)]
      using (Nat.succ_mul_choose_eq (2*q-1) k).symm
  have hh : (2*q-2).choose k * (2*q-1) = (2*q-1).choose k * (2*q-1-k) := by
    simpa only [show 2*q-2+1 = 2*q-1 by omega] using Nat.choose_mul_succ_eq (2*q-2) k
  have hz' := congrArg (Nat.cast : ℕ → ℝ) hz
  have hh' := congrArg (Nat.cast : ℕ → ℝ) hh
  push_cast [Nat.cast_sub (show k ≤ 2*q-1 by omega),
    Nat.cast_sub (show 1 ≤ 2*q by omega)] at hz' hh'
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold Z
  have ht : 0 < 2*(q:ℝ)-1 := by linarith
  field_simp
  linear_combination (2*q-1-k) * hz' - 2*q * hh'

end Laughlin.Jets.Axis
