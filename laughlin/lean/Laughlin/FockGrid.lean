import Laughlin.FockEvaluation
import Mathlib.LinearAlgebra.Lagrange

/-! # A polynomial interpolation grid in the affine spinor chart -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

def node (q : ℕ) (j : Fin (q+1)) : ℂ := j.val

theorem distinct (q : ℕ) : Injective (node q) :=
  fun _ _ e ↦ Fin.val_injective (Nat.cast_injective (R:=ℂ) e)

def basis (q : ℕ) (j : Fin (q+1)) := Lagrange.basis univ (node q) j

theorem degree (j : Fin (q+1)) : (basis q j).natDegree = q := by
  rw [basis,Lagrange.natDegree_basis (distinct q).injOn (mem_univ j),card_univ,Fintype.card_fin]
  rfl

theorem interpolate (h : P.natDegree ≤ q) :
    P = ∑ j, Polynomial.C (P.eval (node q j)) * basis q j := by
  have hh : P.degree < ((univ : Finset (Fin (q+1))).card : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le h
  exact (Lagrange.eq_interpolate (distinct q).injOn hh).trans (Lagrange.interpolate_apply ..)

def power (q : ℕ) (t : ℂ) :=
  ∑ j ∈ range (q+1), Polynomial.C ((q.choose j : ℂ) * t^j) * Polynomial.X ^ j

theorem degree_power (q : ℕ) (t : ℂ) : (power q t).natDegree ≤ q := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hj))

theorem eval_power (q : ℕ) (t s : ℂ) : (power q t).eval s = (1+s*t)^q := by
  rw [power,eval_finset_sum,add_comm (1:ℂ) (s*t),add_pow]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,one_pow]
  ring

theorem coeff_power (t : ℂ) (hi : i ≤ q) :
    (power q t).coeff i = (q.choose i : ℂ) * t^i := by
  simp only [power,finset_sum_coeff,coeff_C_mul_X_pow]
  simp [sum_ite_eq, Nat.lt_succ_of_le hi]

end Laughlin.Transport.Orbital.Interpolation
