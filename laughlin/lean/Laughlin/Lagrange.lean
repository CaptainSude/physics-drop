import Laughlin.ChartNorm
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative interpolation at the coherent orbitals

Each factor is scaled by ε before taking the product. Its constant term
is ε and its linear coefficient has modulus at most one. This keeps all
norm estimates polynomial in the inverse separation with the exact power
m−1, even if one of the points is the chart infinity.
-/
noncomputable section
namespace Laughlin.Jets
open Finset Polynomial Real

variable {q m : ℕ} {ε : ℝ} {P : ℂ[X]}

def turnCost (m : ℕ) := 2*((m:ℝ)+1)

theorem turn_pos (m) : 0 < turnCost m := by unfold turnCost; positivity

theorem scale_ge (q : ℕ) : (q:ℝ) ≤ 2*q := by linarith [Nat.cast_nonneg (α := ℝ) q]

theorem low_ratio {j : ℕ} (hq : 2*m ≤ q) (hj : j < m) :
    ratio q (2*q) (j+1) ≤ turnCost m ^ 2 := by
  have hq' : 2*(m:ℝ) ≤ q := by exact_mod_cast hq
  have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  have hp : 0 < (q:ℝ) - j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold ratio
  push_cast
  rw [show (q:ℝ)+1-(j+1) = q-j by ring]
  apply le_trans (b := 4*(m:ℝ))
  · apply (div_le_iff₀ hp).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
  unfold turnCost
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem low_shift (hq : 2*m ≤ q) (hp : P.natDegree < m) :
    size q (2*q) (X*P) ≤ turnCost m * size q (2*q) P := by
  apply (sq_le_sq₀ (size_nn ..) (mul_nonneg (turn_pos _).le (size_nn ..))).mp
  rw [mul_pow,size_sq (scale_ge q),size_sq (scale_ge q)]
  unfold sq
  rw [sum_range_succ' (mass _ _ (X*P)),sum_range_succ (mass _ _ P),
    show mass q (2*q) (X*P) 0 = 0 by simp [mass],
    show mass q (2*q) P q = 0 by simp [mass,coeff_eq_zero_of_natDegree_lt (show P.natDegree < q by omega)],
    add_zero,add_zero,mul_sum]
  apply sum_le_sum
  intro j hj
  unfold mass
  rw [wt,coeff_X_mul,← mul_assoc,mul_comm (turnCost m ^ 2)]
  by_cases hm : j < m
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (low_ratio hq hm)
      (wt_nn (scale_ge q) (mem_range.mp hj).le)) (sq_nonneg _)
  simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]

def factor (ε : ℝ) (a : ℂ) := C (ε : ℂ) - C a * X

def interpolate (ε : ℝ) (a : Fin m → ℂ) (I : Finset (Fin m)) :=
  ∏ i ∈ I, factor ε (a i)

theorem at_zero (ε) (a : Fin m → ℂ) (I) : (interpolate ε a I).coeff 0 = (ε:ℂ)^#I := by
  simp [coeff_zero_eq_eval_zero,interpolate,eval_prod,factor]

theorem degree_bound (ε) (a : Fin m → ℂ) (I) : (interpolate ε a I).natDegree ≤ #I := by
  refine (natDegree_prod_le _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ I, (1:ℕ))
  · apply sum_le_sum
    intro i _
    apply (natDegree_sub_le ..).trans
    rw [natDegree_C]
    exact max_le (by decide) ((natDegree_C_mul_le ..).trans natDegree_X.le)
  simp

theorem factor_bound (hq : 2*m ≤ q) (hp : P.natDegree < m)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    size q (2*q) (factor ε a * P) ≤ (1+turnCost m)*size q (2*q) P := by
  rw [show factor ε a * P = C (ε : ℂ)*P + C (-a)*(X*P) by
    rw [factor,map_neg]; ring]
  apply (size_add (scale_ge q) ..).trans
  rw [size_scalar,size_scalar,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε,norm_neg,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hε' (size_nn ..))
    ((mul_le_of_le_one_left (size_nn ..) ha).trans (low_shift hq hp))

theorem interpolate_bound (hq : 2*m ≤ q) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    {a : Fin m → ℂ} {I : Finset (Fin m)} (ha : ∀ i ∈ I, ‖a i‖ ≤ 1) :
    size q (2*q) (interpolate ε a I) ≤ (1+turnCost m)^#I := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [interpolate,prod_empty,card_empty,pow_zero,size,sq,sum_range_succ']
    simp [mass,wt,coeff_one]
  | @insert i I hi ih =>
    have hc := card_le_univ (insert i I)
    rw [card_insert_of_notMem hi,Fintype.card_fin] at hc
    rw [show interpolate ε a (insert i I) = factor ε (a i)*interpolate ε a I by
          simp [interpolate,hi],card_insert_of_notMem hi,pow_succ']
    apply (factor_bound hq (lt_of_le_of_lt (degree_bound ..) hc) hε hε'
      (ha i (mem_insert_self ..))).trans
    exact mul_le_mul_of_nonneg_left (ih (fun j hj ↦ ha _ (mem_insert_of_mem hj)))
      (add_nonneg zero_le_one (turn_pos _).le)

end Laughlin.Jets

