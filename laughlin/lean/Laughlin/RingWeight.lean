import Laughlin.Removal
import Mathlib.RingTheory.Polynomial.Bernstein

/-! # Mass of a coherent field on the target angular momentum

We use only the first moment and unimodality. In particular our bound does
not deteriorate when the total flux grows at fixed orbital index.
-/
noncomputable section
namespace Laughlin.Rim
open Finset Real

def bin (q : ℕ) (x : ℝ) (i : ℕ) := (q.choose i : ℝ)*x^i*(1-x)^(q-i)

variable {q i j : ℕ} {x : ℝ}

theorem bin_eval (q : ℕ) (x : ℝ) (i : ℕ) :
    (bernsteinPolynomial ℝ q i).eval x = bin q x i := by
  simp [bin,bernsteinPolynomial]

theorem bin_sum (q : ℕ) (x : ℝ) : (∑ i ∈ range (q+1), bin q x i) = 1 := by
  have he := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ q)
  simpa only [Polynomial.eval_finset_sum,bin_eval,Polynomial.eval_one] using he

theorem bin_mean (q : ℕ) (x : ℝ) : (∑ i ∈ range (q+1), (i:ℝ)*bin q x i) = q*x := by
  have he := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ q)
  simpa only [Polynomial.eval_finset_sum,nsmul_eq_mul,Polynomial.eval_mul,
    Polynomial.eval_natCast,bin_eval,Polynomial.eval_X] using he

theorem bin_nn (hx : x ∈ Set.Icc (0:ℝ) 1) (q i : ℕ) : 0 ≤ bin q x i := by
  have := hx.1
  have := sub_nonneg.mpr hx.2
  unfold bin
  positivity

theorem bin_step (hi : i < q) (x : ℝ) :
    ((i:ℝ)+1)*(1-x)*bin q x (i+1) = ((q:ℝ)-i)*x*bin q x i := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq q i)
  push_cast [Nat.cast_sub hi.le] at he
  rw [bin,bin,show q-i = q-(i+1)+1 by omega,pow_succ (1-x),pow_succ x]
  linear_combination (x*x^i*(1-x)*(1-x)^(q-(i+1)))*he

theorem bin_peak (hx : x ∈ Set.Icc (0:ℝ) 1) (hj : j ≤ q)
    (hm : (q:ℝ)*x = j) (hi : i ≤ q) : bin q x i ≤ bin q x j := by
  rcases lt_or_eq_of_le hx.2 with h|h
  · have H (t : ℕ) : 0 < ((t:ℝ)+1)*(1-x) :=
      mul_pos (by positivity) (sub_pos.mpr h)
    rcases le_total i j with he|he
    · induction he using Nat.decreasingInduction with
      | self => exact le_rfl
      | @of_succ t ht ih =>
        apply le_trans _ (ih (by omega))
        rw [← mul_le_mul_iff_right₀ (H t),bin_step (show t < q by omega)]
        apply mul_le_mul_of_nonneg_right _ (bin_nn hx _ _)
        have hp : (t:ℝ)+1 ≤ j := by exact_mod_cast ht
        linarith only [hm,hp,hx.1]
    induction he with
    | refl => exact le_rfl
    | @step t ht ih =>
      apply le_trans _ (ih (by omega))
      rw [← mul_le_mul_iff_right₀ (H t),bin_step (show t < q by omega)]
      apply mul_le_mul_of_nonneg_right _ (bin_nn hx _ _)
      have hp : (j:ℝ) ≤ t := by exact_mod_cast ht
      linarith only [hm,hp,hx.2]
  subst x
  have hq : q = j := by exact_mod_cast (show (q:ℝ) = j by simpa using hm)
  subst j
  rcases hi.eq_or_lt with rfl|ht
  · exact le_rfl
  simp [bin,zero_pow (Nat.sub_pos_of_lt ht).ne']

end Laughlin.Rim

namespace Laughlin.Rim
open Finset Real

variable {q i j : ℕ} {x : ℝ}

theorem markov (hx : x ∈ Set.Icc (0:ℝ) 1) (q r : ℕ) :
    (r:ℝ) ≤ r*(∑ i ∈ range (q+1) ∩ range r, bin q x i) + (q:ℝ)*x := by
  classical
  rw [← bin_mean q x,← filter_mem_eq_inter]
  conv_lhs => rw [← mul_one (r:ℝ),← bin_sum q x]
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ range r
  · rw [if_pos hi]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bin_nn hx _ _))
  rw [if_neg hi,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt (mt mem_range.mpr hi)))
    (bin_nn hx _ _)

theorem bin_lower (hx : x ∈ Set.Icc (0:ℝ) 1) (hj : j ≤ q) (hm : (q:ℝ)*x = j) :
    1 ≤ (4*((j:ℝ)+1))*bin q x j := by
  let r := 2*(j+1)
  have hr : (r:ℝ) = 2*((j:ℝ)+1) := by unfold r; push_cast; rfl
  have h : (∑ i ∈ range (q+1) ∩ range r, bin q x i) ≤ r*bin q x j := by
    have hc : ((range (q+1) ∩ range r).card : ℝ) ≤ r := by
      exact_mod_cast (card_le_card inter_subset_right).trans_eq (card_range r)
    apply le_trans (sum_le_card_nsmul _ _ _ (fun i hi ↦ bin_peak hx hj hm
      (Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp hi).1))))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (bin_nn hx _ _)
  have hh := (markov hx q r).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _)
  rw [hr,hm] at hh
  rw [← mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)]
  linarith only [hh]

end Laughlin.Rim
