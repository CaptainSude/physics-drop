import Laughlin.CoherentArea

/-!
# The two coherent orbitals in the spin q/2 representation

We use the absolute matrix coefficients of the top two weight vectors.
Here k=q−2, s is the half chord, and c is the absolute spinor overlap.
The four possibilities include an anticommutator of like fields.
-/
noncomputable section
namespace Laughlin.Transport
open Real

def Spin (k : ℕ) (s a : ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ c^2+s^2 = 1 ∧ (a = 0 ∨ a = c^(k+2) ∨
    a = √((k:ℝ)+2)*s*c^(k+1) ∨ a = |1-((k:ℝ)+2)*s^2| * c^k)

theorem Spin.poly {k : ℕ} {s a : ℝ} (h : Spin k s a) :
    a ≤ (1+((k:ℝ)+2)*s^2)*exp (-((k:ℝ)*s^2)/2) := by
  obtain ⟨c,hc,hs,he⟩ := h
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg s]
  have h₁ : c ≤ exp (-(s^2)/2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp _),← exp_add]
    linarith only [hs,add_one_le_exp (-(s^2)/2 + -(s^2)/2)]
  have h₂ : c^k ≤ exp (-((k:ℝ)*s^2)/2) := by
    apply (pow_le_pow_left₀ hc h₁ k).trans_eq
    rw [← exp_nat_mul]; congr 1; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rcases he with e|e|e|e <;> rw [e]
  · positivity
  · rw [pow_add,mul_comm]
    have hh : 0 ≤ ((k:ℝ)+2)*s^2 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [hs,sq_nonneg s,hh]) (by positivity)
  · have ha : √((k:ℝ)+2)*s ≤ 1 + ((k:ℝ)+2)*s^2 := by
      have hq := sq_nonneg (√((k:ℝ)+2)*s-1)
      rw [sub_sq,mul_pow,sq_sqrt (by positivity)] at hq
      linarith only [hq,show 0 ≤ ((k:ℝ)+2)*s^2 by positivity]
    exact mul_le_mul ha (pow_le_pow_of_le_one hc hc' (Nat.le_succ _))
      (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith,by linarith only [show 0 ≤ ((k:ℝ)+2)*s^2 by positivity]⟩

def spinCost := 17*exp 4

theorem gaussian (x : ℝ) : (1+4*x^2)*exp (-(x^2)/2) ≤ spinCost * exp (-2*x) := by
  have h : 1+4*x^2 ≤ 17*exp (x^2/4) := by
    linarith only [add_one_le_exp (x^2/4),sq_nonneg x]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [spinCost,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  linarith only [sq_nonneg (x-4)]

theorem Spin.tail {N s a : ℝ} {k : ℕ} (h : Spin k s a)
    (hN : 0 ≤ N) (hk : N ≤ k) (hq : (k:ℝ)+2 ≤ 4*N) :
    a ≤ spinCost * exp (-2*(√N*s)) := by
  apply h.poly.trans
  apply le_trans _ (gaussian _)
  rw [mul_pow,sq_sqrt hN]
  apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg s)]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg s)]

end Laughlin.Transport
