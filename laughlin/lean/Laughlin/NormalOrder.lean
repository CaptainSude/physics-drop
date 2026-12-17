import Laughlin.Measurement

/-!
# Factorial densities versus products of observations

The single contraction is kept until after the two observations have
been separated. Using the ordinary product at coincident points would
give a different observable.
-/
noncomputable section
namespace Laughlin.Transport
open Real
open scoped RealInnerProductSpace

theorem reorder {R : Type*} [Ring R] (F X G Y : R) (h : plus X Y = 0) :
    F * G * (Y * X) = F * X * (G * Y) - F * plus X G * Y := by
  have e : F * G * (Y * X) = F * X * (G * Y) - F * plus X G * Y + F * G * plus X Y := by
    unfold plus; noncomm_ring
  simpa only [h,mul_zero,add_zero] using e

variable {E α I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d z : ℝ} {U : Flow S} {O : Orbitals U I X C} {A B : Op E} {w : E}

def two (i j : I) := fun l ↦ l = i ∨ l = j

structure Factorial (O : Orbitals U I X C) (w : E) (d : ℝ) (A B : Op E) (z : ℝ) : Prop where
  left : Herm A
  right : Herm B
  fields : ∃ (i j k l : I) (a b : ℝ), |a| ≤ C ∧ |b| ≤ C ∧
    A = a • (O.f i * O.f j) ∧ B = b • (O.f k * O.f l) ∧
    z = (a*b)*⟪w,(O.f i * O.f k * (O.f l * O.f j)) w⟫ ∧
    plus (O.f j) (O.f l) = 0 ∧ remote O (two i j) d k ∧ remote O (two i j) d l

namespace Factorial
variable (h : Factorial O w d A B z)
include h

theorem measurement : Measurement O d 1 A B := by
  obtain ⟨i,j,k,l,a,b,ha,hb,ea,eb,_,_,hk,hl⟩ := h.fields
  refine ⟨h.left,h.right,two i j,a,|b|,_,ea,ha,
    Word.two (Or.inl rfl) (Or.inr rfl),?_,by rw [mul_one]; exact hb⟩
  rw [eb]; exact Packet.one _ _ _ hk hl

theorem order (hu : ‖w‖ = 1) :
    |z - ⟪w,A (B w)⟫| ≤ (envelope O.large).C*exp (-(envelope O.large).κ*d) := by
  obtain ⟨i,j,k,l,a,b,ha,hb,rfl,rfl,rfl,hy,hk,_⟩ := h.fields
  have hp : ‖plus (O.f j) (O.f k)‖ ≤ C * exp (-d) := by
    rw [plus_comm]
    apply (O.overlap k j).trans
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) O.pos.le
    linarith only [O.nn (O.center k) (O.center j), hk j (Or.inr rfl)]
  have hm := (Flow.matrix_bound w w _).trans
    (mul_le_mul_of_nonneg_right (product_bound (product_bound (O.norm i) hp)
      (O.norm l)) (by positivity))
  simp only [hu,mul_one,one_mul] at hm
  have h₁ : |a*b| ≤ C*C := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) O.pos.le
  rw [reorder _ _ _ _ hy,ContinuousLinearMap.sub_apply,inner_sub_right,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
    real_inner_smul_right,real_inner_smul_right,ContinuousLinearMap.mul_apply]
  rw [show ∀ u v : ℝ, a*b*(u-v)-a*(b*u) = -(a*b*v) by intros; ring,
    abs_neg,abs_mul]
  apply (mul_le_mul h₁ hm (abs_nonneg _) (mul_nonneg O.pos.le O.pos.le)).trans
  rw [← mul_assoc,show C*C*C = 1*C^3 by ring,show -(envelope O.large).κ*d = -d by
    change -1*d = -d; ring]
  exact mul_le_mul_of_nonneg_right
    (envelope_bound O.large (by norm_num) (by decide)) (exp_pos _).le

end Factorial
end Laughlin.Transport
