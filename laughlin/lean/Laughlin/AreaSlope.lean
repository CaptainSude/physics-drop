import Laughlin.AreaLocal

/-! # Weighted differential inequality for every elementary field -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

variable {L P : Reach O} (D : FieldEquation O ν) (h : Local L A)

namespace Local
include h

theorem crude (i : I) (t) : ‖attack O A i t‖ ≤ 2 := by
  have h₀ := (U.contraction t (O.f i)).trans (O.norm _)
  exact (norm_sub_le ..).trans ((add_le_add (product_bound h₀ h.contraction)
    (product_bound h.contraction h₀)).trans_eq (by norm_num))

include D

theorem remove (i : I) (t) :
    ‖rate O A i t‖ ≤ ‖bracket U A (O.f i) t (∫ y, D.term y ∂ν)‖ := by
  let V := U.τ t (minus (hamiltonian S) (O.f i))
  have he : rate O A i t = U.J * minus V A := by
    change U.J * V * A - A * (U.J * V) = _
    rw [minus,mul_sub,← mul_assoc A U.J V,← h.linear]
    simp only [mul_assoc]
  rw [he]
  change _ ≤ ‖minus (U.τ t (minus (∫ y, D.term y ∂ν) (O.f i))) A‖
  rw [← D.identity]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [ContinuousLinearMap.mul_apply,U.norm_J]
  exact (minus V A).le_opNorm x

theorem slope (t) (ha : 0 ≤ a)
    (h₀ : ∀ j, ‖attack O A j t‖ ≤ a * exp (-L.d (O.center j))) (i : I) :
    ‖rate O A i t‖ ≤ 12*C^2 * a * exp (-L.d (O.center i)) := by
  have hc := O.pos
  apply (h.remove D i t).trans
  let T := bracket U A (O.f i) t
  let M := 12*C*a*exp (-L.d (O.center i))
  have hm : 0 ≤ M := by unfold M; positivity
  have hb (y) : ‖T (D.term y)‖ ≤ M * exp (-O.d (D.site y) (O.center i)) := by
    unfold T
    rw [bracket_apply]
    have hx := word ((D.localTerm y).algebra (U.τ t) (U.multiply t))
      (show 0 ≤ C * exp (-2*O.d (D.site y) (O.center i)) by positivity)
      (show 0 ≤ a * exp (-L.d (D.site y)) by positivity)
      (fun j _ ↦ (U.contraction _ _).trans (O.norm j))
      (fun j hj ↦ by rw [← hj]; exact O.equal j i t)
      (fun j _ ↦ central L h j i t) (fun j hj ↦ by rw [← hj]; exact h₀ j)
    apply hx.trans
    have hp := exp_le_exp.mpr (show -2 * O.d (D.site y) (O.center i) +
      -L.d (D.site y) ≤ -L.d (O.center i) + -O.d (D.site y) (O.center i) by
        linarith only [L.lip (O.center i) (D.site y)])
    rw [Real.exp_add,Real.exp_add] at hp
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hc.le ha)]
  rw [← T.integral_comp_comm D.total]
  apply (norm_integral_le_of_norm_le ((D.kernel _).const_mul M) (Filter.Eventually.of_forall hb)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (D.area _) hm).trans_eq
  unfold M
  ring

end Local
end Laughlin.Bulk

