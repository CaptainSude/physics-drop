import Laughlin.CommonProfiles

/-!
# The Bargmann norm as a conditional density

The normalization constant may depend on the Fock convention. It
drops out of all logarithmic derivatives.
-/
noncomputable section
namespace Laughlin.Rim
open Chart Chart.Group MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ} {y z : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}

structure FlatNorm (S : Section V J n m) where
  c : ℝ
  pos : 0 < c
  norm : ∀ v : V, ‖(v:E)‖^2 =
    c * ∫ z, ‖S.read z v‖^2 ∂Tracer.configMeasure plane n

theorem section_ne (S : Section V J n m) (a : Config m) : 0 < ‖S.vector a‖ := by
  obtain ⟨z,hz⟩ := exists_regular (n := n) a
  apply norm_pos_iff.mpr
  intro he
  have h : S.f a = 0 := Subtype.ext he
  exact wave_ne hz ((S.section_eq a z).symm.trans (by rw [h,map_zero]))

theorem tag_wave (m : ℕ) (y : ℂ) (z : Config n) :
    polarWave m (Fin.cons y z) = y^m * wave (clusters m 0 y) z := by
  rw [firstSlice_eval,firstSlice,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_prod,Polynomial.eval_C,polar_eq,wave]
  have he (i : Fin n) : (holes (clusters m 0 y)).eval (z i) = z i^m * (z i-y)^3 := by
    rw [holes,Fin.prod_univ_add]
    simp [clusters,Tracer.Plasma.poles]
  have hf (i : Fin n) : ((Polynomial.X-Polynomial.C (z i))^3).eval y = -((z i-y)^3) := by
    simp; ring
  simp_rw [he,hf]
  rw [prod_neg,card_univ,Fintype.card_fin,prod_mul_distrib]
  have h : ((-1:ℂ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination y^m * (∏ i, z i^m) * (∏ i, (z i-y)^3) *
    (∏ i, ∏ j, if i < j then (z j-z i)^3 else 1) * h

variable (S : Section V J n (m+3)) (W : FlatNorm S)

def originScale (W : FlatNorm S) := 3*((n:ℝ)+1) / (mass plane m (n+1) * W.c)

theorem scale_pos : 0 < originScale S W :=
  div_pos (by positivity) (mul_pos (mass_pos ..) W.pos)

theorem planar_ident (y : ℂ) :
    flatProfile m n (‖y‖^2/3) = originScale S W * exp (-‖y‖^2) *
      (‖y‖^2)^m * ‖S.vector (clusters m 0 y)‖^2 := by
  rw [← flatten,planarDensity,Section.vector,W.norm]
  simp_rw [S.section_eq]
  have hs : slice m n y = (‖y‖^2)^m *
      ∫ z, ‖wave (clusters m 0 y) z‖^2 ∂Tracer.configMeasure plane n := by
    unfold slice
    simp_rw [tag_wave,norm_mul,mul_pow,norm_pow,← pow_mul,Nat.mul_comm m 2]
    rw [integral_const_mul]
  rw [hs,originScale]
  have hp := W.pos
  have hh := mass_pos m (n+1)
  field_simp

end Laughlin.Rim
