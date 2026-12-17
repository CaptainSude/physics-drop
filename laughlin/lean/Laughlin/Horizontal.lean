import Laughlin.CircleTests

/-!
# Removing the phase of the spinor lift

Only the transverse component u v' − v u' can enter the logarithmic
derivative. This gives one calculation for both chart variations and
the motions of an individual tracer.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Tracer.Plasma
open scoped ComplexConjugate
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

namespace Curve
variable {D : ℝ} {a : X} {γ : ℝ → X} (F : Curve B a γ D)

def longitudinal (t : ℝ) := conj (F.u t)*F.du t + conj (F.v t)*F.dv t
def transverse (t : ℝ) := F.u t*F.dv t-F.v t*F.du t

theorem total (t : ℝ) : normSq (F.u t) + normSq (F.v t) = 1 := by
  obtain ⟨g,hg,h₁,h₂⟩ := F.point t
  rw [h₁,h₂,← Complex.sq_norm,← Complex.sq_norm,norm_mul,norm_mul,hg,one_mul,one_mul]
  exact B.unitSpin _ _

theorem imaginary (t : ℝ) : (F.longitudinal t).re = 0 := by
  have h := ((Chart.normSq_deriv (F.d₁ t)).add (Chart.normSq_deriv (F.d₂ t)))
  have he := h.unique ((hasDerivAt_const t 1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall F.total))
  rw [longitudinal,Complex.add_re]
  linarith only [he]

theorem complex_unit (t : ℝ) :
    F.u t * conj (F.u t) + F.v t * conj (F.v t) = 1 := by
  rw [mul_conj,mul_conj,← ofReal_add,F.total,ofReal_one]

theorem expansion (t : ℝ) (x : X) :
    F.dw t x = F.longitudinal t * F.w t x + F.transverse t *
      (conj (F.u t) * h d a x + conj (F.v t)*B.v a x) := by
  unfold dw w transverse longitudinal
  linear_combination (F.du t * B.v a x - F.dv t * h d a x)*F.complex_unit t

theorem field_at (t : ℝ) :
    ∃ g, ‖g‖ = ‖F.transverse t‖ ∧ F.q t = kernel B a (γ t) g := by
  obtain ⟨f,hf,h₁,h₂⟩ := F.point t
  refine ⟨F.transverse t * conj f / f,by
    rw [norm_div,norm_mul,norm_conj,hf,mul_one,div_one],?_⟩
  funext x
  have h₃ : F.w t x = f*wedge d B.v a (γ t) x := by
    rw [w,h₁,h₂,wedge]; ring
  have h₄ : conj (F.u t) * h d a x + conj (F.v t)*B.v a x =
      conj f*dot d B.v a (γ t) x := by
    rw [dot,h₁,h₂,map_mul,map_mul,h,conj_ofReal]; ring
  rw [q,F.expansion,h₄,add_div,add_re,kernel]
  have hz : (F.longitudinal t*F.w t x / F.w t x).re = 0 := by
    by_cases he : F.w t x = 0
    · simp [he]
    rw [mul_div_cancel_right₀ _ he,F.imaginary]
  rw [hz,zero_add,h₃,div_mul_eq_mul_div,div_div]
  simp only [mul_assoc]

end Curve
end Laughlin.Sphere
