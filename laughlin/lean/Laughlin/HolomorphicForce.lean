import Laughlin.SectionVelocity
import Laughlin.Observed

/-!
# The full connection error is a rotated logarithmic derivative

The identity holds at every configuration away from contact and
for a general velocity, with no bound imposed on its size.
-/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Complex Finset Tracer Tracer.Plasma Dynamics Sphere Transport
open scoped RealInnerProductSpace
variable {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {z v : Config m} {a b : ℝ → Config m} {t : ℝ} (S : Section V J n m)

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d} {r ε : ℝ}
  (U : Isometry C S) (G : SphereArea μ d)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

namespace Section
include skew in
theorem derivative_identity (h : velocity a (rotate v) t) (hz : a t = z)
    (hn : 0 < ‖S.vector z‖^2) :
    HasDerivAt (fun u ↦ Real.log (‖S.vector (a u)‖^2)) (2 * S.connection z v) t := by
  have hh := S.cauchy_riemann (straight_velocity z v 0) h
    (by rw [straight_zero,hz])
  have he := inner_deriv hh hh
  simp only [real_inner_self_eq_norm_sq,hz] at he
  refine (he.log (by rw [hz]; exact hn.ne')).congr_deriv ?_
  rw [hz,real_inner_comm (J _),← two_mul,skew,real_inner_comm (J (S.vector z)),connection,rate]
  ring

include U G skew in
theorem correction_deriv (h : velocity a (rotate v) t) (hz : Function.Injective (a t)) :
    HasDerivAt (fun u ↦ correction μ d n (C.point ∘ a u))
      (2 * (S.connection (a t) v - modelConnection n (a t) v)) t := by
  have hl := S.derivative_identity skew h rfl (U.nonzero G _)
  have hw := potential_deriv (v := v) hz h
  have hm := HasDerivAt.fun_sum (u := univ) (A := fun i u ↦ Real.log (metric (a u i)))
    (A' := fun i ↦ metricLog (a t i) (I*v i)) (fun i _ ↦ metric_log_deriv (h i))
  have he (w : ℝ) : correction μ d n (C.point ∘ a w) =
      Real.log (‖S.vector (a w)‖^2) -
        (Real.log U.c + n * ∑ i, Real.log (metric (a w i))) - logWeight (a w) := by
    rw [U.log_eq G,correction,← chart_weight (A := C.point ∘ a w) (z := a w) (fun i j _ ↦ C.dist _ _),Weighted.limit]
    ring
  simp_rw [he]
  refine ((hl.sub ((hm.const_mul (n:ℝ)).const_add (Real.log U.c))).sub hw).congr_deriv ?_
  simp_rw [eta_rotate,← Finset.mul_sum]
  unfold modelConnection potential area
  ring

include U skew in
theorem direction_force (O : Pointed B C) (H : Observed B n (C.point ∘ z) r ε)
    (hz : Function.Injective z) (i : Fin m) (v : Config m) :
    |2 * (S.connection z (single v i) - modelConnection n z (single v i))| ≤
      3*‖v i‖ * (Real.sqrt n * ε) := by
  let a := tilt z (single v i)
  have ha : a 0 = z := tilt_zero ..
  have hm := O.moving (z := fun u ↦ a u i) (fun u ↦ tilt_velocity z (single v i) u i)
  obtain ⟨e,he,hh⟩ := H.slope i _ _ hm 0 (by simp [ha])
  have heq u : Function.update (C.point ∘ z) i (C.point (a u i)) = C.point ∘ a u := by
    funext j
    by_cases hj : j = i
    · subst j; rw [Function.update_self]; rfl
    simp [hj,a,tilt,rotate,single]
  dsimp only at he
  simp_rw [heq] at he
  have h₁ := S.correction_deriv U B.area skew (a := a) (v := single v i)
    (tilt_velocity z (single v i) 0) (by rwa [ha])
  rw [ha] at h₁
  rw [h₁.unique he]
  simpa [rotate,single] using hh

end Section
end Laughlin.Chart
