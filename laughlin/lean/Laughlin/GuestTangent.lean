import Laughlin.TiltedGuest

/-!
# A tangent inequality in place of differentiating a many-particle integral

Two scalar inequalities reduce the variation to a linear combination
of the mass and a single moment. Equality at the identity dilation
forces the derivative of this elementary expression to vanish.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Dilation
theorem upper_integral {f g : X → ℝ} (hf : Integrable f μ) (hle : f ≤ g)
    (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part
    (fun x ↦ le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (max_le (hle x) (hg x))

theorem tangent_scalar {A C : ℝ} (h : ∀ l : ℝ, (A*l+1)-(exp l-1)*C ≤ 1) :
    A = C := by
  have hm : IsLocalMax (fun l ↦ (A*l+1)-(exp l-1)*C) 0 :=
    Eventually.of_forall fun l ↦ by simpa using h l
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul A).add_const 1).sub
    ((((hasDerivAt_id' (0:ℝ)).exp).sub_const 1).mul_const C)
  simpa [sub_eq_zero] using hm.hasDerivAt_eq_zero hd

theorem power_pos (hk : 0 ≤ k) (hq : 0 ≤ q) (n : ℕ) : 0 < power k q (n+1) := by
  simp only [power,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  positivity

def radialSum (d : X → X → ℝ) (a : X) (x : Fin N → X) :=
  ∑ i, square d a (x i)

theorem tangent (B : Axes μ d R) (a : X) (hk : 0 ≤ k) (hq : 0 ≤ q) (l : ℝ)
    (x : Fin (n+1) → X) :
    (degree k q (n+1)*l+1)*W d k q a x -
      ((exp l-1)*power k q (n+1))*(W d k q a x*radialSum d a x) ≤
        exp (tilt d k q l a x)*W d k q a x := by
  have h : total d a (exp l) x ≤ (exp l-1)*radialSum d a x := by
    rw [total,radialSum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have he := log_le_sub_one_of_pos (pos (exp_pos l) (Dilation.range B a (x i)))
    rwa [J,add_sub_cancel_left] at he
  have he := mul_le_mul_of_nonneg_left h (power_pos hk hq n).le
  have ht : degree k q (n+1)*l+1-((exp l-1)*power k q (n+1))*radialSum d a x ≤
      exp (tilt d k q l a x) := by
    apply le_trans _ (add_one_le_exp _)
    unfold tilt
    linarith only [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (W_nn ..))
  exact le_of_eq (by ring)

end Laughlin.Guest
