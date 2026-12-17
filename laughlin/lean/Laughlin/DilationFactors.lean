import Laughlin.DilationArea

/-! # Contributions of the area, the guest charge, and each electron pair -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Dilation
variable {t : ℝ}
open Tracer.Plasma Finset
variable {n m : ℕ} {l k : ℝ}

def shift (d : X → X → ℝ) (a : X) (t : ℝ) (x : X) :=
  log (J t (square d a x))
def total (d : X → X → ℝ) (a : X) (t : ℝ) (x : Fin n → X) :=
  ∑ i, shift d a t (x i)

theorem shift_exp (G : SphereArea μ d) (ht : 0 < t) (a x : X) :
    exp (shift d a t x) = J t (square d a x) :=
  exp_log (pos ht ⟨sq_nonneg _,pow_le_one₀ ((G.area a).nn x) (G.unit a x)⟩)

theorem area_weight (B : Axes μ d R) (ht : 0 < t) (a x : X) :
    weight d a t x = exp (log t-2*shift d a t x) := by
  rw [exp_sub,exp_log ht,two_mul,exp_add,shift_exp B.area ht,← sq]
  rfl

theorem product_area (B : Axes μ d R) (ht : 0 < t) (a : X) (x : Fin n → X) :
    (∏ i, ENNReal.ofReal (weight d a t (x i))) =
    ENNReal.ofReal (exp (n*log t-2*total d a t x)) := by
  simp_rw [area_weight B ht]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (exp_pos _).le),
    ← exp_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,total]

theorem one_point (B : Axes μ d R) (ht : 0 < t) (a x : X) :
    d a (move B a t x)^2 = exp (log t-shift d a t x) * d a x^2 := by
  rw [exp_sub,exp_log ht,shift_exp B.area ht,div_mul_eq_mul_div]
  exact radial B ht _ _

theorem product_one (B : Axes μ d R) (ht : 0 < t) (a : X) (x : Fin n → X) :
    insertion d a (move B a t ∘ x) =
      exp (n*log t-total d a t x) * insertion d a x := by
  simp only [insertion, Function.comp_apply,one_point B ht]
  rw [prod_mul_distrib,← exp_sum,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,total]

theorem scaled (B : Axes μ d R) (ht : 0 < t) (a x y : X) :
    d (move B a t x) (move B a t y) =
    exp ((log t-shift d a t x-shift d a t y)/2) * d x y := by
  have sqrt_exp (u : ℝ) : √(exp u) = exp (u/2) := by
    rw [← sqrt_sq (exp_pos (u/2)).le,sq,← exp_add,add_halves]
  rw [distortion B ht,← sqrt_exp,exp_sub,exp_sub,exp_log ht,shift_exp B.area ht,
    shift_exp B.area ht,div_div]
  rw [sqrt_div (by positivity),sqrt_mul (pos ht (range B a x)).le]

end Dilation
end Laughlin.Sphere
