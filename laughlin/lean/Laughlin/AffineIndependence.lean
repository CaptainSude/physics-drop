import Laughlin.PluralChart

/-! # Each simple pin is independent down to the degree of the divisor -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)
variable {p : Config m}

theorem affine_independent (hm : m ≤ q) (hp : Function.Injective p) :
    Function.Injective (combine (points (sites p) q)) := by
  have read (i : Fin m) (x : Fin m → ℂ) :
      dot (Cut.vector q 1 (Lagrange.basis univ p i)) (combine (points (sites p) q) x) =
        x i := by
    have hd : (Lagrange.basis univ p i).natDegree ≤ q := by
      rw [Lagrange.natDegree_basis hp.injOn (mem_univ i),card_univ,Fintype.card_fin]
      omega
    change dot _ (∑ j, x j • points (sites p) q j) = _
    rw [dot_right,sum_eq_single i]
    · change x i * Cut.form _ (site (p i)) = _
      rw [chart_form hd,Lagrange.eval_basis_self hp.injOn (mem_univ i),mul_one]
    · intro j hj hne
      change x j * Cut.form _ (site (p j)) = _
      rw [chart_form hd,Lagrange.eval_basis_of_ne (v := p) hne.symm hj,mul_zero]
    · simp
  intro x y e
  funext i
  exact (read i x).symm.trans ((congrArg _ e).trans (read i y))

theorem lower_chart (q) (w : Space (q+1)) (p : Config m) (i) :
    lower (points (sites p) q i) w =
      (normFactor (p i) : ℂ)^q • lower (points (projective B o p) q i) w := by
  rw [points,sites,site_val,scale_ray B o,curve_smul,lower_apply,lower_apply,smul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,smul_smul]
  rfl

end Laughlin.Occupied.Mobile
