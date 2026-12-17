import Laughlin.MonopoleTable

/-! # Homogeneous and antihomogeneous spin factors -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}

def base (j : Fin (q+1)) : Pair → ℂ :=
  Cut.form (Cut.vector q 1 (Interpolation.basis q j))

theorem base_continuous (j : Fin (q+1)) : Continuous (base j) := Cut.continuous_form _

theorem base_site (j : Fin (q+1)) (z : ℂ) :
    base j (Cut.site z) = (Interpolation.basis q j).eval z :=
  Cut.chart_form (Interpolation.degree _).le z

theorem base_scale (j : Fin (q+1)) (c : ℂ) (r : Pair) :
    base j (c • r) = c^q * base j r := by
  simp only [base,Cut.form,curve_smul,Occupied.dot,Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_sum]

theorem base_zero (j : Fin (0+1)) (r : Pair) : base j r = 1 := by
  have he : Interpolation.basis 0 j = Polynomial.C 1 := by
    have hd := Interpolation.degree j
    calc
      _ = Polynomial.C ((Interpolation.basis 0 j).eval (Interpolation.node 0 j)) := by
        conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd
      _ = _ := congrArg _ (Lagrange.eval_basis_self (Interpolation.distinct 0).injOn (mem_univ j))
  refine Cut.across (base_continuous j) (continuous_const (y := (1:ℂ))) (fun w hw ↦ ?_) r
  change base j w = 1
  conv_lhs => rw [← Cut.site_eq hw,base_scale,base_site,he,Polynomial.eval_C,pow_zero,one_mul]

theorem bounded (x : Point) : ‖x.val‖ ≤ 1 := by
  have he := x.property.1
  rw [Turn.square] at he
  have hs : ‖x.val false‖^2 + ‖x.val true‖^2 = 1 := by exact_mod_cast he
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  cases i <;> nlinarith [sq_nonneg ‖x.val true‖,sq_nonneg ‖x.val false‖]

end Laughlin.Occupied.Mobile
