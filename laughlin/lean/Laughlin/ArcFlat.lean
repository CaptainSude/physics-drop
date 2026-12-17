import Laughlin.ArcAngle

/-! # The moving spinor has zero inner product with its derivative -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}

theorem pair_scale (c d : ℂ) (u v : Pair) :
    br (c • u) (d • v) = conj c * d * br u v := by
  simp only [Transport.Orbital.inner,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem unitarity (a : ℝ → Pair) (t : ℝ) : conj (unit a t) * unit a t = 1 := by
  rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,unit_norm]
  norm_num

theorem parallel_norm (hu : ∀ t, br (a t) (a t) = 1) (t : ℝ) :
    br (parallel a t) (parallel a t) = 1 := by
  rw [parallel,pair_scale,unitarity,hu,one_mul]

theorem horizontal (ha : ContDiff ℝ 2 a) (hu : ∀ t, br (a t) (a t) = 1) (t : ℝ) :
    br (parallel a t) (deriv (parallel a) t) = 0 := by
  have hd := (ha.differentiable (by norm_num) t).hasDerivAt
  have he : HasDerivAt (parallel a)
      (unit a t • deriv a t + (unit a t * (rate a t * I)) • a t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    exact ((unit_deriv ha t).mul (hasDerivAt_pi.mp hd i)).congr_deriv (add_comm ..)
  have hadd (u v w : Pair) : br u (v+w) = br u v + br u w := by
    simp only [Transport.Orbital.inner,Pi.add_apply]; ring
  rw [he.deriv,parallel,hadd,pair_scale,pair_scale,hu,← mul_assoc,unitarity,one_mul,one_mul,
    mul_one,rate,ofReal_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero]
  exact (by simpa only [radial_zero ha hu,ofReal_zero,zero_add] using
    (Complex.re_add_im (br (a t) (deriv a t))).symm)

end Laughlin.Spin.Arc
