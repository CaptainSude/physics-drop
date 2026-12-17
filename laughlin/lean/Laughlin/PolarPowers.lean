import Laughlin.Collisions
import Laughlin.ProductChart

/-! # Orthogonality of the coherent spinor entries in the orbital measure -/
noncomputable section
namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
  {μ : Measure ℂ} (M : Rim.Moments μ q) (D : Rim.Radial μ)

def monomial (i : Fin (q+1)) (t : ℂ) := curve q (Cut.site t) i

theorem basis_value (i : Fin (q+1)) (t : ℂ) :
    monomial i t = (scale i:ℂ)*t^i.val := by
  simp [monomial,curve_value,mono,Cut.site,Turn.pair]

theorem prod_value (i l : Fin (q+1)) (t : ℂ) :
    conj (monomial i t) * monomial l t =
      (scale i:ℂ)*scale l*Rim.cross l.val i.val t := by
  rw [basis_value,basis_value,map_mul,Complex.conj_ofReal,Rim.cross]
  ring

include M in
theorem prod_integrable (i l : Fin (q+1)) :
    Integrable (fun z ↦ conj (monomial i z) * monomial l z) μ := by
  simp_rw [prod_value]
  exact (M.cross_int (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ i.isLt)).const_mul _

include M D in
theorem orthogonal (i l : Fin (q+1)) :
    (∫ z, conj (monomial i z) * monomial l z ∂μ) = if i = l then 1 else 0 := by
  simp_rw [prod_value]
  rw [integral_const_mul]
  have hi := Nat.le_of_lt_succ i.isLt
  have hl := Nat.le_of_lt_succ l.isLt
  split
  next he =>
    subst l
    simp_rw [Rim.cross_self]
    rw [← sq,scale_sq,integral_complex_ofReal,M.moment i.val hi,Complex.ofReal_inv,
      Complex.ofReal_natCast,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')]
  next he =>
    rw [D.off hl hi (fun h ↦ he (Fin.ext h.symm)),mul_zero]

end Laughlin.Occupied.Polar
