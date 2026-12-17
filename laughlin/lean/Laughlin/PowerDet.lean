import Laughlin.PowerBend

/-! # The phase on pair rows is the spinor determinant -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {i₁ i₂ : Fin (q+1)}
namespace Turn
variable (A : Turn)

def pair (a b : ℂ) : Pair := fun i ↦ if i then b else a
def left : Pair := pair 1 0
def right : Pair := pair 0 1

theorem split (r : Pair) : r false • left + r true • right = r := by
  funext i
  cases i <;> simp [left,right,pair]

theorem components (r : Pair) :
    A.f r = r false • A.f left + r true • A.f right := by
  rw [← map_smul,← map_smul,← map_add,split]

def det := cross (A.f left) (A.f right)

theorem wedge (r s : Pair) : cross (A.f r) (A.f s) = A.det * cross r s := by
  rw [components,components A s]
  simp only [det,cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem gram_det (r s : Pair) :
    cross r s * conj (cross r s) = Transport.Orbital.inner r r * Transport.Orbital.inner s s -
      Transport.Orbital.inner r s * Transport.Orbital.inner s r := by
  simp only [cross,Transport.Orbital.inner,map_sub,map_mul]
  ring

theorem det_unit : ‖A.det‖ = 1 := by
  have he : A.det * conj A.det = 1 := by
    rw [det,gram_det,A.metric,A.metric,A.metric,A.metric,← gram_det]
    simp [left,right,pair,cross]
  rw [Complex.mul_conj,← Complex.sq_norm] at he
  have hr : ‖A.det‖^2 = 1 := by exact_mod_cast he
  nlinarith only [hr,norm_nonneg A.det]

theorem chart (i : Fin (q+1)) : cross (seed i) right = 1 := by
  simp [cross,seed,right,pair]

end Turn
end Laughlin.Occupied
