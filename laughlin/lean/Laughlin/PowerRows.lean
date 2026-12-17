import Laughlin.PowerDet

/-! # Equivariance of the pair rows including the determinant phase -/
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

def Γ (q : ℕ) := (A.power q).Y

theorem orbit (r : Pair) (x : Space (q+1)) :
    A.Γ q (lower (curve q r) x) = lower (curve q (A.f r)) (A.Γ q x) := by
  rw [Γ,Columns.Y_lower,realizes]

theorem tested (i : Fin (m+1)) (x : Space (q+1)) :
    A.Γ q (evaluate (vector x) (seed i)) =
      A.det • evaluate (vector (A.Γ q x)) (A.f (seed i)) := by
  have he := congrArg (A.Γ q) (transform (seed i) right x)
  rw [chart,one_smul,Γ,Columns.Y_lower,A.push,Columns.Y_lower,A.realizes,transform,wedge,chart,mul_one] at he
  exact he.symm

def rotated (x : Space (q+1)) (i : Fin (2*q-2+1)) :=
  A.det • ∑ b, (A.power (2*q-2)).U i b • vector (A.Γ q x) b

theorem rows (x : Space (q+1)) (i : Fin (2*q-2+1)) :
    A.Γ q (vector x i) = A.rotated x i := by
  have he (j : Fin (2*q-2+1)) :
      A.Γ q (evaluate (vector x) (seed j)) = evaluate (A.rotated x) (seed j) := by
    rw [tested,evaluate,evaluate,← realizes,Columns.expand_sum,smul_sum]
    exact sum_congr rfl fun b _ ↦ smul_comm _ _ _
  rw [← extraction (vector x) i]
  rw [map_sum]
  simp_rw [map_smul,he,extraction]

theorem invariant (x : Space (q+1)) :
    ∑ b, ‖vector x b‖^2 = ∑ b, ‖vector (A.Γ q x) b‖^2 := by
  rw [← (A.power (2*q-2)).mix (vector (A.Γ q x))]
  exact sum_congr rfl fun i _ ↦ by
    rw [← (A.Γ q).norm_map (vector x i),rows,rotated,norm_smul,det_unit,one_mul]

theorem H_invariant (x : Space (k+2+1)) : H (k+2) (A.Γ (k+2) x) = H (k+2) x := by
  rw [← row_sum,← row_sum]
  exact (A.invariant x).symm

end Turn
end Laughlin.Occupied
