import Laughlin.OccupationVacuum

/-! # A homogeneous Wronskian identity valid at both chart poles -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {l j' : Fin (q+1)} {i₀ j₀ : ℕ}
open scoped ComplexConjugate

def cross (r s : Pair) := r false * s true - r true * s false

theorem factor (u : ℂ) (i j : ℕ) :
    u^i * ((j:ℂ) * u^(j-1)) = (j:ℂ) * u^(i+j-1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,show i+j.succ-1 = i+j by omega,pow_add]
    ring

theorem distribute (r s : Pair) (i j : Fin (q+1)) :
    mono r i * tangent r s j =
      (j.val:ℂ) * r true ^ (i.val+j.val-1) * r false ^ (q-i.val+(q-j.val)) * s true +
      (↑(q-j.val:ℕ):ℂ) * r false ^ (q-i.val+(q-j.val)-1) * r true ^ (i.val+j.val) * s false := by
  rw [mono,tangent,← factor,← factor,pow_add,pow_add]
  ring

theorem determinant (r s : Pair) (h : l < j') :
    mono r l * tangent r s j' - mono r j' * tangent r s l =
      ((j'.val:ℂ) - l.val) * r true ^ (l.val+j'.val-1) *
        r false ^ (2*q-2-(l.val+j'.val-1)) * cross r s := by
  have h₁ : 0 < l.val+j'.val := by omega
  have h₂ : 0 < q-l.val+(q-j'.val) := by omega
  have h₃ : q-l.val+(q-j'.val)-1 = 2*q-2-(l.val+j'.val-1) := by omega
  rw [distribute,distribute,Nat.add_comm j'.val l.val,Nat.add_comm (q-j'.val),
    Nat.cast_sub (Nat.le_of_lt_succ j'.isLt),Nat.cast_sub (Nat.le_of_lt_succ l.isLt),
    ← h₃,cross]
  have ha := pow_succ' (r true) (l.val+j'.val-1)
  have hb := pow_succ' (r false) (q-l.val+(q-j'.val)-1)
  rw [Nat.sub_add_cancel h₁] at ha
  rw [Nat.sub_add_cancel h₂] at hb
  rw [ha,hb]
  ring

end Laughlin.Occupied
