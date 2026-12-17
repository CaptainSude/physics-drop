import Laughlin.PowerSmooth

/-! # The wedge identity at an arbitrary spinor, with its determinant intact -/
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

def bend (q : ℕ) (r s : Pair) := (↑(√q):ℂ)⁻¹ • direction q r s

theorem push (q : ℕ) (r s : Pair) :
    (A.power q).act (bend q r s) = bend q (A.f r) (A.f s) := by
  rw [bend,map_smul,A.jet,bend]

theorem coefficient (r s : Pair) (h : i₁ < i₂) :
    curve q r i₁ * bend q r s i₂ - curve q r i₂ * bend q r s i₁ =
      cross r s * curve (2*q-2) r (grade h) * (Deletion.cg q (i₁.val+i₂.val) i₁.val:ℂ) := by
  simp only [curve_value,bend,Pi.smul_apply,smul_eq_mul,direction]
  have hd := determinant r s h
  have hc := cg_complex h
  change _ = _ * ((scale (grade h):ℂ) *
    (r true ^ (i₁.val+i₂.val-1) * r false ^ (2*q-2-(i₁.val+i₂.val-1)))) * _
  linear_combination (scale i₁:ℂ)*scale i₂*(↑(√q):ℂ)⁻¹ * hd +
    cross r s * r true ^ (i₁.val+i₂.val-1) * r false ^ (2*q-2-(i₁.val+i₂.val-1)) * hc

theorem adjusted (r s : Pair) (i j : Fin (q+1)) (h : i < j) (x : Space (q+1)) :
    (curve q r i * bend q r s j - curve q r j * bend q r s i) • erase j (erase i x) =
      cross r s • curve (2*q-2) r (grade h) • Deletion.cg q ((grade h).val+1) i.val •
        cut _ ((grade h).val+1-i.val) (cut _ i.val x) := by
  have hb : (grade h).val+1 = i.val+j.val := by rw [grade]; dsimp; omega
  rw [coefficient _ _ h,hb,Nat.add_sub_cancel_left,cut_val,cut_val,← Complex.coe_smul,
    smul_smul,smul_smul,mul_assoc]

def vector (x : Space (q+1)) (b : Fin (2*q-2+1)) := row q (b.val+1) x

theorem transform (r s : Pair) (x : Space (q+1)) :
    lower (bend q r s) (lower (curve q r) x) = cross r s • evaluate (vector x) r := by
  rw [wedge_sum,evaluate]
  simp_rw [vector,row_apply,smul_sum]
  exact by_degree _ _ (fun i j hi ↦ adjusted r s i j hi x)

end Turn
end Laughlin.Occupied
