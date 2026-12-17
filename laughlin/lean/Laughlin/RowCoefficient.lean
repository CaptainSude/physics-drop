import Laughlin.RowDeterminant

/-! # Normalizing the coherent wedge to the Clebsch–Gordan coefficient -/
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

def grade (h : l < j') : Fin (2*q-2+1) := ⟨l.val+j'.val-1,by omega⟩

theorem cg_real (h : l < j') :
    scale l * scale j' * (√q)⁻¹ * ((j'.val:ℝ)-l.val) =
      scale (grade h) * Deletion.cg q (l.val+j'.val) l.val := by
  have hq : 0 < q := by omega
  have he : 0 < (2*q-2).choose (l.val+j'.val-1) :=
    Nat.choose_pos (by omega)
  have hj : Deletion.jump (l.val+j'.val) l.val = (j'.val:ℝ)-l.val := by
    rw [Deletion.jump,Nat.cast_add]; ring
  simp only [scale,grade,Deletion.cg,hj,Deletion.mass,Deletion.flux,Deletion.bin,
    Nat.add_sub_cancel_left]
  rw [sqrt_div (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity)]
  have hn : √(↑((2*q-2).choose (l.val+j'.val-1)):ℝ) ≠ 0 := by positivity
  field_simp

theorem cg_complex (h : l < j') :
    (scale l:ℂ) * scale j' * (↑(√q):ℂ)⁻¹ * ((j'.val:ℂ)-l.val) =
      (scale (grade h):ℂ) * (Deletion.cg q (l.val+j'.val) l.val:ℂ) := by
  exact_mod_cast cg_real h

theorem coefficient_identity (r : Pair) (h : l < j') :
    pack (ground q r) l * pack (excited q r) j' -
    pack (ground q r) j' * pack (excited q r) l =
    (scale (grade h):ℂ) * (Deletion.cg q (l.val+j'.val) l.val:ℂ) *
      mono r (grade h) * cross r (mate r) := by
  rw [top,top,first_mode,first_mode,← cg_complex h]
  have hd := determinant r (mate r) h
  change _ = _ * (r true ^ (l.val+j'.val-1) * r false ^ (2*q-2-(l.val+j'.val-1))) * _
  linear_combination (scale l:ℂ)*scale j'*(↑(√q):ℂ)⁻¹ * hd

end Laughlin.Occupied
