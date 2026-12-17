import Laughlin.SymmetricProjection

/-! # The spin norm downstairs equals the projected tensor norm upstairs -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def project (z : Block q) := unpack (pack z)

theorem inner_sq (z : Block q) : read z z = (↑(Spin.lengthSq q z):ℂ) := by
  rw [Transport.Orbital.read,Spin.lengthSq,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm]

theorem residual (z : Block q) : read (project z) (z-project z) = 0 := by
  have he : read (project z) z = read (project z) (project z) := by
    rw [project,pack_inner,unpack_inner]
  rw [Transport.Orbital.read]
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr he

theorem add_sq (z w : Block q) (h : read z w = 0) :
    Spin.lengthSq q (z+w) = Spin.lengthSq q z + Spin.lengthSq q w := by
  have ht : read w z = 0 := by rw [hermitian,h,map_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← inner_sq,← inner_sq,← inner_sq]
  have he : read (z+w) (z+w) = read z z + read w z + (read z w + read w w) := by
    simp only [Transport.Orbital.read,Pi.add_apply,map_add,add_mul,mul_add,sum_add_distrib]
  rw [he,h,ht,add_zero,zero_add]

theorem orthogonal (z : Block q) :
    Spin.lengthSq q (project z) + Spin.lengthSq q (z-project z) = Spin.lengthSq q z := by
  rw [← add_sq _ _ (residual z),add_sub_cancel]

theorem symmetric (z : Block q) (g : Fin (q+1) → ℂ) (h : ∀ σ, z σ = g (label σ)) :
    project z = z := by
  funext σ
  rw [project,unpack,pack_value z g h,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (scale_pos _).ne'),h]

theorem pairing (hz : project z = z) (w : Block q) :
    dot (pack z) (pack w) = read z w := by
  rw [← pack_inner,show unpack (pack z) = z from hz]

end Laughlin.Occupied
