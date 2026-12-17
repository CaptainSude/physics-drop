import Laughlin.SymmetricCount

/-! # Normalized tensor components and orthogonal projection onto the symmetric power -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def pack (z : Block q) (p : Fin (q+1)) := (scale p:ℂ)⁻¹ * ∑ σ ∈ group p, z σ

def unpack (a : Fin (q+1) → ℂ) : Block q := fun σ ↦ (scale (label σ):ℂ)⁻¹ * a (label σ)

theorem pack_add (z w : Block q) : pack (z+w) = pack z + pack w := by
  funext i
  simp only [pack,Pi.add_apply,sum_add_distrib,mul_add]

theorem pack_scale (c : ℂ) (z : Block q) : pack (c • z) = c • pack z := by
  funext i
  simp only [pack,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_left_comm c]

theorem pack_value (z : Block q) (g : Fin (q+1) → ℂ)
    (h : ∀ σ, z σ = g (label σ)) (p : Fin (q+1)) :
    pack z p = (scale p:ℂ)*g p := by
  have he : ∑ σ ∈ group p, z σ = ∑ _σ ∈ group p, g p :=
    sum_congr rfl fun σ hσ ↦ by rw [h,(mem_filter.mp hσ).2]
  have hn := Complex.ofReal_ne_zero.mpr (scale_pos p).ne'
  rw [pack,he,sum_const,nsmul_eq_mul,group_card,← scale_sq,← mul_assoc,sq,
    inv_mul_cancel_left₀ hn]

theorem undo (a : Fin (q+1) → ℂ) : pack (unpack a) = a := by
  funext p
  rw [pack_value (unpack a) (fun i ↦ (scale i:ℂ)⁻¹ * a i) (fun _ ↦ rfl),
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (scale_pos p).ne')]

theorem pack_inner (a : Fin (q+1) → ℂ) (z : Block q) :
    read (unpack a) z = dot a (pack z) := by
  rw [Transport.Orbital.read,← sum_fiberwise univ label,dot]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [pack,← mul_assoc,mul_sum]
  refine sum_congr rfl fun σ hσ ↦ ?_
  rw [unpack,(mem_filter.mp hσ).2,map_mul,map_inv₀,Complex.conj_ofReal,mul_comm _ (conj _)]

theorem unpack_inner (a b : Fin (q+1) → ℂ) :
    read (unpack a) (unpack b) = dot a b := by rw [pack_inner,undo]

theorem unpack_norm (a : Fin (q+1) → ℂ) :
    Spin.lengthSq q (unpack a) = ∑ i, ‖a i‖^2 := by
  apply Complex.ofReal_injective
  rw [← dot_square,← unpack_inner,Spin.lengthSq,Complex.ofReal_sum,Transport.Orbital.read]
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm]

end Laughlin.Occupied
