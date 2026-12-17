import Laughlin.UnitSmooth
import Laughlin.FockGrid

/-! # Explicit resolving coefficients for the symmetric spin powers -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {i₁ i₂ : Fin (q+1)}

def curve (q : ℕ) (r : Pair) := pack (ground q r)

theorem curve_value (r : Pair) (i : Fin (q+1)) :
    curve q r i = (scale i:ℂ) * mono r i := top r i

theorem curve_dot (q : ℕ) (r s : Pair) :
    dot (curve q r) (curve q s) = Transport.Orbital.inner r s ^ q := by
  have he : project (ground q r) = ground q r := fixed q r false
  rw [curve,curve,pairing he,ground_read]

theorem curve_smul (q : ℕ) (r : Pair) (z : ℂ) : curve q (z • r) = z^q • curve q r := by
  rw [curve,curve,rescale,pack_scale]

def seed (i : Fin (q+1)) : Pair := fun b ↦ if b then Interpolation.node q i else 1
def dual (i j : Fin (q+1)) := (scale i:ℂ)⁻¹ * (Interpolation.basis q j).coeff i.val

open Polynomial Interpolation in
theorem recover (i k : Fin (q+1)) :
    (∑ j, dual i j * curve q (seed j) k) = if i = k then 1 else 0 := by
  have hp : (X ^ k.val : Polynomial ℂ).natDegree ≤ q := by
    rw [natDegree_X_pow]; exact Nat.le_of_lt_succ k.isLt
  have he := congrArg (fun P : Polynomial ℂ ↦ P.coeff i.val) (interpolate hp)
  simp only [coeff_X_pow,finset_sum_coeff,coeff_C_mul,eval_pow,eval_X] at he
  trans (scale i:ℂ)⁻¹ * (scale k:ℂ) *
    (∑ j, node q j ^ k.val * (basis q j).coeff i.val)
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [dual,curve_value,mono,seed,↓reduceIte,Bool.false_eq_true,one_pow,mul_one]
    ring
  rw [← he]
  by_cases h : i = k
  · subst k
    rw [if_pos rfl,if_pos rfl,mul_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')]
  rw [if_neg h,if_neg (mt Fin.ext h),mul_zero]

end Laughlin.Occupied
