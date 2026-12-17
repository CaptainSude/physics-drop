import Laughlin.PowerUnitary

/-! # Differentiability in the rotation and the first spinor jet -/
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

theorem smooth {t : ℝ} (M : ℝ → Turn)
    (hm : ∀ r b, DifferentiableAt ℝ (fun u ↦ (M u).f r b) t) (i j : Fin (q+1)) :
    DifferentiableAt ℝ (fun u ↦ ((M u).power q).U i j) t := by
  change DifferentiableAt ℝ (fun u ↦ (M u).entry i j) t
  simp only [entry,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,curve_value,mono]
  refine DifferentiableAt.fun_sum fun b _ ↦ ?_
  exact (differentiableAt_const _).mul ((differentiableAt_const _).mul
    (((hm _ true).pow _).mul ((hm _ false).pow _)))

def direction (q : ℕ) (r s : Pair) (i : Fin (q+1)) := (scale i:ℂ) * tangent r s i

theorem differential (r s : Pair) (i : Fin (q+1)) :
    HasDerivAt (fun z ↦ curve q (change r s z) i) (direction q r s i) 0 := by
  simp_rw [curve_value,mono]
  have h := ((vary r s true).fun_pow i.val).fun_mul ((vary r s false).fun_pow (q-i.val))
  simp only [change,zero_mul,zero_add] at h
  exact h.const_mul _

theorem change_f (r s : Pair) (z : ℂ) : A.f (change r s z) = change (A.f r) (A.f s) z := by
  change A.f (z • s + r) = z • A.f s + A.f r
  rw [map_add,map_smul]

theorem jet (q : ℕ) (r s : Pair) :
    (A.power q).act (direction q r s) = direction q (A.f r) (A.f s) := by
  funext i
  have he (z : ℂ) : curve q (change (A.f r) (A.f s) z) i =
      ∑ j, curve q (change r s z) j * (A.power q).U j i := by
    rw [← change_f,← realizes,Columns.at_slot]
  have hd := differential (A.f r) (A.f s) i
  simp_rw [he] at hd
  rw [Columns.at_slot]
  exact (HasDerivAt.fun_sum (u := univ) (fun j _ ↦
    (differential r s j).mul_const ((A.power q).U j i))).unique hd

end Turn
end Laughlin.Occupied
