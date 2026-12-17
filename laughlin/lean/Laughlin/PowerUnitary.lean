import Laughlin.PowerRecovery

/-! # The spin-q/2 representation constructed from coherent columns -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {i₁ i₂ : Fin (q+1)}

structure Turn where
  f : Pair →ₗ[ℂ] Pair
  metric : ∀ r s, Transport.Orbital.inner (f r) (f s) = Transport.Orbital.inner r s

namespace Turn
variable (A : Turn)

def entry (i : Fin (q+1)) : Fin (q+1) → ℂ := ∑ j, dual i j • curve q (A.f (seed j))

theorem entry_dot (i : Fin (q+1)) (r : Pair) :
    dot (A.entry i) (curve q (A.f r)) = curve q r i := by
  rw [entry,← delta_dot i (curve q r)]
  simp_rw [dot_left,curve_dot,A.metric]

theorem entry_gram (i j : Fin (q+1)) :
    dot (A.entry i) (A.entry j) = if i = j then 1 else 0 := by
  conv_lhs => rhs; rw [entry]
  rw [dot_right]
  simp_rw [entry_dot,recover,eq_comm (a := j) (b := i)]

def power (q : ℕ) : Columns (q+1) where
  U := A.entry
  axes := A.entry_gram

theorem realizes (q : ℕ) (r : Pair) : (A.power q).act (curve q r) = curve q (A.f r) := by
  have he : (fun i ↦ dot ((A.power q).U i) (curve q (A.f r))) = curve q r :=
    funext fun i ↦ A.entry_dot i r
  exact (congrArg (A.power q).act he.symm).trans ((A.power q).reconstruct _)

theorem identity (hf : ∀ r, A.f r = r) (i j : Fin (q+1)) :
    (A.power q).U i j = if i = j then 1 else 0 := by
  change A.entry i j = _
  simp only [entry,hf,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,recover]

end Turn
end Laughlin.Occupied
