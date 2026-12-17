import Laughlin.LinkMatrices

/-! # The same signed removal map in both occupation bases -/
noncomputable section
namespace Laughlin.Occupied.Link
open Finset Real
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
variable {q p : ℕ}
local notation "FMat" => OAI.LaughlinFock.FockMatrix
local notation "Orb" => OAI.LaughlinFock.Orbital

open OAI.LaughlinFock (annihilator Occupation)

/-- There is exactly one possible source column for a nonzero entry
in a fixed row of the annihilator. -/
theorem column (j : Orb q) (A B : Occupation q)
    (h : B ≠ insert j A) : annihilator q j A B = 0 := by
  apply if_neg
  rintro ⟨hj,rfl⟩
  exact h (insert_erase hj).symm

theorem removal (j : Orb q) : realize q (annihilator q j) = erase j := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro A
  rw [realize_apply, erase_apply]
  change (∑ B, annihilator q j A B * x B) = _
  rw [sum_eq_single (insert j A) (fun B _ e => by rw [column j A B e,zero_mul])
    (fun h => (h (mem_univ _)).elim)]
  by_cases hj : j ∈ A
  · rw [if_pos hj]
    have h : A ≠ (insert j A).erase j := fun e =>
      notMem_erase j (insert j A) (e ▸ hj)
    rw [annihilator, if_neg (fun z => h z.2), zero_mul]
  · rw [if_neg hj, annihilator, if_pos ⟨mem_insert_self ..,(erase_insert hj).symm⟩]
    have he := sgn_self j (insert j A)
    rw [erase_insert hj] at he
    exact congrArg (· * x (insert j A)) he.symm

end Laughlin.Occupied.Link
