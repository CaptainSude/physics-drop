import Laughlin.LinkRows

/-! # The Fock Hamiltonians coincide at every flux -/
noncomputable section
namespace Laughlin.Occupied.Link
open Finset Real
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
variable {q p : ℕ}
local notation "FMat" => OAI.LaughlinFock.FockMatrix
local notation "Orb" => OAI.LaughlinFock.Orbital

open OAI.LaughlinFock (hamiltonian pairAnnihilator FockInequality gammaStar)
open Filter

theorem hamiltonian_eq (q : ℕ) : realize q (hamiltonian q) = Source.operator q := by
  rw [hamiltonian, map_sum, Source.operator, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro p hp
  rw [Nat.add_comm 1 p, Source.B_eq (show p+1 ∈ Ico 1 (2*q) from
    mem_Ico.mpr (by have := mem_range.mp hp; omega)),
    product, adjoint, row_eq (mem_range.mp hp), map_neg]
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, map_neg, neg_neg]

theorem translate {γ : ℝ} (h : FockInequality q γ) : Source.bound γ q := by
  intro x
  rw [← hamiltonian_eq]
  exact square _ _ h x

/-- Change only the type of the lower cutoff and the notation for the tail. -/
theorem from_integer_cutoff {γ : ℝ}
    (h : ∃ Q₀ : ℤ, 1 ≤ Q₀ ∧ ∀ Q : ℤ, Q₀ ≤ Q → FockInequality Q.toNat γ) :
    ∀ᶠ q : ℕ in atTop, Source.bound γ q := by
  obtain ⟨Q₀,_,hQ⟩ := h
  filter_upwards [eventually_ge_atTop Q₀.toNat] with q hq
  apply translate
  simpa only [Int.toNat_natCast] using hQ q (by omega)

end Laughlin.Occupied.Link
