import Laughlin.BargmannSchwarz

/-! # The bounded two-body Hamiltonian on the planar sector -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
namespace Pair
open ContinuousLinearMap

def rows (n : ℕ) : exterior (n+2) →ₗ[ℂ] L2 (Key n) :=
  (Finsupp.linearCombination ℂ basisRow).domRestrict _

theorem norm_rows (x : exterior (n+2)) :
    ‖rows n x‖ ≤ √(count n) * ‖insert _ x‖ := by
  let A := page x
  have he : read A = rows n x := by rw [read,show A = page x from rfl,page_raw]; rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (count_pos n).le,square,← he]
  by_cases h : ‖read A‖ = 0
  · rw [h,zero_pow (by decide)]
    exact mul_nonneg (count_pos n).le ((sq_nonneg _).trans_eq (square _))
  have ht := test A (read A)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (_root_.norm_nonneg _),sq (‖read A‖^2),← mul_assoc,mul_comm (sheetPlane.mass A A)] at ht
  exact le_of_mul_le_mul_right ht (sq_pos_of_ne_zero h)

def detector (n : ℕ) : H (n+2) →L[ℂ] L2 (Key n) := (extend _ _ (@norm_rows n)).choose

theorem detector_insert (x : exterior (n+2)) : detector n (insert _ x) = rows n x :=
  (extend _ _ (@norm_rows n)).choose_spec x

theorem detector_ket {A : Sheet (n+2)} (ha : A ∈ (core (n+2)).sheets) :
    detector n (ket A) = read A := by
  rw [ket_eq ha,detector_insert]
  rfl

def interaction : (n : ℕ) → H (n+1) →L[ℂ] H (n+1)
  | 0 => 0
  | n+1 => (adjoint (detector n)).comp (detector n)

theorem matrix {A B : Sheet (n+1)} (ha : A ∈ (core (n+1)).sheets)
    (hb : B ∈ (core (n+1)).sheets) :
    (inner ℂ (ket A) (interaction n (ket B))).re = A.matrix B (pairEntry flat) := by
  cases n with
  | zero => simp [interaction,Sheet.matrix,pairEntry]
  | succ n =>
    rw [interaction,comp_apply,adjoint_inner_right,detector_ket ha,detector_ket hb]
    exact real_form gram A B

end Pair
end Laughlin.Bargmann
