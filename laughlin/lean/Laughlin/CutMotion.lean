import Laughlin.BulkVariation

/-! # Keeping the part of the generator near the first observable -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Split

omit [FiniteDimensional ℝ E] in
theorem double (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ b) : ‖minus A B‖ ≤ 2*b :=
  (norm_sub_le ..).trans ((add_le_add (product_bound ha hb)
    (product_bound hb ha)).trans_eq (by ring))

omit [FiniteDimensional ℝ E] in
theorem source (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hw : ‖minus W B‖ ≤ r) (hv : ‖minus (J-W) A‖ ≤ a) :
    ‖minus (minus J A) B - minus W (minus A B)‖ ≤ 2*a + 2*r := by
  have he : minus (minus J A) B - minus W (minus A B) =
      minus (minus (J-W) A) B - minus A (minus W B) := by
    unfold minus; noncomm_ring
  rw [he]
  apply (norm_sub_le ..).trans
  rw [swap]
  exact add_le_add (double hb hv) (double ha hw)

theorem current (U : Flow S) (A : Op E) (t) :
    HasDerivAt (fun s ↦ U.τ s A) (minus (U.J * hamiltonian S) (U.τ t A)) t := by
  refine (drift_at U A t).congr_deriv ?_
  simp only [drift,minus,Flow.τ,sub_mul,mul_sub]
  simp only [mul_assoc]
  rw [← mul_assoc (U.Q t) U.J,← U.i_comm,mul_assoc,← mul_assoc (U.Q t) (hamiltonian S),
    ← U.ham_comm,mul_assoc,← mul_assoc (U.Q (-t)) U.J,← U.i_comm,mul_assoc,
    ← U.ham_comm (-t)]

theorem cut (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : A*B = B*A)
    (hs : star W = -W) (hw : ‖minus W B‖ ≤ r)
    (hv : ∀ x, |x| ≤ |t| → ‖minus (U.J * hamiltonian S - W) (U.τ x A)‖ ≤ r) :
    ‖minus B (U.τ t A)‖ ≤ (2*r + 2*r) * |t| := by
  have hd (x) : HasDerivAt (fun s ↦ minus (U.τ s A) B)
      (minus (minus (U.J * hamiltonian S) (U.τ x A)) B) x :=
    by
      have hh := current U A x
      exact (hh.mul_const B).sub (hh.const_mul B)
  rw [swap]
  exact variation (f := fun s ↦ minus (U.τ s A) B) (t := t)
    (f' := fun x ↦ minus (minus (U.J * hamiltonian S) (U.τ x A)) B) hs
    (by simp only [U.start,minus,hc,sub_self]) hd
    (fun x hx ↦ source ((U.contraction x _).trans ha) hb hw (hv x hx))

end Laughlin.Bulk

