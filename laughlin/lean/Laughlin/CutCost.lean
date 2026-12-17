import Laughlin.CutRegions

/-! # A common budget for the first spectral moment and the light cone -/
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
variable {L R : Reach O} {Z : Type*} [MeasurableSpace Z]
  {ρ : Measure Z} {M : ℝ} (D : FieldEquation O ν)

variable {Y' : Type*} [MeasurableSpace Y'] {σ : Measure Y'}
namespace Cut
variable (G : Cut L R ρ σ A d M)

def fee (C M : ℝ) := 32*C*M

theorem fee_large (hc : 1 ≤ C) (hm : 1 ≤ M) : 1 ≤ fee C M :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hm

include D G
theorem travel (ha : Local L A) (hb : Local R B) (hc : A*B = B*A) (hm : 1 ≤ M) (t) :
    ‖minus B (U.τ t A)‖ ≤ fee C M * exp (-(1/4)*d) * exp ((speed C+1)*|t|) := by
  apply (G.separate D ha hb hc t).trans
  rw [add_mul (speed C),one_mul,exp_add]
  have hp := O.pos
  have hf := zero_le_one.trans hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show |t| ≤ exp |t| by linarith only [Real.add_one_le_exp |t|]) (exp_pos _).le)
      (by unfold fee; positivity))
  exact le_of_eq (by unfold power fee; ring)

omit G in
theorem fixed (P : Layer L ρ M) (ha : Local L A) : ‖minus P.gen A‖ ≤ 8*C*M := by
  have he := P.estimate D ha (s := 0) (t := 0) (d := 0)
    (fun z ↦ by rw [zero_div]; exact L.nn _) (fun _ ↦ le_rfl) le_rfl
  simpa [U.start,power] using he

theorem first {w : E} (hw : w ∈ F) (hu : ‖w‖ = 1) (ha : Local L A) (hm : 1 ≤ M) :
    ‖S.generator (A w)‖ ≤ fee C M := by
  have ht := G.outside 0
  rw [U.start] at ht
  have he : minus (U.J * hamiltonian S) A = minus G.close.gen A + minus G.away.gen A := by
    rw [← ht]; unfold minus; noncomm_ring
  have hi : U.J (S.generator (A w)) = minus (U.J * hamiltonian S) A w := by
    simp only [minus,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ham_apply,
      S.generator_ground hw,map_zero,sub_zero]
  rw [← U.norm_J (S.generator (A w)),hi,he]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [hu,mul_one]
  apply (norm_add_le ..).trans
  apply (add_le_add (fixed D G.close ha) (fixed D G.away ha)).trans
  unfold fee
  linarith only [mul_nonneg O.pos.le (zero_le_one.trans hm)]

end Cut
end Laughlin.Bulk

