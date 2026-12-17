import Laughlin.FlatTests

/-!
# The planar Hilbert space at fixed particle number

We only use density of the finite polynomials and their ordinary
matrix elements. Neither a planar gap nor a bound on leakage
is included here. All inner products in estimates are real parts.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure ChartSpace (D : Core n) (s : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ket : Sheet n → E
  K : E →L[ℂ] E
  dense : DenseRange (fun A : D.sheets ↦ ket A.val)
  metric : ∀ A ∈ D.sheets, ∀ B ∈ D.sheets, ⟪ket A,ket B⟫ = sheetPlane.mass A B
  energy : ∀ A ∈ D.sheets, ∀ B ∈ D.sheets, ⟪ket A,K (ket B)⟫ = sheetPlane.energy s A B

variable (C : ChartSpace D s E)

namespace ChartSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob

def column (k) := sheetPlane.factor n k • C.ket (slot n k)
def root := state n C.column s
def velocity := angular (n+1) C.column s (correction G s)

theorem square (k) : ‖C.column k‖^2 = Split.gaussian n k := by
  have hm := C.metric _ (D.slots k) _ (D.slots k)
  rw [real_inner_self_eq_norm_sq,Scale.diagonal] at hm
  rw [column,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hm,Scale.factor,div_pow,
    sq_sqrt (show 0 ≤ denominator n sheetPlane.w from (table 2 n).denominator.le),← pow_mul,
    mul_comm k 2,div_mul_eq_mul_div]
  rfl

theorem orthogonal (h : k ≠ j) : ⟪C.column k,C.column j⟫ = 0 := by
  rw [column,column,real_inner_smul_left,real_inner_smul_right,C.metric _ (D.slots _)
    _ (D.slots _)]
  suffices he : sheetPlane.mass (slot n k) (slot n j) = 0 by rw [he,mul_zero,mul_zero]
  unfold Scale.mass Sheet.matrix
  apply sum_eq_zero
  intro e he
  apply sum_eq_zero
  intro f hf
  have hn : e ≠ f := by
    rintro rfl
    have hk : k ≤ n := by
      by_contra! ha
      simp [slot,(Split.column n k).empty ha] at he
    have hj : j ≤ n := by
      by_contra! ha
      simp [slot,(Split.column n j).empty ha] at hf
    have hh := ((Split.column n k).sum e he).symm.trans ((Split.column n j).sum e hf)
    rw [level_two] at hh
    omega
  simp [Droplet.metric,hn]

theorem norm_root : ‖C.root‖^2 = curves Split.gaussian n s := by
  rw [root,state,← real_inner_self_eq_norm_sq,sum_inner,curves,radial]
  apply sum_congr rfl
  intro k hk
  rw [real_inner_smul_left,inner_sum,sum_eq_single_of_mem k hk]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,C.square,mul_comm 2 k,pow_mul]
    ring
  intro j _ hj
  rw [real_inner_smul_right,C.orthogonal (Ne.symm hj),mul_zero]

theorem origin (h : Visible P D) : Split.gaussian n 0 = 1 := by
  obtain ⟨hp,h⟩ := h
  apply tendsto_nhds_unique (Split.fixed n 0)
  apply (tendsto_const_nhds (x := 1)).congr'
  filter_upwards [h] with N hN
  obtain ⟨hu,W,_⟩ := hN
  let i : Site P := ⟨N,n,hp,hu,W⟩
  change 1 = spin i.n i.N 0
  rw [← i.base_sq,i.low.at_zero,i.lower.norm,one_pow]

theorem root_large (h : Visible P D) : 1 ≤ ‖C.root‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.norm_root,one_pow,← origin h]
  exact radial_lower n (gaussian_nn _) _

end ChartSpace
end Laughlin.Droplet
