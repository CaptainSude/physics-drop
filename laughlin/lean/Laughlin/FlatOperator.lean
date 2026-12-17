import Laughlin.PlaneChart

/-! # Positivity, symmetry and the distinguished planar zero mode -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (C : ChartSpace D s E)
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob

variable {A B : Sheet n}

theorem Visible.nn (h : Visible P D) (hs : 0 < s) (hA : A ∈ D.sheets) :
    0 ≤ sheetPlane.energy s A A := by
  obtain ⟨hn,h⟩ := h
  apply ge_of_tendsto (energy_limit A A s)
  filter_upwards [h,flux_limit.eventually A.large] with N hN hf
  obtain ⟨hu,W,⟨T⟩⟩ := hN
  let i : Site P := ⟨N,n,hn,hu,W⟩
  exact (i.nn s (T.ket A)).trans_eq (T.hamiltonian s hs _ hA hf _ hA hf)

theorem Visible.symmetric (h : Visible P D) (hs : 0 < s) (hA : A ∈ D.sheets)
    (hB : B ∈ D.sheets) : sheetPlane.energy s A B = sheetPlane.energy s B A := by
  obtain ⟨hn,h⟩ := h
  apply tendsto_nhds_unique (energy_limit A B s)
  apply (energy_limit B A s).congr'
  filter_upwards [h,flux_limit.eventually A.large,flux_limit.eventually B.large] with N hN ha hb
  obtain ⟨hu,W,⟨T⟩⟩ := hN
  let i : Site P := ⟨N,n,hn,hu,W⟩
  have hm : Herm (i.K s) := (i.shift s).hermitian
  exact (T.hamiltonian s hs _ hB hb _ hA ha).symm.trans ((hm _ _).trans
    ((real_inner_comm ..).trans (T.hamiltonian s hs _ hA ha _ hB hb)))

namespace ChartSpace

theorem symmetric (h : Visible P D) (hs : 0 < s) (x y) :
    ⟪x,C.K y⟫ = ⟪C.K x,y⟫ := by
  refine C.dense.induction_on (p := fun v ↦ ⟪v,C.K y⟫ = ⟪C.K v,y⟫)
    x (isClosed_eq (by fun_prop) (by fun_prop)) fun A ↦ ?_
  dsimp only
  refine C.dense.induction_on (p := fun v ↦ ⟪C.ket A,C.K v⟫ = ⟪C.K (C.ket A),v⟫)
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun B ↦ ?_
  dsimp only
  rw [real_inner_comm (C.ket B) (C.K (C.ket A)),C.energy _ A.property _ B.property,
    C.energy _ B.property _ A.property,h.symmetric hs A.property B.property]

theorem positive (h : Visible P D) (hs : 0 < s) (x) : 0 ≤ ⟪x,C.K x⟫ := by
  refine C.dense.induction_on (p := fun y ↦ 0 ≤ ⟪y,C.K y⟫) x
    (isClosed_le continuous_const (by fun_prop)) fun A ↦ ?_
  exact (h.nn hs A.property).trans_eq (C.energy _ A.property _ A.property).symm

theorem zero (h : Visible P D) (hs : 0 < s) : C.K C.root = 0 := by
  have hz (v) : ⟪C.root,C.K v⟫ = 0 := by
    refine C.dense.induction_on (p := fun y ↦ ⟪C.root,C.K y⟫ = 0) v
      (isClosed_eq (by fun_prop) continuous_const) fun A ↦ ?_
    apply Eq.trans _ (h.ground hs A.property)
    rw [root,state,sum_inner,Scale.groundTest]
    apply sum_congr rfl
    intro k _
    rw [real_inner_smul_left,column,real_inner_smul_left,C.energy _ (D.slots _) _ A.property,
      Scale.kinetic]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((C.symmetric h hs C.root _).symm.trans (hz _))

end ChartSpace
end Laughlin.Droplet
