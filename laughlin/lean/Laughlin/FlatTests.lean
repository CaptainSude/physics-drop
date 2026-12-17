import Laughlin.ReadTests

/-! # Testing the planar tangent at arbitrary fixed separation -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

/-- Compatibility with the finite polynomial model at common flux.
Each coordinate identity in Print is finite-dimensional. -/
def Visible (P : Pool) (D : Core n) :=
  ∃ hn : 1 ≤ n, ∀ᶠ N in atTop, ∃ hu : n ≤ N, ∃ W : Split.Lab N P.C P.K P.r,
    Nonempty ((⟨N,n,hn,hu,W⟩ : Site P).Print D)

variable {D : Core n}

theorem Visible.ground (h : Visible P D) (hs : 0 < s) {A} (hA : A ∈ D.sheets) :
    sheetPlane.groundTest A s = 0 := by
  obtain ⟨hn,h⟩ := h
  apply tendsto_nhds_unique (ground_limit A s)
  apply (tendsto_const_nhds (x := 0)).congr'
  filter_upwards [h,flux_limit.eventually A.large] with N hN hf
  obtain ⟨hu,W,⟨T⟩⟩ := hN
  exact (T.ground hA hf hs).symm

theorem flat_tests (P : Pool) (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ D : Core n, Visible P D →
      ∀ A ∈ D.sheets, satisfies P.L s δ sheetPlane (correction G s) A := by
  filter_upwards [for_all_labs (printed_bound P hs hδ)] with n hn
  intro D hv A hA
  obtain ⟨hp,h⟩ := hv
  apply le_of_tendsto_of_tendsto (tangent_limit P A s).abs
    (((mass_limit A A).sqrt.const_mul (price P.L s * δ)).add
      ((energy_limit A A s).sqrt.const_mul (charge P.L s)))
  filter_upwards [h,hn hp,flux_limit.eventually A.large] with N hN hu hf
  obtain ⟨hh,W,⟨T⟩⟩ := hN
  exact hu hh W D T A hA hf

end Laughlin.Droplet
