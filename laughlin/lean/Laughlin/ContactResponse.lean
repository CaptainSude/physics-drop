import Laughlin.FirstColumn

/-! # Quantitative lower bound at the top of a stack -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X} {N : ℕ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {B : Op E} {L K r s : ℝ} {k : ℕ}
open Filter
open scoped Topology

def reserveAt (C L : ℝ) (k : ℕ) :=
  ((↑(k+2:ℕ):ℝ)^10)⁻¹ - losses C (gapSize L) 2 k

theorem reserve_pos (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∀ᶠ k in atTop, 0 < reserveAt C L k := by
  filter_upwards [cost_small hC (gapSize_pos hL) 2] with k hk
  unfold reserveAt
  rw [sub_pos,← not_le,inv_le_iff_one_le_mul₀' (by positivity)]
  exact hk.not_ge

variable [IsProbabilityMeasure μ] {P : Stack O p μ 2 N}
theorem Sectors.response (D : Sectors P B) (h : Radial μ) (hl : 1 ≤ L)
    (gap : Gap B (flux N 2) (length N) (input P.modes) L)
    (sym : ∀ x y, O.d x y = O.d y x) (T : Interaction O ν)
    (hk : 48 ≤ k+2) (hN : k+2 ≤ N) :
    reserveAt C L k ≤ 16*spin N N 1 := by
  apply le_trans _ (D.first h (by omega))
  have ht := (P.occupations sym T (gapSize_pos hl)
    (D.generator.band (zero_lt_one.trans_le hl) gap)
    (by decide : 2 ≤ 3) false (j := 2) hk hN)
  have hh : ((↑(k+2:ℕ):ℝ)^10)⁻¹ ≤ P.occ false (k+2) 2 :=
    (inv_le_iff_one_le_mul₀' (by positivity)).mpr (P.bottom_single hN).2
  change |P.occ false N 2 - P.occ false (k+2) 2| ≤ losses C (gapSize L) 2 k at ht
  unfold reserveAt
  linarith only [hh,(abs_le.mp ht).1]

end Laughlin.Split
