import Laughlin.AngularLayers

/-! # Size bounds and comparison for the explicit scalar coefficients -/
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

def roof (L s : ℝ) := exp (3*(motionCost L s)^2*s)
def gapSize (L : ℝ) := (L^2)⁻¹

theorem gapSize_pos (h : 1 ≤ L) : 0 < gapSize L := by unfold gapSize; positivity
theorem roof_pos (L s) : 0 < roof L s := exp_pos _

variable [IsProbabilityMeasure μ] {P : Stack O p μ 2 N}
namespace Sectors
variable (D : Sectors P B) (h : Radial μ)
  (hl : 1 ≤ L) (gap : Gap B (flux N 2) (length N) (input P.modes) L)

include D h in
theorem unit (hn : n ≤ N) (hp : 1 ≤ n) :
    spin n N 0 = 1 := by
  obtain ⟨x,hx,_⟩ := D.full hn hp
  rw [spin,← hx.weight _ P.moments h (cap_le hn),hx.at_zero,(P.band n hn).norm,one_pow]

include D h hl gap

theorem upper (hn : n ≤ N) (hp : 1 ≤ n) (hs : 0 ≤ s) :
    ∑ k ∈ range (n+1), spin n N k * s^(2*k) ≤ roof L s := by
  obtain ⟨x,hx,_⟩ := D.full hn hp
  obtain ⟨M,hM,he,W,hw⟩ := D.stability hn hp hl gap
  have hu := hx.ceiling (contractions P hn hp) he D.generator hM hw hs
  rw [hx.square hM P.moments h (cap_le hn)] at hu
  exact hu

theorem close (sym : ∀ x y, O.d x y = O.d y x) (T : Interaction O ν)
    (hn : n ≤ N) (hp : 16*(2*k+2) ≤ n) {δ a : ℝ}
    (hb : Budget C (gapSize L) (ceiling k) k δ a) :
    |√(spin N N k)-√(spin n N k)| ≤
      δ + √(Rim.remainder C (gapSize L) n * (2*a*a)) + δ := by
  have hi : 1 ≤ n := by omega
  obtain ⟨x,hx,fx⟩ := D.full le_rfl (hi.trans hn)
  obtain ⟨y,hy,fy⟩ := D.full hn hi
  rw [spin,spin,← hx.weight _ P.moments h le_rfl,← hy.weight _ P.moments h (cap_le hn),
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]
  exact agreement P sym T (gapSize_pos hl) (D.generator.band (zero_lt_one.trans_le hl) gap)
    hi hn hb (ceiling_nn k) (fun _ _ hd ↦ driver_tame P.modes T hp hn hd) fx fy
    hx.at_zero hy.at_zero

end Sectors
end Laughlin.Split
