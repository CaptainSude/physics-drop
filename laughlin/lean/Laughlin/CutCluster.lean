import Laughlin.CutCost

/-! # Clustering against an unrestricted second test

Only the support of A is required to stay inside the droplet. The
geometric area M enters linearly. The number of auxiliary modes and the
flux of the common sphere do not enter the bound.
-/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

variable [IsProbabilityMeasure μ]

variable {R : Reach O} {Y' Z : Type*} [MeasurableSpace Y'] [MeasurableSpace Z]
  {ρ : Measure Z} {σ : Measure Y'} {M : ℝ} (G : Cut L R ρ σ A d M)

def decor (C g η R d M : ℝ) :=
  Pole.attenuation (speed C+1) g (1/4) d * Cut.fee C M + 2*√(leakage C g η R)

include D P sym hg gap hn hk hs hr G
theorem cluster (h₀ : 0 ≤ r) (hd : 0 ≤ d) (hm : 1 ≤ M)
    (ha : Local L A) (hp : Protects L (near O p r)) (hh : Herm A)
    (ht : F.starProjection (A (P.band N le_rfl).w) ∈ (P.band N le_rfl).space)
    (hb : Local R B) (hf : Herm B) (hc : A*B = B*A) :
    |P.mean (A*B) n - P.mean A n * P.mean B n| ≤ decor C g η (√n) d M := by
  have hw := (P.band n hk).ground (by unfold flux; omega)
  have hu := (P.band n hk).norm
  have he := zero_modes D P sym hg gap hn hk hs hr h₀ (ha.tame D hp) hh ht
  have hv : 0 < speed C := (envelope O.large).velocity
  have ht' := excited_mass hw hu ha.contraction ha.linear hh hb.contraction hb.linear hf
    (show 0 < speed C+1 by positivity) hg gap (by norm_num : (0:ℝ)<1/4)
    hd (Cut.fee_large O.large hm) (G.first D hw hu ha hm) (G.travel D ha hb hc hm)
  rw [P.mean_eq _ hk,P.mean_eq _ hk,P.mean_eq _ hk,ContinuousLinearMap.mul_apply,
    hh _ (B _),decor,two_mul]
  exact comparison hw hu hb.contraction ht' he

end Laughlin.Bulk

