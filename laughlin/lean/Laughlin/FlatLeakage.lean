import Laughlin.FlatOperator

/-!
# Leakage in the angular direction

A bound against every vector implies in particular that the full
projection of the centered velocity onto the zero modes tends to zero.
There is no restriction on the dimension of this kernel.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (C : ChartSpace D s E)

namespace ChartSpace

def Estimate (b ε : ℝ) :=
  ∀ y, |⟪C.velocity,y⟫| ≤ ε * ‖y‖ + b * √⟪y,C.K y⟫

theorem estimate {L} (ht : ∀ A ∈ D.sheets, satisfies L s δ sheetPlane (correction G s) A) :
    C.Estimate (charge L s) (price L s * δ) := by
  intro y
  refine C.dense.induction_on
    (p := fun v ↦ |⟪C.velocity,v⟫| ≤ price L s * δ * ‖v‖ + charge L s * √⟪v,C.K v⟫)
    y (isClosed_le (by fun_prop) (by fun_prop)) (fun A ↦ ?_)
  dsimp only
  have he : ⟪C.velocity,C.ket A⟫ = sheetPlane.tangentTest A.val s (correction G s) := by
    rw [velocity,angular,sum_inner,Scale.tangentTest]
    apply sum_congr rfl
    intro k _
    rw [real_inner_smul_left,column,real_inner_smul_left,C.metric _ (D.slots k) _ A.property,
      Scale.probe]
  rw [he,C.energy _ A.property _ A.property]
  have ha := ht A A.property
  rw [satisfies,← C.metric _ A.property _ A.property,real_inner_self_eq_norm_sq,
    sqrt_sq (norm_nonneg _)] at ha
  exact ha

def zeroSpace : Submodule ℂ E := LinearMap.ker C.K.toLinearMap

instance [CompleteSpace E] : C.zeroSpace.HasOrthogonalProjection := by
  letI : IsClosed (C.zeroSpace : Set E) := isClosed_singleton.preimage C.K.continuous
  letI : CompleteSpace C.zeroSpace := IsClosed.completeSpace_coe
  infer_instance

variable {C} in
theorem Estimate.leakage [CompleteSpace E] (h : C.Estimate b ε) (he : 0 < ε) :
    ‖(C.zeroSpace).starProjection C.velocity‖ ≤ ε := by
  let y := C.zeroSpace.starProjection C.velocity
  have hy : C.K y = 0 := C.zeroSpace.starProjection_apply_mem _
  have hm : ⟪C.velocity,y⟫ = ‖y‖^2 := by
    rw [real_inner_comm y C.velocity,real_inner_eq_re_inner ℂ]
    have hh := C.zeroSpace.inner_starProjection_left_eq_right y C.velocity
    rw [Submodule.starProjection_eq_self_iff.mpr (show y ∈ C.zeroSpace from hy)] at hh
    rw [hh,← real_inner_eq_re_inner ℂ]
    exact real_inner_self_eq_norm_sq y
  have hh := h y
  rw [hy,inner_zero_right,sqrt_zero,mul_zero,add_zero,hm,abs_of_nonneg (sq_nonneg _)] at hh
  change ‖y‖ ≤ ε
  nlinarith only [he,hh]

end ChartSpace

def Uniform (L s ε : ℝ) (n : ℕ) (P : Pool) :=
  ∀ {D : Core n}, Visible P D → ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : ChartSpace D s E), C.Estimate (charge L s) ε

theorem estimates (P : Pool) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ n in atTop, Uniform P.L s ε n P := by
  have hp := price_pos P.L hs
  filter_upwards [flat_tests P hs (div_pos he hp)] with n hn
  intro D hd E _ _ C
  have ht := C.estimate (hn D hd)
  rwa [mul_div_cancel₀ _ hp.ne'] at ht

theorem leakage (P : Pool) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {D : Core n}, Visible P D →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (C : ChartSpace D s E), ‖C.zeroSpace.starProjection C.velocity‖ ≤ ε := by
  filter_upwards [estimates P hs he] with n hn
  intro D hd E _ _ _ C
  exact (hn hd C).leakage he

end Laughlin.Droplet
