import Laughlin.ArcSpeed

/-! # The centered arc satisfies the hypotheses of the averaging theorem -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Braid
variable {C : ChartSpace D s E} {a : ℝ}

theorem isometric (U : E ≃ₗᵢ[ℂ] E) (x y) : ⟪U x,U y⟫ = ⟪x,y⟫ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,U.inner_map_map]

namespace Rotation
variable (R : Rotation C) (h : Visible P D) (hs : 0 < s)
include R

theorem self (h : Visible P D) (hs : 0 < s) (t x y) :
    ⟪x,R.H t y⟫ = ⟪R.H t x,y⟫ := by
  obtain ⟨x,rfl⟩ := (R.U t).surjective x
  obtain ⟨y,rfl⟩ := (R.U t).surjective y
  rw [R.covariance,R.covariance,isometric,isometric,C.symmetric h hs]

theorem unit (h : Visible P D) (t) : ‖C.point t‖ = 1 := by
  rw [ChartSpace.point,norm_smul,Real.norm_of_nonneg (by positivity),R.rotate,norm_smul,
    offset,phase_norm,one_mul,LinearIsometryEquiv.norm_map,
    inv_mul_cancel₀ (zero_lt_one.trans_le (C.root_large h)).ne']

theorem zero (h : Visible P D) (hs : 0 < s) (t) : R.H t (C.point t) = 0 := by
  rw [ChartSpace.point,← Complex.coe_smul,R.rotate,map_smul,map_smul,R.covariance,C.zero h hs,
    map_zero,smul_zero,smul_zero]

theorem transported (h : Visible P D) (hf : C.Estimate b δ) (t) (y : E) :
    |⟪C.tangent t,y⟫| ≤ π*δ * ‖y‖ + π*b * √⟪y,R.H t y⟫ := by
  let c := Complex.I * offset s t
  have hc : ‖c‖ = 1 := by rw [show c = _ from rfl,norm_mul,Complex.norm_I,offset,phase_norm,one_mul]
  have hh : ∃ x, y = c • R.U t x := by
    refine ⟨(R.U t).symm (c⁻¹ • y),?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply,smul_inv_smul₀
      (norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero))]
  obtain ⟨x,rfl⟩ := hh
  rw [ChartSpace.tangent,R.transport t,real_inner_smul_left,real_inner_smul_left,
    phase_isometry hc,isometric,norm_smul,hc,one_mul,LinearIsometryEquiv.norm_map,map_smul,
    R.covariance,phase_isometry hc,isometric,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖C.root‖⁻¹)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (C.root_large h))).trans
  rw [abs_mul,abs_of_pos pi_pos,mul_assoc π δ,mul_assoc π b,← mul_add]
  exact mul_le_mul_of_nonneg_left (hf x) pi_pos.le

theorem track (h : Visible P D) (hs : 0 < s) (he : 0 < ε)
    (hc : controlled P.L (Split.gaussian n)) (hf : C.Estimate (charge P.L s) (ε/π)) :
    Drive.Track R.H C.point C.tangent (pinSpeed s) (acceleration P.L s) (π*charge P.L s) ε where
  self := R.self h hs
  unit := R.unit h
  zero := R.zero h hs
  derivative := C.derivative
  bound t y := by simpa only [mul_div_cancel₀ _ Real.pi_pos.ne'] using R.transported h hf t y
  change := R.change
  smooth := C.smooth h hc hs
  pos := ⟨pinSpeed_nn _,acceleration_nn ..,mul_nonneg Real.pi_pos.le (sqrt_nonneg _),he.le⟩

end Rotation
end Laughlin.Droplet
