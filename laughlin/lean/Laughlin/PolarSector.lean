import Laughlin.MinimalSector
import Laughlin.PolarField

/-! # A Fock sector at a fixed common flux -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

/-- Standard chart data at fixed particle number. The state is specified by
its first-quantized wavefunction. Neither a uniqueness nor an occupation
bound is part of the data. -/
structure Band (U : Flow S) (μ : Measure ℂ) (q m n : ℕ) where
  space : Submodule ℝ E
  eval : E →ₗ[ℝ] (Config n → ℂ)
  faithful : Set.InjOn eval space
  imaginary : ∀ x ∈ space, U.J x ∈ space ∧ ∀ z, eval (U.J x) z = Complex.I * eval x z
  hilbert : ∀ x ∈ space, ‖x‖^2 = ∫ z, ‖eval x z‖^2 ∂Tracer.configMeasure μ n
  constraints : ∀ x ∈ space, x ∈ F ↔ Extra (0 : Config m) q (eval x)
  symmetry : ∀ x ∈ space, degree m (eval x) →
    F.starProjection x ∈ space ∧ degree m (eval (F.starProjection x))
  w : E
  norm : ‖w‖ = 1
  mem : w ∈ space
  R : ℝ
  pos : 0 < R
  section_eq : eval (R • w) = polarWave m

namespace Band
variable (L : Band U μ q m n)

theorem square : L.R^2 = mass μ m n := by
  have h := L.hilbert _ (L.space.smul_mem L.R L.mem)
  rwa [norm_smul,L.norm,mul_one,Real.norm_eq_abs,sq_abs,L.section_eq] at h

theorem value (z : Config n) : (L.R:ℂ)*L.eval L.w z = polarWave m z := by
  have h := congrFun L.section_eq z
  rwa [map_smul,Pi.smul_apply,Complex.real_smul] at h

theorem degree_w : degree m (L.eval L.w) := by
  intro t z
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr L.pos.ne')
  rw [L.value,wave_degree m n,mul_left_comm,L.value]

theorem ground (hq : flux n m ≤ q) : L.w ∈ F := by
  have h : L.R • L.w ∈ F := by
    rw [L.constraints _ (L.space.smul_mem _ L.mem),L.section_eq]
    exact zero_mode hq
  simpa only [inv_smul_smul₀ L.pos.ne'] using F.smul_mem L.R⁻¹ h

theorem unique {x} (hx : x ∈ L.space) (hd : degree m (L.eval x)) (hg : x ∈ F) :
    ∃ r t : ℝ, x = r • L.w + t • U.J L.w := by
  obtain ⟨c,hc⟩ := minimal ((L.constraints x hx).mp hg) hd
  have hi := L.imaginary L.w L.mem
  refine ⟨(c*L.R).re,(c*L.R).im,L.faithful hx
    (L.space.add_mem (L.space.smul_mem _ L.mem) (L.space.smul_mem _ hi.1)) ?_⟩
  funext z
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hi.2,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im,
    hc,← L.value,mul_assoc]

theorem line (hq : flux n m ≤ q) {x} (hx : x ∈ L.space) (hd : degree m (L.eval x))
    (hi : ⟪U.J L.w,x⟫ = 0) : F.starProjection x = ⟪L.w,x⟫ • L.w := by
  have hg := L.ground hq
  have hj : U.J L.w ∈ F := by
    rw [← Submodule.starProjection_eq_self_iff,← S.ground,← U.complex,S.ground,
      Submodule.starProjection_eq_self_iff.mpr hg]
  obtain ⟨h₁,h₂⟩ := L.symmetry x hx hd
  obtain ⟨r,t,ht⟩ := L.unique h₁ h₂ (F.starProjection_apply_mem _)
  have ho : ⟪U.J L.w,L.w⟫ = 0 := by
    linarith only [U.skew L.w L.w,real_inner_comm (U.J L.w) L.w]
  have he : ⟪U.J L.w,F.starProjection x⟫ = 0 := by
    rw [← F.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hj,hi]
  rw [ht,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ho,real_inner_self_eq_norm_sq,U.norm_J,L.norm] at he
  rw [show t = 0 by linarith only [he],zero_smul,add_zero] at ht
  have hr : ⟪L.w,x⟫ = r := by
    conv_lhs =>
      lhs; rw [← Submodule.starProjection_eq_self_iff.mpr hg]
    rw [F.inner_starProjection_left_eq_right,ht,real_inner_smul_right,real_inner_self_eq_norm_sq,
      L.norm]; ring
  rw [hr,ht]

end Band
end Laughlin.Rim
