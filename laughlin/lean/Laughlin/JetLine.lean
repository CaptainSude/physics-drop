import Laughlin.SoftGap

/-! # The electronic ground line at fixed particle number -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Laughlin.Jets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {N m : ℕ} {F : Submodule ℝ H}

/-- Polynomial form of the kernel in the fixed-number sector. The
constraints allow arbitrary multiplicities, and the point chart can
be chosen separately at each list. -/
structure NumberSector (F : Submodule ℝ H) (N m : ℕ) where
  space : Submodule ℝ H
  chart : H →ₗ[ℝ] (Chart.Config N → ℂ)
  injective : Set.InjOn chart space
  a : Chart.Config m
  constraints : ∀ u ∈ space, u ∈ F ↔ Chart.Admissible a (chart u)
  number : ∀ u ∈ space, F.starProjection u ∈ space
  w : H
  iw : H
  mem : w ∈ space
  imem : iw ∈ space
  at_w : chart w = Chart.wave a
  at_iw : ∀ x, chart iw x = Complex.I * Chart.wave a x
  unit : ‖w‖ = 1
  iunit : ‖iw‖ = 1
  ortho : ⟪w, iw⟫ = 0
  complex : w ∈ F → iw ∈ F

namespace NumberSector
variable (S : NumberSector F N m)

def project (x) := ⟪S.w,x⟫ • S.w + ⟪S.iw,x⟫ • S.iw

theorem ground : S.w ∈ F := by
  rw [S.constraints _ S.mem,S.at_w]
  exact Chart.wave_admissible _

theorem unique {u : H} (hu : u ∈ S.space) (hf : u ∈ F) :
    ∃ r t : ℝ, u = r • S.w + t • S.iw := by
  obtain ⟨z,hz,_⟩ := Chart.ground_line ((S.constraints u hu).mp hf)
  refine ⟨z.re,z.im,S.injective hu
    (S.space.add_mem (S.space.smul_mem _ S.mem) (S.space.smul_mem _ S.imem)) ?_⟩
  funext x
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hz,S.at_w,S.at_iw,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

theorem projection {u} (hu : u ∈ S.space) : F.starProjection u = S.project u := by
  obtain ⟨r,t,he⟩ := S.unique (S.number u hu) (F.starProjection_apply_mem u)
  have hw : ⟪S.w,u⟫ = r := by
    have h := F.inner_starProjection_left_eq_right S.w u
    rw [Submodule.starProjection_eq_self_iff.mpr S.ground,he,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,S.ortho,real_inner_self_eq_norm_sq,S.unit] at h
    linarith
  have hi : ⟪S.iw,u⟫ = t := by
    have h := F.inner_starProjection_left_eq_right S.iw u
    rw [Submodule.starProjection_eq_self_iff.mpr (S.complex S.ground),he,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm S.w S.iw,S.ortho,
      real_inner_self_eq_norm_sq,S.iunit] at h
    linarith
  rw [project,hw,hi,he]

end NumberSector

open Tracer
variable {X E Y Z : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {K R ℓ ε : ℝ} {d : X → X → ℝ} {A : Fin m → X}
  {D : (Fin m → X) → E →ₗ[ℝ] Y}

theorem sector_gap (B : Bundle μ d N K R ℓ D) (hn : 2 ≤ N) (hq : 2*m ≤ Chart.flux N m)
    {L : Lift μ m (D A) H Z} (P : Ordinary d N A L)
    (S : NumberSector L.zeroSpace N m) {x} (hx : x ∈ S.space)
    (he : 0 < ε) (he' : ε ≤ 1) (h : Apart d (ε*ℓ) A) :
    ε^loss m * ‖x-S.project x‖^2 ≤ softCost m K R * P.energy x := by
  rw [← S.projection hx]
  exact soft_gap B hn hq P he he' h x

end Laughlin.Jets

