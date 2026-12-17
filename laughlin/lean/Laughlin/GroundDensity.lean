import Laughlin.Microscopic

/-! # Ground amplitudes as sections of the full magnetic bundle -/
noncomputable section
namespace Laughlin.Motion.Microscopic
open MeasureTheory Tracer Forms
open scoped InnerProductSpace

variable {X L H : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {n k : ℕ} {N : ℕ → ℕ} {K R g : ℝ}
  {A : Calculus μ d (n+1) L} {F : Plasma.Family μ d N (n+1)}
  {P : Form H (Config X (n+1) → V)} {J : Identification L H}
  {Ψ Ω : Config X (n+1) → V} {f : Config X (n+1) → ℂ}
variable (D : Microscopic A (N k) (Real.exp (-F.L k)) K R g (F.W k) P J)
  {x : H} (hg : 0 < g) (hx : P.R x = x)
local notation "σ" => configMeasure μ (n+1)

include hg hx
theorem line_state :
    ∃ c : ℂ, ∀ᵐ y ∂σ, D.coordinates.read x y = c • D.Ω y := by
  obtain ⟨he,c,hc⟩ := D.splitAt.kernel hg hx
  refine ⟨c,?_⟩
  have hm := D.coordinates.up (J.down x)
  rw [← he] at hm
  filter_upwards [hm,hc] with y hy hy'
  have hp := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Coordinates.ne D.scale y))
  rw [hy,hy',unitVector,← D.scale,Real.sqrt_sq (norm_nonneg _),← mul_smul,
    mul_comm _ c,mul_assoc,mul_inv_cancel₀ hp,mul_one]

theorem density (hu : ‖x‖ = 1) :
    ∀ᵐ y ∂σ, ‖D.coordinates.read x y‖^2 =
      normalized σ (Plasma.Z μ d (N k)) y := by
  have he := (D.splitAt.kernel hg hx).1
  have hm := D.coordinates.up (J.down x)
  rw [← he] at hm
  filter_upwards [hm,D.splitAt.distribution hg hx hu] with y hy hy'
  have hp := norm_pos_iff.mpr (Coordinates.ne D.scale y)
  rw [hy,unitVector,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_cancel₀ hp.ne',mul_one,hy']

end Laughlin.Motion.Microscopic
