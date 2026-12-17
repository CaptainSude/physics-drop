import Laughlin.Homogeneous
import Mathlib.Analysis.Complex.Basic

/-! # A centered chart in one tracer variable -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Sphere Finset Real

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {m N : ℕ} {ℓ : ℝ} {o : X}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {Ω : Config X m → V}

def centered (ℓ : ℝ) (z : ℂ) := (√(1+(ℓ*‖z‖)^2))⁻¹

theorem centered_pos (ℓ z) : 0 < centered ℓ z := by unfold centered; positivity

theorem height_centered (ℓ z) :
    height (ℓ*‖z‖/√(1+(ℓ*‖z‖)^2)) = centered ℓ z := by
  have hp : 0 < 1+(ℓ*‖z‖)^2 := by positivity
  have he : 1-(ℓ*‖z‖/√(1+(ℓ*‖z‖)^2))^2 = (centered ℓ z)^2 := by
    rw [centered,div_pow,inv_pow,sq_sqrt hp.le]
    field_simp
    ring
  rw [height,he,sqrt_sq (centered_pos _ _).le]

theorem panel_point (B : Axes μ d R) (x : X) (hl : 0 < ℓ) (z : ℂ) :
    ∃ y : X, (z = 0 → y = x) ∧ d x y = ℓ*‖z‖/√(1+(ℓ*‖z‖)^2) ∧
      B.v x y = (centered ℓ z:ℂ)*(ℓ:ℂ)*z := by
  by_cases hz : z = 0
  · exact ⟨x,fun _ ↦ rfl,by simp [hz,B.area.self],by simp [hz]⟩
  let v := z/(‖z‖:ℂ)
  let r := ℓ*‖z‖/√(1+(ℓ*‖z‖)^2)
  have h := norm_pos_iff.mpr hz
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl,norm_div,Complex.norm_of_nonneg h.le,div_self h.ne']
  have hr : 0 < r := by unfold r; positivity
  have hu : r < 1 := by
    unfold r
    rw [div_lt_one (by positivity),lt_sqrt (by positivity)]
    linarith
  refine ⟨_,fun h ↦ (hz h).elim,B.level x r hr hu v hv,?_⟩
  rw [B.param x r hr hu v hv]
  unfold v r centered
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr h.ne'
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linear_combination ((ℓ:ℂ) * z * ((√(1+(ℓ*‖z‖)^2):ℂ))⁻¹) * (mul_inv_cancel₀ hn)

/-- The phase of a degree N section is the N-th power of the
single-spinor frame change. -/
structure Centered (B : Axes μ d R) (o : X) (N : ℕ) (C : Panel d A i ℓ) where
  fixed : ∀ z j, j ≠ i → C.point z j = A j
  angle : ∀ z, B.v (A i) (C.point z i) = (centered ℓ z:ℂ)*(ℓ:ℂ)*z
  t : X → ℂ
  unit : ∀ x, ‖t x‖ = 1
  trans : ∀ x y, wedge d B.v o x y = t x*t y*wedge d B.v (A i) x y
  phase : ∀ z, C.phase z = (t (A i)/t (C.point z i))^N

theorem centered_exists (B : Axes μ d R) (o : X) (N : ℕ) (hl : 0 < ℓ) (A : Config X m)
    (i : Fin m) : ∃ C : Panel d A i ℓ, Nonempty (Centered B o N C) := by
  choose y hy hd hv using panel_point B (A i) hl
  obtain ⟨t,hu,ht,_⟩ := B.transition o (A i)
  have hn x : t x ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let D : Panel d A i ℓ := {
    point := fun z ↦ Function.update A i (y z)
    origin := by simp [hy 0 rfl]
    phase := fun z ↦ (t (A i)/t (y z))^N
    unit := fun z ↦ by rw [norm_pow,norm_div,hu,hu,div_one,one_pow]
    first := by rw [hy 0 rfl,div_self (hn _),one_pow]
    chord := fun z j ↦ by
      by_cases hj : j = i
      · subst j; simp [hd]
      simp [hj,B.area.self] }
  refine ⟨D,⟨⟨fun z j hj ↦ Function.update_of_ne hj _ _,?_,t,hu,ht,?_⟩⟩⟩
  · intro z; simp [D,hv]
  intro z; simp [D]

end Laughlin.Motion
