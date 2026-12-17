import Laughlin.AngleReflection

/-!
# Polar coordinates from the sphere axes

A genuine sphere separates points, and its ring parametrization
can be chosen Borel. The measure formula is derived below.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

structure Regular (B : Axes μ d R) : Prop where
  separate : ∀ x y, d x y = 0 → x = y
  ring : ∀ a, Measurable (fun p : ℝ × ℂ ↦ B.ring a p.1 p.2)

def atRadius (B : Axes μ d R) (a : X) (s : ℝ) (z : ℂ) := B.ring a (√s) z

namespace Regular
variable (D : Regular B)

include D
theorem polar_meas (a : X) :
    Measurable (fun p : ℝ × ℂ ↦ atRadius B a p.1 p.2) :=
  (D.ring a).comp (measurable_fst.sqrt.prodMk measurable_snd)

theorem unique (h : d a x = d a y) (h' : B.v a x = B.v a y) : x = y := by
  apply D.separate
  rw [← B.det a,wedge,Sphere.h,Sphere.h,h,h',mul_comm,sub_self,norm_zero]

theorem antipodes (hx : d a x = 1) (hy : d a y = 1) : x = y := by
  apply D.separate
  rw [B.pole hx,hy,height_one]

theorem from_ring (hx : 0 < d a x) (hx' : d a x < 1)
    (hz : ‖z‖ = 1) (he : B.v a x = d a x*z) : B.ring a (d a x) z = x :=
  D.unique (B.level _ _ hx hx' _ hz) ((B.param _ _ hx hx' _ hz).trans he.symm)

theorem lifted (a : X) (hx : square d a x ∈ Ioo (0:ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t, B.rot a t x = atRadius B a (square d a x) (z*R.p t) := by
  have h₁ : 0 < d a x :=
    ((B.area.area a).nn x).lt_of_ne (fun h ↦ by
      have ha := hx.1
      simp [square,← h] at ha)
  have h₂ : d a x < 1 := (B.area.unit a x).lt_of_ne (fun h ↦ by
    have ha := hx.2
    simp [square,h] at ha)
  let q := B.v a x / (d a x:ℂ)
  have hq : ‖q‖ = 1 := by
    unfold q
    rw [norm_div,B.norm,Complex.norm_of_nonneg h₁.le,div_self h₁.ne']
  refine ⟨q,hq,fun t ↦ ?_⟩
  have ht : ‖q*R.p t‖ = 1 := by rw [norm_mul,hq,R.unit,one_mul]
  rw [atRadius,square,sqrt_sq h₁.le]
  apply D.unique
  · rw [B.dist,B.level _ _ h₁ h₂ _ ht]
  rw [B.phase _ _ _ h₂,B.param _ _ h₁ h₂ _ ht,mul_comm q,mul_left_comm]
  rw [show (d a x:ℂ)*q = B.v a x by exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₁.ne')]

omit D in
theorem range (hs : s ∈ Ioo (0:ℝ) 1) : 0 < √s ∧ √s < 1 :=
  ⟨sqrt_pos.mpr hs.1,by nlinarith only [sq_sqrt hs.1.le,hs.2]⟩

omit D in
theorem parameters (B : Axes μ d R) (a : X) (hs : s ∈ Ioo (0:ℝ) 1) (hz : ‖z‖ = 1) :
    d a (atRadius B a s z) = √s ∧ B.v a (atRadius B a s z) = (√s:ℂ)*z :=
  ⟨B.level _ _ (range hs).1 (range hs).2 _ hz,B.param _ _ (range hs).1 (range hs).2 _ hz⟩

end Regular
end Laughlin.Sphere
