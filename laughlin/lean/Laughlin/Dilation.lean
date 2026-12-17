import Laughlin.StereoSpin

/-!
# A conformal dilation fixing a pole and its antipode

The stereographic radius is multiplied by √t.  Its square gives
the parameter for the area calculation.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Dilation
variable {t : ℝ}

def J (t s : ℝ) := 1+(t-1)*s
def angle (B : Axes μ d R) (a x : X) := B.v a x / (d a x:ℂ)

def move (B : Axes μ d R) (a : X) (t : ℝ) (x : X) :=
  if square d a x ∈ Ioo (0:ℝ) 1 then
    atRadius B a (fraction t (t-1) (square d a x)) (angle B a x) else x

theorem range (B : Axes μ d R) (a x : X) : square d a x ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ ((B.area.area a).nn x) (B.area.unit a x)⟩

theorem pos (ht : 0 < t) (hs : s ∈ Icc (0:ℝ) 1) : 0 < J t s := by
  unfold J
  rcases hs.1.eq_or_lt with h|h
  · simp [← h]
  linarith only [hs.2,mul_pos ht h]

theorem endpt (ht : 0 < t) : t / (1 + (t-1)) = 1 := by
  rw [show 1+(t-1)=t by ring,div_self ht.ne']

theorem subunit (ht : 0 < t) (hs : s ∈ Ioo (0:ℝ) 1) :
    fraction t (t-1) s ∈ Ioo (0:ℝ) 1 := by
  have h := Fraction.interior ht (b := t-1) (by linarith) hs
  rwa [endpt ht] at h

theorem norm_phase (B : Axes μ d R) (hx : square d a x ∈ Ioo (0:ℝ) 1) :
    ‖angle B a x‖ = 1 := by
  have h : d a x ≠ 0 := fun he ↦ by
    have ho := hx.1
    simp [square,he] at ho
  rw [angle,norm_div,B.norm,Complex.norm_of_nonneg ((B.area.area a).nn x),div_self h]

theorem meas (D : Regular B) (a : X) (t : ℝ) :
    Measurable (move B a t) := by
  have hx := (B.area.area a).meas
  have hs : Measurable (square d a) := hx.pow_const 2
  have hg : Measurable (fun x ↦ fraction t (t-1) (square d a x)) :=
    ((measurable_const (a := t)).mul hs).div ((measurable_const (a := (1:ℝ))).add ((measurable_const (a := t-1)).mul hs))
  have hu : Measurable (angle B a) := (B.meas a).div hx.complex_ofReal
  unfold move
  apply Measurable.ite
  · exact measurableSet_Ioo.preimage hs
  · change Measurable ((fun p : ℝ × ℂ ↦ atRadius B a p.1 p.2) ∘ (fun x ↦ (fraction t (t-1) (square d a x),angle B a x)))
    exact Measurable.comp (D.polar_meas a) (hg.prodMk hu)
  · exact measurable_id

theorem action (B : Axes μ d R) (a : X) (t : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : ‖z‖ = 1) :
    move B a t (atRadius B a s z) = atRadius B a (fraction t (t-1) s) z := by
  obtain ⟨h₁,h₂⟩ := Regular.parameters B a hs hz
  rw [move,square,h₁,sq_sqrt hs.1.le,if_pos hs,angle,h₂,h₁,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hs.1).ne')]

theorem radial (B : Axes μ d R) (ht : 0 < t) (a x : X) :
    square d a (move B a t x) = fraction t (t-1) (square d a x) := by
  have hs := range B a x
  rw [move]
  split
  · rename_i hx
    rw [square,(Regular.parameters B a (subunit ht hx) (norm_phase B hx)).1,
      sq_sqrt (subunit ht hx).1.le]
  · rename_i hx
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]; simp [fraction]
    rcases hs.2.eq_or_lt with e|e
    · rw [e,fraction,mul_one,mul_one,endpt ht]
    exact (hx ⟨h,e⟩).elim

end Dilation
end Laughlin.Sphere
