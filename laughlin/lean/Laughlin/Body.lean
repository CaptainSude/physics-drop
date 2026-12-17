import Laughlin.Design

/-!
# From representation data to a complete screening experiment

The fields of Body are independent of the cap radius, the cutoff for
local measurements and the filter. The same data can be used with any
admissible design.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}
variable {u : ℝ} (Q : Design m) (hk : 1 ≤ K) (h : active K Q.a m u)
  (U : Units n ℓ) (hu : u*ℓ ≤ 1) (sep : Apart d (12*Q.radius u ℓ) A)

include h U hu sep in
theorem Design.marked (B : Axes μ d R) :
    Marked B n ℓ (Q.radius u ℓ) A (scale hk Q.a Q.C m u) := by
  have hv := Q.onset h
  have hc := Q.growth hv
  have hl := U.pos
  have hb : 0 ≤ Q.β*u := zero_le_one.trans (Q.ready h)
  refine ⟨U,le_mul_of_one_le_left hl.le (Q.ready h),?_,sep,?_,?_⟩
  · have hr : Q.radius u ℓ ≤ Q.β := by
      rw [Design.radius,mul_assoc]
      exact mul_le_of_le_one_right Q.pos.le hu
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hb hl.le) hr 2)
      (Nat.cast_nonneg m)).trans Q.sparse
  · rw [Q.radial hl,geometry hk Q.large hv]
    have he := pow_le_pow_left₀ hb (mul_le_of_le_one_left (zero_le_one.trans hv) Q.ceiling) 2
    linarith only [he,one_le_pow₀ (n := 2) hv,
      mul_le_mul_of_nonneg_right Q.large (sq_nonneg u)]
  · rw [geometry hk Q.large hv]
    linarith only [hc,Q.count]

namespace Design
include h U sep

omit [MeasurableSpace X] in
theorem separation : Apart (fun x y ↦ √n*d x y) (Q.a*u) A := by
  intro i j hij
  have hs := mul_le_mul_of_nonneg_left (sep i j hij) (sqrt_nonneg (n:ℝ))
  refine le_trans ?_ hs
  rw [← U.scaled,mul_div_assoc,Q.radial U.pos]
  linarith only [Q.ready h,mul_le_mul_of_nonneg_right Q.a_le (zero_le_one.trans (Q.onset h))]

end Design

structure Body (P : Apparatus E α β I μ d A (n+2) K) (B : Axes μ d R) : Prop where
  full : Full B
  covariant : Covariant P B
  evaluate : Evaluation P

variable [IsProbabilityMeasure μ] {P : Apparatus E α β I μ d A (n+2) K}

def Body.setup (F : Body P B) (U : Units (n+2) ℓ) (hu : u*ℓ ≤ 1)
    (sep : Apart d (12*Q.radius u ℓ) A) (h : active K Q.a m u) :
    Setup P B ℓ (Q.radius u ℓ) (Q.a*u) (scale hk Q.a Q.C m u) where
  marked := Q.marked hk h U hu sep B
  room := Q.room hk h U.pos
  full := F.full
  covariant := F.covariant
  evaluate := F.evaluate
  locality := (P.model (Q.separation h U sep)).estimate hk h

end Laughlin.Transport
