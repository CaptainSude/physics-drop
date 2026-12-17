import Laughlin.HalfAngles
import Laughlin.SphereFamily

/-!
# Rotating a fixed pair

The sphere can be represented with more than one representative for a
given point. It therefore suffices to match points at distance zero.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Tracer Real

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  (B : Axes μ d R) {x y a b : X}

theorem at_zero (G : SphereArea μ d) (h : d a b = 0) (x : X) :
    d a x = d b x := by
  linarith only [G.triangle a b x,G.triangle b a x,h,G.symm a b]

include B in
theorem Axes.pole (ha : d a x = 1) (y : X) : d x y = height (d a y) := by
  rw [← B.det a,wedge,h,h,ha,height_one,Complex.ofReal_zero,zero_mul,sub_zero,
    norm_mul,B.norm,ha,one_mul,Complex.norm_of_nonneg (height_nn _)]

theorem Axes.turn (a : X) (t : Θ) (x y : X) :
    d (B.rot a t x) (B.rot a t y) = d x y := by
  rcases (B.area.unit a x).eq_or_lt with e|hx
  · rw [B.pole ((B.dist a t x).trans e),B.dist,B.pole e]
  rcases (B.area.unit a y).eq_or_lt with e|hy
  · rw [B.area.symm,B.pole ((B.dist a t y).trans e),B.dist,B.area.symm x y,B.pole e]
  rw [← B.det a,← B.det a x y,wedge,wedge,h,h,h,h,B.dist,B.dist,
    B.phase _ _ _ hx,B.phase _ _ _ hy,mul_assoc,mul_left_comm _ (R.p t),
    ← mul_sub,norm_mul,R.unit,one_mul]

variable [IsProbabilityMeasure ν]

theorem Angle.covers (R : Angle ν) {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, R.p t = z := by
  obtain ⟨t,_⟩ := (Filter.Eventually.of_forall (f := ae ν) fun _ ↦ True.intro).exists
  obtain ⟨e,_,he⟩ := R.spin (z / R.p t) (by rw [norm_div,hz,R.unit,div_one])
  exact ⟨e t,(he t).trans (div_mul_cancel₀ _ (R.ne t))⟩

include B in
theorem Axes.latitude {c : X} (h : d c x = d c y) :
    ∃ t, d (B.rot c t x) y = 0 := by
  by_cases hz : d c x = 0
  · obtain ⟨t,_⟩ := R.covers (norm_one (α := ℂ))
    refine ⟨t,?_⟩
    linarith only [B.dist c t x,h,hz,B.area.symm (B.rot c t x) c,
      B.area.triangle (B.rot c t x) c y,(B.area.area (B.rot c t x)).nn y]
  obtain ⟨t,ht⟩ := R.covers (z := B.v c y / B.v c x)
    (by rw [norm_div,B.norm,B.norm,← h,div_self hz])
  refine ⟨t,?_⟩
  rcases (B.area.unit c x).eq_or_lt with e|hx
  · rw [B.pole ((B.dist c t x).trans e),← h,e,height_one]
  have hn : B.v c x ≠ 0 := norm_ne_zero_iff.mp (by rwa [B.norm])
  rw [← B.det c,wedge,B.phase _ _ _ hx,ht,div_mul_cancel₀ _ hn,Sphere.h,Sphere.h,B.dist,h,
    mul_comm,sub_self,norm_zero]

include B in
omit [IsProbabilityMeasure ν] in
theorem Axes.bisector (x y : X) : ∃ c, d c x = d c y := by
  rcases (B.area.unit x y).eq_or_lt with e|hx
  · let s := √(1/2 : ℝ)
    have hp : 0 < s := by unfold s; positivity
    have hs : s^2 = 1/2 := sq_sqrt (by norm_num)
    have hu : s < 1 := by nlinarith
    have hh : height s = s := by unfold height; rw [hs]; norm_num [s]
    let c := B.ring x s 1
    have hc : d x c = s := B.level _ _ hp hu _ norm_one
    exact ⟨c,by rw [B.area.symm c x,B.area.symm c y,B.pole e,hc,hh]⟩
  obtain ⟨c,s,h,_⟩ := B.meridians.mid x y hx
  exact ⟨c,h.2.1.trans h.2.2.1.symm⟩

include B in
theorem Axes.transitive (x y : X) : ∃ a t, d (B.rot a t x) y = 0 := by
  obtain ⟨c,h⟩ := B.bisector x y
  exact ⟨c,B.latitude h⟩

end Laughlin.Sphere
