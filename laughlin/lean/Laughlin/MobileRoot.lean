import Laughlin.MobileValue

/-! # The joint electronic and tracer polynomial on the sphere -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

theorem cross_at (x y : X) : Occupied.cross (ray B o x) (ray B o y) =
    wedge d B.v o y x := by
  simp [Occupied.cross,Transport.Orbital.ray,Sphere.wedge,mul_comm]

theorem amplitude_at (A : Fin m → X) (x : Fin n → X) :
    exteriorWave (rays B o A) (rays B o x) = Motion.amplitude B o A x := by
  simp only [exteriorWave,factors,rays,cross_at,Motion.amplitude,Motion.vacuum,
    Motion.insertions]
  exact congrArg (_ * ·) prod_comm

def Section (A : Fin m → X) (v : Fiber q n) :=
  v.val ∈ Cut.zero (rays B o A) q ∧
  ∀ r : Fin n → Pair, coefficient q n * sampleAt q r v.val = exteriorWave (rays B o A) r

theorem section_exists (h : SphereLine n q (rays B o A)) :
    ∃ v : Fiber q n, Section B o A v := by
  obtain ⟨w,c,hc,_,hw,he,hz,-⟩ := h
  let a := c / coefficient q n
  refine ⟨⟨a • w,Cut.charge hw _⟩,Cut.neutral ((zero_iff w).mp hz) a,?_⟩
  intro r
  change coefficient q n * sampleAt q r (a • w) = _
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_div_cancel₀ c (coefficient_ne q n),he]

open Classical in
def state (n q : ℕ) (A : Fin m → X) : Fiber q n :=
  if h : ∃ v : Fiber q n, Section B o A v then h.choose else 0

theorem exact (h : SphereLine n q (rays B o A)) : Section B o A (state B o n q A) := by
  rw [state,dif_pos (section_exists B o h)]
  exact (section_exists B o h).choose_spec

theorem at_positions (v : Fiber q n) (hv : Section B o A v) (x : Fin n → X) :
    value B o q n v x = Motion.amplitude B o A x :=
  (hv.2 (rays B o x)).trans (amplitude_at B o A x)

theorem zero_cost (v : Fiber q n) (hv : Section B o A v) : cost B o q A v = 0 := by
  rw [cost,ordinaryCost,(zero_energy _).mpr hv.1.1,zero_add,pin]
  exact sum_eq_zero fun i _ ↦ by rw [hv.1.2 _ (point_excluded _ q i),norm_zero]; norm_num

end Laughlin.Occupied.Mobile
