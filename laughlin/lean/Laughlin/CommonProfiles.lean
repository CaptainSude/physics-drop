import Laughlin.PlaneTransform
import Laughlin.FixedOvershoot

/-! # The same limiting charge cloud in the plane and on the sphere -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Guest Chart.Group Set
variable {f : ℝ → ℝ} {u ε : ℝ}

def flatProfile (r n : ℕ) (u : ℝ) := planarDensity r n (√(3*u):ℂ)

theorem flatten (r n : ℕ) (y : ℂ) :
    planarDensity r n y = flatProfile r n (‖y‖^2/3) := by
  have he : ‖(√(3*(‖y‖^2/3)):ℂ)‖^2 = ‖y‖^2 := by
    rw [Complex.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (by positivity)]; ring
  rw [flatProfile,planarDensity,planarDensity]
  let T := table r (n+1)
  have h := planar_section (e := id) (s := T.rows) (m := r) (n := n) (Set.injOn_id _)
    (a := T.coeff) (fun i hi j hj ↦ (T.sum i hi).trans (T.sum j hj).symm) T.value
  simp only [h,he]

theorem real_gaussian (v : ℝ) (x : ℕ → ℝ) (t : ℝ) :
    realPart (fun z : ℂ ↦ (v:ℂ)*poisson x (3*z)) t = v*gaussian x (3*t) := by
  have he : ((v*gaussian x (3*t):ℝ):ℂ) = v*poisson x (3*t) := by
    rw [Complex.ofReal_mul,gaussian_eq,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [realPart,← he,Complex.ofReal_re]

theorem flat_radius (hu : 0 ≤ u) : ‖(√(3*u):ℂ)‖^2 = 3*u := by
  rw [Complex.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (by positivity)]

namespace PolarSystems

theorem plane_one (H : PolarSystems B 1) (a : X) :
    ProfileLimit (flatProfile 1) (curve 1 false) := by
  obtain ⟨g,U⟩ := H.uniform a le_rfl
  have h := gaussian_normal (U.planar_bounds false) (fun j ↦ (U.both false j).2.1)
    (tendsto_const_nhds (x := (3:ℝ)))
  have he : curve 1 false = realPart (fun z : ℂ ↦ (↑(3:ℝ):ℂ)*poisson (limit 1 false) (3*z)) :=
    rfl
  rw [he]
  apply normal_real h 1
  intro n u hu
  rw [real_gaussian,flatProfile,planar_one,flat_radius hu]

theorem plane_three (H : PolarSystems B 0) (a : X) :
    ProfileLimit (flatProfile 3) (curve 0 true) := by
  obtain ⟨g,U⟩ := H.uniform a zero_le_one
  have h := gaussian_normal (U.planar_bounds true) (fun j ↦ (U.both true j).2.1) (H.tag_limit a)
  have he : curve 0 true = realPart (fun z : ℂ ↦ (↑(9:ℝ):ℂ)*poisson (limit 0 true) (3*z)) :=
    rfl
  rw [he]
  apply normal_real h 0
  intro n u hu
  rw [real_gaussian,flatProfile,Nat.add_zero,planar_three,flat_radius hu]

theorem common_one (H : PolarSystems B 1) (D : Regular B) (a : X) :
    Lifted 1 (profile B 3 1 a) (curve 1 false) ∧
      ProfileLimit (flatProfile 1) (curve 1 false) :=
  ⟨H.one_lift D a,H.plane_one a⟩

theorem common_three (H : PolarSystems B 0) (D : Regular B) (a : X) :
    Lifted 3 (profile B 3 3 a) (curve 0 true) ∧
      ProfileLimit (flatProfile 3) (curve 0 true) :=
  ⟨H.three_lift D a,H.plane_three a⟩

end PolarSystems
end Laughlin.Rim
