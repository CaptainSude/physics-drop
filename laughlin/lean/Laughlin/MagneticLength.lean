import Laughlin.Flux
import Laughlin.CoherentArea

/-! # Half chords and the magnetic length -/
noncomputable section
namespace Laughlin.Sphere
open Tracer Tracer.Plasma MeasureTheory Real Set Finset Filter
open scoped ENNReal

structure Units (n : ℕ) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  relation : n * ℓ^2 = 1

namespace Units
variable {n : ℕ} {ℓ : ℝ} (U : Units n ℓ)
include U

theorem positive : 0 < (n:ℝ) := pos_of_mul_pos_left (by rw [U.relation]; exact one_pos) (sq_nonneg ℓ)

theorem ne : n ≠ 0 := by exact_mod_cast U.positive.ne'

theorem large : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr U.ne

theorem atMost : ℓ ≤ 1 := by
  have h := le_mul_of_one_le_left (sq_nonneg ℓ) U.large
  rw [U.relation] at h
  nlinarith only [h]

theorem scale : √n*ℓ = 1 := by
  have he := U.relation
  rw [← Real.sqrt_sq U.pos.le,← sqrt_mul (Nat.cast_nonneg _),he,sqrt_one]

theorem scaled (x : ℝ) : x / ℓ = √n * x := by
  rw [div_eq_iff U.pos.ne',mul_right_comm,U.scale,one_mul]

theorem area (r : ℝ) : (n:ℝ)*r^2 = (r/ℓ)^2 := by
  rw [U.scaled,mul_pow,sq_sqrt (Nat.cast_nonneg _)]

end Units

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
  {d : X → X → ℝ} {ℓ : ℝ} {A : Fin m → X}

def cap (d : X → X → ℝ) (a : X) (r : ℝ) := {x | d a x ≤ r}
def depth (d : X → X → ℝ) (ℓ : ℝ) (a x : X) := max 1 (d a x / ℓ)

theorem areaN (μ : Measure X) (n : ℕ) (s : Set X) :
    (volumeN μ n).real s = n*μ.real s := by
  simp [measureReal_def,volumeN,ENNReal.toReal_mul]

variable (G : SphereArea μ d)
include G

theorem cap_meas (a : X) (r) : MeasurableSet (cap d a r) :=
  measurableSet_le (G.area _).meas measurable_const

theorem cap_area (U : Units n ℓ) (a : X) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    (volumeN μ n).real (cap d a r) = (r/ℓ)^2 := by
  rw [areaN,cap,G.cap a r hr hu,U.area]

theorem depth_meas (ℓ : ℝ) (a : X) : Measurable (depth d ℓ a) :=
  measurable_const.max ((G.area a).meas.div_const _)

variable [NeZero m]

omit G [MeasurableSpace X] in
def closest (d : X → X → ℝ) (A : Fin m → X) (x : X) :=
  univ.inf' univ_nonempty (fun i ↦ d (A i) x)

omit G [MeasurableSpace X] in
theorem at_closest (d : X → X → ℝ) (A : Fin m → X) (x : X) :
    ∃ i, closest d A x = d (A i) x := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ d (A i) x)
  exact ⟨i,hi⟩

omit G [MeasurableSpace X] in
theorem closest_le (i) (x : X) : closest d A x ≤ d (A i) x :=
  inf'_le _ (mem_univ i)

theorem closest_meas (A : Fin m → X) : Measurable (closest d A) := by
  unfold closest
  simp only [inf'_univ_eq_ciInf]
  exact Measurable.iInf fun i ↦ (G.area (A i)).meas

def depthAll (d : X → X → ℝ) (ℓ : ℝ) (A : Fin m → X) (x : X) :=
  max 1 (closest d A x / ℓ)

theorem depthAll_meas (ℓ : ℝ) (A : Fin m → X) : Measurable (depthAll d ℓ A) :=
  measurable_const.max ((closest_meas G A).div_const ℓ)

end Laughlin.Sphere
