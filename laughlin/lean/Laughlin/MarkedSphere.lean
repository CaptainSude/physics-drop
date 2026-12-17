import Laughlin.FieldMass

/-!
# The separated caps

There is one cap of half-chord radius r per pin. The flux circles
have radius 4r. Two unit scales occur, the angular scale 1 and the
magnetic length ℓ.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Set Real Tracer Tracer.Plasma Filter Finset
open scoped ENNReal
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def Axes.orbit (B : Axes μ d R) (n : ℕ) (a : X) (r : ℝ) :
    Orbit (volumeN μ n) (cap d a r) Θ where
  rot := B.rot a
  meas := B.measurable a
  inv t := by
    have he := ((B.preserve a t).smul_measure (n:ℝ≥0∞)).restrict_preimage
      (cap_meas B.area a r)
    have hh : (B.rot a t) ⁻¹' (cap d a r) = cap d a r := by
      ext x
      simp only [cap,Set.mem_preimage,mem_setOf_eq,B.dist]
    rw [hh] at he
    exact he
  cap := cap_meas B.area a r

structure Marked (B : Axes μ d R) (n : ℕ) (ℓ r : ℝ) (A : Fin m → X) (s : Scale) : Prop where
  units : Units n ℓ
  wide : ℓ ≤ r
  sparse : (m:ℝ)*r^2 ≤ 1/64
  apart : Apart d (12*r) A
  mass : 2*(r/ℓ)^2+4 ≤ s.B
  count : 8*(m:ℝ)+4 ≤ s.B

namespace Marked
variable (M : Marked B n ℓ r A s)
include M

theorem pos : 0 < r := M.units.pos.trans_le M.wide

theorem disjoint : Pairwise (fun i j ↦ Disjoint (cap d (A i) r) (cap d (A j) r)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  change d (A i) x ≤ r at hi
  change d (A j) x ≤ r at hj
  rw [B.area.symm (A j) x] at hj
  linarith only [hi,hj,M.pos,M.apart i j hij,B.area.triangle (A i) x (A j)]

variable [NeZero m]

theorem radius : r ≤ 1/8 := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have he := (le_mul_of_one_le_left (sq_nonneg r) hm).trans M.sparse
  nlinarith only [he]

theorem testing : 4*r < 1 := by linarith only [M.radius]

omit [NeZero m] in
theorem length : |circumference (4*r) ℓ| ≤ s.B := by
  have hr := M.pos
  have hl := M.units.pos
  have hc := height_nn (4*r)
  rw [circumference,abs_of_nonneg (by positivity)]
  have hh : 4*r*height (4*r) / (2*ℓ) ≤ 2*(r/ℓ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hl]
    linarith only [mul_le_mul_of_nonneg_left (height_le (4*r))
      (show 0 ≤ r*ℓ by positivity)]
  exact hh.trans (by nlinarith only [M.mass,sq_nonneg (r/ℓ-1/2)])

omit [NeZero m] in
theorem capacity : (m:ℝ)*(4*r)^2 ≤ 1/2 := by linarith only [M.sparse]

theorem total_caps :
    (∑ i, (volumeN μ n).real (cap d (A i) r)) = (m:ℝ)*(r/ℓ)^2 := by
  simp only [cap_area B.area M.units _ M.pos (M.radius.trans (by norm_num : (1:ℝ)/8 ≤ 1)),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem packing : (∑ i, (volumeN μ n).real (cap d (A i) r)) ≤ (n:ℝ)/64 := by
  rw [M.total_caps,← M.units.area]
  linarith only [mul_le_mul_of_nonneg_left M.sparse (Nat.cast_nonneg (α := ℝ) n)]

variable [IsProbabilityMeasure μ]

def surface : Surface (volumeN μ n) Θ s m where
  N := n
  area := by rw [areaN]; simp
  large := M.units.large
  count := by linarith only [M.count,Nat.cast_nonneg (α := ℝ) m]
  cap i := cap d (A i) r
  apart := M.disjoint
  spin i := B.orbit n (A i) r
  packing := M.packing
  r := depthAll d ℓ A
  floor _ := le_max_left ..
  radial := measurable_const.div ((depthAll_meas B.area ℓ A).pow_const 4)
  tailArea := by
    apply (setIntegral_le_integral
      (tail_integrable (depthAll_meas B.area ℓ A) (fun _ ↦ le_max_left ..) n)
      (Eventually.of_forall fun x ↦ tail_nonneg _)).trans
    exact (all_mass B.area M.units A).trans (by linarith only [M.count,Nat.cast_nonneg (α := ℝ) m])

end Marked
end Laughlin.Sphere
