import Laughlin.MarkedSphere

/-! # Constructing all Green probes and the test circles -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Set Real Tracer Tracer.Plasma Filter
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}
  {z : X} {k : X → ℝ}

def clear (d : X → X → ℝ) (A : Fin m → X) (r : ℝ) (z : X) :=
  ∀ i, r < d (A i) z

def allowed (d : X → X → ℝ) (A : Fin m → X) (r : ℝ) (z : X) :=
  ∀ i, z = A i ∨ r < d (A i) z

def testPoint (B : Axes μ d R) (A : Fin m → X) (r : ℝ) (j : Fin m) (t : Θ) :=
  B.ring (A j) (4*r) (R.p t)

namespace Marked
variable (M : Marked B n ℓ r A s)
include M

theorem marked_allowed (i : Fin m) : allowed d A r (A i) := by
  intro j
  rcases eq_or_ne j i with h|h
  · exact Or.inl (congrArg A h.symm)
  exact Or.inr ((by linarith only [M.pos] : r < 12*r).trans_le (M.apart j i h))

theorem external (i j : Fin m) (h : i ≠ j) : 4*r < d (A j) (A i) :=
  (by linarith only [M.pos] : 4*r < 12*r).trans_le (M.apart j i h.symm)

variable [NeZero m]

theorem wide_test (j : Fin m) (t : Θ) (i : Fin m) :
    4*r ≤ d (A i) (testPoint B A r j t) := by
  have he : d (A j) (testPoint B A r j t) = 4*r :=
    B.level _ _ (by linarith only [M.pos]) M.testing _ (R.unit _)
  rcases eq_or_ne i j with h|h
  · rw [h,he]
  linarith only [M.apart i j h,M.pos,he,B.area.symm (A j) (testPoint B A r j t),
    B.area.triangle (A i) (testPoint B A r j t) (A j)]

theorem clear_test (j : Fin m) (t : Θ) : clear d A r (testPoint B A r j t) :=
  fun i ↦ (by linarith only [M.pos] : r < 4*r).trans_le (M.wide_test j t i)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem exterior_iff : z ∈ exterior M.surface.cap ↔ clear d A r z := by
  change z ∈ (⋃ i, cap d (A i) r)ᶜ ↔ _
  simp [clear,cap]

def probe (H : Field B ℓ z k) (ha : allowed d A r z) : Probe M.surface ν where
  k := k
  c i := k (A i)
  meas := H.meas
  integrable := H.int n
  uniform := by rw [volumeN,integral_smul_measure,H.uniform,smul_zero]
  point i := by
    rcases ha i with hi|hi
    · rw [← hi,H.self,abs_zero]; exact s.pos.le
    rw [B.area.symm] at hi
    exact (H.point M.units _ (M.wide.trans hi.le)).trans (by linarith only [s.large])
  mean i x hx := by
    change d (A i) x ≤ r at hx
    rcases ha i with hi|hi
    · rw [← hi,H.self]
      change (∫ t, k (B.rot (A i) t x) ∂ν) = 0
      rw [← hi]; exact H.central_mean x
    exact H.shell (hx.trans_lt hi)
  localMass i := (H.local_mass M.units M.pos (M.radius.trans (by norm_num)) (A i)).trans M.mass
  outerMass := by
    have hm : Measurable (fun x ↦ tail (depthAll d ℓ A x)) :=
      measurable_const.div ((depthAll_meas B.area ℓ A).pow_const 4)
    apply (H.weighted M.units _ hm (fun _ ↦ tail_nonneg _)
      (fun _ ↦ tail_le (le_max_left ..))).trans
    linarith only [M.count,all_mass B.area M.units A]

omit [IsProbabilityMeasure ν] in
theorem remote_mass (H : Field B ℓ z k) :
    (∫ x in (cap d z r)ᶜ, |k x| * tail (depth d ℓ z x) ∂volumeN μ n) ≤ s.B := by
  have hm : Measurable (fun x ↦ tail (depth d ℓ z x)) :=
    measurable_const.div ((depth_meas B.area ℓ z).pow_const 4)
  apply (H.weighted M.units _ hm (fun _ ↦ tail_nonneg _)
    (fun _ ↦ tail_le (le_max_left ..))).trans
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  linarith only [M.count,hp,depth_mass B.area M.units z]

end Marked
end Laughlin.Sphere
