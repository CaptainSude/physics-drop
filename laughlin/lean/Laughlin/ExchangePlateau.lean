import Laughlin.FixedPairScale

/-! # The common curve tends exponentially to the fractional plateau -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Transport
variable {γ : ℝ → X}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℝ}

def roundAngle (n : ℕ) (s : ℝ) :=
  smoothTerm n (radius n s) - correction (curves round n) s

theorem round_limit (P : Split.Bounds L) (hs : 0 ≤ s) :
    Tendsto (fun n ↦ roundAngle n s) atTop (𝓝 (alpha s)) :=
  (smooth_limit hs).sub (((P.sphere.first P s).const_mul s).div
    (P.sphere.value P s) (P.pos s).ne')

theorem finite_error (h : Meridian B a γ) (O : Pointed B C)
    (Q : Transport.Bounds B 2) (hs : 0 < s) (hu : Q.U < √s) :
    ∀ᶠ n in atTop, |roundAngle n s - 1/3| ≤
      scaled n s * (Q.C*exp (-Q.c*scaled n s)) := by
  filter_upwards [Q.observed,(scaled_limit hs.le).eventually_const_lt hu,
    eventually_ge_atTop 1] with n hn he hp
  have ht := radius_pos hp hs
  let t := radius n s
  have hv : separation t ≤ 1 := by rw [← latitude]; exact Real.sin_le_one _
  have hw : separation t ≤ d a (γ (polarAngle t)) := by
    rw [h.distance,latitude]; exact le_abs_self _
  have hm := hn (separation t) he.le hv _ (two_apart B.area hw)
  have hh := corrected h O hp ht hm
  rw [area_radius hp hs.le] at hh
  apply hh.trans_eq
  rw [scaled,mul_assoc]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem scaled_decay (Q : Transport.Bounds B 2) (s) :
    √s * (Q.C*exp (-Q.c*√s)) ≤ Guest.scaleError (Q.c/2) (Q.C*powerCost Q.c 1) s := by
  have h := mul_le_mul_of_nonneg_left (reserve Q.rate (sqrt_nonneg s) le_rfl 1) Q.cost.le
  rw [pow_one] at h
  unfold Guest.scaleError
  linarith only [h]

theorem plateau (P : Split.Bounds L) (D : Regular B) (H : Systems B 2) :
    Tail alpha (1/3) := by
  obtain ⟨C,O⟩ := pointed D
  obtain ⟨γ,h⟩ := Meridian.exists_path B.full (C.point 0)
  obtain ⟨Q⟩ := H.uniform_screening
  refine ⟨Q.c/2,_,half_pos Q.rate,mul_pos Q.cost (powerCost_pos Q.rate 1),?_⟩
  filter_upwards [eventually_gt_atTop (Q.U^2)] with s hs
  have hp := (sq_nonneg Q.U).trans_lt hs
  have hu : Q.U < √s := (lt_sqrt (zero_le_one.trans Q.onset)).mpr hs
  apply le_trans _ (scaled_decay Q s)
  have ht := scaled_limit hp.le
  exact le_of_tendsto_of_tendsto ((round_limit P hp.le).sub_const _).abs
    (ht.mul (((Real.continuous_exp.tendsto _).comp (ht.const_mul (-Q.c))).const_mul Q.C)) (finite_error h O Q hp hu)

end Laughlin.Split
