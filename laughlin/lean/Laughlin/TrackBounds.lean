import Laughlin.Track
import Laughlin.Cells

/-! # Separation and magnetic lengths for both experiments -/
noncomputable section
namespace Laughlin.Braid
open Real Chart Spin Tracer MeasureTheory Transport Sphere
variable {r R : ℝ} {z v : ℝ → Config 2} (F : Track r R z v)
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  (C : Affine μ d) (G : SphereArea μ d)
  {ℓ K : ℝ} {n : ℕ}

namespace Track
include F

theorem distinct (t : ℝ) : Function.Injective (z t) := by
  have hp := lt_min (show 0 < 2*r by have := F.radius; positivity) (sub_pos.mpr F.outside)
  have he := sub_ne_zero.mp (norm_pos_iff.mp (hp.trans_le (F.apart t)))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [he,Ne.symm he]

theorem bounded (t : ℝ) (i : Fin 2) : metric (z t i) ≤ 1+R^2 := by
  rw [metric,← Complex.sq_norm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (F.bound t i) 2)

include G in
theorem apart_sphere (t : ℝ) : Apart d (clearance r R) (C.point ∘ z t) := by
  have he : clearance r R ≤ d (C.point (z t 0)) (C.point (z t 1)) := by
    rw [clearance,div_le_iff₀ (by positivity)]
    apply (F.apart t).trans
    apply le_of_sq_le_sq _ (mul_nonneg ((G.area _).nn _) (by positivity))
    rw [norm_sub_rev,Complex.sq_norm,C.distance,mul_pow,sq (1+R^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (F.bounded t 0) (F.bounded t 1) (Chart.metric_pos _).le (by positivity))
      (sq_nonneg _)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact he
  · exact he.trans_eq (G.symm _ _)
  exact (hij rfl).elim

theorem separated (G : SphereArea μ d) (t : ℝ) (Q : Design 2)
    (hQ : 12*Q.β ≤ clearance r R) (U : Units n ℓ) :
    Apart d (12*Q.radius √n ℓ) (C.point ∘ z t) := by
  rw [Design.radius,mul_assoc Q.β,U.scale,mul_one]
  exact (F.apart_sphere C G t).weaken hQ

omit [MeasurableSpace X] in
theorem tilt_speed (t : ℝ) (Q : Design 2) (hQ : 24*r ≤ Q.C)
    (U : Units n ℓ) (hK : 1 ≤ K) :
    ∀ i, 3*‖v t i‖ / ℓ ≤ (scale hK Q.a Q.C 2 √n).B := by
  have hl : 1 ≤ √n := Real.one_le_sqrt.mpr U.large
  intro i
  rw [geometry hK Q.large hl,U.scaled,mul_comm (Real.sqrt _)]
  exact mul_le_mul ((F.speed t i).trans hQ) (le_self_pow₀ hl (by decide))
    (sqrt_nonneg _) (by linarith only [Q.large])

end Track
end Laughlin.Braid
