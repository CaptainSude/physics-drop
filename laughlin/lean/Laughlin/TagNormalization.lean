import Laughlin.PlaneDensity

/-!
# The probability of occupying the lowest orbital

Spherical homogeneity determines the limit of the prefactor needed
when a tagged electron is turned into three zeros.
-/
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

theorem tag_ratio (n : ℕ) :
    planar 0 false n 0 = ((n:ℝ)+2) * mass plane 3 (n+1) / mass plane 0 (n+2) := by
  have h := planar_one 0 n 0
  have he : slice 0 (n+1) 0 = mass plane 3 (n+1) := by
    rw [slice,mass]; simp_rw [condition]
  rw [planarDensity,norm_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,exp_zero,mul_one,he,
    gaussian_zero,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring] at h
  exact (mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) h).symm

theorem tag_pos (n) : 0 < planar 0 false n 0 := by
  rw [tag_ratio]
  exact div_pos (mul_pos (by positivity) (mass_pos ..)) (mass_pos ..)

theorem planar_three (n : ℕ) (y : ℂ) :
    planarDensity 3 n y = (3/planar 0 false n 0) * gaussian (planar 0 true n) (‖y‖^2) := by
  rw [planar_tag,tag_ratio,planarDensity,factor,if_pos rfl]
  have h := mass_pos 0 (n+2)
  have h' := mass_pos 3 (n+1)
  field_simp

theorem polynomial_zero (q : ℕ) (f : ℕ → ℝ) : polynomial q f 0 = f 0 := by
  rw [polynomial,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos q))]
  · simp [bin]
  exact fun j _ hj ↦ by simp [bin,zero_pow hj]

namespace PolarSystems

theorem central (H : PolarSystems B 0) (a : X) : limit 0 false 0 = 1/3 := by
  obtain ⟨g,U⟩ := H.uniform a zero_le_one
  obtain ⟨K,_,h⟩ := H
  have he : Tendsto (fun n ↦ Transport.factor (n+2) 0 * filled 0 false n 0) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    obtain ⟨L⟩ := hn a
    have h' := L.one_body (x := 0) ⟨le_rfl,zero_le_one⟩
    rw [Transport.homogeneous B,polynomial_zero] at h'
    exact h'
  have ht := tendsto_nhds_unique ((transport_limit 0).mul (U.both false 0).1) he
  linarith only [ht]

theorem tag_limit (H : PolarSystems B 0) (a : X) :
    Tendsto (fun n ↦ 3/planar 0 false n 0) atTop (𝓝 9) := by
  obtain ⟨g,U⟩ := H.uniform a zero_le_one
  have he := (U.both false 0).2.1
  rw [H.central a] at he
  simpa only [show (3:ℝ)/(1/3) = 9 by norm_num] using
    (tendsto_const_nhds (x := (3:ℝ))).div he (by norm_num)

end PolarSystems
end Laughlin.Rim
