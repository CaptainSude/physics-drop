import Laughlin.SpinCorrection

/-! # Stereographic scale for the symmetric pair -/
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

def radius (n : ℕ) (s : ℝ) := √(s*length n)
def scaled (n : ℕ) (s : ℝ) := √n * separation (radius n s)

theorem radius_pos (hn : 1 ≤ n) (hs : 0 < s) : 0 < radius n s :=
  sqrt_pos.mpr (mul_pos hs (length_pos hn))

theorem radius_sq (n) (hs : 0 ≤ s) : radius n s ^ 2 = s * length n := by
  rw [radius,sq_sqrt (by unfold length; positivity)]

theorem area_radius (hn : 1 ≤ n) (hs : 0 ≤ s) : area n (radius n s) = s := by
  rw [area,radius_sq n hs,length,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

theorem scaled_eq (hn : 1 ≤ n) (hs : 0 ≤ s) :
    scaled n s = √s/(1+s*length n) := by
  rw [scaled,separation,← mul_div_assoc,radius_sq n hs]
  congr 1
  apply (sq_eq_sq₀ (by unfold radius; positivity) (sqrt_nonneg _)).mp
  rw [mul_pow,mul_pow,radius_sq _ hs,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hs,length]
  field_simp
  ring

theorem smooth_eq (hn : 1 ≤ n) (hs : 0 ≤ s) :
    smoothTerm n (radius n s) = (s/2+2/3*(s*length n))/(1+s*length n) := by
  rw [smoothTerm,radius_sq n hs]
  congr 1
  unfold length
  field_simp
  ring

theorem length_zero : Tendsto length atTop (𝓝 0) := by
  change Tendsto (fun n ↦ length n) atTop (𝓝 0)
  simpa only [length,div_eq_mul_inv,one_mul,mul_inv] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((4:ℝ)⁻¹)

theorem scaled_limit (hs : 0 ≤ s) :
    Tendsto (fun n ↦ scaled n s) atTop (𝓝 (√s)) := by
  have hh := (tendsto_const_nhds (x := √s)).div
    ((length_zero.const_mul s).const_add 1) (by norm_num)
  simp only [mul_zero,add_zero,div_one] at hh
  exact hh.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦ (scaled_eq hn hs).symm)

theorem smooth_limit (hs : 0 ≤ s) :
    Tendsto (fun n ↦ smoothTerm n (radius n s)) atTop (𝓝 (s/2)) := by
  have h := length_zero.const_mul s
  have hh := ((h.const_mul (2/3)).const_add (s/2)).div (h.const_add 1) (by norm_num)
  simp only [mul_zero,add_zero,div_one] at hh
  exact hh.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦ (smooth_eq hn hs).symm)

end Laughlin.Split
