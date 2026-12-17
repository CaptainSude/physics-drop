import Laughlin.ControlError

/-!
# Comparing with an actual loop around empty space

The stationary pin is at chart coordinate 1. The measured difference
is in units of π. Both terms integrate the Berry connection of a
normalized vector.
-/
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
open Chart.Group
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E} {S : Section V J n 2}
  {f : ℝ → ℝ}
variable {r b : ℝ} {p v : ℝ → Config 2}
open Braid Transport
variable {L : ℝ}

def measured (S : Section V J n 2) (r b : ℝ) :=
  (rotation S (exchange r) - rotation S (Braid.control r b)) / π

structure Reading (C : Affine μ d) (n : ℕ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  V : Submodule ℝ E
  J : E →L[ℝ] E
  S : Section V J n 2
  norm : Chart.Isometry C S
  skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫

attribute [local instance] Reading.normed Reading.inner Reading.finite

def Reading.value (M : Reading C n) (s b : ℝ) := measured M.S (radius n s) b

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem control_bound (H : Systems B 2) (O : Pointed B C) (hs : 0 < s) :
    ∃ c K, 0 < c ∧ 0 < K ∧ ∀ᶠ n in atTop, ∀ M : Reading C n,
      |M.value s 1 - roundAngle n s| ≤ K*exp (-c*√n) := by
  obtain ⟨Q⟩ := H.uniform_screening
  have h := Q.fixed (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  refine ⟨Q.c*(1/4),3*(√s/2)*Q.C,mul_pos Q.rate (by norm_num),
    mul_pos (by positivity) Q.cost,?_⟩
  filter_upwards [h,(radius_zero s).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop 1] with n hn hr hp
  intro M
  have ht := radius_pos hp hs
  have he := control_estimate O M.norm M.skew ht (by linarith : radius n s < 1)
      (fun t ↦ hn _ (distant B.area C ht (by linarith) le_rfl t))
  rw [Reading.value,measured,← angle_round O M.norm M.skew hs.le,abs_sub_comm]
  apply le_trans _ (he.trans_eq ?_)
  · apply le_of_eq
    congr 1; ring
  rw [← magnetic_speed hp hs.le]
  ring

theorem curve_reading (H : Systems B 2) (O : Pointed B C) (P : Split.Bounds L)
    (hs : 0 < s) {y : ℕ → ℝ} (h : ∀ᶠ n in atTop, ∃ M : Reading C n, y n = M.value s 1) :
    Tendsto y atTop (𝓝 (alpha s)) := by
  obtain ⟨c,K,hc,_,he⟩ := control_bound H O hs
  have hh := (Guest.radial_limit hc K).comp tendsto_natCast_atTop_atTop
  suffices hz : Tendsto (fun n ↦ y n - roundAngle n s) atTop (𝓝 0) by
    simpa using hz.add (round_limit P hs.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hh
  filter_upwards [h,he] with n hn ht
  obtain ⟨M,hm⟩ := hn
  rw [sub_zero,Real.norm_eq_abs,hm]
  exact ht M

end Laughlin.Split
