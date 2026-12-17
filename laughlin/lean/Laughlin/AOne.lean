import Laughlin.LocalStars

/-! # A uniform A₁ estimate all the way to the limiting weight -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Filter Finset
open Tracer Motion

def AOne {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (ρ : Y → Y → ℝ)
    (p : ℕ) (w : Y → ℝ) (K : ℝ) :=
  ∀ᵐ y ∂ν, ∀ r : ℝ, 0 < r →
    ∫ x in {x | ρ y x ≤ r}, w x ∂ν ≤ K*w y*r^p

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {n : ℕ} {r δ D : ℝ}
  {w : Config X (n+1) → ℝ}

def boxCost (n : ℕ) (D : ℝ) := D^2 * localCost n

theorem box_nn (n D) : 0 ≤ boxCost n D := mul_nonneg (sq_nonneg _) (localCost_nn n)

variable (G : SphereArea μ d) (hn : n+1 < 6) (hd : 0 ≤ δ) (hD : 1 ≤ D)
  (hw : Integrable w (configMeasure μ (n+1))) (hnn : ∀ y, 0 ≤ w y)
  (upper : ∀ y, w y ≤ D*regularized d δ y) (lower : ∀ y, regularized d δ y ≤ D*w y)

include G hn hd hD hw hnn upper lower

theorem local_average : AOne (configMeasure μ (n+1)) (ρ d (n+1)) (2*(n+1)) w (boxCost n D) := by
  filter_upwards [G.toGeometry.ae_regular n] with y hy
  intro r hr
  let U := {x | ρ d (n+1) y x ≤ r}
  let ν := configMeasure μ (n+1)
  let F := fun x ↦ ∑ i, localStar d r y i x
  have hm : MeasurableSet U := rho_ball G _ _
  have hi (i) := (localStar_bound G y i hn hr).1
  have hi' : Integrable F ν := integrable_finset_sum univ (fun i _ ↦ hi i)
  have hb : (∫ x, F x ∂ν) ≤ localCost n * r^(2*(n+1)) := by
    unfold F
    rw [integral_finset_sum _ (fun i _ ↦ hi i)]
    apply (sum_le_sum (s := univ) (fun i _ ↦ (localStar_bound G y i hn hr).2)).trans
    rw [sum_const,card_fin,nsmul_eq_mul,localCost,Nat.cast_succ,mul_assoc]
  have hv : 0 ≤ D^2*w y := mul_nonneg (sq_nonneg _) (hnn _)
  have hbound : U.indicator w ≤ᵐ[ν] fun x ↦ F x * (D^2*w y) := by
    filter_upwards [G.toGeometry.ae_regular n] with x hx
    by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h]
      have h₁ : weight (ratios d δ x y) ≤ F x := (star_cover _).trans
        (sum_le_sum fun i _ ↦ local_row G hx hy hr hd (rho_le.mp h) i)
      apply (upper x).trans
      rw [ratio_eq hx hy hd]
      calc
        _ ≤ D * (F x * (D*w y)) := by
          have hf := (weight_pos _).le.trans h₁
          have ht : 0 ≤ regularized d δ y := (weight_pos _).le
          exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ (lower y) ht hf) (zero_le_one.trans hD)
        _ = _ := by ring
    rw [Set.indicator_of_notMem h]
    exact mul_nonneg (sum_nonneg fun _ _ ↦ localStar_nn ..) hv
  rw [← integral_indicator hm]
  apply (integral_mono_ae (hw.indicator hm) (hi'.mul_const _) hbound).trans
  rw [integral_mul_const,boxCost]
  apply (mul_le_mul_of_nonneg_right hb hv).trans
  exact le_of_eq (by ring)

end Laughlin.Weighted

