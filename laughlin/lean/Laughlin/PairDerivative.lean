import Laughlin.InsertionDerivative

/-!
# Differential of the comparison weight

For a moving pin, the two off-diagonal entries for each pair make
the logarithm of exactly one squared half-chord. Fixed-fixed terms
drop out. This checks the factor of three in the force comparison.
-/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {γ : ℝ → X}
  {q : ℝ → X → ℝ} {D : ℝ}

def core (d : X → X → ℝ) (A : Fin m → X) (i : Fin m) :=
  ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, log (matrix d A j k)

variable [MeasurableSpace X] {μ : Measure X} (geo : SphereArea μ d)
include geo

theorem fixed_terms (A : Fin m → X) (i : Fin m) (x : X) :
    log (weight (matrix d (Function.update A i x))) =
      -(core d A i + ∑ j ∈ univ.erase i, log (d x (A j)^2))/3 := by
  let f := fun j k ↦ log (matrix d (Function.update A i x) j k)
  have hrow : (∑ k, f i k) = ∑ k ∈ univ.erase i, log (d x (A k)) := by
    rw [← add_sum_erase _ _ (mem_univ i),show f i i = 0 by simp [f,matrix],zero_add]
    apply sum_congr rfl
    intro k hk
    have hki := (mem_erase.mp hk).1
    simp [f,matrix,Ne.symm hki,hki]
  have hothers (j) (hj : j ∈ univ.erase i) :
      (∑ k, f j k) = log (d x (A j)) + ∑ k ∈ univ.erase i, log (matrix d A j k) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hji := (mem_erase.mp hj).1
    congr 1
    · simp [f,matrix,hji,geo.symm (A j) x]
    · apply sum_congr rfl
      intro k hk
      simp only [f,matrix,Function.update_of_ne hji,
        Function.update_of_ne (mem_erase.mp hk).1]
  rw [weight,log_exp]
  change -(∑ j,∑ k,f j k)/3 = _
  rw [← add_sum_erase _ _ (mem_univ i),hrow,sum_congr rfl hothers,sum_add_distrib]
  simp only [log_pow,Nat.cast_ofNat,← Finset.mul_sum,core]
  ring

theorem weight_derivative (H : Variation d γ q D) (A : Fin m → X) (i : Fin m) (t : ℝ)
    (hp : Positive (matrix d (Function.update A i (γ t)))) :
    HasDerivAt (fun u ↦ log (weight (matrix d (Function.update A i (γ u)))))
      (-(∑ j ∈ univ.erase i, q t (A j))/3) t := by
  have h (j) (hj : j ∈ univ.erase i) :
      HasDerivAt (fun u ↦ log (d (γ u) (A j)^2)) (q t (A j)) t := by
    have hji := (mem_erase.mp hj).1
    have hd : 0 < d (γ t) (A j) := by
      simpa [matrix,hji,Ne.symm hji] using hp i j (Ne.symm hji)
    have hx := (pow_pos hd 2).ne'
    exact ((H.diff t (A j)).log hx).congr_deriv (mul_div_cancel_right₀ _ hx)
  simp_rw [fixed_terms geo]
  exact (((HasDerivAt.fun_sum (A := fun j u ↦ log (d (γ u) (A j)^2))
    (A' := fun j ↦ q t (A j)) h).const_add _).neg.div_const _)

def discrepancy (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (ref A : Fin m → X) :=
  log (anchoredZ μ d N ref A) - log (weight (matrix d A))

variable [IsProbabilityMeasure μ] {N : ℕ}

theorem discrepancy_ref (N : ℕ) (ref : Fin m → X) :
    discrepancy μ d N ref ref = 0 := by
  rw [discrepancy,anchoredZ_ref geo,sub_self]

theorem discrepancy_derivative (H : Variation d γ q D) (ref A : Fin m → X) (i : Fin m)
    (t : ℝ) {ρ : X → ℝ} (hm : Measurable (q t)) (hi : Integrable (q t) μ)
    (hρ : Marginal μ d (Function.update A i (γ t)) N ρ)
    (hp : Positive (matrix d (Function.update A i (γ t)))) :
    HasDerivAt (fun u ↦ discrepancy μ d N ref (Function.update A i (γ u)))
      ((∫ x, ρ x * q t x ∂volumeN μ N) + (∑ j ∈ univ.erase i, q t (A j))/3) t := by
  have h := force_identity H geo A i t hm hi hρ
  have hl := (div_pos (weight_pos (matrix d ref)) (Z_pos geo N ref)).ne'
  have he (B : Fin m → X) : log (anchoredZ μ d N ref B) =
      log (weight (matrix d ref)/Z μ d N ref) + log (Z μ d N B) :=
    log_mul hl (Z_pos geo N B).ne'
  simp only [discrepancy,he]
  exact ((h.const_add _).sub (weight_derivative geo H A i t hp)).congr_deriv (by ring)

end Laughlin.Tracer.Plasma

