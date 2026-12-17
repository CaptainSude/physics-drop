import Laughlin.SwapExterior

/-! # The two-sample estimate before dividing by the normalizers -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Z : Fin (k+1) → Ω × Ω → ℝ} {V : Ω × Ω → ℝ}
  {p : Fin k → Ω → Ω → Prop} {q : Fin k → Ω → Ω → Prop}

open Strips

def price (k : ℕ) (a ε M : ℝ) := 3 * a^2/2^k * M + sumCost k a (clipSize k a) ε

namespace Partition
variable (P : Partition p q F V a)
include P

theorem bound (hk : 1 ≤ k) (x) : |F x| ≤ a^2 := by
  obtain ⟨H,J,hH,_,hJ,he⟩ := P.base ⟨0,hk⟩
  rw [he,abs_mul,sq]; exact mul_le_mul (hH.bound x) (hJ.bound x) (abs_nonneg _) hH.nn

theorem compare (W : ∀ i, Window μ ν (p i) (q i) ε)
    (hk : 1 ≤ k) (he : 0 ≤ ε) (hf : Integrable (fun z ↦ F z * exp (V z)) (μ.prod ν))
    (hi : Integrable (fun z ↦ exp (2*|V z|)) (μ.prod ν))
    (hm : (∫ z, exp (2*|V z|) ∂μ.prod ν) ≤ M) :
    |∫ z, F z * exp (V z) ∂μ.prod ν| ≤ price k a ε M := by
  let A x := F x * approx k (∑ i, P.layers i x)
  have h := P.strips.polynomial W he
  have hb (x) : |F x * exp (V x) - A x| ≤ 3*a^2/2^k * exp (2*|V x|) := by
    unfold A
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul (P.bound hk x) (P.approximation x) (abs_nonneg _)
      (sq_nonneg _)).trans_eq (by ring)
  have hc : |(∫ z, F z * exp (V z) ∂μ.prod ν) - ∫ z, A z ∂μ.prod ν| ≤
      3*a^2/2^k*M := by
    rw [← integral_sub hf h.1,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (hi.const_mul (3*a^2/2^k))
      (Eventually.of_forall (fun x ↦ by rw [Real.norm_eq_abs]; exact hb x))).trans
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  have ht := abs_sub_le (∫ z, F z * exp (V z) ∂μ.prod ν) (∫ z, A z ∂μ.prod ν) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add hc h.2)

end Partition
end Laughlin.Swap

