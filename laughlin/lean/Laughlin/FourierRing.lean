import Laughlin.RingWeight
import Laughlin.Roots

/-!
# An exact angular momentum filter

Project a coherent field on a latitude onto a single orbital by sampling at
the (q+1)-st roots of unity. The identity holds for real-linear phase maps,
covering creation and annihilation with either complex convention.
-/
noncomputable section
namespace Laughlin.Rim
open Finset Tracer Real

variable {q i j : ℕ}

theorem character (hi : i ≤ q) (hj : j ≤ q) (hn : i ≠ j) :
    ∑ t ∈ range (q+1), (root q^t)^i * ((root q^t)^j)⁻¹ = 0 := by
  have hr (t : ℕ) : root q ^ t ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (by rw [root_norm]; norm_num))
  rcases lt_or_gt_of_ne hn with h|h
  · apply Eq.trans _ (root_sum (N := q) (k := q+1-j+i) (by omega) (by omega))
    apply sum_congr rfl
    intro t _
    have hp : (root q^t)^(q+1) = 1 := by rw [← pow_mul,mul_comm,pow_mul,root_power,one_pow]
    rw [pow_add,pow_sub₀ _ (hr t) (by omega : j ≤ q+1),hp,one_mul,mul_comm]
  apply Eq.trans _ (root_sum (N := q) (k := i-j) (by omega) (by omega))
  exact sum_congr rfl fun t _ ↦ by rw [pow_sub₀ _ (hr t) h.le]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def sample (f : ℕ → ℂ →ₗ[ℝ] V) (q : ℕ) (x : ℝ) (z u : ℂ) :=
  ∑ i ∈ range (q+1), f i ((√(bin q x i) : ℂ) * (z^i * u))

theorem extract (f : ℕ → ℂ →ₗ[ℝ] V) (hj : j ≤ q) (x : ℝ) :
    (∑ t ∈ range (q+1), ((q:ℝ)+1)⁻¹ •
      sample f q x (root q^t) (((root q^t)^j)⁻¹)) =
    √(bin q x j) • f j 1 := by
  simp only [← smul_sum,sample]
  rw [sum_comm]
  simp_rw [← map_sum,← mul_sum]
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · have he (t : ℕ) : (root q^t)^j * ((root q^t)^j)⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_pos_iff.mp (by simp [norm_pow,root_norm]))
    simp only [he,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    have h : (√(bin q x j) : ℂ) * ((q:ℂ)+1) = ((q:ℝ)+1) • (√(bin q x j) • (1:ℂ)) := by
      simp [Complex.real_smul,mul_comm]
    rw [h,map_smul,map_smul,inv_smul_smul₀ (by positivity)]
  intro i hi hn
  rw [character (Nat.le_of_lt_succ (mem_range.mp hi)) hj hn,mul_zero,map_zero]

end Laughlin.Rim
