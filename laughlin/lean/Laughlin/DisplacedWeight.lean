import Laughlin.LocalTangent

/-! # Normalizations of the two coherent orbitals at positive separation -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
variable {q i j k n N : ℕ} {s t u b : ℝ}

def latitude (b : ℝ) := b/(1+b)

theorem latitude_range (hb : 0 ≤ b) : latitude b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hb (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

theorem binomial (q b i) (hb : 0 ≤ b) :
    bin q (latitude b) i = (q.choose i:ℝ)*b^i / (1+b)^q := by
  rw [bin,show 1-latitude b = (1+b)⁻¹ by unfold latitude; field_simp; ring]
  rcases le_or_gt i q with h|h
  · rw [latitude,div_pow,inv_pow,mul_div_assoc',← div_eq_mul_inv,div_div,← pow_add,Nat.add_sub_of_le h]
  simp [Nat.choose_eq_zero_of_lt h]

theorem parity_weight (hi : i ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) (j) :
    √(bin q (latitude (s*t)) (i+2*j)) =
      √(bin q (latitude (s*t)) i) * (s^j * mult q t i j) := by
  have he : 0 ≤ s*t := by positivity
  have hm := mult_nn ht q i j
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (bin_nn (latitude_range he) ..),sq_sqrt (bin_nn (latitude_range he) ..),
    binomial _ _ _ he,binomial _ _ _ he,mult,mul_pow (s^j),mul_pow (Split.factor ..),Split.factor,sq_sqrt (by positivity)]
  have hq : 0 < (q.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  rw [pow_add,pow_mul (s*t),mul_pow s t]
  field_simp
  ring

theorem first_weight (hn : 1 ≤ N) (hs : 0 ≤ s) :
    exp (-s) ≤ bin (flux N 2) (latitude (s*length N)) 0 := by
  have h := length_pos hn
  rw [binomial _ _ _ (by positivity),Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,
    one_div,exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
  apply (pow_le_pow_left₀ (by positivity) (show 1+s*length N ≤ exp (s*length N) by
    rw [add_comm]; exact add_one_le_exp _) _).trans
  rw [← exp_nat_mul,exp_le_exp,mul_left_comm]
  exact mul_le_of_le_one_right hs (magnetic hn)

theorem second_weight (hn : 1 ≤ N) (hs : 0 ≤ s) :
    s * exp (-s) ≤ 2 * bin (flux N 2) (latitude (s*length N)) 1 := by
  have ht := length_pos hn
  have hf : 1 ≤ 2*(flux N 2:ℝ)*length N := by
    rw [length,← div_eq_mul_inv,one_le_div (by positivity)]
    exact_mod_cast (show 4*N ≤ 2*flux N 2 by unfold flux; omega)
  apply (mul_le_mul_of_nonneg_left (first_weight hn hs) hs).trans
  apply (le_mul_of_one_le_left (mul_nonneg hs (bin_nn (latitude_range (mul_nonneg hs ht.le)) _ _))
    hf).trans_eq
  rw [binomial _ _ _ (by positivity),binomial _ _ _ (by positivity),Nat.choose_zero_right,
    Nat.choose_one_right]
  push_cast
  ring

theorem scaled_location (hn : 1 ≤ N) (hs : 0 ≤ s) :
    √N * √(latitude (s*length N)) ≤ √s/2 := by
  rw [← magnetic_speed hn hs,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl := length_pos hn
  exact sqrt_le_sqrt (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))

end Laughlin.Droplet
